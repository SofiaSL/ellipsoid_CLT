"""Matrix-free ellipsoid fitting, with independent float64 numerical checks.

Input rows are the *original*, unnormalised observations.  The optimizer may
use float32; every accepted answer is checked using the original float64 rows.
These are numerical certificates, not interval-arithmetic proofs.  Failure to
produce either certificate is always returned as ``unknown``.
"""
from __future__ import annotations

import math
import time
from typing import Any

import numpy as np
from scipy import linalg
from scipy.sparse.linalg import LinearOperator, cg


def centered(v: np.ndarray) -> np.ndarray:
    return v - np.mean(v)


def forward(X: np.ndarray, S: np.ndarray) -> np.ndarray:
    """diag(X S X^T), without forming the n by n product."""
    return np.einsum("ij,ij->i", X @ S, X, optimize=True)


def adjoint(X: np.ndarray, y: np.ndarray) -> np.ndarray:
    M = X.T @ (y[:, None] * X)
    return (M + M.T) * 0.5


def tracefree(M: np.ndarray) -> np.ndarray:
    M = (M + M.T) * 0.5
    return M - np.eye(M.shape[0]) * (np.trace(M) / M.shape[0])


def project_spectraplex(M: np.ndarray, floor_fraction: float = 0.0) -> np.ndarray:
    """Euclidean projection onto tr(T)=1, T >= floor_fraction/d * I."""
    d = M.shape[0]
    if not 0 <= floor_fraction < 1:
        raise ValueError("floor_fraction must be in [0, 1)")
    vals, vecs = linalg.eigh((M + M.T) * 0.5, check_finite=False, driver="evd")
    mass = 1.0 - floor_fraction
    desc = vals[::-1]
    cssv = np.cumsum(desc) - mass
    good = desc > cssv / np.arange(1, d + 1)
    rho = np.flatnonzero(good)[-1]
    theta = cssv[rho] / (rho + 1)
    vals = np.maximum(vals - theta, 0.0) + floor_fraction / d
    return (vecs * vals) @ vecs.T


class _Backend:
    def __init__(self, X: np.ndarray, device: str, dtype: str, eig_device: str):
        if dtype not in ("float32", "float64"):
            raise ValueError("dtype must be float32 or float64")
        if eig_device not in ("cpu", "device", "auto"):
            raise ValueError("eig_device must be cpu, device, or auto")
        self.name = device
        self.eig_device = eig_device
        self.torch = None
        self.eig_fallback = None
        self.projection_host_seconds = 0.0
        self.n, self.d = X.shape
        self.dtype_name = dtype
        if device == "numpy":
            self.dtype = np.dtype(dtype)
            self.X = np.asarray(X, dtype=self.dtype)
        else:
            try:
                import torch
            except ImportError as exc:
                raise RuntimeError("PyTorch is not installed. Use --device numpy or install the XPU wheel.") from exc
            self.torch = torch
            if device.startswith("xpu") and not torch.xpu.is_available():
                raise RuntimeError("torch.xpu.is_available() is false; check the Intel driver and XPU PyTorch wheel.")
            self.dtype = getattr(torch, dtype)
            self.X = torch.as_tensor(np.asarray(X, dtype=np.dtype(dtype)), dtype=self.dtype, device=device)

    def array(self, x: np.ndarray):
        if self.torch is None:
            return np.asarray(x, dtype=self.dtype)
        return self.torch.as_tensor(np.asarray(x, dtype=np.dtype(self.dtype_name)), dtype=self.dtype, device=self.name)

    def numpy(self, x) -> np.ndarray:
        if self.torch is None:
            return np.asarray(x, dtype=np.float64)
        # Cast after transferring so an FP32-only accelerator never needs a
        # temporary float64 tensor merely for CPU verification.
        return x.detach().to(device="cpu").numpy().astype(np.float64, copy=False)

    def scalar(self, x) -> float:
        return float(x) if self.torch is None else float(x.item())

    def norm2(self, x) -> float:
        return self.scalar((x * x).sum())

    def scalars(self, *values) -> list[float]:
        if self.torch is None:
            return [float(value) for value in values]
        return [float(value) for value in self.torch.stack(values).detach().cpu().tolist()]

    def forward(self, T):
        v = ((self.X @ T) * self.X).sum(axis=1)
        return v - v.mean()

    def adjoint(self, y):
        y = y - y.mean()
        G = self.X.T @ (y[:, None] * self.X)
        return (G + G.T) * 0.5

    def project(self, T, floor_fraction):
        start = time.perf_counter()
        try:
            return self._project_impl(T, floor_fraction)
        finally:
            self.projection_host_seconds += time.perf_counter() - start

    def _project_impl(self, T, floor_fraction):
        if self.torch is None:
            return self.array(project_spectraplex(np.asarray(T, dtype=np.float64), floor_fraction))
        if self.eig_device == "cpu":
            return self.array(project_spectraplex(self.numpy(T), floor_fraction))
        th = self.torch
        try:
            vals, vecs = th.linalg.eigh((T + T.T) * 0.5)
            desc = vals.flip(0)
            cssv = th.cumsum(desc, 0) - (1.0 - floor_fraction)
            counts = th.arange(1, self.d + 1, device=self.name, dtype=self.dtype)
            rho = (desc > cssv / counts).sum() - 1
            theta = cssv[rho] / (rho + 1)
            vals = th.clamp(vals - theta, min=0) + floor_fraction / self.d
            return (vecs * vals) @ vecs.T
        except (RuntimeError, NotImplementedError) as exc:
            if self.eig_device == "device":
                raise RuntimeError("Device eigensolve failed; rerun with --eig-device cpu.") from exc
            self.eig_fallback = str(exc).splitlines()[0][:200]
            self.eig_device = "cpu"
            return self.array(project_spectraplex(self.numpy(T), floor_fraction))

    def sync(self):
        if self.torch is not None:
            if self.name.startswith("xpu"):
                self.torch.xpu.synchronize(self.torch.device(self.name))
            elif self.name.startswith("cuda"):
                self.torch.cuda.synchronize(self.torch.device(self.name))


def whiten(X: np.ndarray) -> tuple[np.ndarray, np.ndarray, float]:
    """Column whitening, preserving ellipsoid feasibility exactly in real arithmetic.

    B = scale * X * R^-1, R^T R = X^T X.  T in B-coordinates
    corresponds to S = scale^2 R^-1 T R^-T in the original coordinates.
    Rows are never normalized individually.
    """
    n, d = X.shape
    R = linalg.cholesky(X.T @ X, lower=False, check_finite=False)
    scale = math.sqrt(n / d)
    B = linalg.solve_triangular(R.T, X.T, lower=True, check_finite=False).T * scale
    return np.ascontiguousarray(B), R, scale


def _to_original(T: np.ndarray, R: np.ndarray, scale: float) -> np.ndarray:
    S = linalg.solve_triangular(R, T, lower=False, check_finite=False)
    S = linalg.solve_triangular(R, S.T, lower=False, check_finite=False).T
    return (S + S.T) * (0.5 * scale * scale)


def verify_dual(X: np.ndarray, y: np.ndarray, *, certificate_tol: float = 1e-8) -> dict[str, Any]:
    """A centered y with X^T diag(y) X positive definite separates the cone."""
    if not math.isfinite(certificate_tol) or certificate_tol <= 0:
        raise ValueError("certificate_tol must be finite and positive")
    y = centered(np.asarray(y, dtype=np.float64))
    ynorm = linalg.norm(y)
    if ynorm == 0 or not np.isfinite(ynorm):
        return {"accepted": False, "reason": "zero_dual"}
    y /= ynorm
    y = centered(y)
    D = adjoint(X, y)
    ev = linalg.eigvalsh(D, check_finite=False)
    scale = max(float(np.max(np.abs(ev))), np.finfo(float).tiny)
    # A few ulps of residual centering must not create a sign certificate.
    sum_error = abs(math.fsum(map(float, y)))
    row_norm2 = np.einsum("ij,ij->i", X, X)
    max_row_norm2 = float(np.max(row_norm2))
    # A scale-sensitive accumulation guard also covers cancellation in the
    # signed Gram matrix.  This is deliberately conservative; no outward
    # rounding is used, so it still is not a formal interval certificate.
    eps = np.finfo(float).eps
    neps = (X.shape[0] + 3) * eps
    gamma = neps / (1.0 - neps) if neps < 1 else math.inf
    accumulation_guard = gamma * float(np.abs(y) @ row_norm2) + 16 * X.shape[1] * eps * scale
    guard = certificate_tol * scale + sum_error * max_row_norm2 + accumulation_guard
    return {
        "accepted": bool(ev[0] > guard),
        "kind": "dual_positive_definite",
        "minimum_eigenvalue": float(ev[0]),
        "relative_margin": float(ev[0] / scale),
        "centering_error": sum_error,
        "guard": float(guard),
        "accumulation_guard": float(accumulation_guard),
        "arithmetic": "float64_numerical",
        "_witness": y,
    }


def verify_primal(
    X: np.ndarray,
    B: np.ndarray,
    T: np.ndarray,
    R: np.ndarray,
    scale: float,
    *,
    verification_mode: str = "auto",
    certificate_tol: float = 1e-8,
    equality_tol: float = 1e-10,
    cg_maxiter: int = 1000,
    cache: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Repair equality residuals in float64, then check a positive eigenvalue gap.

    Dense mode additionally computes an a-posteriori inverse bound for the
    centered Gram matrix.  CG mode is a residual/margin numerical check; it
    does not claim a rigorous lower singular-value bound.
    """
    if verification_mode not in ("auto", "cg", "dense"):
        raise ValueError("verification_mode must be auto, cg, or dense")
    if not math.isfinite(certificate_tol) or certificate_tol <= 0:
        raise ValueError("certificate_tol must be finite and positive")
    if not math.isfinite(equality_tol) or equality_tol <= 0:
        raise ValueError("equality_tol must be finite and positive")
    if not isinstance(cg_maxiter, (int, np.integer)) or cg_maxiter < 1:
        raise ValueError("cg_maxiter must be a positive integer")
    n, d = B.shape
    if cache is None:
        cache = {}
    T = np.asarray(T, dtype=np.float64)
    T = (T + T.T) * 0.5
    T += np.eye(d) * ((1.0 - np.trace(T)) / d)

    def C(U):
        return centered(forward(B, U))

    def CT(y):
        return tracefree(adjoint(B, centered(y)))

    r = C(T)
    before = float(linalg.norm(r))
    correction = np.zeros_like(T)
    lower_bound = None
    method = "none"
    info = 0
    cg_iters = 0
    if before > 1e-15:
        dense = verification_mode == "dense" or (verification_mode == "auto" and n <= 256)
        if dense:
            try:
                if cache.get("dense_failed"):
                    raise linalg.LinAlgError("Previously singular Gram matrix")
                if "dense_factor" not in cache:
                    h = np.einsum("ij,ij->i", B, B)
                    K = (B @ B.T) ** 2 - np.outer(h, h) / d
                    K -= K.mean(axis=0)[None, :]
                    K -= K.mean(axis=1)[:, None]
                    K = (K + K.T) * 0.5 + np.ones((n, n)) / n
                    factor = linalg.cho_factor(K, lower=True, check_finite=False)
                    inv = linalg.cho_solve(factor, np.eye(n), check_finite=False)
                    inv = (inv + inv.T) * 0.5
                    error = np.eye(n) - K @ inv
                    eta = math.sqrt(linalg.norm(error, 1) * linalg.norm(error, np.inf))
                    bound = (1.0 - eta) / linalg.norm(inv, np.inf) if eta < 0.5 else None
                    cache["dense_factor"] = factor
                    cache["dense_lower_bound"] = bound
                factor = cache["dense_factor"]
                lower_bound = cache["dense_lower_bound"]
                v = linalg.cho_solve(factor, r, check_finite=False)
                correction = -CT(v)
                method = "dense_repair_and_inverse_bound"
            except linalg.LinAlgError:
                cache["dense_failed"] = True
                dense = False
        if not dense:
            op = LinearOperator((n, n), matvec=lambda y: C(CT(y)), dtype=np.float64)
            h = np.einsum("ij,ij->i", B, B)
            diagonal = np.maximum(h * h * (1.0 - 1.0 / d), 1e-15)
            pre = LinearOperator((n, n), matvec=lambda y: centered(centered(y) / diagonal), dtype=np.float64)

            def callback(_):
                nonlocal cg_iters
                cg_iters += 1

            v, info = cg(op, r, M=pre, rtol=1e-11, atol=1e-15,
                         maxiter=cg_maxiter, callback=callback)
            correction = -CT(v)
            method = "matrix_free_cg_repair"
    repaired = (T + correction + (T + correction).T) * 0.5
    residual = C(repaired)
    ev = linalg.eigvalsh(repaired, check_finite=False)
    opnorm = max(float(np.max(np.abs(ev))), 1.0 / d)
    remaining_correction_bound = None
    if lower_bound is not None and lower_bound > 0:
        remaining_correction_bound = float(linalg.norm(residual) / math.sqrt(lower_bound))
    gap_guard = certificate_tol * opnorm
    if remaining_correction_bound is not None:
        gap_guard += 4.0 * remaining_correction_bound
    S = _to_original(repaired, R, scale)
    values = forward(X, S)
    level = float(np.mean(values))
    relative_residual = float(np.max(np.abs(values - level)) / abs(level)) if level != 0 else math.inf
    original_ev = linalg.eigvalsh(S, check_finite=False)
    original_scale = max(float(np.max(np.abs(original_ev))), np.finfo(float).tiny)
    accepted = bool(
        info == 0 and level > 0 and np.isfinite(relative_residual)
        and relative_residual <= equality_tol
        and ev[0] > gap_guard
        and original_ev[0] > certificate_tol * original_scale
    )
    result = {
        "accepted": accepted,
        "kind": "primal_repaired_positive_definite",
        "method": method,
        "arithmetic": "float64_numerical",
        "residual_before": before,
        "residual_after": float(linalg.norm(residual)),
        "relative_equality_residual": relative_residual,
        "minimum_eigenvalue": float(ev[0]),
        "relative_margin": float(ev[0] / opnorm),
        "correction_frobenius_norm": float(linalg.norm(correction)),
        "gram_lower_bound_numerical": float(lower_bound) if lower_bound is not None else None,
        "remaining_correction_bound_numerical": remaining_correction_bound,
        "cg_info": int(info),
        "cg_iterations": cg_iters,
    }
    if accepted:
        result["_witness"] = S / level
    return result


def solve(
    X: np.ndarray,
    *,
    device: str = "numpy",
    dtype: str = "float32",
    max_iter: int = 20000,
    check_every: int = 100,
    warm: np.ndarray | None = None,
    verification_mode: str = "auto",
    eig_device: str = "cpu",
    floor_fraction: float = 1e-5,
    certificate_tol: float = 1e-8,
    equality_tol: float = 1e-10,
    power_iters: int = 10,
    cg_maxiter: int = 1000,
    **unused,
) -> dict[str, Any]:
    """Return feasible/infeasible only after independent numerical verification.

    ``warm`` and returned ``_warm`` are matrices in original X coordinates, so
    they can be reused across nested prefixes of the same random sequence.
    Solver limits yield unknown, never a negative observation.
    """
    if unused:
        raise TypeError(f"Unknown solver options: {', '.join(sorted(unused))}")
    if max_iter < 1 or check_every < 1 or power_iters < 1:
        raise ValueError("max_iter, check_every and power_iters must be positive")
    if not math.isfinite(certificate_tol) or certificate_tol <= 0:
        raise ValueError("certificate_tol must be finite and positive")
    if not math.isfinite(equality_tol) or equality_tol <= 0:
        raise ValueError("equality_tol must be finite and positive")
    if not isinstance(cg_maxiter, (int, np.integer)) or cg_maxiter < 1:
        raise ValueError("cg_maxiter must be a positive integer")
    if not 0 <= floor_fraction < 1:
        raise ValueError("floor_fraction must be in [0,1)")
    X = np.ascontiguousarray(X, dtype=np.float64)
    if X.ndim != 2 or X.shape[1] < 1 or not np.all(np.isfinite(X)):
        raise ValueError("X must be a finite n by d matrix with d >= 1")
    n, d = X.shape
    start = time.perf_counter()
    details: dict[str, Any] = {"device": device, "dtype": dtype, "n": n, "d": d,
                              "verification_is_numerical": True}
    if n == 0:
        return {"status": "feasible", "iterations": 0, "seconds": time.perf_counter() - start,
                "details": details | {"reason": "no_constraints"}, "_warm": np.eye(d), "_witness": np.eye(d)}
    if np.any(np.einsum("ij,ij->i", X, X) == 0):
        return {"status": "infeasible", "iterations": 0, "seconds": time.perf_counter() - start,
                "details": details | {"reason": "zero_observation"}}
    if n <= d:
        try:
            pinv = linalg.solve(X @ X.T, X, assume_a="pos", check_finite=False).T
            S = pinv @ pinv.T + (np.eye(d) - pinv @ X)
            S = (S + S.T) * 0.5
            res = float(np.max(np.abs(forward(X, S) - 1)))
            ev = linalg.eigvalsh(S, check_finite=False)
            if res <= equality_tol and ev[0] > certificate_tol * max(float(ev[-1]), 1e-300):
                return {"status": "feasible", "iterations": 0, "seconds": time.perf_counter() - start,
                        "details": details | {"reason": "independent_rows", "relative_equality_residual": res},
                        "_warm": S, "_witness": S}
        except linalg.LinAlgError:
            pass
        if n < d:
            return {"status": "unknown", "iterations": 0, "seconds": time.perf_counter() - start,
                    "details": details | {"reason": "rank_deficient_or_ill_conditioned_rows"}}
    try:
        whitening_start = time.perf_counter()
        B, R, scale = whiten(X)
        whitening_seconds = time.perf_counter() - whitening_start
    except linalg.LinAlgError:
        return {"status": "unknown", "iterations": 0, "seconds": time.perf_counter() - start,
                "details": details | {"reason": "rank_deficient_or_ill_conditioned_columns"}}
    if warm is None:
        initial = np.eye(d) / d
    else:
        initial = R @ np.asarray(warm, dtype=np.float64) @ R.T / (scale * scale)
        tr = float(np.trace(initial))
        initial = initial / tr if tr > 0 else np.eye(d) / d
    initial = project_spectraplex(initial, floor_fraction)
    backend = _Backend(B, device, dtype, eig_device)
    T = backend.array(initial)
    Y = T
    CT = backend.forward(T)
    CY = CT
    momentum = 1.0
    rng = np.random.default_rng(872341)
    H0 = tracefree(rng.standard_normal((d, d)))
    if linalg.norm(H0) == 0:
        H0 = np.eye(d)
    H = backend.array(H0 / linalg.norm(H0))
    eye = backend.array(np.eye(d))
    L = 1e-12
    for _ in range(power_iters):
        CH = backend.forward(H)
        G = backend.adjoint(CH)
        trace = G.diagonal().sum()
        G = G - eye * (trace / d)
        normG = math.sqrt(max(backend.norm2(G), 0.0))
        if normG == 0:
            break
        L = max(backend.norm2(CH), 1e-12)
        H = G / normG
    L *= 1.15  # A starting estimate only; every accepted step is backtracked.
    setup_seconds = time.perf_counter() - start - whitening_seconds
    verification_seconds = 0.0
    repair_cache: dict[str, Any] = {}
    backtracks = 0
    restarts = 0
    last_primal: dict[str, Any] = {}
    last_dual: dict[str, Any] = {}
    status = "unknown"
    witness = None
    iteration = 0
    previous_objective = backend.norm2(CT) * 0.5
    failure = None
    try:
        for iteration in range(1, max_iter + 1):
            G = backend.adjoint(CY)
            for attempt in range(40):
                newT = backend.project(Y - G / L, floor_fraction)
                newCT = backend.forward(newT)
                difference_c = newCT - CY
                difference_t = newT - Y
                lhs, rhs, residual_norm2, restart_inner = backend.scalars(
                    (difference_c * difference_c).sum(),
                    L * (difference_t * difference_t).sum(),
                    (newCT * newCT).sum(),
                    ((Y - newT) * (newT - T)).sum(),
                )
                # Float32 roundoff should not trigger an unbounded line search
                # after the iterates have reached their resolution floor.
                slack = ((1e-5 if dtype == "float32" else 1e-12) * max(lhs, rhs, 1e-30)
                         + 64 * np.finfo(dtype).eps ** 2 * n / (d * d))
                if lhs <= rhs + slack:
                    break
                L *= 2.0
                backtracks += 1
            else:
                failure = "line_search_failed"
                break
            objective = 0.5 * residual_norm2
            new_momentum = (1.0 + math.sqrt(1.0 + 4.0 * momentum * momentum)) * 0.5
            alpha = (momentum - 1.0) / new_momentum
            restart = restart_inner > 0
            if restart or objective > previous_objective * 1.25:
                new_momentum = 1.0
                alpha = 0.0
                restarts += 1
            Y = newT + alpha * (newT - T)
            CY = newCT + alpha * (newCT - CT)
            T, CT = newT, newCT
            momentum = new_momentum
            previous_objective = objective
            if iteration == 1 or iteration % check_every == 0 or iteration == max_iter:
                verification_start = time.perf_counter()
                T64 = backend.numpy(T)
                # Recompute the dual coefficients from float64 data.  The GPU
                # residual itself is not accepted as evidence.
                y64 = centered(forward(B, T64))
                last_dual = verify_dual(X, y64, certificate_tol=certificate_tol)
                if last_dual["accepted"]:
                    status = "infeasible"
                    witness = last_dual.pop("_witness")
                    verification_seconds += time.perf_counter() - verification_start
                    break
                last_dual.pop("_witness", None)
                last_primal = verify_primal(
                    X, B, T64, R, scale, verification_mode=verification_mode,
                    certificate_tol=certificate_tol, equality_tol=equality_tol,
                    cg_maxiter=cg_maxiter, cache=repair_cache,
                )
                verification_seconds += time.perf_counter() - verification_start
                if last_primal["accepted"]:
                    status = "feasible"
                    witness = last_primal.pop("_witness")
                    break
    except (FloatingPointError, linalg.LinAlgError) as exc:
        failure = type(exc).__name__ + ": " + str(exc)[:160]
    backend.sync()
    warm_out = _to_original(backend.numpy(T), R, scale)
    elapsed = time.perf_counter() - start
    details.update({"objective": float(previous_objective), "step_lipschitz": float(L),
                    "backtracks": backtracks, "restarts": restarts,
                    "eig_device": backend.eig_device, "eig_fallback": backend.eig_fallback,
                    "primal_check": last_primal, "dual_check": last_dual,
                    "reason": failure or ("iteration_limit" if status == "unknown" else "numerical_certificate")})
    details["timing"] = {"whitening_seconds": whitening_seconds,
                         "setup_and_power_seconds": setup_seconds,
                         "verification_seconds": verification_seconds,
                         "optimizer_seconds_excluding_verification": max(0.0, elapsed - whitening_seconds - setup_seconds - verification_seconds),
                         "projection_host_seconds": backend.projection_host_seconds,
                         "projection_timing_note": "Host wall time; native device work may complete at later synchronization."}
    result = {"status": status, "iterations": iteration, "seconds": elapsed,
              "details": details, "_warm": warm_out}
    if witness is not None:
        result["_witness"] = witness
    return result
