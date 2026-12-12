"""Independent trace-margin SDP oracle for ellipsoid fitting.

All bounds reported by this module are floating-point numerical checks, not
interval-arithmetic certificates.  The primal/dual repairs have exact-arithmetic
proofs documented in README.md.  No source code from the WP01 report was used.
"""
from __future__ import annotations

import os
for _name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_name, "1")

import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent / "vendor"))

import time
import math
import numpy as np
import scipy.linalg as la
import scipy.sparse as sp
import clarabel

C_STAR = 16.0 / (9.0 * math.pi**2)
SIGMA = math.sqrt(4.0 / math.pi**2 - 0.25)


class SymmetricCoordinates:
    """Frobenius-isometric upper triangular, column-major coordinates."""
    def __init__(self, d: int):
        self.d = d
        self.p = d * (d + 1) // 2
        self.i = np.array([i for j in range(d) for i in range(j + 1)])
        self.j = np.array([j for j in range(d) for i in range(j + 1)])
        self.scale = np.where(self.i == self.j, 1.0, math.sqrt(2.0))
        self.eye = (self.i == self.j).astype(float)
        lookup = {(i, j): k for k, (i, j) in enumerate(zip(self.i, self.j))}
        self.scs_permutation = np.array([lookup[(j, i)] for j in range(d) for i in range(j, d)])

    def vec(self, X: np.ndarray) -> np.ndarray:
        return np.asarray(X)[..., self.i, self.j] * self.scale

    def mat(self, x: np.ndarray) -> np.ndarray:
        out = np.zeros((self.d, self.d))
        out[self.i, self.j] = x / self.scale
        out[self.j, self.i] = x / self.scale
        return out


def generate_features(d: int, m: int, ensemble: str, seed: int | list[int]) -> np.ndarray:
    """Rows in canonical Frobenius coordinates; offsets/scales leave contrasts unchanged."""
    rng = np.random.default_rng(seed)
    co = SymmetricCoordinates(d)
    if ensemble == "H":
        return rng.standard_normal((m, co.p))
    if ensemble == "R":
        g = rng.standard_normal((m, d))
        # Q_i=(g_i g_i^T-I)/sqrt(2) has covariance Id on Sym_d.
        return (g[:, co.i] * g[:, co.j] * co.scale - co.eye) / math.sqrt(2.0)
    if ensemble in ("B","J") or ensemble.startswith("K"):
        # Radial-preserving Gaussian-angular proxy. Reuse the R replicate's
        # radii, and draw the traceless Gaussian bulk from this separate stream.
        if not isinstance(seed, (list, tuple)) or len(seed) != 4:
            raise ValueError("Auxiliary ensembles expect [master,d,ensemble_code,replicate] seed")
        radial_seed = [seed[0], seed[1], ord("R"), seed[3]]
        g = np.random.default_rng(radial_seed).standard_normal((m,d))
        radius_squared = np.sum(g*g,axis=1)
        if ensemble=="B":
            bulk = rng.standard_normal((m,co.p))
            bulk -= ((bulk @ co.eye)/d)[:,None]*co.eye
        elif ensemble=="J":
            # Only the angular feature is sign-symmetrized. Trace and radial
            # profile remain unchanged; this is not a full-row sign flip.
            angular_and_sign=rng.standard_normal((m,d+1))
            angular=angular_and_sign[:,:d]
            angular/=np.linalg.norm(angular,axis=1)[:,None]
            angular_covariance=angular[:,co.i]*angular[:,co.j]*co.scale
            bulk=math.sqrt(d*(d+2)/2)*(angular_covariance-co.eye/d)
            bulk*=np.where(angular_and_sign[:,-1]>=0,1.,-1.)[:,None]
        else:
            k=int(ensemble[1:])
            angular=rng.standard_normal((m,d,k))
            total=np.sum(angular*angular,axis=(1,2))
            angular_covariance=np.sum(angular[:,co.i,:]*angular[:,co.j,:],axis=-1)*co.scale
            angular_covariance/=total[:,None]
            bulk=math.sqrt(d*(k*d+2)/2)*(angular_covariance-co.eye/d)
        trace_coordinate = (radius_squared-d)/math.sqrt(2*d)
        angular_scale = radius_squared/math.sqrt(d*(d+2))
        return angular_scale[:,None]*bulk + (trace_coordinate/math.sqrt(d))[:,None]*co.eye
    raise ValueError(ensemble)


def prepare_slice(features: np.ndarray, d: int, *, fast: bool = False) -> dict:
    """Represent <F_i-Fbar,X>=0 and Tr X=d with well-scaled QR equalities."""
    m, p = features.shape
    co = SymmetricCoordinates(d)
    if p != co.p or not (1 <= m <= p):
        raise ValueError((d, m, p))
    if m == 1:
        M = (co.eye / math.sqrt(d))[None, :]
    else:
        # Helmert rows are orthonormal and span the contrast space of R^m.
        if fast:
            indices=np.arange(1,m,dtype=float)
            contrast=(np.cumsum(features,axis=0)[:-1]-indices[:,None]*features[1:])
            contrast/=np.sqrt(indices*(indices+1))[:,None]
        else:
            contrast = la.helmert(m, full=False) @ features
        M = np.vstack((co.eye / math.sqrt(d), contrast))
    target = np.zeros(m)
    target[0] = math.sqrt(d)
    Q, R = la.qr(M.T, mode="economic", check_finite=False)
    a = la.solve_triangular(R.T, target, lower=True, check_finite=False)
    y = Q @ a
    return {"co": co, "M": M, "target": target, "Q": Q, "R": R, "a": a, "y": y}


def solve_margin(features: np.ndarray, d: int, *, backend: str = "clarabel", tol: float = 1e-9,
                 keep_vectors: bool = False, max_time_seconds: float | None = None) -> dict:
    tic = time.perf_counter()
    fast=backend in ("scs_indirect","scs_fast")
    pre = prepare_slice(features, d,fast=fast)
    co, M, target, Q, R, a = (pre[k] for k in ("co", "M", "target", "Q", "R", "a"))
    m, p = M.shape
    eye = co.eye
    eq = sp.hstack((sp.csc_matrix(Q.T), sp.csc_matrix((m, 1))), format="csc")
    cone_rows = sp.hstack((-sp.eye(p, format="csc"), sp.csc_matrix(eye[:, None])), format="csc")
    q = np.zeros(p + 1)
    q[-1] = -1.0
    if backend == "clarabel":
        A = sp.vstack((eq, cone_rows), format="csc")
        b = np.r_[a, np.zeros(p)]
        settings = clarabel.DefaultSettings()
        settings.verbose = False
        settings.max_threads = 1
        settings.tol_gap_abs = tol
        settings.tol_gap_rel = tol
        settings.tol_feas = tol
        settings.max_iter = 200
        solver = clarabel.DefaultSolver(sp.csc_matrix((p+1, p+1)), q, A, b,
                                        [clarabel.ZeroConeT(m), clarabel.PSDTriangleConeT(d)], settings)
        sol = solver.solve()
        xall, zall = np.asarray(sol.x), np.asarray(sol.z)
        status, iterations = str(sol.status), int(sol.iterations)
        solver_primal_residual, solver_dual_residual = float(sol.r_prim), float(sol.r_dual)
        solver_obj_primal, solver_obj_dual = float(sol.obj_val), float(sol.obj_val_dual)
    elif backend in ("scs","scs_indirect","scs_fast"):
        import scs
        A = sp.vstack((eq, cone_rows[co.scs_permutation, :]), format="csc")
        b = np.r_[a, np.zeros(p)]
        options={"eps_abs":tol,"eps_rel":tol,"max_iters":200000,"verbose":False}
        if max_time_seconds is not None:options["time_limit_secs"]=max_time_seconds
        if backend=="scs_indirect":
            options.update(linear_solver=scs.LinearSolver.CPU_INDIRECT,normalize=False,
                           scale=1.,adaptive_scale=False,adaptive_diag_scale=False)
        sol = scs.solve({"A": A, "b": b, "c": q}, {"z": m, "s": [d]},**options)
        xall, zall = np.asarray(sol["x"]), np.asarray(sol["y"])
        info = sol["info"]
        status, iterations = info["status"], int(info["iter"])
        solver_primal_residual, solver_dual_residual = float(info["res_pri"]), float(info["res_dual"])
        solver_obj_primal, solver_obj_dual = float(info["pobj"]), float(info["dobj"])
    else:
        raise ValueError(backend)

    x, tau_solver = xall[:-1], float(xall[-1])
    # Independently project the returned matrix onto the numerically represented slice.
    x_primal = x + Q @ (a - Q.T @ x)
    X = co.mat(x_primal)
    eig_primal = la.eigvalsh(X, check_finite=False)
    residual = M @ x_primal - target
    # Exact-arithmetic distance to the original slice is at most ||residual||/sigma_min(M).
    if fast:
        Rinv=la.solve_triangular(R,np.eye(m),check_finite=False)
        sigma_min=1/float(la.norm(Rinv,"fro"))
        sigma_method="1/||R^-1||_F: conservative exact-arithmetic lower bound, evaluated in float64"
    else:
        sigma_min = float(la.svdvals(R, check_finite=False)[-1])
        sigma_method="smallest singular value from float64 SVD"
    primal_residual_penalty = float(la.norm(residual) / sigma_min)
    roundoff_guard = float(256 * np.finfo(float).eps * d * max(1.0, la.norm(X, "fro")))
    lower = float(eig_primal[0] - primal_residual_penalty - roundoff_guard)

    # Return to ORIGINAL equality coefficients, then repair PSD by a multiple of I.
    coeff = la.solve_triangular(R, zall[:m], lower=False, check_finite=False)
    z = M.T @ coeff
    Z = co.mat(z)
    mineig_z = float(la.eigvalsh(Z, subset_by_index=[0, 0], check_finite=False)[0])
    dual_guard = float(256 * np.finfo(float).eps * d * max(1.0, la.norm(Z, "fro")))
    shift = max(0.0, -mineig_z) + dual_guard
    trace_z = float(eye @ z)
    denominator = trace_z + d * shift
    upper = float((target @ coeff + d * shift) / denominator) if denominator > 0 else 1.0
    upper = min(1.0, upper)

    # Original feature contrast residual, with a scale-insensitive relative version.
    measurement = features @ x_primal
    contrast_resid = float(np.max(np.abs(measurement - np.mean(measurement))))
    feature_scale = max(1.0, float(la.norm(features, "fro") * la.norm(x_primal)))
    sign = 1 if lower > 0 else (-1 if upper < 0 else 0)
    out = {
        "d": d, "m": m, "backend": backend, "status": status,
        "tau_solver": tau_solver, "lower": lower, "upper": upper, "gap": upper-lower,
        "sign_from_numerical_bounds": sign, "zeta": C_STAR*d*tau_solver,
        "zeta_lower": C_STAR*d*lower, "zeta_upper": C_STAR*d*upper,
        "original_equality_residual_l2": float(la.norm(residual)),
        "original_contrast_residual_inf": contrast_resid,
        "relative_contrast_residual": contrast_resid / feature_scale,
        "trace_residual": float(abs(np.trace(X)-d)),
        "sigma_min_original_equalities": sigma_min,
        "sigma_min_method":sigma_method,
        "contrast_construction":"cumulative-sum Helmert formula" if fast else "explicit Helmert multiplication",
        "primal_residual_penalty": primal_residual_penalty,
        "primal_roundoff_guard_heuristic": roundoff_guard,
        "dual_min_eigenvalue_before_repair": mineig_z,
        "dual_psd_shift": shift, "dual_trace_before_repair": trace_z,
        "solver_primal_residual": solver_primal_residual,
        "solver_dual_residual": solver_dual_residual,
        "solver_objective_gap": abs(solver_obj_primal-solver_obj_dual),
        "iterations": iterations, "elapsed_seconds": time.perf_counter()-tic,
        "rigorous_interval_certificate": False,
    }
    if keep_vectors:
        out["X_primal"] = X
        out["dual_coefficients"] = coeff
        out["Z_repaired"] = (Z + shift*np.eye(d)) / denominator
    return out


if __name__ == "__main__":
    import json
    for d in (2, 4, 8, 16, 24, 32):
        m = max(1, round(d*(d+1)/4))
        f = generate_features(d, m, "R", [20261208, d])
        ans = solve_margin(f, d)
        print(json.dumps(ans), flush=True)
