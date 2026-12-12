"""Independent small-instance numerical reference using CVXPY and Clarabel.

This solves the original, unwhitened Gaussian ellipsoid problem.  It is intended
for cross-checking a fast solver on small instances, not for production Monte
Carlo throughput.  Reported classifications are numerical, not interval-arithmetic
or exact certificates.  An unclear signed margin always remains ``unknown``.

The optional dependencies are loaded only when ``reference_solve`` is called.
"""

from __future__ import annotations

import importlib
import math
import time


def _finite_float(value):
    if value is None:
        return None
    result = float(value)
    return result if math.isfinite(result) else None


def reference_solve(X, tol=1e-7, max_iter=300, cpu_threads=1):
    """Maximize t subject to x_i.T S x_i = 1 and S - t I >= 0.

    Returns a JSON-safe dict with ``status`` in feasible/infeasible/unknown,
    ``margin`` (the optimum t when available), residuals, and solver diagnostics.
    A non-optimal solve, missing optional dependency, or a margin too close to
    zero yields unknown.  Feasible classifications require a positive primal
    eigenvalue margin and small residual.  Infeasible classifications additionally
    check a negative dual bound; a small multiple of X.T @ X repairs numerical
    negative eigenvalues in the dual witness when X has full column rank.

    No whitening, point normalization, or large n-by-n matrix is used here.
    """
    tol = float(tol)
    if not math.isfinite(tol) or tol <= 0:
        raise ValueError("tol must be finite and positive")
    if int(max_iter) < 1:
        raise ValueError("max_iter must be positive")
    np = importlib.import_module("numpy")
    la = importlib.import_module("scipy.linalg")
    X = np.asarray(X, dtype=np.float64)
    if X.ndim != 2 or min(X.shape) < 1 or not np.isfinite(X).all():
        raise ValueError("X must be a nonempty finite n-by-d array")
    n, d = X.shape
    result = {
        "status": "unknown", "available": False,
        "method": "original-space CVXPY max-min-eigenvalue SDP / Clarabel",
        "classification_kind": "numerical_reference",
        "n": int(n), "d": int(d), "tolerance": tol,
        "margin": None, "elapsed_seconds": 0.0,
    }
    try:
        cp = importlib.import_module("cvxpy")
    except ImportError as exc:
        result["reason"] = "Optional dependency cvxpy is not installed"
        result["error"] = str(exc)
        return result
    if "CLARABEL" not in cp.installed_solvers():
        result["reason"] = "CVXPY is installed but the optional CLARABEL solver is unavailable"
        return result
    result["available"] = True
    result["cvxpy_version"] = str(cp.__version__)
    solver_tol = min(1e-9, tol / 100.0)
    result["solver_tolerance"] = solver_tol
    S = cp.Variable((d, d), symmetric=True)
    t = cp.Variable()
    equations = cp.sum(cp.multiply(X @ S, X), axis=1) == np.ones(n)
    cone = S - t * np.eye(d) >> 0
    problem = cp.Problem(cp.Maximize(t), [equations, cone])
    start = time.perf_counter()
    try:
        from .diagnostics import _cpu_thread_limit
        with _cpu_thread_limit(cpu_threads):
            problem.solve(
                solver="CLARABEL", max_iter=int(max_iter),
                tol_gap_abs=solver_tol, tol_gap_rel=solver_tol,
                tol_feas=solver_tol, verbose=False,
            )
    except Exception as exc:
        result["elapsed_seconds"] = float(time.perf_counter() - start)
        result["reason"] = "Reference solver raised an exception"
        result["error"] = {"type": type(exc).__name__, "message": str(exc)}
        return result
    result["elapsed_seconds"] = float(time.perf_counter() - start)
    result["solver_status"] = str(problem.status)
    result["margin"] = _finite_float(t.value)
    stats = problem.solver_stats
    result["solver_iterations"] = int(stats.num_iters) if stats.num_iters is not None else None
    result["solver_seconds"] = _finite_float(stats.solve_time)
    if problem.status != cp.OPTIMAL or result["margin"] is None or S.value is None:
        result["reason"] = "No optimal finite signed margin; no classification inferred from solver failure"
        return result
    candidate = np.asarray(S.value, dtype=np.float64)
    if not np.isfinite(candidate).all():
        result["reason"] = "Solver returned a nonfinite primal matrix"
        return result
    candidate = 0.5 * (candidate + candidate.T)
    eigenvalues = la.eigvalsh(candidate, check_finite=False)
    residual = (X @ candidate * X).sum(axis=1) - 1.0
    residual_inf = float(np.max(np.abs(residual)))
    lambda_min = float(eigenvalues[0])
    result["primal_min_eigenvalue"] = lambda_min
    result["equality_residual_inf"] = residual_inf
    result["cone_slack_min_eigenvalue"] = lambda_min - result["margin"]
    numerical_residual_limit = max(tol, 100.0 * solver_tol)
    result["reference_residual_limit"] = numerical_residual_limit
    if (result["margin"] > tol and lambda_min > tol
            and residual_inf <= numerical_residual_limit):
        result["status"] = "feasible"
        result["reason"] = "Positive primal margin with small original-space equality residual"
        return result
    if result["margin"] >= -tol:
        result["reason"] = "Margin is too close to zero or primal residual is too large"
        return result
    if equations.dual_value is None:
        result["reason"] = "Negative primal margin but no dual multiplier returned"
        return result
    y = np.asarray(equations.dual_value, dtype=np.float64).reshape(n)
    if not np.isfinite(y).all():
        result["reason"] = "Solver returned nonfinite dual multipliers"
        return result
    dual_matrix = X.T @ (y[:, None] * X)
    dual_matrix = 0.5 * (dual_matrix + dual_matrix.T)
    dual_eigenvalues = la.eigvalsh(dual_matrix, check_finite=False)
    raw_min = float(dual_eigenvalues[0])
    raw_bound = float(y.sum())
    result["dual_raw_bound"] = raw_bound
    result["dual_raw_min_eigenvalue"] = raw_min
    result["duality_gap"] = raw_bound - result["margin"]
    target_margin = tol * max(1.0, float(np.max(np.abs(dual_eigenvalues))))
    shift = 0.0
    if raw_min < 2.0 * target_margin:
        gram = X.T @ X
        gram_min = float(la.eigvalsh(gram, subset_by_index=[0, 0], check_finite=False)[0])
        result["gram_min_eigenvalue"] = gram_min
        if gram_min <= tol * max(1.0, float(np.linalg.norm(gram, ord=np.inf))):
            result["reason"] = "Negative margin but dual witness cannot be safely repaired at reference tolerance"
            return result
        shift = max(0.0, (2.0 * target_margin - raw_min) / gram_min)
        y = y + shift
        dual_matrix = X.T @ (y[:, None] * X)
        dual_matrix = 0.5 * (dual_matrix + dual_matrix.T)
    repaired_min = float(la.eigvalsh(dual_matrix, subset_by_index=[0, 0], check_finite=False)[0])
    repaired_bound = float(y.sum())
    result["dual_shift"] = float(shift)
    result["dual_repaired_bound"] = repaired_bound
    result["dual_repaired_min_eigenvalue"] = repaired_min
    if repaired_min > target_margin and repaired_bound < -tol:
        result["status"] = "infeasible"
        result["reason"] = "Negative optimal margin and positive-definite dual witness with negative coefficient sum"
    else:
        result["reason"] = "Negative primal margin but no clear dual margin at reference tolerance"
    return result
