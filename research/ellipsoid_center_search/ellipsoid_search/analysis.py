"""Inference for independent ellipsoid-fitting feasibility experiments.

Unknown outcomes are retained.  A dimension with any unresolved outcome is not
given a primary probit fit: dropping slow or ambiguous instances can move the
estimated transition.  All reported confidence intervals are approximate
sampling intervals, not bounds on model error or finite-size extrapolation.

Only NumPy and SciPy are required.  This module does not run an SDP solver.
"""

from __future__ import annotations

from collections import defaultdict
import math
from typing import Any, Iterable

import numpy as np
from scipy.optimize import minimize
from scipy.special import log_ndtr, ndtr, ndtri, xlogy
from scipy.stats import chi2


_STATUSES = frozenset(("feasible", "infeasible", "unknown"))
_Z95 = 1.959963984540054
_LOG_2PI = math.log(2.0 * math.pi)


def wilson_interval(successes: int, total: int, z: float = _Z95) -> list[float]:
    """Two-sided pointwise Wilson interval for a binomial proportion."""
    if total < 1 or successes < 0 or successes > total:
        raise ValueError("Need 0 <= successes <= total and total >= 1")
    p = successes / total
    den = 1.0 + z * z / total
    middle = (p + z * z / (2.0 * total)) / den
    half = z / den * math.sqrt(p * (1.0 - p) / total + z * z / (4.0 * total**2))
    return [max(0.0, middle - half), min(1.0, middle + half)]


def _canonical_trials(records: Iterable[dict[str, Any]]) -> tuple[list[dict], int]:
    """Use the last version of each trial, without counting retries as samples."""
    by_id: dict[str, dict] = {}
    duplicates = 0
    for record in records:
        if record.get("type") != "trial":
            continue
        if "trial_id" not in record:
            raise ValueError("Every trial must have a unique, reproducible trial_id")
        item = dict(record)
        item["d"], item["n"] = int(item["d"]), int(item["n"])
        if item["d"] < 1 or item["n"] < 0:
            raise ValueError("Trial dimensions must satisfy d >= 1 and n >= 0")
        if item.get("status") not in _STATUSES:
            raise ValueError(f"Unrecognized trial status: {item.get('status')!r}")
        key = str(item["trial_id"])
        old = by_id.get(key)
        if old is not None:
            duplicates += 1
            if (old["d"], old["n"]) != (item["d"], item["n"]):
                raise ValueError(f"Trial ID reused for different dimensions: {key}")
            decided = {old["status"], item["status"]} - {"unknown"}
            if len(decided) > 1:
                raise ValueError(f"Conflicting feasible/infeasible results for trial {key}")
            # A later failed retry must not erase a previous checked decision.
            if old["status"] != "unknown" and item["status"] == "unknown":
                continue
        by_id[key] = item
    return list(by_id.values()), duplicates


def _grid_rows(trials: list[dict]) -> dict[int, list[dict]]:
    groups: dict[tuple[int, int], dict[str, int]] = defaultdict(
        lambda: {"feasible": 0, "infeasible": 0, "unknown": 0}
    )
    for trial in trials:
        groups[(trial["d"], trial["n"])][trial["status"]] += 1
    by_d: dict[int, list[dict]] = defaultdict(list)
    for (d, n), counts in sorted(groups.items()):
        total = sum(counts.values())
        feasible, unknown = counts["feasible"], counts["unknown"]
        low = wilson_interval(feasible, total)[0]
        high = wilson_interval(feasible + unknown, total)[1]
        by_d[d].append(
            {
                "d": d,
                "n": n,
                "t": (n - d * d / 4.0) / d,
                **counts,
                "total": total,
                "empirical_probability_bounds": [feasible / total, (feasible + unknown) / total],
                "probability_interval_95_approx": [low, high],
            }
        )
    return dict(by_d)


def _objective(theta: np.ndarray, x: np.ndarray, yes: np.ndarray, no: np.ndarray):
    """Negative log likelihood, gradient, and observed Hessian.

    theta = (beta, log(sigma)), z = (beta-x)/sigma.  Normalization by d
    avoids poor scaling when a center of order d**2 is fitted at width d.
    """
    beta, log_sigma = theta
    inv_sigma = math.exp(-float(log_sigma))
    z = (beta - x) * inv_sigma
    log_p, log_q = log_ndtr(z), log_ndtr(-z)
    log_phi = -0.5 * z * z - 0.5 * _LOG_2PI
    r_plus = np.exp(log_phi - log_p)
    r_minus = np.exp(log_phi - log_q)
    first = yes * r_plus - no * r_minus
    curvature = yes * r_plus * (z + r_plus) + no * r_minus * (r_minus - z)
    value = -float(yes @ log_p + no @ log_q)
    gradient = np.array([-first.sum() * inv_sigma, first @ z])
    h00 = float(curvature.sum() * inv_sigma**2)
    h01 = float((-curvature @ z + first.sum()) * inv_sigma)
    h11 = float(curvature @ (z * z) - first @ z)
    hessian = np.array([[h00, h01], [h01, h11]])
    return value, gradient, hessian


def _fit_counts(
    d: int,
    rows: list[dict],
    continuity_correction: float,
    *,
    minimum_mixed_groups: int = 3,
) -> dict:
    """Fit a probit curve with both center and width free."""
    if any(row["unknown"] for row in rows):
        return {
            "status": "withheld_unknown_outcomes",
            "reason": "Unresolved trials can be selected by solver difficulty; no complete-case fit is reported.",
        }
    if len(rows) < 3:
        return {"status": "insufficient_grid", "reason": "Use at least three distinct sample sizes n."}
    mixed = sum(row["feasible"] > 0 and row["infeasible"] > 0 for row in rows)
    if mixed < minimum_mixed_groups:
        return {
            "status": "insufficient_transition_coverage",
            "mixed_grid_points": mixed,
            "reason": f"Require at least {minimum_mixed_groups} n values with both outcomes for stable center-and-width inference.",
        }
    n = np.array([row["n"] for row in rows], dtype=float)
    yes = np.array([row["feasible"] for row in rows], dtype=float)
    no = np.array([row["infeasible"] for row in rows], dtype=float)
    total = yes + no
    x = (n - continuity_correction - d * d / 4.0) / d
    span = max(float(np.ptp(x)), 1.0 / d)
    z_initial = ndtri((yes + 0.5) / (total + 1.0))
    design = np.column_stack((np.ones(len(x)), x))
    initial_coef = np.linalg.lstsq(design * np.sqrt(total[:, None]), z_initial * np.sqrt(total), rcond=None)[0]
    if initial_coef[1] < -1e-7:
        initial_sigma = float(np.clip(-1.0 / initial_coef[1], span / 100.0, span * 100.0))
        initial_beta = float(-initial_coef[0] / initial_coef[1])
    else:
        initial_sigma = max(span / 2.0, 0.1)
        initial_beta = float(np.median(x))
    bounds = [
        (float(x.min() - 10.0 * span), float(x.max() + 10.0 * span)),
        (math.log(span / 10000.0), math.log(span * 10000.0)),
    ]

    def objective(theta):
        value, grad, _ = _objective(theta, x, yes, no)
        return value, grad

    starts = [
        np.array([initial_beta, math.log(initial_sigma)]),
        np.array([float(np.median(x)), math.log(max(span / 2.0, 0.1))]),
    ]
    solutions = [
        minimize(objective, start, jac=True, method="L-BFGS-B", bounds=bounds,
                 options={"ftol": 1e-13, "gtol": 1e-8, "maxiter": 1000})
        for start in starts
    ]
    opt = min(solutions, key=lambda result: float(result.fun))
    theta = np.asarray(opt.x)
    value, grad, hessian = _objective(theta, x, yes, no)
    boundary = any(abs(theta[i] - bound) <= 1e-6 * (1.0 + abs(bound)) for i, pair in enumerate(bounds) for bound in pair)
    eigenvalues = np.linalg.eigvalsh(hessian)
    condition = float(np.linalg.cond(hessian))
    converged = bool(opt.success or np.linalg.norm(grad, ord=np.inf) <= 1e-5)
    if (not converged or boundary or eigenvalues[0] <= 0.0 or condition > 1e10):
        return {
            "status": "unstable_fit",
            "reason": "The likelihood optimum is unconverged, at a numerical boundary, or poorly identified.",
            "optimizer_message": str(opt.message),
            "gradient_inf_norm": float(np.linalg.norm(grad, ord=np.inf)),
            "hessian_condition": condition if math.isfinite(condition) else None,
            "boundary": boundary,
        }
    covariance = np.linalg.inv(hessian)
    beta, log_sigma = map(float, theta)
    sigma = math.exp(log_sigma)
    beta_se = math.sqrt(float(covariance[0, 0]))
    log_sigma_se = math.sqrt(float(covariance[1, 1]))
    sigma_se = sigma * log_sigma_se
    p = ndtr((beta - x) / sigma)
    empirical = yes / total
    saturated = float(np.sum(xlogy(yes, empirical) + xlogy(no, 1.0 - empirical)))
    deviance = max(0.0, 2.0 * (saturated + value))
    dof = len(rows) - 2
    fit_pvalue = float(chi2.sf(deviance, dof))
    warnings = []
    if fit_pvalue < 0.01:
        warnings.append("Probit lack-of-fit diagnostic is small; the fitted center can depend on the chosen curve family.")
    if min(p) > 0.2 or max(p) < 0.8:
        warnings.append("The grid does not span both shoulders of the transition; widen it before extrapolating.")
    if any(min(row["feasible"], row["infeasible"]) < 5 for row in rows):
        warnings.append("Some cells have fewer than five observations of one outcome; asymptotic fit diagnostics can be inaccurate.")
    return {
        "status": "ok",
        "d": d,
        "sample_count": int(total.sum()),
        "grid_points": len(rows),
        "mixed_grid_points": mixed,
        "center": d * d / 4.0 + beta * d,
        "center_se": d * beta_se,
        "center_interval_95_approx": [d * d / 4.0 + d * (beta - _Z95 * beta_se), d * d / 4.0 + d * (beta + _Z95 * beta_se)],
        "beta": beta,
        "beta_se": beta_se,
        "beta_interval_95_approx": [beta - _Z95 * beta_se, beta + _Z95 * beta_se],
        "width": sigma * d,
        "width_over_d": sigma,
        "width_over_d_se": sigma_se,
        "width_over_d_interval_95_approx": [math.exp(log_sigma - _Z95 * log_sigma_se), math.exp(log_sigma + _Z95 * log_sigma_se)],
        "cov_beta_log_width": covariance.tolist(),
        "continuity_correction": continuity_correction,
        "deviance": deviance,
        "deviance_dof": dof,
        "lack_of_fit_pvalue_approx": fit_pvalue,
        "hessian_condition": condition,
        "gradient_inf_norm": float(np.linalg.norm(grad, ord=np.inf)),
        "fitted_probabilities": [{"n": int(ni), "p": float(pi)} for ni, pi in zip(n, p)],
        "warnings": warnings,
    }


def _bootstrap_fit(d: int, rows: list[dict], correction: float, count: int, rng) -> dict:
    estimates = []
    for _ in range(count):
        resampled = []
        for row in rows:
            trial = dict(row)
            trial["feasible"] = int(rng.binomial(row["total"], row["feasible"] / row["total"]))
            trial["infeasible"] = row["total"] - trial["feasible"]
            resampled.append(trial)
        fit = _fit_counts(d, resampled, correction, minimum_mixed_groups=2)
        if fit["status"] == "ok":
            estimates.append((fit["beta"], fit["width_over_d"]))
    result = {"requested": count, "successful": len(estimates), "method": "Independent within-n nonparametric bootstrap of binary outcomes."}
    if len(estimates) >= max(20, math.ceil(0.9 * count)):
        array = np.array(estimates)
        result["beta_interval_95_approx"] = np.quantile(array[:, 0], [0.025, 0.975]).tolist()
        result["width_over_d_interval_95_approx"] = np.quantile(array[:, 1], [0.025, 0.975]).tolist()
    else:
        result["warning"] = "Too few stable bootstrap fits; percentile intervals are withheld."
    if count < 200:
        result["small_bootstrap_warning"] = "Fewer than 200 resamples gives a rough percentile interval."
    return result


def _finite_size_regression(fits: list[dict], field: str, se_field: str, degree: int) -> dict:
    """Weighted regression on scaled powers of 1/d, including residual dof."""
    minimum = degree + 2
    if len(fits) < minimum:
        return {"status": "insufficient_dimensions", "required": minimum, "available": len(fits)}
    d = np.array([fit["d"] for fit in fits], dtype=float)
    y = np.array([fit[field] for fit in fits], dtype=float)
    se = np.array([fit[se_field] for fit in fits], dtype=float)
    if np.any(se <= 0.0) or not np.all(np.isfinite(se)):
        return {"status": "invalid_standard_errors"}
    d_ref = float(np.min(d))
    x = d_ref / d
    matrix = np.column_stack([x**power for power in range(degree + 1)])
    scaled_matrix = matrix / se[:, None]
    coef, _, rank, singular = np.linalg.lstsq(scaled_matrix, y / se, rcond=None)
    if rank < degree + 1 or singular[0] / singular[-1] > 1e8:
        return {"status": "ill_conditioned_extrapolation"}
    covariance = np.linalg.inv(scaled_matrix.T @ scaled_matrix)
    residual = (y - matrix @ coef) / se
    chisq = float(residual @ residual)
    dof = len(fits) - degree - 1
    residual_scale = max(1.0, chisq / dof)
    conditional_se = math.sqrt(float(covariance[0, 0]))
    inflated_se = conditional_se * math.sqrt(residual_scale)
    powers = np.array([d_ref**power for power in range(degree + 1)])
    unscaled_coef = coef * powers
    return {
        "status": "ok",
        "model": " + ".join(["limit"] + [f"a{power}/d^{power}" for power in range(1, degree + 1)]),
        "dimensions": d.astype(int).tolist(),
        "limit": float(coef[0]),
        "limit_se_conditional": conditional_se,
        "limit_se_residual_inflated": inflated_se,
        "limit_interval_95_approx": [float(coef[0] - _Z95 * inflated_se), float(coef[0] + _Z95 * inflated_se)],
        "coefficients_in_powers_of_inverse_d": unscaled_coef.tolist(),
        "chi_square": chisq,
        "degrees_of_freedom": dof,
        "residual_variance_inflation": residual_scale,
        "condition_number": float(singular[0] / singular[-1]),
        "warning": "Conditional on this finite-size ansatz; the interval does not bound unmodeled finite-size corrections.",
    }


def _extrapolations(fits: list[dict]) -> dict:
    fits = sorted((fit for fit in fits if fit["status"] == "ok"), key=lambda fit: fit["d"])
    result = {}
    for label, field, se_field in (("beta", "beta", "beta_se"), ("width_over_d", "width_over_d", "width_over_d_se")):
        result[label] = {
            "linear_inverse_d": _finite_size_regression(fits, field, se_field, 1),
            "quadratic_inverse_d": _finite_size_regression(fits, field, se_field, 2),
            "linear_inverse_d_drop_smallest": _finite_size_regression(fits[1:], field, se_field, 1),
        }
    return result


def _threshold_summaries(records: Iterable[dict], bootstrap: int, rng) -> list[dict]:
    """Bounds remain valid when stopping/unknown outcomes depend on instance difficulty."""
    unique = {}
    for record in records:
        if record.get("type") != "threshold":
            continue
        d, lo, hi = int(record["d"]), int(record["lo"]), int(record["hi"])
        if d < 1 or lo < 0 or hi < lo:
            raise ValueError("Threshold intervals must satisfy d >= 1 and 0 <= lo <= hi")
        if "trial_id" in record:
            key = (d, str(record["trial_id"]))
        elif "rep" in record:
            key = (d, str(record.get("seed", "")), int(record["rep"]))
        else:
            raise ValueError("Every threshold replicate needs trial_id or rep")
        if key in unique:
            old_d, old_lo, old_hi = unique[key]
            lo, hi = max(old_lo, lo), min(old_hi, hi)
            if hi < lo:
                raise ValueError(f"Contradictory threshold brackets for {key}")
        unique[key] = (d, lo, hi)
    groups = defaultdict(list)
    for d, lo, hi in unique.values():
        groups[d].append((lo, hi))
    results = []
    for d, intervals in sorted(groups.items()):
        values = np.asarray(intervals, dtype=float)
        normalized = (values - d * d / 4.0) / d
        count = len(values)
        mean = normalized.mean(axis=0)
        width = normalized[:, 1] - normalized[:, 0]
        result = {
            "d": d,
            "replicates": count,
            "mean_threshold_bounds": values.mean(axis=0).tolist(),
            "mean_beta_bounds": mean.tolist(),
            "mean_bracket_width_over_d": float(width.mean()),
            "max_bracket_width_over_d": float(width.max()),
            "exact_thresholds": int(np.sum(values[:, 0] == values[:, 1])),
            "empirical_quantile_beta_bounds": {
                str(q): np.quantile(normalized, q, axis=0, method="inverted_cdf").tolist()
                for q in (0.1, 0.5, 0.9)
            },
            "inference_status": "wide_intervals" if np.max(width) > 0.1 else ("too_few_replicates" if count < 30 else "bounded_mean_estimate"),
            "warning": "These are bounds from every replicate, including unresolved cases. A threshold mean and a probit center need not agree at finite d.",
        }
        if count >= 2:
            se = np.std(normalized, axis=0, ddof=1) / math.sqrt(count)
            result["mean_beta_interval_95_approx"] = [float(mean[0] - _Z95 * se[0]), float(mean[1] + _Z95 * se[1])]
            result["interval_method"] = "Normal approximation for both endpoint means with Bonferroni one-sided 97.5% bounds; not a finite-sample guarantee."
        if bootstrap > 0 and count >= 2:
            means = np.empty((bootstrap, 2))
            for index in range(bootstrap):
                sample = rng.integers(0, count, size=count)
                means[index] = normalized[sample].mean(axis=0)
            result["bootstrap_mean_beta_interval_95_approx"] = [float(np.quantile(means[:, 0], 0.025)), float(np.quantile(means[:, 1], 0.975))]
        results.append(result)
    return results


def summarize(
    records: Iterable[dict[str, Any]],
    bootstrap: int = 0,
    seed: int = 0,
    continuity_correction: float = 0.5,
) -> dict[str, Any]:
    """Return a JSON-serializable report from a search journal.

    Feasibility trials must be independent between (d, n, replicate).  A trial's
    status must mean numerically checked feasible/infeasible, or unknown.
    Repeated trial_ids are retries, not new independent observations.

    The probit model is p_d(n) = Phi((c_d - (n-correction))/s_d).  With correction
    0.5, c_d is a latent integer-threshold center and the fitted 50% point in n
    is c_d+0.5.  Changing this convention shifts c_d by a constant, hence beta_d
    by a term of order 1/d; it does not establish an order-one theoretical term.
    """
    if bootstrap < 0:
        raise ValueError("bootstrap must be nonnegative")
    if not math.isfinite(continuity_correction):
        raise ValueError("continuity_correction must be finite")
    records = list(records)
    trials, duplicates = _canonical_trials(records)
    groups = _grid_rows(trials)
    rng = np.random.default_rng(seed)
    dimensions = []
    fits = []
    for d, rows in sorted(groups.items()):
        fit = _fit_counts(d, rows, continuity_correction)
        if bootstrap and fit["status"] == "ok":
            fit["bootstrap"] = _bootstrap_fit(d, rows, continuity_correction, bootstrap, rng)
        dimensions.append({"d": d, "grid": rows, "fit": fit})
        fits.append(fit)
    result = {
        "schema_version": 1,
        "trial_count": len(trials),
        "retry_records_not_counted_as_samples": duplicates,
        "model": "p_d(n) = Phi((c_d - (n - continuity_correction))/s_d)",
        "center_parameter": "beta_d = (c_d - d^2/4)/d",
        "width_parameter": "s_d/d",
        "continuity_correction": continuity_correction,
        "dimensions": dimensions,
        "finite_size_models": _extrapolations(fits),
        "thresholds": _threshold_summaries(records, bootstrap, rng),
        "warnings": [
            "No Gaussian CLT, limiting center, or limiting width is assumed or proved by this analysis.",
            "All sampling intervals are approximate and pointwise; they exclude solver error, model misspecification, and finite-size extrapolation bias.",
            "Unknown outcomes are never counted as infeasible and never discarded for the primary dimension-level fit.",
            "Distinct trial_ids must represent independent random point clouds. Shared-prefix probes require threshold-level analysis, not independent Bernoulli inference.",
            "Fixed-sample confidence intervals are not valid for arbitrary precision-based optional stopping; use a predetermined production sample count or a confidence-sequence analysis.",
        ],
    }
    return result
