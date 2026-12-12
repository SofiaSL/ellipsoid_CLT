"""Paired SDP capacities and their common conditional inverse-radius CDF.

Run from the project directory with python scripts/global_capacity.py OUTPUT.
The intervals on individual solves are floating-point primal and dual bounds.
"""

import argparse
import json
import math
import multiprocessing
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from scipy import linalg, special, stats
from threadpoolctl import threadpool_limits


def conditional_cdf(d, beta, theta, values):
    """Integrate the conditional radial density, comparing two quadrature orders."""
    m = len(beta)
    end = -1.0 / min(theta)
    edges = np.unique(np.clip([0.0, *values, end], 0.0, end))
    mid = (edges[:-1] + edges[1:]) / 2
    half = np.diff(edges) / 2
    weights = 1 / beta
    weights /= weights.sum()
    previous = None
    for order in (24, 48, 96, 192, 384):
        nodes, quadrature = special.roots_legendre(order)
        r = mid[:, None] + half[:, None] * nodes
        shifts = r[..., None] * theta
        log_volume = (m - 2) * np.log(r)
        log_coordinates = -(d + 1) * np.log1p(shifts).sum(axis=-1)
        # log(sum_i weights_i/(1+shifts_i)) with stable cancellation near zero.
        log_scale = -m * d * np.log1p((-shifts / (1 + shifts)) @ weights)
        log_mass = special.logsumexp(
            log_volume + log_coordinates + log_scale + np.log(quadrature), axis=1
        ) + np.log(half)
        total = special.logsumexp(log_mass)
        cumulative = np.r_[0.0, np.cumsum(np.exp(log_mass - total))]
        result = cumulative[np.searchsorted(edges, np.clip(values, 0.0, end))]
        if (
            previous is not None
            and max(np.max(abs(result - previous[0])), abs(total - previous[1])) < 2e-9
        ):
            return np.clip(result, 0.0, 1.0)
        previous = result, total
    raise ArithmeticError("conditional density quadrature did not converge")


def capacity(rows, theta, raw_scale, tolerance, max_steps):
    """Douglas–Rachford iteration with feasible repairs for both capacity bounds."""
    m, d, _ = rows.shape
    ii, jj = np.triu_indices(d)
    scale = np.where(ii == jj, 1.0, math.sqrt(2))
    design = rows[:, ii, jj] * scale
    anchor = (ii == jj) / d

    def matrix(v):
        result = np.empty((d, d))
        result[ii, jj] = result[jj, ii] = v / scale
        return result

    # Reflect theta to +/- the first axis. The other m-1 constraints are fixed.
    u = theta.copy()
    u[0] += math.copysign(1.0, theta[0])
    u /= np.linalg.norm(u)
    rotated = design - 2 * np.outer(u, u @ design)
    basis, triangular = linalg.qr(rotated[1:].T, mode="economic")
    objective = theta @ design
    tangent = objective - basis @ (basis.T @ objective)
    # Supplied by a signed combination in theta-perp with weights of sum one.
    # Its strict positivity both bounds the slice and forces a positive common
    # raw level for every nonzero PSD common-level witness.
    pd_normal = basis @ (basis.T @ anchor)
    if np.linalg.eigvalsh(matrix(pd_normal))[0] <= 1e-7:
        # Projection of I need not be the most positive normal. Intersect the
        # normal subspace with X >= I/d, then normalize the successful iterate.
        search = anchor.copy()
        for _ in range(1200):
            pd_normal = basis @ (basis.T @ search)
            if np.linalg.eigvalsh(matrix(pd_normal))[0] > 1e-7:
                break
            eigen, vectors = np.linalg.eigh(matrix(2 * pd_normal - search))
            cone = (vectors * np.maximum(eigen, 1 / d)) @ vectors.T
            search += 1.65 * (cone[ii, jj] * scale - pd_normal)
    if pd_normal @ anchor > 0:
        pd_normal /= pd_normal @ anchor
    pd_floor = np.linalg.eigvalsh(matrix(pd_normal))[0]
    if pd_floor <= 1e-7:
        return dict(
            lower=0.0,
            upper=None,
            steps=0,
            raw="unknown",
            reason="no positive slice normal recovered",
        )
    step_size = 1.0 / np.linalg.norm(tangent)
    state = anchor.copy()
    lower, upper = 0.0, math.inf
    primal = anchor.copy()
    dual = None
    for iteration in range(1, max_steps + 1):
        normal = basis @ (basis.T @ (state - anchor))
        x = state - normal
        if iteration % 16 == 0 or iteration == max_steps:
            xm = matrix(x)
            floor = np.linalg.eigvalsh(xm)[0]
            fraction = 1 / (1 + d * max(0.0, 1e-10 - floor))
            candidate = anchor + fraction * (x - anchor)
            lo = float(objective @ (candidate - anchor))
            if lo > lower:
                lower, primal = lo, candidate
            z = normal / step_size - tangent
            repair = max(0.0, 1e-9 - np.linalg.eigvalsh(matrix(z))[0]) / pd_floor
            corrected = z + repair * pd_normal
            hi = float(corrected @ anchor)
            if hi < upper:
                upper = hi
                coeff = linalg.solve_triangular(
                    triangular, basis.T @ (corrected + objective)
                )
                coef_rot = np.r_[0.0, coeff]
                dual = coef_rot - 2 * u * (u @ coef_rot) - theta
            if upper - lower <= tolerance:
                break
        values, vectors = np.linalg.eigh(matrix(2 * x - state + step_size * tangent))
        psd = (vectors * np.maximum(values, 0.0)) @ vectors.T
        state += 1.65 * (psd[ii, jj] * scale - x)

    raw = raw_scale[:, None, None] * rows
    w = 1 / raw_scale
    deviation = w / w.mean() - 1
    rho = np.linalg.norm(deviation)
    raw_status = "unknown"
    # Check both final witnesses using the original matrices separately from the
    # QR equations used to search for them.
    primal_matrix = matrix(primal)
    primal_error = np.max(
        abs(np.einsum("nij,ij->n", rows, primal_matrix) - (1 + lower * theta))
    )
    dual_matrix = np.einsum("n,nij->ij", dual, rows)
    dual_floor = np.linalg.eigvalsh(dual_matrix)[0]
    if (
        primal_error > 1e-7
        or np.linalg.eigvalsh(primal_matrix)[0] < -1e-8
        or abs(theta @ dual + 1) > 1e-7
        or abs(dual.sum() - upper) > 1e-7
        or dual_floor < -1e-8
        or lower > upper + 1e-7
    ):
        raise ArithmeticError("invalid primal or dual SDP witness")
    if rho <= lower and lower > 0:
        witness = w.mean() * matrix(anchor + (rho / lower) * (primal - anchor))
        if (
            np.linalg.eigvalsh(witness)[0] < -1e-8
            or np.max(abs(np.einsum("nij,ij->n", raw, witness) - 1)) > 1e-7
        ):
            raise ArithmeticError("invalid original feasible witness")
        raw_status = "feasible"
    elif rho > upper:
        raw_weight = w * dual
        if (
            raw_weight.sum() >= 0
            or np.linalg.eigvalsh(np.einsum("n,nij->ij", raw_weight, raw))[0] < -1e-8
        ):
            raise ArithmeticError("invalid original infeasible witness")
        raw_status = "infeasible"
    return dict(
        lower=lower,
        upper=upper,
        raw=raw_status,
        steps=iteration,
        primal_residual=float(primal_error),
        dual_floor=float(dual_floor),
    )


def gaussian_gram_design(noise, p_squared, p_dot_q, q_squared):
    """Return an equivalent normalized design from three Gram entries and iid H⁰.

    In canonical row coordinates p=h*e and q=a*e + length*v. The linear
    transform sends p to the all-ones vector and q to v, and fixes the
    orthogonal complement. The capacity uses the unit direction v.
    """
    m, d, _ = noise.shape
    e = np.full(m, 1 / math.sqrt(m))
    v = np.zeros(m)
    v[:2] = np.array([1.0, -1.0]) / math.sqrt(2)
    h = math.sqrt(p_squared)
    a = p_dot_q / h
    length = math.sqrt(q_squared - a * a)
    along_e = np.einsum("n,nij->ij", e, noise)
    along_v = np.einsum("n,nij->ij", v, noise)
    e_change = (math.sqrt(m) / h - 1) * along_e - a * math.sqrt(m) / (
        length * h
    ) * along_v
    v_change = (1 / length - 1) * along_v
    rows = np.eye(d) + noise + e[:, None, None] * e_change + v[:, None, None] * v_change
    return rows, v


def trial(job):
    d, offset, rep, seed, tolerance, steps = job
    m = round(d * (d + 1) / 4 - (16 / (9 * math.pi**2) + offset) * d)
    if not 2 <= m < d * (d + 1) // 2:
        raise ValueError("sample count outside the supported range")
    with threadpool_limits(limits=1):
        rng = np.random.default_rng([seed, d, m, rep])
        R, ghost = rng.chisquare(d, (2, m))
        w = d / R
        direction = w / w.mean() - 1
        direction -= direction.mean()
        rho = np.linalg.norm(direction)
        theta = direction / rho
        beta = R / (R + ghost)
        u = rng.normal(size=(m, d))
        u /= np.linalg.norm(u, axis=1)[:, None]
        true = d * u[:, :, None] * u[:, None, :]
        noise = rng.normal(size=(m, d, d))
        h = (noise + noise.transpose(0, 2, 1)) / 2
        h -= (h.trace(axis1=1, axis2=2) / d)[:, None, None] * np.eye(d)
        proxy = np.eye(d) + np.sqrt(2 * ghost / R)[:, None, None] * h
        fits = [capacity(A, theta, R / d, tolerance, steps) for A in (true, proxy)]
        values = [rho]
        for model in fits:
            values.extend(
                [model["lower"], math.inf if model["upper"] is None else model["upper"]]
            )
        pit, t_lo, t_hi, j_lo, j_hi = conditional_cdf(d, beta, theta, values)
        return dict(
            d=d,
            offset=offset,
            m=m,
            rep=rep,
            true=fits[0],
            one_leg=fits[1],
            rho=float(rho),
            radial_pit=float(pit),
            contrast_lower=float(t_lo - j_hi),
            contrast_upper=float(t_hi - j_lo),
        )


def summarize(rows):
    groups = []
    for d, offset in sorted({(r["d"], r["offset"]) for r in rows}):
        cell = [r for r in rows if (r["d"], r["offset"]) == (d, offset)]
        lo = np.array([r["contrast_lower"] for r in cell])
        hi = np.array([r["contrast_upper"] for r in cell])
        # Use separate one-sided t bounds for bounded numerical uncertainty.
        factor = stats.t.ppf(0.975, len(cell) - 1) / math.sqrt(len(cell))
        raw_bounds = [
            (
                int(r["true"]["raw"] == "feasible")
                - int(r["one_leg"]["raw"] != "infeasible"),
                int(r["true"]["raw"] != "infeasible")
                - int(r["one_leg"]["raw"] == "feasible"),
            )
            for r in cell
        ]
        groups.append(
            dict(
                d=d,
                m=cell[0]["m"],
                offset=offset,
                pairs=len(cell),
                estimate=float((lo.mean() + hi.mean()) / 2),
                numerical_bracket=[float(lo.mean()), float(hi.mean())],
                approx_pointwise_95=[
                    float(lo.mean() - factor * lo.std(ddof=1)),
                    float(hi.mean() + factor * hi.std(ddof=1)),
                ],
                raw_gap_bracket=np.mean(raw_bounds, axis=0).tolist(),
                ambiguous_raw_pairs=sum(a != b for a, b in raw_bounds),
                max_capacity_bracket=max(
                    (
                        model["upper"] - model["lower"]
                        for r in cell
                        for model in (r["true"], r["one_leg"])
                        if model["upper"] is not None
                    ),
                    default=None,
                ),
                missing_bounds=sum(
                    model["upper"] is None
                    for r in cell
                    for model in (r["true"], r["one_leg"])
                ),
            )
        )
    pit = stats.kstest([r["radial_pit"] for r in rows], "uniform")
    return dict(
        cells=groups, radial_pit_ks=float(pit.statistic), radial_pit_p=float(pit.pvalue)
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--dimensions", type=int, nargs="+", default=[16, 24])
    parser.add_argument("--offsets", type=float, nargs="+", default=[-0.4, 0.0, 0.4])
    parser.add_argument("--pairs", type=int, default=100)
    parser.add_argument("--seed", type=int, default=547231)
    parser.add_argument("--tolerance", type=float, default=0.001)
    parser.add_argument("--steps", type=int, default=1600)
    parser.add_argument("--workers", type=int, default=8)
    args = parser.parse_args()
    if (
        args.pairs < 2
        or min(args.dimensions) < 2
        or args.steps < 16
        or args.tolerance <= 0
        or len(set(args.offsets)) != len(args.offsets)
    ):
        parser.error("invalid experiment settings")
    for d in args.dimensions:
        counts = [
            round(d * (d + 1) / 4 - (16 / (9 * math.pi**2) + a) * d)
            for a in args.offsets
        ]
        if len(set(counts)) != len(counts):
            parser.error("two offsets round to the same row count")
    args.output.mkdir(exist_ok=True, parents=True)
    config = dict(vars(args))
    del config["output"]
    with (args.output / "trials.jsonl").open("x") as fh:
        jobs = [
            (d, a, r, args.seed, args.tolerance, args.steps)
            for r in range(args.pairs)
            for d in args.dimensions
            for a in args.offsets
        ]
        with ProcessPoolExecutor(
            args.workers, mp_context=multiprocessing.get_context("spawn")
        ) as pool:
            rows = []
            for row in pool.map(trial, jobs):
                rows.append(row)
                fh.write(json.dumps(row, allow_nan=False) + "\n")
                fh.flush()
    result = dict(config=config, **summarize(rows))
    (args.output / "summary.json").write_text(
        json.dumps(result, indent=2, allow_nan=False) + "\n"
    )


if __name__ == "__main__":
    main()
