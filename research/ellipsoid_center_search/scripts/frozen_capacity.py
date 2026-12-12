"""Conditional angular capacity comparisons with independent replicated angles.

Two equal groups are sampled per model, sharing one set of beta radial weights
and the direction theta. All distances are reported on the sqrt(d) scale.
"""

import argparse
import json
import math
import multiprocessing
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from scipy import stats
from threadpoolctl import threadpool_limits

from global_capacity import capacity, conditional_cdf, gaussian_gram_design


def conditional_distances(true, proxy, d):
    t, j = np.asarray(true), np.asarray(proxy)

    def w1(x, y):
        return np.mean(np.abs(np.sort(x) - np.sort(y)))

    between = np.mean([w1(x, y) for x in t for y in j])
    t_baseline, j_baseline = w1(*t), w1(*j)
    x, y = t.ravel(), j.ravel()

    def within(sample):
        return np.sum(abs(sample[:, None] - sample)) / (len(sample) * (len(sample) - 1))

    integrated = np.mean(abs(x[:, None] - y)) - (within(x) + within(y)) / 2
    return {
        k: math.sqrt(d) * float(v)
        for k, v in dict(
            between_w1=between,
            true_split_w1=t_baseline,
            proxy_split_w1=j_baseline,
            excess_w1=between - (t_baseline + j_baseline) / 2,
            cdf_squared_integral=integrated,
            mean_difference=np.mean(x) - np.mean(y),
        ).items()
    }


def conditional_fit_gaps(d, beta, theta, bounds):
    """Estimate the signed conditional fit gap and its square without squaring noise."""
    values = np.asarray(bounds)
    cdf = conditional_cdf(d, beta, theta, values.ravel()).reshape(values.shape)
    lower = cdf[:, 0] - cdf[:, 3]
    upper = cdf[:, 1] - cdf[:, 2]
    difference = (lower + upper) / 2
    n = len(difference)
    # Across distinct angular pairs the product has expectation delta(B,theta)^2.
    squared = (difference.sum() ** 2 - difference @ difference) / (n * (n - 1))
    return dict(
        fit_gap=float(np.mean(difference)),
        squared_fit_gap=float(squared),
        radial_score_error=float(np.mean(upper - lower) / 2),
    )


def frozen_background(job):
    d, offset, background, group_size, seed, tol, steps = job
    m = round(d * (d + 1) / 4 - (16 / (9 * math.pi**2) + offset) * d)
    rng = np.random.default_rng([seed, d, m, background])
    R, ghost = rng.chisquare(d, (2, m))
    w = d / R
    theta = w / w.mean() - 1
    theta -= theta.mean()
    theta /= np.linalg.norm(theta)
    b = np.sqrt(2 * ghost / R)
    p, q = 1 / b, theta / b
    gram = (float(p @ p), float(p @ q), float(q @ q))
    samples = []
    with threadpool_limits(limits=1):
        for i in range(2 * group_size):
            u = rng.normal(size=(m, d))
            u /= np.linalg.norm(u, axis=1)[:, None]
            t = capacity(d * u[:, :, None] * u[:, None, :], theta, R / d, tol, steps)
            noise = rng.normal(size=(m, d, d))
            h = (noise + noise.transpose(0, 2, 1)) / 2
            h -= (h.trace(axis1=1, axis2=2) / d)[:, None, None] * np.eye(d)
            rows, axis = gaussian_gram_design(h, *gram)
            j = capacity(rows, axis, 1 / (1 + 0.5 * axis), tol, steps)
            samples.append([t["lower"], t["upper"], j["lower"], j["upper"]])
    result = dict(
        d=d,
        offset=offset,
        m=m,
        background=background,
        gram=gram,
        angles_per_group=group_size,
        capacity_bounds=samples,
    )
    if any(x is None for row in samples for x in row):
        result.update(complete=False)
    else:
        values = np.array(samples)
        true = values[:, :2].mean(axis=1).reshape(2, group_size)
        proxy = values[:, 2:].mean(axis=1).reshape(2, group_size)
        result.update(
            complete=True,
            max_bracket=float(np.max(values[:, 1::2] - values[:, ::2])),
            **conditional_distances(true, proxy, d),
            **conditional_fit_gaps(d, R / (R + ghost), theta, values)
        )
    return result


def summary(rows):
    cells = []
    for d, offset in sorted({(r["d"], r["offset"]) for r in rows}):
        cell = [r for r in rows if r["d"] == d and r["offset"] == offset]
        done = [r for r in cell if r["complete"]]
        result = dict(
            d=d,
            m=cell[0]["m"],
            offset=offset,
            backgrounds=len(cell),
            complete=len(done),
        )
        if len(done) > 1:
            bracket = max(r["max_bracket"] for r in done)
            result["max_capacity_bracket"] = bracket
            for key in (
                "between_w1",
                "true_split_w1",
                "proxy_split_w1",
                "excess_w1",
                "cdf_squared_integral",
                "mean_difference",
            ):
                sample = np.array([r[key] for r in done])
                avg = sample.mean()
                # Sampling varies by background, including its nested angular draws.
                statistical = (
                    stats.t.ppf(0.975, len(done) - 1)
                    * sample.std(ddof=1)
                    / math.sqrt(len(done))
                )
                # The average absolute change of each sample endpoint is <= bracket/2.
                # Each distance is 1-Lipschitz per coordinate, coefficient L1 norm 2
                # for each signed difference of distances.
                terms = 2 if key in ("excess_w1", "cdf_squared_integral") else 1
                error = terms * math.sqrt(d) * bracket
                result[key] = dict(
                    estimate=float(avg),
                    approx_pointwise_95=[
                        float(avg - statistical - error),
                        float(avg + statistical + error),
                    ],
                )
            for key, terms in (("fit_gap", 1), ("squared_fit_gap", 2)):
                sample = np.array([r[key] for r in done])
                avg = sample.mean()
                statistical = (
                    stats.t.ppf(0.975, len(done) - 1)
                    * sample.std(ddof=1)
                    / math.sqrt(len(done))
                )
                error = terms * max(r["radial_score_error"] for r in done)
                result[key] = dict(
                    estimate=float(avg),
                    approx_pointwise_95=[
                        float(avg - statistical - error),
                        float(avg + statistical + error),
                    ],
                )
        cells.append(result)
    return cells


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--dimensions", type=int, nargs="+", default=[16, 24, 32])
    parser.add_argument("--offsets", type=float, nargs="+", default=[-0.4, 0.0, 0.4])
    parser.add_argument("--backgrounds", type=int, default=20)
    parser.add_argument("--group-size", type=int, default=20)
    parser.add_argument("--workers", type=int, default=14)
    parser.add_argument("--steps", type=int, default=1600)
    parser.add_argument("--tolerance", type=float, default=0.0005)
    parser.add_argument("--seed", type=int, default=407319)
    args = parser.parse_args()
    if (
        args.backgrounds < 2
        or args.group_size < 2
        or min(args.dimensions) < 2
        or args.tolerance <= 0
    ):
        parser.error("invalid sample sizes or tolerance")
    for d in args.dimensions:
        counts = [
            round(d * (d + 1) / 4 - (16 / (9 * math.pi**2) + a) * d)
            for a in args.offsets
        ]
        if (
            len(set(counts)) != len(counts)
            or min(counts) < 2
            or max(counts) >= d * (d + 1) // 2
        ):
            parser.error("invalid or duplicate sample counts")
    args.output.mkdir(parents=True, exist_ok=True)
    jobs = [
        (d, a, r, args.group_size, args.seed, args.tolerance, args.steps)
        for r in range(args.backgrounds)
        for d in args.dimensions
        for a in args.offsets
    ]
    records = []
    with (args.output / "backgrounds.jsonl").open("x") as f:
        with ProcessPoolExecutor(
            args.workers, mp_context=multiprocessing.get_context("spawn")
        ) as pool:
            for record in pool.map(frozen_background, jobs):
                records.append(record)
                f.write(json.dumps(record, allow_nan=False) + "\n")
                f.flush()
    config = dict(vars(args))
    del config["output"]
    (args.output / "summary.json").write_text(
        json.dumps(
            dict(config=config, cells=summary(records)), indent=2, allow_nan=False
        )
        + "\n"
    )


if __name__ == "__main__":
    main()
