"""Recover separate fitted probabilities and paired intervals from capacity runs."""

import argparse
import collections
import json
import math
import multiprocessing
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from scipy import stats
from threadpoolctl import threadpool_limits

from global_capacity import conditional_cdf


def recover_probabilities(row, seed):
    d, m, rep = (row[key] for key in ("d", "m", "rep"))
    rng = np.random.default_rng([seed, d, m, rep])
    real, ghost = rng.chisquare(d, (2, m))
    inverse = d / real
    deviations = inverse / inverse.mean() - 1
    deviations -= deviations.mean()
    radius = np.linalg.norm(deviations)
    theta = deviations / radius
    levels = [radius]
    for model in ("true", "one_leg"):
        lo = row[model]["lower"]
        hi = row[model]["upper"]
        levels.extend([lo, math.inf if hi is None else hi])
    pit, t_lo, t_hi, j_lo, j_hi = conditional_cdf(d, real / (real + ghost), theta, levels)
    np.testing.assert_allclose(
        [radius, pit, t_lo - j_hi, t_hi - j_lo],
        [row[key] for key in ("rho", "radial_pit", "contrast_lower", "contrast_upper")],
        rtol=0,
        atol=1e-8,
    )
    return [t_lo, t_hi, j_lo, j_hi]


def run(directories, workers=1):
    jobs = []
    trials = set()
    for directory in directories:
        config = json.loads((directory / "summary.json").read_text())["config"]
        seed = config["seed"]
        for line in (directory / "trials.jsonl").read_text().splitlines():
            row = json.loads(line)
            sample_id = (seed, row["d"], row["m"], row["rep"])
            if sample_id in trials:
                raise ValueError(f"duplicate sample: {sample_id}")
            trials.add(sample_id)
            jobs.append((row, seed))
    if not jobs:
        return []
    groups = collections.defaultdict(list)
    rows, seeds = zip(*jobs)
    if workers == 1:
        values = list(map(recover_probabilities, rows, seeds))
    else:
        with ProcessPoolExecutor(max_workers=workers, mp_context=multiprocessing.get_context("spawn")) as pool:
            values = list(pool.map(recover_probabilities, rows, seeds, chunksize=16))
    for row, scores in zip(rows, values):
        groups[row["d"], row["m"], row["offset"]].append((row, scores))
    results = []
    for (d, m, offset), cell in sorted(groups.items(), key=lambda item: (item[0][0], item[0][2])):
        count = len(cell)
        values = np.array([v for _, v in cell])
        t_lo, t_hi, j_lo, j_hi = values.T
        lo, hi = t_lo - j_hi, t_hi - j_lo

        def interval(coverage):
            q = stats.t.ppf(1 - (1 - coverage) / 2, count - 1) / math.sqrt(count)
            return [lo.mean() - q * lo.std(ddof=1), hi.mean() + q * hi.std(ddof=1)]

        labels = collections.Counter((r["true"]["raw"], r["one_leg"]["raw"]) for r, _ in cell)
        true_only = labels["feasible", "infeasible"]
        one_leg_only = labels["infeasible", "feasible"]
        possible_true_only = sum(n for (t, j), n in labels.items()
                                 if t != "infeasible" and j != "feasible")
        possible_one_leg_only = sum(n for (t, j), n in labels.items()
                                    if j != "infeasible" and t != "feasible")
        # The underlying discordance counts lie in this rectangle for every
        # completion of ambiguous raw labels. Under equal marginals the sign
        # of each discordance is a fair coin, conditional on the total.
        p_upper = 0.0
        for pos in range(true_only, possible_true_only + 1):
            for neg in range(one_leg_only, possible_one_leg_only + 1):
                if pos + neg <= count:
                    p = stats.binomtest(pos, pos + neg).pvalue if pos + neg else 1.0
                    p_upper = max(p_upper, p)
        results.append(dict(
            d=d, m=m, offset=offset, pairs=count,
            true_fit=float((t_lo.mean() + t_hi.mean()) / 2),
            one_leg_fit=float((j_lo.mean() + j_hi.mean()) / 2),
            gap=float((lo.mean() + hi.mean()) / 2),
            numerical_gap_bracket=[lo.mean(), hi.mean()],
            approx_pointwise_95=interval(0.95),
            approx_simultaneous_95=interval(1 - 0.05 / len(groups)),
            raw_gap_range=[(true_only - possible_one_leg_only) / count,
                           (possible_true_only - one_leg_only) / count],
            raw_mcnemar_p_upper=float(p_upper),
            raw_counts=[dict(true=t, one_leg=j, count=n) for (t, j), n in sorted(labels.items())],
        ))
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directories", nargs="+", type=Path)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    with threadpool_limits(limits=1):
        print(json.dumps(run(args.directories, args.workers), indent=2, allow_nan=False))
