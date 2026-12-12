"""Compare all three endpoint models using the archived angular capacities."""

import argparse
import json
import math
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy import stats
from threadpoolctl import threadpool_limits

from global_capacity import conditional_cdf


def read_trials(path):
    trials = {}
    for line in path.read_text().splitlines():
        row = json.loads(line)
        key = (row["d"], row["m"], row["rep"])
        if key in trials:
            raise ValueError(f"duplicate trial {key}")
        trials[key] = row
    return trials


def paired_summary(brackets):
    bounds = np.asarray(brackets)
    n = len(bounds)
    factor = stats.t.ppf(0.975, n - 1) / math.sqrt(n)
    means = bounds.mean(axis=0)
    interval = means + np.array([-1, 1]) * factor * bounds.std(axis=0, ddof=1)
    return dict(estimate=float(means.mean()), approx_pointwise_95=interval.tolist())


def compare(primary):
    seed = json.loads((primary / "summary.json").read_text())["config"]["seed"]
    trials = read_trials(primary / "trials.jsonl")
    calibration = read_trials(primary / "calibration/trials.jsonl")
    if trials.keys() != calibration.keys():
        raise ValueError("primary and calibration trial IDs must match")
    contrasts = defaultdict(lambda: defaultdict(list))
    for (d, m, rep), row in trials.items():
        full_bounds = calibration[d, m, rep]["full_radial_capacity"]
        rng = np.random.default_rng([seed, d, m, rep])
        radii, ghost = rng.chisquare(d, (2, m))
        w = d / radii
        direction = w / w.mean() - 1
        direction -= direction.mean()
        rho = np.linalg.norm(direction)
        if not np.isclose(rho, row["rho"], rtol=1e-13, atol=0):
            raise ValueError("radii did not replay")
        theta = direction / rho
        bounds = [row[model][key] for model in ("true", "one_leg")
                  for key in ("lower", "upper")]
        t_lo, t_hi, j_lo, j_hi, f_lo, f_hi = conditional_cdf(
            d, radii / (radii + ghost), theta, [*bounds, *full_bounds]
        )
        delta = [t_lo - j_hi, t_hi - j_lo]
        if not np.allclose(delta, [row["contrast_lower"], row["contrast_upper"]],
                           rtol=0, atol=1e-8):
            raise ValueError("primary contrast did not replay")
        cell = contrasts[d, m, row["offset"]]
        cell["true_minus_one_leg"].append(delta)
        cell["true_minus_full_radial"].append([t_lo - f_hi, t_hi - f_lo])
        cell["one_leg_minus_full_radial"].append([j_lo - f_hi, j_hi - f_lo])
    return [
        dict(d=d, m=m, offset=a, pairs=len(cell["true_minus_one_leg"]),
             **{k: paired_summary(v) for k, v in cell.items()})
        for (d, m, a), cell in sorted(contrasts.items())
    ]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primary", type=Path)
    args = parser.parse_args()
    with threadpool_limits(limits=1):
        print(json.dumps(compare(args.primary), indent=2, allow_nan=False))
