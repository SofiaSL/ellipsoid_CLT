"""Estimate the true-minus-radial midpoint difference from paired grid trials.

Each JSONL observation has d, n, rep, status_actual and status_radial. Each
(d,n,rep) identifies one independent cloud, with radii shared between models.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
import math
from pathlib import Path

import numpy as np
from threadpoolctl import threadpool_limits

from ellipsoid_search.analysis import _fit_counts


STATUSES = ("infeasible", "feasible", "unknown")
MODELS = ("actual", "radial")
CORRECTION = 0.5


def load_trials(path):
    pairs = {}
    retries = 0
    with path.open() as stream:
        for line_no, line in enumerate(stream, start=1):
            if not line.strip():
                continue
            record = json.loads(line)
            if record.get("type") == "metadata":
                continue
            key = tuple(record[name] for name in ("d", "n", "rep"))
            if (any(type(v) is not int for v in key)
                    or key[0] < 1 or key[1] < 0 or key[2] < 0):
                raise ValueError(f"Invalid dimension, sample size or replicate at line {line_no}")
            codes = [STATUSES.index(record[f"status_{model}"]) for model in MODELS]
            if key in pairs:
                retries += 1
                for i, old in enumerate(pairs[key]):
                    if old != 2 and codes[i] != 2 and old != codes[i]:
                        raise ValueError(f"Conflicting decisions for {key}, {MODELS[i]}")
                    if old != 2:
                        codes[i] = old
            pairs[key] = codes
    return pairs, retries


def marginal_rows(cells, axis):
    rows = []
    for n, table in cells.items():
        counts = table.sum(axis=axis)
        rows.append({"n": n, **dict(zip(STATUSES, map(int, counts)))})
    return rows


def bracket(rows):
    # Conservative under unknown outcomes: both inequalities hold for every
    # assignment of unknowns to feasible or infeasible.
    above, below = [], []
    for row in rows:
        total = row["feasible"] + row["infeasible"] + row["unknown"]
        if 2 * row["feasible"] > total:
            above.append(row["n"])
        if 2 * row["infeasible"] > total:
            below.append(row["n"])
    candidates = [(hi - lo, lo, hi) for lo in above for hi in below if lo < hi]
    return list(min(candidates)[1:]) if candidates else None


def paired_bootstrap(d, cells, draws, rng):
    # Conditional on n, the four resampled counts are sufficient for both fits.
    totals = [int(table.sum()) for table in cells.values()]
    resamples = [rng.multinomial(total, table[:2, :2].ravel() / total, size=draws)
                 for total, table in zip(totals, cells.values())]
    gaps = []
    for samples in zip(*resamples):
        replicate = {n: np.pad(sample.reshape(2, 2), ((0, 1), (0, 1)))
                     for n, sample in zip(cells, samples)}
        fits = [_fit_counts(d, marginal_rows(replicate, axis), CORRECTION,
                            minimum_mixed_groups=2) for axis in (1, 0)]
        if all(fit["status"] == "ok" for fit in fits):
            gaps.append(fits[0]["beta"] - fits[1]["beta"])
        else:
            gaps.append(np.nan)
    gaps = np.asarray(gaps)
    good = gaps[np.isfinite(gaps)]
    result = {"requested": draws, "successful": len(good)}
    if len(good) >= max(20, math.ceil(0.9 * draws)):
        result["interval_95_gap_over_d"] = np.quantile(good, [0.025, 0.975]).tolist()
    else:
        result["status"] = "insufficient_stable_bootstrap_fits"
    return result, gaps


def analyze_dimension(d, cells, draws, rng):
    grid = []
    for n, table in cells.items():
        grid.append({"n": n, "offset": (n - d * d / 4) / d,
                     "pairs": int(table.sum()), "joint_counts": table.tolist()})
    result = {"d": d, "grid": grid}
    fits = {}
    for model, axis in zip(MODELS, (1, 0)):
        rows = marginal_rows(cells, axis)
        fit = _fit_counts(d, rows, CORRECTION)
        fit["empirical_50pct_bracket_n"] = bracket(rows)
        if fit["status"] == "ok":
            midpoint = fit["center"] + CORRECTION
            fit["midpoint_n"] = midpoint
            fit["midpoint_in_grid"] = min(cells) <= midpoint <= max(cells)
        fits[model] = fit
    result["fits"] = fits
    if any(fit["status"] != "ok" for fit in fits.values()):
        result["status"] = "gap_withheld"
        return result
    result["status"] = "ok"
    result["gap_over_d"] = fits["actual"]["beta"] - fits["radial"]["beta"]
    result["both_crossings_empirically_bracketed"] = all(
        fit["empirical_50pct_bracket_n"] is not None for fit in fits.values())
    if draws:
        result["paired_bootstrap"], result["_draws"] = paired_bootstrap(d, cells, draws, rng)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--bootstrap", type=int, default=2000)
    parser.add_argument("--seed", type=int, default=432701)
    args = parser.parse_args()
    if args.bootstrap < 0:
        parser.error("--bootstrap must be nonnegative")
    pairs, retries = load_trials(args.input)
    if not pairs:
        parser.error("No paired trials in input")
    tables = defaultdict(dict)
    for (d, n, rep), (actual, radial) in sorted(pairs.items()):
        if n not in tables[d]:
            tables[d][n] = np.zeros((3, 3), dtype=int)
        tables[d][n][actual, radial] += 1
    rng = np.random.default_rng(args.seed)
    with threadpool_limits(limits=1):
        dimensions = [analyze_dimension(d, cells, args.bootstrap, rng)
                      for d, cells in tables.items()]
    report = {
        "pairs": len(pairs), "retry_records": retries,
        "fit": "Separate probits for both models at every d. Midpoint in n equals center + 0.5.",
        "gap_definition": "(actual midpoint - radial midpoint) / d",
        "bootstrap_method": "Within each (d,n), resample pairs of outcomes together, independently across sample sizes.",
        "bootstrap_seed": args.seed,
        "joint_count_axes": {"rows": "actual", "columns": "radial", "order": STATUSES},
        "dimensions": dimensions,
    }
    if args.bootstrap and all("_draws" in dim for dim in dimensions):
        draws = np.array([dim.pop("_draws") for dim in dimensions])
        common = np.all(np.isfinite(draws), axis=0)
        if common.sum() >= max(20, 0.9 * args.bootstrap):
            average = draws[:, common].mean(axis=0)
            report["equal_weight_average_across_measured_dimensions"] = {
                "gap_over_d": float(np.mean([dim["gap_over_d"] for dim in dimensions])),
                "interval_95": np.quantile(average, [0.025, 0.975]).tolist(),
                "successful": int(common.sum()),
            }
    for dim in dimensions:
        dim.pop("_draws", None)
    serialized = json.dumps(report, indent=2, allow_nan=False) + "\n"
    if args.output:
        args.output.write_text(serialized)
    else:
        print(serialized, end="")


if __name__ == "__main__":
    main()
