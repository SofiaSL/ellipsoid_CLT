"""Apply the asymptotic radial-CDF and Gaussian shift predictions to matched trials."""

import argparse
import json
import math
import multiprocessing
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from scipy import special, stats
from threadpoolctl import threadpool_limits

from global_capacity import capacity, gaussian_gram_design


def reflected(array, source, target):
    v = source - target
    norm = np.linalg.norm(v)
    if norm < 1e-13:
        return array
    v /= norm
    return array - 2 * np.multiply.outer(v, np.tensordot(v, array, axes=1))


def calibration(job):
    trial, config = job
    m, d, rep = trial["m"], trial["d"], trial["rep"]
    rng = np.random.default_rng([config["seed"], d, m, rep])
    with threadpool_limits(limits=1):
        R, ghost = rng.chisquare(d, (2, m))
        w = d / R
        direction = w / w.mean() - 1
        direction -= direction.mean()
        rho = np.linalg.norm(direction)
        if not np.isclose(rho, trial["rho"], rtol=1e-13):
            raise ArithmeticError("inverse radius does not replay")
        theta = direction / rho
        rng.normal(size=(m, d))  # Replay the true directions before drawing H.
        noise = rng.normal(size=(m, d, d))
        noise = (noise + noise.transpose(0, 2, 1)) / 2
        noise -= (noise.trace(axis1=1, axis2=2) / d)[:, None, None] * np.eye(d)
        b = np.sqrt(2 * ghost / R)
        p, q = 1 / b, theta / b
        ep = p / np.linalg.norm(p)
        eq = q - ep * (ep @ q)
        eq /= np.linalg.norm(eq)
        e = np.full(m, 1 / math.sqrt(m))
        v = np.zeros(m)
        v[:2] = np.array([1.0, -1.0]) / math.sqrt(2)
        moved_eq = reflected(eq, ep, e)
        h_rot = reflected(reflected(noise, ep, e), moved_eq, v)
        inv_b_squared = (d + 2) / (2 * d)
        gg, axis = gaussian_gram_design(h_rot, m * inv_b_squared, 0.0, inv_b_squared)
        g = capacity(
            gg, axis, 1 / (1 + 0.5 * axis), config["tolerance"], config["steps"]
        )
        t, j = trial["true"], trial["one_leg"]
        if any(model["upper"] is None for model in (t, j, g)):
            raise ArithmeticError("missing finite capacity bracket")
        # Cross-check the rotation against the original one-leg optimum on
        # one replicate in every cell, using exactly the same Gaussian noise.
        replay_gap = None
        if rep == 0:
            jj, axis = gaussian_gram_design(h_rot, p @ p, p @ q, q @ q)
            replay = capacity(
                jj, axis, 1 / (1 + 0.5 * axis), config["tolerance"], config["steps"]
            )
            replay_gap = max(j["lower"], replay["lower"]) - min(
                j["upper"], replay["upper"]
            )
            if replay_gap > 1e-8:
                raise ArithmeticError("rotated one-leg brackets are disjoint")
        r_d = math.sqrt(2 * m / (d - 4))

        def transformed(model, shift):
            return special.ndtr(
                math.sqrt(d) * (np.array([model["lower"], model["upper"]]) - r_d)
                + shift
            )

        def difference(a, b):
            return [float(a[0] - b[1]), float(a[1] - b[0])]

        t_phi, j_phi, g_shift = (
            transformed(t, 0),
            transformed(j, 0),
            transformed(g, 1 / math.sqrt(2)),
        )
        predicted = difference(t_phi, g_shift)
        return dict(
            d=d,
            m=m,
            offset=trial["offset"],
            rep=rep,
            full_radial_capacity=[g["lower"], g["upper"]],
            gram_replay_disjoint_gap=replay_gap,
            t_minus_shifted_g=predicted,
            j_minus_shifted_g=difference(j_phi, g_shift),
            t_minus_j_normal_cdf=difference(t_phi, j_phi),
            predicted_minus_exact=difference(
                predicted, [trial["contrast_lower"], trial["contrast_upper"]]
            ),
            scaled_j_minus_g=(
                math.sqrt(d)
                * np.array(
                    difference([j["lower"], j["upper"]], [g["lower"], g["upper"]])
                )
            ).tolist(),
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primary", type=Path)
    parser.add_argument("--workers", type=int, default=14)
    args = parser.parse_args()
    config = json.loads((args.primary / "summary.json").read_text())["config"]
    trials = list(
        map(json.loads, (args.primary / "trials.jsonl").read_text().splitlines())
    )
    keys = [
        "t_minus_shifted_g",
        "j_minus_shifted_g",
        "scaled_j_minus_g",
        "predicted_minus_exact",
        "t_minus_j_normal_cdf",
    ]
    out = args.primary / "calibration"
    out.mkdir(exist_ok=True)
    data = []
    with (out / "trials.jsonl").open("x") as fh:
        with ProcessPoolExecutor(
            args.workers, mp_context=multiprocessing.get_context("spawn")
        ) as pool:
            for row in pool.map(calibration, ((row, config) for row in trials)):
                data.append(row)
                fh.write(json.dumps(row, allow_nan=False) + "\n")
    result = []
    for d, a in sorted({(r["d"], r["offset"]) for r in data}):
        cell = [r for r in data if r["d"] == d and r["offset"] == a]
        item = dict(d=d, offset=a, m=cell[0]["m"], pairs=len(cell))
        for key in keys:
            b = np.array([r[key] for r in cell])
            z = stats.t.ppf(0.975, len(cell) - 1) / math.sqrt(len(cell))
            limits = b.mean(axis=0) + np.array([-z, z]) * b.std(axis=0, ddof=1)
            item[key] = dict(
                estimate=float(b.mean()), approx_pointwise_95=limits.tolist()
            )
        result.append(item)
    (out / "summary.json").write_text(
        json.dumps(dict(config=config, cells=result), indent=2, allow_nan=False) + "\n"
    )


if __name__ == "__main__":
    main()
