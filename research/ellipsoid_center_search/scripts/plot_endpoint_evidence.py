"""Plot critical-window endpoint probability gaps and their paired intervals."""

import argparse
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def draw(endpoint, controls, output):
    offsets = sorted({r["offset"] for r in endpoint})
    fig, axes = plt.subplots(1, len(offsets), sharey=True, squeeze=False,
                             figsize=(10.2, 4.3), layout="constrained")
    for panel, (ax, offset) in enumerate(zip(axes[0], offsets)):
        ax.axhline(0, color="#4c5662", linewidth=1, zorder=1)
        for records, is_control in ((endpoint, False), (controls, True)):
            cells = sorted((r for r in records if r["offset"] == offset),
                           key=lambda r: r["d"])
            x, y, lower, upper = [], [], [], []
            for r in cells:
                if is_control:
                    contrast = r["true_minus_full_radial"]
                    gap = contrast["estimate"]
                else:
                    contrast = r
                    gap = contrast["gap"]
                lo, hi = contrast["approx_pointwise_95"]
                x.append(r["d"] + (0.75 if is_control else -0.75))
                y.append(100 * gap)
                lower.append(100 * (gap - lo))
                upper.append(100 * (hi - gap))
            color = "#ba572b" if is_control else "#176775"
            label = "True minus shared-radius" if is_control else "True minus one-leg"
            ax.errorbar(x, y, yerr=[lower, upper], fmt="s" if is_control else "o",
                        color=color, markerfacecolor="white" if is_control else color,
                        elinewidth=1.4, markersize=5, capsize=2.5,
                        label=label if panel == 0 else None)
        ax.set_title(rf"$\alpha={offset:g}$", fontsize=13)
        ax.set_xlim(12, 69)
        ax.set_xticks([16, 24, 32, 48, 64])
        ax.grid(axis="y", alpha=0.19)
        ax.spines[["top", "right"]].set_visible(False)
    axes[0, 0].set_ylabel("Fitting probability gap (percentage points)")
    fig.supxlabel("Dimension", fontsize=11)
    fig.legend(loc="outside upper center", ncols=2, frameon=False)
    fig.savefig(output, dpi=200, facecolor="white")
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("endpoint", type=Path)
    parser.add_argument("controls", type=Path, nargs="+")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    draw(json.loads(args.endpoint.read_text()),
         [r for p in args.controls for r in json.loads(p.read_text())],
         args.output)
