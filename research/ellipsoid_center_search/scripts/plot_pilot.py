"""Reproduce the pilot figure from the saved analysis (requires matplotlib)."""
import json
from pathlib import Path

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.special import ndtr


def main():
    report = json.loads(Path("examples/pilot_report.json").read_text())
    plt.rcParams.update({"font.size": 10, "axes.spines.top": False,
                         "axes.spines.right": False, "figure.dpi": 160})
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(11, 4.5), gridspec_kw={"width_ratios": [1.3, 1]})
    colors = ["#167D9A", "#D27034", "#6954A2"]
    correction = report["continuity_correction"]
    for item, color in zip(report["dimensions"], colors):
        d, fit, grid = item["d"], item["fit"], item["grid"]
        t = np.array([row["t"] for row in grid])
        p = np.array([row["feasible"]/row["total"] for row in grid])
        intervals = np.array([row["probability_interval_95_approx"] for row in grid])
        ax.errorbar(t + (d/16-2)*0.006, p,
                    yerr=np.maximum(0, np.array([p-intervals[:, 0], intervals[:, 1]-p])),
                    fmt="o", color=color, markersize=4, capsize=3, alpha=.85, label=f"d = {d}")
        if fit["status"] == "ok":
            ts = np.linspace(-.65, 1.1, 220)
            ps = ndtr((fit["beta"]-ts+correction/d)/fit["width_over_d"])
            ax.plot(ts, ps, color=color, linewidth=1.6)
            lo, hi = fit["beta_interval_95_approx"]
            bx.errorbar(1/d, fit["beta"], yerr=[[fit["beta"]-lo],[hi-fit["beta"]]],
                        fmt="o", color=color, markersize=6, capsize=5)
            bx.annotate(f"d = {d}", (1/d, fit["beta"]), xytext=(7, 8), textcoords="offset points", fontsize=9)
    ax.set(xlabel=r"$t=(n-d^2/4)/d$", ylabel="Probability of ellipsoid fitting",
           xlim=(-.65,1.1), ylim=(-.03,1.03), title="Independent feasibility trials")
    ax.legend(loc="upper right", frameon=False)
    bx.axhline(.25, color="#9D3752", linestyle="--", linewidth=1.2,
               label=r"Proposed limiting $\beta=1/4$")
    bx.axhline(0, color="#AAAAAA", linewidth=.8)
    bx.set(xlabel=r"$1/d$", ylabel=r"$\widehat\beta_d=(\widehat m_d-d^2/4)/d$",
           xlim=(0,.073), ylim=(-.10,.40), title="Finite-dimensional center estimates")
    bx.legend(loc="upper left", frameon=False, fontsize=9)
    for axes in (ax,bx):
        axes.grid(alpha=.16)
        axes.set_axisbelow(True)
    fig.suptitle("Ellipsoid-fitting pilot: the center is fitted freely", x=.50, y=.99,
                 fontsize=14, fontweight="bold")
    fig.text(.5, .015,
             "450 independent Gaussian samples · 30 per grid cell · approximate 95% Monte Carlo intervals\n"
             "Finite-size and numerical-model uncertainty are not included in these intervals.",
             ha="center", va="bottom", fontsize=9, color="#555555")
    fig.tight_layout(rect=(0,.10,1,.94))
    fig.savefig("examples/pilot_plot.png", dpi=180)
    fig.savefig("examples/pilot_plot.pdf")


if __name__ == "__main__":
    main()
