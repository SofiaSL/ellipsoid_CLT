"""Plot fitted feasibility curves and pointwise Monte Carlo fractions."""
from pathlib import Path
import argparse
import json
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from scipy.special import ndtr


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('report', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    report = json.loads(args.report.read_text())
    dims = report['dimensions']
    idx = report['joint_count_axes']['order'].index('feasible')
    fig, axes = plt.subplots(1, len(dims), figsize=(3.7*len(dims),3.5), sharey=True, squeeze=False)
    for ax, row in zip(axes[0], dims):
        offsets = np.array([cell['offset'] for cell in row['grid']])
        tables = np.array([cell['joint_counts'] for cell in row['grid']])
        t = np.linspace(offsets.min(), offsets.max(), 200)
        for model, counts, color, marker, style, label in (
            ('actual', tables[:,idx,:].sum(axis=1), '#245fa4', 'o', '-', 'Rank-one'),
            ('radial', tables[:,:,idx].sum(axis=1), '#b53c25', 's', '--', 'Radial proxy'),
        ):
            fit = row['fits'][model]
            ax.scatter(offsets, counts/tables.sum(axis=(1,2)), color=color, marker=marker, s=28)
            midpoint = (fit['midpoint_n']-row['d']**2/4)/row['d']
            ax.plot(t, ndtr((midpoint-t)/fit['width_over_d']), color=color, linestyle=style, label=label)
            ax.scatter(midpoint, .5, marker='|', color=color, s=110)
        ax.axhline(.5, color='.72', lw=.8, zorder=0)
        ax.set(title=f"d = {row['d']}", xlabel=r'Offset $(n-d^2/4)/d$', ylim=(-.04,1.04))
        ax.spines[['top','right']].set_visible(False)
    axes[0,0].set_ylabel('Feasibility probability')
    axes[0,0].legend(loc='lower left', frameon=False)
    fig.tight_layout()
    fig.savefig(args.output, dpi=180)

if __name__=='__main__':
    main()
