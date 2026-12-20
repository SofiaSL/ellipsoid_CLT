# Ellipsoid fitting blueprint

[Interactive proof map](https://sofia.lc/blog/ellipsoid_blueprint/) · [Machinascript (PDF)](machinascript.pdf) · [LaTeX source](machinascript.tex)

The [local proof map](index.html) links each result to its page in the
machinascript. Theorem 1.1 gives the central limit theorem. Section 8
compares fitting thresholds on the same sample. Appendix B shows that
all fits at the threshold have the same limiting eigenvalue distribution
after rescaling, and determines how large the smallest eigenvalue can be.

[Lean and replay](index.html#sources) separates declarations used in the
threshold proof from additional checked results. Select a declaration to
inspect its type, proof, axioms and links to the other selected declarations.
The [infinite-sample theorem](index.html#lean-EllipsoidFitting-CriticalCLT-infinite_threshold_CLT)
uses the centering of Theorem 1.1. The [surplus law](index.html#lean-EllipsoidFitting-CriticalCLT-surplus_CLT)
uses [Lemma 7.1](index.html#lem:martingale-limit) for the
[centered losses](index.html#lean-EllipsoidFitting-CriticalCLT-PilotWidth-centered_loss_CLT).
The [variance calculation](index.html#lean-EllipsoidFitting-CriticalCLT-PilotWidth-predictable_variance)
tracks the diagonal covariance through the reserve in
[Proposition 5.16](index.html#prop:covariance-transport).
For the late cuts, Lean checks [equation (16)](index.html#lean-EllipsoidFitting-CriticalCLT-Level-Shift-perturbation_transport)
from the shifted-probe estimates. The [loss covariance (5.4)](index.html#lean-EllipsoidFitting-CriticalCLT-CovarianceCut-loss_covariance_uniform)
and [mixed pairing (17)](index.html#lean-EllipsoidFitting-CriticalCLT-CovarianceCut-mixed_uniform)
give [equation (18)](index.html#lean-EllipsoidFitting-CriticalCLT-Covariance-drift_of_rays)
from [estimates for each cone](index.html#lean-EllipsoidFitting-CriticalCLT-CovarianceCut-SingleInputs).
Lean also proves
[agreement at fixed levels](index.html#lean-EllipsoidFitting-CriticalCLT-Level-Joint-centered_loss_agreement_stopped)
using the coupled dimension processes.

On desktop, select **Show dependency graph** in the
[statement index](index.html#manuscript) to open the full-width graph.
Follow the lines down to prerequisites. When several results use the
same prerequisite, one branch is drawn darker to make it easier to follow.
Hover over a statement or focus it with Tab to see its full title.
Alternating burgundy and teal squares move from each prerequisite up
to the result that uses it. They stay still with reduced motion enabled.
The graph omits a direct line when another path connects the same results.
Select a statement to see all its direct prerequisites.

![The nested cones from the matriarch to the baby](matryoshkas.svg)

## Rebuild the machinascript and proof map

Run these commands from the repository root with LaTeX, TikZ, Poppler
and SymPy installed.

```bash
(cd ellipsoid_blueprint && latexmk -pdf machinascript.tex)
python3 ellipsoid_blueprint/check_sections.py
python3 ellipsoid_blueprint/build.py --sync-manuscript
python3 ellipsoid_blueprint/build.py --require-complete
```

If the TikZ figure changes, add `--export-dolls` to the `--sync-manuscript`
command. It uses `pdflatex`, the `preview` package and `dvisvgm` with PDF
support to regenerate the SVG shared by this blueprint and the
[project README](../readme.md).

The graph uses the dependencies in `paper.json`. When adding a statement,
place its label and short caption in `GRAPH_ROWS` in `build.py`, above
its prerequisites. The renderer checks the layout and draws the connectors.

To refresh the Lean audit and the downloadable replay, run
`python3 scripts/replay_blueprint.py`. See the
[build guide](../docs/building.md#rebuild-the-blueprint) for details.
The PDF, illustration and static pages are all in this directory.
