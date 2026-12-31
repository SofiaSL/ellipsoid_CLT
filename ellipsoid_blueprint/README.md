# Ellipsoid fitting blueprint

[Interactive proof map](https://sofia.lc/blog/ellipsoid_blueprint/) · [Machinascript (PDF)](machinascript.pdf) · [LaTeX source](machinascript.tex)

How many independent Gaussian points can we fit on a single centered
ellipsoid? [Theorem 1.1](index.html#thm:main) describes how this number
fluctuates from sample to sample. The [local proof map](index.html) follows
the argument from the nested cones of candidate matrices to the limiting
Gaussian law.

For a first reading, follow the three branches below the theorem.
[Proposition 1.2](index.html#prop:surplus-clt) measures the size of the
cone left when only the last block of points remains unseen.
[Proposition 2.5](index.html#prop:surplus-fit) explains how a surplus
permits completion. [Proposition 2.8](index.html#prop:deficit-fit) shows
how a deficit gives a certificate on all rows. The weights sum to zero
and their weighted sum of the outer products is positive definite. The
[statement index](index.html#manuscript) gives a guide to each section.
Open a result to read its statement and proof idea, follow the numbered
references, or jump to the full argument in the PDF.

The companion paper [Spectrum of ellipsoid fits](machinascript2.pdf)
compares the fitting thresholds at different trace levels on the same
sample. It shows that all fits at the threshold have the same limiting
eigenvalue distribution after rescaling, even though their ranks can
differ. It also determines how large the smallest eigenvalue can be.

## Following the formal proof

[Lean and replay](index.html#sources) separates declarations used in the
threshold proof from additional checked results. Select a declaration to
inspect its type, proof, axioms and links to the other selected declarations.
The [infinite-sample theorem](index.html#lean-EllipsoidFitting-CriticalCLT-infinite_threshold_CLT)
uses the centering of Theorem 1.1. The joint threshold theorem in
Section 2 of the companion paper remains outside the formal proof.

For the [surplus law](index.html#lean-EllipsoidFitting-CriticalCLT-surplus_CLT),
start with [Lemma 4.2](index.html#lem:ray-transform). Apply its ray integral
to a complex exponential to follow the characteristic function of the
projection energy. [Lemma 5.14](index.html#lem:energy-characteristic)
gives the change after one cut. Lean [bounds the accumulated error](index.html#lean-EllipsoidFitting-CriticalCLT-pilotStep)
up to a stopping time and [removes the final probe](index.html#lean-EllipsoidFitting-CriticalCLT-pilotEnergyConcentration_of_step).
The [initial energy law](index.html#lean-EllipsoidFitting-CriticalCLT-initialEnergyCLT)
then gives the [limiting characteristic function](index.html#lean-EllipsoidFitting-CriticalCLT-pilotChar_limit)
of the surplus.

For exclusion, [Lemma 5.15](index.html#lem:midpoint-projections) uses
the [midpoint level](index.html#lean-EllipsoidFitting-CriticalCLT-Level-Joint-midpoint_mem)
to show that a common probe has nearly equal projections at two levels.
[Lemma 5.16](index.html#lem:nearby-losses) turns this into a
[second moment bound](index.html#lean-EllipsoidFitting-CriticalCLT-Level-Joint-second)
on the difference of their losses. [Proposition 5.17](index.html#prop:level-coupling)
sums the comparison, leaving only the difference in drift.

The [companion paper](machinascript2.pdf) treats systems with different
constraints on the smallest eigenvalue. Section 8 develops the covariance
calculation and the joint Gaussian limit used in Section 9. Lean checks
the [covariance drift](index.html#lean-EllipsoidFitting-CriticalCLT-Covariance-drift_of_rays)
and a [centered-loss CLT](index.html#lean-EllipsoidFitting-CriticalCLT-PilotWidth-centered_loss_CLT)
as additional results. The [proof guide](../docs/critical-clt.md#additional-results-on-common-cuts)
explains their hypotheses.

## Reading the graph

Select **Show dependency graph** in the
[statement index](index.html#manuscript) to open the full-width graph.
Tap or click a result to read it. Follow the lines down to prerequisites.
When several results use the same prerequisite, one branch is drawn darker
to make it easier to follow.
On a phone the graph fits one screen and shows only numbers. The first tap
on a number gives its name and traces its links. Tap it again, or tap
**Open**, to read it. Swiping and pinching move the page as usual.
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
(cd ellipsoid_blueprint && latexmk -pdf machinascript.tex && latexmk -pdf machinascript2.tex)
python3 ellipsoid_blueprint/check_sections.py
python3 ellipsoid_blueprint/build.py --sync-manuscript
python3 ellipsoid_blueprint/build.py --require-complete
```

The companion paper `machinascript2.tex` reads the numbers it cites from
`machinascript.aux`, so compile it second.

If the TikZ figure changes, add `--export-dolls` to the `--sync-manuscript`
command. It uses `pdflatex`, the `preview` package and `dvisvgm` with PDF
support to regenerate the SVG shared by this blueprint and the
[project README](../readme.md).

The graph uses the dependencies in `paper.json`. When adding a statement,
place its label and short caption in `GRAPH_ROWS` in `build.py`, above
its prerequisites. The renderer checks the layout and draws the connectors.
The section guides and paper explanations live in `paper.json`. The Lean
descriptions and formal arguments live in `catalog.json`. In both files,
write a reference such as `Proposition 5.17` in plain text to link it to
the corresponding statement. A change to the catalog requires a new replay.

To refresh the Lean audit and the downloadable replay, run
`python3 scripts/replay_blueprint.py`. See the
[build guide](../docs/building.md#rebuild-the-blueprint) for details.
The PDF, illustration and static pages are all in this directory.
