# Gaussian ellipsoid fitting

The [machinascript](manuscript/machinascript.pdf) and its
[LaTeX source](manuscript/machinascript.tex) are the current manuscript.
The first page has a linked table of contents. Theorem 1.1 gives the
central limit theorem, Section 8 compares fitting thresholds on the same
sample, and Appendix B describes the spectra of fitting matrices.

The [proof map](../ellipsoid_blueprint/index.html) links each result to
the manuscript. The [proof guide](../docs/critical-clt.md) explains the
three inputs to Theorem 1.1.

## Rebuilding

From the repository root, use LaTeX with TikZ and run

~~~sh
(cd research/manuscript && latexmk -pdf machinascript.tex)
python3 research/manuscript/check_sections.py
python3 ellipsoid_blueprint/build.py --sync-manuscript
python3 ellipsoid_blueprint/build.py --require-complete
~~~

The [symbolic checks](manuscript/check_sections.py) use SymPy. The
[blueprint instructions](../docs/building.md#rebuild-the-blueprint)
cover changes to the dependency graph and the downloadable replay.
