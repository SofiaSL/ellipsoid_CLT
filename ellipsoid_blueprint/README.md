# Ellipsoid fitting blueprint

[Interactive proof map](https://sofia.lc/blog/ellipsoid_blueprint/) · [Machinascript (PDF)](machinascript.pdf) · [LaTeX source](machinascript.tex)

The [local proof map](index.html) links each result to its page in the
machinascript. Theorem 1.1 gives the central limit theorem. Section 8
compares fitting thresholds on the same sample. Appendix B shows that
all fits at the threshold have the same limiting eigenvalue distribution
after rescaling, and determines how large the smallest eigenvalue can be.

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

To refresh the Lean audit and the downloadable replay, run
`python3 scripts/replay_blueprint.py --clt`. See the
[build guide](../docs/building.md#rebuild-the-blueprint) for details.
The PDF, illustration and static pages are all in this directory.
