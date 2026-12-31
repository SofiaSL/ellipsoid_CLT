# Building and checking the CLT

Install [elan](https://github.com/leanprover/elan) and Python 3.10 or later.
`lean-toolchain` pins Lean 4.36.0. `lake-manifest.json` pins Mathlib.
Run the commands below from the repository root.

## Check the public statement

```bash
python3 scripts/build.py
lake comparator
```

The build script fetches the Mathlib cache, builds the default targets,
then runs the axiom audit and statement check. With a populated cache,
use `--skip-cache`. To rerun just the checks, pass `--check-only`.
The default targets include both [challenge](../challenge.lean) and
[solution](../solution.lean).

[`comparator.json`](../comparator.json) selects only
`EllipsoidFittingChallenge.ellipsoid_threshold_CLT`.
Lake compiles the two modules separately, compares the theorem statements,
checks the permitted axioms and runs Lean's kernel on the solution export.
Its Linux sandbox requires Bubblewrap and permission to create user and
network namespaces. A namespace error prevents the sandboxed check from
starting.

To check a trusted local checkout without launching Bubblewrap, use the
[local replay](../scripts/check_kernel.lean) after building both files.

```bash
lake env lean --run scripts/check_kernel.lean
```

It compares the declarations in the public namespace, loads the solution's
project modules and replays their safe declarations in Lean's kernel with
Mathlib as the starting environment. It assumes the local compiled files
are trustworthy. It provides no isolation from untrusted code.

## Inspect the checks

For a focused build of the pair and a check against the project model, run

```bash
export LEAN_NUM_THREADS=$(nproc)
lake build EllipsoidFittingComparator
lake env lean scripts/check_main_statements.lean
```

The [statement check](../scripts/check_main_statements.lean) pins both Theorem 1.1 on
the infinite standard Gaussian sample and the centered finite-sample theorem.
It spells out the two sample laws, centers, scaling and variance, and checks
the stopping rule for the finite sample. It prints the fitting
predicate, Gaussian law and solution axioms. The [axiom audit](../scripts/check_axioms.lean)
checks all declarations from the solution and its project imports, including
private declarations. It checks that the CLT uses the infinite-sample theorem,
the surplus CLT, the Gaussian drift calculation, the score, averaging
and final probability arguments. For Section 5.7 the audit requires the
initial projection energy law, the one-row estimate and the limiting
characteristic function. For Section 5.8 it checks the midpoint comparison
and the bound on the difference of losses. It rejects a threshold proof
that depends on the supplementary predictable variance and martingale
CLT results. It also checks that the Lean bounds for light tails and
exceptional weights use the same Gaussian game estimate and concentration
inequality. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The solution imports [main](../main.lean), which links the public theorem
to the standalone [Ellipsoid](../Ellipsoid/) tree. The CLT proof is in
[CLT](../Ellipsoid/CLT/) and the supporting estimates are in
[Library](../Ellipsoid/Library/). The earlier development and reusable results
live in [Ellipsoid-formalization](https://github.com/SofiaSL/Ellipsoid-formalization).

## Rebuild the blueprint

The [interactive proof map](https://sofia.lc/blog/ellipsoid_blueprint/) is
served from `ellipsoid_blueprint/`. To build a complete copy from the CLT
and its imports, run

```bash
python3 scripts/replay_blueprint.py
python3 ellipsoid_blueprint/build.py --require-complete
```

The replay builds both public files and checks the solution and its imports.
It verifies that the solution imports every module under `Ellipsoid/`, directly
or indirectly. The replay records the selected declarations, their dependencies
and axioms in `audit.json` and packages the Lean tree and manuscript in
`replay.zip`. The second command checks the report against the current checkout
and regenerates the static pages. The formal audit
covers Theorem 1.1. The paper graph follows the main manuscript.
The companion paper uses the covariance and centered-loss results in
Sections 8 and 9. Their Lean counterparts are listed as additional
results in the formal audit.

### Editing the paper graph

The blueprint follows the [machinascript](../ellipsoid_blueprint/machinascript.pdf).
Each numbered theorem, proposition, lemma and corollary has one entry in
[paper.json](../ellipsoid_blueprint/paper.json), keyed by its LaTeX label.
Section headings and statement order come from the manuscript. The section
notes include selected proof paths. An arrow along a path leads from a
prerequisite to a result that uses it.

- Write the result in `summary` and its proof idea in `idea`. For a
  result cited from the literature, use `idea` to explain the application
  and map source titles to HTTPS links in `references`.
- Put the mathematical inputs of the proof in `needs`, including
  those used when a proof resumes later. The renderer derives the reverse
  links and a path to the CLT. An explanatory reference to a later
  application belongs in the prose.
- List related declaration names in `lean` and additional file
  paths in `sources`. Use `formalNote` to explain a
  difference in formulation or proof. A declaration can support several
  results and a result can link to several declarations.
- Add each selected declaration once to [catalog.json](../ellipsoid_blueprint/catalog.json).
  The replay checks that the threshold proof depends on each selected
  declaration by following the types and proof terms. For a separate
  result outside this dependency graph, set `"additional": true`.
  The replay checks these declarations for extra axioms too. It records
  the dependencies among selected declarations in `audit.json`.

Run `python3 ellipsoid_blueprint/build.py --require-complete`
to preview changes to the paper graph using an existing replay. The build
checks the paper labels, dependency cycles, paths, reachability and links.
Replay after changing the Lean catalog or audited sources, and before
distributing a fresh archive. The checked-in paper and PDF need no LaTeX
installation for replay.

After editing [the TeX source](../ellipsoid_blueprint/machinascript.tex),
compile it with TikZ and synchronize the printed
numbers, titles, pages and file hashes in `paper.json`. The sync step uses
Poppler's `pdfinfo -dests` to record page numbers for browsers that cannot
follow named PDF destinations. Ordinary builds use the saved numbers.

```bash
(cd ellipsoid_blueprint && latexmk -pdf machinascript.tex && latexmk -pdf machinascript2.tex)
python3 ellipsoid_blueprint/check_sections.py
python3 ellipsoid_blueprint/build.py --sync-manuscript
python3 scripts/replay_blueprint.py
```

The companion paper [machinascript2.tex](../ellipsoid_blueprint/machinascript2.tex)
reads the numbers it cites from `machinascript.aux`, so compile it second.

The symbolic checks use SymPy. If the TikZ drawing changes, add
`--export-dolls` to the `--sync-manuscript` command to regenerate
the SVG used by GitHub and the blueprint. This requires `pdflatex`,
the `preview` package and `dvisvgm` with PDF support.

The sync step reads `machinascript.aux` and preserves the curated
dependencies. When the mathematical content changes, review the affected
entries, paths and Lean links.

Open [the local blueprint](../ellipsoid_blueprint/index.html) to preview it.
For static hosting, serve the generated pages alongside
[machinascript.pdf](../ellipsoid_blueprint/machinascript.pdf),
[machinascript2.pdf](../ellipsoid_blueprint/machinascript2.pdf),
[matryoshkas.svg](../ellipsoid_blueprint/matryoshkas.svg),
[favicon.svg](../ellipsoid_blueprint/favicon.svg),
`audit.json` and `replay.zip` from the same directory. The HTML embeds
styles, fonts and scripts. Use the replay script’s `--no-package` option
for checks that skip updating the download.

## Working locally

- Set `--threads N` on the build script to limit concurrent Lean processes.
  Budget about 3 GB of RAM per process.
- Lake can leave several gigabytes of module setup files. The build script
  prunes completed setup files by default. Pass `--no-prune` to keep them.
- Use `python3 scripts/check_file.py --warnings solution.lean` to check one
  file against compiled imports. Rebuild after changing an imported module.
- Regenerate the [module index](module-index.md) with `python3 scripts/module_index.py`.
  Pass `--all` to list the entire `Ellipsoid/` tree with line counts in `docs/module-index-all.md`.
