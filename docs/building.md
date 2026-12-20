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

The [statement check](../scripts/check_main_statements.lean) pins the sample size,
prefix interpretation, center, scaling and variance. It prints the fitting
predicate, Gaussian law and solution axioms. The [axiom audit](../scripts/check_axioms.lean)
checks all declarations from the solution and its project imports, including
private declarations. It rejects imports from the earlier proof and checks
that the CLT depends on the midpoint, score, averaging and final probability
arguments. It also checks that the light-tail bound of Lemma 6.18 and
the exceptional-weight bound of Proposition 6.22 both use the same
Gaussian game estimate and concentration inequality. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The active source tree consists of the public pair, [main](../main.lean)
and [Ellipsoid](../Ellipsoid/). The CLT-specific modules are in
[CLT](../Ellipsoid/CLT/) and the supporting estimates in
[Library](../Ellipsoid/Library/). In the full checkout the original modules remain available
as separate targets. They define many of the same names, so run checks
of those modules in a separate Lean process.

The full checkout also supports checks on the earlier development.
These commands use the archived tree and are separate from the CLT replay.

```bash
lake build roadmap.ellipsoid_clt
lake env lean scripts/check_critical_clt.lean
lake env lean scripts/check_angular_coefficient.lean
```

## Rebuild the blueprint

The [interactive proof map](https://sofia.lc/blog/ellipsoid_blueprint/) is
served from `ellipsoid_blueprint/`. To build a complete copy from the CLT
and its imports, run

```bash
python3 scripts/replay_blueprint.py --clt
python3 ellipsoid_blueprint/build.py --require-complete
```

The replay checks the Lean declarations and records their dependencies
and axioms in `audit.json`. It also builds `replay.zip` with the standalone
Lean tree and manuscript. The second command checks the report against
the current checkout and regenerates the static pages. The formal audit
covers Theorem 1.1. The paper graph also covers Section 8 and Appendix B.

### Editing the paper graph

The blueprint follows the [machinascript](../research/manuscript/machinascript.pdf).
Each numbered theorem, proposition, lemma and corollary has one entry in
[paper.json](../ellipsoid_blueprint/paper.json), keyed by its LaTeX label.
Section headings and statement order come from the manuscript. The section
notes include selected proof paths. An arrow along a path leads from a
prerequisite to a result that uses it.

- Write the result in `summary` and its proof idea in `idea`.
- Put the mathematical inputs of the proof in `needs`, including
  those used when a proof resumes later. The renderer derives the reverse
  links and a path to the CLT or one of the extension theorems. An explanatory reference to a later
  application belongs in the prose.
- List related declaration names in `lean` and additional file
  paths in `sources`. Use `formalNote` to explain a
  difference in formulation or proof. A declaration can support several
  results and a result can link to several declarations.
- Add each selected declaration once to [catalog.json](../ellipsoid_blueprint/catalog.json).
  The Lean replay checks this catalog and records the formal dependency graph
  separately in `audit.json`. Kernel status applies to declarations.

Run `python3 ellipsoid_blueprint/build.py --require-complete`
to preview changes to the paper graph using an existing replay. The build
checks the paper labels, dependency cycles, paths, reachability and links.
Replay after changing the Lean catalog or audited sources, and before
distributing a fresh archive. The checked-in paper and PDF need no LaTeX
installation for replay.

After editing the manuscript, compile it with TikZ and synchronize the printed
numbers, titles, pages and file hashes in `paper.json`. The sync step uses
Poppler's `pdfinfo -dests` to record page numbers for browsers that cannot
follow named PDF destinations. Ordinary builds use the saved numbers.

```bash
(cd research/manuscript && latexmk -pdf machinascript.tex)
python3 ellipsoid_blueprint/build.py --sync-manuscript
python3 scripts/replay_blueprint.py --clt
```

The sync step reads `machinascript.aux` and preserves the curated
dependencies. When the mathematical content changes, review the affected
entries, paths and Lean links.

Open [the local blueprint](../ellipsoid_blueprint/index.html) to preview it.
The canonical PDF is [research/manuscript/machinascript.pdf](../research/manuscript/machinascript.pdf).
The public URL in the blueprint uses a relative symlink to this file.
The renderer never writes a second PDF. In an extracted replay or a
checkout without symlink support, rebuilding the HTML links directly to
the PDF in the manuscript directory.

For static hosting, copy the generated pages, the audit and the replay
archive into the site directory together with the canonical PDF.
Dereference the symlink when copying the directory. The HTML embeds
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
  The optional `--all` flag writes the full library index to `docs/module-index-all.md`.
