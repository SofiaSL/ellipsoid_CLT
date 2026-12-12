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
also imports `proof.all` and checks the project and challenge namespaces for
dependencies beyond `propext`, `Classical.choice` and `Quot.sound`.

For the detailed probability estimates and the drift calculation, run

```bash
lake env lean scripts/check_critical_clt.lean
lake env lean scripts/check_angular_coefficient.lean
```

The [interactive proof map](../blueprint/index.html) is self-contained.
To rebuild its dependency graph and axiom report from the compiled CLT, run

```bash
python3 scripts/replay_blueprint.py --clt --no-package
python3 blueprint/build.py --require-complete
```

The replay audits the project modules imported by the solution. Its source
digest ties the report to the checkout. Omitting `--no-package` also writes
a replay archive. The separate repository-wide replay includes exploratory
modules outside the CLT proof.

## Working locally

- Set `--threads N` on the build script to limit concurrent Lean processes.
  Budget about 3 GB of RAM per process.
- Lake can leave several gigabytes of module setup files. The build script
  prunes completed setup files by default. Pass `--no-prune` to keep them.
- Use `python3 scripts/check_file.py --warnings solution.lean` to check one
  file against compiled imports. Rebuild after changing an imported module.
- Regenerate the [module index](module-index.md) with `python3 scripts/module_index.py`.
