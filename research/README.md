# Ellipsoid CLT research

The [CLT guide](../docs/critical-clt.md) and [Lean statement](../challenge.lean)
give the current result. The [machinascript](manuscript/machinascript.pdf)
([TeX](manuscript/machinascript.tex)) is the full proof; the docs and the
blueprint cite its numbered results. The [43-page draft](manuscript/sections.pdf)
it revises stays alongside. The [notes archive](notes/) preserves earlier manuscripts,
experiments and working hypotheses in their historical context.

## Reproduce the numerical evidence

The [center search](ellipsoid_center_search/README.md) includes the solver, tests,
pilot data and [paired capacity experiments](ellipsoid_center_search/paired_large/global_capacity/README.md).
The [evidence note](notes/signed-angular-ghost-evidence.md) explains the estimates
and how to generate new trials.

This checkout has a local Python environment. To recreate it on another machine,
run these commands from the repository root. The CPU checks work without Torch.
The center search README covers optional Intel GPU support.

```bash
cd research/ellipsoid_center_search
python3 -m venv .venv
.venv/bin/python -m pip install -e '.[reference,plots]' sympy mpmath jsonschema scs
```

From `research/ellipsoid_center_search`, run the tests and replay the 15 estimates
from 7,936 saved pairs. This leaves the original results untouched.

```bash
.venv/bin/python -m unittest discover -s tests
archive=paired_large/global_capacity
report=$(mktemp)
.venv/bin/python scripts/endpoint_replication_report.py "$archive" \
  "$archive/replication_d48" "$archive/precision_d48" \
  "$archive/replication_d64" "$archive/grid_d64" --workers 8 > "$report"
diff -u "$archive/endpoint_evidence.json" "$report"
```

## Earlier work

- The [original agenda](clt/ellipsoid_clt_research_agenda.json) and
  [work packages and reviews](clt/ellipsoid_clt_answers/) came from `graph_matrices`.
  The [critical-center handoff](clt/ellipsoid_clt_critical_center_handoff.json)
  and [responses](clt/ellipsoid_clt_answers/cc/) cover the centering calculations.
- [First](clt/ellipsoid_clt_answers/zo/) and [second](clt/ellipsoid_clt_answers/zo2/)
  rounds study the outer zero-one window. The [proof notes and audits](clt/round_parallel_lean/)
  from `ellipsoid_sharpened` accompany the [tighter window](../tighter/main.lean).
- [Draft discussion](clt/ellipsoid_sharpened.html), [fitting notes](clt/fitting_ellipsoid.md)
  and [iteration code](clt/ellipsoid_iteration.py) record earlier work.

The saved reports and archives retain original paths and checksums. The unpacked
scripts resolve local inputs here. Run older scripts from their own directories
with the center search environment activated. Some append to trials or rebuild
bundles in place, so use a scratch copy of `clt/` for those runs.

Some older simulations use Python's default multiprocessing mode. If Python 3.14
cannot open a forkserver socket in a restricted session, use `spawn` as in the
center search. For example, from `clt/ellipsoid_clt_answers/cc/CC-WP01_work`
with the environment active, run one small trial in a temporary file.

```bash
python -c '
import multiprocessing as mp, runpy, sys
mp.set_start_method("spawn")
sys.argv.pop(0)
runpy.run_path(sys.argv[0], run_name="__main__")
' prefix_threshold.py "$(mktemp)" 6 1 R 1
```

The full WP07 archive stays local. To reconstruct it from its two parts on a
fresh checkout, run the following from the repository root.

```bash
cd research/clt
bundle=ellipsoid_clt_answers/review1/WP07_corrections_and_reproducible_conditioning_bundle.tar.gz
cat "$bundle".part-* > "$bundle"
sha256sum -c "$bundle.sha256"
```
