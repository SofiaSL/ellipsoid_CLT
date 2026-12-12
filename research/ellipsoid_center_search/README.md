# Searching for the center of the ellipsoid-fitting CLT

This package studies **the original Gaussian rank-one problem**:

\[
x_i\stackrel{\mathrm{iid}}\sim N(0,I_d),\qquad
\exists S\succeq0:\quad x_i^T Sx_i=1\quad(1\leq i\leq n).
\]

It estimates the transition location in

\[
m_d=\frac{d^2}{4}+\beta d+o(d),
\]

without fixing \(\beta\) or the width. The previous lemma package proposed
\(\beta=1/4\) and \(\sigma^2=4/\pi^2-1/4\), but their identification for the
rank-one model was explicitly an unproved step. Those values are benchmarks,
not assumptions in the solver or statistical fit. An additive constant such
as the previous \(+1\) is a separate, substantially harder numerical target.

## Quick start on Linux / Intel Arc Pro B70

Use the Intel GPU driver appropriate to your distribution. The official
PyTorch XPU wheels contain their runtime dependencies; compiling oneAPI or
installing Intel Extension for PyTorch is not required for this implementation.

```bash
cd ellipsoid_center_search
python3 -m venv .venv
source .venv/bin/activate
python -m pip install --upgrade pip
python -m pip install torch --index-url https://download.pytorch.org/whl/xpu
python -m pip install -e .
python -m ellipsoid_search doctor --output hardware.json
```

The package also runs without Torch:

```bash
python -m pip install -e .
python -m ellipsoid_search doctor
```

`--device numpy` means NumPy/SciPy CPU, `--device cpu` means Torch CPU, and
`--device xpu` means Intel GPU matrix products. XPU requests fail explicitly if
the device is unavailable. The code never silently substitutes a CPU search.

### Benchmark before choosing production sizes

```bash
python -m ellipsoid_search benchmark \
  --dims 64 128 256 --devices numpy xpu \
  --steps 30 --threads 4 --output benchmark.json
```

Repeat with `--threads 1`, and, if the device reports FP64 support,
`--dtype float64`. Compare complete iteration time, including transfers and
PSD projection. This is a kernel benchmark, **not** a convergence or
trials-per-second prediction. Actual iteration counts and verification costs
come from a pilot search. Small problems can favor the CPU.

### Pilot: independent feasibility trials

```bash
python -m ellipsoid_search grid \
  --device xpu --dtype float32 --threads 4 \
  --dims 32 64 96 128 \
  --offsets=-0.5,0,0.25,0.5,1 \
  --reps 30 --seed 20261210 \
  --output pilot.jsonl --report pilot_report.json
```

An offset `t` requests \(n=\operatorname{round}(d^2/4+td)\), with the exact
integer recorded. Here there are 30 independent clouds per grid cell, so 150
trials per dimension. The Gaussian clouds at different `n` are independent.
The cloud is generated in CPU FP64 and retained as the authoritative sample;
changing the optimization precision does not change the experiment.

Inspect the feasibility counts and the fractions of unknown outcomes before
planning the next grid. A pilot with a center away from the original grid
should be followed by a wider or recentered grid. Fix the sample counts of the
production run in advance; repeatedly stopping on an ordinary confidence
interval gives it a different coverage interpretation.

Rerunning exactly the same command resumes completed work. Appending more
replicates is as simple as increasing `--reps`. Existing sample identities are
not counted twice. Each completed sample is flushed to the append-only JSONL
file, including solver settings, timings, residuals, and numerical margins.
Only one process may write a checkpoint; use separate files for separate jobs.

### Refine unresolved samples

Iteration limits and ambiguous margins produce `unknown`, never `infeasible`.
Use the identical dimension/offset/replicate/seed design and checkpoint:

```bash
python -m ellipsoid_search grid \
  --device numpy --dtype float64 --threads 1 --workers 4 \
  --dims 32 64 96 128 \
  --offsets=-0.5,0,0.25,0.5,1 \
  --reps 30 --seed 20261210 \
  --max-iter 80000 --floor-fraction 1e-7 --retry-unknown \
  --output pilot.jsonl --report pilot_report.json
```

This reruns only the unresolved samples. Use `--device xpu --workers 1` instead
if FP64 is supported and benchmarks favor that path. A previously resolved
sample is not replaced with a failed retry. Opposite resolved classifications
for the same sample raise an error requiring inspection.

`--retry-factor 2` also allows an immediate warm retry of an unknown sample
with twice the iteration budget and the same precision. `--floor-fraction`
controls an interior search aid, not the accepted feasibility event. Reducing
it can help near-boundary feasible instances; it cannot turn a failed search
into a negative observation.

### Analyze and merge runs

```bash
python -m ellipsoid_search analyze pilot.jsonl \
  --bootstrap 300 --output analysis.json
```

The command can take several checkpoint paths. Retries and identical sample
IDs are deduplicated. Disjoint seeds give independent runs. Fixed grid jobs can
also be split using `--shards K --shard-index j` with a different output file
per shard; for a single GPU, one active GPU process is the recommended default.

The fit uses

\[
p_d(n)\approx\Phi\left(\frac{c_d-(n-1/2)}{s_d}\right),\qquad
\beta_d=\frac{c_d-d^2/4}{d}.
\]

Both \(c_d\) and \(s_d\) are free. The half-integer continuity convention is
recorded and can be changed with `--continuity-correction`; it cannot identify
an order-one theoretical correction. A finite-dimensional probit center need
not equal the threshold mean.

The report gives counts, probability bounds, approximate Monte Carlo intervals,
center and width fits, a lack-of-fit diagnostic, and extrapolations in \(1/d\).
An unresolved outcome withholds the main fit for its dimension. The unknown
observations remain in the conservative empirical probability bounds
\([F/R,(F+U)/R]\). They are never dropped as if solver failure were random.

The fits \(\beta_d=\beta+b/d\) and \(\beta+b/d+c/d^2\) are diagnostic models.
Their standard errors do not include finite-size bias or model misspecification.
Larger dimensions and sensitivity to removing small dimensions are necessary
before asserting a limiting coefficient.

### Coupled-prefix thresholds

```bash
python -m ellipsoid_search threshold \
  --device xpu --dtype float32 --threads 4 \
  --dims 64 96 128 --reps 100 --seed 314159 \
  --bracket-width 1 --max-calls 32 \
  --output thresholds.jsonl --report thresholds_report.json
```

For each replicate the search uses one Gaussian sequence and the monotone
event that its first `n` points fit. It retains an inclusive integer interval
`[lo,hi]` containing \(N_d\). `--bracket-width 0` requests an exact integer
threshold. The Gaussian almost-sure starting bounds are
\(d\le N_d\le d(d+1)/2\). An unknown probe never changes either endpoint.
The search can work around an unresolved probe; every result retains its
queries and final interval. Warm matrices are transported through the changing
column-whitening coordinates.

The analyzer reports bounds on the empirical threshold mean and quantiles,
including every unresolved interval. It does not count correlated prefix
queries as independent Bernoulli observations or assume that censoring is
independent of solver difficulty. Threshold means also require tail control
if one wants to identify them with the center of a limiting CLT.

## Implementation

### An exact reduction, not a Gaussian surrogate

For a full-column-rank \(n\times d\) point matrix \(X\), let
\(R^TR=X^TX\) be its Cholesky factorization, and set

\[
B=\sqrt{n/d}\,XR^{-1},\qquad B^TB=(n/d)I.
\]

The original fitting event is equivalent to finding

\[
T\succeq0,\quad\operatorname{tr}T=1,\quad
P\,\operatorname{diag}(BTB^T)=0,
\qquad P=I-\mathbf1\mathbf1^T/n.
\]

The common reading is then \(1/d\), and
\(S=nR^{-1}TR^{-T}\) has original readings 1. This is an invertible congruence
and a positive rescaling. **The individual Gaussian row lengths are retained.**
Normalizing each point to the unit sphere would change the problem and make
the identity matrix an immediate fit.

The optimizer minimizes the convex objective

\[
f(T)=\tfrac12\|P\operatorname{diag}(BTB^T)\|_2^2
\]

over the trace-one PSD slice, using accelerated projected gradient with
backtracking and restart. A small eigenvalue floor is an interior search aid;
final classifications are checked against the original event.

### The GPU work

The only large data array is \(B\), of shape \(n\times d\). Operators use

```python
q = ((B @ T) * B).sum(axis=1)
r = q - q.mean()
gradient = B.T @ (r[:, None] * B)
```

No `diag(r)`, `n by n` matrix, or `n by d*d` feature matrix is formed by the
optimization loop. Forward values are cached and extrapolated by linearity,
so an accepted step uses one forward and one adjoint matrix product. Extra
backtracking attempts cost an additional forward product. A power iteration
only initializes the step size; a backtracking condition checks each step.

The PSD/trace projection diagonalizes one \(d\times d\) matrix, projects its
eigenvalues onto a simplex, and reconstructs it. In the default hybrid XPU
path this is explicitly performed in CPU FP64. The \(n\times d\) matrix stays
on the GPU, while only a \(d\times d\) iterate crosses for projection.

At \(n\sim d^2/4\), storage is \(O(d^3)\) and dominant work per accepted
iteration is \(O(d^4)\), plus \(O(d^3)\) eigenvalue work. The leading two GEMMs
cost about \(d^4\) floating-point operations. One FP32 point matrix occupies
about \(d^3\) bytes:

| d | n near d²/4 | One FP32 point matrix |
|---:|---:|---:|
| 128 | 4,096 | 2 MiB |
| 256 | 16,384 | 16 MiB |
| 512 | 65,536 | 128 MiB |
| 1,024 | 262,144 | 1 GiB |
| 2,048 | 1,048,576 | 8 GiB |

The table is not a total-memory estimate. Matrix-product workspaces, CPU FP64
inputs and whitening buffers, verification, and runtime allocations add to it.
Doubling dimension multiplies dominant per-iteration work by about 16 even
before iteration counts change. The 32 GB capacity is useful, but run time is
likely to constrain production dimensions before the bare point array does.

### Intel-specific choice

Intel officially lists the Arc Pro B70 as a 32 GB Xe2 GPU. Native PyTorch XPU
is the supported high-level path. At the inspected PyTorch 2.15.0 XPU commit,
`_linalg_eigh.eigenvalues` is explicitly registered for CPU fallback. Therefore
this package does not advertise `torch.linalg.eigh(xpu)` as a native GPU
eigensolver. `--eig-device cpu` makes the transfer and compute location clear.
The optional device route is provided for future library versions; a tensor's
reported device alone does not establish where its eigensolve ran.

FP64 capability is queried from the actual device, not inferred from older Arc
products. The baseline uses FP32 for iterative matrix products and FP64 for
checks. It does not enable AMP, FP16, or BF16. GPU timings synchronize before
and after measurement. CPU BLAS thread counts are explicit; do not launch many
CPU workers each with the full CPU thread count.

### Numerical classification

A small objective value alone is insufficient to declare feasibility.

* **Feasible:** repair affine equality residuals in CPU FP64, then verify a
  positive eigenvalue gap and small relative residual on the original \(X\).
  Small instances also use a dense inverse bound. Larger instances use
  matrix-free conjugate gradients, retaining the residual and margin.
* **Infeasible:** find a centered vector \(y\) for which
  \(X^T\operatorname{diag}(y)X\) is positive definite. Such a separator is
  incompatible with a nonzero PSD fit whose readings are all equal. Its
  eigenvalue gap and centering error are checked in CPU FP64.
* **Unknown:** neither numerical witness passes. This includes iteration
  limits, singular/ill-conditioned inputs, and boundary ambiguity.

These are **numerically checked witnesses, not interval-arithmetic proofs**.
In particular, the large-instance CG verification does not compute a rigorous
lower singular-value bound for the affine map. The stored margins, tighter
reruns, and independent small-d SDP comparisons are part of the numerical
validation. This implementation is a research experiment, not a formal proof
that a finite set of real-valued random samples has been classified exactly.

## Independent validation

```bash
python -m pip install -e '.[reference]'
python -m unittest discover -s tests -v
python -m ellipsoid_search compare \
  --dims 8 12 16 --offsets=-0.5,0.25,1 --reps 5 \
  --threads 1 --output comparison.json
```

The reference solves the original unwhitened max-margin SDP with
CVXPY/Clarabel. It is deliberately restricted to small dimensions; it is not
the large-scale Monte Carlo backend. The tests also compare generic
two-dimensional cases with the exact three-variable linear algebra reduction,
exercise both numerical witnesses, and verify censoring and resume behavior.

The `examples` directory contains the actual CPU pilot, independent
comparisons, benchmark, and environment record produced while building this
package. See `VALIDATION.md` for the scope and measured results. Intel GPU
execution was not available in that environment.

## How much sampling is needed?

Using the conjectured \(\sigma_\star\approx0.39406\) only for planning, independent
binary trials near the transition midpoint with known width give

\[
\mathrm{SE}(\widehat\beta)\approx
\sigma_\star\sqrt{\frac{\pi}{2R}}\approx\frac{0.494}{\sqrt R}.
\]

A nominal 95% halfwidth 0.01 needs roughly 9,400 such trials at one dimension,
before width estimation or finite-size uncertainty. Fully observed thresholds
would need roughly 6,000 samples under the same width assumption, but each
threshold costs multiple solves. The implementation therefore begins with
independent binary trials and supplies thresholds as a diagnostic alternative.

Resolving an additive order-one term requires coefficient precision of order
\(1/d\), and hence roughly \(d^2\) samples under these assumptions. First test
the order-\(d\) coefficient and the width; do not start by attempting to
distinguish \(+1\) from \(+1/2\).

## Files and next optimizations

* `solver.py`: matrix-free optimization and numerical verification.
* `experiment.py`, `cli.py`: seeded trials, prefix search, checkpoints, CLI.
* `analysis.py`, `STATISTICS.md`: inference and unknown-outcome treatment.
* `diagnostics.py`: hardware report and complete-iteration profiling.
* `reference.py`: optional independent SDP comparison.
* `tests/`, `examples/`, `VALIDATION.md`: checks and measured examples.

This version implements the main asymptotic memory saving, cached forward
operators, explicit hybrid projection, and early numerical classification.
Further changes should follow the B70 profile: batched independent instances
to amortize launches for small d; a native SYCL eigensolver only if projection
is the bottleneck; device-side FP64 repair if verification dominates; and
chunked/reused matrix-product buffers at dimensions where memory matters.
Those extensions are not claimed implemented or faster without measurement.

## Primary software/hardware sources

Sources checked 2026-12-10:

* [Intel Arc Pro B70 specifications](https://www.intel.com/content/www/us/en/products/sku/245797/intel-arc-pro-b70-graphics/specifications.html)
* [PyTorch: getting started on Intel GPU](https://docs.pytorch.org/docs/2.15/notes/get_start_xpu.html)
* [PyTorch XPU device properties](https://docs.pytorch.org/docs/main/generated/torch.xpu.get_device_properties.html)
* [PyTorch XPU synchronization](https://docs.pytorch.org/docs/main/generated/torch.xpu.synchronize.html)
* [PyTorch 2.15 XPU dependency pin](https://github.com/pytorch/pytorch/blob/v2.15.0/third_party/xpu.txt)
* [Pinned XPU CPU-fallback registrations](https://github.com/intel/torch-xpu-ops/blob/1dda266ddce157e43453a12432f3a35619981456/src/ATen/native/xpu/XPUFallback.cpp)
* [CVXPY semidefinite programs](https://www.cvxpy.org/examples/basic/sdp.html)

The mathematical reductions and experimental-design formulas above are
derived directly for this package. No comparison theorem between rank-one
measurements and a Gaussian matrix surrogate is used.
