# Validation and pilot results

Date: 2026-12-10. These are numerical experiments, not a proof of a CLT or its
centering. The local machine has NumPy/SciPy and CPU execution. Intel XPU
hardware and Torch execution were unavailable; the GPU path has not been
benchmarked or executed here.

## Correctness checks

The final test suite has **31 passing tests**. It covers the forward/adjoint
identity, whitening congruence, trace-one PSD projection, primal and dual
witnesses, 50 independent two-dimensional cases checked by direct linear
algebra, positive finite tolerance validation, and a cancellation regression.
Experiment tests check prefix off-by-one behavior for every possible threshold
in several small dimensions, unknown-containing intervals, reproducible RNG
prefixes, sharding, duplicate retries, checkpoint repair, and contradictory
classification detection. Statistical tests check the likelihood derivatives,
free center/width recovery, uncertainty output, and preservation of unknowns.

The independent original-coordinate CVXPY/Clarabel SDP comparison agreed on
all **47** samples:

* 45 samples at d = 8, 12, 16, with three sample sizes at each dimension.
* 2 samples at d = 32, n = 264, exercising the larger-instance CG repair path.

The cancellation audit exposed a real edge case: an exactly zero dual matrix
could appear as a tiny positive scalar after floating-point cancellation.
The final solver includes an absolute matrix-formation allowance as well as
relative eigenvalue and centering allowances. Every one of the **253** accepted
infeasible pilot samples was checked against a conservative upper bound for
the additional allowance; all passed. The audit and script are included.

## Pilot design and observed counts

The pilot has **450 independent Gaussian samples**: 30 replicates at five
offsets for each d = 16, 32, 64. The offset is t = (n-d²/4)/d.

| d | t = -0.5 | t = 0 | t = 0.25 | t = 0.5 | t = 1 |
|---:|---:|---:|---:|---:|---:|
| 16 | 27/30 | 23/30 | 14/30 | 11/30 | 1/30 |
| 32 | 26/30 | 19/30 | 12/30 | 5/30 | 0/30 |
| 64 | 27/30 | 15/30 | 12/30 | 5/30 | 0/30 |

Entries are the number of numerically checked feasible samples. The final
counts are 197 feasible, 253 infeasible, and **zero unresolved**.

The first pass used FP32 optimization, a 10,000-iteration budget, and CPU FP64
verification. It left two d=64 cases unresolved. Rerunning those same samples
in FP64 with a smaller interior floor classified both as infeasible:

| Sample | FP64 iterations | Rerun seconds |
|---|---:|---:|
| d=64, n=1024, rep=3 | 7,900 | 10.61 |
| d=64, n=992, rep=17 | 39,700 | 51.84 |

The seed is 20261210; the exact SeedSequence definition is in experiment.py.
Retries do not add observations. Both the initial attempts and refinements
remain in the checkpoint.

## Fitted finite-dimensional centers

The free probit fit uses p_d(n) = Phi((c_d-(n-1/2))/s_d). Thus c_d is the
latent threshold center, and the fitted 50% point in n is c_d+1/2. The quantity
beta_d = (c_d-d²/4)/d is reported below.

| d | Estimated beta_d | Approximate 95% interval | Estimated s_d/d |
|---:|---:|---:|---:|
| 16 | 0.2247 | [0.1084, 0.3410] | 0.4952 |
| 32 | 0.0745 | [-0.0348, 0.1837] | 0.4424 |
| 64 | 0.0530 | [-0.0564, 0.1623] | 0.4345 |

These are approximate, pointwise **Monte Carlo** intervals conditional on a
probit curve. They do not cover finite-size bias, numerical errors, or curve
misspecification. With only 150 samples per dimension, this is a pilot, not an
estimate precise enough to settle an asymptotic constant.

The finite-d estimates motivate testing centers below the earlier proposed
order-d coefficient of 1/4. A fit beta_d = beta + b/d gives beta about -0.022,
with a conditional interval about [-0.157, 0.114], but it has only one residual
degree of freedom. There are not enough dimensions to fit a quadratic inverse-d
correction with a residual degree of freedom or test dropping the smallest
dimension. That extrapolation should not be treated as a limiting result.

The fitted width decreases toward the conjectured 0.3941, but its intervals
are broad. More dimensions and a larger production design are necessary to
test both constants.

## CPU timing from the pilot

The first pass ran four independent CPU workers with one BLAS thread each.
These wall times depend on this machine and concurrent load. They are not GPU
predictions or universal solver benchmarks.

| d | Median seconds/trial | 90th percentile | Median accepted iteration count |
|---:|---:|---:|---:|
| 16 | 0.016 | 0.035 | 100 |
| 32 | 0.051 | 0.120 | 200 |
| 64 | 0.283 | 0.771 | 200 |

The difficult cases above demonstrate why the median is insufficient for
estimating the cost of a long run. The latest code records whitening, setup,
verification, and optimization times separately. The CPU kernel benchmark
includes FP64 spectral projection to match the default production solver.

## Prefix search check

The included prefix demo recovered ten exact integer thresholds at d=8,16,
using five independent sequences per dimension. Each threshold used 4–7
prefix queries. This validates the coupled-prefix execution path; ten samples
are not a distributional experiment. Its output retains every prefix query
and is analyzed as ten threshold observations.

## Reproduction

The README contains the installation and command-line instructions. The
examples directory includes the raw pilot JSONL, final report, independent
comparison reports, numerical-guard audit, CPU environment and benchmark,
prefix demo, and generated plot. `scripts/plot_pilot.py` reproduces the figure.
Checkpoint metadata records the software versions, source hash at invocation,
seed and solver settings; timing changes are expected across machines and
library versions.
