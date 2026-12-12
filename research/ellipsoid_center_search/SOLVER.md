# Matrix-free solver: mathematical and numerical details

## The problem being simulated

The rows of `X` are independent standard Gaussian vectors, retained in their
original form. The decision problem is

\[
\exists S\succeq0:\qquad x_i^\top Sx_i=1\quad(1\le i\le n).
\]

Changing the common right side from 1 to any positive number leaves the event
unchanged. Normalizing each observation to unit length **does change the
event**: the identity matrix would then always fit. This code never performs
that operation.

## Column whitening and a compact optimization problem

For full column rank `X`, compute the upper triangular Cholesky factor
`R` satisfying `R.T @ R = X.T @ X`, and set

\[
B=\sqrt{n/d}\,XR^{-1}.
\]

This is a common invertible change of coordinates, so feasibility is preserved.
It also gives `B.T @ B = (n/d) I` in exact arithmetic. If `T` is expressed in
these coordinates, the corresponding original-coordinate matrix is

\[
S=(n/d)R^{-1}TR^{-\top}.
\]

Let `P` subtract the mean of a vector, and define

\[
A(T)=\operatorname{diag}(BTB^\top),\qquad C(T)=PA(T).
\]

The original problem is equivalent to finding a matrix in

\[
T\succeq0,\qquad\operatorname{tr}T=1,\qquad C(T)=0.
\]

The common value of the quadratic forms is positive because `B` spans the
ambient space. In exact arithmetic it is `1/d`. The implementation computes
the actual common value again from the original observations before returning
a witness with right side 1.

The iterative optimization minimizes

\[
f(T)=\tfrac12\|C(T)\|_2^2
\]

on the trace-one positive semidefinite matrices. The default uses the small
interior floor `T >= 1e-5/d * I`, which improves the chance of recovering a
strictly positive definite witness. This floor is a numerical device, not a
change in the decision rule: a positive residual is never classified as
infeasibility. A very small feasible margin can require a smaller floor or a
longer refinement run.

## The two expensive linear operations

The forward map uses

```python
values = ((B @ T) * B).sum(axis=1)
```

The adjoint uses

```python
gradient = B.T @ (y[:, None] * B)
```

Both take `O(n d^2)` arithmetic and use `O(n d + d^2)` working memory. No
array of `n` dense `d by d` matrices is formed. No `n by n` Gram matrix is
formed during iteration. At the conjectured transition `n ~ d^2/4`, the
arithmetic per step is `O(d^4)` and the observation storage is `O(d^3)`.

Accelerated projected gradient uses cached `C(T_k)` and `C(T_{k-1})` to obtain
the extrapolated residual by linearity. An accepted iteration therefore needs
one forward operation and one adjoint operation. A rejected backtracking
candidate needs another projection and forward operation.

Projection onto the trace-one positive semidefinite matrices takes a symmetric
`d by d` eigendecomposition, followed by projection of its eigenvalues onto
the simplex. The small positive eigenvalue floor is included in this simplex
projection. This step costs `O(d^3)` arithmetic.

A power iteration supplies an initial step-size estimate. That estimate is
not a certified operator-norm upper bound and is not treated as one. Each
accepted step checks the quadratic backtracking inequality

\[
\|C(T_{\rm new}-Y)\|_2^2
\le L\|T_{\rm new}-Y\|_F^2,
\]

with an explicit floating-point slack. `L` doubles when the inequality fails.
The acceleration restarts when the step ceases to align with progress.

## Infeasibility checks

For any coefficient vector `y` with sum zero, set

\[
D=X^\top\operatorname{diag}(y)X.
\]

If `D` is positive definite, the original ellipsoid cannot exist. Indeed, a
putative nonzero positive semidefinite `S` would satisfy both

\[
\operatorname{tr}(DS)>0
\quad\text{and}\quad
\operatorname{tr}(DS)=\sum_i y_i x_i^\top Sx_i=\sum_i y_i=0.
\]

The candidate coefficients are recomputed in float64 as `C(T)`. They are
centered and normalized again, and `D` is formed using the original float64
observations. The smallest eigenvalue must exceed a relative guard, a
guard for the remaining centering error, and an absolute signed-Gram
accumulation guard proportional to
`gamma_(n+3) * sum(abs(y_i) * ||x_i||^2)`. The absolute term prevents exact
cancellation from becoming a tiny spurious positive eigenvalue. The GPU residual alone is never
accepted as evidence.

For the floor-free compact problem, a positive minimum of `f` does provide
such a separator: first-order optimality gives
`lambda_min(A*(C(T))) = ||C(T)||^2` at a minimizer. This identity explains why
the same iteration can find an infeasibility witness, but the implementation
uses the directly checked sign condition, not convergence of the objective.

## Feasibility checks

A small equality residual by itself is insufficient. The code first repairs
the affine constraints in float64. On trace-zero matrices, the relevant
adjoint is

\[
C_0^*(y)=\operatorname{tf}(B^\top\operatorname{diag}(Py)B),
\]

where `tf` subtracts the scalar trace part. With `r=C(T)`, solve

\[
(C C_0^*)v=r,
\qquad
T_{\rm repaired}=T-C_0^*v.
\]

This preserves trace one and removes the equality residual in exact
arithmetic. The matrix-free implementation uses preconditioned conjugate
gradients on the mean-zero coefficient space. Its operator applications use
the same forward and adjoint operations as the main iteration.

For `n <= 256`, automatic verification uses a dense Gram matrix instead:

\[
K=P\left[(BB^\top)\circ(BB^\top)-hh^\top/d\right]P,
\qquad h_i=\|b_i\|^2.
\]

Adding `11.T/n` removes the known null direction. A Cholesky solve supplies
the repair, and an approximate inverse supplies a numerical a-posteriori
lower spectral bound. If `H` is the augmented Gram matrix and `J` its computed
approximate inverse, the bound uses

\[
\|I-HJ\|_2\le\eta<1
\quad\Longrightarrow\quad
\lambda_{\min}(H)\ge (1-\eta)/\|J\|_2.
\]

One- and infinity-norm bounds replace the spectral norms in the computation.
The remaining residual is then converted into a bound on the Frobenius norm
of the remaining affine correction. This must be smaller than the positive
eigenvalue margin. Dense verification can also be requested explicitly, but
its `O(n^2)` memory and `O(n^3)` factorization work make it unsuitable as the
default for large dimensions.

The matrix-free CG mode checks convergence, the original-coordinate equality
residual, and a positive eigenvalue margin after repair. It does not supply a
rigorous lower bound on the nonzero singular values of the equality map.

Both modes are **float64 numerical verification**, not outward-rounded
interval arithmetic or exact rational certification. The output records that
distinction. The tolerance guard is deliberately larger than machine epsilon,
but a publication-quality numerical study should also repeat selected cases
with tighter tolerances and an independent high-precision or conic solver.

## Unresolved cases and warm starts

An iteration limit, failed linear solve, insufficient eigenvalue margin, or
insufficient equality accuracy gives `unknown`. Such a case is not a negative
sample and must not be silently omitted from the probability estimate.

The returned `_warm` matrix is in the original observation coordinates.
Consequently it can be transformed into the new whitened coordinates when a
prefix of the same Gaussian sequence is extended or shortened. A returned
feasible `_witness` has `x_i.T @ S @ x_i = 1`; a returned infeasible `_witness`
is the separating coefficient vector.

## CPU and Intel GPU execution

`device="numpy"` uses NumPy/SciPy and requires no PyTorch installation.
`device="xpu"` imports PyTorch lazily and requires `torch.xpu.is_available()`.
All accelerator matrix arithmetic follows the requested `dtype`; the
verification remains float64 on the CPU.

The default `eig_device="cpu"` explicitly transfers only the small `d by d`
iterate for its spectral projection. This supports Intel XPU builds whose
eigensolver falls back to CPU. `eig_device="device"` requires the device
eigensolver to work, and `eig_device="auto"` attempts it then records a
fallback when PyTorch raises an unsupported-operation error. An internal
PyTorch fallback may still be silent; profiling on the user's actual system
is needed to determine where that kernel executes.

The code does not claim to be a benchmark-optimal Intel GPU kernel. It is a
matrix-free implementation with independently checked outcomes, suitable for
profiling and refinement. For small dimensions, CPU execution can be faster
than repeated accelerator/CPU eigensolver transfers. For larger dimensions,
the dense matrix multiplies are the main GPU opportunity. Batched independent
instances and a native device eigensolver are the next optimizations to judge
from measured profiles, rather than from advertised GPU throughput.
