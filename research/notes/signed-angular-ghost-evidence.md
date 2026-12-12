# Numerical tests of signed angular–ghost balance

These experiments tested the historical zero-gap conjecture.
The [Lean proof](../../roadmap/ellipsoid_clt_signed_gap.lean) now gives the
strictly positive limit of the gap at each fixed critical offset.
See the [CLT guide](critical-clt.md) for the two centers.

The one-leg surrogate captures a sizable shift in fitting probability.
The harder side of the new grid, $\alpha=-0.4$, still favors the true model by
2.65 percentage points at $d=48$ and 4.64 points at $d=64$. The available
dimensions do not establish that this residual tends to zero. The closest
literature result gives a signed interpolation identity for smooth
statistics of rank-one measurements. Controlling its remainder for the
optimized fit is open.

## Which probability is at issue?

Let $P_T(d,m)$ be the probability that $m$ independent Gaussian points in
$\mathbb R^d$ admit an origin-centered ellipsoid fit, allowing a semidefinite
fitting matrix. For one-leg rows $J_i$, let $P_J(d,m)$ be the probability that
some nonzero positive semidefinite $X$ and common scalar $b$ satisfy
$\operatorname{tr}(J_iX)=b$ for every $i$. Each row uses a traceless Gaussian
matrix and an independent ghost radius.
A third model $F$ uses a traceless Gaussian matrix and the original radius
on both factors. Define $\Delta(d,m)=P_T(d,m)-P_J(d,m)$.
The Lean telescoping identity and its vanishing error make $\Delta$ the
quantity to test. [Definitions of all three models](signed-angular-ghost-balance.pdf) · [Endpoint equivalence](../../roadmap/ellipsoid_clt_transfer.lean)

The original conjecture asks for agreement throughout $m=d^2/4+O(d)$.
In fact, the quantifiers give the following equivalent limit for every fixed $K>0$.

$$
\sup_{|m-d^2/4|\le Kd}|\Delta(d,m)|\longrightarrow0 .
$$

To see this, take a putative subsequence of violating row counts. Their
rescaled offsets have a convergent subsequence. Rounding the limiting
schedule at the other dimensions gives a full sequence contradicting the
lemma. Conversely, every convergent offset sequence lies in one of these
bands eventually. Changing the linear centering constant only relabels the
offsets. This formulation makes no assumption about the common profile.

## Numerical experiment

We used $m=\operatorname{round}(c_d-\alpha d)$ with
$c_d=d(d+1)/4-16d/(9\pi^2)$. A positive offset means fewer points.
Each independent trial supplied one true design and one one-leg design
with the same squared radii. For each design a semidefinite program bounded
the maximum attainable radius along the sampled inverse-radius direction.
A positive definite normal to the slice ensures the common measurement
level of any nonzero fit is positive. The solver checks this condition.
It also checks primal and dual witnesses against the original matrices.

For each pair we integrated the finite-dimensional conditional distribution
of the radius given its direction and the primary-to-total radius ratios.
The two resulting crossing probabilities give a paired estimate of $\Delta$.
This uses the two specified row laws directly and requires no Gaussian limit
for the fitting probability. The pointwise intervals use Student critical
values and the empirical standard errors of the lower and upper paired scores
separately. The calculations use double precision. The raw fit outcomes
provide a second check on the same trials. [Capacity method](critical-clt-global-radius.md) · [Analytic solver tests](../ellipsoid_center_search/tests/test_global_capacity.py)

We ran 6,208 fresh pairs and combined them with 1,728 archived pairs at
smaller dimensions. All 12,416 new true and one-leg capacities had numerical
brackets narrower than 0.001. Direct classification at the sampled radius
was ambiguous for 15 new pairs. Their bounds enter every integrated estimate.
The table gives $100(P_T-P_J)$ in percentage points with approximate
pointwise 95% intervals. Rows at $d=16,24,32$ use 192 pairs per offset,
those at $d=48$ use 1,728, and those at $d=64$ use 256, 512 and 256,
respectively. [All 15 estimates, including separate fitting probabilities, raw counts and simultaneous intervals](../ellipsoid_center_search/paired_large/global_capacity/endpoint_evidence.json)

| Dimension | $\alpha=-0.4$ | $\alpha=0$ | $\alpha=+0.4$ |
|---:|---:|---:|---:|
| 16 | +7.67 [1.63, 13.71] | +5.13 [−1.81, 12.06] | +0.35 [−4.62, 5.32] |
| 24 | +2.63 [−2.60, 7.85] | −0.82 [−7.67, 6.02] | −2.79 [−7.85, 2.26] |
| 32 | +3.24 [−2.39, 8.87] | +1.72 [−5.12, 8.55] | +0.40 [−4.88, 5.68] |
| 48 | +2.65 [0.85, 4.44] | +1.90 [−0.42, 4.22] | −0.02 [−1.71, 1.67] |
| 64 | +4.64 [0.51, 8.76] | +3.58 [−0.77, 7.93] | +0.96 [−3.16, 5.08] |

At $\alpha=-0.4$ the true fitting frequencies, estimated by radial
integration, were 19.26% and 19.57% at dimensions 48 and 64. The one-leg
estimates were 16.61% and 14.93%. Both pointwise intervals place the true
probability above the one-leg probability. After simultaneous Bonferroni
adjustment over all 15 cells, the $d=64$ interval widens to [−1.51, 10.79]
points. The precision at larger dimensions leaves a persistent discrepancy
of a few points plausible, alongside finite-dimensional corrections that
eventually decay.

![Paired fitting probability gaps at three offsets](signed-angular-ghost-probability-gaps.png)

The bars give pointwise 95% intervals. The shared-radius control uses 192
pairs at each plotted dimension and offset. At $d=48$ those pairs also
contribute to the larger one-leg sample. [Plotting code](../ellipsoid_center_search/scripts/plot_endpoint_evidence.py)

The two independent $d=48$ runs illustrate the sampling uncertainty. The
192-pair center estimate was +9.0 percentage points [3.0, 15.0]. The
1,536-pair center estimate was +1.0 [−1.5, 3.5]. At the harder offset
$\alpha=-0.4$ the respective estimates were +3.4 and +2.6. On all 1,728
pairs at that harder offset, direct classifications put the observed gap
between +3.82 and +3.99 points under every completion of ambiguous cases.
The two-sided exact McNemar $p$-value for equality of the finite-dimensional
marginals is at most 0.00117 over those completions, before multiplicity
adjustment. [First run](../ellipsoid_center_search/paired_large/global_capacity/replication_d48/summary.json) · [Larger run](../ellipsoid_center_search/paired_large/global_capacity/precision_d48/summary.json) · [Pooled raw and integrated estimates](../ellipsoid_center_search/paired_large/global_capacity/precision_d48/pooled_report.json)

As a control, we also evaluated the shared-radius model $F$ on matched
Gaussian noise. At the $d=48$ center, replacing $F$ with $J$ increased the
fitting probability by **14.0 percentage points** [11.3, 16.7]. This
isolates the effect of the ghost radius. At the $d=32$ center, the
true-minus-shared-radius gap was +15.3 points [8.8, 21.7] and the
true-minus-one-leg gap was +1.7 points [−5.1, 8.5] on the same 192 trials.
The one-leg correction accounts for a measurable part of the probability
shift. [Control at dimensions 16–32](../ellipsoid_center_search/paired_large/global_capacity/calibration/full_radial_control.json) · [Control at dimension 48](../ellipsoid_center_search/paired_large/global_capacity/replication_d48/calibration/full_radial_control.json)

### Archived larger dimensions

An earlier study used direct fit classifications at five offsets, with 30
independent pairs in each cell. The table gives the number of true-only fits
minus the number of one-leg-only fits. Each count corresponds to 3.33
percentage points. Offsets are converted from that study's $d^2/4$
centering to $(c_d-m)/d$. [All 450 paired outcomes](../ellipsoid_center_search/paired_large/one_leg/triples.jsonl)

| Offset | $d=96$ | $d=128$ | $d=160$ |
|---:|---:|---:|---:|
| $-0.430$ | +4 | 0 | +1 |
| $-0.180$ | +7 | −2 | −2 |
| $+0.070$ | −1 | −5 | −2 |
| $+0.320$ | +1 | +3 | −6 |
| $+0.570$ | 0 | 0 | 0 |

At $m=d^2/4$ the discordant counts were 6 versus 7, 3 versus 8, and 3
versus 5. Distinguishing a persistent gap of a few percentage points at these
dimensions requires substantially more pairs.

## What the literature proves

- De la Cerda, Potechin, Tulsiani and Xu prove the leading threshold for exact
  Gaussian ellipsoid fitting. The slack in the arXiv version, Remark 1.3, is
  larger than $d$ in row-count units. Misiakiewicz and Wen's Theorem 1.2
  treats sequences with aspect ratio bounded strictly on either side of
  $1/4$. All the schedules here have $m/d^2\to1/4$.
  [De la Cerda et al.](https://arxiv.org/html/2608.12415v1) · [Misiakiewicz and Wen](https://arxiv.org/html/2608.10184v1)
- Bandeira and Maillard establish universality for approximate fitting.
  Koehler and Sohn prove a fourth-moment threshold for exact fitting and
  compare optimized squared losses. Their Appendix A.3 gives examples of
  covariance-matched random features where vanishing residual is compatible
  with failure of exact fitting. These examples concern other feature laws.
  [Bandeira and Maillard](https://arxiv.org/abs/2310.05787) · [Koehler and Sohn](https://arxiv.org/html/2608.27372v1)
- Gaussian conic kinematics and intrinsic-volume CLTs describe uniformly
  rotated subspaces. Kabluchko's November 2026 preprint gives a local CLT
  when the intrinsic-volume variance diverges. The true centered constraint
  span in the symmetric matrix space contains $g_1g_1^\top-g_2g_2^\top$, a nonzero matrix of
  rank at most two almost surely. A uniform subspace of the same dimension
  almost surely contains no such matrix for large $d$. The rank-at-most-two
  symmetric variety has dimension $2d-1$, and the span's codimension is
  asymptotic to $d^2/4$. This distinguishes the two subspace laws even at
  dimensions where their fitting probabilities may be close.
  [Amelunxen, Lotz, McCoy and Tropp](https://arxiv.org/abs/1303.6672) · [Goldstein, Nourdin and Peccati](https://arxiv.org/abs/1411.6265) · [Kabluchko](https://arxiv.org/abs/2611.39126)

## Testing the original comparison by signed interpolation

Misiakiewicz and Wen's Lemma 3.9 compares expectations of smooth statistics
of independent rows $(gg^\top-I)/\sqrt d$, with $g\sim N(0,I_d)$, and
covariance-matched Gaussian orthogonal ensemble (GOE) rows. For $O(d^2)$
rows the bound is $C d^{-1/2} M_3(f)$, where $M_3$
sums appropriate third-derivative norms over rows and takes the supremum over
inputs. Lemma 3.10, equation (94), retains the signed remainder before the
norm bound. Applying the result to the fitting indicator requires replacing
it with a smooth observable and controlling that replacement at the
transition. The one-leg law also has radius-dependent Gaussian variance.
[Misiakiewicz and Wen, §3.4](https://arxiv.org/html/2608.10184v1#S3.SS4)

The project's radial calculation supplies a specific target. Write $C_T$
and $C_F$ for the maximum attainable distances along the normalized
inverse-radius direction in the true and shared-radius models. Set
$Y_M=\sqrt d\,(C_M-\sqrt{2m/(d-4)})$. With $\Phi,\varphi$ the standard
normal CDF and density, the paper derivation of equation (9) rewrites the
historical zero-gap conjecture as

$$
\mathbb E\!\left[\Phi(Y_T)-\Phi(Y_F)\right]
=\int_0^{1/\sqrt2}\mathbb E\,\varphi(Y_F+t)\,dt+o(1).
$$

The right side follows by integrating the shift in the Gaussian CDF.
A proof along this route would have to evaluate the signed interpolation
remainder on the optimized statistic to this accuracy and bound the error
of regularizing its semidefinite optimum. A fixed matrix probe already
exhibits a third-moment discrepancy. For $X=xI+B\succeq0$ and
$\operatorname{tr} B=0$, the centered true and one-leg measurements have
the same variance $2\operatorname{tr}(X^2)$, and their third moments differ
by $8\operatorname{tr}(B^3)+12x\operatorname{tr}(B^2)$. This follows from
the Gaussian quadratic-form third cumulant and
$\mathbb E[(R-d)R]=2d$ for $R\sim\chi_d^2$.
It explains why the witness selected by the optimization matters.
[Radial reduction, equation (9)](critical-clt-global-radius.md) · [Gaussian shift](critical-clt-angular-capacity.md)

## A two-dimensional check on the row normalization

At $d=m=2$ every pair of linearly independent true points admits a fit,
so $P_T(2,2)=1$. For the one-leg model, a nonzero positive semidefinite
witness at a common level exists exactly when the two eigenvalues of
$J_1-J_2$ straddle zero, allowing equality. Conditional on the four squared
radii, its scalar part is $(R_1-R_2)/2$. Its traceless part has diagonal
coordinate and off-diagonal coordinate that are independent centered
Gaussians with variance $(R_1R'_1+R_2R'_2)/4$. The Rayleigh tail gives

$$
P_J(2,2)=\mathbb E\exp\!\left(
   -\frac{(R_1-R_2)^2}{2(R_1R'_1+R_2R'_2)}
   \right)\simeq 0.6944540112.
$$

For the quadrature, put $t=(R_1-R_2)/(R_1+R_2)$, define $w$ the same
way for the ghost radii, and let $v=(R_1+R_2)/(R_1+R_2+R'_1+R'_2)$.
Here $t,w$ are uniform on $[-1,1]$ and $v$ has the beta$(2,2)$ law, all
independent. The integrand becomes $\exp[-t^2v/((1+tw)(1-v))]$.
Orders 192 and 384 of Gauss–Legendre quadrature agree to $2\times10^{-12}$.
An independent simulation using the eigenvalues of the original $2\times2$
matrices gave 695,024 fits in 1,000,000 draws (Monte Carlo standard error
0.00046). NumPy's default generator used seed 71143908. Each batch drew the
squared radii as a $2\times2\times5000$ array (primary and ghost first,
row index second), then the Gaussian entries as a $2\times5000\times2\times2$ array.

## Reproduction

Run the commands below from the repository root after [setting up Python](../README.md).
Give each run a fresh output directory. The simulator saves the individual capacity bounds,
raw fit classifications, radial scores, and seed information. The reporting
script replays the radii and checks the probability contrasts against those
saved by the solver. [Solver and sampling code](../ellipsoid_center_search/scripts/global_capacity.py) · [Paired analysis](../ellipsoid_center_search/scripts/endpoint_replication_report.py)

```bash
cd research/ellipsoid_center_search
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=.venv/bin/python
archive=paired_large/global_capacity
out=$(mktemp -d)
$py scripts/global_capacity.py "$out/replication_d48" --dimensions 48 --pairs 192 --seed 63827194 --workers 14
$py scripts/global_capacity.py "$out/precision_d48" --dimensions 48 --pairs 1536 --seed 673421907 --workers 16
$py scripts/global_capacity.py "$out/replication_d64" --dimensions 64 --offsets 0 --pairs 256 --seed 63827194 --workers 10
$py scripts/global_capacity.py "$out/grid_d64" --dimensions 64 --pairs 256 --seed 184106729 --workers 10
$py scripts/endpoint_replication_report.py "$archive" "$out/replication_d48" "$out/precision_d48" "$out/replication_d64" "$out/grid_d64" --workers 8
```

The first input of the analysis command supplies the archived
$d=16,24,32$ runs (seed 547231, 192 pairs per cell). To reproduce the
shared-radius control in a fresh directory, run the following commands after
the primary trials. The rotation uses the same Gaussian noise as the one-leg
design. [Archived run instructions](../ellipsoid_center_search/paired_large/global_capacity/README.md) · [Control analysis](../ellipsoid_center_search/scripts/full_radial_control.py)

```bash
$py scripts/gaussian_radial_calibration.py "$out/replication_d48" --workers 4
$py scripts/full_radial_control.py "$out/replication_d48"
$py -m unittest discover -s tests -p test_global_capacity.py
```
