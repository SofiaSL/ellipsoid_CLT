# What is proved

The strongest window is the comparison-route result in [`tighter/`](../../tighter/main.lean): the
two-sided window at half-width $K\,d^{15/8}$ for some constant $K>0$, equivalently relative
half-width $O(d^{-1/8})$. `solution.lean` derives it from `relativeWindow_one_eighth`; the
`lake comparator` pair [`challenge.lean`](../../challenge.lean) / [`solution.lean`](../../solution.lean)
states and proves it.

The certificate proof in this document gives the explicit window $d^{2-1/67}$ with prefactor one,
and the roadmap proves both limits with prefactor one for every fixed exponent $p>29/15$, in
particular $d^{31/16}$. [Proof outline](critical-window.md)

The estimates below describe the certificate window of [`main.lean`](../../main.lean),
$g(d)=d^{2-1/67}$, and where each estimate lives in the Lean code. For the framework
see [How the proof works](overview.md); for what limits the method see [Limits of the method](limits.md); for what
fixes the exponent see [What fixes the exponent](exponent-budget.md). The horizontal and vertical estimates
below are new to this development; the certificates and the graph-matrix tools they control come from
the [paper](paper-lean-map.md).

## 1. The window and its two estimates

Take $K=\lceil 1024\,d^{1/201}\rceil$, $D=12K+2$, and $\delta=K^{-3}$. The additive half-width is
$d^{2-1/67}$. The positive and negative proofs use the following estimates at
their respective calibrated sample sizes.
[Degree and witness](../../quantitative/polynomial.lean) · [Public threshold theorems](../../main.lean)

| Estimate | Bound with probability tending to one at both calibrated sample sizes |
| --- | --- |
| [Horizontal recurrence](../../proof/polynomial/horizontal_profiles.lean) | $\max_{1\le s<J}\lVert B_s\rVert_{\rm op}\le K^{-5}/2$, where $J=D+\lceil8D\log(d+1)\rceil$ and $B_s$ sums the nonbacktracking and centered backtracking parts of the one-step collision |
| [Vertical correction](../../proof/polynomial/vertical/endpoint.lean) | The actual witness correction has a deterministic operator radius $o(K^{-3})$. |

The critical-window roadmap also proves an unconditional bound on the retained
matrix alone. For $K=\lceil d^\kappa\rceil$ with $1/616<\kappa<1/11$, its
spectrum lies in $[-2-1/(2D^2),\,2+1/(2D^2)]$ with probability tending
to one at each calibrated sample. Along every critical-window schedule, the
entire volume-restricted fifth and sixth fourth-trace deficits each have
absolute mass at most $d^{-2/3}$ per location, eventually. A conditional
theorem reduces the $d^{3/2+\varepsilon}$ window to the three signed escape
strata at deficits 2, 3 and 4, a low-level collision estimate and two vertical
estimates. At trace order $2q$ each surviving term of deficit $z$ has at most
$2(z-q)$ centered copies, uniformly in tail length. At the quarter schedule
the explicit signed deficit-two word sum is at most $d^{-\nu}$ in absolute
value for every fixed $\nu<5/12$, uniformly over the full horizon.
Its fourth roots sum to zero in the limit, proving horizontal escape on both
calibrated samples. [Centering bound](../../roadmap/critical_minimum_centered_vanishing.lean) ·
[Quarter-schedule word estimate](../../roadmap/critical_quarter_word_bound.lean) ·
[Retained matrix edge](../../roadmap/critical_escape_uncentered_edge.lean) ·
[Three-deficit window implication](../../roadmap/critical_escape_centered_sectors.lean) ·
[Outstanding estimates](critical-window.md#escape-for-arbitrarily-small-positive-endpoint-parameters)

The full one-step collision has zero mean at $s\ge2$, and at $s=1$ its mean has norm at
most $K^{-6}$ eventually. Its finite-label correction has norm at most $K^{-5}/4$
simultaneously for $1\le s<J$ with probability tending to one. After removing that correction,
$B_s$ has exactly zero Gaussian mean at every level. The correction estimate uses the retained
variance bound $1-1/d\le\sigma\le1$ at both samples, including the floor in the primal
sample count. [Full collision means](../../graph/polynomial/collision/large_deficit.lean) · [Random sector means](../../graph/polynomial/random_collision_mean.lean) · [Finite-label correction](../../graph/polynomial/spectral_escape.lean) · [Retained variance](../../proof/polynomial/vertical.lean)

For all sufficiently large $d$, uniformly over $1\le s<J$, the sum of the absolute
values of the original Wick terms for the fourth moment of $B_s$ is at most $2d^{-1/4}$.
Thus

$$
K^{20}\sum_{s=1}^{J-1}\mathbb E\,\operatorname{tr}\!\left[(B_s B_s^\top)^2\right]
\le 2 J K^{20}d^{-1/4}\longrightarrow 0 .
$$

Markov's inequality and a union bound give the simultaneous operator-norm estimate.
The calculation uses the full retained tree size at both samples. [Finite fourth-moment bound](../../graph/polynomial/horizontal/unpaired.lean) · [Probability and level sum](../../graph/polynomial/horizontal/profile_asymptotics.lean)

The full fourth-moment proof groups each copy into its source and its entire injectively
labeled tail. A row or column is exceptional when at least three of these eight graphs
use it. In a diagram of deficit $h$, there are at most $6h+18$ exceptional incidences,
counting a row incidence twice and a column incidence once. Removing the exceptional
vertices leaves at most $12h+44$ components across the eight graphs. Each component's
Fourier multiplicities agree in its two participating groups. For each choice of the
exceptional labels, Cauchy–Schwarz bounds the sum over common Fourier indices by the
product of the eight square roots of the pinned squared-coefficient sums. Summing over the choices of
exceptional data and all $h\ge2$ gives the per-level bound above. [Wick weights and physical labels](../../graph/polynomial/horizontal/native_moment.lean) · [Component count](../../graph/polynomial/horizontal/chain_factorials.lean) · [Fourier contraction](../../graph/polynomial/horizontal/fourier_contraction.lean) · [Sum over exceptional data](../../graph/polynomial/horizontal/profile_asymptotics.lean)

In the fourth-moment expansion, a diagram of total tree cost $R$ and dimension deficit $h$
is already controlled whenever $h\ge2$ and $(240+4R)^{9R}\le d^{h/3}$. The total contribution
of these diagrams, multiplied by $K^{20}$ and summed over the tested levels, tends to zero.
Every nonzero diagram has $h\ge2$. For sufficiently large $d$, the bound covers all diagrams
with $h\ge R/4$. It also covers every deficit up to the cost cutoff

$$
R \le \frac{2\log d}{27\bigl(1+\log(240+4\log d)\bigr)} .
$$

At both calibrated sample sizes, let $T=\lfloor\log(d)/1024\rfloor$ and restrict the
retained expansion to trees of individual cost at most $T$. The probability that any
horizontal collision for this restricted expansion exceeds $K^{-6}$ tends to zero. The
fourth-moment estimate sums all levels, orientations, and deficits and gives the eventual
bound $32 J d^{-1/3}$ before applying Markov's inequality. [Short-tree moment](../../graph/polynomial/horizontal/switches.lean) · [Calibrated samples](../../proof/polynomial/mixed.lean)

For the full expansion, complete covariance pairs may contain trees all the way up to
the original size cutoff. Let $U$ be the sum of the costs of the remaining trees in the
minimally marked diagram. The signed fourth-moment sum restricted to diagrams satisfying **both**
$(240+4R)^{9R}>d^{h/3}$ and $U>hT$ differs from the full fourth moment by $o(K^{-20})$.
At the smallest possible deficit, $h=2$, the marked quotient gives the entire overlap.
This determines $U$, and each of the four copies has exactly one middle step with separator
one square or two circles. [Signed residual](../../graph/polynomial/horizontal/unpaired.lean) · [Deficit-two geometry](../../graph/polynomial/collision/critical_fourth.lean) · [Unpaired cost](../../graph/polynomial/critical_mass.lean)

Two lower bounds explain the cost of estimating trees separately. At either calibrated sample, summing the
absolute weights $|f(t)|(\gamma/2)^{\mathrm{cost}(t)/2}$ independently over trees of
cost greater than $K/8$ gives at least $4\cdot2^K$. Thus this particular unsigned
count cannot bound the residual by treating the unmatched trees independently. The full
fourth moment also has a lower bound $1/(16d)$ already at the first level. The fourth-moment
test therefore requires $K^{20}/d\to 0$, a condition satisfied by the present choice of $K$.
[Absolute-weight obstruction](../../graph/polynomial/horizontal/count_obstruction.lean) · [First-level lower bound](../../graph/polynomial/horizontal/direct.lean)

Restricting a tree's height and each of its stems to $\lceil720\log d\rceil$ gives
another reduction at the same two samples. The full recurrence collision differs from
the restricted recurrence collision in operator norm by at most $5/d^2$ at every tested
level simultaneously, except on an event of probability at most $22/d$, eventually.
Large costs can still occur at these heights. For the total-cost cutoff $T$ above, the
discarded squared coefficient mass is eventually at least $1/[40000(T+1)^3]$, due to
the large even arities of the actual activation. [Height and stem truncation](../../graph/polynomial/horizontal/direct_replacement.lean) · [Random-sector implication](../../proof/polynomial/mixed.lean) · [Squared-mass lower bound](../../graph/polynomial/horizontal/variance_tail.lean)

## 2. The dual side and supporting estimates

The dual refutation follows from these same horizontal and vertical estimates. To see where
the scalar pairing goes, let $R=\mathcal R$ be the affine seed, $H$ the nonlinear horizontal
source, $W$ the retained matrix, $C$ the activation's constant coefficient, $c$ its dual
adjustment, and $\gamma=2m/d^2$. Put $\rho=(1-\gamma)/\gamma$, $Z=(\gamma C)^{-1}\Pi H$
and $T=CcR+\gamma^{-1}\Pi H-H$, where $\Pi$ projects onto the span of the sample matrices.
On the invertible Gram event these matrices satisfy the identity

$$
C^2c\,\bigl(c\lVert R\rVert_F^2+\langle Z,R\rangle_F\bigr)
= \lVert T\rVert_F^2-\rho\lVert H\rVert_F^2
  +\frac{2\gamma-1}{\gamma}\langle T,H\rangle_F .
$$

The construction bounds $T-W$ in operator norm by $o(\delta)$. Moving $W$ between the two
arguments of a Frobenius pairing gives a scalar recurrence for the empirical Gram matrix of
the horizontal levels. Each positive level is traceless. Together with the horizontal
collision estimate and the unconditional second moments, this controls
$\lVert W\rVert_F^2/d$, $\lVert H\rVert_F^2/d$, and $\langle W,H\rangle_F/d$ at error
$o(\delta)$. The scalar calibration then gives a strictly negative dual objective. This
gives the dual implication without needing concentration of the scalar graph pairing. [Exact objective identity](../../proof/polynomial/dual/objective.lean) · [Empirical energies](../../proof/polynomial/vertical.lean) · [Strict margin](../../quantitative/polynomial.lean) · [Refutation proof](../../proof/polynomial/vertical.lean)

The reduction also uses the following estimates, each proved at polynomial degree.

- Each first-exit matrix has operator radius $K^{-8}$ with failure probability at most $1/d$
  eventually. The affine seed error has radius $O(d^{-1/60})=o(\delta)$, and the projected
  identity also has a high-probability radius $o(\delta)$. [First exit and projected identity](../../proof/polynomial/vertical.lean) · [Affine seed](../../proof/polynomial/seed.lean)
- At every arity $j\ge2$ the horizontal chain $H_j$ satisfies
  $\mathbb E\lVert H_j\rVert_F^2\le2d$ for a calibrated retained witness with leading variance
  at most one. In particular $\Pr(\lVert H_J\rVert_{\rm op}>d)\le2/d$. On the event that both the random collision and
  finite-label correction satisfy their bounds, an eigenvalue outside $[-2-1/(2D^2),2+1/(2D^2)]$ would
  force that terminal norm above $d$. The same collision bound then gives activation error
  $O(D K^{-5})=o(\delta)$. [Terminal second moment](../../graph/polynomial/terminal_chain.lean) · [Spectral implication](../../graph/polynomial/spectral_escape.lean) · [Activation error](../../graph/polynomial/spectral_escape.lean)
- The inverse approximation and its terminal terms contribute operator radius at most
  $4\cdot10^8 K/d$ with failure probability at most $31K/d$ eventually. The scalar part of the signed vertical error also has a high-probability radius
  $o(\delta)$, by a Frobenius estimate for the projected identity paired with the traceless horizontal
  source. [Inverse correction](../../proof/polynomial/vertical/trace.lean) · [Vertical trace](../../proof/polynomial/vertical/trace.lean)
- The vertical response from the finite number of available row and coordinate labels is
  traceless. At the full vertical cutoff $\lceil1280\log d\rceil$, its operator norm is at
  most $K^{-4}$ except on an event of probability $O(K^{19}/d)$. The proof sums the
  source with its signed coefficients and bounds the second moment of each forcing term.
  [Finite-label moments](../../graph/polynomial/finite_forcing.lean) · [Vertical remainder](../../proof/polynomial/vertical/diagonal_response.lean)
- The response from a repeated sample row in the normal Gaussian term has operator radius
  $K^{-4}$ with failure probability $O(K^{27}/d)$. The centered response from two shared
  coordinates has the same radius with failure probability $O(K^{47}/d)$. Centering subtracts
  the actual finite leading contraction, whose coefficient depends on the number of labels
  already used. Both estimates include the initial source and every later depth up to
  $\lceil1280\log d\rceil$. [Repeated rows](../../proof/polynomial/vertical/recurrent/prefix_probability.lean) · [Two shared coordinates](../../proof/polynomial/vertical/double.lean)
- The entire repeated-root response, including its inverse and every finite prefix, has radius
  $2K^{-4}$. The single-coordinate response on the positive Gram spectrum, its terminal kernel
  term, and its finite root-return correction each have radius $K^{-4}$. These estimates hold
  with probability tending to one at either sample. [Repeated-root response](../../proof/polynomial/vertical/shared.lean) · [Single-coordinate estimates](../../proof/polynomial/vertical/single.lean)
- The raw initial collision has radius $K^{-4}$ with failure probability
  $O(K^{20}d^{-1/3})$. Summing all depths and all horizontal arities of the signed
  single-coordinate field $E$ before Gram projection gives the same radius with failure
  probability $O(K^{24}d^{-1/3})$. The proof uses the fourth moment of the actual signed
  sum. [Initial collision](../../proof/polynomial/vertical/initial_hilbert.lean) · [Signed field](../../proof/polynomial/vertical/created/witness.lean)
- The projected inverse diagonal admits a two-step Schur approximation on the original sample.
  Its additional cost is $4\cdot10^8 K/d+520352K^2/d^{1/6}=o(\delta)$ with probability
  tending to one. The scalar feedback from the Schur correction and the fluctuation of the
  sample lengths also have radii $o(\delta)$. [Schur approximation](../../proof/polynomial/vertical/diagonal_response.lean) · [Scalar feedback](../../proof/polynomial/vertical/feedback.lean)
- A separate proof of the dual seed energy lower bound conditions on the sample directions,
  estimates the inverse Gram trace after leaving out rows, and uses independence of the row
  lengths. [Angular inverse trace](../../proof/polynomial/dual/inverse_trace.lean) · [Dual energy concentration](../../proof/polynomial/energy_concentration.lean)

## 3. The vertical correction at polynomial degree

Write $L$ for the measurement map, $A$ for the off-diagonal lift, $G=LA$, and
$a=(1-\gamma)^{-1}$. Let $s$ be the initial derivative coordinates and $E$ the signed field
above. For the inverse approximation polynomial $p$, write $w=p(G)L(H)$ and
$\bar w=d^{-1}\sum_r w_r$. The two-step Schur approximation gives diagonal coordinates $q$
and sample weights $t$. All of these quantities use the original sample. It suffices to bound
the following matrix in operator norm at a deterministic $o(K^{-3})$ radius with probability
tending to one at the sample of interest:

$$
\operatorname{tf}\!\left(
 A\big[G^{-1}(s-aL(E))+at\big]
 -a\big[\operatorname{diag}(q)+\bar w\,\Pi_{\perp}I\big]
\right).
$$

Here $\operatorname{tf}$ subtracts the normalized trace times the identity, and
$\Pi_{\perp}I$ is the projection of the identity onto the orthogonal complement of the
sample matrices. The initial derivative's full finite prefix differs from its true inverse
receiver by at most $2/d^9$ with probability tending to one. [Exact remainder and implication](../../proof/polynomial/vertical/propagated_constraints.lean) · [Derivative receiver](../../proof/polynomial/vertical/derivative/leading.lean)

The map $AG^{-1}L$ contracts Frobenius norm on off-diagonal matrices. The signed-field estimate controls operator norm before projection. A separate Frobenius calculation bounds the deep tail after projection. Retaining depths through $\lceil16\log d\rceil$, in place of
$\lceil1280\log d\rceil$, changes $AG^{-1}L(E)$ by at most $16/\sqrt d$ with probability
tending to one. [Projection energy inequality](../../graph/offdiag/inverse_projection_energy.lean) · [Projected depth tail](../../proof/polynomial/vertical/projected/tail.lean)

The same-sample inverse image of $E$ has a row-deleted description. Let $z_r$ be
the quadratic measurement by observation $v_r$ of the exclusive single-coordinate
field built from the other $m-1$ observations. For this exact vector, Lean proves both

$$
\|AG^{-1}L(E)-AG^{-1}z\|_{\rm op}\le 5K^{-4},
\qquad \max_{1\le r\le m}|z_r|\le 3K^{-4}
$$

with probability tending to one at either calibrated sample. The first estimate includes
the occupied-row, Hessian, and centered-double contributions after the inverse lift.
For the second, removing the measured row makes its Gaussian quadratic form independent
of its source and gives the dimension factor needed to test all rows at once.
The entries of $z$ still depend on overlapping sets of observations.
[Inverse comparison](../../proof/polynomial/vertical/projected/tail.lean) · [Exact row deletion](../../proof/polynomial/vertical/deleted/zeroth_energy.lean) · [Simultaneous coordinate estimate](../../proof/polynomial/vertical/deleted/zeroth_witness.lean)

Let $Y_0$ be the leading matrix from the initial derivative, and put
$D_0=-AG^{-2}L(Y_0)$. Let $D_{\rm col}$ be the Schur trial diagonal obtained from the
change in sample weights when each omitted physical column is restored. Write
$u_{\rm cr}$ for the pure Gaussian creation coordinates of the horizontal source and
$\mu=d^{-1}\mathbf1^\top(p(G)-I)u_{\rm cr}$. A sufficient estimate at each
calibrated sample is

$$
\left\|\operatorname{tf}\left(
D_0+aAt-a[AG^{-1}z+D_{\rm col}+\mu\,\Pi_\perp I]
\right)\right\|_{\rm op} \le r_d,
\qquad r_d=o(K^{-3}),
$$

with probability tending to one. This criterion keeps the signs of the terms and allows
cancellation between them. The contribution of the other initial derivative terms to its
true inverse receiver is at most $2K^{-4}$ with high probability. The two threshold
implications in Lean express the conclusion in terms of this operator bound.
[Leading derivative](../../proof/polynomial/vertical/derivative/leading.lean) · [Schur diagonal](../../proof/polynomial/vertical/column/response.lean) · [Scalar reduction](../../proof/polynomial/vertical/scalar/mean.lean) · [Threshold implications](../../proof/polynomial/vertical/leading.lean)

The scalar term above is bounded at both samples. The direct mean of $w$
times the trace-free projected identity, including its factor $a$, has operator norm at
most $4\cdot444144\cdot80\,K^4d^{-1297/30000}=o(K^{-3})$ with probability tending to one.
The propagated mean differs by another $o(K^{-3})$. The argument controls every
unpropagated Jacobi forcing through the actual cutoff in squared Frobenius norm and
uses the sixteenth moment for the projected identity. [Uniform forcing bound](../../proof/polynomial/vertical/raw.lean) · [Scalar estimate](../../proof/polynomial/vertical/scalar/endpoint.lean)

The inverse appearing in the row-deleted lift can be replaced by the
same polynomial $P=p(G)$ used by the trial weights, at operator cost $6K^{-4}/d$.
The replacement in $D_0$ costs $804K^{-4}/d$. Write $B$ for the matrix of trace-free
diagonal coordinates and retain $q$ for the full two-step trial coordinates.
At both calibrated sample sizes all $d$ Gram matrices obtained by deleting one
physical column are simultaneously invertible with inverse norm at most $200$,
with probability tending to one. This controls how reinserting a column changes
the inverse used in the Schur diagonal. [Common polynomial](../../proof/polynomial/vertical/deleted/repeat.lean) · [Simultaneous deleted-column bound](../../proof/polynomial/vertical/deleted/measurement.lean)

More precisely, let $H_i^{\rm cap}$ be the horizontal matrix evaluated with column
$i$ erased, set to zero when the Euclidean norm of its deleted inverse weights exceeds
$202\sqrt d\,K^2$. Test $P L(H-H_i^{\rm cap})$ against the vector with entries
$v_{ri}^2-1/d$, center the resulting $d$ numbers, and apply the same two-step Schur
filter as for $q$. Call the resulting diagonal matrix $D_{\rm src}$. Lean proves
$\|D_{\rm col}-D_{\rm src}\|_{\rm op}\le12d^{-1/12}=o(K^{-3})$ with probability
tending to one. For the uncapped source, its measured change under scaling a
single physical column by $t$ is exactly $t^2$ times its measured change on restoring
that column. [Column source difference](../../proof/polynomial/vertical/column/source_difference.lean) · [Quadratic scaling identity](../../graph/polynomial/vertical/column_bias_opening.lean)

The entire initial derivative, including its true inverse receiver, has operator norm
at most $40002K^{-4}$ with probability tending to one. The raw leading matrices at positive
depths are simultaneously bounded by $K^{-12}$ through the cutoff. The signed collision
field also satisfies $\|AG^{-1}L(E)\|_{\rm op}\le40000K^{-4}$. Its free-boundary Jacobi
recurrence controls the positive-depth matrices, the forcing at every depth, and both
terminal matrices. The corresponding deleted-row receiver satisfies
$\|AG^{-1}z\|_{\rm op}\le40005K^{-4}$. These estimates hold at both samples.
[Inverse derivative](../../proof/polynomial/vertical/derivative/probability.lean) · [Projected signed field](../../proof/polynomial/vertical/created/projection.lean) · [Absolute family energy](../../proof/polynomial/vertical/created/absolute.lean)

Write $P=p(G)$ and $u=B^\top P L(H)$. The trace-free Schur kernel is within $d^{-1/3}$
in operator norm of its deterministic center. The original vector $u$ has Euclidean
norm at most $10K d^{11/60}$ with probability tending to one. Together these bounds
allow the two-step coordinates $q$ to be replaced by $(1-\gamma)u$ in both the
diagonal and its off-diagonal lift, with operator error at most
$4050K d^{-3/20}=o(K^{-3})$ before multiplication by $a$.
[Measured stem pins](../../proof/polynomial/vertical/occupied_pin_samples.lean) · [Schur kernel error](../../proof/polynomial/vertical/schur/kernel_step.lean)

A sufficient estimate for polynomial slack is

$$
\big\|A P B u-\operatorname{diag}(u)\big\|_{\rm op}\le r_d,
\qquad r_d=o(K^{-3}),\qquad u=B^\top P L(H).
$$

The matrix already has trace zero. Its $i$th diagonal entry is exactly $-u_i$,
so testing a coordinate vector shows that the bound requires
$\max_i|u_i|\le r_d$. The lift $A P B u$ is controlled by the same coordinate maximum, as described below.
All factors use the original observations. The two threshold implications take this
single matrix bound with probability tending to one at their respective calibrated samples.
[Schur estimate and threshold implications](../../proof/polynomial/vertical/schur/projection.lean)

For the contribution from measurements whose row is absent from the proper stem
being measured, the centered physical-coordinate tests are simultaneously bounded
by $d^{-1/5}$ across all columns and all stem depths through $\lceil1280\log d\rceil$.
The failure probability is $O(K^7/d^{1/10})$. Removing their full signed contribution from the two-step trial diagonal costs
at most $16K^2d^{-1/30}=o(K^{-3})$ at both samples. [Fresh coordinate estimates](../../proof/polynomial/vertical/fresh/pin.lean) · [Filtered diagonal estimate](../../proof/polynomial/vertical/fresh/pin_diagonal.lean)

The operator estimate follows from a coordinate estimate. For every diagonal
vector $x$, including one chosen using the entire sample, Lean proves simultaneously
with probability tending to one that

$$
\|\Pi_\perp\operatorname{diag}(x)\|_{\rm op}
\le 16R_d\max_i|x_i|,\qquad R_d=73+8\log(2(16d+1)).
$$

The proof uses rotational invariance of the original observations, a Gaussian
quadratic-form bound on the orthogonal orbit, and finite tests of all coordinate
subsets and a net of directions. The Schur matrix above differs from
$-a\,\operatorname{tf}(\Pi_\perp\operatorname{diag}(u))$ by $o(K^{-3})$ in
operator norm with high probability. Thus $\max_i|u_i|\le K^{-4}$ with high
probability suffices at each calibrated sample. More generally, a radius $b_d$ with
$R_db_d=o(K^{-3})$ suffices. The diagonal identity gives the necessary
$o(K^{-3})$ scale for this particular Schur estimate.
[Uniform diagonal projection](../../proof/polynomial/vertical/coefficient_threshold.lean) · [Schur comparison](../../proof/polynomial/vertical/schur/projection.lean) · [Coordinate criterion at the two thresholds](../../proof/polynomial/vertical/coefficient_threshold.lean)

Without applying the inverse Gram matrix, every measured stem, including the
initial horizontal source, has all its coordinate tests bounded by $5d^{-1/5}$
simultaneously through the cutoff. With the true inverse, every cross row of
the lifted horizontal source has Euclidean norm at most $d^{9/25}$ at both
calibrated sample sizes, with high probability.
[Measured coordinates](../../proof/polynomial/vertical/occupied_pin_samples.lean) · [Inverse projection rows](../../proof/polynomial/vertical/inverse_projection_row.lean)

To control the true inverse coordinates, let $C_i(s,r)$ be the coefficient of the square of
sample entry $v_{ri}$ in measurement $s$ of the horizontal source. Refreshing a distinct
physical column $j$ independently changes $C_i$ by expected squared Frobenius norm at most
$A d K^{16}$, with one constant for all ordered pairs. The coefficient equals one half of
the second derivative in $v_{ri}$. A third derivative estimates its sensitivity to the
refreshed column. Summing this energy and using invariance under physical-column permutations
gives the bound for each pair. [Derivative energy](../../proof/polynomial/vertical/column/hessian_energy.lean) · [Pair replacement bound](../../proof/polynomial/vertical/endpoint.lean)

In the mask average, only masks with both test labels active contribute. Each such mask
retains the Hermite terms supported on its passive columns. Averaging gives an exact
identity for $C_i-C_j$. For a fixed mask the same centered quadratic field tests every active column. Its Gaussian fourth moment
controls their maximum. Writing $\bar C=d^{-1}\sum_j C_j$, this gives
$\max_i\lVert C_i-\bar C\rVert_F^2\le d^{49/25}$ with failure probability
$O(K^{24}/d^{23/50})$. This tends to zero at the chosen degree. The centered inverse
coordinate means are then at most $K^{-4}$ with probability tending to one, which supplies
the required vertical estimate at both samples. [Exact reconstruction](../../graph/polynomial/vertical/column_bias_common.lean) · [Mask probability bound](../../proof/polynomial/vertical/endpoint.lean) · [Inverse coordinate means](../../proof/polynomial/vertical/coefficient_threshold.lean) · [Primal and dual vertical estimates](../../proof/polynomial/vertical/endpoint.lean)
