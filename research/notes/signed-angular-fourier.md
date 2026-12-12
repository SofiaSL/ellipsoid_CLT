# A Fourier calculation for the rank-one critical center

**Status.** This is a heuristic for the [signed angular–ghost balance
question](signed-angular-ghost-balance.pdf). It predicts a true center
$d(d+1)/4-(22/25)\kappa d+o(d)$, where $\kappa=16/(9\pi^2)$. The one-leg
model has coefficient $\kappa$. The difference would give about $+2.19$
percentage points in true-minus-one-leg fitting probability at
$\alpha=0$. Section 7 lists the estimates still needed for this
Fourier argument. A [separate argument by successive sections](signed-angular-sections.md)
gives a one-sided bound with this coefficient.

The calculation starts with a section of the PSD cone by the actual
quadratic rows. A Gaussian projection supplies a positive integral for
the intrinsic volumes of this section. In Fourier coordinates the
trace cumulants of the rows and a Jacobian determinant both contribute.
Dropping the determinant would change even the order of the answer.

## 1. Projection and contact coordinates

Write $N=d(d+1)/2$, $k=m-1$, and $\tau D=\operatorname{tr}(D)/d$.
All Gaussian matrices here are standard in the full symmetric space
with its Frobenius inner product. Put
$$
 B_i=(g_i g_i^\top-I)/\sqrt2,\qquad
 (B X)_i=B_i:X,\qquad T=LB,
$$
where $g_i$ are independent standard Gaussian vectors and the $k$ rows
of $L$ form an orthonormal basis of $\mathbf1^\perp\subset\mathbb R^m$.
The fitting event is $K\ne\{0\}$ for $K=\mathrm{PSD}\cap\ker T$.
Conditional on $T$, the squared Frobenius norm of the projection of a
standard Gaussian $H$ onto $K$ has law $\sum_j v_j(K)\chi_j^2$ by
[McCoy and Tropp, Theorem 3.1](https://arxiv.org/pdf/1308.5265).
As $K$ is pointed, the conic Gauss–Bonnet relation gives
$P_T=2\sum_{j\ {\rm odd}}\mathbb E v_j(K)$.
See [Amelunxen, Lotz, McCoy and Tropp, Section 5](https://arxiv.org/pdf/1303.6672).

For a nonzero projection $X$ use the contact equations
$$
 X,S\succeq0,\quad XS=0,\quad TX=0,\qquad
 H=X-S+T^\top\lambda ,\qquad \lambda\in\mathbb R^k.
 \tag{1}
$$
Here $\lambda$ is unconstrained in contrast coordinates. We work on
the complementary rank stratum $p=\operatorname{rank}X$,
$\operatorname{rank}S=d-p$. Some regularity checks for this representation
follow.

* In the range $d\le m<N$, the vectors span and the rank-one matrices are
  linearly independent almost surely, by polynomial minors. Conditional on
  the directions $u_i=g_i/\|g_i\|$, the vector $(1/\|g_i\|^2)_i$ has a
  density. Its membership in the boundary of the linear image of the PSD
  cone under $X\mapsto(u_i^\top X u_i)_i$ therefore has probability zero.
  The map is surjective and the image of the positive definite cone is the
  interior of that image. Hence on a fit there is almost surely a positive
  definite witness. This gives the multiplier representation in (1).
* At a nonzero fit every $g_i^\top Xg_i$ is positive by spanning. The
  derivative of $TX$ in the $g_i$ variables is surjective. Applying Sard to
  the projection of the incidence manifold onto the data gives regularity
  of $TX=0$ on each rank stratum almost surely. The restriction of $T$ to
  the tangent of that stratum has full row rank, which implies uniqueness
  of $\lambda$ since the slack is supported on the nullspace of $X$.
* If the ranks sum to $d-l$ for $l>0$, the pair stratum has dimension
  $N-l(l+1)/2$. The $k$ constraint and $k$ multiplier dimensions cancel.
  Its image in $H$ has Lebesgue measure zero. Critical values on the
  complementary stratum likewise have measure zero.

In a common eigenbasis of $X,S$, write $x_i>0$ on the positive block of
$X$ and $z_j>0$ on the positive block of $S$. Use diagonal-block
symmetric coordinates and rotations of the two blocks relative to each
other. Up to the fixed normalization of these angular coordinates, the
differential of $X-S$ is diagonal with factors $1,-1,x_i+z_j$ on the
positive block, negative block, and cross block. The corresponding
factors for $X$ are $1,0,x_i$. Taking the Schur complement of the first
block in the Jacobian of $(X,S,\lambda)\mapsto(H,TX)$ gives
$$
 \prod_{i,j}(x_i+z_j)\det(T W T^\top),\qquad
 W_{++}=1,\quad W_{--}=0,\quad W_{ij}=\frac{x_i}{x_i+z_j}
 \quad\text{on cross directions}.
 \tag{2}
$$
The product multiplies the ordinary Lebesgue measures of the two
diagonal blocks and the Grassmannian angular measure. The latter is
normalized as in the Gaussian decomposition $H=H_+-H_-$ with no
constraints. The Gaussian factor at contact is
$$
 e^{-\|X\|_F^2/2}\,e^{-\|S-T^\top\lambda\|_F^2/2}.
$$
These expressions are integrated against $\delta(TX)\,d\lambda$ and
the standard Gaussian normalizing constant in $H$. The delta denotes
coarea on the regular set, or a limit of smooth unit-mass approximations
in the $k$ constraint coordinates after compact localization away from
degenerate strata.

## 2. Expansion of the Jacobian against a Gaussian reference

Set $a=p(p+1)/2$. On $TX=0$ use an eigenbasis of $W$ containing
$\widehat X=X/\|X\|_F$ and discard that direction in Cauchy–Binet.
Each term selects $k$ directions $I$, has a squared minor $\det(T_I)^2$,
and replaces every selected cross factor $x_i+z_j$ by $x_i$. Expand the
remaining cross factors as sums. If $\ell$ cross factors in total
contribute $x_i$, put $v=a+\ell$. There are $\binom{v-1}{k}$ possible
subsets $I$. The radial power of $\|X\|_F$ is $a-1+\ell-k$, including
$\delta(TX)$, so this contributes to $v_j(K)$ for $j=v-k>0$ by the
chi-square mixture. The radial power of $\|S\|_F$ is $N-v-1$ when
$d-p>0$. At a zero-dimensional negative block omit the corresponding
radial integral.

For comparison replace the $B_i$ by independent standard Gaussian
matrices. In the formulas below put
$$
 r=\|\lambda\|,\quad u=r/\sqrt{1+r^2},\quad
 \xi=\sqrt m\, L^\top\lambda/r,\quad Z=S/\sqrt{1+r^2}.
$$
The $r=0$ set has measure zero. Conditional on $T\widehat X=0$ the
Gaussian contrast rows are standard on $\widehat X^\perp$. The second
Gaussian factor above integrates over those rows to
$(1+r^2)^{-(N-1)/2}e^{-\|Z\|_F^2/2}$. The selected columns are orthogonal
to $S$ so the expected squared minor under this tilt is $k!/(1+r^2)$.
Indeed the row in the $\lambda$ direction has variance $1/(1+r^2)$,
and the other contrasts retain variance one. The radial change in $S$
contributes $(1+r^2)^{(N-v)/2}$. Consequently
$$
 r^{k-1}(1+r^2)^{-(v+1)/2}\,dr
 \quad\text{normalizes to}\quad
 u^2\sim\operatorname{Beta}(k/2,(j+1)/2).
 \tag{3}
$$

Equivalently, for the Gaussian reference one can sample the following
labels for the contribution at $j>0$.

1. Split a standard Gaussian matrix into its positive and negative parts.
   Keep the shape of the positive part, and use the negative part as $Z$.
   Before discarding the positive radius, assign each cross pair its
   positive term independently with probability $x_i/(x_i+z_j)$.
   The index $v=a+\ell$ then has the PSD intrinsic-volume distribution,
   by the same radial expansion with $k=0$.
2. At $v=k+j$ select $I$ uniformly among the $k$-subsets of the $v-1$
   eligible directions. Take (3) independently and $\xi$ uniform on the
   sphere of radius $\sqrt m$ in $\mathbf1^\perp$.

The positive radius at fixed $v$ changes from a chi variable of order $v$
to one of order $j$ in (1). The ratio cancels the remaining factors
because
$$
 \binom{v-1}{k} k!\,(2\pi)^{-k/2}\,
 2^{-k/2}\frac{\Gamma(j/2)}{\Gamma(v/2)}
 \frac{\pi^{k/2}\Gamma((j+1)/2)}{\Gamma((v+1)/2)}=1.
$$
Thus the Gaussian comparison law gives $\mathbb E v_j(K)=v_{k+j}(\mathrm{PSD})$.
The true model changes the contact integral's row factor, including the
minor, at these same labels. This reference identity does not require a
Gaussian approximation for the true rows.

## 3. Fourier variables and the suppressed determinant direction

The constraint on the rows is $B_i:\widehat X=b$ for a common $b$.
The coarea measure for this elimination is $\sqrt m\,db$ times the $m$
scalar deltas. Alternatively take the Fourier variable
$\omega\in\mathbf1^\perp$ for the constraints, using ordinary Lebesgue
measure in an orthonormal basis. Since $TX=0$ the Gaussian Fourier
variable $A$ for $S-T^\top\lambda$ need only run over
$\widehat X^\perp$. Choose the phase $iA:(T^\top\lambda-S)$.
With
$$
 C_i=\omega_i\widehat X+(r/\sqrt m)\xi_i A,\qquad
 \varphi(C)=e^{-i\operatorname{tr}C/\sqrt2}
             \det(I-i\sqrt2 C)^{-1/2},
$$
the scalar row characteristic factor is $\prod_i\varphi(C_i)$.
The square root is continued from zero. These Fourier manipulations
can first be read with Gaussian cutoffs in real frequency variables.
Removing a cutoff in an oscillatory estimate, or deforming a contour
for unbounded frequencies, requires a separate argument.

For the Gaussian reference the product is
$\exp[-\|\omega\|^2/2-r^2\|A\|_F^2/2]$. Completing the square in $A$
suggests the contour and rescaling
$$
 A=(G-iZ)/\sqrt{1+r^2},\qquad G\text{ standard on }\widehat X^\perp .
$$
In these coordinates the reference $\omega$ is standard on
$\mathbf1^\perp$. Write
$$
 X_0=\sqrt d\,\widehat X,\qquad
 U=u\sqrt{d/m}(G-iZ)=g-iY,\qquad
 D_i=\omega_i X_0+\xi_i U,\qquad C_i=D_i/\sqrt d.
 \tag{4}
$$
Here $g,Y$ are matrices, distinct from the original sample vectors.
On central labels $\max_i|\xi_i|=O(\sqrt{\log d})$ and
$\|Y\|_{\rm op}=O(1)$, the imaginary part in $C_i$ has operator norm
$o(1)$. This is inside the analytic tube where the quadratic-form
integrals converge.

One nearly singular direction of the minor needs special care.
Rotate its rows so that $\lambda/r$ is first. If $c$ is the cofactor
vector of the first row, supported on $I$, then
$$
 \det(T_I)^2=(T^\top\lambda:c)^2/r^2.
$$
In the Fourier integral, integration by parts twice in $A$ changes
this factor to
$$
 r^{-2}\left(\|c\|^2-(A:c)^2\right).
 \tag{5}
$$
The vector $c$ is independent of $A$ before taking the row expectation,
and $S:c=0$. The same calculation in the Gaussian reference recovers
the factor $1/(1+r^2)$. After (5), only the $\mathbf1,\xi$ orthogonal
contrasts enter $c$. The normalized tilted mean and covariance of one
row under the characteristic factor are exactly
$$
 \mu_i=(R_i-I)/\sqrt2,\qquad \mathcal Q_i(H)=R_i H R_i,\qquad
 R_i=(I-i\sqrt2 C_i)^{-1}.
$$
They are complex bilinear moments. In particular the linear part of
$\mu_i$ is in the span of $\omega_i\widehat X$ and $\xi_i U$, which
drops out of these cofactors because $I\perp\widehat X$ and the
remaining contrasts annihilate $\xi$.

## 4. The formal correction to the Gaussian density

Consider $k=d^2/4+O(d)$ and $j=O(d)$ on the positive side of (3).
Let $q=v/d^2$, $\gamma=1/(2q)$. The variance of $u^2$ from (3) is
$O(d^{-3})$, and its mean is $k/(v+1)$. Thus the scaling $u\sqrt{d/m}$
in (4) has leading value $1/\sqrt{qd}$. In particular, the explicit
dependence on $k$ drops out at the relative $1/d$ scale. Multiplying
the positive eigenvalues by a common factor also has no effect on
$X_0$. These simplifications matter because the center correction
depends on the first variation in $q$.

Suppose the limiting moments of $X_0,Y$ are $m_l,n_l$, respectively,
with $m_2=1$. They are supported on opposite blocks. At leading order
$g$ behaves as a semicircular matrix of variance $\gamma$ independent
of the two blocks, in the sense of normalized trace moments. The
one-dimensional projection removed from $G$ does not affect these
leading moments. The next calculations extract a putative log density
correction $(m/d)F$ by retaining terms of order $d^{-1}$ per row.

### Characteristic function

At a bounded probe $D$ the exact log determinant series gives
$$
 \log\varphi(D/\sqrt d)
 =-\tfrac12\tau D^2-\frac{i\sqrt2}{3\sqrt d}\tau D^3
   +\frac1{2d}\tau D^4+O(d^{-3/2}\|D\|_{\rm op}^5).
$$
For the fourth term, formally average over independent standard scalars
$\omega,\xi$ in $D=\omega X_0+\xi U$. For the cubic term, the fact
that $\sum\omega_i=\sum\xi_i=0$ removes the degree-one Hermite parts.
For example the sum of $\omega_i^2\xi_i$ equals the sum of
$(\omega_i^2-1)\xi_i$. Treating the remaining Hermite terms by their
second cumulant gives
$$
\begin{aligned}
 F_{\rm ch}={}&
 \tfrac12\left[3\tau X_0^4+3\tau U^4+4\tau X_0^2 U^2
                    +2\tau(X_0U)^2\right]\\
 &-\tfrac23\left[(\tau X_0^3)^2+3(\tau X_0^2 U)^2
          +3(\tau X_0 U^2)^2+(\tau U^3)^2\right].
\end{aligned}                                                    \tag{6}
$$
The $-2/3$ comes from $(1/2)(-i\sqrt2/3)^2$ times $3!=6$. These are
squares without complex conjugation. This use of a cumulant expansion
at a growing frequency is a hypothesis. A central limit theorem for
fixed test functions would be insufficient.

At leading order the Wick pairings of $g$ give
$$
\begin{aligned}
 \tau X_0^2 U&=0,&\tau X_0 U^2&=\gamma m_1,&
 \tau U^3&=i(n_3-3\gamma n_1),\\
 \tau X_0^2 U^2&=\gamma,&\tau(X_0 U)^2&=\gamma m_1^2,&
 \tau U^4&=2\gamma^2-4\gamma n_2-2\gamma n_1^2+n_4 .
\end{aligned}
$$
Substitution yields
$$
\begin{aligned}
 F_{\rm ch}={}&
 \tfrac32(m_4+n_4)+3\gamma^2-6\gamma n_2-3\gamma n_1^2
       +2\gamma+\gamma m_1^2\\
 &-\tfrac23[m_3^2+3\gamma^2m_1^2-(n_3-3\gamma n_1)^2].
\end{aligned}                                                    \tag{7}
$$

### Covariance determinant

Let $\operatorname{tr}_I$ denote the trace of a linear map compressed
to the $k$ selected directions. The covariance part of a squared minor
under independent centered rows is a mixed discriminant. With two
omitted contrasts as in (5), Cauchy–Binet produces a sum over pairs
of omitted rows and one omitted column. The formal approximation
here keeps $\sum_i\log[\operatorname{tr}_I\mathcal Q_i/k]$ in its
logarithm at order $d$. For the order $1/d$ coefficient in a single
logarithm, define
$$
 A(D)=\operatorname{tr}_I[H\mapsto DH+HD]/k,\qquad
 B(D)=\operatorname{tr}_I[H\mapsto DHD]/k.
$$
The geometric series for $R_i$ gives the term
$-2A(D_i^2)-2B(D_i)+A(D_i)^2$.
The order $1/\sqrt d$ terms $i\sqrt2 A(D_i)$ sum to zero. In
particular their cross terms with the characteristic function cancel
if that sum is taken before averaging.

To describe the compressed traces, let $\mu$ be the limiting law of
the signed eigenvalues before normalizing the two blocks, in units
$2/\sqrt d$ times the Gaussian matrix. Define
$$
 W(x,y)=\frac{x_+-y_+}{x-y},\qquad
 w(x)=\gamma\int W(x,y)\,d\mu(y).
$$
On a single half-line $W$ is one or zero, respectively. On cross
pairs it is the probability of drawing the positive term. The
selection of $I$ thins the eligible set by $k/(v-1)$, which cancels
against the divisor $k$ in the normalized trace. Put
$m_{w,l}=\tau(w X_0^l)$ and $n_{w,l}=\tau(wY^l)$, where $w$ is
evaluated on the signed eigenvalue in the common basis. At leading
order $\tau w=1$. The compression of $DH+HD$ contributes $2\tau(wD)$
from the two ends of each selected pair. The compression of $DHD$
on an off-diagonal direction $i,j$ contributes $D_{ii}D_{jj}+D_{ij}^2$.
The off-diagonal square contributes $o(1)$ after normalization. The
remaining term from $X_0$ is $\gamma m_1^2$ and the one from $Y$
vanishes since the negative block is absent from $I$. Thus
$$
 F_{\rm det}=-4(m_{w,2}-n_{w,2}+\gamma)
              -2\gamma m_1^2+4(m_{w,1}^2-n_{w,1}^2).
 \tag{8}
$$

One way to analyze the approximation is to divide the row covariances
by their individual normalized traces and conjugate by the inverse
square root of their resulting average. In the central region each
perturbation is $O(d^{-1/2}\operatorname{polylog} d)$ in operator norm,
and the first-order mean cancels. A possible tool for log expansions
is [Barvinok, Theorem 1.3](https://arxiv.org/pdf/1806.05105). Its
real symmetric perturbations can be extended to complex symmetric
ones at half the radius by changing slots one at a time. For fixed
other admissible slots the mixed discriminant is affine in a slot.
Its directional derivative along a real symmetric matrix of unit
norm is bounded by the magnitude at the identity divided by the
zero-free radius. Split a complex symmetric direction into its real
and imaginary parts and apply this bound to both. Even with this
extension, one needs estimates on the residual means, the omitted
slots, and the second term of (5) inside the Fourier integral.

## 5. Tilting the spectral law

To predict the correlation of $F=F_{\rm ch}+F_{\rm det}$ with $v$,
tilt the Gaussian PSD reference by $e^{s v}$. Take this tilt on the
unconditioned PSD law, before truncating to $v>k$. In the cross
Vandermonde factors the tilt changes $x+z$ to $e^s x+z$. The
positive-block factor $e^{sa}$ is exactly the change of volume on
replacing positive eigenvalues by $e^s$ times their old values.
After that change the density of the signed eigenvalues $x$ is
proportional to
$$
 \prod_{i<j}|x_i-x_j|
 \exp\left[-\frac d8\sum_i h(x_i)x_i^2\right],\qquad
 h(x)=\begin{cases} e^{-2s}&x>0,\\1&x\le0.\end{cases}
$$
The conditional probability for a positive cross term again equals
$W(x,y)$ in these new coordinates. For the leading-order calculation
use the equilibrium equation
$$
 \operatorname{PV}\int\frac{d\mu(y)}{x-y}=\frac{h(x)x}{4}.
 \tag{9}
$$
Write $\tau f=\int f\,d\mu$ in this section and $x_-=\max(-x,0)$.
The eligible fraction gives $2q=\iint W(x,y)d\mu(x)d\mu(y)$.
Testing (9) against $x_+$ and symmetrizing shows
$4q=e^{-2s}\tau x_+^2$. Testing against $x$ gives
$\tau(hx^2)=2$. The normalizations are therefore
$$
 X_0=\frac{x_+}{\sqrt{4q e^{2s}}},\qquad
 Y=\frac{x_-}{\sqrt{4q}},\qquad n_2=\gamma-1 .
$$
The $e^s$ change has no effect on the normalized positive shape.

For clarity, in $w(x)$ split the numerator of $W$ into $x_+$ and
$-y_+$. For the first term use (9) directly. For the second, when
testing against $x_+^l$, symmetrization gives the double integral
$$
 \frac12\iint_{x,y>0}
       \frac{x^l y-y^l x}{x-y}\,d\mu(x)d\mu(y).
$$
It vanishes at $l=1$ and equals $(\tau x_+)^2/2$ at $l=2$.
The negative block uses the same calculation for $1-W$ after reflection.
This yields
$$
\begin{aligned}
 m_{w,1}&=m_3/2,& m_{w,2}&=m_4/2-\gamma m_1^2/2,\\
 n_{w,1}&=\gamma n_1-n_3/2,&
 n_{w,2}&=\gamma n_2-n_4/2+\gamma n_1^2/2.
\end{aligned}
$$
Adding (7) and (8) and using these relations leaves
$$
 \boxed{\displaystyle
 F=-\frac{m_4+n_4}{2}+\gamma^2
     +\gamma(2\gamma-1)(n_1^2-m_1^2)+\frac{m_3^2-n_3^2}{3}.}
 \tag{10}
$$

## 6. First variation and the predicted displacement

At $s=0$ the semicircle law of variance two has density
$\sqrt{8-x^2}/(4\pi)$ on $[-\sqrt8,\sqrt8]$. Then $q=1/4$,
$\gamma=2$, and
$$
 m_1=n_1=t=\frac{4\sqrt2}{3\pi},\qquad
 m_3=n_3=b=\frac{16t}{5},\qquad m_4=n_4=4.
$$
In particular $F(0)=0$. To compute the derivative, testing (9)
against $1,x^2,x^3$ gives
$$
 \tau(hx)=0,\qquad \tau(hx^3)=4\tau x,\qquad
 \tau(hx^4)=4\tau x^2+2(\tau x)^2.
$$
Using also $\tau(hx^2)=2$, the first variations of
$\tau x,\tau x^3,\tau x^4$ at zero are $2t,2b+8t,16$.
After the two block normalizations these give
$$
 m_1'-n_1'=t,\qquad m_3'-n_3'=8t-b,\qquad
 m_4'+n_4'=-64q',\qquad \gamma'=-8q'.
$$
The $q'$ terms cancel in (10). Hence
$$
 F'(0)=-12t^2+\tfrac{2b}3(8t-b)
       =-\frac{44}{25}t^2,\qquad
 \frac{F'(0)}4=-\frac{22}{25}\kappa,\quad
 \kappa=\frac{16}{9\pi^2}.
 \tag{11}
$$

The factor $1/4$ arises because the proposed change of log weight
is $(m/d)F$, with $m/d^2\to1/4$. More precisely, let $V$ denote the
Gaussian PSD index. If $dF$ at random labels and $(V-N/2)/d$ have
joint Gaussian fluctuations with converging exponential moments,
their limiting covariance would be $F'(0)$ provided differentiation
at zero commutes with the tilted limit. Indeed the exact finite
derivative of a tilted expectation of a statistic is its covariance
with $V$. Exponential weighting by $(m/d)F$ would translate the
index in units of $d$ by (11), preserving its variance
$\sigma^2=4/\pi^2-1/4$. The Gaussian reference variance and CLT are
from [McCoy and Tropp, Section 6.2](https://arxiv.org/pdf/1308.5265)
and [Goldstein, Nourdin and Peccati, Theorem 1.1](https://arxiv.org/pdf/1411.6265).

If the rest of the weight contributes only a common normalization,
and the parity restriction behaves as for the Gaussian reference,
then at $m=N/2-(\kappa+\alpha)d+o(d)$ the two predictions are
$$
 P_T\ \leadsto\ \Phi\!\left(\frac{\alpha+3\kappa/25}{\sigma}\right),
 \qquad
 P_J\ \longrightarrow\ \Phi\!\left(\frac{\alpha}{\sigma}\right).
$$
Only the one-leg limit here has a [Gaussian calibration argument](signed-angular-cubic.md).
The true-row prediction is compatible with [the numerical intervals](signed-angular-ghost-evidence.md)
at the center. The available dimensions do not distinguish this shift
from a vanishing shift.

## 7. What would need proof

The leading cancellation $F(0)=0$ makes control of order-one errors
essential. In particular the following issues affect the proposed
displacement.

* The Fourier integral has a growing number of variables. For fixed
  delocalized $\xi$, one needs control of the contour shift and of
  large $G,\omega$ outside the expansion region, relative to a
  potentially exponentially small oscillatory integral. An absolute
  bound tending to zero before normalization may be insufficient.
* Equation (6) uses Gaussian averaging of a sum of cubic phases at
  frequency of order $\sqrt d$ in standard deviation units. It needs
  a local expansion or a controlled deformation, with the two
  centering constraints and the spherical norm constraint retained.
  One option is to integrate each $\omega_i$ separately using a common
  scalar level $b$, before averaging in $\xi$.
* In (5) and (8), the derivative in the $\lambda$ direction, the
  residual conditional means, and the mixed determinants must be
  controlled to relative accuracy. A scalar product of normalized
  traces by itself does not give that accuracy.
* The actual random weights in (7)–(8) use selected subsets and
  random trace statistics. Equation (9) only computes at a
  deterministic equilibrium. To transfer its derivative to the
  fluctuations one needs joint limit and uniform-integrability
  estimates, including the change in the subset law under a tilt.
  Equations (10)–(11) alone imply no limit for those random weights.
* A lower bound could suffice to refute the conjecture. Since the
  original contact integral is nonnegative for each choice of real
  labels before Fourier transformation, it can be restricted to good
  labels. A bound
  $\liminf P_T\ge c\,\Phi((\alpha+3\kappa/25)/\sigma)$ for all negative
  fixed $\alpha$, with $c>0$ independent of $\alpha$, would exceed
  $P_J$ for some sufficiently negative offset by the normal tail
  ratio. This observation does not supply the bound.
