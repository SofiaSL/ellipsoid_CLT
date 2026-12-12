# The shared inverse-radius distribution in the critical window

For $m\asymp d^2$ independent rows, consider the direction of the whole vector of inverse squared radii. Its remaining length has an explicit conditional density with the averaged global bound

$$
  \mathbb E_{B,\theta}\big\|f_{\rho\mid B,\theta}\big\|_\infty
       \le C\sqrt d. \tag{1}
$$

This paper derivation allows a capacity error of $o_{\mathbb P}(d^{-1/2})$ in any coupling that preserves the two conditional laws. Equation (9) expresses the signed gap as the difference of two Gaussian test expectations up to a vanishing error. The [current roadmap](critical-clt.md) explains how a [paper lower bound](signed-angular-sections.md) contradicts the historical zero limit. [Row models](../../roadmap/ellipsoid_clt_models.lean) · [Endpoint equivalence](../../roadmap/ellipsoid_clt_transfer.lean)

## Polar coordinates for inverse radii

In each row let $R_i,R'_i$ be independent $\chi^2_d$ variables. The change of variables $G_i=(R_i+R'_i)/2$, $B_i=R_i/(R_i+R'_i)$ in their two gamma densities gives independent $G_i\sim\mathrm{Gamma}(d,1)$ (unit rate) and $B_i\sim\mathrm{Beta}(d/2,d/2)$. Pairs in different rows are independent. Given $B$, the variables $w_i=d/R_i=\lambda_i/G_i$, $\lambda_i=d/(2B_i)$, have independent densities

$$
  p_i(v)=\frac{\lambda_i^d}{\Gamma(d)}v^{-d-1}
             \exp(-\lambda_i/v),\qquad v>0 .
$$

Put $s=m^{-1}\sum_i w_i$, $x=\rho=\|w/s-\mathbf1\|_2$, and $\theta=(w/s-\mathbf1)/x$. The event $x=0$ has probability zero for $m\ge2$. Write $v_i(x)=1+x\theta_i$, $T(x)=\sum_i\lambda_i/v_i(x)$, and $L_\theta=-1/\min_i\theta_i$. Then $0<x<L_\theta$, $\sum_i\theta_i=0$, and $\|\theta\|_2=1$. Using Euclidean surface measure on the sphere in $\mathbf1^\perp$, the Jacobian of $w=s(\mathbf1+x\theta)$ is $\sqrt m\,s^{m-1}x^{m-2}$. Its axial coordinate is $\sqrt m\,s$ and its transverse radius is $sx$. The joint density in $s,x,\theta$, up to factors independent of these three variables, is

$$
  s^{-md-1}e^{-T(x)/s}x^{m-2}\prod_i v_i(x)^{-d-1}.
$$

Integrating over $s>0$ gives $\Gamma(md)T(x)^{-md}$. For almost every $B,\theta$ the conditional density on $(0,L_\theta)$ is

$$
 f_{\rho\mid B,\theta}(x)=\frac{k(x)}{\int_0^{L_\theta} k(t)\,dt},
 \qquad
 k(x)=x^{m-2}\prod_i(1+x\theta_i)^{-d-1}
             \left(\sum_i\frac{\lambda_i}{1+x\theta_i}\right)^{-md}. \tag{2}
$$

For an independent check, take $m=2$, $B_1=B_2$, and $\theta=(1,-1)/\sqrt2$. Now $w_1/(w_1+w_2)=G_2/(G_1+G_2)$ has the $\mathrm{Beta}(d,d)$ law before conditioning on the positive sign. It gives $f(x)\propto(1-x^2/2)^{d-1}$ on $(0,\sqrt2)$, in agreement with (2). In particular $\rho^2/2$ has the $\mathrm{Beta}(1/2,d)$ law for this conditional kernel.

## A vector field that translates the radius

Keep $B$ fixed and set $U_i(w)=s(w_i-1)$. The directional derivatives satisfy

$$
  D_U s=s(s-1),\qquad D_U(w/s-\mathbf1)=w/s-\mathbf1 .
$$

Thus $V=U/x$ has $D_Vx=1$ and $D_V\theta=0$. For the conditional product density $p=\prod_i p_i(w_i)$, put $D_i=1+(w_i-1)p_i'(w_i)/p_i(w_i)$. Differentiating the vector field and density gives the divergence divided by the density,

$$
  \frac{\operatorname{div}(pV)}p
     =\frac{s\sum_i D_i+s-2}{x}=:H .
$$

The same score can be checked directly from (2). With $v_i=1+x\theta_i$ and $T=\sum_i\lambda_i/v_i$, logarithmic differentiation and $x\theta_i/v_i=1-1/v_i$ give

$$
 x f'(x)/f(x)=(d+1)\sum_i v_i^{-1}-2-\frac{md}{T}\sum_i\lambda_i v_i^{-2}.
$$

Given $B,\theta,x$, the mean $s$ has the inverse-gamma law with shape $md$ and scale $T$. Expand the score numerator as

$$
 xH=-(md-1)s+\sum_i(\lambda_i+d+1)/v_i
           -s^{-1}\sum_i\lambda_i/v_i^2-2 .
$$

Taking its conditional expectation, using $\mathbb E s=T/(md-1)$ and $\mathbb E s^{-1}=md/T$, gives exactly $xf'(x)/f(x)$. Hence $f'(x)=f(x)\mathbb E[H\mid B,\theta,\rho=x]$.
For $m>2$ the density in (2) vanishes at zero. Almost surely the minimum coordinate of $\theta$ is unique because the $w_i$ are pairwise distinct. At $L_\theta$ the density then vanishes with power $md-d-1>0$. Integrating $|f'|$ from both ends and taking expectations yields

$$
  \mathbb E_{B,\theta}\|f\|_\infty
    \le \tfrac12\mathbb E |H|. \tag{3}
$$


## Two moment bounds for the divergence

First set $c=2B_i$ and $g=G_i-d$. Substituting $w_i=\lambda_i/G_i$ into the single-coordinate score gives

$$
 D_i=(1-c+c/d)g-(c/d)(g^2-d).
$$

The gamma moments $\mathbb E g^2=d$, $\mathbb E g^3=2d$, and $\mathbb E g^4=3d^2+6d$ give conditional mean zero and conditional second moment $d(c-1)^2+4c^2-2c+3c^2/d$. The beta moments give $\mathbb E c=1$, $\operatorname{Var}c=1/(d+1)$. Independence across rows therefore gives

$$
 \mathbb E\left(\sum_i D_i\right)^2=m(3+6/d). \tag{4}
$$

Second put $Q=\sum_i(w_i-s)^2$, so $x=\sqrt Q/s$, and set $n=\lfloor m/2\rfloor$. Unconditionally each $w_i$ is inverse gamma with shape and scale $a=d/2$. Its density is bounded by $C\sqrt d$, since its maximum at $a/(a+1)$ is $(a+1)^{a+1}e^{-a-1}/(a\Gamma(a))$. Stirling's bound gives an absolute $C$. The independent differences $Z_j=w_{2j}-w_{2j-1}$ each have density bounded by the same number, by convolution. Also $Q\ge\frac12\sum_j Z_j^2$ by minimizing the sum of two squared deviations over their common center. Bounding the joint density by $(C\sqrt d)^n$ and multiplying by the volume of the ball of radius $\sqrt{2nt/d}$ gives

$$
 \Pr\{Q\le nt/d\}\le\min\{1,(C_1\sqrt t)^n\},\qquad t>0 .
$$

For fixed $p>0$, integrating this tail below a fixed $t_0>0$ with $C_1\sqrt{t_0}<1$ gives $\mathbb E Q^{-p}\le C_p(d/n)^p$ for $n>2p+1$. Jensen's inequality gives $\mathbb E s^8\le\mathbb E w_1^8=a^8/\prod_{j=1}^8(a-j)$, uniformly bounded for large $d$. Cauchy–Schwarz applied to $s^4/Q$ and $s^2/Q$ now gives

$$
 \mathbb E (s/x)^2+\mathbb E x^{-2}\le C d/m. \tag{5}
$$

By (4)–(5),

$$
 \mathbb E |H|\le
   \|s/x\|_2\left\|\sum_i D_i\right\|_2
     +\|s/x\|_2+2\|1/x\|_2 \le C\sqrt d .
$$

This proves (1) using (3). The bound averages the conditional supremum over the full distribution of the conditioning variables.

## Consequence for the angular comparison

For the true and one-leg rows, use $A_i^T=d\,u_i u_i^\top$ and $A_i^J=I+\sqrt{2(1-B_i)/B_i}\,H_i^0$, respectively. Both map $I/d$ to the scalar measurement $1$. For each model form the capacity $C_M$ along $\theta$ as the largest $t\ge0$ such that $\langle A_i^M,X\rangle=1+t\theta_i$ for all $i$ with $X\succeq0$. On $\bar A^M\succ0$ the condition $\langle\bar A^M,X\rangle=1$ makes the witness slice compact. Convexity makes its attainable radii a closed interval beginning at zero. Since the original affine measurement equals $A_i^M/w_i$, any nonzero common-level witness on this event has positive common level and can be rescaled. The fitting criterion is $\rho\le C_M$.

The true mean matrix is positive definite almost surely for $m\ge d$ by spanning. For the one-leg mean, chi-square concentration and a union bound give $B_i\in[1/4,3/4]$ simultaneously with probability $1-o(1)$ at $m\asymp d^2$. Given these ratios, the perturbation of $I$ is a centered traceless Gaussian matrix with Frobenius-coordinate standard deviation at most $\sqrt{6/m}$. For a unit vector $v$, its quadratic form has variance at most $6/m$. A $1/4$-net on the unit sphere of size at most $9^d$ bounds the operator norm by twice the maximum absolute quadratic form on the net, giving a probability at most $2\cdot9^d e^{-m/48}$ that the norm reaches one. Thus the exceptional mean events cost $o(1)$ in the endpoint probabilities. A measurable convention is $C_M=0$ on that exception. On the positive-mean event measurability of positive superlevel sets follows by imposing the fixed radius equations at that level and taking a countable union of projections over compact balls of witnesses.

Conditionally on $B,\theta$, both angular models are independent of $\rho$. For their common conditional CDF $F$ and any coupling of the two conditional capacity laws, (1) gives, for every $\varepsilon>0$,

$$
 \mathbb E |F(C_T)-F(C_J)|
 \le \Pr\{\sqrt d\,|C_T-C_J|>\varepsilon\}+C\varepsilon . \tag{6}
$$

Indeed on the complementary event the CDF increment is at most $\varepsilon\|f\|_\infty/\sqrt d$. A coupling with $\sqrt d(C_T-C_J)\to0$ in probability would imply signed balance by sending $\varepsilon$ to zero. The positive gap in the manuscript would therefore rule out such a coupling at any fixed critical offset.

## Gaussian approximation at the scale of the density

Use either of two conditioning variables $\mathcal H$. For $\mathcal H=(B,\theta)$ the shape in (2) is $k=d$ and the scales are $\lambda_i=d/(2B_i)$. For $\mathcal H=\theta$, integrating out the ghost variables gives independent inverse-gamma radii with shape and scale $d/2$, so the same density formula uses $k=d/2$ in place of $d$ and $\lambda_i=k$. Put $\gamma=1/2+k/d$, $r_d=\sqrt{2m/(d-4)}$, $\ell=\log f_{\rho\mid\mathcal H}$ and $a_{\mathcal H}=\ell'(r_d)/\sqrt d$, using zero on the event $r_d\ge L_\theta$. Then

$$
 \mathbb E\,d_{\rm TV}\!\left(
 \mathcal L(\sqrt d(\rho-r_d)\mid\mathcal H),
 \mathcal N(a_{\mathcal H}/\gamma,\,1/\gamma)\right)\longrightarrow0 . \tag{7}
$$

For the marginal law conditional on $\theta$ alone the centering can also be removed,

$$
 \mathbb E_\theta\,d_{\rm TV}\!\left(
 \mathcal L(\sqrt d(\rho-r_d)\mid\theta),\mathcal N(0,1)\right)\longrightarrow0 . \tag{8}
$$

To verify tightness and the scale, set $\mu=\mathbb E w_i=d/(d-2)$ and $k_2=\operatorname{Var}(w_i/\mu)=2/(d-4)$. Write $\xi_i=(w_i/\mu-1)/\sqrt{k_2}$. The chi-square CLT and $w_i/\mu-1=(d-2-R_i)/R_i$ give $\xi_i\Rightarrow N(0,1)$. The eighth moments of $\xi_i$ are uniformly bounded. Indeed Cauchy–Schwarz bounds $\mathbb E|w_i/\mu-1|^8$ by $(\mathbb E|R_i-(d-2)|^{16}\,\mathbb E R_i^{-16})^{1/2}=O(d^{-4})$. The centered sixteenth moment is $O(d^8)$ by expanding the sum of $d$ independent centered squared Gaussians, since indices that occur only once give zero. The inverse moment follows from the chi-square density. Thus $\operatorname{Var}(\xi_i^2)\to2$ and the triangular-array Lyapunov CLT gives $\sqrt m(\overline{\xi^2}-1)\Rightarrow N(0,2)$. Substitution into the exact sample-variance formula gives

$$
 \rho=r_d\frac{\sqrt{\overline{\xi^2}-\bar\xi^2}}{1+\sqrt{k_2}\,\bar\xi},
 \qquad Z_d=\sqrt d(\rho-r_d)
 =\tfrac12\sqrt{d k_2}\sqrt m\,(\overline{\xi^2}-1)+o_{\mathbb P}(1)
 \Rightarrow N(0,1) .
$$

Here $\bar\xi=O_{\mathbb P}(m^{-1/2})$. Simultaneous chi-square concentration over $m\asymp d^2$ rows yields $\max_i |w_i/s-1|=o_{\mathbb P}(1)$ and $\max_i|\lambda_i/\bar\lambda-1|=o_{\mathbb P}(1)$, with $\bar\lambda=m^{-1}\sum_i\lambda_i$. Since $\rho/r_d\to1$ in probability, we also have $r_d\|\theta\|_\infty=o_{\mathbb P}(1)$. With probability tending to one the full interval $x=r_d+z/\sqrt d$, $|z|\le M$, lies in the support for each fixed $M$.

Put $t_i=\theta_i/(1+x\theta_i)$ and $q_i=(\lambda_i/(1+x\theta_i))/T(x)$. Twice differentiating (2) gives

$$
 \ell''(x)=-\frac{m-2}{x^2}+(k+1)\sum_i t_i^2
   -mk\left(2\sum_i q_i t_i^2-\left(\sum_i q_i t_i\right)^2\right).
$$

Uniformly on each such interval, $\sum_i t_i^2=1+o_{\mathbb P}(1)$ and $\max_i|m q_i-1|=o_{\mathbb P}(1)$. Also $\sqrt m\sum_i q_i t_i=o_{\mathbb P}(1)$ because $\sum_i\theta_i=0$, $\|t-\theta\|_2=o_{\mathbb P}(1)$, and $\sum_i|t_i|\le\sqrt m\,\|t\|_2$. It follows that $\ell''(x)/d=-\gamma+o_{\mathbb P}(1)$ uniformly there.

For the full conditioning the score bound above gives $\mathbb E|\ell'(\rho)|=O(\sqrt d)$. For marginal conditioning the same argument applies with $k=d/2$, $G_i=k/w_i$, and constant $c=1$ in the score-moment computation, giving $\mathbb E D_i^2=2+3/k$. Bound (5) uses the marginal $w_i$ law in either case. The tightness of $Z_d$ and the curvature bound on fixed intervals now give $a_{\mathcal H}=O_{\mathbb P}(1)$ by the mean-value theorem. Taylor expansion on $|z|\le M$ gives

$$
 \ell(r_d+z/\sqrt d)-\ell(r_d)
    = a_{\mathcal H}z-\gamma z^2/2+o_{\mathbb P}(1)
$$

uniformly. These log ratios give convergence in probability in total variation after restricting and normalizing both laws in (7) to $[-M,M]$. For that step their density ratio, divided by its value at zero, is $1+o_{\mathbb P}(1)$ uniformly, so the normalization constants also have this relative accuracy. The expected conditional mass outside $[-M,M]$ equals $\Pr(|Z_d|>M)$, and tightness of $a_{\mathcal H}$ controls the expected mass outside for the reference Gaussian. Taking $M$ large proves (7), since total variation is bounded by one. In either case, (7) and the marginal convergence $Z_d\Rightarrow N(0,1)$ give

$$
 \mathbb E e^{it a_{\mathcal H}/\gamma}
   \longrightarrow e^{-t^2(1-1/\gamma)/2}.
$$

This follows by dividing characteristic functions by the nonzero factor $\exp(-t^2/(2\gamma))$. For $\mathcal H=(B,\theta)$ it gives $2a_{\mathcal H}/3\Rightarrow N(0,1/3)$. For $\mathcal H=\theta$, $\gamma=1$ makes the right-hand side identically one. Hence $a_\theta\to0$ in probability. Translation continuity of the standard normal density in $L^1$ and boundedness of total variation now give (8).

For the coupled conditioning $\mathcal H=(B,\theta)$, (7) supplies a bounded smooth test for the original $B$-dependent capacity. For either angular capacity one may replace $F(C_M)$ in expectation by

$$
 \Phi\!\left(\frac{\sqrt d(C_M-r_d)-2a_{\mathcal H}/3}{\sqrt{2/3}}\right)
$$

with error $o(1)$, uniformly in the conditional capacity law.

## The unconditional Gaussian test for the true and reference capacities

For $m=d^2/4+O(d)$ let $C_G$ be the capacity of the full-radial Gaussian angular reference after rotation of its output coordinates. It depends on an independent family of traceless Gaussian matrices and deterministic $d,m$. The Gaussian capacity calculation couples $C_G$ and $C_J$ conditional on the radii with $\sqrt d(C_J-C_G)\to1/\sqrt2$ in probability. Apply (6) with $C_G+1/\sqrt{2d}$ in place of $C_T$ to absorb this replacement in the one-leg crossing probability. [Gaussian angular capacity correction](critical-clt-angular-capacity.md)

Given $\theta$, both $C_G+1/\sqrt{2d}$ and the true capacity $C_T$ are independent of $\rho$. For the true endpoint this follows from independence of the unit directions $u_i$ from all squared radii. Thus (8) applied to both terms gives

$$
 p_T-p_J =
 \mathbb E\Phi\!\left(\sqrt d(C_T-r_d)\right)
 -
 \mathbb E\Phi\!\left(\sqrt d(C_G-r_d)+1/\sqrt2\right)+o(1),
 \qquad r_d=\sqrt{2m/(d-4)} . \tag{9}
$$

Here $\Phi$ is the standard Gaussian CDF. All tests in (9) have fixed bandwidth in the displayed units. The original signed lemma at a given critical offset is equivalent to convergence of the difference of these two Gaussian test expectations to zero there. Under the manuscript’s lower bound and one-leg limit, the difference has strictly positive limit inferior. Its exact asymptotics remain open. [Signed endpoint equivalence](../../roadmap/ellipsoid_clt_transfer.lean)
