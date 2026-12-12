# The Gaussian angular capacity correction

Let \(m=d^2/4+O(d)\). Couple the two Gaussian-angular models by using the same traceless Gaussian matrices after rotating their row coordinates. Write \(C_J\) for the normalized-ray capacity of the one-leg model and \(C_G\) for that of the full-radial Gaussian-angular model. Under this coupling,
\[
                  \sqrt d\,(C_J-C_G)\ \xrightarrow{\mathbb P}\ \frac1{\sqrt2}.
\tag{1}
\]
The normalization is \(\|\theta\|_2=1\) for the direction of the centered inverse squared radii. The proof below uses the approximate conic kinematic theorem for a Gaussian reference. Equation (1) identifies the reference correction at the bandwidth of the shared radial CDF. The [successive-sections manuscript](signed-angular-sections.md) derives \(\liminf(p_T-p_J)>0\) for the true and one-leg crossing probabilities at each critical offset. The exact gap remains open. [Current roadmap](critical-clt.md) · [Shared radial law](critical-clt-global-radius.md) · [Row models](../../roadmap/ellipsoid_clt_models.lean)

## Conditional rotation and optimization

Write \(R_i,R'_i\) for independent \(\chi_d^2\) variables, \(w_i=d/R_i\), and \(\theta_i=(w_i-\bar w)/\sqrt{mV_m(w)}\). Bars denote sample means and \(V_m\) is the sample variance with divisor \(m\). The one-leg affine matrix, after division by \(R_i/d\), is \(I+b_i H_i^0\) with \(b_i=\sqrt{2R'_i/R_i}\). Each \(H_i^0\) is an independent Frobenius-standard Gaussian on the traceless symmetric matrices, independent of the radii. Its capacity is the supremum of \(c\ge0\) for which some \(X\succeq0\) solves \((I+b_i H_i^0):X=1+c\theta_i\) for all rows. The colon between matrices denotes the Frobenius inner product.

Put \(p_i=1/b_i,\ q_i=p_i\theta_i\) and write
\[
 h=\|p\|,\qquad r=\langle p,q\rangle/h^2,\qquad D=\|q-rp\|.
\]
Here \(h,D>0\) almost surely. The right-hand side of the Gaussian equations for \((H_i^0:X)_i\) is \((1-\operatorname{tr}X)p+cq\). In an orthonormal output basis starting with \(p/h,(q-rp)/D\), the rotated rows \(G_1,\ldots,G_m\) are again independent standard traceless Gaussians, with joint law independent of the radii. The equations become
\[
 \operatorname{tr}X+(G_1:X)/h=1+cr,\qquad
 G_2:X=cD,\qquad G_j:X=0\quad(3\le j\le m).
\]
Let \(\mathcal K=\{X\succeq0:\operatorname{tr}X=1,\ G_j:X=0,\ 3\le j\le m\}\), a compact convex set containing \(I/d\). Define
\[
 M(h)=\max_{X\in\mathcal K}\frac{G_2:X}{1+(G_1:X)/h}.
\]
On \(\|G_1\|_{\rm op}<h\) and \(D-rM(h)>0\), the exact capacity is
\[
                         C_J=\frac{M(h)}{D-rM(h)}. \tag{2}
\]
Indeed, the continuous ratio has range containing \([0,M(h)]\), as its value at \(I/d\) is zero. A trace-normalized witness giving ratio \(s\in[0,M(h)]\) can be scaled to the required solution with \(c=s/(D-rs)\). The denominator is positive throughout this interval and the map is increasing. Conversely any solution with \(c\ge0\) has positive trace, the first equation gives \(1+cr>0\), and its trace-normalized ratio is \(cD/(1+cr)\). The bounds below imply both good conditions with probability tending to one.

## The three Gram entries

Set \(Z_i=p_i^2=R_i/(2R'_i)\). Direct integration of chi-square moments gives
\[
 \mu_Z=\frac{d}{2(d-2)},\quad \mu_w=\frac d{d-2},\quad
 v=\operatorname{Var}(w)=\frac{2d^2}{(d-2)^2(d-4)},\quad
 \mathbb E(Zw)=\mu_Z,\quad \mathbb E[Z(w-1)^2]=\frac d{(d-2)^2}.
\]
The population \(Z\)-weighted mean of \(w\) is one. The deterministic Gram parameters are therefore
\[
 h_0=\sqrt{m\mu_Z},\qquad D_0=\sqrt{\frac{d-4}{2d}},\qquad
 r_0=\frac{1-\mu_w}{\sqrt{mv}}=-\frac{\sqrt{2(d-4)}}{d\sqrt m}.
\]
In particular \(D_0^2=\mathbb E[Z(w-1)^2]/v\). As \(m\asymp d^2\),
\[
 \frac h{h_0}-1=O_{\mathbb P}(d^{-3/2}),\qquad
 D-D_0=O_{\mathbb P}(d^{-3/2}),\qquad
 r-r_0=O_{\mathbb P}(d^{-5/2}). \tag{3}
\]

Here are the details of the fluctuations. For each fixed \(k\), \(\|w-\mu_w\|_{L^k}+\|Z-\mu_Z\|_{L^k}=O_k(d^{-1/2})\) for large \(d\). The centered chi-square sum has \(\|(R-d)/d\|_{L^{2k}}=O_k(d^{-1/2})\) by expansion of its even moments. The inverse ratios \(d/R\) have uniformly bounded fixed moments by the inverse-gamma moment formula. Apply Hölder to \(w-1=(1-R/d)d/R\) and to \(2Z-1=(R/R')-1\), then center.

Write \(W=V_m(w)\), \(B=\operatorname{Cov}_m(Z,w)\), \(L=\operatorname{Cov}_m(Z,(w-\bar w)^2)\). Denote their population counterparts by \(v,B_*,L_*\), using \(\mu_w\) to center the last one. Independence of rows and the moment bounds give
\[
 \bar Z-\mu_Z=O_{\mathbb P}(d^{-3/2}),\quad
 W-v=O_{\mathbb P}(d^{-2}),\quad
 B-B_*=O_{\mathbb P}(d^{-2}),\quad
 L-L_*=O_{\mathbb P}(d^{-5/2}).
\]
For the last estimate the single-row centered product \((Z-\mu_Z)(w-\mu_w)^2\) has \(L^2\) norm \(O(d^{-3/2})\). Replacing population centering by sample centering adds terms of size \(O_{\mathbb P}(d^{-5/2})\), since \(\bar w-\mu_w=O_{\mathbb P}(d^{-3/2})\), \(B=O_{\mathbb P}(d^{-1})\), and the mean square of \(w-\mu_w\) is \(O_{\mathbb P}(d^{-1})\). The exact Gram formulas are
\[
 h^2=m\bar Z,\quad r=\frac{B}{\bar Z\sqrt{mW}},\quad
 D^2=\bar Z+\frac{L}{W}-\frac{B^2}{\bar Z W}.
\]
Here \(B_*=\mu_Z(1-\mu_w)=O(d^{-1})\) and \(L_*=O(d^{-2})\). For the latter bound use \(L_*=v(D_0^2-\mu_Z)+B_*^2/\mu_Z\), which follows from the population formula for \(D_0\). Substitution gives (3). Subtracting the constant part of \(Z\) in \(L\) retains the cancellation of the leading sample variance.

## Comparison on the same Gaussian matrices

The full-radial normalized matrices are \(I+b_G H_i^0\) with \(b_G=\sqrt{2d/(d+2)}\). This scale matches the covariance of \(d u_i u_i^\top-I\) for uniform unit directions. Indeed, for traceless symmetric \(A\), the spherical fourth moment gives \(\mathbb E(d u^\top A u)^2=2d\|A\|_F^2/(d+2)\). For the full-radial model \(h_G=\sqrt m/b_G,\ D_G=1/b_G,\ r_G=0\), since \(\theta\perp\mathbf1\). Its conditional law along any \(\theta\) is \(C_G=M(h_G)/D_G\). Use the same rotated \(G_j\) in (2) and in \(C_G\). This specifies a coupling of the capacities conditional on all radii.

The Gaussian norm bound \(\|G_j\|_{\rm op}=O_{\mathbb P}(\sqrt d)\) follows by a \(1/4\)-net and scalar Gaussian tails, since every unit quadratic form has variance at most one. The denominators defining \(M(h)\) and \(M(h_G)\) are thus \(1+O_{\mathbb P}(d^{-1/2})\) uniformly on \(\mathcal K\). The population ratio \(h_0/h_G=1+O(d^{-2})\), so \(h/h_G-1=O_{\mathbb P}(d^{-3/2})\). The sup norm of the difference between the two denominators is \(O_{\mathbb P}(d^{-2})\). Since \(|G_2:X|\le\|G_2\|_{\rm op}\), this proves \(M(h)-M(h_G)=O_{\mathbb P}(d^{-3/2})\) and \(M(h)=O_{\mathbb P}(\sqrt d)\).

Now \(D\to1/\sqrt2\), \(rM(h)=O_{\mathbb P}(d^{-1})\). In (2), replacing \(D,r\) by \(D_0,r_0\) costs \(O_{\mathbb P}(d^{-1})\), since the corresponding sensitivities are \(O_{\mathbb P}(\sqrt d)\) and \(O_{\mathbb P}(d)\). With \(D_G/D_0=\sqrt{(d+2)/(d-4)}=1+3/d+O(d^{-2})\), expansion gives
\[
 C_J-C_G
  =\frac{3 C_G}{d}
   -\frac{\sqrt{2(d-4)}}{d\sqrt m}\,C_G^2
   +O_{\mathbb P}(d^{-1}).                                  \tag{4}
\]
This calculation includes the full PSD optimization defining \(M\).

## Leading size of the Gaussian capacity

Let \(M_\infty=\max_{X\in\mathcal K}G_2:X\), \(k=m-1\), and \(N=d(d+1)/2\). We show \(M_\infty/\sqrt{k/d}\to1\) in probability. Write \(e=I/\sqrt d\) and let \(T_a\) act on the symmetric matrices by multiplying the \(e\) coordinate by \(a>0\) and fixing its orthogonal complement.

For a Haar codimension-\(k\) subspace, the probability of nontrivial intersection with \(T_a\mathrm{PSD}\) is \(\Pr(M_\infty\ge a\|\gamma\|/\sqrt d)\), with \(\gamma\) an independent standard Gaussian vector in \(\mathbb R^k\). To see this, represent the subspace as the kernel of \(k\) standard Gaussian rows in the full symmetric space. Their trace coordinates give the vector \(\gamma\), independent of the traceless rows. Rotate \(-\gamma\) to \(\|\gamma\|\) times the first axis and normalize a PSD witness to trace one. The remaining \(k-1\) homogeneous rows give exactly \(\mathcal K\), and the first functional ranges over an interval containing \([0,M_\infty]\).

For each sufficiently small fixed \(s>0\), the statistical dimension of \(T_{1-s}\mathrm{PSD}\) exceeds \(N/2\) by at least \(c_s d^2\). Indeed, for a standard Gaussian symmetric \(H=H_+-H_-\) with \(H_\pm\succeq0,\ H_+H_-=0\), test \(T_{1-s}H_+\) in the variational formula \(\|\Pi_KH\|_F^2=\max_{Y\in K}(2H:Y-\|Y\|_F^2)\). The gain over \(\|H_+\|_F^2\) is
\[
 2s\,\operatorname{tr}H_+\,\operatorname{tr}H_-/d
    -s^2(\operatorname{tr}H_+)^2/d .
\]
The second term in absolute expectation is at most \(s^2 N/2\), by Frobenius Cauchy–Schwarz and self-duality. For the first term, \(4\operatorname{tr}H_+\operatorname{tr}H_-=\|H\|_*^2-(\operatorname{tr}H)^2\). Here \(\mathbb E(\operatorname{tr}H)^2=d\) and \(\mathbb E\|H\|_*^2\gtrsim d^3\). The latter follows from \(\|H\|_*\ge\|H\|_F^2/\|H\|_{\rm op}\) on the event \(\|H\|_F^2\ge N/2,\ \|H\|_{\rm op}\le C\sqrt d\), whose probability is bounded below by a positive constant for a sufficiently large fixed \(C\). The Frobenius norm squared has the \(\chi^2_N\) law. For \(a=(1-s)^{-1}>1\), polarity of \(T_a\mathrm{PSD}\) gives the reversed gap of the same size.

Since \(k=N/2+O(d)\), the approximate conic kinematic theorem makes the intersection probability tend to one for \(a=1-s\) and to zero for \(a=(1-s)^{-1}\). For example, its probability error can tend to zero with the statistical-dimension buffer still \(o(d^2)\). As \(\|\gamma\|/\sqrt k\to1\), letting fixed \(s\downarrow0\) gives the stated convergence for \(M_\infty\). [Amelunxen, Lotz, McCoy and Tropp, Theorem I](https://arxiv.org/abs/1303.6672)

Uniform denominator control gives \(M(h_G)/M_\infty\to1\) in probability, since \(M_\infty>0\) with probability tending to one. Thus \(t=C_G/\sqrt{2m/d}\to1\). Multiplying (4) by \(\sqrt d\) gives
\[
 \sqrt d(C_J-C_G)=\frac{\sqrt{2m}}d
       \left(3t-2\sqrt{1-4/d}\,t^2\right)+o_{\mathbb P}(1).
\]
Now \(m/d^2\to1/4\), which proves (1).

## A signed moment for the true directions

One normalized matrix in the output direction \(\theta\) already has a detectable angular correction. Put \(S_\theta=d^{-1/2}\sum_i\theta_i(d u_i u_i^\top-I)\) with independent uniform \(u_i\), independent of the radii. For any fixed \(\theta\) the centered independent summands and the eigenvalues \(d-1,-1,\ldots,-1\) give
\[
 \frac1d\,\mathbb E[\operatorname{tr}S_\theta^3\mid\theta]
   =\frac{(d-1)(d-2)}{d^{3/2}}\sum_i\theta_i^3 .
\]
Here \(\sqrt m\,\sum_i\theta_i^3\) is the empirical skewness of \(w\). Its population value is \(4\sqrt{2(d-4)}/(d-6)\), by the first three inverse-chi-square moments. Its sampling error is \(O_{\mathbb P}(m^{-1/2})\), since standardized \(w\) has uniformly bounded sixth moment and its sample variance in these units tends to one. Consequently \(d\) times the displayed conditional normalized cubic trace converges in probability to \(8\sqrt2\). Both Gaussian angular models give zero conditional cubic trace for this fixed row combination by Gaussian symmetry.

Equation (1) and radial anti-concentration allow \(C_G+1/\sqrt{2d}\) to replace \(C_J\) in the [signed crossing comparison](critical-clt-global-radius.md#the-unconditional-gaussian-test-for-the-true-and-reference-capacities). The historical balance conjecture would make the difference from the true crossing vanish. The moment above detects asymmetry in a fixed combination of rows. Its effect on the optimized crossing also depends on the homogeneous row constraints.

## The true dual optimizer has a large kernel

Write \(A_i=d\,u_i u_i^\top\), \(L(X)_i=A_i:X\), and \(\bar A=m^{-1}\sum_i A_i\). In the critical window \(d\le m<N\) eventually. Almost surely \(\bar A\succ0\) by spanning, and \(L\) has full row rank. For the latter claim, the rank-one projectors onto the coordinate directions and the pairwise normalized sums of two coordinate directions give a basis of the symmetric matrices. A full-rank minor is thus a nonzero real analytic function of the directions and vanishes only on a set of measure zero. Full row rank lets us perturb \(I/d\) by a small solution of \(L(\Delta)=c\theta\), so \(C_T>0\). The common mean \(\bar A:X=1\) gives compactness of the PSD witness slice. Slater duality, using \(I/d\) at \(c=0\) and taking \(c\) unrestricted in the maximization, gives
\[
 C_T=\min\Big\{\mathbf1^\top y:\theta^\top y=-1,\quad
                          S(y)=\sum_i y_i A_i\succeq0\Big\}.
\]
Both optima are attained. Complementarity gives \(S(y_*)X_*=0\).

Conditional on the angular matrices, \(\theta\) has a density on the unit sphere in \(\mathbf1^\perp\). The rank-\(r\) PSD matrices of trace one form a manifold of dimension \(dr-r(r-1)/2-1\). With \(P\) the projection onto \(\mathbf1^\perp\), the map \(X\mapsto PL(X)/\|PL(X)\|\) is smooth wherever defined. When its domain dimension is below \(m-2\), its image has spherical measure zero. Normalizing a positive-radius witness by its trace puts it in the domain without changing its image direction. Consequently every optimizing \(X_*\) has \(dr-r(r-1)/2\ge m-1\), and every optimal \(S(y_*)\) has nullity at least \((1-1/\sqrt2-o(1))d\). [Related rank-stratum argument](cavity-spectral-margins.md)

On the other hand, for any fixed coefficients with at least \(d\) nonzeros, \(S(y)\) is almost surely nonsingular. Choose \(d-1\) nonzero singleton coefficients whose removal leaves a nonzero sum. Such a choice exists since equality of the sums of all \((d-1)\)-subsets would force all nonzero coefficients equal, in which case the residual sum is nonzero. Assign the singleton directions to distinct basis vectors and all the others to the last basis vector. The resulting diagonal matrix has nonzero determinant, which proves the claim by the same analytic zero-set argument. For \(s\le d\) nonzeros, the directions in the support are almost surely linearly independent. In that case \(S(y)\succeq0\) forces each coefficient nonnegative and \(\theta^\top y=-1\) implies \(\mathbf1^\top y\ge1/\|\theta\|_\infty\).

With probability tending to one these small supports cannot be optimal. The inverse-chi-square maximum tail and the sample variance bound give \(\|\theta\|_\infty=O_{\mathbb P}(\sqrt{\log d/m})\). Every feasible \(X\) satisfies \(c\le\|\sum_i\theta_i A_i\|_{\rm op}/\lambda_{\min}(\bar A)\), which is \(O_{\mathbb P}(\sqrt d)\). Indeed each centered scalar \(v^\top A_i v-1\) has an absolute subexponential bound uniform in unit \(v\), by the spherical moments \(\mathbb E[(d(v^\top u_i)^2)^k]\le 2^k k!\). Weighted Bernstein inequalities and a \(1/4\)-net give \(\|\bar A-I\|_{\rm op}=o_{\mathbb P}(1)\) and \(\|\sum_i\theta_i A_i\|_{\rm op}=O_{\mathbb P}(\sqrt d)\), using \(\|\theta\|=1,\ \sum_i\theta_i=0,\ \sqrt d\|\theta\|_\infty=o_{\mathbb P}(1)\). Thus the optimizing pencil lies on a singular stratum of macroscopic nullity, even though the pencil with independent coefficients of the same support size almost surely has zero nullity. A fixed-coefficient Edgeworth expansion leaves out this dependence on the optimizer.
