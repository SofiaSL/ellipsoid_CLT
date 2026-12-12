# Diameter of the capped cone of homogeneous fits

Let $g_i$ be independent standard Gaussian vectors in $\mathbb R^d$. Use the
Frobenius inner product on real symmetric matrices and put
$$
 a_i=\frac{g_i g_i^\top-(1-4/d)I}{\sqrt2},\qquad
 K_0=\{X\succeq0:\|X\|_{\rm op}\le 10\operatorname{tr}(X)/d\},\qquad
 K_n=K_0\cap\bigcap_{i=1}^n a_i^\perp .
$$
A nonzero member of $K_n$ gives a fit at a positive common level for $d>4$.
This is a sufficient condition for the original fit.

**Diameter bound.** Fix $M>0$ and take $n\asymp d^2$ with
$$
 (d^2/4-n)_+=o\big(d^2/(\log d)^{4M+2}\big).
$$
With probability tending to one, the Frobenius diameter of the unit vectors
in $K_n$ is at most $(\log d)^{-M}$. Use diameter zero for the empty set.
The same estimate holds simultaneously for all later prefixes by inclusion.
The bound applies in particular to a prefix with $d^2/4-n=O(d^{2-\delta})$
for any fixed $\delta>0$. It controls the whole unit section even if the
choice of a witness depends on all the data.

This follows by a quantitative Gaussian width comparison for arbitrary
deterministic subsets of the unit section, together with a midpoint argument.
It imposes no additional bound on the Frobenius norm of a witness relative
to its trace. The assertion concerns diameter only. It does not establish a
probability of nonemptiness.

## Escape for a general set

Let $\mathcal S$ be any deterministic nonempty compact subset of
$$
 \{S\succeq0:\|S\|_F=1,\quad \|S\|_{\rm op}\le 10/\sqrt d\}.
$$
Let $G$ be standard Gaussian for the Frobenius inner product and
$w(\mathcal S)=\mathbb E\sup_{S\in\mathcal S}G:S$. For $n\asymp d^2$,
fixed $K>0$ and $\eta=(\log d)^{-K}$, assume
$$
 w(\mathcal S)\le\sqrt n-\eta d.                                      \tag{1}
$$
Then for some $c>0$ and all sufficiently large $d$,
$$
 \Pr\left\{\inf_{S\in\mathcal S}
     \frac1n\sum_{i=1}^n\phi(a_i:S)\le c\eta^6\right\}
 \le \exp(-c n\eta^{12}),\qquad
 \phi(x)=1-\exp(-x^2).                                               \tag{2}
$$
In particular the kernel avoids $\mathcal S$ with this failure
probability. Compactness may be imposed by taking the closure, which
leaves the width and infimum unchanged. Convexity is unnecessary.

The proof uses the bounded loss of
[Misiakiewicz and Wen, §4 and Proposition 4.3](https://arxiv.org/html/2608.10184v1#S4)
and their [one-row integration by parts, Lemma 3.10](https://arxiv.org/html/2608.10184v1#S3.SS4).
We give the error estimates here because a qualitative vanishing error
would be insufficient for (1).

### Gaussian loss

Take independent copies $G_i$ of $G$. For any row set $J$ of size
$k\ge n-\lfloor n\eta^6\rfloor$, apply
[Gordon's inequality in Tropp, Proposition 3.3](https://tropp.caltech.edu/books/Tro14-Convex-Recovery-v3.pdf)
to the cone of nonnegative multiples of $\mathcal S$. With probability
at least $1-\exp(-c_1\eta^2 d^2)$,
$$
 \inf_{S\in\mathcal S}\| (G_i:S)_{i\in J}\|_2
 \ge\sqrt{k-1}-w(\mathcal S)-\eta d/4\ge\eta d/2 .
$$
The last inequality uses $\sqrt n-\sqrt{k-1}=O(d\eta^6+1/d)$.
The log of the number of possible $J$ is $O(n\eta^6\log(1/\eta))$,
so the displayed estimate holds simultaneously except with probability
$\exp(-\Omega(\eta^2d^2))$.

Write $\mu=4I/(d\sqrt2)$. Inserting $\mu$ in each row decreases the
lower bound by at most $\sqrt n\,\|\mu\|_F=O(\sqrt d)$, leaving
$\eta d/3$ for large $d$. Fix any $S\in\mathcal S$ and let $z_i=(G_i+\mu):S$.
If more than $\lfloor n\eta^6\rfloor$ entries have $|z_i|>1$, then
the mean loss is at least $\phi(1)\eta^6$. Otherwise take $J$ to be the
remaining entries. Using $\phi(x)\ge\phi(1)x^2$ for $|x|\le1$ gives
mean loss at least $\phi(1)\eta^2d^2/(9n)$. Thus the expected infimum
of the Gaussian mean loss is at least $c_2\eta^6$.

### Transfer to the quadratic measurements

Write $W_i=(g_i g_i^\top-I)/\sqrt2$. Take a Frobenius $d^{-3}$-net
$\mathcal N\subseteq\mathcal S$ with $\log|\mathcal N|=O(d^2\log d)$
by volume comparison. Replacing $\mathcal S$ by this net in the infimum
changes either expected loss by at most
$\|\phi'\|_\infty d^{-3}\,\mathbb E\|a_i\|_F=O(d^{-2})$ for the true
rows, with the same estimate using $G_i+\mu$ for the Gaussian rows.
Set $\beta=\eta^{-12}\log d$. For centered input matrices $Z_i$ let
$$
 F(Z)=-\frac1{n\beta}\log\sum_{S\in\mathcal N}
      \exp\left(-\beta\sum_i\phi((Z_i+\mu):S)\right).
$$
Its difference from the minimum mean loss over the net is at most
$\log|\mathcal N|/(n\beta)=O(\eta^{12})$.

Take the two ensembles independent and interpolate by
$Z_i(t)=\sqrt t\, W_i+\sqrt{1-t}\,G_i$. Let $e_j$ be the $j$-th
coordinate vector, $U_j=e_jg_i^\top+g_i e_j^\top$ for the current row
$i$, and $E_{jl}=(e_je_l^\top+e_le_j^\top)/2$. Then
$$
 \frac{d}{dt}\mathbb E F(Z(t))
 =\frac{\sqrt t}{4\sqrt2}\sum_{i=1}^n
 \mathbb E\sum_{j,l=1}^d D_i^3 F(Z(t))[U_j,U_l,E_{jl}].            \tag{3}
$$
Indeed, for any orthonormal basis element $B$ of symmetric matrices,
use the Gaussian identity
$\mathbb E[(W_i:B)h]=2^{-1/2}\sum_{jl}B_{jl}\mathbb E\partial_{g_{ij}}\partial_{g_{il}}h$
on $h=D_i F[B]$. The two derivatives of $Z_i$ are
$\sqrt{t/2}\,U_j$ and $\sqrt{2t}\,E_{jl}$. After summing over $B$, the
term with $D_i^2 F$ cancels the Gaussian row derivative by ordinary
integration by parts. The other term gives (3), since
$\sum_B B_{jl} B=E_{jl}$. All derivatives through order three are bounded
for each fixed $d$ and $\beta$, and differentiation under expectation is
valid locally on $0<t<1$.

For clarity, $D_i^3 F$ is a sum of averages of tensors
$S_1\otimes S_2\otimes S_3$ with $S_j\in\mathcal N$, with total absolute
coefficient at most $C(1+\beta^2)/n$. To see this, use the weights in
the sum defining $F$, normalized to a probability distribution. Denote
the row loss in that distribution by $L=\phi((Z_i+\mu):S)$. The tensor
$nD_i^3 F$ is the sum of $\mathbb E_{\rm weights}D^3L$, the three
permutations of $-\beta\operatorname{Cov}_{\rm weights}(D^2L,DL)$,
and $\beta^2$ times the third centered moment of $DL$.
Expand the centered products into independent copies, using
$D^j L=\phi^{(j)}((Z_i+\mu):S)S^{\otimes j}$ and boundedness of the
first three derivatives. The coefficients are independent of $j,l$
in the contraction (3). For each tensor that contraction equals
$$
 \sum_{j,l}(U_j:S_1)(U_l:S_2)(E_{jl}:S_3)
 =4(S_1g_i)^\top S_3(S_2g_i).
$$
Its absolute value is at most $4000\|g_i\|_2^2/d^{3/2}$ even for
data-dependent choices of $S_1,S_2,S_3$. Therefore (3) has absolute
value at most $C(1+\beta^2)/\sqrt d=o(\eta^6)$, uniformly on $(0,1)$.
Integrating and using continuity up to the endpoints proves the required
comparison in expectation. Finally, changing one row changes the
infimum of the mean loss by at most $1/n$. The bounded differences
inequality now proves (2).

## Trace localization

Let $e=I/\sqrt d$, $b=2\sqrt2/(3\pi)$, $\tau=2b$ and
$\varepsilon=(\log d)^{-(2M+1)}$. Consider the deterministic set
$$
 \mathcal S_{\rm bad}=\{S\in K_0:\|S\|_F=1,\ |e:S-\tau|\ge\varepsilon\}.
$$
Every unit $S\in K_0$ satisfies $\|S\|_{\rm op}\le10/\sqrt d$ by
Cauchy–Schwarz. We claim that, when nonempty,
$$
 w(\mathcal S_{\rm bad})\le d/2-c_3\varepsilon^2 d.                \tag{4}
$$

Write $G_+$ for the PSD projection of $G$. The functions
$\|G_+\|_F$ and $e:G_+$ are 1-Lipschitz. Since
$\mathbb E\|G_+\|_F^2=d(d+1)/4$ by symmetry, Gaussian Poincaré gives
$\mathbb E\|G_+\|_F=d/2+O(1)$. Also
$$
 \frac1d\,\mathbb E(e:G_+)=b+O(d^{-1/4}).                        \tag{5}
$$
Here is a direct rate for (5). Conjugate $G/\sqrt d$ to a symmetric
tridiagonal matrix by successively rotating the trailing coordinates
to align the off-diagonal part of each column with its first coordinate.
At each step the remaining Gaussian block is independent of that
column and orthogonally invariant, so it retains its law. Thus the
diagonal entries have law $N(0,1/d)$ and subdiagonal entries have law
$\chi_{d-j}/\sqrt{2d}$ for $1\le j<d$. Replacing these by zero and
$\sqrt{(d-j)/(2d)}$, respectively, costs $O(1)$ in expected Frobenius
norm, since $\mathbb E(\chi_k-\sqrt k)^2\le
\mathbb E(\chi_k^2-k)^2/k=2$. The normalized positive trace
$\operatorname{tr}(A_+)/d$ is $1/\sqrt d$-Lipschitz in that norm.

Divide the deterministic tridiagonal into consecutive blocks of length
$\lfloor\sqrt d\rfloor$ with a possible shorter last block. Removing
boundary edges costs $O(d^{1/4})$ in Frobenius norm. Replacing the
subdiagonal in each block by its value $a$ at the start also costs
$O(d^{1/4})$, since the individual changes are $O(d^{-1/4})$.
A block of size $r$ has eigenvalues $2a\cos(j\pi/(r+1))$,
$1\le j\le r$, by the sine eigenvectors. Its normalized positive
trace is $2a/\pi+O(1/r)$ by a Riemann sum. Averaging over blocks
gives $\pi^{-1}\int_0^1\sqrt{2(1-x)}\,dx+O(d^{-1/4})$ by
the square root's Hölder bound. This proves (5).

By (5) and Gaussian concentration, except with probability
$\exp(-\Omega(d^2\varepsilon^2))$, we have $\|G_+\|_F\ge d/3$ and
$|e:(G_+/\|G_+\|_F)-\tau|\le\varepsilon/2$. On this event every
$S\in\mathcal S_{\rm bad}$ is at Frobenius distance at least
$\varepsilon/2$ from $G_+/\|G_+\|_F$. Hence
$$
 G:S\le G_+:S\le\|G_+\|_F(1-\varepsilon^2/8).
$$
On the exception use $G:S\le\|G_+\|_F$. Taking expectations proves
(4). The same bound after squaring applies to statistical dimension
with leading term $d(d+1)/4$ and a deficit of order $\varepsilon^2d^2$
for any closed convex subcone whose unit directions are in
$\mathcal S_{\rm bad}$, by taking the squared positive part of the
supremum before expectation.

Our hypothesis on $n$ gives $\sqrt n\ge d/2-o(\varepsilon^2 d)$.
Thus (1) holds for this set with $K=4M+3$. With the probability
guaranteed by (2), every unit $S\in K_n$ satisfies
$|e:S-\tau|<\varepsilon$.

## From trace to diameter

Take any two unit $S,T\in K_n$ on this event. The cone is convex and
$S+T\ne0$, so $(S+T)/\|S+T\|_F$ also satisfies the trace estimate.
Consequently
$$
 \frac{\|S+T\|_F}{2}\ge\frac{\tau-\varepsilon}{\tau+\varepsilon},
 \qquad
 \|S-T\|_F^2
 \le4\left(1-\left(\frac{\tau-\varepsilon}{\tau+\varepsilon}\right)^2\right)
 \le\frac{16\varepsilon}{\tau}.
$$
This gives the claimed bound for all large $d$. It also gives the
same order of diameter on the slice $e:X=1$ by the lower trace bound.
The argument does not require a one-step projection estimate or a
quantitative assumption about the distribution of the width of $K_n$.

## Mixed trace moments below the transition

Use the same infinite sequence of rows $a_i$ and an independent
Frobenius-standard Gaussian $G$. Put $p=\log d$ and consider every
integer $\ell$ with
$$
 d^2 p^{-200}\le\ell\le d^2/4-d^2 p^{-200},\qquad
 h=\sqrt{1-4\ell/d^2},\qquad s=\sqrt{1-h^2}=2\sqrt\ell/d .
$$
Write $\tau_d D=\operatorname{tr}(D)/d$. The symbol $\tau$ in the
diameter argument is the constant $2b$.

The following limiting moments $\mathcal M$ use two variables $A,B$,
with $A_+=\max(A,0)$ defined by spectral calculus. They can be evaluated
without any free probability results. Expand linearly and use cyclicity
of trace in the rules below. Here $D,D_1,D_2$ are products of $A,A_+$
or the identity, and $\nu$ has density $\sqrt{2-x^2}/\pi$ on
$[-\sqrt2,\sqrt2]$.
$$
 \begin{aligned}
  \mathcal M(D)&=\int D(x,x_+)\,d\nu(x),\\
  \mathcal M(D_1 B D_2 B)&=\tfrac12\mathcal M(D_1)\mathcal M(D_2),\\
  \mathcal M(B^4)&=\tfrac12 .
 \end{aligned}                                                      \tag{6}
$$
Words with an odd number of $B$ factors give zero.

**Uniform estimate.** Except on an event of probability at most
$\exp(-c d)$ for all large $d$, the next assertions hold for every
$\ell$ in the indicated range. Consider every unit $S\in K_\ell$ with
$$
 G:S\ge\sqrt{d^2/4-\ell}-p^{300}\sqrt d=dh/2-p^{300}\sqrt d.          \tag{7}
$$
For all words $P$ of degree at most four, in either order of the
two matrix arguments,
$$
 \begin{aligned}
 G:S&\le dh/2+d p^{-600},\\
 \left|\tau_d P(\sqrt d\,S,G/\sqrt d)-
   \mathcal M\big(P(2A_+,hA+sB)\big)\right|&\le p^{-500}.
 \end{aligned} \tag{8}
$$
In particular if $X=\Pi_{K_\ell}G$ has $\|X\|_F\ge dh/2-p^{300}\sqrt d$,
then
$$
 \left|\tau_d P(X/\sqrt d,G/\sqrt d)-
   \mathcal M\big(P(hA_+,hA+sB)\big)\right|\le p^{-500}.             \tag{9}
$$
This last assertion includes $d^{-3}\operatorname{tr}(X^4)$, whose
comparison value is $h^4/4$. These estimates are conditional implications
about large support values. They do not supply the lower bound (7).

### Quantitative Gaussian moments

Take an independent copy $G_0$ of $G$ and define
$$
 W=hG+sG_0,\qquad Z=sG-hG_0,\qquad A_d=W/\sqrt d,\quad B_d=Z/\sqrt d .
$$
Then $W,Z$ are independent standard Gaussian matrices, and
$G/\sqrt d=hA_d+sB_d$. Let $\gamma=p^{-1100}$. With failure probability
at most $\exp(-c_4d)$,
$$
 \|A_d\|_{\rm op},\|B_d\|_{\rm op}\le 12,\qquad
 \left|\frac{\|W_+\|_F}{d}-\frac12\right|\le\gamma,\qquad
 \big|\tau_d P(2(A_d)_+,hA_d+sB_d)-\mathcal M(P(2A_+,hA+sB))\big|
 \le\gamma                                                         \tag{10}
$$
for every word of degree at most four. Constants can be chosen uniformly
in $h,s$. For the operator bounds take a $1/4$-net of at most $9^d$
unit vectors and use that $v^\top Wv$ is standard Gaussian for unit $v$.
The Frobenius estimate follows from the concentration used in (4).

Here are details of the rate for the last bound. For words in
$A_d,(A_d)_+$ alone, use the tridiagonal comparison in (5) with
the function $f(x)=x^j(x_+)^k$, $j+k\le4$. On a fixed operator-norm
ball the normalized trace of this function is $O(d^{-1/2})$-Lipschitz
in Frobenius norm by telescoping products and nonexpansiveness of PSD
projection. The exceptional Gaussian tail contributes exponentially
little by the operator bound with any larger threshold. The same
block Riemann sums thus give expected error $O(d^{-1/4})$ relative to
$$
 \int_0^1\!\int_0^\pi
 f\big(\sqrt{2(1-t)}\cos\theta\big)\frac{d\theta}{\pi}\,dt
 =\int f(x)\,d\nu(x).
$$
For the equality, integrate the arcsine density
$1/(\pi\sqrt{2(1-t)-x^2})$ over $0\le t\le1-x^2/2$.
For terms with $B_d$ factors, condition on $A_d$. Odd moments vanish,
and for symmetric $D_1,D_2$ independent of $B_d$,
$$
 \mathbb E_{B_d}\tau_d(D_1 B_d D_2 B_d)
 =\tfrac12(\tau_d D_1)(\tau_d D_2)+\tfrac1{2d}\tau_d(D_1D_2).
$$
This follows from
$\mathbb E(B_d)_{ij}(B_d)_{kl}
=(\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})/(2d)$.
The pure fourth moment follows by the same one-matrix argument and
$\int x^4\,d\nu(x)=1/2$.

On the bounded operator-norm event, the normalized traces of all these
words are $O(1/d)$-Lipschitz in $(W,Z)$ by telescoping. Extend each
scalar function from this event with the same Lipschitz constant,
for instance by taking the infimum of its value at a point of the event
plus the constant times the distance to that point. The extension has
bounded fixed moments by comparison with its value at zero, and the
unextended trace has bounded fixed moments by the operator tail bound.
Their expected difference and the $L^2$ difference are exponentially
small. Gaussian concentration therefore bounds the variances of the
original traces by $O(d^{-2})$, justifying replacement of the product
of normalized traces above by the product of expectations up to
$O(d^{-2})$. It also gives deviations of size $\gamma/2$ from expectation
with failure probability $\exp(-\Omega(d))$. Since $d^{-1/4}=o(\gamma)$,
the asserted moment estimate follows.

### Width of the exceptional directions

Fix $\ell$. Given $G$, consider the compact set of unit $S\in K_0$
satisfying (7) for which either $G:S\ge dh/2+d p^{-600}$ or
some absolute moment error on the
left of (8) is at least $p^{-510}$. Denote this set by $\mathcal B(G)$.
It depends only on $G$, independently of the quadratic rows.

On (10), a unit PSD $S$ satisfying (7) and
$G_0:S\ge\sqrt\ell-\gamma d$ would obey
$$
 W:S\ge d/2-hp^{300}\sqrt d-s\gamma d\ge d/2-2\gamma d .
$$
Since $W:S\le\|W_+\|_F$, we necessarily have
$G:S\le dh/2+2\gamma d/h<dh/2+dp^{-600}$, using $h\ge2p^{-100}$.
Moreover $W_+:S\ge W:S$, so expanding a square gives
$\|S-2W_+/d\|_F=O(\sqrt\gamma)$. If also $S\in K_0$, then
$\|\sqrt d\,S\|_{\rm op}\le10$. The other matrices in (10) have bounded
operator norms. Telescoping products again shows that each moment
error is at most $C\sqrt\gamma+\gamma<p^{-510}$. Consequently
$$
 \sup_{S\in\mathcal B(G)}G_0:S\le\sqrt\ell-\gamma d
$$
on (10), with supremum taken as zero for the empty set.

By Markov's inequality, outside an event in $G$ of probability at most
$\exp(-c_4d/2)$ the conditional probability of failure of (10) is
at most $\exp(-c_4d/2)$. Conditional Cauchy–Schwarz with
$\mathbb E\|G_0\|_F^2=d(d+1)/2$ bounds the exceptional contribution.
Thus $w(\mathcal B(G))\le\sqrt\ell-\gamma d/2$ for all sufficiently
large $d$ on this event in $G$. The escape proof (1)–(3) also holds
with $d^2p^{-200}\le n\le d^2/4$ and $\eta=p^{-1101}$, since
$\sqrt{n}-\sqrt{k-1}=O(\sqrt n\eta^6+1/\sqrt n)=o(\eta d)$,
the soft approximation error is $O(p^{200}\eta^{12})=o(\eta^6)$,
and all other bounds are unchanged. Apply (2) to $\mathcal B(G)$
conditionally on $G$ with $n=\ell$. Its failure bound
$\exp(-c\ell\eta^{12})$ is smaller than $\exp(-c_4d)$ for large $d$.
A union bound over the possible $\ell$ proves (8) with moment errors
at most $p^{-510}$.

Finally the unit direction $S=X/\|X\|_F$ of a nonzero projection
satisfies $G:S=\|X\|_F$. Under the hypothesis of (9), the support
bounds show $\|X\|_F/d=h/2+O(p^{-600})$. Multiplying the first
argument of each word by this factor and using the bounded comparison
moments yields (9).
