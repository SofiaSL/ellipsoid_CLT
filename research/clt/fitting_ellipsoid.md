# Introduction

A basic question at the intersection of convex geometry, random matrix
theory, and semidefinite programming is the following: given independent
random points $v_1,\ldots,v_m\in \mathbb R^d$, when does there exist an
ellipsoid passing through all of them? Equivalently, for what values of
$m=m(d)$ is there, with high probability, a positive semidefinite matrix
$\Lambda\succeq 0$ of the following property exists?

::: definition
**Definition 1** (Ellipsoid Matrix). *Given points
$(v_1,\ldots,v_m\in \mathbb R^d)$, an ellipsoid fitting the given points
is a symmetric matrix $\Lambda \in \mathbb{R}^{d \times d}$ s.t. such
that $$v_i^\top \Lambda v_i = 1,
    \qquad \forall i\in[m]$$ and $\Lambda \succeq 0$.*
:::

Following the convention of [@PTVW22; @KD22; @HKPX23], throughout this
paper we work with the normalization
$$v_1,\ldots,v_m \sim N\left(0,\frac1d I_d\right)$$ independently, so
that $\mathbb E\|v_i\|_2^2=1$.

The ellipsoid fitting problem was introduced and studied by Saunderson,
Parrilo, and Willsky [@SCPW12; @SPW13]. They conjectured that the
problem exhibits a sharp phase transition at
$$m \approx \frac{d^2}{4}.$$ More precisely, for every fixed
$\varepsilon>0$, if $m\le (1-\varepsilon)d^2/4$, then $v_1,\ldots,v_m$
should have the ellipsoid fitting property with probability $1-o_d(1)$,
while if $m\ge (1+\varepsilon)d^2/4$, then the property should fail with
probability $1-o_d(1)$. The upper side of this threshold is consistent
with the dimension of the linear span of the cone of $d\times d$
positive semidefinite matrices, which is $\binom{d+1}{2}\sim d^2/2$. The
conjecture predicts that the positivity constraint forces an additional
factor-two loss, lowering the feasibility threshold from $d^2/2$ to
$d^2/4$.

A long line of work has progressively improved the lower bound on the
feasible regime. Early results established feasibility for
$m\le O(d^{6/5-\varepsilon})$ [@SPW13]. Later work connected the problem
to degree-two Sum-of-Squares and random matrix constructions, obtaining
bounds of the form $m\le O(d^{3/2-\varepsilon})$ and then
$m\le d^2/\operatorname{polylog}(d)$ [@PTVW22; @KD22]. More recently,
Hsieh, Kothari, Potechin, and Xu [@HKPX23] analyzed the
identity-perturbation construction using graphical matrix decomposition
and proved feasibility for $$m \le c d^2$$ for a universal constant
$c>0$, resolving the feasible direction of the SCPW conjecture up to a
constant factor. We note that related constant-factor results were
obtained independently and concurrently by Tulsiani and Wu [@TW25] and
by Bandeira et al. via different techniques. However, the sharp constant
$1/4$ remains open.

# Technical Overview

## Recap of Prior Approaches: the identity-perturbation construction.

We now briefly recap the prior approaches based on
identity-perturbation. A natural starting point is the observation that
the identity matrix almost satisfies the interpolation constraints:
$$v_i^\top I_d v_i = \|v_i\|_2^2 \approx 1.$$ The identity-perturbation
construction therefore searches for a witness of the form $$\Lambda
    =
    I_d - \sum_{i=1}^m w_i v_i v_i^\top.$$ Let
$$\eta[i] := \|v_i\|_2^2-1,
    \qquad
    M[i,j] := \langle v_i,v_j\rangle^2.$$ The constraints
$v_i^\top \Lambda v_i=1$ are equivalent to the linear system
$$M w = \eta.$$ Thus, provided $M$ is invertible, the
identity-perturbation candidate is $$\Lambda = I_d - R,
    \qquad
    R := \sum_{i=1}^m (M^{-1}\eta)_i v_i v_i^\top.$$ The linear
constraints are then automatically satisfied, and the entire problem
reduces to proving $$\|R\|_{\mathrm{sp}} < 1.$$ This is the route taken
in [@KD22; @PTVW22; @HKPX23].

The limitation of this one-shot construction is that the affine
constraints are enforced exactly at the cost of creating a delicate
global spectral norm problem. The matrix $R$ depends on the inverse of
the highly correlated random matrix $M$, and the positivity of
$\Lambda=I_d-R$ hinges on controlling the full operator norm of this
correction. This motivates a more flexible approach that separates the
two tasks: enforcing positive semidefiniteness and correcting the affine
constraints.

## Iterative Construction from Non-linear Activation

In this work, we follow the recipe of designing SDP solution for
obtaining sharp-in-the-constant bound for Lovász-Theta function of
random graph. On a high level, the approach proceeds as follows,

1.  Fix a non-negative function $F(\cdot)$ to be chosen that will act as
    a spectral map;

2.  Construct an inner matrix $Q$ s.t. $F(Q)$ satisfies the affine
    constraints from the specific problem. For technical convenience,
    the specific spectral map to be applied is chosen as
    $\frac{1}{C_F} \cdot F(C_F Q_i)$ for any $Q_i$.

To be concrete, we consider the non-negative function $F$ as follows,

::: {#def:F-function .definition}
**Definition 2** (Nonnegative function $F$ and its Chebyshev expansion).
*Let $\mu_{\mathrm{sc}}$ be the semicircle distribution on $[-2,2]$,
with density $$f_{\mathrm{sc}}(x)=\frac{\sqrt{4-x^2}}{2\pi}.$$ We define
$$F(x):=2x_+
    =
    \begin{cases}
        2x, & x\in[0,2],\\
        0,  & x\in[-2,0].
    \end{cases}$$ Let $$P_j(x):=U_j\left(\frac{x}{2}\right),$$ where
$U_j$ is the $j$-th Chebyshev polynomial of the second kind. Then
$\{P_j\}_{j\ge0}$ is an orthonormal basis for
$L^2([-2,2],\mu_{\mathrm{sc}})$, with $P_0=1$ and $P_1=x$.*

*We write the Chebyshev expansion of $F$ as
$$F(x)=C_F+x+\sum_{j\ge2}b_j \cdot P_j(x),$$ where
$$C_F=b_0=\mathbb E_{X\sim\mu_{\mathrm{sc}}}[F(X)]
    =\frac{8}{3\pi},
    \qquad
    b_1=1,$$ and, for $j\ge2$,
$$b_j\coloneqq \mathbb{E}_{x\sim \mu_{\mathrm{sc}}}[F(x)]$$*
:::

With the spectral map described, much of the difficulty lies upon
finding an inner matrix $Q$ such that $F(Q)$ gives a feasible solution.
Towards this end, we construct the inner matrix $Q$ via an iterative
process that can be summarized as follows.

1.  At any iteration $i$, there exists some *correction* term $\Delta_i$
    s.t. $F(Q_i) + \Delta_i$ satisfies the affine constraints;

2.  Then we update $Q_{i+1} \leftarrow Q_i +  \Delta_i$.

To unpack this process, our approach replaces this one-shot correction
in identity-perturbation by an iterative correction scheme. The goal is
to separate the two tasks which are coupled in the identity-perturbation
argument: positive semidefiniteness and satisfaction of the affine
constraints. At each level $i$, we maintain an inner matrix $Q_i$. From
$Q_i$, we first produce a positive semidefinite candidate by applying a
nonnegative spectral function. Then we measure the constraint error and
find some corresponding correction term to satisfy the linear
constraints, albeit at the cost of damaging the fragile positivity that
we have started with.

So far, the process as described is verbatim the exact approach employed
for theta function. Indeed, the problem-specific component only arises
from how to correct for the linear constraints. And this is where the
original construction of identity-perturbation kicks in, as it gives us
a systematic approach for correcting the deviation of affine
constraints, except that we no longer correct with respect to the
identity matrix!

In particular, consider the Gram matrix $M$ defined as earlier, for any
iteration $i$, there is some vector $w_i \in \mathbb{R}^m$ we can find
s.t.
$$\frac{1}{C_F} F( Q_i)  + \underbrace{\sum_{t\in [m]} w_i[t] \cdot  v_t  \cdot v_t^T}_{\coloneqq  \Delta_i}$$
satisfies the affine constraints. Concretely, let
$\eta_i \in \mathbb{R}^{m}$ denote the deviation of
$\frac{1}{C_F} F(C_F \cdot Q_i)$ at each constraint, the coefficient
vector $w$ is then taken as $$w_i = M^{-1} \cdot \eta_i$$ assuming the
matrix $M$ is invertible.

#### Summary of Our Iterative Construction

At this point, we wrap up the above discussion by giving a summary of
our iterative construction. We start by describing our initialization
and the first iteration.

::: mdframed
**Initialization and first iteration:**

1.  **Iteration level $i=0$.** Define
    $$Q_0 \coloneqq {C_F}\cdot \sum_{t\in [m]} w_{0}[t] \cdot v_t\cdot v_t^T$$
    Let $\mathcal{B}(Q_0)$ be the collection of shapes in $Q_0$, in
    graph matrix representation, we have
    $$Q_0 = \sum_{\tau \in \mathcal{B}(Q_0)} c(\tau) \cdot \mathsf{M} _\tau\,.$$

2.  **Iteration level $i=1$.** When we take $F(Q_0)$, we have the terms
    $\sum_{j \geq 2}{ b_j {C_F^j} \cdot P_j(Q_0) }$ which need to be
    corrected for the affine constraints. To correct these terms, we
    measure the deviation in the affine constraints due to these extra
    terms by $\eta_1 \in \mathbb{R}^m$ with
    $$\eta_1[i] = v_i^T ( \sum_{j \geq 2}{ b_j {C_F^j} \cdot P_j(Q_0) } )v_i,  \qquad \forall t\in [m]$$
    and define $w_1 \in \mathbb{R}^m$ s.t. $$M w_1 = -\eta_1$$ and
    update our inner matrix as
    $$Q_1 \coloneqq Q_0 + \sum_{t\in [m]} w_1[t] \cdot  v_t v_t^T.$$
:::

Our general recursive step is as follows:

::: mdframed
**Recursive Update ($i \to i+1$):**

1.  For each $j \geq 2$, consider the set of $j$-way concatenations of
    base shapes in $Q_i$: $$\mathcal{P}_j(Q_i) :=
    \{\tau_1 \circ \dots \circ \tau_j : \tau_t \in \mathcal{B}(Q_i) \forall i \in [j]\}.$$

2.  Partition $\mathcal{P}_j(Q_i)$ depending on whether the product uses
    a newly introduced base shape: $$\textsf{Old-}\mathcal{P}_j(Q_i)
    =
    \{\beta \in \mathcal{P}_j(Q_i) :
    \tau_t \in \mathcal{B}(Q_{i-1}) \text{ for all } t \in [j]\},$$
    $$\textsf{New-}\mathcal{P}_j(Q_i)
    =
    \{\beta \in \mathcal{P}_j(Q_i) :
    \exists t \text{ such that }
    \tau_t \in \mathcal{B}(Q_i)\setminus \mathcal{B}(Q_{i-1})\}.$$

3.  For each
    $\beta=\tau_1\circ\dots\circ\tau_j \in \textsf{New-}\mathcal{P}_j(Q_i)$,
    note that $\widetilde{\mathsf{M} }_{\beta}$ appears in $F(Q_i)$ with
    coefficient
    $$c({\beta}) \coloneqq b_j \cdot  \prod_{t=1}^{j} c({\tau_t}).$$ and
    $Q_i$ does not contain a correction for this term.

4.  To correct for these terms, we define the deviation error for the
    new level $\eta_{i+1} \in \mathbb{R}^m$ as
    $$\eta_{i+1}[t]  = v_t^T (\sum_{j\geq 2} \sum_{\tau \in \textsf{New-}\mathcal{P}_j(Q) }  c(\tau) \cdot \mathsf{M} _\tau   ) v_t \,, \qquad \forall i\in [m]\,.$$
    and solve $w_{i+1}$ such that $$Mw_{i+1} = -\eta _{i+1}\,.$$
    Equivalently, this can be viewed as for any fixed shape
    $\tau \in \textsf{New-}\mathcal{P}_j(Q_i)$, we define a vector
    $w_\tau$ to correct for the error term incurred by a new term
    $\tau$, and we have
    $$w_{i+1} = \sum_{j\geq 2} \sum_{\tau\in\textsf{New-}\mathcal{P}_j(Q_i)} w_{\tau} \,.$$

    Finally, we update the inner matrix as $$Q_{i+1}-Q_i
    \coloneqq
    \sum_{t\in [m]} w_{i+1}[t] \cdot  v_t v_t^T = \sum_{t\in [m]} \sum_{j\geq 2} \sum_{\tau \in\textsf{New-}\mathcal{P}_j(Q_i)} w_\tau[t] \cdot v_tv_t^T \,.$$
    Equivalently, the base shape collection evolves as
    $$\mathcal{B}(Q_{i+1})
    \coloneqq
    \mathcal{B}(Q_i)
    \cup
    \{ \text{Correction Shape for } \eta_\tau : \tau \in \textsf{New-}\mathcal{P}_j(Q_i) \forall j\geq 2 \}$$
:::

::: remark
**Remark 3**. *In our formal analysis, we will consider an
inner-truncation such that for any $Q_i$ during the iterative process,
we only consider $P_j(Q_i)$ for any $j\leq D$.*
:::

For our final $Q$, we will take $Q = Q_{t}$ for some truncation
parameter $t$ and then handle the remaining small correction terms
directly. This is addressed
in [\[sec:real-world-proof\]](#sec:real-world-proof){reference-type="ref+label"
reference="sec:real-world-proof"}. That said, for the purposes of this
overview, we pretend that we take $Q$ to be the limit of $Q_i$ as
$i \to \infty$. [**(Jeff: to fill in)**]{style="color: blue"}

## Finding the Inverse $M^{-1}$

The iterative procedure repeatedly applies $M^{-1}$ to the deviation
vector $\eta$, in close analogy with the identity-perturbation
construction. The new technical difficulty is that, near the conjectural
threshold, one can no longer obtain $M^{-1}$ by treating the relevant
matrix as a small perturbation of the identity.

Let us first recall the approach used in prior work. Following
[@HKPX23], we use the decomposition
$$\addtocounter{equation}{1}\tag{\theequation}\label{eq:M-decomposition}
    M = A+B,$$ where $$A
    :=
    \left(1+\frac1d\right)I_m
    +
    M_\alpha+M_\beta+M_D \addtocounter{equation}{1}\tag{\theequation}\label{eq:decomp-of-A}$$
and $$B
    :=
    \frac1d J_m
    +
    \frac1d
    \left(
        \mathbf 1_m\eta^\top+\eta\mathbf 1_m^\top
    \right).$$ Here $J_m$ is the all-ones matrix, $M_\alpha$ and
$M_\beta$ are off-diagonal centered matrices, and $M_D$ is diagonal.
More explicitly, for $i\ne j$, $$M_\alpha[i,j]
    :=
    \sum_{a\ne b\in[d]}
        v_i[a]v_i[b]v_j[a]v_j[b] = 2\cdot \sum_{a<b\in [d]} v_i[a]v_i[b]v_j[a]v_j[b]$$
$$M_\beta[i,j]
    :=
    \sum_{a\in[d]}
    \left(v_i[a]^2-\frac1d\right)
    \left(v_j[a]^2-\frac1d\right),$$ and $$M_D[i,i]
    :=
    \|v_i\|_2^4-\frac2d\|v_i\|_2^2-1.$$ The key point is that $A$ is a
centered perturbation of the identity, while $B$ has rank at most two.
Indeed, $$B
    =
    \frac1d
    \begin{bmatrix}
        \mathbf 1_m & \eta
    \end{bmatrix}
    \begin{bmatrix}
        1 & 1\\
        1 & 0
    \end{bmatrix}
    \begin{bmatrix}
        \mathbf 1_m\\
        \eta^\top
    \end{bmatrix}.$$ This structure allows us to combine two
complementary tools: a polynomial expansion for $A^{-1}$, and the
Woodbury matrix identity to account for the rank-two perturbation $B$.

In the regime of any prior work with a \"large\" constant factor gap,
one may write $$A^{-1}
    =
    \frac{1}{I+(A-I)}
    =
    \sum_{t\geq 0} (-1)^t (A-I)^t,$$ and the series converges precisely
because $\|A-I\|_{\mathrm{sp}}<1$. However, this perturbative argument
breaks down close to the threshold, even when we remain a constant
factor away from it.

The key observation is that, although $A$ is no longer close to the
identity, it is still close in spirit to a Wishart matrix. The only
caveat is that the underlying vectors are not genuinely i.i.d., due to
the tensor-product structure. Momentarily ignoring this distinction, if
$A$ were an ideal Wishart matrix with aspect ratio $\gamma$, then its
spectrum would satisfy $$\mathsf{spec}(A)
    \subseteq
    \bigl[(1-\sqrt{\gamma})^2,\,(1+\sqrt{\gamma})^2\bigr] \pm o_n(1).$$
This is precisely where the heuristic that A behaves like a Wishart
matrix becomes useful: it suggests using the polynomial expansion
natural for the corresponding Wishart ensemble. Concretely, the matrix
$A$ should be thought of as the Gram matrix of the lifted rank-one
vectors $v_i v_i^\top$, after the low-rank directions captured by $B$
have been removed. These lifted vectors do not live in a
$d^2$-dimensional space, since $v_i v_i^\top$ is symmetric. Moreover,
after centering, the relevant ambient space is the traceless symmetric
subspace $$\mathrm{Sym}_0^d
    =
    \{Q\in \mathbb{R}^{d\times d}: Q=Q^\top,\ \mathrm{Tr}(Q)=0\},$$
whose dimension is $$N_0
    =
    \binom{d+1}{2}-1
    =
    \frac{d^2+d-2}{2}.$$ Thus $A$ heuristically behaves like an
$m\times m$ Wishart Gram matrix formed from $m$ samples in dimension
$N_0$. The corresponding Marchenko--Pastur aspect ratio is therefore
$$\gamma
    =
    \frac{m}{N_0}
    =
    \frac{2m}{d^2+d-2}
    =
    \frac{2m}{d^2}(1+o_d(1)).$$ We will hence write $\gamma=2m/d^2$,
suppressing lower-order terms in $d$.

#### Identifying the right orthogonal polynomials.

The above heuristic next leads us to the following polynomial basis for
the Marchenko--Pastur distribution with parameter $\gamma$.

::: {#def:moninc-MP-basis .definition}
**Definition 4** (Monic MP polynomial basis). *Fix $0<\gamma<1$. Let
$\{\mathfrak \mathfrak q_t^{(\gamma)}\}_{t\ge0}$ be the monic polynomial
sequence defined by $$\mathfrak q_0^{(\gamma)}(x)=1,
    \qquad
   \mathfrak q_1^{(\gamma)}(x)=x-1,$$ and, for $t\ge1$,
$$\mathfrak q_{t+1}^{(\gamma)}(x)
    =
    \bigl(x-(1+\gamma)\bigr)\mathfrak q_t^{(\gamma)}(x)
    -
    \gamma \cdot \mathfrak q_{t-1}^{(\gamma)}(x).$$ When the value of
$\gamma$ is clear, we write $P_t=P_t^{(\gamma)}$. For a matrix $A$, we
define $P_t(A)$ by functional calculus, i.e. by substituting $A$ for $x$
in the polynomial $P_t$.*
:::

The following generating-function identity gives the desired expansion
of $x^{-1}$ in this basis.

::: claim
**Claim 5**. *For $x$ in the Marchenko--Pastur support and $\gamma<1$,
$$\frac{1}{x}
    =
    \frac{1}{1-\gamma}
    \sum_{t\geq 0} (-1)^t \mathfrak q_t(x).$$*
:::

::: proof
*Proof.* Let $$G(z,x)
    :=
    \sum_{t\geq 0} \mathfrak q_t(x) z^t$$ be the generating function of
the polynomials. Using the recurrence above, one obtains $$G(z,x)
    =
    \frac{1+\gamma z}
    {1-\bigl(x-(1+\gamma)\bigr)z+\gamma z^2}.$$ Evaluating at $z=-1$
gives $$\sum_{t\geq 0} (-1)^t \mathfrak q_t(x)
    =
    G(-1,x)
    =
    \frac{1-\gamma}{x}.$$ Rearranging proves the claim. ◻
:::

Formally, this suggests the inverse expansion $$A^{-1}
    =
    \frac{1}{1-\gamma}
    \sum_{t\geq 0} (-1)^t \cdot  \mathfrak q_t(A) \,. \addtocounter{equation}{1}\tag{\theequation}\label{eq:poly-expansion-A}$$
The remaining issue is that this polynomial expansion is meaningful only
on the spectral interval where the Marchenko--Pastur approximation is
valid. Thus it suffices for us to justify the following spectral-radius
estimate.

::: restatable
lemmaspectralradiusA []{#lem:spectral-radius-A
label="lem:spectral-radius-A"} With high probability,
$$\mathsf{spec}(A) \subseteq \bigl[(1-\sqrt{\gamma})^2,\,(1+\sqrt{\gamma})^2\bigr] \pm o_d(1),$$
where $$\gamma = \frac{2m}{d^2}.$$
:::

## Graph Matrix and Chebyshev Polynomials

## Main Technical Lemmas

::: restatable
lemmavarianceInnerQ []{#lem:variance-inner-Q
label="lem:variance-inner-Q"} We have $$\lim_i \mathrm{Var}(Q_i) = 1,$$
where
$$\mathrm{Var}(Q_i) \coloneqq \frac{1}{d}\,\mathbb{E}\!\left[\Tr(Q_i Q_i^\top)\right].$$
:::

::: restatable
theoremspectralRadiusQ []{#thm:spectral-radius-Q
label="thm:spectral-radius-Q"} With high probability,
$$\mathsf{spec}(Q) \subseteq [-2,2] \pm o_d(1).$$
:::

::: restatable
lemmasemicircleShapeConcatenation []{#lem:semicircle-shape-concatenation
label="lem:semicircle-shape-concatenation"} Let
$$M=\sum_{\tau\in\mathcal B(Q)} c_\tau \cdot \mathsf{M} _\tau$$ be a
linear combination of backbone-dangling shapes. Let
$\{P^{\mathsf{sc}}_t\}_{t\ge 0}$ denote the orthogonal polynomials for
the semicircle law on $[-2,2]$, normalized so that
$$P^{\mathsf{sc}}_0(x)=1,\qquad
    P^{\mathsf{sc}}_1(x)=x,\qquad
    P^{\mathsf{sc}}_{t+1}(x)
    =
    xP^{\mathsf{sc}}_t(x)-P^{\mathsf{sc}}_{t-1}(x).$$ Equivalently,
$P^{\mathsf{sc}}_t(x)=U_t(x/2)$, where $U_t$ is the Chebyshev polynomial
of the second kind.

Then, for any $t \in \mathbb{N}$, $$P^{\mathsf{sc}}_t(M)
    =
    \sum_{\substack{
        \tau=\tau_1\circ\cdots\circ\tau_t\\
        \tau_i\in\mathcal B(M)\ \forall i\in[t]
    }}
    \left(\prod_{i=1}^{t} c_{\tau_i}\right)\mathsf{M} _\tau
    + o_d(1),$$ where the sum is over proper $t$-fold concatenations of
shapes from $\mathcal B(M)$, and the error is in spectral norm, provided
$$\mathrm{Var}(M) = 1$$

For $t=0$, the empty concatenation is interpreted as the identity
matrix. When the dependence on the semicircle law is clear, we
abbreviate $P_t=P^{\mathsf{sc}}_t\,.$
:::

An analogous statement holds for the matrix $A$ arising from the
correction for linear constraints. In this case, the relevant polynomial
basis is the family of orthogonal polynomials associated with the
Marchenko--Pastur law on
$$\bigl[(1-\sqrt{\gamma})^2,\,(1+\sqrt{\gamma})^2\bigr].$$ By a slight
abuse of notation, we continue to write $P_t$ for the corresponding
orthogonal polynomial family. The intended meaning will always be clear
from the ambient matrix: for $Q$, $P_t = P^{\mathsf{sc}}_t$ denotes the
rescaled Chebyshev polynomials of the second kind defined in
[2](#def:F-function){reference-type="ref+label"
reference="def:F-function"}; for $A$, $P_t = P^{\mathsf{MP}}$ denotes
the rescaled Marchenko--Pastur orthogonal polynomials from
[\[fact:MP-basis\]](#fact:MP-basis){reference-type="ref+label"
reference="fact:MP-basis"}.

::: lemma
**Lemma 6** (Marchenko--Pastur Polynomials Linearize Shape
Concatenation). *Let
$$A=\mathsf{M} _\alpha+\mathsf{M} _\beta+\left(1+\frac1d\right)I_d + M_D$$
be as defined in
[\[eq:decomp-of-A\]](#eq:decomp-of-A){reference-type="ref+label"
reference="eq:decomp-of-A"}. Then, for any $t\geq 0$,
$$\mathfrak q_t(A) \coloneqq \mathfrak q^{(\gamma)}_t(A) 
    =  \underbrace{    \sum_{\substack{
        \tau=\tau_1\circ\cdots\circ\tau_t\\
        \tau_i\in\mathcal B(A)\ \forall i\in[t]
    }} 
    \mathsf{M} _\tau}_{\mathsf{P}_t(A) \coloneqq }
    +o_n(1).$$ Here $\{q_t\}_{t\ge0} = \{q^{\mathsf{MP}}_t \}$ denotes
the orthogonal polynomials associated with the Marchenko--Pastur
distribution of parameter $\gamma$
from [4](#def:moninc-MP-basis){reference-type="ref+label"
reference="def:moninc-MP-basis"}.*
:::

# Finding Correction for Deviations

Towards proving the spectral radius of $A$, we first show that its
Chebyshev polynomials admit a nice decomposition into graph matrix basis
as concatenated shapes of $\{\alpha, \beta\}$. Crucially, notice that
even though $A$ contains an identity term, such shape does not appear as
a ground-element for the concatenation.

For the purpose of the analysis, we will momentarily ignore the
negligible component in $A$, namely $M_D$ and $\frac{1}{d} I$, with our
focus restricted to
$$\widetilde{A} = \mathsf{M} _\alpha+ \mathsf{M} _\beta  + I_d \,.$$

Once we establish a tight control on the spectral radius of $A$, we then
apply polynomial expansion via the orthogonal polynomials for
$MP(\gamma)$ to understand $A^{-1}$. In particular, we show that
$A^{-1}$ admits a \"nice\" decomposition in the graph matrix basis via
concatenated shapes of $\alpha$ and $\beta$. Finally, identical to
existing analysis that are tight up to constant factors, we utilize the
Woodbury equality to obtain an inverse for $M$ from that for $A$. This
ultimately allows us to obtain again a nice decomposition of the inner
matrix $Q$ in the graph matrix basis.

## Chebyshev Polynomial of $A$ And Concatenated Shapes

For the reader's convenience, we recall the monic orthogonal polynomial
basis for the Marchenko--Pastur distribution, together with the
recurrence from
[\[def:monic-MP-basis\]](#def:monic-MP-basis){reference-type="ref+label"
reference="def:monic-MP-basis"}.

::: definition
**Definition 7** (Orthogonal Polynomial for Marchenko-Pastur). *Fix
$0<\gamma<1$. Let $\{\mathfrak q_t^{(\gamma)}\}_{t\ge 0}$ be the
polynomial sequence defined by $$\mathfrak q_0^{(\gamma)}(x)=1,
    \qquad
    \mathfrak q_1^{(\gamma)}(x)=x-1,$$ and, for every $t\ge 1$,
$$\mathfrak q_{t+1}^{(\gamma)}(x)
    =
    \bigl(x-(1+\gamma)\bigr)\mathfrak q_t^{(\gamma)}(x)
    -
    \gamma\,\mathfrak q_{t-1}^{(\gamma)}(x).$$*
:::

::: definition
**Definition 8** (Concatenated Shapes for $A$). *Define
$\mathcal{B}(A) = \{ \alpha, \beta\}$, we let $\mathcal{P}_t(A)$ denote
the collection of shapes obtained by proper concatenations of shapes in
$\mathcal{B}(A)$, in other words, proper concatenations of $\alpha$ or
$\beta$.*
:::

::: lemma
**Lemma 9**.
*$$\mathfrak q_t(A) = \sum_{\tau \in \mathcal{P}_t(A)} \mathsf{M} _{\tau} + \mathsf{Error}_t(A)\,.$$
with $$\|\mathsf{Error}_t(A)\|_{sp} = o_n(1).$$ where we emphasize that
the left-hand-side is the matrix-valued polynomial with $P_t(X)$ being
the orthogonal basis for MP($\gamma$) while the right-hand-side is a
linear combination of graph matrices.*
:::

We begin by identifying the error incurred when passing to the
graph-matrix perspective. Recall that $\mathcal{P}_j(M)$ denotes the
collection of proper $j$-way concatenation using base shapes from
$\mathcal{B}(A) = \{A,B\}$. Our goal now is to identify what shapes
arise in the error term: we will formally define their properties, and
show they admit a small norm correction $o_n(1)$ and hence can be safely
discarded.

We will identify the combinatorial properties of the error terms by
induction. For the base case $t=1$ (whereas $t=0$ is trivial as we have
identity on both sides), we have $$\begin{align*}
	LHS = A - I = \mathsf{M} _\alpha+ \mathsf{M} _\beta + I  - I = \mathsf{M} _\alpha+ \mathsf{M} _\beta =  \sum_{\tau\in \mathcal{P}_1(A)} \mathsf{M} _\tau \,.
\end{align*}$$ In other words, $\mathsf{Error}_t(A)=0$ for
$t \in \{0,1\}$.

#### Preliminaries for Shape Intersections

::: definition
**Definition 10** (Half-Diamond Backtracking Intersection). *Let $A$ and
$B$ be two $M_\alpha$-shapes. We say that the composition $A\circ B$
forms a *half-diamond backtracking intersection* if*

1.  *$U_A \not\equiv V_B$, where $U_A$ is the left boundary square
    vertex of $A$ and $V_B$ is the right boundary square vertex of $B$;*

2.  *the two circle vertices of $A$ receive the same set of labels in
    $[d]$ as those in $B$.*
:::

Analogously, we also define a full-diamond backtracking-intersection
except now we have extra vertex intersection between $U_A$ and $V_B$.

::: definition
**Definition 11** (Full-Diamond Backtracking Intersection). *Let $A$ and
$B$ be two $M_\alpha$-shapes. We say that the composition $A\circ B$
forms a *full-diamond backtracking intersection* if*

1.  *$U_A  \equiv V_B$, where $U_A$ is the left boundary square vertex
    of $A$ and $V_B$ is the right boundary square vertex of $B$;*

2.  *the two circle vertices of $A$ receive the same set of labels in
    $[d]$ as those in $B$.*
:::

::: definition
**Definition 12** (Half-Flat Backtracking Intersection). *Let $A$ and
$B$ be two $M_\beta$-shapes. We say that the composition $A\circ B$
forms a *half-flat backtracking intersection* if*

1.  *$U_A \not\equiv V_B$, where $U_A$ is the left boundary square
    vertex of $A$ and $V_B$ is the right boundary square vertex of $B$;*

2.  *the circle vertex of $A$ receives the same label in $[d]$ as that
    in $B$.*
:::

#### Highlight of the Cancellation, and Motivating the Error Term.

We now isolate the cancellation mechanism that underlies the
correspondence between concatenated shapes and the orthogonal
polynomials for the Marchenko--Pastur distribution. The key point is
that the backtracking intersections produced by composing two
$M_\alpha$-shapes collapse, after summing over labels, to the
lower-order terms appearing in the three-term recurrence for the MP
polynomial basis.

::: {#prop:half-diamond-cancellation .proposition}
**Proposition 13** (Half-Diamond Cancellation). *We have
$$\mathsf{M} _{\mathsf{HalfDiamondInt}}
        =
    \gamma \cdot \mathsf{M} _\alpha+ o_d(1).$$ and analogously,
$$\mathsf{M} _{\mathsf{HalfFlatInt}}
        =
    \gamma \cdot \mathsf{M} _\beta   + o_d(1).$$ where
$\gamma= \frac{2m}{d^2}$.*
:::

::: proof
*Proof.* Without loss of generality, consider the $(i,j)$-entry of
$\mathsf{M} _{\mathsf{HalfDiamondInt}}$ for $i\neq j\in [m]$, we have

$$\begin{align*}
	\mathsf{M} _{\mathsf{HalfDiamondInt}}[i,j] &= \sum_{k\notin  \{i,j\}}  \sum_{a< b \in [d]} (2 v_i[a]v_i[b]v_k[a]v_k[b]) \cdot  (2 v_k[a]v_k[b]v_j[a]v_j[b]) \\
	&= 2 \sum_{a<b\in[d]} v_i[a]v_i[b] v_j[a]v_j[b]   \cdot  (\sum_{k\notin \{i,j\}} 2 v_k^2[a]v_k^2[b])\,.
\end{align*}$$ At this point, we may observe that the second term has
mean
$$\mathbb{E}\left[ \sum_{k\notin \{i,j\}} 2\cdot v_k^2[a]\cdot  v_k^2[b] \right] = 2(m-2) \cdot \frac{1}{d^2} = \frac{2m}{d^2} - \frac{4}{d^2} =\gamma+o_d(\frac{1}{d} )\,.$$
Thus, we write $$\begin{align*}
	\mathsf{M} _{\mathsf{HalfDiamondInt}}[i,j] &= 2 \sum_{a<b\in[d]} v_i[a]v_i[b] v_j[a]v_j[b]   \cdot  (\sum_{k\notin \{i,j\}} 2 v_k^2[a]v_k^2[b])\\
	&= 2 \gamma\sum_{a<b\in[d]} v_i[a]v_i[b] v_j[a]v_j[b] -  \\&2\sum_{a<b\in[d]} v_i[a]v_i[b] v_j[a]v_j[b] (  (\sum_{k\notin \{i,j\}} 2 v_k^2[a]v_k^2[b]) - \frac{2m}{d^2} + \frac{2}{d^2} )
\end{align*}$$ Zooming into the deviation term, we can rewrite it as
$$v_k[a]^2v_k[b]^2-\frac1{d^2}
    =
    \frac1d \cdot  h_2(v_k[a])
    +
    \frac1d \cdot  h_2(v_k[b])
    +
    h_2(v_k[a]) \cdot  h_2(v_k[b]).$$ Since this holds for any non-zero
entry of the matrix, we have
$$\mathsf{M} _{\mathsf{HalfDiamondInt}} =\gamma\cdot M_\alpha+ \Delta_{\mathsf{HalfDiamondInt}}$$
with $\Delta_{\mathsf{HalfDiamondInt}} = o_d(1)$

[(to fill in - write the deviation term in graph matrix and show that it
is small norm.)]{style="color: red"}

Similarly, for $\mathsf{M} _{\mathsf{HalfFlatInt}}$, we have
$$\begin{align*}
 \mathsf{M} _{\mathsf{HalfFlatInt}}[i,j] &= \sum_{k\notin \{i,j\}}  \sum_{a\in[d]} h_2(v_i[a]) \cdot h_2(v_i[k]) \cdot h_2(v_k[a]) \cdot h_2(v_j[a])\\& = \sum_{a\in[d]} h_2(v_i[a]) \cdot h_2(v_j[a]) \cdot 	 \sum_{k\notin \{i,j\}}(h_2(v_k[a]))^2\,.
\end{align*}$$ Again, the second term has mean
$m \cdot \frac{2}{d^2} = \gamma$ where we use
$\mathbb{E}[h_2(v_k[a])^2] = \frac{2}{d^2}$. Therefore, up to deviation
term (to put in), we have
$$\mathsf{M} _{\mathsf{HalfFlatInt}} = \gamma\cdot \mathsf{M} _\beta \,.$$

[(to fill in - write the deviation term in graph matrix and show that it
is small norm.)]{style="color: red"} ◻
:::

::: {#prop:diamond-cancellation .proposition}
**Proposition 14** (Diamond Cancellation). *We have
$$\mathsf{M} _{\mathsf{DiamondInt}}= \gamma\cdot I_d+o_d(1).$$*
:::

::: proof
*Proof.* The diamond intersection is the fully backtracking
configuration obtained when the two circle vertices are identified and
the two outer square boundary vertices are also identified. Thus the
composition no longer produces a nontrivial backbone shape.
$$\begin{align*}
 \mathsf{M} _{\mathsf{DiamondInt}}[i,i] = \left(2 \sum_{a<b} \sum_{k\notin \{i,j\}} v_i[a]\cdot v_j[a]\cdot v_i[b]\cdot v_j[b] \right)^2
\end{align*}$$ Next, we observe that this term has mean
$$4\cdot (m-2) \cdot \binom{d}{2} \cdot \frac{1}{d^2} = \frac{2m}{d^2}=\gamma +o_d(1)$$
where we note that the factor $4$ comes from the scalar-$2$, and $m$
from the summation over the labels of $d$, $\binom{d}{2}$ from the
summation of pairs $a<b$ and $\frac{1}{d^2}$ from the variance of the
random variables.

[(fill in the decomposition with deviation term + organization into
graph matrix basis)]{style="color: red"} ◻
:::

Together, these two identities show that the backtracking pieces
generated by shape concatenation reproduce exactly the correction terms
in the Marchenko--Pastur three-term recurrence. This is the cancellation
that allows the $t$-fold concatenation expansion to match $P_t(A)$,
rather than the ordinary power $A^t$.

## Formal Decomposition for MP Error Terms

Our key observation is that every error term is created by a terminal
gadget that incurs (non-backtracking) vertex collision with prior
gadgets. More precisely, as we build a record of gadgets from right to
left, the error terms are generated at the first point where the newly
attached gadget incurs vertex intersection (that is additionally not a
backtracking intersection). We enforce local injectivity up to this
terminal gadget, but we allow the terminal gadget to intersect either
the current local prefix or a piece that appeared earlier in the global
record. This flexibility is important for handling three-way
backtracking/diagonal errors, where a backtracking pair also interacts
with an earlier part of the concatenation.

#### Graph Matrix Basics

In light of this discussion, we first isolate the contribution
corresponding to the idealized setting where no unintended vertex
collisions occur. This leads to the notion of *proper concatenation*,
which captures the clean decomposition of shapes along their shared
boundary without introducing any additional intersections. We now
formalize this operation.

::: {#def:shape-concate .definition}
**Definition 15** ((Proper) Shape Concatenation). *Given shapes $\alpha$
and $\beta$ such that $|V_{\alpha}| = |U_{\beta}|$, we take the
concatenation $\alpha \circ \beta$ of $\alpha$ and $\beta$ to be the
shape such that:*

1.  *$V(\alpha \circ \beta) = V(\alpha) \cup V(\beta)$ where the
    vertices in $V_{\alpha}$ are identified with the vertices in
    $U_{\beta}$.*

2.  *$U_{\alpha \circ \beta} = U_{\alpha}$ and
    $V_{\alpha \circ \beta} = V_{\beta}$.*

3.  *$E(\alpha \circ \beta) = E(\alpha) \cup E(\beta)$.*

*In other words, $\alpha \circ \beta$ is the shape obtained by gluing
$\alpha$ and $\beta$ together along $V_{\alpha}$ and $U_{\beta}$,
keeping all other vertices distinct, and taking all of the edges in both
$\alpha$ and $\beta$.*

*This definition extends naturally to a sequence of $k$ shapes
$\tau_1,\ldots,\tau_k$ such that for each $j \in [k-1]$,
$|V_{\tau_j}| = |U_{\tau_{j+1}}|$. We all this a $k$-way concatenation.
We can obtain the concatenation $\tau_1 \circ \cdots \circ \tau_k$ by
concatenating these shapes together one by one (it is not hard to check
that the order of the concatenations does not matter).*
:::

::: definition
**Definition 16** (Intersection patterns). *Given two shapes $\alpha$
and $\beta$ such that $|V_{\alpha}| = |U_{\beta}|$, we define an
intersection pattern for $\alpha$ and $\beta$ to be a non-empty set
$I \subseteq \left(V(\alpha) \setminus V_{\alpha}\right) \times \left(V(\beta) \setminus U_{\beta}\right)$
of intersection edges where each vertex is incident to at most one edge.
Whenever we have an intersection edge $e = \{a,b\}$, this means that
when we consider maps $\sigma: V(\alpha) \cup V(\beta) \to [n]$, we have
the restriction that $\sigma(a) = \sigma(b)$.*

*We define $\tau_{I}$ to be the shape obtained from $\alpha$ and $\beta$
as follows:*

1.  *We start with $\alpha \circ \beta$.*

2.  *For each intersection edge $e = \{a,b\}$, we merge $a$ and $b$
    together into one vertex.*
:::

For convenience of our analysis, we will view intersection patterns as
shapes as well, except it additionally comes with intersection edge that
specifies vertex collisions.

::: definition
**Definition 17**. *We define $Int_{\alpha,\beta}$ to be the set of
possible intersection patterns for $\alpha$ and $\beta$.*
:::

::: definition
**Definition 18** ($\circ$ and $\cdot$ notation). *Given two shapes
$\alpha_1$ and $\alpha_2$, we use $\circ$ to denote proper
concatenation, and $\cdot$ to denote (possibly) improper concatenations.
In other words, $\alpha_1\circ  \alpha_2$ denotes a single shape
obtained by proper concatenation, while $\alpha_1\cdot \alpha_2$ denotes
a collections of shapes that include both proper concatenation and
intersection shapes.*
:::

::: proposition
**Proposition 19**. *For all shapes $\alpha$ and $\beta$ such that
$|V_{\alpha}| = |U_{\beta}|$,
${\mathsf{M} }_{\alpha}{\mathsf{M} }_{\beta}    = {\mathsf{M} }_{\alpha \circ \beta} + \sum_{I \in Int_{\alpha,\beta}}{{\mathsf{M} _{\tau_I}}}$.*
:::

We first isolate the backtracking intersections that are canceled by the
MP recurrence.

::: definition
**Definition 20** (Well-behaved Backtracking Intersectons). *Let
$$\tau_t\cdot \tau_{t-1}\cdot \dots \cdot \tau_1,
    \qquad \tau_i\in\{\alpha,\beta\},$$ be a gadget record. We say that
an adjacent pair $$\tau_s\cdot \tau_{s-1}$$ forms an *well-behaved
backtracking intersection* if the following hold:*

1.  *$\tau_s$ and $\tau_{s-1}$ form one of the designated backtracking
    intersections: half-diamond, half-flat, or full-diamond;*

2.  *the vertices participating in this backtracking block have no
    additional vertex intersections with the earlier prefix
    $$\tau_{s-2}\cdot \dots \cdot \tau_1.$$*

*If the first condition holds but the second condition fails, we call
$\tau_s\cdot\tau_{s-1}$ a *non-isolated backtracking pair*. These are
the three-way backtracking/diagonal intersections.*
:::

::: {#def:local-collision-pieces .definition}
**Definition 21** (Local-Collision Pieces for MP Polynomials (MP-LCP)).
*Fix a gadget record $$\tau_t\cdot \tau_{t-1}\cdot \dots \cdot \tau_1,
    \qquad \tau_i\in\{\alpha,\beta\}.$$ A consecutive sub-record $$R
    =
    \tau_b\cdot \tau_{b-1}\cdot \dots \cdot \tau_a$$ is called a
*local-collision piece*, abbreviated *LCP*, if it satisfies the
following conditions:*

1.  *Each constituent gadget is either of shape $\mathsf{M} _\alpha$ or
    $\mathsf{M} _\beta$.*

2.  *The concatenation before the terminal gadget is locally proper.
    That is, $$\tau_{b-1}\circ\tau_{b-2}\circ\cdots\circ\tau_a$$ has no
    vertex intersections beyond the prescribed concatenation
    boundaries.*

3.  *The terminal gadget $\tau_b$ has a nontrivial vertex intersection
    with some earlier gadget $\tau_j$, where $j<b$. The gadget $\tau_j$
    may lie either inside the same block, i.e. $a\leq j\leq b-1$, or
    inside an earlier block of the global decomposition.*

4.  *If the only intersection involving $\tau_b$ is a well-behaved
    backtracking intersection with $\tau_{b-1}$, then the leading term
    is not regarded as an error term; it is canceled by the MP
    recurrence. Only the centered residual from the corresponding
    backtracking cancellation is recorded as an LCP.*

*The length of an LCP is the number of underlying gadgets in its
sub-record. We call $\tau_a$ the start and $\tau_b$ the end of the LCP.*
:::

::: definition
**Definition 22** (LCP-Decomposition). *Let $\tau$ be an improper shape
with underlying concatenation record
$$\tau_t\cdot \tau_{t-1}\cdot \dots \cdot \tau_1,
%    \qquad \tau_i\in\{\alpha,\beta\}.$$ We say that $\tau$ admits an
*LCP-decomposition* if this record can be partitioned into consecutive
blocks $$\tau_t\cdot \tau_{t-1}\cdot \dots \cdot \tau_1
    =
   R_r\cdot R_{r-1}\cdot \dots \cdot R_1$$ such that each block $R_j$ is
either a proper concatenated block or an LCP.*
:::

As a remark, we allow vertex intersections between different blocks. The
only forbidden configuration is an unresolved isolated backtracking pair
across the boundary between two adjacent blocks. Every isolated
backtracking pair is either canceled by the MP recurrence or absorbed
into the centered residual LCP coming from the corresponding
backtracking cancellation.

::: {#obs:lcp-terminal-not-isolated-backtracking .observation}
**Observation 23** (Terminal interaction of an LCP). *Let
$$R=\tau_b\cdot\tau_{b-1}\cdot\dots\cdot\tau_a$$ be an LCP. Then the
terminal gadget $\tau_b$ is not a purely isolated well-behaved
backtracking intersection with $\tau_{b-1}$. More precisely, one of the
following holds:*

1.  *$\tau_b$ has a nontrivial non-backtracking intersection with some
    earlier gadget in the record; or*

2.  *$\tau_b\cdot\tau_{b-1}$ forms a non-well-bhehaved backtracking
    intersection, i.e. a three-way backtracking/diagonal interaction;
    or*

3.  *$\tau_b$ is the centered residual left after an isolated
    backtracking cancellation. [**(Jeff: add pointers to formal
    def)**]{style="color: blue"}*

*In particular, the leading contribution of a purely isolated
backtracking pair is never treated as an error term; it is canceled by
the MP recurrence.*
:::

With this definition, we can state the structural property of the error
terms.

::: {#prop:error-term-A-equivalence .proposition}
**Proposition 24** (Structural Property for Error Terms). *After
applying the backtracking cancellations coming from the MP recurrence,
every summand appearing in $\mathfrak q_t(A)$ has an underlying
concatenation record of the form
$$\tau_t\cdot \tau_{t-1}\cdot \dots \cdot \tau_2\cdot \tau_1,
    \qquad \tau_i\in\{\alpha,\beta\}.$$ The summands whose records are
proper concatenations are exactly the desired terms in
$\mathsf{P}_t(A)$. Every remaining summand, i.e. every error term,
admits an LCP-decomposition.*
:::

::: proof
*Proof.* We prove the statement by induction on $t$. The claim is
trivial for $t=0$ and $t=1$. $$\mathfrak q_0(A)=I,$$ and
$$\mathfrak q_1(A)=A-I=\mathsf{M} _\alpha+\mathsf{M} _\beta.$$ Thus
there are no error terms at levels $0$ and $1$.

For $t=2$, every term comes from multiplying two gadgets from
$\{\alpha,\beta\}$. If the two gadgets concatenate properly, the
resulting shape belongs to $\mathcal P_2(A)$. If the terminal gadget has
a nontrivial non-backtracking intersection with the previous gadget, the
resulting shape is an LCP of length $2$. If the two gadgets form an
isolated backtracking pair, then its leading contribution is canceled by
the lower-order terms in the MP recurrence. The only possible survivors
are the centered residuals from the corresponding backtracking
cancellation, and by Definition
[21](#def:local-collision-pieces){reference-type="ref"
reference="def:local-collision-pieces"} these residuals are recorded as
LCPs supported on the same two-gadget record. Hence the proposition
holds for $t=2$.

Now assume the proposition holds for all levels up to $t$. We prove it
for $t+1$.

Using the MP recurrence and the identity
$$A-I=\mathsf{M} _\alpha+\mathsf{M} _\beta,$$ we have $$\begin{align*}
    \mathfrak q_{t+1}(A)
    &=
    (A-(1+\gamma)I)\mathfrak q_t(A)-\gamma \mathfrak q_{t-1}(A)  \\
    &=
    (\mathsf{M} _\alpha+\mathsf{M} _\beta-\gamma I)\mathfrak q_t(A)
    -\gamma \mathfrak q_{t-1}(A).
\end{align*}$$ Therefore every new non-scalar multiplication term is
obtained by attaching a new gadget $\sigma\in\{\alpha,\beta\}$ to the
left of a term from $P_t(A)$. By the induction hypothesis, each term of
$P_t(A)$ has a gadget record
$$\tau_t\cdot \tau_{t-1}\cdot \dots \cdot \tau_1,
    \qquad \tau_i\in\{\alpha,\beta\},$$ and each error term among them
admits an LCP-decomposition. After multiplying by $\sigma$, the new
record is
$$\sigma\cdot \tau_t\cdot \tau_{t-1}\cdot \dots \cdot \tau_1.$$

We classify the possible interactions of $\sigma$ with the previous
record.

**Case 1: $\sigma$ concatenates properly.**

Suppose $\sigma$ has no vertex intersection with the previous shape
except for the boundary vertex required by concatenation. If the old
term was a proper $t$-way concatenation, then the new term is a proper
$(t+1)$-way concatenation, and hence belongs to $\mathcal P_{t+1}(A)$.

If the old term was already an error term, then by induction it admits
an LCP-decomposition. Since $\sigma$ attaches properly, it introduces no
new terminal collision. We therefore either attach $\sigma$ to the
leftmost proper block, or create a new proper block at the left end. The
resulting term still admits an LCP-decomposition.

**Case 2: $\sigma$ creates a nontrivial non-backtracking collision.**

Suppose $\sigma$ has a nontrivial vertex intersection with some earlier
gadget in the record, and this interaction is not an isolated
backtracking intersection with the adjacent gadget $\tau_t$.

Take the maximal locally proper run immediately preceding $\sigma$. That
is, choose the smallest index $a$ such that
$$\tau_t\cdot \tau_{t-1}\cdot \dots \cdot \tau_a$$ is locally proper
before adding $\sigma$, while extending further to the right would cross
an existing LCP boundary. Then
$$\tau_t\circ \tau_{t-1}\circ \cdots \circ \tau_a$$ is proper by
construction.

The terminal gadget $\sigma$ has a nontrivial intersection with some
earlier gadget in the full record. This earlier gadget may lie inside
the locally proper run $$\tau_t,\tau_{t-1},\ldots,\tau_a,$$ or it may
lie inside an earlier LCP block. In either case, the consecutive
sub-record
$$\sigma\cdot \tau_t\cdot \tau_{t-1}\cdot \dots \cdot \tau_a$$ satisfies
the definition of an LCP: it is locally injective up to the terminal
gadget $\sigma$, and the terminal gadget intersects something that
appeared earlier in the global record.

The remaining part of the old record already has an LCP-decomposition by
the induction hypothesis. Thus adding this new terminal LCP gives an
LCP-decomposition of the new error term.

**Case 3: $\sigma$ forms a non-isolated backtracking pair.**

Now suppose $\sigma$ forms a backtracking intersection with the adjacent
gadget $\tau_t$, but the backtracking block is not isolated from the
earlier prefix $$\tau_{t-1}\cdot \dots \cdot \tau_1.$$ Equivalently,
some vertex participating in the backtracking block also intersects an
earlier gadget. This is the three-way backtracking/diagonal case.

This case is an LCP under Definition
[21](#def:local-collision-pieces){reference-type="ref"
reference="def:local-collision-pieces"}. Indeed, the block
$$\sigma\cdot \tau_t$$ is locally proper before adding the terminal
gadget $\sigma$, since its prefix consists only of the single gadget
$\tau_t$. The terminal gadget $\sigma$ intersects the adjacent gadget
$\tau_t$ through the backtracking configuration, and because the
backtracking pair is non-isolated, the corresponding diagonal or
identity replacement is not exact relative to the earlier prefix. Hence
this surviving three-way term is recorded as an LCP supported on the
non-isolated backtracking block, with the additional cross-block vertex
intersection allowed by the definition.

The rest of the record is already decomposed by induction, so the whole
term admits an LCP-decomposition.

**Case 4: $\sigma$ forms an isolated backtracking pair.**

Finally suppose $\sigma$ and $\tau_t$ form an isolated backtracking
pair. Then the backtracking cancellation identities apply. The
half-diamond and half-flat intersections have leading contributions of
the form $\gamma \mathsf{M} _\alpha$ or $\gamma \mathsf{M} _\beta,$ and
these leading terms are canceled by the contribution of $-\gamma P_t(A)$
in the recurrence. The full-diamond intersection has leading
contribution $\gamma I,$ and this leading term is canceled by the
contribution of $-\gamma P_{t-1}(A).$

Thus an isolated backtracking pair never remains as an unresolved
backtracking interaction in the error expansion. Its leading
contribution is paired with, and canceled by, the corresponding
lower-order term in the MP recurrence. The only part that can survive is
the centered residual from the relevant cancellation identity. By
Definition [21](#def:local-collision-pieces){reference-type="ref"
reference="def:local-collision-pieces"}, this residual is recorded as an
LCP supported on the same underlying backtracking pair. Hence the
resulting summand again admits an LCP-decomposition.

The four cases above exhaust all possible interactions between the newly
attached gadget $\sigma$ and the existing record.

It remains only to account for the scalar recurrence terms
$$-\gamma \mathfrak q_t(A)
    \qquad\text{and}\qquad
    -\gamma \mathfrak q_{t-1}(A).$$ These terms introduce no new vertex
intersections. They serve only to cancel the leading contributions of
the isolated backtracking pairs considered in Case 4. After grouping
each scalar recurrence term with the corresponding isolated backtracking
contribution, the leading backtracking piece is removed. Any leftover
contribution is precisely the centered residual already recorded as an
LCP. If the term being canceled is attached to a summand that already
contains error pieces, then the existing LCP-decomposition is preserved
by the induction hypothesis.

Consequently, every surviving non-proper summand in
$\mathfrak q_{t+1}(A)$ admits an LCP-decomposition. Moreover, the
construction keeps track of exactly one new gadget added at this step,
so every surviving summand in $\mathfrak q_{t+1}(A)$ has an underlying
record of exactly $t+1$ gadgets from $\{\alpha,\beta\}$.

This completes the induction. ◻
:::

## Spectral Radius of $A$

::: lemma
**Lemma 25** (Spectral Radius via Norm Bounds for the Centered Matrix).
*Let $$Y \coloneqq \mathsf{M} _\alpha+\mathsf{M} _\beta-\gamma I.$$
Equivalently, up to the negligible $d^{-1}I$ correction in the
definition of $A$, we have $$Y=A-(1+\gamma)I+o_d(1).$$ Then, with high
probability, $$\|A-(1+\gamma)I\|_{\mathrm{sp}}
    =
    \|Y\|_{\mathrm{sp}} 
    \le
    \bigl(1+o_d(1)\bigr)2\sqrt{\gamma}.$$*
:::

::::: proof
*Proof.* [**(Jeff: somewhere we should put in the expectation, but im
not sure where atm\...)**]{style="color: blue"} We prove the claim by
the trace moment method. Fix $q=\operatorname{polylog}(d)$, to be chosen
sufficiently large. It suffices to show that $$\mathbb{E}\Tr(Y^{2q})
    \le
    \bigl(1+o_d(1)\bigr) \cdot  m \cdot (2\sqrt{\gamma})^{2q}.$$

The main ingredient is that we should not expand $Y^{2q}$ in the
monomial basis. The cancellation coming from the negative diagonal term
$-\gamma I$ is crucial. Instead, we expand $Y^{2q}$ in the Chebyshev
polynomial basis associated with the support of Marchenko--Pastur law of
parameter $\gamma$.

Let $\{\mathfrak q_t\}_{t\ge0}$ be the orthogonal polynomials for
MP$(\gamma)$ distribution as defined in
[4](#def:moninc-MP-basis){reference-type="ref+label"
reference="def:moninc-MP-basis"}, we have $$\mathfrak q_0(A)=I,
    \qquad
    \mathfrak q_1(A)=A- I=\mathsf{M} _\alpha+ \mathsf{M} _\beta + o_d(1),$$
and, for $t\ge1$, $$(A - (1+\gamma) I)  \cdot  \mathfrak q_t(A)
    =
    \mathfrak q_{t+1}(A)+\gamma  \cdot \mathfrak q_{t-1}(A)\,.$$ The
$o_d(1)$ error comes only from the negligible difference between $Y$ and
$A-(1+\gamma)I$, and will be absorbed into the final deviation term.

Write $$Y^k
    =
    \sum_{t=0}^{k} c_t(k) \cdot \mathfrak q_t(A)  = \sum_{t=0}^k c_t(k) \cdot \left(\mathsf{P}_t(A)+ \mathsf{Error}_k\right).$$
Ignoring for the moment the error from approximating $P_t(A)$ by the
$t$-wise proper concatenations in $\mathsf{P}_t(A)$, the coefficients
satisfy the recurrence $$c_t(k+1)
    =
    c_{t-1}(k)+\gamma c_{t+1}(k),
    \qquad t\ge1,$$ with initial condition $$c_0(0)=1,
    c_t(0) =0 \,.$$ for any $t>0$ as we have
$$Y^0 = I = \mathfrak q_0(A) \,.$$

[**(Jeff: these are w.h.p. statements
right?\...)**]{style="color: blue"}

We now derive the coefficient recurrence. Since
$$\mathfrak q_0(A)=I, \qquad \mathfrak q_1(A)=A-I,$$ we have
$$Y\mathfrak q_0(A) = \bigl(A-(1+\gamma)I\bigr)\mathfrak q_0(A) = P_1(A)-\gamma \mathfrak q_0(A).$$
On the other hand, for $t\ge1$, the MP recurrence gives
$$Y\cdot \mathfrak q_t(A)=\mathfrak q_{t+1}(A)+\gamma \mathfrak q_{t-1}(A).$$
Therefore the coefficients satisfy
$$c_0(k+1)=\gamma c_1(k)-\gamma c_0(k),$$
$$c_1(k+1)=c_0(k)+\gamma c_2(k),$$ and, for $t\ge2$,
$$c_t(k+1)=c_{t-1}(k)+\gamma c_{t+1}(k).$$ We will use the following
coefficient bound.

::: claim
**Claim 26** (Coefficient bound in the monic MP basis). *Assume
$0<\gamma\le1$. For every $k\ge0$ and every $t\ge0$,
$$|c_t(k)| \le \gamma^{-t/2}(2\sqrt{\gamma})^k.$$ In particular, for
$k=2q$, $$|c_t(2q)| \le \gamma^{-t/2}(2\sqrt{\gamma})^{2q}.$$*
:::

::: proof
*Proof.* Define $$B_k:=\max_{t\ge0}\gamma^{t/2}|c_t(k)|.$$ We prove that
$$B_{k+1}\le 2\sqrt{\gamma}\,B_k.$$ First consider $t\ge2$. Using the
recurrence,
$$\begin{aligned} \gamma^{t/2}|c_t(k+1)| &\le \gamma^{t/2}|c_{t-1}(k)| + \gamma^{t/2}\gamma |c_{t+1}(k)| \\ &= \sqrt{\gamma}\,\gamma^{(t-1)/2}|c_{t-1}(k)| + \sqrt{\gamma}\,\gamma^{(t+1)/2}|c_{t+1}(k)| \\ &\le 2\sqrt{\gamma}\,B_k. \end{aligned}$$
For $t=1$, we have
$$\begin{aligned} \gamma^{1/2}|c_1(k+1)| &\le \sqrt{\gamma}|c_0(k)| + \sqrt{\gamma}\gamma |c_2(k)| \\ &\le 2\sqrt{\gamma}\,B_k. \end{aligned}$$
Finally, for $t=0$, we use the boundary recurrence:
$$\begin{aligned} |c_0(k+1)| &\le \gamma |c_1(k)|+\gamma |c_0(k)| \\ &= \sqrt{\gamma}\,\gamma^{1/2}|c_1(k)| + \gamma |c_0(k)|. \end{aligned}$$
Since $0<\gamma\le1$, we have $\gamma\le \sqrt{\gamma}$, and therefore
$$|c_0(k+1)| \le 2\sqrt{\gamma}\,B_k.$$ Combining the three cases gives
$$B_{k+1}\le 2\sqrt{\gamma}\,B_k.$$ Since $B_0=1$, induction yields
$$B_k\le (2\sqrt{\gamma})^k.$$ Equivalently,
$$|c_t(k)| \le \gamma^{-t/2}(2\sqrt{\gamma})^k.$$ This proves the
claim. ◻
:::

[(the final bound should be able to be wrapped up once we have a
spectral norm bound for the deviation term at each polynomial
approximation)]{style="color: red"}

[**(Jeff: double check - this suggests that a bound of the form
$\sqrt{\gamma}^i$ for the spectral norm of the deviation term would have
sufficed for our purpose as long as
$$\gamma^{- i/2} \cdot \mathsf{Bound for Error} \leq \operatorname{poly}(i)$$)**]{style="color: blue"}

[**(Jeff: the updated deviation bound does behave as this as we
like\...check out block-value bound for LCP )**]{style="color: blue"}

[(add links + text for wrapping up the proof)]{style="color: red"} ◻
:::::

## Block-Value Bound for Local-Collision-Pieces

#### Factor Assignment Scheme

The crux of our argument is the following factor-assignment scheme.

::: mdframed
[]{#prop:vtx-assignment label="prop:vtx-assignment"} Each vertex $i$
vertex requires a factor $\mathsf{weight}{(i)}$ when it first appears in
the walk (that is a factor of $d$ for a circle vertex, and a factor of
$m$ for a square vertex) and a subsequent factor of $O(q)$ when it
appears as an incoming active-vertex of some $F$ edge in the walk. We
assign its corresponding factor as the following,

1.  Assign a factor of $\sqrt{\mathsf{weight}(i) }$ for the step if the
    vertex is appearing for the first time;

2.  Assign a factor of $\sqrt{\mathsf{weight}(i)}$ for the step if the
    vertex is appearing for the last (final) time;

3.  Assign a factor of $2q \cdot |V(\tau)|$ if the vertex is not
    incident to the vertex-component of final-appearance vertices
    connected to the current walk boundary $U_\tau$. (For example, the
    vertex makes a middle appearance as the destination of an $F$- or
    $H$-edge.)
:::

Besides the vertex factor, we also consider the following scheme for
edge-factor assignment.

::: mdframed
[]{#prop: edge-value-assignment label="prop: edge-value-assignment"}
Each edge (random variable $g_e$ that appears for an even number of
times) contributes an analytical value of $1$ , and we assign this value
to each individual step that traverses along edge $e$ via factor
$B_{ev}(i,e)$-the factor assigned to step-$i$ from edge-$e$- as
following.

1.  If the appearance of random variable $e$ contains $\geq 2$ copies of
    $h_1$ edge, assign the first and final copy a factor of
    $\frac{1}{\sqrt{d}}$, and assign a factor of $\frac{2q}{\sqrt{d}}$
    for any middle appearance;

2.  If the appearance of random variable $e$ contains $\geq 2$ copies of
    $h_2$ edge, assign the first and final copy a factor of
    $\frac{\sqrt{2}}{d}$;
:::

::: observation
**Observation 27**. *Let $x\sim N(0,1/d)$, and let
$$h_1(x)=x,\qquad h_2(x)=x^2-\frac1d .$$ For any $t_1,t_2\ge 0$ with
$t_1+t_2>0$,
$$\mathbb{E}\!\left[h_1(x)^{t_1} h_2(x)^{t_2}\right]\neq 0$$ only if
$t_1\ge 2$ or $t_2\ge 2$. Equivalently, if $t_1,t_2\in\{0,1\}$ and
$t_1+t_2>0$, then
$$\mathbb{E}\!\left[h_1(x)^{t_1} h_2(x)^{t_2}\right]=0.$$*
:::

::: {#lem:LCP-bound .lemma}
**Lemma 28** (Block-Value Bound for LCP). *For any $t>0$, we have
$$B(\tau) \leq \frac{\operatorname{poly}(t, q) }{\sqrt{d}} \cdot \sqrt{\gamma}^{t-1} \,.$$*
:::

::: proof
*Proof to [28](#lem:LCP-bound){reference-type="ref+label"
reference="lem:LCP-bound"} .* For any LCP $\tau$, we decompose it as
$\tau = \tau_I \cdot \tau_R$ where $\tau_I$ is the terminal gadget, and
$\tau_R$ is the properly concatenated part. The block-value bound the
follows by the next two claims, as we take
$$B_q(\tau)\leq B_q(\tau_R) \cdot B_q(\tau_I) \leq \frac{\operatorname{poly}(t,q)}{\sqrt{d}} \cdot \sqrt{\gamma}^{t-1}$$ ◻
:::

::: {#clm:block-value-proper-prefix .claim}
**Claim 29** (Block value of a locally proper concatenation). *Let
$$\tau=\tau_t\cdot \tau_{t-1}\cdot \dots \cdot \tau_1$$ be an LCP of
length $t$, and let $$\tau_R
    :=
    \tau_{t-1}\circ \tau_{t-2}\circ \dots \circ \tau_1$$ be its locally
proper concatenation. Assume $\gamma<1$. Then $$B_q(\tau_R)
    \le
    (1+o_d(1))^t\cdot 4(t-1)\sqrt{\gamma}^{\,t-1}.$$ for any $q\ll d$.*
:::

::: {#clm:collision-gadget-block-bound .claim}
**Claim 30** (Block value bound for collision gadget). *Let $\tau_I$ be
a collision gadget (i.e. a terminal gadget in an LCP), we have
$$B_q(\tau_I) \leq  \frac{\operatorname{poly}(q)}{\sqrt{d}} \cdot \sqrt{\gamma}$$
for any $q\ll d$.*
:::

::: proof
*Proof to
[29](#clm:block-value-proper-prefix){reference-type="ref+label"
reference="clm:block-value-proper-prefix"}.* We apply the block-value
factor assignment to the proper concatenation
$$\tau_R=\tau_{t-1}\circ \tau_{t-2}\circ \dots \circ \tau_1.$$ For each
interval, we call a vertex a *separator vertex* for the gadget if it
makes both a prior and a subsequent appearance outside this interval; in
particular, it is a middle-appearance vertex for the block-value applied
to the whole interval of $\tau_R$. We first observe that there exists at
least one gadget among the $t-1$ gadgets of $\tau_R$ that has its left
boundary disconnected from its right boundary by the separator of
$\tau_R$.

For a non-anchor $\alpha$-gadget, the block value is at most
$$2\cdot \frac{\sqrt{m\binom d2}}{d^2}
    =
    (1+o_d(1))\sqrt{\frac{2m}{d^2}}
    =
    (1+o_d(1))\sqrt{\gamma}.$$ On the other hand, a non-anchor
$\beta$-gadget is negligble: its two $h_2$-edges contribute $2/d^2$,
while the dominant vertex contribution is at most $\sqrt{md}$. Hence
$$B_q(\beta\text{-non-anchor})
    \le
    \frac{2\sqrt{md}}{d^2}
    =
    o_d(1),$$ in the regime $m=O(d^2)$. In particular, it is bounded by
$(1+o_d(1))\sqrt{\gamma}$. Therefore, since there are at most $t-2$
non-anchor gadgets, we have $$B_q(\textsf{Non\mbox{-}Anchor})
    \le
    (1+o_d(1))^{t-2}\sqrt{\gamma}^{\,t-2}.$$

It remains to bound the anchor contribution. There are at most $t-1$
choices for the anchor gadget.

First suppose the anchor is an $\alpha$-gadget. For each such gadget,
there are two possible square-separator choices, and one possible
two-circle separator choice. The square-separator choices contribute at
most $$2\cdot
    \left(
        2\cdot \frac{\sqrt{m\binom d2}}{d^2}
    \right)
    =
    (1+o_d(1))\,2\sqrt{\gamma}.$$ The two-circle separator contribute at
most $\gamma$, as we have
$$(1+o_d(1)) \cdot 2 \cdot \frac{m}{d^2} = (1+o_d(1))  \cdot \gamma$$
Hence, $$B_q(\textsf{Anchor}(\alpha))
    \le
    (1+o_d(1))(t-1)(2\sqrt{\gamma}+\gamma).$$

Similarly, if the anchor is a $\beta$-gadget, then its middle circle
vertex serves as the separator. The two square-side contributions give
$$B_q(\textsf{Anchor}(\beta))
    \le
    (1+o_d(1))(t-1)\frac{2m}{d^2}
    =
    (1+o_d(1))(t-1)\gamma.$$ Combining the two anchor possibilities, we
obtain $$B_q(\textsf{Anchor})
    \le
    (1+o_d(1))(t-1)(2\sqrt{\gamma}+2\gamma).$$

Putting together the anchor and non-anchor estimates, $$\begin{aligned}
    B_q(\tau_R)
    &\le
    B_q(\textsf{Non\mbox{-}Anchor})\cdot B_q(\textsf{Anchor}) \\
    &\le
    (1+o_d(1))^{t-1}
    \sqrt{\gamma}^{\,t-2}
    \cdot
    (t-1)(2\sqrt{\gamma}+2\gamma).
\end{aligned}$$ Since $\gamma<1$, we have $\gamma\le \sqrt{\gamma}$, and
hence $$2\sqrt{\gamma}+2\gamma
    \le
    4\sqrt{\gamma}.$$ Therefore $$B_q(\tau_R)
    \le
    (1+o_d(1))^{t-1}\cdot 4(t-1)\sqrt{\gamma}^{\,t-1}.$$ Weakening
$(1+o_d(1))^{t-1}\le (1+o_d(1))^t$, we obtain $$B_q(\tau_R)
    \le
    (1+o_d(1))^t\cdot 4(t-1)\sqrt{\gamma}^{\,t-1}.$$ This proves the
claim. ◻
:::

::: proof
*Proof
to [30](#clm:collision-gadget-block-bound){reference-type="ref+label"
reference="clm:collision-gadget-block-bound"}.* Recall from the
structural property of LCP decomposition and
[23](#obs:lcp-terminal-not-isolated-backtracking){reference-type="ref+label"
reference="obs:lcp-terminal-not-isolated-backtracking"}, the final
collision gadget satisfies the following property,

1.  it has a nontrivial non-backtracking intersection with some earlier
    gadget in the record; or

2.  $\tau_b\cdot\tau_{b-1}$ forms a non-isolated backtracking pair, i.e.
    a three-way backtracking/diagonal interaction; or

3.  the term is the centered residual left after an isolated
    backtracking cancellation.

#### Block value bound for non-backtracking intersection

In this case, the edge-values is $O(\frac{q^4}{d^2})$ while we have a
vertex factor of either $\sqrt{md^2}$ or $\sqrt{m^2}$ provided there is
no additional vertex making a middle appearance. However, by the
property of non-backtracking intersection, we have at least one extra
vertex making a middle appearance, and any such appearance gives a gap
of $O(\frac{q}{\sqrt{d}} )$, hence we have
$$B_q( \textsf{Non-backtracking Intersection Gadget} ) \leq O(\frac{t^5}{\sqrt{d}} \cdot \sqrt{\gamma} )\,.$$

[(fill in block value bounds for the other two
cases)]{style="color: red"} ◻
:::

## Shifting From $A$ to $M$

#### Obtaining Inverse of $M$ via Woodbury Identity

The decomposition of $M$ into $A$ and a rank-2 matrix $B$
([\[eq:M-decomposition\]](#eq:M-decomposition){reference-type="ref+label"
reference="eq:M-decomposition"}) allows us to apply the Woodbury matrix
identity about the inverse of low-rank corrections of invertible
matrices.

::: {#fact:invertibility .fact}
**Fact 31** (Matrix Invertibility). *Suppose
$A \in \mathbb{R}^{n_1 \times n_1}$ and
$C \in \mathbb{R}^{n_2 \times n_2}$ are both invertible matrices, and
$U\in \mathbb{R}^{n_1 \times n_2}$ and
$V \in \mathbb{R}^{n_2 \times n_1}$ are arbitrary. Then, $A + U C V$ is
invertible if and only if $C^{-1} + V A^{-1} U$ is invertible.*
:::

::: {#fact:woodbury .fact}
**Fact 32** (Woodbury matrix identity [@Woo59]). *Suppose
$A \in \mathbb{R}^{n_1 \times n_1}$ and
$C \in \mathbb{R}^{n_2 \times n_2}$ are both invertible matrices, and
$U\in \mathbb{R}^{n_1 \times n_2}$ and
$V \in \mathbb{R}^{n_2 \times n_1}$ are arbitrary. Then
$$(A+ UCV)^{-1} = A^{-1} - A^{-1}U\left(C^{-1}+ VA^{-1}U\right)^{-1}VA^{-1}  \,.$$*
:::

In light of [32](#fact:woodbury){reference-type="ref+Label"
reference="fact:woodbury"}, we can write $B$ as $B = UCU^T$ where
$U = V^T = \frac{1}{\sqrt{d}} \begin{bmatrix} 1_m & \eta \end{bmatrix} \in \mathbb{R}^{m \times 2}$
and $C = \begin{bmatrix} 1 & 1 \\ 1 & 0 \end{bmatrix}$, and
$M = A + UCU^T$. Note that
$C^{-1} = \begin{bmatrix} 0 & 1 \\ 1 & -1 \end{bmatrix}$, and we have
$$\begin{align*}
    C^{-1} + U^T A^{-1}U  = \begin{bmatrix}
	\frac{1_m^T A^{-1} 1_m}{d} & 1 + \frac{\eta^T A^{-1} 1_m}{d}\\\\
	1+ \frac{\eta^T A^{-1} 1_m}{d} & -1 + \frac{\eta^T A^{-1} \eta }{d} 
    \end{bmatrix}
    \eqqcolon
    \begin{bmatrix}
    	r & s \\
    	s & u
    \end{bmatrix}
    \,. 
    \addtocounter{equation}{1}\tag{\theequation}\label{eq:russ}
\end{align*}$$

Assuming $A$ is shown to be invertible, next, from
[31](#fact:invertibility){reference-type="ref+Label"
reference="fact:invertibility"}, we can prove that $M$ is invertible by
showing that the $2\times 2$ matrix $C^{-1} + U^T A^{-1}U$ is
invertible, which is in fact equivalent to $ru - s^2 \neq 0$ from the
above definitions.

[(fill in the proof - should follow from this subsequent meta-lemma
about the scalars )]{style="color: red"}

::: {#lem:hyper-parameter-bounds .lemma}
**Lemma 33**. *We give the following bounds for the scalars defined
above.$$r= (1+o_d(1)) \cdot  \frac{m}{d} \cdot \frac{1}{1-\gamma} \,,$$
$$s = 1+ o_d(1)\,,$$ and $$u = -1 +\gamma+o_d(1) \,.$$ [**(Jeff: the
extra $\gamma$ here is crucial)**]{style="color: blue"}*
:::

::: proof
*Proof Sketch.* Notice they are all random variables with means given
above.

#### Analysis for $r$

Recall that
$r = \frac{1}{d}  \cdot \bm{1}_m^T \cdot A^{-1} \cdot \bm{1}_m$, and
$A^{-1} = \frac{1}{1-\gamma} \sum_{t\geq 0} P_t(A)\,.$ For $t=0$ we have
$$\frac{1}{d} \cdot \bm{1}_m^TP_0(A) \bm{1}_m = \frac{m}{d}\,,$$ and
$$\bm{1}_m^T P_t(A) \bm{1}_m = o_d(1)$$ [(fill in their concentration
here. - would be great to quantify the $o_d(1)$ slack for
example.)]{style="color: red"} Therefore, we have
$$r = \frac{1}{1-\gamma}  \cdot \frac{\bm{1}_m^T A^{-1} \bm{1}_m }{d} = \frac{1}{1-\gamma} \cdot \frac{m}{d}+o_d(1)\,.$$

#### Analysis for $s$

Recall that $s = 1+ \frac{1}{d} \cdot \eta^T A^{-1} \bm{1}_m$, it
suffices for us to bound the second term as $o_d(1)$. Notice for $t=0$,
we have $$\mathbb{E}[\eta^T  \cdot  \bm{1}_m]  = 0$$ [(fill in
concentration here, and that for higher $t$.)]{style="color: red"}

#### Analysis for $u$

Recall that $u = -1 + \frac{1}{d} \eta^T A^{-1}\eta$. [(This is done in
claim 4.2- would be great to move things over and reorganize
)]{style="color: red"} ◻
:::

::: corollary
**Corollary 34** ($M$ is invertible). *W.h.p. $$ru-s^2 \neq 0\,.$$*
:::

Expanding out Woodbury, we have
$$M^{-1} = A^{-1} + \frac{1}{s^2-ru}\cdot A^{-1} \cdot (u\cdot \frac{\bm{1}_m\bm{1}_m^T}{d} -s \frac{\eta\cdot \bm{1}_m^T+ \bm{1}_m^T \cdot \eta }{d}
 + r \cdot \frac{\eta \cdot \eta^T }{d}) \cdot A^{-1}\,. \addtocounter{equation}{1}\tag{\theequation}\label{eq:M-inverse}$$

# Variance of $Q$

## Variance for Base Level $Q_0$

Recall that
$Q_0 \coloneqq C_F \cdot   \sum_{i \in [m] } w_0[i] \cdot  v_i \cdot v_i^T$
where $$w_0 = M^{-1} \cdot \eta_0$$ with
$$\eta_0[i] = \|v_i\|^2 - 1 \quad \forall i\in [m]\,.$$

We define the variance of the matrix $Q$ of dimension $d\times d$ as
$$\mathrm{Var}(Q) \coloneqq \frac{1}{d }\cdot\mathbb{E}\Tr[ QQ^T ]\,.$$

::: {#lem:base-variance .lemma}
**Lemma 35**. *For the base level $Q_0$, we have
$$\frac{1}{d} \cdot  \mathbb{E}[\Tr(Q_0 \cdot Q_0^T)] = C_F^2\,.$$*
:::

For notational convenience, it suffices for us to consider the
unnormalized matrix $Q_0$ of
$$Q \coloneqq \sum_{i \in [m] } w_0[i] \cdot  v_i \cdot v_i^T\,.$$ With
some abuse of notation, call this matrix $Q$ throughout this section,
and moreover, we write $w= w_0$ as well as $\eta= \eta_0$ since the
dependence is clear in this section. It suffices for us to show
$$\frac{1}{d} \cdot  \mathbb{E}\Tr[Q \cdot Q^T] = 1\,.$$

To get started, notice the trace quantity can be rearranged as
$$\begin{align*}
 	\Tr(Q \cdot Q^T) = \sum_{i,j \in [m]} w[i] \cdot w[j] \cdot  \langle v_i, v_j\rangle^2 = w^T M w
 	&= (M^{-1} \eta)^T \cdot M \cdot  (M^{-1}) \eta   \\
 	&= \eta^T \cdot  M^{-1} \cdot  \eta
\end{align*}$$

Therefore, it suffices for us to show
$\mathbb{E}[\eta\cdot M^{-1} \cdot \eta] = 1$.

::: proof
*Proof to [35](#lem:base-variance){reference-type="ref+label"
reference="lem:base-variance"}.* The proof to the lemma then follows
from  [\[eq:M-inverse\]](#eq:M-inverse){reference-type="ref+label"
reference="eq:M-inverse"} and the following claim as we have
$$\begin{align*}
 	\frac{1}{d} \cdot  \mathbb{E}\Tr(Q \cdot Q^T) &  = \frac{1}{d} \cdot  \mathbb{E}[\eta\cdot  M^{-1} \cdot  \eta ] \\&= \gamma + \frac{\gamma^2}{1-\gamma} + o_d(1)\\
 	&= \frac{\gamma}{1-\gamma} + o_d(1)\,.
\end{align*}$$ Finally, the proof follows by plugging in
$\gamma= \frac{2m}{d^2} = \frac{1}{2}$ at the threshold. ◻
:::

::: claim
**Claim 36**.
*$$\frac{1}{d}\cdot  \mathbb{E}[\eta \cdot A^{-1} \eta ]  = \gamma+o_d(1)\,,$$
and analogously for the second term from Woodbury expansion,
$$\frac{1}{d} \cdot  \mathbb{E}\bigg[\eta^T \left( \frac{1}{s^2-ru}\cdot A^{-1} \cdot (u\cdot \frac{J_m}{d} -s \frac{\eta\cdot \bm{1}_m^T+ 1_m^T \cdot \eta }{d}
 + r \cdot \frac{\eta \cdot \eta^T }{d}) \cdot A^{-1}\right) \eta  \bigg ] = \frac{\gamma^2}{1-\gamma}\,.$$*
:::

::: proof
*Proof.* We start with the first equality.

#### Analysis for $A^{-1}$

Recall
from [\[eq:poly-expansion-A\]](#eq:poly-expansion-A){reference-type="ref+label"
reference="eq:poly-expansion-A"} that
$$A^{-1} = \frac{1}{1-\gamma} \sum_{t\geq 0} (-1)^t \cdot \mathfrak q_t(A)  = \frac{1}{1-\gamma} \sum_{t\geq 0} (-1)^t \cdot \left(\mathsf{P}_t(A)+o_d(1) \right)$$
where the second equality ignores $o_d(1)$ error term passing from
$\mathfrak q_t(A)$ to graph matrix of concatenated shapes. For $t=0$,
$$\frac{1}{d}  \mathbb{E}[\eta^T \cdot P_0(A) \cdot \eta]=\frac{1}{d}\cdot  \mathbb{E}[\|\eta\|_2^2 ] = \frac{1}{d}\cdot \frac{2\cdot m\cdot d}{d^2} = \gamma$$
where we use $\mathbb{E}[h_2(x)^2 ] = \frac{2}{d^2}$.

For $t=1$, we have
$$\mathfrak q_1(A) = \mathsf{P}_1(A) = \mathsf{M} _\alpha+ \mathsf{M} _\beta \,.$$
The crucial observation is $\eta^T \mathsf{M} _\alpha\eta = o_d(1)$ (in
fact, mean-$0$) while the second term gives $\gamma$. Formally, we have
$$\begin{align*}
  	 	\frac{1}{d} \cdot  \mathbb{E}[\eta^T \cdot \mathsf{M} _\alpha\cdot  \eta ] = 0
\end{align*}$$ and
$$\frac{1}{d}\cdot \mathbb{E}[\eta^T \cdot \mathsf{M} _\beta \cdot \eta ] =  \frac{1}{d}\cdot  \left(\frac{2}{d^2}\right)^2 \cdot m(m-1) \cdot d = (1+o_d(1) ) \cdot \frac{4m^2}{d^4} =   \gamma^2  +o_d(1)\,.$$
To see this, notice graphically this corresponds to
circle-(square-circle-square)-circle with injectivity enforced within
the $( \cdot )$ piece corresponding to $\mathsf{M} _\beta$. The dominant
term then comes from the collision of all three circle vertices.

Next, we claim that for any $t>1$,
$$\frac{1}{d} \cdot  \mathbb{E}[\eta^T \cdot P_t(M) \cdot \eta ] = o_d(1)\,.$$
Combining the above gives us $$\begin{align*}
  	  	\frac{1}{d}\cdot  \mathbb{E}[\eta^T \cdot A^{-1} \eta ] & = \frac{1}{1-\gamma}   \cdot \left( 
  	  	\frac{1}{d}\mathbb{E}[\eta^T \cdot P_0(A) \cdot \eta ]   +   (-1) \cdot \frac{1}{d}\cdot  \mathbb{E}[\eta^T \cdot P_1(A)\cdot \eta] + \sum_{t>1} \frac{1}{d} \mathbb{E}[\eta^TP_t(A)\eta]
  	  	\right)\\
  	  	&= \frac{1}{1-\gamma} \left(\gamma - \gamma^2+o_d(1)\right) \\
  	  	&= \gamma +o_d(1)\,.
\end{align*}$$ This proves our first term.

#### Analysis for the Woodbury term

For the second term, it is crucial to recall the following parameters
from our previous bound,
namely,$$r= (1+o_d(1)) \cdot  \frac{m}{d} \cdot \frac{1}{1-\gamma} \,,$$
$$s = 1+ o_d(1)\,,$$ and $$u = -1 +\gamma+o_d(1) \,.$$ There are three
terms that we need to bound here, with our focus on
$$\frac{r}{s^2-ru} \cdot A^{-1} \cdot (\frac{\eta\cdot \eta^T}{d}) A^{-1}\,.$$
Notice we have
$$\frac{1}{d}\mathbb{E}[\eta^T ( A^{-1} \cdot (\frac{\eta\cdot \eta^T}{d}) A^{-1}) \eta ] = \left(\frac{1}{d}\mathbb{E}[\eta^T A^{-1} \eta ]   \right)^2+o_d(1) =  \gamma^2 +o_d(1)\,.$$
Moreover, by our previous bounds, we have
$$\frac{r}{s^2-ru} =  \frac{1}{1/r-u} =  (1+o_d(1)) \cdot \frac{1}{1-\gamma}\,.$$

Therefore,
$$\frac{1}{d}\mathbb{E}\left[\eta^T(  \cdot \frac{r}{s^2-ru} \cdot  A^{-1} \cdot (\frac{\eta\cdot \eta^T}{d}) A^{-1} ) \eta   \right]  = \frac{\gamma^2}{1-\gamma} +o_d(1) \,.$$
This would then complete our proof as we then verify the other two terms
are $o_d(1)$.

[**(Jeff: the proof is identical to above.)**]{style="color: blue"} ◻
:::

## Evolution of the Variance of $Q$

To keep track of the variance of $Q$ across each level, we first
identify the evolution process for a fixed shape. Concretely, for a
given shape $\tau$ that that arises from a new term at some $Q_i$, let
$\mathrm{Var}(\tau)$ denote its variance. We keep track of the
correction term and their variance as follows.

1.  For any $i,j\in \mathbb{N}$, any deviation term
    $\tau = \tau_1\circ \dots \circ \tau_{j}$ for the subsequent level
    in $\textsf{New-}\mathcal{P}_j(Q_i)$ is a proper $j$-way
    concatenation of shapes in $Q_i$ (specifically with at least one
    shape in $\mathcal{B}(Q_i)\setminus \mathcal{B}(Q_{i-1})$. For any
    such shape $\tau$, we have
    $$\mathrm{Var}(\tau) = \prod_{t=1}^j \mathrm{Var}(\tau_t) \addtocounter{equation}{1}\tag{\theequation}\label{eq:var-to-subshapes}    \,,$$
    and their coefficient in $Q$, specifically in $Q_{i+1}$, is given by
    $$c_\tau = b_j \cdot \prod_{t=1}^j c_{\tau_t}   \,.$$

2.  Via [37](#lem:deviation-variance){reference-type="ref+label"
    reference="lem:deviation-variance"}, $\tau$ incurs a deviation term
    w.r.t. the affine constraints with variance
    $$\mathrm{Var}(\eta_\tau) = \frac{1}{d}\mathbb{E}\|\eta_\tau\|_2^2] = \gamma\cdot \mathrm{Var}(\tau)  \,.$$

3.  At the next level, we add a correction term in $Q$ to correct for
    the deviation term incurred by $\tau$, and the particular correction
    term has variance
    $$\mathrm{Var}(\mathsf{correct}(\tau) ) = \frac{1}{d}\mathbb{E}[\eta_\tau^T M^{-1}\cdot \eta_\tau] = \frac{1}{1-\gamma} \mathrm{Var}(\eta_\tau)\,.$$

4.  Combining the above, for each shape $\tau$ with variance
    $\mathrm{Var}(\tau)$, it induces a correction
    $\mathsf{correct}(\tau)$ to be added to $Q$ at the subsequent level
    with variance
    $$\mathrm{Var}(\mathsf{correct}(\tau) ) = \frac{\gamma}{1-\gamma} \cdot \mathrm{Var}(\tau) \addtocounter{equation}{1}\tag{\theequation}\label{eq:variance-corr-to-dev} \,.$$

With the above primitives for a fixed shape $\tau$, we are ready to
bound the variance of $Q$ across each iteration level. Define
$$S_i \coloneqq \sum_{\tau \in Q_i} c_\tau^2 \cdot  \mathrm{Var}(\tau)\,,$$
observe that for all $i \in \mathbb{N} \cup \{0\}$, $$\begin{align*}
S_{i+1} - S_i &= \sum_{\tau\in \mathcal{Q}_{i+1}\setminus \mathcal{Q}_{i}} c_\tau^2  \cdot \mathrm{Var}(\tau) \tag{definition of \(S_i\)} \\&= 
 \sum_{j = 2}^{\infty}{b_j^2\sum_{\beta = \tau_1 \circ \cdots \circ \tau_j \in \textsf{New-}P_j(Q_i)}}  c_\beta^2  \cdot \mathrm{Var}(\mathsf{correct}(\beta)) \tag{definition of correction term} \\ 
 &=  \sum_{j = 2}^{\infty}{b_j^2\sum_{\beta = \tau_1 \circ \cdots \circ \tau_j \in \textsf{New-}P_j(Q_i)}}  c_\beta^2   \cdot \frac{\gamma}{1-\gamma} \cdot \mathrm{Var}(\beta)  \tag{\cref{eq:variance-corr-to-dev}}\\ 
&=\frac{\gamma}{1-\gamma} \cdot  \sum_{j = 2}^{\infty}{b_j^2\sum_{\beta = \tau_1 \circ \cdots \circ \tau_j \in \textsf{New-}P_j(Q_i)} \prod_{t=1}^j c_{\tau_t}^2} \cdot \mathrm{Var}(\tau_t) \tag{\cref{eq:var-to-subshapes} }\\
&= \frac{\gamma}{1-\gamma} \cdot  \sum_{j = 2}^{\infty}{b_j^2(S_i^j - S_{i-1}^j)}
\end{align*}$$ where we take $S_0 = C_F^2$ and $S_{-1} = 0$. In the last
line, we used that all $j$-fold concatenations from $\mathcal B(Q_i)$
contribute $S_i^j$, while those using only shapes from
$\mathcal B(Q_{i-1})$ contribute $S_{i-1}^j$. Their difference is
therefore exactly the contribution from
$\textsf{New-}\mathcal P_j(Q_i)$.

Summing this expression from $i = 0$ to $k$ gives that
$$S_{k+1} = S_0 +\frac{\gamma}{1-\gamma}  \sum_{j=2}^{\infty}{{b_j^2} \cdot S_k^j} \,.$$
Letting $S_{\infty} = \lim_{k \to \infty}{S_k}$ (assuming this limit
exists), and plugging in the $\gamma= \frac{1}{2}$ at the interested
threshold, we have that
$S_{\infty} = C_F^2 + \sum_{j=2}^{\infty}{{b_j^2}S_{\infty}^j}$. Since
$\sum_{j=2}^{\infty}{b_j^2} = 1 - C_F^2$, $S_{\infty} = 1$ is a solution
of this equation.

#### Evolution for a Given Shape

In this section, we prove the deferred lemmas concerning the evolution
of variance for a fixed shape $\tau$.

::: {#lem:deviation-variance .lemma}
**Lemma 37** (Deviation Variance from a Given Shape in $Q$). *For a
given term $\tau$ in $F(Q)$ with variance
$\mathrm{Var}(\tau) =  \frac{1}{d} \mathbb{E}\Tr[\mathsf{M} _\tau \cdot \mathsf{M} _\tau^T]$,
it incurs a deviation term $\eta_\tau$ such that
$$\mathrm{Var}(\eta_\tau) \coloneqq	 \frac{1}{d}  \cdot \mathbb{E}[\|\eta_\tau  \|_2^2 ] = \gamma\cdot  \mathrm{Var}(\tau)\,.$$*
:::

::: proof
*Proof.* It is best viewed in graph matrix language. Observe that
$\eta_\tau$ is equivalent to the vector of square vertex with two $h_1$
edges connected to the two circle boundary vertices of $\tau$.

Fix $i$. Expanding the square gives two copies of the same attached
shape:
$$\left(v_i^\top \mathsf{M} _\tau v_i\right)^2 = \sum_{a,b,c,d\in[d]} \mathsf{M} _\tau[a,b]\mathsf{M} _\tau[c,d]\, v_i[a]v_i[b]v_i[c]v_i[d].$$
Here $a,b$ are the two circle boundary labels in the first copy of
$\tau$, while $c,d$ are the two circle boundary labels in the second
copy. By the factor assignment scheme, the dominant term comes from
$(a,b)$, and $(c,d)$ match as pairs, and there are two ways by matching
$a$ with $c$ or $a$ with $d$. Equivalently, this shows we pick up an
extra coefficient of $2$ if we represent the shape by injective map.

Next, we observe that the remaining factors are exactly captured by the
calculations for $\mathrm{Var}(\tau)$, except $\mathrm{Var}(\tau)$
carries an extra factor of $d$ for one of the circle vertices.
Therefore, for each $i$, combining with the extra $\frac{1}{d}$ scaling
from $\mathrm{Var}(\tau)$, we have
$$\mathbb{E}[\eta_\tau[i]^2 ] =\frac{4}{d^2} \cdot \binom{d}{2} \cdot \frac{1}{d^2} \mathbb{E}[\Tr(\mathsf{M} _\tau \cdot \mathsf{M} _\tau^T)] = \frac{2}{d^2} \mathbb{E}[\Tr(\mathsf{M} _\tau \cdot \mathsf{M} _\tau^T)]  \,.$$
Therefore, once summing over choices of $i\in [m]$, we have
$$\frac{1}{d}\mathbb{E}[\|\eta\|_2^2] =  \frac{1}{d} \cdot \frac{2m}{d^2} \cdot  \mathbb{E}[\Tr(\mathsf{M} _\tau \cdot \mathsf{M} _\tau^T)] = \gamma\cdot \mathrm{Var}(\tau)\,,$$
where we recall that $\gamma = 2m/d^2$. ◻
:::

::: {#lem:correction-var .lemma}
**Lemma 38** (Correction Variance for Deviation Shape). *For any
deviation vector $\eta_\tau$ for any non-trivial shape $\tau$ s.t.
$\eta_\tau \neq \eta_0$ we have
$$\mathbb{E}[\eta_\tau ^T M^{-1} \eta_\tau ] =  \frac{1}{1-\gamma}  \cdot   \mathbb{E}[\|\eta\|_2^2]$$
In other words, defining
$\mathrm{Var}(\mathsf{correct}(\tau)) \coloneqq \frac{1}{d}\mathbb{E}[\eta_\tau^T M^{-1}\eta_\tau ]$,
we have
$$\mathrm{Var}(\tau) = \frac{1}{1-\gamma} \mathrm{Var}(\eta_\tau)\,.$$*
:::

::: proof
*Proof.* We prove this rigorously via moment calculation, while noting
that heuristically this verifies if we treat $\eta$ as an independent
random vector and $M$ an MP matrix with parameter $\gamma$.

The dominant term comes from the identity term of
$\frac{1}{1-\gamma} A^{-1}$. [(fill in the deviation
terms)]{style="color: red"} ◻
:::

# Analysis of Inner Matrix $Q$

## Graph Matrix Decomposition

#### Recap: Decomposition at the Base Level

We start by recapping the decomposition into graph matrix as presented
in the previous work that exploits graph matrix decomposition
[@PTVW22; @HKPX23]. At large, we follow most closely with the notation
in [@HKPX23], while we will also emphasize on the distinction from the
prior work that exhibits in the decomposition.

First, the equivalence between the Chebyshev expansion of $A^{-1}$ and
the graph-matrix expansion in terms of concatenated shapes in
$\mathcal{P}_t(A)$ already gives a convenient diagrammatic
representation of $A^{-1}$. We then combine this representation with the
base component of $Q$. In particular, the off-diagonal part of the
matrix $\sum_{i=1}^m v_i v_i^\top$ is represented by the shape shown in
[1](#fig:R-base){reference-type="ref+Label" reference="fig:R-base"};
this shape serves as the base gadget for the other matrices appearing in
[\[eq:R-terms\]](#eq:R-terms){reference-type="ref+Label"
reference="eq:R-terms"}. Each matrix in $Q_0$ can be represented by
attaching "gadgets" ([2](#fig:gadgets){reference-type="ref+Label"
reference="fig:gadgets"}) to the square vertex in the middle. For the
case of $Q_0$, since
$\eta_0[j] = \|v_j\|_2^2-1 = \sum_{a=1}^d h_2(v_j[a])$ for $j\in [m]$
(see [\[eq:eta-vector\]](#eq:eta-vector){reference-type="ref+Label"
reference="eq:eta-vector"}), each shape has an extra $h_2$ attached at
the end. [3](#fig:R-A){reference-type="ref+Label" reference="fig:R-A"}
shows an example of such a shape.

<figure id="fig:examples" data-latex-placement="ht">
<figure id="fig:R-base">
<embed src="./diagrams/path.pdf" />
<figcaption>Off-diagonal part of <span class="math inline">$\sum_{i=1}^m
v_i v_i^T$</span>.</figcaption>
</figure>
<figure id="fig:gadgets">
<embed src="./diagrams/gadgets.pdf" style="width:94.0%" />
<figcaption>Left: <span
class="math inline"><em>M</em><sub><em>α</em></sub></span> gadget.
Middle: <span class="math inline"><em>M</em><sub><em>β</em></sub></span>
gadget. Right: final <span
class="math inline"><em>h</em><sub>2</sub></span> gadget.</figcaption>
</figure>
<figure id="fig:R-A">
<embed src="./diagrams/dangling.pdf" style="width:94.0%" />
<figcaption>Off-diagonal part of <span class="math inline">$\sum_{i=1}^m
(M_\alpha M_\beta \eta)[i] \cdot v_i v_i^T$</span>.</figcaption>
</figure>
<figcaption>Examples of graph matrices in the decomposition of <span
class="math inline"><em>Q</em></span>. Recall that square vertices take
labels in <span class="math inline">[<em>m</em>]</span> and circle
vertices take labels in <span class="math inline">[<em>d</em>]</span>.
Unlabeled edges have Hermite index <span
class="math inline">1</span>.</figcaption>
</figure>

In the following, we formally define such shapes which we call
*dangling* shapes.

::: definition
**Definition 39** (Gadgets). *We call each shape in
$\{M_\alpha, M_\beta, M_D, \frac{1}{d}I_m\}$ a *gadget* in the dangling
shape.*
:::

The focus of [@HKPX23] boils down to studying the following collection
of shapes - called dangling shapes. In our terms, These are the matrices
in the decomposition of the base matrix $Q_0$ into diagonal and
off-diagonal terms:

1.  For the off-diagonal terms, we start with a path from $U$ to $V$
    (each containing a circle vertex receiving labels in $[d]$) passing
    through a middle square vertex that receives a label in $[m]$.

2.  For diagonal terms, we have a double edge (that shall be
    distinguished from an $h_2$ edge as the double edge here stands for
    $v_i[a]^2$) connected to a middle square vertex that receives a
    label in $[m]$.

For each term, we specify a length-$k\geq 0$ dangling path that starts
from the middle square vertex such that

- for any $k>0$, each step comes from one of the following gadgets in
  $\{ M_\alpha, M_\beta, M_D, \frac{1}{d}I_m\}$;

- The dangling path is a (possibly improper) concatenation of shapes
  along the path.

For matrices with an additional $\eta$ factor, we attach an $h_2$ gadget
([2](#fig:gadgets){reference-type="ref+Label" reference="fig:gadgets"})
to the end of the dangling path [(add an example
pointer)]{style="color: red"} . We call this the "final $h_2$ gadget".
In the prior analyses of [@PTVW22; @HKPX23], the expansion of $A^{-1}$
proceeds through powers of $A-I$. As a result, the dangling path
representing $A^{-1}$ may contain many potential collisions among the
gadgets appearing along the path. In our setting, this difficulty is
largely avoided: after expanding $A^{-1}$ in the MP polynomial basis,
the dangling path is represented by a proper concatenation of shapes.
Crucially, the backtracking intersection terms are cancelled out and the
remaining intersection terms are separated out and absorbed into the
error terms controlled by the equivalence lemma.

#### Dangling Path Once Again: Decomposition for Iterative Constructions

We now turn to the matrices that arise from the correction terms in the
iterative construction. For concreteness, we describe the first
iteration; the same decomposition applies to later iterations
essentially verbatim.

The correction matrix has the form $\sum_{t\in[m]} w_t\, v_t v_t^\top,$
where $w=M^{-1}\eta.$ Here $\eta\in\mathbb R^m$ is the vector of
constraint violations generated by the newly introduced terms in the
spectral expansion of $Q$. More precisely, for each $i\in[m]$, $$\eta[i]
    =
    v_i^\top
    \left(
        \sum_{j\ge2}
        \sum_{\tau\in \textsf{New-}\mathcal{P}_j(Q)}
            c(\tau)\,\mathsf{M} _\tau
    \right)
    v_i .$$ Thus the correction matrix is obtained by applying $M^{-1}$
to the residual vector $\eta$, and then lifting the resulting
coefficients back to matrix space via the map
$w\mapsto \sum_t w_t v_t v_t^\top$.

On the one hand, the factor $v_t v_t^\top$ gives the familiar base
component, while the coefficient $(M^{-1}\eta)_t$ contributes once again
a dangling path attached at the square vertex $t$. Expanding $M^{-1}$
through the MP-polynomial expansion of $A^{-1}$ and the rank-two
Woodbury correction therefore yields a decomposition into base gadgets
with dangling concatenated paths, together with the error terms from the
orthogonal polynomials and graph matrix equivalence.

On the other hand, the terminal attachment is no longer necessarily the
plain $h_2$-attachment that appears in the base case of $Q_0$. Instead,
the terminal square vertex may be attached to a newly generated shape
$\tau \in \textsf{New-}\mathcal P_j(Q)$, with the two endpoints of
$\tau$ connected to the same square vertex.

::: definition
**Definition 40** (Recursive Terminal Attachment). *Let $s$ be a square
vertex. A recursive terminal attachment at $s$ is generated by the
following rules.*

1.  ***Base case: $h_2$-attachment.** The attachment may be a single
    $h_2$-edge from $s$ to a circle vertex $a$:
    $$s \xrightarrow{h_2} a .$$*

2.  ***Concatenated-path attachment.** For any $t \ge 1$, let
    $\tau_1,\ldots,\tau_t$ be backbone-dangling shapes with compatible
    circle boundaries, and let
    $$\mathcal{R}=\tau_t \circ \tau_{t-1}\circ \cdots \circ \tau_1$$
    denote their proper concatenation. If $U_\mathcal{R}$ and $V_calR$
    are the left and right circle boundary vertices of $\mathcal{R}$,
    then $\mathcal{R}$ may be attached to $s$ by adding two $h_1$-edges
    connecting $s$ to $U_\mathcal{R}$ and $V_\mathcal{R}$. That is, we
    add
    $$U_\mathcal{R}\xrightarrow{h_1} s \xrightarrow{h_1} V_\mathcal{R}.$$
    When $U_\mathcal{R}=V_\mathcal{R}$, we use the diagonal convention
    and attach $s$ to this single circle vertex by two parallel
    $h_1$-edges.*
:::

We now single out the off-diagonal shapes appearing in $Q$, since these
are the main objects of our analysis. The diagonal terms will be treated
separately as small-norm error terms and bounded at the end.

::: {#def:backbone-dangling-shape .definition}
**Definition 41** (Backbone-Dangling Shape). *A shape is called a
backbone-dangling shape if it satisfies the following properties.*

1.  *It contains an off-diagonal backbone path from a circle vertex
    $U_\tau$ to another circle vertex $V_\tau$, passing through a square
    vertex via two $h_1$-edges:
    $$U_\tau \xrightarrow{h_1} s \xrightarrow{h_1} V_\tau .$$*

2.  *Attached to this square vertex $s$ is a dangling path arising from
    the $A^{-1}$-expansion.*

3.  *At the end of the dangling path, the terminal square vertex is
    equipped with a recursive terminal attachment in the sense of the
    preceding definition.*
:::

## Chebyshev Polynomial and Concatenation of Backbone Dangling Shaepes

#### Key Ingredient for Cancellation

The overall structure is identical to analysis of orthogonal polynomial
approximation for $A$, except now we use the basis w.r.t. the
semicircular distribution with variance-$1$ and the recurrence now
follows by Chebyshev polynomial of the second kind. [**(Jeff: i think we
can also rescale the polynomial basis\...but it might be simpler still
to fix the basis and rescale the matrix we have)**]{style="color: blue"}

The main idea is the following cancellation lemma that shows $M^2$ is
either proper concatenation or the identity matrix which shall be
cancelled out by the Chebyshev recurrence relation.

::: lemma
**Lemma 42**.
*$$M^2 = \sum_{\tau \in \mathcal{P}_2(M) } c_\tau \cdot \mathsf{M} _\tau + I_d + o_n(1)\,,$$
provided $$\mathrm{Var}(M) = 1\,.$$*
:::

To shed light upon the above the lemma, it is crucial for us to
highlight a phenomena unique to the cancellation for $Q$ that is rather
distinctive from that of the prior analysis for Machenko-Pastur
distribution. Recall that in prior analysis, the cancellation is made
possible by backtracking intersection, in particular, this happens for
any two consecutive steps with the exact edge-set as shown in
[14](#prop:diamond-cancellation){reference-type="ref+label"
reference="prop:diamond-cancellation"} and analogously in
[13](#prop:half-diamond-cancellation){reference-type="ref+label"
reference="prop:half-diamond-cancellation"}. At large, these two
criterions may be viewed as combinatorial interpretations of the
dominant terms at a length-$2$ walk (eg. $\Tr(AA^\top )$ for diamond
cancellation). That said, the corresponding adaptation to the analysis
of $Q$, and concretely, the dominant terms in $\Tr(QQ^\top )$ requires
some minor adjustment.

The reason for the adjustment is that each summand in $Q$, unlike those
in $A$, is not necessarily a product of mean-$0$ random variables, and
hence the dominant term for $2$-step may contain a mix of backtracking
terms, as well as fresh random variables (that are not mean-$0$).
Combinatorially, we appeal to the following characterization, which we
call *generalized backtracking terms*.

#### Generalized Backtracking Terms from Shape Preprocessing

To start with, we adopt the following preprocessing operation to
identify the component of each shape in $Q$ that requires backtracking
(revisiting) in the dominant term. Coincidentally, we peel off the
component that does not require revisiting,

Recall in each backbone-dangling shape, each $A^{-1}$-path is locally
injective: it is represented as a proper concatenation of $\alpha$- and
$\beta$-gadgets. The final $h_2$-attachment, however, is not necessarily
injective. To remove this discrepancy, we preprocess each shape by
eliminating the intersection created by the final $h_2$-attachment at
the end of each $A^{-1}$-path.

::: definition
**Definition 43** ($h_2$-Terminal Intersection). *Consider an
$A^{-1}$-path whose terminal gadget is an $M_\beta$-gadget incident to a
square vertex $s$, where the path is oriented according to the natural
direction of the $A^{-1}$-attachment. Suppose an $h_2$-attachment is
added at the terminal square vertex $s$. We say that this attachment
creates an *$h_2$-terminal intersection* if the circle vertex of the
attached $h_2$-edge is identified with the circle vertex of the terminal
$M_\beta$-gadget.*
:::

With the notion of an $h_2$-terminal intersection in place, we now
define an operation that peels off the final square vertex from the
intersected circle vertex.

::: definition
**Definition 44** (Peeling off an $h_2$-Terminal Intersection).
*Consider an $A^{-1}$-path whose terminal gadget is an $M_\beta$-gadget
incident to a square vertex $s$. Suppose that the final $h_2$-attachment
at $s$ creates an $h_2$-terminal intersection. We define the *reduced*
shape to be the shape obtained by removing the terminal square vertex
$s$, together with the two $h_2$-edges incident to $s$ and the
intersected circle vertex. All other vertices, edges, and boundary
labels are left unchanged.*
:::

::: remark
**Remark 45**. *For a given shape with multiple terminal intersection,
the reduced shape has all the terminal intersections removed.*
:::

::: {#clm:shape-reduction-coef .claim}
**Claim 46** (Shape Reduction Preserves Coefficient). *For a
backbone-dangling shape $\tau$ with coefficient $c_\tau$ in the
iterative construction $Q$, let its reduced shape be $\tau'$ with
coefficient $c_\tau'$ in $Q$, they have the same coefficient
$$c_\tau = c_{\tau'}
\,.$$*
:::

::: proof
*Proof.* The coefficient is oblivious of the specific gadgets used in
any $A^{-1}$ path, and the peeling off operation is equivalent to
removing a $\beta$ gadget at the end of any dangling $A^{-1}$ path. ◻
:::

::: {#clm: shape-reduction-conn .claim}
**Claim 47** (Shape Reduction Preserves Connectivity). *Let $\tau$ be a
backbone-dangling shape, its reduced shape $\tau'$ is also a single
connected component.*
:::

::: proof
*Proof.* The proof is identical as above in noticing the removal process
only removes the square vertex. ◻
:::

From the peeling-off operation, we define the key ingredient for
backtracking cancellation for the analysis of $Q$ as follows.

::: definition
**Definition 48** (Generalized Backtracking Cancellation). *Consider two
block-steps $\tau_F$ and $\tau_R$ of the underlying backbone-dangling
shape $\tau$, and let $\tau_{\text{reduced}}$ be the reduced shape of
$\tau$. We say they form a backtracking cancellation if*

1.  *Any vertex in $V(\tau_{\text{reduced}})\setminus V(\tau)$ appears
    for the first time in $\tau_F$ and $\tau_R$. In other words, these
    are the vertices that are intended to receive fresh appearance at
    each dominant step;*

2.  *The remaining edges in $E(\tau)$ match as an edge-set in $\tau_F$
    and $\tau_R$.*
:::

::: proposition
**Proposition 49** (Cancellation via Generalized Backtracking).
*$$\sum_{\tau \in Q}  c_{\tau}^2 \cdot  \mathsf{M} _{\mathsf{BacktrackingInt}(\tau) }   = \mathrm{Var}(Q) \cdot I_d+ o_n(1) \,.$$*
:::

::: proof
*Proof.* [(to fill in: give an indirect analsysis and show any term not
captured by above is small in spec norm )]{style="color: red"} ◻
:::

## Formal Analysis for Chebyshev Polynomials of $Q$

We now give a formal analysis for the error terms that arise when we
switch from Chebyshev polynomials of $Q$ to graph matrix of concatenated
shapes in $Q$.

::: {#def:SC-LCP .definition}
**Definition 50** (Local-Collision Pieces for Chebyshev Polynomials
(SC-LCP)). *Fix a concatenation record
$$\tau_t\cdot \tau_{t-1}\cdot \dots \cdot \tau_1,
%    \qquad \tau_i\in\{\alpha,\beta\}.$$ A consecutive sub-record
$$\Theta
    =
    \tau_b\cdot \tau_{b-1}\cdot \dots \cdot \tau_a$$ is called a
*local-collision piece* for Chebyshev polynomials if it is MP-LCP 
[21](#def:local-collision-pieces){reference-type="ref+label"
reference="def:local-collision-pieces"} except that each constituent
shape can be any backbone dangling shape in
 [41](#def:backbone-dangling-shape){reference-type="ref+label"
reference="def:backbone-dangling-shape"}.*
:::

It should be pointed out that is the precise translation of
[21](#def:local-collision-pieces){reference-type="ref+label"
reference="def:local-collision-pieces"} for MP-polynomials to the
setting of our $Q$ matrix.

::: {#prop:chebyshev-error-term .proposition}
**Proposition 51** (Structural Property for Error Terms (Chebyshev)).
*\[Analog of
[24](#prop:error-term-A-equivalence){reference-type="ref+label"
reference="prop:error-term-A-equivalence"}\] For $M$ a linear
combination of backbone dangling shapes with variance
$\mathrm{Var}(M)=1$, after applying the backtracking cancellations
coming from the Chebyshev recurrence, every summand appearing in
$P_t(M)$ has an underlying concatenation record of the form
$$\tau_t\cdot \tau_{t-1}\cdot \dots \cdot \tau_2\cdot \tau_1,
%    \qquad \tau_i\in\{\alpha,\beta\}.$$ such that each $\tau_i$ is a
backbone dangling shape in $M$.*

*The summands whose records are proper concatenations are exactly the
desired terms in $\mathsf{P}_t(M)$. Every remaining summand, i.e. every
error term, admits an LCP-decomposition.*
:::

::: proof
*Proof.* The proof is identical to that in
[24](#prop:error-term-A-equivalence){reference-type="ref+label"
reference="prop:error-term-A-equivalence"} except we only need to
consider the full backtracking intersection of the reduced shapes. [(a
full spelled-out verification is likely needed)]{style="color: red"} ◻
:::

::: lemma
**Lemma 52**. *For a locally-collision-piece
$\tau = \tau_1\circ \tau_2 \circ \dots \circ \tau_{t-1}\cdot \tau_{t}$
of length-$t$, we have the following block-value bound
$$B_q(\tau) \leq \prod_{i=1}^{t-1} \sqrt{\mathrm{Var}(\tau_i)} \cdot \frac{\operatorname{poly}(q)}{\sqrt{d}}$$*
:::

We follow the previous analysis, and note that an LCP $\tau$ is composed
of proper concatenations until the last block, and the block-value
restricted to the anchor block $\tau_1\circ\dots \circ \tau_{t-1}$ as
$$B_q(\text{Non-Terminal} ) \leq  \prod_{i=1}^{t-1} \sqrt{\mathrm{Var}(\tau_i)} \,.$$

Finally, it suffices to bound the value of the final block where we have
non-trivial non-backtracking cancellation.

::: {#lem:block-val-gap-Q .lemma}
**Lemma 53** (Block-Value Bound for Terminal Block). *For the terminal
block $\tau_t$, We
have$$B_q(\tau_t) \leq  \frac{\operatorname{poly}(q)}{\sqrt{d}}\,.$$*
:::

Our main idea is to show that terminal-block step comes with non-trivial
collision that is additionally not backtracking, that forces some extra
vertex to make a middle appearance, effectively producing a gap in the
block-value captured by the factor of
$\frac{\operatorname{poly}(q)}{\sqrt{d}}$.

::: {#def:vtx-wt .definition}
**Definition 54** (Vertex Weight). *We assign each circle vertex a
weight of $1$ and a square vertex of weight $2$. For a set of vertices
$S$, we define its weight as the sum of its vertex weights.*

*Additionally, as an edge-case, we assign a circle vertex in
$\beta$-gadget a weight of $2$ as opposed to $1$.*
:::

::: {#clm: structural-clm .claim}
**Claim 55** (Structural Property of Backbone Dangling Shapes). *For any
reduced backbone dangling shape, and any $2$ edge-coloring, there is a
weight $\geq 2$ separator where a separator is defined as the set of
vertices incident to edges of both colors. Moreover, in the case the
separator contains $2$ circle vertices, it does not contain circle
vertex of any final $h_2$ attachment.*
:::

::: proof
*Proof.* Since the reduced shape $\tau$ is a single connected component
and not all edges have the same color, there exists at least one vertex
incident to both edges. Moreover, consider the case that this is a
circle vertex, as otherwise we have found a weight-$2$ separator.

Next, we observe that any such vertex cannot be a boundary vertex in
$U_\tau$ or $V_\tau$, nor a circle vertex in any final attachment gadget
as well, as any such vertex is also degree-$1$ (crucially we view $h_2$
edge as a single edge in $\tau$). Therefore, we may start with the
circle vertex promised, let it be $c$, and observe that it must be part
of some $\alpha$ and $\beta$ gadget.

Suppose it is part of a $\beta$ gadget, then we are again done as this
is a single circle vertex that has weight $2$ by our rule
in [54](#def:vtx-wt){reference-type="ref+label" reference="def:vtx-wt"}.
On the other hand, it is part of an $\alpha$-gadget, and it is
straightforward to observe that there must be another vertex (possibly
square) that is incident to edges of both color. To see this, note that
we have two edge-disjoint paths at $c$ (i.e. a cycle) and the edges
incident to $c$ are additionally of different colors. ◻
:::

We now complete the proof to the block-value bound for terminal gadget
in an LCP for $Q$.

::: proof
*Proof to [53](#lem:block-val-gap-Q){reference-type="ref+label"
reference="lem:block-val-gap-Q"}.* We apply a two-step argument:

1.  A gap for the fresh component among the square vertices that get
    peeled off is straightforward;

2.  Apply the structure lemma to identify a gap in the reduced shape,
    i.e., the component that requires backtracking;

3.  Any shape that we consider here falls into at least one category of
    the above by definition, and this guarantees a slack for any error
    term considered.

We focus on the second condition where we want to identify a gap from
the reduced shape provided the final gadget $\tau_t$ does not form a
backtracking intersection. Without loss of generality, we assume each
vertex in the fresh component is \"new\" and hence condition-$1$ does
not apply. Suppose there is some vertex collision in the reduced shape
(otherwise we are in the second case), let $\tau_i$ be the reduced shape
of some blcok-step that shares edges with $E(\tau_t)$, if any.

**Case 1: $\tau_i$ is not well-defined.** In this case, the final gadget
does not share any edge with prior gadgets. Any collision vertex is then
a slack vertex in our block-value bound.

From this point on, assume there is some $\tau_i$ that satisfies the
above properties. Notice we cannot have $E(\tau_i)= E(\tau_t)$ as a
proper concatenation in the $t-1$ gadgets imply $i=t-1$ and $\tau_t$
would then form a backtracking intersection. Thus, we either have edges
in $E(\tau_i)\setminus E(\tau_t)$ or in $E(\tau_t)\setminus E(\tau_i)$.
We now discuss by cases.

**Case 2:$E(\tau_i)\setminus E(\tau_t) \neq \emptyset$** In this case,
not all edges in $E(\tau_i)$ are closed in $\tau_t$. Apply
[55](#clm: structural-clm){reference-type="ref+label"
reference="clm: structural-clm"} to $\tau_i$ by coloring edges
$E(\tau_t)$ red and edges in $E(\tau_i)\setminus E(\tau_t)$ blue. The
vertices given by [55](#clm: structural-clm){reference-type="ref+label"
reference="clm: structural-clm"} make middle appearance in $\tau_t$ and
give extra slack as their weight is at least $2$.

**Case 3: $E(\tau_t)\setminus E(\tau_i) \neq \emptyset$.** Similarly to
the above, except we apply
[55](#clm: structural-clm){reference-type="ref+label"
reference="clm: structural-clm"} to $\tau_t$ by coloring edges
$E(\tau_i)$ red and edges in $E(\tau_t)\setminus E(\tau_i)$ blue. The
vertices given by [55](#clm: structural-clm){reference-type="ref+label"
reference="clm: structural-clm"} make middle appearance in $\tau_t$ and
give extra slack as their weight is at least $2$. ◻
:::

## Norm Bound for $Q$

::: {#thm:Q-norm .theorem}
**Theorem 56** (Spectral Radius for Linear Combination of
Backbone-Dangling Shapes). *For a symmetric linear combination of
backbone-dangling shapes $M$ with ground-set $\mathcal{B}(M)$ s.t.
$$M = \sum_{\tau \in\mathcal{B}(M)} c_\tau \cdot \mathsf{M} _{\tau}\,,$$
we have $$\|M \|_{sp} \leq (2+o_n(1))  ,$$ provided $\mathrm{Var}(M)=1$
where we define
$$\mathrm{Var}(M) \coloneqq \sum_{\tau\in\mathcal{B}(M)} c_\tau^2 \cdot \mathrm{Var}(\tau)\,.$$*
:::

#### Alternative Analysis from Recurrence Relation

We give proof for norm bound of $M$ a linear combination of backbone
correction shapes with variance-$1$ via the Chebyshev polynomials of the
second kind. This should be contrasted with the other approach of trying
to apply trace moment method directly. In particular, our proof largely
mirrors that of $A^{-1}$ presented in the earlier section as well, in
particular

1.  We express $M^{2q}$ as a polynomial in the Chebyshev basis, i.e., we
    find coefficients $c_0, c_1,\ldots, c_{2q}$ to write
    $$M^{2q} = \sum_{t=0}^{2q} c_t  P_t(M)  =  \sum_{t=0}^{2q} c_t\cdot \left(  \mathsf{P}_t(M)+ \text{Error Term}\right)$$
    where it should be emphasized that as we work with Chebyshev
    polynomials of the second kind, we consider
    $\{P_t\}_t = \{P_t^{sc} \}_t$ as
    in [2](#def:F-function){reference-type="ref+label"
    reference="def:F-function"}.

2.  We use our previous result to show that $\text{Error Term}$ has
    $o_d(1)$ norm: in particular, this is done via decomposition of the
    error term into concatenations of local-collision-pieces (LCP), and
    apply moment bound on any LCP. [**(Jeff: any matrix norm bounds for
    graph matrix can be used here)**]{style="color: blue"}

3.  Putting aside the error term, since $\mathsf{P}_t$ is trace-less
    unless $t=0$, the dominant term comes from $c_0$, which is in turn
    given by Catalan$(2q)$ [**(Jeff: maybe q-th. check
    notation)**]{style="color: blue"}.

We now carry out the above strategy and complete the proof to norm bound
of $Q$.

::: proof
*Proof to [56](#thm:Q-norm){reference-type="ref+label"
reference="thm:Q-norm"}.* Apply the matrix equality via the recurrence
relation, we have
$$M^{2q} = \sum_{t=0}^{2q} c_t  P_t(M)  =  \sum_{t=0}^{2q} c_t\cdot \left(  \mathsf{P}_t(M)+ \text{Error Term}\right)\,.$$
On the one hand, $P_0(M)=I$, and thus we have
$$\mathbb{E}\Tr c_t \cdot  P_0(M) = C_q \cdot d$$ where we use
$c_0 = C_q$.

On the other hand, $P_t$ is traceless for $t>0$, it suffices for us to
focus on the error terms. With high probability, we have
$$Err(t) \leq \operatorname{poly}(t) \cdot  \sqrt{\mathrm{Var}(Q)}^{t-1} \cdot \frac{1}{\sqrt{d}} \leq \frac{t}{\sqrt{d}}\,.$$
Summing across all $t$ gives us
$$\mathbb{E}[\Tr(M^{2q})] \leq d\cdot C_q  \cdot \operatorname{poly}(q) \,.$$
Taking the $1/2q$-th root then gives the desired. ◻
:::

# Formal Analysis: Inner and Outer Truncation

[**(Jeff: here's an argument that shows we can get an $\delta$-P.D.
matrix by taking the threshold at $(\frac{1}{4}-O(\delta)) \cdot d^2$.
We can then take $\delta=o_d(1)$. )**]{style="color: blue"} Consider the
following positive function $\widetilde{F}_\delta$ defined as
$$\widetilde{F}_\delta(x) \coloneqq  \max(2x, \delta)$$

Moreover, we consider the rescaled version $F_\delta$ such that $P_1(x)$
has coefficient $1$ in the Chebyshev polynomial expansion for
$F_\delta$. Concretely, we take
$$\widetilde{F}_\delta(x) = \widetilde{C}_F + \widetilde{a}_1 x + \sum_{t>1} \widetilde{a}_i \cdot P_t(x)$$
and obtain the rescaled version
$$F_{\delta} (x) = C_\delta + x + \sum_{t>1} b^{(\delta)}_t \cdot P_t(x)\,,$$
where we take
$C_\delta \coloneqq \frac{\widetilde{C}_F}{\widetilde{a}_1}, b^{(\delta)}_t\coloneqq  \frac{\widetilde{a}_t}{\widetilde{a}_1}\,.$

Recall the variance calculation for ideal $F$ is
$$S_{k+1} = S_0 +\frac{\gamma}{1-\gamma}  \sum_{j=2}^{\infty}{{b_j^2} \cdot S_k^j} \,,$$
and we use $S_0 = \frac{\gamma}{1-\gamma} C_F^2$ and
$\sum_{j=2}^{\infty}{b_j^2} = 1 - C_F^2$ to deduce $S_{\infty} = 1$ is a
solution of this equation at $\gamma=\frac{1}{2}$. Keeping $\gamma$ as a
parameter, the variance for $F_\delta$ now becomes
$$S^{(\delta)}_0 = \frac{\gamma}{1-\gamma} \cdot C_{\delta}^2\,,$$ with
the recurrence
$$S^{(\delta)}_{k+1} = S^{(\delta)}_0 +\frac{\gamma}{1-\gamma}  \sum_{j=2}^{\infty}{({b^{(\delta)}_j)^2} \cdot (S^{(\delta)}_k)^j}$$
For this to converge to $1$ in the limit, it suffices for us to take
$$\frac{\gamma_\delta}{1-\gamma_\delta} = \frac{1}{C_\delta^2 + \sum_{j\geq 2} (b^{(\delta)}_j)^2 }$$
which further simplifies to
$$\gamma_\delta = \frac{1}{1+C_\delta^2 + \sum_{j\geq 2} (b^{(\delta)}_j)^2  }\,.$$
As a sanity check., plugging the set of ideal coefficients recovers
$\gamma=1/2$ from above.

::: claim
**Claim 57**. *$$\gamma_\delta = \frac{1}{2} - O(\delta)\,.$$*
:::

::: proof
*Proof.* We compare $\widetilde F_\delta$ to $F$. Let
$$\Delta_\delta(x):=\widetilde F_\delta(x)-F(x).$$ Since $F(x)=2x_+$, we
have $$\Delta_\delta(x)
	=
	\begin{cases}
	\delta, & x<0,\\
	\delta-2x, & 0\le x<\delta/2,\\
	0, & x\ge \delta/2.
	\end{cases}$$ In particular, $$|\Delta_\delta(x)|\le \delta
	\qquad
	\text{for all }x\in[-2,2],$$ and hence
$$\|\Delta_\delta\|_{L^2(\mu_{\mathrm{sc}})}=O(\delta).$$ Thus the
Chebyshev coefficient vector of $\widetilde F_\delta$ differs from that
of $F$ by $O(\delta)$ in $\ell_2$. In particular,
$$\widetilde C_\delta=C_F+O(\delta),
	\qquad
	\widetilde a_1=1+O(\delta),$$ and
$$\sum_{j\ge 2}(\widetilde a_j-b_j)^2=O(\delta^2).$$ Since
$\widetilde a_1=1+O(\delta)$ is bounded away from $0$ for all
sufficiently small $\delta$, rescaling by $\widetilde a_1$ gives
$$C_\delta=C_F+O(\delta)$$ and $$\sum_{j\ge 2}(b^{(\delta)}_j)^2
	=
	\sum_{j\ge 2}b_j^2+O(\delta)
	=
	1-C_F^2+O(\delta).$$ Therefore
$$C_\delta^2+\sum_{j\ge 2}(b^{(\delta)}_j)^2
	=
	1+O(\delta).$$

Next we show that the perturbation has the correct sign. Observe that
$$\widetilde a_1-1
	=
	\langle \Delta_\delta,x\rangle_{L^2(\mu_{\mathrm{sc}})}.$$ On the
interval $x<0$, we have $\Delta_\delta(x)=\delta$, so the contribution
is $$\delta\int_{-2}^0 x\,d\mu_{\mathrm{sc}}(x)
	=
	-\Omega(\delta).$$ On the interval $0\le x<\delta/2$, we have
$0\le \Delta_\delta(x)\le \delta$, and hence the contribution is at most
$$\int_0^{\delta/2}\delta x\,d\mu_{\mathrm{sc}}(x)
	=
	O(\delta^3).$$ It follows that $$\widetilde a_1=1-\Omega(\delta).$$
Together with $\widetilde a_1=1+O(\delta)$, this gives
$$\widetilde a_1=1-\Theta(\delta).$$

Also, since $\|\Delta_\delta\|_{L^2(\mu_{\mathrm{sc}})}=O(\delta)$ and
$\Delta_\delta$ only changes $F$ by a floor of size $\delta$,
$$\|\widetilde F_\delta\|_{L^2(\mu_{\mathrm{sc}})}^2
	=
	\|F\|_{L^2(\mu_{\mathrm{sc}})}^2+O(\delta^2)
	=
	2+O(\delta^2).$$ By Parseval applied to
$$F_\delta=\frac{\widetilde F_\delta}{\widetilde a_1},$$ we have
$$C_\delta^2+1+\sum_{j\ge 2}(b^{(\delta)}_j)^2
	=
	\frac{\|\widetilde F_\delta\|_{L^2(\mu_{\mathrm{sc}})}^2}{\widetilde a_1^2}.$$
Using $$\|\widetilde F_\delta\|_{L^2(\mu_{\mathrm{sc}})}^2=2+O(\delta^2)
	\qquad\text{and}\qquad
	\widetilde a_1=1-\Theta(\delta),$$ we obtain
$$C_\delta^2+1+\sum_{j\ge 2}(b^{(\delta)}_j)^2
	=
	2+\Theta(\delta).$$ Equivalently,
$$C_\delta^2+\sum_{j\ge 2}(b^{(\delta)}_j)^2
	=
	1+\Theta(\delta).$$

By definition, $$\frac{\gamma_\delta}{1-\gamma_\delta}
	=
	\frac{1}{C_\delta^2+\sum_{j\ge 2}(b^{(\delta)}_j)^2},$$ Plugging in the
estimate above, $$\gamma_\delta
	=
	\frac{1}{2+\Theta(\delta)}
	=
	\frac12-\Theta(\delta).$$ ◻
:::

# Loose lemmas

Define the projection $F_\epsilon(X)=\max(X,\epsilon)$ to the cone of
matrices $\{X:X\succcurlyeq \epsilon I
\}$ and the deviation
$\textup{dev}(X)=\left(\left<Xv_i, v_i\right>-1\right)_{i\in [m]}$ which
measures how far $X$ is from satisfying the linear constraints. The
following lemma gives a sufficient condition [**(Jeff: need to think
thru how to get such a starting point from the current solution\...not
sure about that myself - the plan i had was to add $\epsilon I$ to the
solution of $F(Q)$, but that naturally gives deviation $O(\epsilon)$ as
opposed to $o_d(1)$ independent of $\epsilon$. That's no good
:p)**]{style="color: blue"}

::: lemma
**Lemma 58**. *If
$X\succcurlyeq \left(\epsilon-o\left(\frac 1{d^2}\right)\right)I$ and
$|\textup{dev}(X)|=o\left(\frac 1{d^2}\right)$ then, with high
probability as $d\to\infty$, $\pi\circ F_\epsilon (X)$ is a solution to
the ellipsoid fitting problem, that is, it is PSD and satisfies the
linear constraints.*
:::

::: proof
*Proof.* The image of $\pi$ is the set of elements that satisfies the
linear constraints, therefore it suffices to prove that
$\pi\circ F_\epsilon (X)$ is PSD. Recall that $$\begin{align*}
        \pi\circ F_\epsilon (X)&=F_\epsilon(X)+\sum_{i=1}^m \delta_i(F_\epsilon(X))v_iv_i^t
\end{align*}$$ where $\delta=M^{-1}\textup{dev}(X)$. So it is sufficient
to prove that the above sum is bounded in operator norm by $\epsilon$.
Towards that, write using the Cauchy-Schwarz inequality $$\begin{align*}
        \left\rVert\sum_{i=1}^m \delta_i(F_\epsilon(X))v_iv_i^t\right\rVert_{op}
        &\leq |\delta|\sqrt{\left\rVert\sum_{i=1}^m v_iv_i^t\right\rVert_{op}^2}\\
        &\leq \lVert M^{-1}\rVert_{op}|\textup{dev}(F_\epsilon(X))|\sqrt{\sum_{i=1}^m |v_i|^4}.
\end{align*}$$ Now we can bound
$\lVert M^{-1}\rVert_{op}<(1-\sqrt{2\alpha})^{-2}+o(1)$ and an
elementary bound gives $\sum_{i=1}^m |v_i|^4<m+o(1)$ with high
probability. Therefore $$\begin{align*}
        \left\rVert\sum_{i=1}^m \delta_i(F_\epsilon(X))v_iv_i^t\right\rVert_{op}
        &\leq O(d)|\textup{dev}(F_\epsilon(X))|.
\end{align*}$$ Furthermore, $$\begin{align*}
        \textup{dev}(F_\epsilon(X))&=\left<(F_\epsilon(X)-X)v_i, v_i\right>)_{i\in [m]}+\textup{dev}(X)\\
        |\textup{dev}(F_\epsilon(X))|
        &\leq |\left<(F_\epsilon(X)-X)v_i, v_i\right>)_{i\in [m]}|+|\textup{dev}(X)|\\
        &\leq (\lVert F_\epsilon(X)-X)\rVert_{op}|v_i|^2)_{i\in [m]}|+|\textup{dev}(X)|\\
        &\leq \lVert F_\epsilon(X)-X\rVert_{op}\sqrt{\sum_{i=1}^m |v_i|^4}+o\left(\frac{1}{d^2}\right).
\end{align*}$$ Now the hypothesis
$X\succcurlyeq \left(\epsilon-o\left(\frac 1{d^2}\right)\right)I$ gives
$\lVert F_\epsilon(X)-X\rVert_{op}=o\left(\frac{1}{d^2}\right)$ so that
$$\begin{align*}
        |\textup{dev}(F_\epsilon(X))|&=o(1)
\end{align*}$$ ◻
:::
