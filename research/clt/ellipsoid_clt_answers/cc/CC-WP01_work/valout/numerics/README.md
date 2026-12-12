# Independent ellipsoid-fitting numerics

This directory contains a new implementation written on 2026-12-08. The scripts
and raw samples referenced by the supplied WP01 JSON report were unavailable;
none of that implementation was reused.

## Model and observable

`R`: independent rows `Q_i=(g_i g_i^T-I)/sqrt(2)`, with standard Gaussian `g_i`.
`H`: independent canonical Frobenius Gaussian symmetric matrices, represented by
independent standard normal coefficients in an orthonormal symmetric basis.

For either ensemble, the solver computes

    tau = max lambda_min(X)
          subject to Tr X=d and <F_i-Fbar,X>=0 for every i.

For `R` this has the same sign as Gaussian rank-one ellipsoid feasibility. For
`H` it is the exact Haar contrast-kernel benchmark (codimension m-1); it is not
claimed to equal an arbitrary unshifted affine GOE fitting event at finite d.
The reported scaled margin is zeta=16/(9*pi^2)*d*tau.

## Direct conic formulation

Frobenius coordinates use upper triangular entries by columns, with off-diagonal
entries multiplied by sqrt(2), as specified in the Clarabel documentation:
https://clarabel.org/stable/api_cone_types/
https://clarabel.org/stable/examples/example_sdp/

Let e=svec(I), M consist of e/sqrt(d) followed by Helmert contrasts of the feature
rows, and b=(sqrt(d),0,...,0). A thin QR factorization M^T=QR gives equivalent
equalities Q^T x=a, where R^T a=b. The variables are (x,t), the objective is -t,
and the constraints are Q^T x=a and mat(x)-t I positive semidefinite.

SCS provides a separate backend with the same explicit constraints and its own
lower-triangular cone packing, according to
https://www.cvxgrp.org/scs/api/cones.html .

## Primal and dual checks

A returned x is reprojected to the numerical affine slice. In exact arithmetic,
any remaining original equality residual r=Mx-b can be repaired with Frobenius
norm at most ||r||_2/sigma_min(M), giving a lower margin bound by Weyl's inequality.

The cone dual variable is reconstructed in the ORIGINAL row span: Z=M^T y.
Adding delta I with delta>=max(0,-lambda_min(Z)) makes it PSD and leaves it in
span{I, feature contrasts}. Normalize its trace. The resulting dual upper bound
is (b^T y+delta*d)/(Tr Z+delta*d). The trivial upper bound tau<=1 is also applied.

These repairs justify exact-arithmetic primal/dual certificates. The present
implementation evaluates eigenvalues and QR/SVD in float64 and adds a heuristic
roundoff guard, rather than using directed interval arithmetic. Therefore its
outputs are **numerically checked enclosures, not rigorous certificates**.
Every record states `rigorous_interval_certificate: false`.

## Dependencies and process limits

NumPy/SciPy are provided by the runtime. Clarabel 0.11.1 and SCS 3.3.2 were
installed into `vendor` with pip `--target --no-deps` on 2026-12-08. All numerical
processes set BLAS/OpenMP thread counts to one; Clarabel max_threads is one.

Rechecking the supplied exact witnesses needs only Python's standard library
and NumPy. In an extracted directory, run `python -m pip install numpy==2.3.5`
if needed, then `python verify_saved_witnesses.py`. This path does not import
SciPy, Clarabel, SCS, or the numerical margin oracle. It performs the final
certificate acceptance tests with Python integers.

Reconstructing observations, reanalyzing them and plotting require NumPy,
SciPy and Matplotlib, but no SDP solver. A new SDP computation or construction
of fresh witnesses additionally requires Clarabel and SCS. The handoff's
`reproduction_commands` gives these installation and execution steps separately.

## Exact benchmark identities

For N_H=max{m: first m Haar/Gaussian-contrast rows are feasible},

    E N_H = d(d+1)/4 + 1/2,
    Var N_H = Var V_PSD - 1/4.

Also q_H(m)+q_H(p+2-m)=1, so the exact transition symmetry midpoint is p/2+1.
These are consequences of conic Crofton and Gauss-Bonnet. Comparisons of mean N
should use the exact expectation rather than simulate a noisy Haar mean.

Global sign changes provide no useful antithetic samples here: g and -g produce
the same rank-one feature, and G and -G produce the same contrast subspace when
all rows are negated. Nested prefixes are used to pair different m values within
each independent replicate. Standard errors treat replicates as independent.

## Radial-preserving auxiliary models

`B` is the Gaussian-angular proxy B_i=T_i E+s_i H_i^0, where
E=I/sqrt(d), R_i~chi_square(d), T_i=(R_i-d)/sqrt(2d),
s_i=R_i/sqrt(d(d+2)), and H_i^0 is canonical traceless Gaussian. It has the
same conditional radial mean and angular covariance as the rank-one row.
Its limiting center correction is analytically proposed/derived in the parent
research note as -32/(9*pi^2). This implementation tests that separate auxiliary
model; it does not relabel it as actual rank-one data.

`K2`,`K4` keep the same T_i,s_i and replace H_i^0 by

    W_k=sqrt(d(kd+2)/2)*(GG^T/||G||_F^2-I/d), G in R^{d by k} Gaussian.

W_1 is the actual spherical rank-one angular feature, and W_k converges to a
traceless Gaussian at fixed d as k goes to infinity. Every k is isotropic on
Sym_0. These are auxiliary contrast-kernel ensembles, not necessarily PSD
point-measurement matrices for k>1.

All B/K2/K4 replicates reuse the same R_i as the corresponding R replicate:
the radial RNG seed substitutes ord('R') for the ensemble code. Gaussian or
Wishart angular variables use a separate stream. Ensemble codes are ord('B'),
2002, and 2004. This permits covariance-aware paired angular comparisons.

## Capacity-derived samples

The executed main `B` samples are derived from the checked `H` margins, rather
than from `proxy_plan.json`. That older direct-simulation plan is superseded.
For the Gaussian trace column h_i=<F_i,I/sqrt(d)>, put
S_G=||h-mean(h)||^2 and Z_cap=S_G/(1-tau_H)^2. The random capacity Z_cap is
independent of the full Gaussian trace vector. For a separate profile T_i,s_i,
let w_i=1/s_i, u_i=T_i/s_i, S=||P_{w^perp}u||^2. Then

    tau_profile = 1-sqrt(S/Z_cap)
                = 1-sqrt(S/S_G)*(1-tau_H)

has exactly the desired conditional Gaussian-angular law. A pair of explicit
Householder reflections also couples the full traceless Gaussian row matrix,
which permits direct SDP checks of this identity.

For B, S=(d+2)/2*[m-(sum_i 1/R_i)^2/(sum_i 1/R_i^2)]. Each capacity is paired
with exactly ONE independent radius vector at a fixed m. Thus there is no
inflated sample size from repeated radial draws. The same replicate index
across different m is a coupling with the right marginals, but NOT a nested
prefix stream of one B ensemble. Derived records say so explicitly.

`Eminus` and `Eplus` use T_i=h_i and
s_i^2=1+(2*eta/d)*(1-sqrt(e)*cos(T_i)), with eta=-1,+1. The scale is positive
for all T at the tested d>=8. These bounded-even conditional Gaussian profiles
have exactly the same first three row moments as the canonical Gaussian model,
yet the parent analytical derivation gives center shift eta*16/(9*pi^2).
Their capacity samples share H's capacity and trace vector. The capacity is
independent of that trace vector, so the derived marginal law is exact.

## Selected exact rational certificates

`rational_certificates.py` treats selected Gaussian point coordinates as exact
dyadic rationals, constructs witnesses from a numerical solve, and then accepts
or rejects using only Python integer arithmetic. The primal witness certifies
an exact affine correction preserving positive definiteness; the dual witness
certifies infeasibility by a strictly positive definite separating matrix.
This certifies those represented rational instances, not the Monte Carlo
probabilities or every sample. The exact acceptance results and complete
witnesses are separate from the float64 numerical checks.

## Faster equivalent backend and two-point diagnostic

For optional larger-d timing, `scs_fast` computes Helmert contrasts using
cumulative sums and uses 1/||R^-1||_F as a conservative exact-arithmetic lower
bound on sigma_min(M), evaluated in float64. `scs_indirect` additionally uses
SCS 3.3.2's CPU_INDIRECT linear solver with fixed scalar scaling. Neither
changes the feasible set. The initial main batch used the original full-SVD
backend preserved in `margin_oracle_baseline.py`.

The two-probability diagnostic fits q(alpha)=Phi((alpha+b)/s) exactly to the
observed probabilities at alpha=0 and 1/4. If z_j=Phi^-1(q_j), it reports
s=(1/4)/(z_1-z_0), b=s*z_0. Its uncertainty uses the observed paired event
counts, both a delta method and a 10,000-draw multinomial bootstrap. This is a
descriptive finite-d fit; two points do not establish a Gaussian limiting
profile, a limiting center, or equality of mean-margin and threshold centers.

`J` uses the same radial profile T E+s W_1 but randomizes only the angular
sign: T E+s epsilon W_1, where epsilon is an independent uniform sign.
This preserves all angular even moments, including the fourth tensor, while
annihilating the angular third tensor. It does not negate the trace coordinate
or the retained intercept. It is distinct from WP01's Z ensemble. The d32
K2/K4/J batch was fixed at 300 replicates per model before any of its outcomes
were observed; `angular_plan_declaration.json` records this.

## Fixed larger-d extension

After the original baseline completed, an independent excluded timing pilot at
d96 took 47.8876 seconds for one central query with `scs_fast`. A fresh d96
batch was then fixed at 60 actual-point replicates and alpha=0 only. The full
declaration is in `large_plan_declaration.json`. All 60 IDs must complete;
there is no probability-dependent early stopping or enlargement. The alpha=1/4
cell is absent at d96, so no two-point location/width is inferred there.
