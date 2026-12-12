# Checking coefficients in the proof

The center of the [Gaussian ellipsoid CLT](results.md) comes from the
accumulated drift of the projection energy. The
[coefficient calculation](../roadmap/ellipsoid_clt_coefficient.lean)
and [its audit](../scripts/check_angular_coefficient.lean) give
$$
\frac12\left(\frac{2\sqrt2}{3\pi}\right)^2\frac{88}{25}
=\frac{352}{225\pi^2}.
$$
Run `lake env lean scripts/check_angular_coefficient.lean` after building
the solution to verify the identities and their axiom dependencies.

## Auxiliary polynomial estimates

The [polynomial parameter module](../quantitative/polynomial.lean)
also records growth constraints on the degree $K$. For a term of the
form $K^n/d^t$ to be $o(K^{-3})$ when $K$ grows like $d^\gamma$, the
needed inequality is $(n+3)\gamma<t$. The script
`python3 scripts/exponent_budget.py` lists these checks at their Lean
call sites. These parameters are internal to the estimates.
