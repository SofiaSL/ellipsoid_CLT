"""Verify selected identities in Sections 4 and 5 of machinascript.tex
and Sections 7–9 of machinascript2.tex.

Run with Python and SymPy. These checks cover the algebra in the manuscript.
The analytic error bounds and probability estimates require separate proofs.
"""
from itertools import product

from sympy import (I, Poly, Rational, Symbol, cancel, exp, expand, factorial2,
                   integrate, log, pi, series, sqrt, symbols)

z, s, a, b, p = symbols("z s a b p")


def gaussian_mean(poly, x, y):
    """Average a polynomial in two independent standard normals."""
    terms = Poly(poly, x, y).terms()
    return expand(sum(c*factorial2(j-1)*factorial2(k-1)
                      for (j, k), c in terms if j % 2 == k % 2 == 0))


def trace(word):
    """Use cyclicity, the two exact identities and the leading pure V moments."""
    key = min(word[i:] + word[:i] for i in range(len(word)))
    return {
        "UU": 1, "UV": p, "V": 0, "VV": Rational(1, 2),
        "VVV": 0, "VVVV": Rational(1, 2),
    }.get(key, Symbol(key))


def moment(degree):
    """Enumerate all noncommuting words in the power of zU - (s/p)V."""
    return sum(
        z**word.count("U") * (-s/p)**word.count("V") * trace("".join(word))
        for word in product("UV", repeat=degree)
    )


def check_radial_expansion():
    """Sections 4.2–4.4. Expand the completed square and the logarithm independently."""
    alpha, t, h, x, n, d, c = symbols("alpha t h x n d c")
    completed = (d+c)**2 - d*c**2 - 2*d*n - (n-d-c)**2
    assert expand(completed + n**2 - 2*c*n + d*c**2) == 0

    # Count Delta as alpha² h. The coefficients below are exact through alpha².
    c = 1 - a*alpha**2
    gamma = t**2*((1+c*alpha**2)**2 - c**2*alpha**2)/4
    m1, m3, m4 = symbols("m1 m3 m4")
    m2 = z**2 - 2*z*s + t**2*(Rational(1, 2) + alpha**2*(h+Rational(1, 2)))
    moments = [1, m1, m2, m3, m4]
    cubic = sqrt(2)*((a-t**2)*m1/2 + m3/3)
    quartic = m4/2 - t**2*m2 + t**4/4
    for sign in (-1, 1):
        arg = sign*sqrt(2)*alpha*x - t**2*alpha**2
        polynomial = Poly(sum(arg**j/(2*j) for j in range(1, 5)), x)
        log_det = sum(coef*moments[j] for (j,), coef in polynomial.terms())
        log_z = gamma + log_det/alpha**2 - sign*c*m1/(sqrt(2)*alpha)
        target = (z**2/2 - z*s + sign*alpha*cubic
                  + alpha**2*(t**2*(h+1)/2 + quartic))
        assert all(j >= 3 for (j,), _ in Poly(expand(log_z-target), alpha).terms())


def check_energy_and_midpoint():
    """Sections 5.7 and 5.8. Check the one-cut factor and the midpoint weights."""
    h, t, mu, q = symbols("h t mu q")
    # With h = 1/d, the radial correction supplies the quadratic term in (17).
    xi = I*t*h
    psi = 1/sqrt(1-2*xi)
    factor = exp(-2*mu*xi*h)/psi
    assert expand(series(factor, h, 0, 3).removeO() - (1-xi-xi**2/2-2*mu*xi*h)) == 0
    # This second-order term controls the effect of the inverse power in (18).
    assert expand(series(log(psi), h, 0, 3).removeO() - (xi+xi**2)) == 0

    # The normalized projections have traces p and q.
    w = q/(p+q)
    level = w*p*(1-a*h) + (1-w)*q*(1-b*h)
    assert cancel(level - (w*p+(1-w)*q)*(1-(a+b)*h/2)) == 0


def check_covariance():
    """Companion Section 8. Integrate the ray and combine the covariance terms."""
    h, j, x, y, q = symbols("h j x y q")
    # For h < 0 the active ray replaces (h,j) by (-h,-j).
    ray = integrate(2*(h-x)*(2*b*x*j - b**2*x**2), (x, 0, h))
    assert expand(ray - (2*b*h**3*j/3 - b**2*h**4/6)) == 0
    assert expand(ray.subs({h: -h, j: -j}) - ray) == 0
    pair = {j: q*h + sqrt(1-q**2)*y}
    mixed = b**2/2 + gaussian_mean(ray.subs(pair), h, y)
    losses = gaussian_mean(((h**2-1)*(j**2-1)).subs(pair), h, y)
    assert expand(mixed - 2*b*q) == 0
    assert expand(losses - 2*q**2) == 0

    c, p_i, p_j = symbols("c p_i p_j")
    drift = losses - mixed.subs(b, c*p_j/p_i) - mixed.subs(b, c*p_i/p_j)
    assert cancel(drift - (2*q**2 - 2*c*(p_j/p_i + p_i/p_j)*q)) == 0
    common = drift.subs({c: 1, p_j: p_i})
    diagonal = common.subs(q, 1)
    assert diagonal == -2
    assert expand(2*diagonal - 2*common + 4*(1-q)**2) == 0

    # Companion Section 8.5. Each of the d²/4 cuts contributes the diagonal drift.
    rho = Rational(1, 4)
    initial = rho + 4/pi**2
    assert expand(initial + rho*diagonal - (4/pi**2 - rho)) == 0

    # Companion Section 9.2. Take the derivative along c = x/P with P = p_i p_j.
    P = p_i*p_j
    dP = -p_j/(2*p_i) - p_i/(2*p_j)
    dx = Symbol("dx")
    dc = dx/P - x*dP/P**2
    along_path = drift.subs(c, x/P) + 4*P*q*dc
    assert cancel(along_path - (2*(q+dx)**2 - 2*dx**2)) == 0


def check_center(psd_drift):
    """Companion Sections 7.1 and 9.4. Optimize the trace level for an absolute floor."""
    M, rho, B, C1, D, K = symbols("M rho B C_1 D K")
    A = a*M/2
    # K denotes the level-independent first numerator in the drift.
    drift = K/rho**2 + (A**2 + 2*A*(C1+D) + 2*C1**2 + 4*B*D + 6*C1*D + 3*D**2)/rho
    a_u = -2*(C1+D)/M
    u, w, r, mu = symbols("u w r mu")
    ell = 2*r*M**2
    center = mu - 2*rho*drift.subs(a, a_u) + ell*(u*a_u+r*u**2)
    surplus = mu - ell*(w-u*a) - 2*rho*drift
    assert cancel(surplus - (center - ell*w - M**2*(a-a_u-2*r*u)**2/2)) == 0

    # At u = 0, use the first four positive semicircle moments.
    m1, m2, m3, m4 = b, Rational(1, 4), 4*b/5, Rational(1, 4)
    zero = {M: m1, rho: m2, B: m3/(3*m2), C1: -m3/m2, D: (m3-m1/2)/m2,
            K: -2*m4+3*m4-3*m4/2+m2/2-m1**2/2, u: 0, mu: m2}
    assert a_u.subs(zero) == 4
    assert expand(drift.subs(zero) - psd_drift) == 0
    kappa = 352/(225*pi**2)
    assert cancel(center.subs(zero).subs(b, 2*sqrt(2)/(3*pi)) - (m2-kappa)) == 0


def check_rotation(F):
    """Lemma 5.5. Average over the independent probe, then split the two halves."""
    m1, m2, m3, m4, v, t2 = symbols("m1 m2 m3 m4 v t2")
    moments = m1, m2, m3, m4
    mixed = (m1, m2 + v**2/2, m3 + 3*v**2*m1/2,
             m4 + v**2*(2*m2 + m1**2) + v**4/2)

    def correction(ms, time_sq):
        u1, u2, u3, u4 = ms
        cubic = (a-time_sq)*u1/2 + u3/3
        quartic = u4/2 - time_sq*(u2 + u1**2/2) + time_sq**2/4
        return quartic + cubic**2

    assert expand(correction(mixed, t2) - correction(moments, t2-v**2)) == 0
    half = b, Rational(1, 4), 4*b/5, Rational(1, 4)
    model = [c*2**k*((z-s)**k + s**k) for k, c in enumerate(half, start=1)]
    assert expand(correction(model, 4*s**2) - z**2*F) == 0


def check_gaussian_cut():
    """Section 4.1, uniform cuts. Differentiate the averaged transform through order two."""
    t, atom, mean, second = symbols("t atom mean second")
    laplace = 1 - t*mean + t**2*second/2
    cut = atom + sqrt(1 + 2*t)*(laplace - atom)
    cut_mean = -cut.diff(t).subs(t, 0)
    cut_second = cut.diff(t, 2).subs(t, 0)
    assert expand(cut_mean - (mean - 1 + atom)) == 0
    assert expand(cut_second - (second - 2*mean - (1 - atom))) == 0
    variance = second - mean**2
    assert expand(cut_second - cut_mean**2 - variance
                  + 2*mean*atom + (1 - atom)*(2 - atom)) == 0


def check():
    check_gaussian_cut()
    check_radial_expansion()
    check_energy_and_midpoint()
    check_covariance()
    F = 2*(z-2*s)**2 - 8*b**2*s**2 + b**2*(
        a + 32*z**2/15 - 32*z*s/5 + 12*s**2/5
    )**2
    D = b**2 * (Rational(88, 25) + (a-4)**2)
    x, y = symbols("x y")
    assert expand(gaussian_mean(F.subs({z: x+I*y, s: x}), x, y) - D) == 0
    check_center(D)

    t = s/p
    cubic = (a/2 - t**2/2)*moment(1) + moment(3)/3
    quartic = moment(4)/2 - t**2*moment(2) + t**4/4 - t**2*moment(1)**2/2
    H2 = (trace("UVV") - trace("U")/2)/p
    H3 = (trace("UVVV") - p)/p
    M = trace("UUV")
    N = 2*trace("UUVV") + trace("UVUV") - 1 - trace("U")**2/2
    # Lemma 4.10 with the pure probe moments set to their limits.
    h = a*p*trace("U")/2
    cubic_coeffs = h*z + p*trace("UUU")*z**3/3 - M*z**2*s + H2*z*s**2
    quartic_coeffs = (p**2*trace("UUUU")*z**4/2 - 2*p*trace("UUUV")*z**3*s
                      + N*z**2*s**2 - 2*H3*z*s**3)
    assert expand(p*cubic - cubic_coeffs) == 0
    assert expand(p**2*quartic - quartic_coeffs) == 0

    # Lemma 5.9. Remove the leading AM-GM expression from the difference
    # of the two sides and check that only inverse powers of R remain.
    R, q, f, v = symbols("R q f v")
    c = 1 + q**2
    prev = q - q*c/(2*R)
    lower = R*f - c*(f-v)
    rhs = (1 + q**2/R)*(lower - R*(1+prev**2))
    lhs = R*f - f/v - (R-1)*c
    residual = expand(rhs - lhs - (f/v + c*v - f - c))
    assert all(term.as_powers_dict().get(R, 0) <= -1 for term in residual.as_ordered_terms())

    check_rotation(F)
    print("Passed Gaussian section moments, radial expansion, Gaussian drift, trace coefficients, perturbation step, "
          "energy recursion, midpoint weights, mixed ray, covariance drift, rotation cancellation, model polynomial, "
          "CLT variance, covariance path and spectral floor centering.")


if __name__ == "__main__":
    check()
