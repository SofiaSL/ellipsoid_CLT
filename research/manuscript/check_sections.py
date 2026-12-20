"""Check selected algebraic identities in Sections 2.3–7.1 of machinascript.pdf.

Run with Python and SymPy. This tests the algebra after applying (7). The
analytic justification of that rule and all probability estimates are separate.
"""
from itertools import product
from math import factorial

from sympy import I, Poly, Rational, Symbol, cancel, expand, pi, sqrt, symbols

z, s, a, b, p = symbols("z s a b p")


def integrate(poly):
    """Equation (7) for polynomials with even total parity."""
    total = 0
    for (j, k), coeff in Poly(poly, z, s).terms():
        assert (j + k) % 2 == 0
        q = (k - j + 2) // 2
        if q >= 0:
            total += coeff * Rational(factorial(k), 2**q * factorial(q))
    return expand(total)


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
    """Pages 8–10. Expand the completed square and the logarithm independently."""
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


def check_variance():
    """Sections 6 and 7. Check the variance telescope and the signed multiplier."""
    k, u, x = symbols("k u x")
    even_squared = (4 / (pi*(2*k-1)*(2*k+3)))**2

    def tail(j):
        return 4 / (pi**2*(2*j+1)**2*(2*j+3)**2)

    assert cancel(2*even_squared/(2*k+1) - tail(k-1) + tail(k)) == 0
    initial = tail(-1) + Rational(1, 4)
    drift = (2*sqrt(2)/(3*pi))**2 * Rational(88, 25)
    assert cancel(drift/2 - 352/(225*pi**2)) == 0
    linear = -I*u
    quadratic = u**2/2 - 2*I*u*drift
    # The sample size differs from the initial dimension by −(κ+x)d + o(d).
    exponent = (-initial*u**2/2 + linear*(-drift/2-x)
                + (quadratic-linear**2/2)/4)
    assert expand(exponent - I*u*x + (4/pi**2 - Rational(1, 4))*u**2/2) == 0


def check_rotation(F):
    """Page 24. Average over the independent probe, then split the two halves."""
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


def check_transport():
    """Pages 26–27. Retain the terms linear in the two signed-law corrections."""
    u, q, t = symbols("u q t")
    radius = 1 - t*(q*u + p*(4*u**2-1)/2)
    x = (radius + 1/radius)*u + t*(
        q*radius**2*(2*u**2-1) + p*radius**3*(4*u**3-3*u)
    )

    def linear(expr):
        return expand(expr.subs(t, 0) + t*expr.diff(t).subs(t, 0))

    rhs = 1 + t*(2*q*radius*u + p*radius**2*(4*u**2-1))
    assert linear(radius**(-2) - rhs) == 0
    x = linear(x)
    density = linear(radius*x.diff(u)/2)
    assert density == expand(1 + t*(q*u + p*(4*u**2-1)))
    drift = q/3 + p*u
    y = u + t*(1-u**2)*drift
    # Square the full relative density, canceling 1-u² before expanding.
    ratio = 1 - 2*t*u*drift - t**2*(1-u**2)*drift**2
    assert expand((1-u**2)*ratio - (1-y**2)) == 0
    assert linear((density.subs(u, y)*y.diff(u))**2*ratio) == 1
    target = 2*u + t*(q*(4*u**2-1)/3 + p*(8*u**3-4*u)/4)
    assert linear(x.subs(u, y) - target) == 0


def check():
    check_radial_expansion()
    check_variance()
    assert [integrate(f) for f in (1, s**2, z**2, z**4, z**6)] == [
        Rational(1, 2), Rational(1, 4), 1, 0, 0
    ]
    F = 2*(z-2*s)**2 - 8*b**2*s**2 + b**2*(
        a + 32*z**2/15 - 32*z*s/5 + 12*s**2/5
    )**2
    D = b**2 * (Rational(88, 25) + (a-4)**2)
    assert expand(integrate(z**2 * F) - D) == 0

    t = s/p
    cubic = (a/2 - t**2/2)*moment(1) + moment(3)/3
    quartic = moment(4)/2 - t**2*moment(2) + t**4/4 - t**2*moment(1)**2/2
    H2 = (trace("UVV") - trace("U")/2)/p
    H3 = (trace("UVVV") - p)/p
    M = trace("UUV")
    N = 2*trace("UUVV") + trace("UVUV") - 1 - trace("U")**2/2
    J = N - 3*H3/2 + 3*(H2-M)**2 - M**2
    h = a*p*trace("U")/2
    rhs = J + h**2 + 2*h*(H2-M) + 4*p*trace("UUU")*H2/3 - 2*p*trace("UUUV")
    assert expand(p**2*integrate(quartic + cubic**2) - rhs) == 0
    # Page 17. Remove the leading AM-GM expression from the difference
    # of the two sides and check that only inverse powers of R remain.
    R, q, f, v = symbols("R q f v")
    c = 1 + q**2
    prev = q - q*c/(2*R)
    lower = R*f - c*(f-v)
    rhs = (1 + q**2/R)*(lower - R*(1+prev**2))
    lhs = R*f - f/v - (R-1)*c
    residual = expand(rhs - lhs - (f/v + c*v - f - c))
    assert all(term.as_powers_dict().get(R, 0) <= -1 for term in residual.as_ordered_terms())

    # Page 19. The scalar quadratic identity sums over Euclidean coordinates.
    X, Y, G, theta = symbols("X Y G theta")
    def energy(Z):
        return 2*G*Z - Z**2
    gain = energy(theta*X+(1-theta)*Y) - theta*energy(X) - (1-theta)*energy(Y)
    assert expand(gain - theta*(1-theta)*(X-Y)**2) == 0
    check_rotation(F)
    check_transport()
    print("Passed radial expansion, monomials, D(a), trace formula, perturbation step, "
          "midpoint gain, rotation cancellation, model polynomial, spectral transport, "
          "initial variance and CLT centering.")


if __name__ == "__main__":
    check()
