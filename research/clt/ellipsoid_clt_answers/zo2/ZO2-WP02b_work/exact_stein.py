"""Exact (rational arithmetic) check of the sphere Stein/third-cumulant constants, d=3,4,5.
E[(S_u - Id)(A,B) <U,C>] = 2 c0 Tr(ABC)/(d+4),  E[<U,A><U,B><U,C>] = 4 c0 Tr(ABC)/(d+4),
U = c0 (uu^T)_0, c0 = sqrt(d(d+2)/2), S_u(A,B) = (d+2)[u^T sym(AB) u - (u^T A u)(u^T B u)].
Uses exact monomial moments E prod u_k^{a_k} = prod (a_k-1)!! / prod_{j<|a|/2} (d+2j) (all a_k even).
The common factor c0 is divided out, so everything is rational."""
import random, json
import sympy as sp

def sphere_moment(alpha, d):
    if any(a % 2 for a in alpha):
        return sp.Integer(0)
    num = sp.Integer(1)
    for a in alpha:
        num *= sp.factorial2(a - 1) if a > 0 else 1
    k = sum(alpha) // 2
    den = sp.Integer(1)
    for j in range(k):
        den *= (d + 2 * j)
    return num / den

def E(poly, us, d):
    P = sp.Poly(sp.expand(poly), *us)
    return sum(c * sphere_moment(mon, d) for mon, c in P.terms())

out = []
random.seed(7)
for d in (3, 4, 5):
    us = sp.symbols('u0:%d' % d); u = sp.Matrix(us)
    def rnd():
        M = sp.Matrix(d, d, lambda i, j: 0)
        for i in range(d):
            for j in range(i, d):
                M[i, j] = M[j, i] = random.randint(-3, 3)
        return M - (M.trace() / d) * sp.eye(d)
    A, B, C = rnd(), rnd(), rnd()
    q = lambda M: (u.T * M * u)[0]
    SAB = (d + 2) * (q((A * B + B * A) / 2) - q(A) * q(B))
    lhs1 = E((SAB - (A * B).trace()) * q(C), us, d)          # divided by c0
    lhs3 = E(q(A) * q(B) * q(C), us, d) * sp.Rational(d * (d + 2), 2)  # c0^3/c0
    t = (A * B * C).trace()
    out.append({'d': d, 'E[(S-Id)(A,B)<U,C>]/c0': str(sp.nsimplify(lhs1)), '2TrABC/(d+4)': str(sp.Rational(2) * t / (d + 4)),
                'E[UUU]/c0': str(sp.nsimplify(lhs3)), '4TrABC/(d+4)': str(sp.Rational(4) * t / (d + 4)),
                'match': bool(sp.simplify(lhs1 - 2 * t / (d + 4)) == 0 and sp.simplify(lhs3 - 4 * t / (d + 4)) == 0)})
print(json.dumps(out, indent=1))
json.dump(out, open('exact_stein_out.json', 'w'), indent=1)
