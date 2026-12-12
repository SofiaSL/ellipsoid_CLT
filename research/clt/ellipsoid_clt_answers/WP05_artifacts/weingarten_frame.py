#!/usr/bin/env python3
"""
WP05 / Q05.1-Q05.2: exact Haar-orthogonal (Weingarten) computation of the joint
cumulants of the Stiefel frame quadratic forms, symbolic in m, with arbitrary
(noncommuting, not necessarily traceless) symmetric test matrices.

Conventions (agenda U-C014/U-C016):
  G is d x m standard Gaussian, U=(G G^T)^(-1/2) G (Haar row-Stiefel),
  u_i = sqrt(m/d) U_i,  E_i = u_i u_i^T - I/d,  L_i(A) = <E_i,A>.
  U_i are the first d coordinates of column i of a Haar O(m) matrix, so
  x_A(i) := U_i^T A U_i = z_i^T (A (+) 0) z_i with z_i a Haar O(m) column.
  kappa(L_{i1}(A1),...,L_{ik}(Ak)) = (m/d)^k kappa(x_{A1}(i1),...,x_{Ak}(ik)).
  Normalized traceless test (U-C016): X_i(B) = sqrt(m(m+2)/2) x_B(i).

Method: E[prod O_{r_k c_k}] = sum_{p,q} delta_p(r) delta_q(c) Wg(p,q), with Wg the
orthogonal Weingarten function, computed here as a class function of the coset type
of (p,q) by solving the Gram system symbolically in m. This is independent of the
conditional-sphere derivation used in U-C016.

Trace invariants are represented exactly as labels: a monomial is a sorted tuple of
words (cyclic words up to rotation and reversal, since the tests are symmetric).
"""
import itertools, functools, sys, json
import sympy as sp

m = sp.Symbol('m', positive=True)

# ---------------------------------------------------------------- pairings
def pairings(points):
    points = list(points)
    if not points:
        yield ()
        return
    a = points[0]
    for i in range(1, len(points)):
        b = points[i]
        rest = points[1:i] + points[i+1:]
        for r in pairings(rest):
            yield ((a, b),) + r

def partner_map(p):
    d = {}
    for a, b in p:
        d[a] = b; d[b] = a
    return d

def coset_type(p, q):
    """Half-lengths of the cycles of the union of two perfect matchings."""
    P, Q = partner_map(p), partner_map(q)
    seen = set(); typ = []
    for s in P:
        if s in seen: continue
        L = 0; x = s
        while True:
            seen.add(x); y = P[x]; seen.add(y); L += 1
            x = Q[y]
            if x == s: break
        typ.append(L)
    return tuple(sorted(typ, reverse=True))

def partitions_of(n, maxpart=None):
    if maxpart is None: maxpart = n
    if n == 0:
        yield (); return
    for k in range(min(n, maxpart), 0, -1):
        for r in partitions_of(n-k, k):
            yield (k,) + r

@functools.lru_cache(None)
def weingarten_class(n):
    """Return dict coset_type -> Wg value (rational function of m) for O(m), 2n points."""
    pts = list(range(2*n))
    Ps = list(pairings(pts))
    e = tuple((2*k, 2*k+1) for k in range(n))
    types = list(partitions_of(n))
    w = {t: sp.Symbol('w_' + '_'.join(map(str, t))) for t in types}
    eqs = []
    reps = {}
    for p in Ps:
        t = coset_type(p, e)
        reps.setdefault(t, p)
    for t, p in reps.items():
        expr = 0
        for q in Ps:
            expr += m**len(coset_type(p, q)) * w[coset_type(q, e)]
        eqs.append(sp.Eq(expr, 1 if p == e else 0))
    sol = sp.solve(eqs, list(w.values()), dict=True)[0]
    return {t: sp.factor(sol[w[t]]) for t in types}

# ---------------------------------------------------------------- trace labels
def canon_word(word):
    word = tuple(word)
    n = len(word)
    cands = []
    for s in (word, tuple(reversed(word))):
        for r in range(n):
            cands.append(s[r:] + s[:r])
    return min(cands)

def contract_label(names, p):
    """names[k] is the matrix in slots (2k,2k+1).  Return canonical monomial."""
    P = partner_map(p)
    n = len(names)
    used = [False]*n
    words = []
    for k0 in range(n):
        if used[k0]: continue
        word = []
        k = k0; enter_first = True
        while True:
            used[k] = True
            word.append(names[k])
            exit_slot = 2*k+1 if enter_first else 2*k
            t = P[exit_slot]
            k = t // 2
            enter_first = (t % 2 == 0)
            if k == k0 and t == 2*k0:
                break
            if used[k]:
                # returned to start via the other slot (only happens if traversal closes)
                break
        words.append(canon_word(word))
    return tuple(sorted(words))

def poly_add(a, b, c=1):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) + c*v
    return out

def poly_mul(a, b):
    out = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = tuple(sorted(k1 + k2))
            out[k] = out.get(k, 0) + v1*v2
    return out

def poly_simplify(a):
    out = {}
    for k, v in a.items():
        v = sp.factor(sp.together(v))
        if v != 0:
            out[k] = v
    return out

# ---------------------------------------------------------------- moments
@functools.lru_cache(None)
def moment(names, cols):
    """E[prod_k z_{cols[k]}^T A_{names[k]} z_{cols[k]}], z_c columns of Haar O(m).
    names, cols are tuples. Returns polynomial dict in trace labels."""
    n = len(names)
    if n == 0:
        return {(): sp.Integer(1)}
    W = weingarten_class(n)
    pts = list(range(2*n))
    Ps = list(pairings(pts))
    colslot = [cols[k//2] for k in pts]
    compat = [q for q in Ps if all(colslot[a] == colslot[b] for a, b in q)]
    out = {}
    for p in Ps:
        coef = 0
        for q in compat:
            coef += W[coset_type(p, q)]
        coef = sp.together(coef)
        if coef == 0: continue
        lab = contract_label(names, p)
        out[lab] = out.get(lab, 0) + coef
    return poly_simplify(out)

def set_partitions(s):
    s = list(s)
    if not s:
        yield []
        return
    first = s[0]
    for part in set_partitions(s[1:]):
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i+1:]
        yield [[first]] + part

def cumulant(names, cols):
    k = len(names)
    out = {}
    for part in set_partitions(list(range(k))):
        b = len(part)
        c = (-1)**(b-1) * sp.factorial(b-1)
        prod = {(): sp.Integer(1)}
        for blk in part:
            prod = poly_mul(prod, moment(tuple(names[i] for i in blk), tuple(cols[i] for i in blk)))
        out = poly_add(out, prod, c)
    return poly_simplify(out)

def drop_traces(poly):
    """Restrict to traceless tests: drop monomials containing a length-1 word."""
    return {k: v for k, v in poly.items() if all(len(w) > 1 for w in k)}

def show(poly):
    return {'*'.join('Tr(' + ''.join(w) + ')' for w in k) if k else '1': str(sp.factor(v)) for k, v in sorted(poly.items())}

# ---------------------------------------------------------------- supplied formulas
def supplied_C4_C22():
    Dm = (m-1)*(m+1)*(m+4)*(m+6)
    P = {(('A','B'),('C','D')): 1}
    Q = {(('A','C'),('B','D')): 1, (('A','D'),('B','C')): 1}
    U = {(canon_word('ABCD'),): 1, (canon_word('ABDC'),): 1}
    V = {(canon_word('ACBD'),): 1}
    def comb(*terms):
        out = {}
        for c, pol in terms:
            out = poly_add(out, pol, c)
        return out
    C4 = comb((4*m*(m+2)/((m+4)*(m+6)), U), (4*m*(m+2)/((m+4)*(m+6)), V),
              (-8*(m+3)/((m+4)*(m+6)), P), (-8*(m+3)/((m+4)*(m+6)), Q))
    C22 = comb((8*(m**2+5*m+3)/Dm, P), (2*(m**3-4*m**2-20*m-12)/((m-1)*Dm), Q),
               (-4*m*(m+2)*(m+3)/Dm, U), (12*m*(m+2)/Dm, V))
    return poly_simplify(C4), poly_simplify(C22)

def scale(poly, c):
    return poly_simplify({k: v*c for k, v in poly.items()})

def diff_zero(a, b):
    d = poly_add(a, b, -1)
    return all(sp.simplify(v) == 0 for v in d.values()), poly_simplify(d)

if __name__ == '__main__':
    results = {}
    for n in range(1, 5):
        results['Wg_n%d' % n] = {str(t): str(v) for t, v in weingarten_class(n).items()}
    N = m*(m+2)/2  # (sqrt(m(m+2)/2))^2 : normalization factor per pair of tests
    names = ('A', 'B', 'C', 'D')
    # same-column and two-column fourth cumulants, general tests
    k4 = cumulant(names, (0, 0, 0, 0))
    k22 = cumulant(names, (0, 0, 1, 1))
    k31 = cumulant(names, (0, 0, 0, 1))
    k211 = cumulant(names, (0, 0, 1, 2))
    k1111 = cumulant(names, (0, 1, 2, 3))
    C4s, C22s = supplied_C4_C22()
    C4w = scale(drop_traces(k4), N**2)
    C22w = scale(drop_traces(k22), N**2)
    ok4, d4 = diff_zero(C4w, C4s)
    ok22, d22 = diff_zero(C22w, C22s)
    results['check_C4_traceless_matches_U-C016'] = ok4
    results['check_C22_traceless_matches_U-C016'] = ok22
    results['C4_traceless_weingarten'] = show(C4w)
    results['C22_traceless_weingarten'] = show(C22w)
    # row-sum identities, traceless, nonidentical tests
    C31w = scale(drop_traces(k31), N**2)
    C211w = scale(drop_traces(k211), N**2)
    C1111w = scale(drop_traces(k1111), N**2)
    ok31, _ = diff_zero(C31w, scale(C4w, -1/(m-1)))
    def C22pair(a, b, c, d_):
        # C22 with (a,b) on one column and (c,d) on the other
        return scale(drop_traces(cumulant((a, b, c, d_), (0, 0, 1, 1))), N**2)
    rhs211 = scale(poly_add(scale(C4w, 1/(m-1)), C22w, -1), 1/(m-2))
    ok211, _ = diff_zero(C211w, rhs211)
    s22 = poly_add(poly_add(C22pair('A','B','C','D'), C22pair('A','C','B','D')), C22pair('A','D','B','C'))
    rhs1111 = scale(poly_add(s22, scale(C4w, -3/(m-1))), 1/((m-2)*(m-3)))
    ok1111, _ = diff_zero(C1111w, rhs1111)
    results['check_C31=-C4/(m-1)'] = ok31
    results['check_C211'] = ok211
    results['check_C1111'] = ok1111
    # same identities for GENERAL (non-traceless) tests, using L_i = (m/d) x  (shift-invariant cumulants)
    ok31g, _ = diff_zero(k31, scale(k4, -1/(m-1)))
    k22_pairs = [cumulant(t, (0, 0, 1, 1)) for t in [('A','B','C','D'), ('A','C','B','D'), ('A','D','B','C')]]
    ok211g, _ = diff_zero(k211, scale(poly_add(scale(k4, 1/(m-1)), k22, -1), 1/(m-2)))
    s22g = poly_add(poly_add(k22_pairs[0], k22_pairs[1]), k22_pairs[2])
    ok1111g, _ = diff_zero(k1111, scale(poly_add(s22g, scale(k4, -3/(m-1))), 1/((m-2)*(m-3))))
    results['check_general_tests_C31'] = ok31g
    results['check_general_tests_C211'] = ok211g
    results['check_general_tests_C1111'] = ok1111g
    # general-test tensors of the raw x variables (multiply by (m/d)^4 for L_i)
    results['kappa4_x_same_column_general_tests'] = show(k4)
    results['kappa22_x_two_column_general_tests'] = show(k22)
    # order 2 and 3
    k2 = cumulant(('A', 'B'), (0, 0)); k11 = cumulant(('A', 'B'), (0, 1))
    k3 = cumulant(('A', 'B', 'C'), (0, 0, 0)); k21 = cumulant(('A', 'B', 'C'), (0, 0, 1)); k111 = cumulant(('A', 'B', 'C'), (0, 1, 2))
    results['kappa2_x_same'] = show(k2); results['kappa11_x_cross'] = show(k11)
    results['kappa3_x_same'] = show(k3); results['kappa21_x'] = show(k21); results['kappa111_x'] = show(k111)
    results['check_C11=-C2/(m-1)'] = diff_zero(k11, scale(k2, -1/(m-1)))[0]
    results['check_C21=-C3/(m-1)'] = diff_zero(k21, scale(k3, -1/(m-1)))[0]
    results['check_C111=2C3/((m-1)(m-2))'] = diff_zero(k111, scale(k3, 2/((m-1)*(m-2))))[0]
    # specializations: identical test B (traceless), and m=d=2
    def specialize_identical(poly):
        out = {}
        for k, v in poly.items():
            kk = tuple(sorted(tuple('B' for _ in w) for w in k))
            out[kk] = out.get(kk, 0) + v
        return poly_simplify(out)
    results['C4_identical_traceless'] = show(specialize_identical(C4w))
    results['C22_identical_traceless'] = show(specialize_identical(C22w))
    # m=2, B=diag(1,-1)/sqrt2: Tr(B^2)=1, Tr(B^4)=1/2
    def evalB(poly, mv):
        tot = 0
        vals = {2: sp.Integer(1), 4: sp.Rational(1, 2)}
        for k, v in poly.items():
            term = v.subs(m, mv)
            for w in k:
                term *= vals[len(w)]
            tot += term
        return sp.nsimplify(tot)
    results['m=d=2_C4'] = str(evalB(specialize_identical(C4w), 2))
    results['m=d=2_C22'] = str(evalB(specialize_identical(C22w), 2))
    # Gaussian limit of C4: expected 4(U+V)
    results['C4_m_to_infinity'] = {kk: str(sp.limit(sp.sympify(v, locals={'m': m}), m, sp.oo)) for kk, v in show(C4w).items()}
    results['C22_leading_order_in_1/m'] = {kk: str(sp.series(sp.sympify(v, locals={'m': m}), m, sp.oo, 3).removeO()) for kk, v in show(C22w).items()}
    json.dump(results, open(sys.argv[1] if len(sys.argv) > 1 else 'weingarten_results.json', 'w'), indent=1)
    for k, v in results.items():
        if k.startswith('check') or k.startswith('m=d'):
            print(k, v)
