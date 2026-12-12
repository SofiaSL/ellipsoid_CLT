#!/usr/bin/env python3
"""Q05.2: exchangeable zero-slot-sum arrays and the centered graph basis.
kappa_{i1..ik} (frame joint cumulant with fixed slot tests) depends only on the
partition ker(i).  Claim: kappa = sum_{pi without singletons} a_pi Delta_pi, where
Delta_pi(i) = prod_{B in pi} sum_k prod_{s in B} (delta_{i_s k} - 1/m).
Hence sum_i kappa_i R_i = sum_{pi} a_pi sum_{k_B} Rperp(i_s=k_{B(s)}), with
Rperp = R centered in every sample slot (P=I-11^T/m in each slot)."""
import itertools, json
import numpy as np, sympy as sp
m = sp.Symbol('m')

def ker(idx):
    blocks = {}
    for s, v in enumerate(idx):
        blocks.setdefault(v, []).append(s)
    return tuple(sorted(tuple(b) for b in blocks.values()))

def all_partitions(n):
    seen = set()
    for idx in itertools.product(range(n), repeat=n):
        seen.add(ker(idx))
    return sorted(seen)

def delta_pi_value(pi, idx, mm):
    # exact value of Delta_pi at index tuple idx, for symbolic/numeric m=mm, using only the pattern
    # sum_k prod_{s in B}(delta_{i_s k}-1/m): k ranges over the distinct labels present + (m - #labels) others
    labels = sorted(set(idx))
    val = 1
    for B in pi:
        tot = 0
        for k in labels:
            t = 1
            for s in B:
                t *= ((1 if idx[s] == k else 0) - 1/mm)
            tot += t
        tot += (mm - len(labels)) * (-1/mm)**len(B)
        val *= tot
    return sp.simplify(val)

def order4():
    C4, Cab, Cac, Cad = sp.symbols('C4 C22_12_34 C22_13_24 C22_14_23')
    pair_of = {((0, 1), (2, 3)): Cab, ((0, 2), (1, 3)): Cac, ((0, 3), (1, 2)): Cad}
    def c(pi):
        sizes = sorted(len(b) for b in pi)
        if sizes == [4]: return C4
        if sizes == [2, 2]: return pair_of[pi]
        if sizes == [1, 3]: return -C4/(m-1)
        if sizes == [1, 1, 2]:
            pb = [b for b in pi if len(b) == 2][0]
            rest = tuple(sorted(set(range(4)) - set(pb)))
            key = tuple(sorted((pb, rest)))
            return (C4/(m-1) - pair_of[key])/(m-2)
        if sizes == [1, 1, 1, 1]:
            return (Cab + Cac + Cad - 3*C4/(m-1))/((m-2)*(m-3))
    pis = all_partitions(4)
    basis = [((0, 1, 2, 3),), ((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    a = sp.symbols('a4 a_12_34 a_13_24 a_14_23')
    eqs = []
    rep = {pi: tuple(next(i for i, b in enumerate(pi) if s in b) for s in range(4)) for pi in pis}
    for pi in pis:
        idx = rep[pi]
        lhs = sum(ai*delta_pi_value(b, idx, m) for ai, b in zip(a, basis))
        eqs.append(sp.simplify(lhs - c(pi)))
    sol = sp.solve(eqs[:], a, dict=True)
    assert len(sol) == 1
    sol = sol[0]
    resid = [sp.simplify(e.subs(sol)) for e in eqs]
    return {str(k): str(sp.factor(v)) for k, v in sol.items()}, all(r == 0 for r in resid), c, basis, sol, (C4, Cab, Cac, Cad)

def order3():
    C3 = sp.Symbol('C3'); a3 = sp.Symbol('a3')
    vals = {3: C3, 2: -C3/(m-1), 1: 2*C3/((m-1)*(m-2))}
    pis = all_partitions(3); eqs = []
    for pi in pis:
        idx = tuple(next(i for i, b in enumerate(pi) if s in b) for s in range(3))
        eqs.append(sp.simplify(a3*delta_pi_value(((0, 1, 2),), idx, m) - vals[len(pi) if len(pi) != 2 else 2] if False else a3*delta_pi_value(((0, 1, 2),), idx, m) - {1: C3, 2: -C3/(m-1), 3: 2*C3/((m-1)*(m-2))}[len(pi)]))
    sol = sp.solve(eqs[0], a3)[0]
    return str(sp.factor(sol)), all(sp.simplify(e.subs(a3, sol)) == 0 for e in eqs)

def brute_force_check(mm=6, seed=1):
    rng = np.random.default_rng(seed)
    sol4, ok, c, basis, sol, syms = order4()
    vals = dict(zip(syms, rng.standard_normal(4)))
    R = rng.standard_normal((mm,)*4)
    # direct sum over all labels
    direct = 0.0
    for idx in itertools.product(range(mm), repeat=4):
        direct += float(c(ker(idx)).subs(vals).subs(m, mm)) * R[idx]
    # reduced: centered R
    P = np.eye(mm) - np.ones((mm, mm))/mm
    Rp = np.einsum('ai,bj,ck,dl,ijkl->abcd', P, P, P, P, R)
    av = {k: float(v.subs(vals).subs(m, mm)) for k, v in sol.items()}
    a4, a12, a13, a14 = [av[s] for s in sp.symbols('a4 a_12_34 a_13_24 a_14_23')]
    red = a4*sum(Rp[k, k, k, k] for k in range(mm))
    red += a12*np.einsum('kkll->', Rp) + a13*np.einsum('klkl->', Rp) + a14*np.einsum('kllk->', Rp)
    return direct, float(red)

if __name__ == '__main__':
    sol4, ok4, *_ = order4()
    a3, ok3 = order3()
    direct, red = brute_force_check()
    res = {'order4_coefficients': sol4, 'order4_basis_reproduces_all_15_patterns': ok4,
           'order3_a3': a3, 'order3_ok': ok3,
           'order2_a2': 'm*C2/(m-1)',
           'brute_force_m6': {'direct_sum_over_all_labels': direct, 'centered_basis_formula': red}}
    print(json.dumps(res, indent=1))
    json.dump(res, open('centered_basis_results.json', 'w'), indent=1)
