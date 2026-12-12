#!/usr/bin/env python3
"""Exact frame cumulants involving the trace direction eta_i=L_i(I)=|u_i|^2-1,
in the L-normalization L_i(A)=<u_i u_i^T - I/d, A>, u_i=sqrt(m/d)U_i.
Derived from the general-test Weingarten tensors (weingarten_frame.py) by substituting I."""
import sys, json
import sympy as sp
sys.path.insert(0, '.')
import weingarten_frame as W
m = W.m
d = sp.Symbol('d', positive=True)

def subst_identity(poly, idnames):
    out = {}
    for k, v in poly.items():
        coef = v; words = []
        for w in k:
            w2 = tuple(x for x in w if x not in idnames)
            if len(w2) == 0:
                coef = coef * d
            else:
                words.append(W.canon_word(w2))
        kk = tuple(sorted(words))
        out[kk] = out.get(kk, 0) + coef
    return out

def traceless(poly):
    return {k: v for k, v in poly.items() if all(len(w) > 1 for w in k)}

def L_cumulant(names, cols, idnames):
    k = len(names)
    pol = W.cumulant(names, cols)
    pol = subst_identity(pol, idnames)
    pol = traceless(pol)   # remaining (non-identity) tests are traceless
    return {kk: sp.factor(sp.simplify(v * (m/d)**k)) for kk, v in pol.items() if sp.simplify(v) != 0}

cases = {
 'Var(eta_i)': (('I','I'), (0,0)),
 'Cov(eta_i,eta_j)': (('I','I'), (0,1)),
 'k3(eta,eta,eta) same': (('I','I','I'), (0,0,0)),
 'k3(eta,B,C) same': (('I','B','C'), (0,0,0)),
 'k3(B,C,D) same [L-normalized]': (('B','C','D'), (0,0,0)),
 'k21(eta,eta|eta)': (('I','I','I'), (0,0,1)),
 'k21(B,C|eta)': (('B','C','I'), (0,0,1)),
 'k21(eta,B|C)': (('I','B','C'), (0,0,1)),
 'k4(eta^4) same': (('I','I','I','I'), (0,0,0,0)),
 'k4(eta,eta,B,C) same': (('I','I','B','C'), (0,0,0,0)),
 'k4(eta,B,C,D) same': (('I','B','C','D'), (0,0,0,0)),
 'k22(eta,eta|eta,eta)': (('I','I','I','I'), (0,0,1,1)),
 'k22(eta,eta|B,C)': (('I','I','B','C'), (0,0,1,1)),
 'k22(eta,B|eta,C)': (('I','B','I','C'), (0,0,1,1)),
 'k22(eta,B|C,D)': (('I','B','C','D'), (0,0,1,1)),
}
res = {}
for name, (names, cols) in cases.items():
    idn = {'I'}
    pol = L_cumulant(names, cols, idn)
    res[name] = W.show(pol)
    lead = {}
    for kk, v in pol.items():
        # leading behavior for m = d^2/4 as d -> oo
        vv = sp.simplify(v.subs(m, d**2/4))
        lead['*'.join('Tr(' + ''.join(w) + ')' for w in kk) if kk else '1'] = str(sp.limit(vv * d**sp.Integer(0), d, sp.oo)) if False else str(sp.series(vv, d, sp.oo, 2).removeO() if vv != 0 else 0)
    res[name + ' [m=d^2/4, large d]'] = lead
json.dump(res, open('trace_sector_results.json', 'w'), indent=1)
for k, v in res.items():
    print(k, v)
