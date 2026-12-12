#!/usr/bin/env python3
"""(1) Symbolic check of U-C005/U-C006 (signed-row cumulant differences up to order 8, from ROOT_C03).
(2) Two-triangle diagnostic spectrum.  (3) d-scaling of trace invariants for response-like
directions.  (4) Isotropic-decoupled heuristic for the resummed one-boundary contraction S_cav/q."""
import os
os.environ.setdefault('OMP_NUM_THREADS', '8')
import json, numpy as np, sympy as sp

out = {}
# (1) generating-function identity, B diagonal with symbolic power sums
t, a = sp.symbols('t a')
p = sp.symbols('p1:9')  # p_k = Tr(B^k)
K = -t*p[0]/sp.sqrt(2) + sum(sp.Rational(1, 2)*(sp.sqrt(2)*t)**k*p[k-1]/k for k in range(1, 9))
K = sp.expand(K)
Keven = sp.expand((K + K.subs(t, -t))/2); Kodd = sp.expand((K - K.subs(t, -t))/2)
DeltaK = Keven - p[1]*t**2/2 + sp.log(sp.cosh(a*t + Kodd)) - sp.log(sp.cosh(a*t))
ser = sp.series(DeltaK, t, 0, 9).removeO()
cum = {k: sp.simplify(sp.factorial(k)*ser.coeff(t, k)) for k in range(2, 9)}
out['Delta_kappa_signed_row'] = {str(k): str(sp.expand(v)) for k, v in cum.items()}
claimed4 = 12*p[3] + 8*sp.sqrt(2)*a*p[2]
claimed6 = 480*p[5] + 80*p[2]**2 + 288*sp.sqrt(2)*a*p[4] - 80*sp.sqrt(2)*a**3*p[2]
out['U-C005_kappa4_ok'] = sp.simplify(cum[4] - claimed4) == 0
out['U-C006_kappa6_ok'] = sp.simplify(cum[6] - claimed6) == 0
print('kappa4 ok', out['U-C005_kappa4_ok'], 'kappa6 ok', out['U-C006_kappa6_ok'])
print('Delta kappa8 =', sp.expand(cum[8]))

# (2) diagnostic: d/3 eigenvalues sqrt(2/d), 2d/3 eigenvalues -1/sqrt(2d)
dd = sp.Symbol('d', positive=True)
lam1, lam2 = sp.sqrt(2/dd), -1/sp.sqrt(2*dd)
tr = lambda k: sp.simplify(dd/3*lam1**k + 2*dd/3*lam2**k)
out['diagnostic'] = {'TrB': str(tr(1)), 'TrB2': str(tr(2)), 'TrB3': str(tr(3)), '(TrB3)^2': str(sp.simplify(tr(3)**2)),
                     'TrB4': str(tr(4)), 'TrB6': str(tr(6)), 'opnorm': str(lam1)}
print(out['diagnostic'])

# (3) scaling of normalized traces for response-like B (||B||_F=1, traceless)
rng = np.random.default_rng(7)
def canon_gauss(d):
    Z = rng.standard_normal((d, d)); return (Z + Z.T)/2
rows = []
for d in (50, 100, 200, 400, 800):
    acc = {'goe': [], 'Gplus': []}
    for rep in range(6 if d <= 200 else 2):
        G = canon_gauss(d); w, V = np.linalg.eigh(G)
        for name, ev in (('goe', w), ('Gplus', np.maximum(w, 0))):
            x = ev - ev.mean(); x = x/np.sqrt((x**2).sum())
            acc[name].append([np.sum(x**3), np.sum(x**4), np.sum(x**6)])
    for name in acc:
        A = np.mean(np.array(acc[name]), axis=0)
        rows.append({'d': d, 'B': name, 'TrB3': A[0], 'TrB4': A[1], 'TrB6': A[2],
                     'sqrt(d)*TrB3': A[0]*np.sqrt(d), 'd*TrB4': A[1]*d, 'd^2*TrB6': A[2]*d*d,
                     'd*(TrB3)^2': d*A[0]**2})
out['trace_scaling'] = rows
for r in rows: print({k: (round(v, 4) if isinstance(v, float) else v) for k, v in r.items()})

# (4) heuristic S_cav/q with M = projector onto a Haar subspace N of Sym_0 (dim p-m), X = d G_+/Tr G_+
def onb_sym0(d):
    idx = [(i, j) for i in range(d) for j in range(i, d)]
    Bs = np.zeros((len(idx), d, d))
    for k, (i, j) in enumerate(idx):
        if i == j: Bs[k, i, i] = 1
        else: Bs[k, i, j] = Bs[k, j, i] = 1/np.sqrt(2)
    return Bs
heur = []
for d in (8, 12, 16, 24):
    p_ = d*(d+1)//2; m_ = p_//2; n = p_ - m_
    Bs = onb_sym0(d).reshape(p_, -1)
    I = np.eye(d).reshape(-1)/np.sqrt(d)
    vals = []
    for rep in range(4):
        R = rng.standard_normal((n, p_)) @ Bs           # random vectors in Sym (flattened)
        R = R - np.outer(R @ I, I)                      # project to Sym_0
        Qm, _ = np.linalg.qr(R.T)                       # columns: ONB of N (flattened)
        F = Qm.T.reshape(n, d, d)
        G = canon_gauss(d); w, V = np.linalg.eigh(G)
        X = (V*np.maximum(w, 0)) @ V.T; X = d*X/np.trace(X)
        Mcal = np.einsum('lab,lbc->ac', F, F)           # sum_l F_l^2
        XF = np.einsum('ab,lbc->lac', X, F)
        S4 = 8*np.trace(X @ X @ Mcal) + 4*np.einsum('lab,lba->', XF, XF)
        trXM = np.trace(X @ Mcal)
        m2 = np.trace(X @ X)/d
        vals.append([S4/n, 8*m2 + 4, trXM/n, m2])
    A = np.mean(np.array(vals), axis=0)
    heur.append({'d': d, 'dimN': n, 'S4_over_q': A[0], 'prediction_8m2+4': A[1], 'TrXcalM_over_q': A[2], 'm2': A[3]})
out['heuristic_isotropic_M'] = heur
for h in heur: print(h)
json.dump(out, open('sixth_and_powercount_results.json', 'w'), indent=1, default=float)
