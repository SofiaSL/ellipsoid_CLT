#!/usr/bin/env python3
"""Independent Monte Carlo check of ROOT_C07's S_cav and R_cav (mixed fourth-moment differences)
for the retained-intercept rows eps(Q,1) vs eps(G,1), d=3, with a generic PSD M on Sym_0,
generic symmetric X, generic barB (t=<barB,X>, b=P_Sym0 barB)."""
import os
os.environ.setdefault('OMP_NUM_THREADS', '8')
import numpy as np, json
rng = np.random.default_rng(11)
d = 3
def onb_sym0(d):
    idx = [(i, j) for i in range(d) for j in range(i, d)]
    Bs = []
    for (i, j) in idx:
        E = np.zeros((d, d))
        if i == j: E[i, i] = 1
        else: E[i, j] = E[j, i] = 1/np.sqrt(2)
        Bs.append(E.reshape(-1))
    Bs = np.array(Bs); I = np.eye(d).reshape(-1)/np.sqrt(d)
    P = Bs - np.outer(Bs @ I, I)
    _, _, Vt = np.linalg.svd(P, full_matrices=False)
    return Vt[:len(idx)-1].reshape(-1, d, d)
E = onb_sym0(d); n = len(E)
Z = rng.standard_normal((d, d)); X = (Z + Z.T)/2 + 1.5*np.eye(d)
A = rng.standard_normal((n, n)); M = A @ A.T/n
Z = rng.standard_normal((d, d)); barB = 0.4*(Z + Z.T)/2
t = np.sum(barB*X)
bvec = np.einsum('kab,ab->k', E, barB)           # b in the E-basis
Ecoef = lambda Y: np.einsum('kab,...ab->...k', E, Y)
def stats(Bsamp):
    r = np.einsum('nab,ab->n', Bsamp, X) - t
    D0 = Ecoef(Bsamp) - bvec
    qd = np.einsum('nj,jk,nk->n', D0, M, D0)
    return r, qd
reps, N = 40, 250000
acc = []
for rep in range(reps):
    g = rng.standard_normal((N, d))
    Q = (np.einsum('na,nb->nab', g, g) - np.eye(d))/np.sqrt(2)
    Z = rng.standard_normal((N, d, d)); G = (Z + Z.transpose(0, 2, 1))/2
    rQ, qQ = stats(Q); rG, qG = stats(G)
    acc.append([np.mean(rQ**2*qQ) - np.mean(rG**2*qG), np.mean(rQ**4) - np.mean(rG**4)])
acc = np.array(acc)
# formulas
Mcal = np.einsum('jk,jab,kbc->ac', M, E, E)        # sum_jk M_jk E_j E_k
S_formula = (8*np.trace(X @ X @ Mcal) + 4*np.einsum('jk,ab,jbc,cd,kda->', M, X, E, X, E)
             - 4*np.sqrt(2)*t*np.trace(X @ Mcal)
             - 4*np.sqrt(2)*np.trace(X @ X @ np.einsum('k,kab->ab', M @ bvec, E)))
R_formula = 12*np.trace(np.linalg.matrix_power(X, 4)) - 8*np.sqrt(2)*t*np.trace(np.linalg.matrix_power(X, 3))
res = {'S_cav_mc': float(acc[:, 0].mean()), 'S_cav_mc_se': float(acc[:, 0].std(ddof=1)/np.sqrt(reps)),
       'S_cav_formula_ROOT_C07': float(S_formula),
       'R_cav_mc': float(acc[:, 1].mean()), 'R_cav_mc_se': float(acc[:, 1].std(ddof=1)/np.sqrt(reps)),
       'R_cav_formula_ROOT_C07': float(R_formula), 'N_total': reps*N, 'seed': 11, 'd': d}
print(json.dumps(res, indent=1))
json.dump(res, open('scav_check_results.json', 'w'), indent=1)
