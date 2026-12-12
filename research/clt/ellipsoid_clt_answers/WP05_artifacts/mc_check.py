#!/usr/bin/env python3
"""Independent Monte Carlo check of the exact frame cumulants (general, noncommuting,
non-traceless tests) at small d.  U=(G G^T)^(-1/2) G computed numerically from Gaussian G."""
import os, sys, json
os.environ.setdefault('OMP_NUM_THREADS', '8')
import numpy as np, sympy as sp
sys.path.insert(0, '.')
import weingarten_frame as W

def exact_value(poly, mats, mval):
    tot = 0.0
    for k, v in poly.items():
        term = float(v.subs(W.m, mval))
        for w in k:
            P = np.eye(mats['A'].shape[0])
            for ch in w: P = P @ mats[ch]
            term *= np.trace(P)
        tot += term
    return tot

def frames(rng, N, d, m):
    G = rng.standard_normal((N, d, m))
    S = G @ G.transpose(0, 2, 1)
    w, V = np.linalg.eigh(S)
    Sinvh = (V / np.sqrt(w)[:, None, :]) @ V.transpose(0, 2, 1)
    return Sinvh @ G

def joint_cum4(Y):  # Y: list of 4 arrays (samples)
    Y = [y - y.mean() for y in Y]
    E = lambda *a: np.mean(np.prod(a, axis=0))
    return E(*Y) - E(Y[0], Y[1])*E(Y[2], Y[3]) - E(Y[0], Y[2])*E(Y[1], Y[3]) - E(Y[0], Y[3])*E(Y[1], Y[2])

def joint_cum3(Y):
    Y = [y - y.mean() for y in Y]
    return np.mean(Y[0]*Y[1]*Y[2])

if __name__ == '__main__':
    rng = np.random.default_rng(20261208)
    d = 3
    mats = {}
    for ch in 'ABCD':
        Z = rng.integers(-2, 3, size=(d, d)).astype(float)
        mats[ch] = (Z + Z.T) / 2
    k4 = W.cumulant(('A', 'B', 'C', 'D'), (0, 0, 0, 0))
    k22 = W.cumulant(('A', 'B', 'C', 'D'), (0, 0, 1, 1))
    k3 = W.cumulant(('A', 'B', 'C'), (0, 0, 0))
    k21 = W.cumulant(('A', 'B', 'C'), (0, 0, 1))
    out = {'d': d, 'mats': {k: v.tolist() for k, v in mats.items()}, 'seed': 20261208, 'runs': []}
    for mval in (4, 6):
        reps, N = 20, 500000
        est = {'k4': [], 'k22': [], 'k3': [], 'k21': []}
        for r in range(reps):
            U = frames(rng, N, d, mval)
            x = {ch: np.einsum('nai,ab,nbi->ni', U[:, :, :2], mats[ch], U[:, :, :2]) for ch in 'ABCD'}
            est['k4'].append(joint_cum4([x['A'][:, 0], x['B'][:, 0], x['C'][:, 0], x['D'][:, 0]]))
            est['k22'].append(joint_cum4([x['A'][:, 0], x['B'][:, 0], x['C'][:, 1], x['D'][:, 1]]))
            est['k3'].append(joint_cum3([x['A'][:, 0], x['B'][:, 0], x['C'][:, 0]]))
            est['k21'].append(joint_cum3([x['A'][:, 0], x['B'][:, 0], x['C'][:, 1]]))
        row = {'m': mval, 'N_total': reps*N}
        for key, poly in (('k4', k4), ('k22', k22), ('k3', k3), ('k21', k21)):
            a = np.array(est[key])
            row[key] = {'exact': exact_value(poly, mats, mval), 'mc_mean': float(a.mean()),
                        'mc_stderr': float(a.std(ddof=1)/np.sqrt(len(a)))}
            row[key]['z_score'] = (row[key]['mc_mean'] - row[key]['exact'])/row[key]['mc_stderr']
        out['runs'].append(row)
        print(json.dumps(row, indent=1))
    json.dump(out, open('mc_check_results.json', 'w'), indent=1)
