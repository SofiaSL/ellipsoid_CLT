"""High-precision (mpmath, 40 digits) re-evaluation of the projected gradient and objective at the
float64 polished corrected-Hessian iterate, to bound float64 rounding in the certificate.
The instance data are the float64 rows Fq (taken as exact dyadic rationals); X is projected to
Tr X = d exactly in high precision before evaluation.  Certificate (exact arithmetic up to 40-digit
rounding): F* - F(x) <= ||P_e grad F(x)||^2/(2 mu_ridge).  Usage: python3 mp_check.py d ai a k"""
import sys, json, math, time
import numpy as np
import mpmath as mp
import rerun as RR
import ellcore as ec
import endpoint_fixed as EF

mp.mp.dps = 40


def main(d, ai, a, k):
    t0 = time.time()
    cd, m, G, Fq = RR.build(d, ai, a, k)
    beta, lam_, mu = d ** 2, 1.0, d ** -4.0
    inst = ec.TraceInstance(cd, Fq, need_complement=False)
    o = ec.fap_margin(inst, 1e-3 / (ec.C_STAR * d), time_limit=600)
    s = EF.solve_endpoint(cd, Fq, beta, lam_, mu, X0=o['X_best'])
    x, acc = RR.polish(cd, Fq, cd.svec(s['X']), beta, lam_, mu)
    cf = RR.certify(cd, Fq, G, x, beta, lam_, mu)
    p = cd.p
    iu0, iu1 = cd.iu
    w = [mp.mpf(1) if iu0[j] == iu1[j] else mp.sqrt(2) for j in range(p)]
    xm = [mp.mpf(float(v)) for v in x]
    # exact trace projection: diag entries are x_j (weight 1); shift diagonal uniformly
    diag = [j for j in range(p) if iu0[j] == iu1[j]]
    tr = mp.fsum(xm[j] for j in diag)
    for j in diag:
        xm[j] += (d - tr) / d
    X = mp.matrix(d, d)
    for j in range(p):
        X[iu0[j], iu1[j]] = xm[j] / w[j]; X[iu1[j], iu0[j]] = xm[j] / w[j]
    lam, V = mp.eigsy(X)
    lam = [lam[i] for i in range(d)]
    l0 = min(lam)
    gexp = [mp.exp(-beta * (li - l0)) for li in lam]
    T = mp.fsum(gexp); wt = [gi / T for gi in gexp]
    smin = l0 - mp.log(T) / beta
    Gm = V * mp.diag(wt) * V.T
    gs = [Gm[iu0[j], iu1[j]] * w[j] for j in range(p)]
    Fqm = np.array([[mp.mpf(float(v)) for v in row] for row in Fq], dtype=object)
    xo = np.array(xm, dtype=object)
    rq = Fqm.dot(xo)
    rbar = mp.fsum(rq) / m
    r = rq - rbar                                  # centered residuals (optimal z eliminated)
    colmean = np.array([mp.fsum(Fqm[:, j]) / m for j in range(p)], dtype=object)
    pen_grad = Fqm.T.dot(r) - colmean * mp.fsum(r)  # = Fc^T r ; second term vanishes up to rounding
    xI = [mp.mpf(1) if iu0[j] == iu1[j] else mp.mpf(0) for j in range(p)]
    g = [gs[j] - mu * (xo[j] - xI[j]) - pen_grad[j] / lam_ for j in range(p)]
    ev = [xI[j] / mp.sqrt(d) for j in range(p)]
    ge = mp.fsum(g[j] * ev[j] for j in range(p))
    pg = [g[j] - ge * ev[j] for j in range(p)]
    npg = mp.sqrt(mp.fsum(v * v for v in pg))
    Fval = smin - mp.mpf(mu) / 2 * mp.fsum((xo[j] - xI[j]) ** 2 for j in range(p)) - mp.fsum(v * v for v in r) / (2 * lam_)
    eps = npg ** 2 / (2 * mp.mpf(mu))
    return dict(d=d, alpha=RR.ALPHAS[ai], angle=a, radial=k, digits=mp.mp.dps,
                float64_proj_grad=cf['proj_grad_norm'], mp_proj_grad=float(npg),
                float64_V=cf['V'], mp_V=float(Fval), mp_minus_float_V=float(Fval - cf['V']),
                mp_obj_err_bound=float(eps), mp_d_obj_err_bound=float(d * eps),
                mp_X_frob_err_bound=float(npg / mu), seconds=time.time() - t0)


if __name__ == '__main__':
    print(json.dumps(main(*map(int, sys.argv[1:5]))))
