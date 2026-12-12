# WP00: numerical sanity checks (floating point, NOT certificates) of FND-C005..C011 and of the
# new ergodic-shadow bound (WP00-L2): sum_j ||X_f^j - U||^2 <= ||W_0-W_*||^2/2, X_f^j=(Pi|W_j|+B)/2.
import numpy as np, cvxpy as cp, json, sys
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
d = 6; p = d*(d+1)//2; m = 12
iu = np.triu_indices(d)
w = np.where(iu[0] == iu[1], 1.0, np.sqrt(2.0))
def svec(X): return X[iu]*w
def smat(v):
    X = np.zeros((d, d)); X[iu] = v/w; return X + np.triu(X, 1).T
H = [ (lambda Z: (Z+Z.T)/2)(rng.standard_normal((d, d))) for _ in range(m-1)]
E = np.array([svec(h) for h in H]).T                      # p x (m-1), spans T
Sb = np.linalg.qr(np.column_stack([E, svec(np.eye(d))]))[0]  # orthonormal basis of S = T + R I
Pi = Sb @ Sb.T; Qm = np.eye(p) - Pi
PE = np.linalg.qr(E)[0]; PL = np.eye(p) - PE @ PE.T
PLI = PL @ svec(np.eye(d)); Yv = d*PLI/(PLI @ PLI); Y = smat(Yv)
# exact tau via SDP (dual form min <Y,Z>, Z in S cap PSD, Tr Z = 1)
X = cp.Variable((d, d), symmetric=True); t = cp.Variable()
cons = [cp.trace(X) == d, X - t*np.eye(d) >> 0] + [cp.trace(h @ X) == 0 for h in H]
cp.Problem(cp.Maximize(t), cons).solve(solver=cp.CLARABEL, tol_gap_abs=1e-11, tol_gap_rel=1e-11, tol_feas=1e-11)
tau = t.value
def projK(Bm):
    Xv = cp.Variable((d, d), symmetric=True)
    c2 = [Xv >> 0] + [cp.trace(smat(Qm[:, j]) @ Xv) == 0 for j in range(0)]
    # enforce X in S via Q svec(X) = 0 using an orthonormal basis of S^perp
    Sp = np.linalg.svd(Qm)[0][:, :p - Sb.shape[1]]
    c2 = [Xv >> 0] + [cp.trace(smat(Sp[:, j]) @ Xv) == 0 for j in range(Sp.shape[1])]
    cp.Problem(cp.Minimize(cp.sum_squares(Xv - Bm)), c2).solve(solver=cp.CLARABEL, tol_gap_abs=1e-12, tol_gap_rel=1e-12, tol_feas=1e-12)
    return Xv.value
def eig_parts(W):
    lam, V = np.linalg.eigh(W)
    return (V*np.maximum(lam, 0))@V.T, (V*np.abs(lam))@V.T
report = {"d": d, "m": m, "tau_sdp": tau, "lambda_min(Y)": float(np.linalg.eigvalsh(Y)[0]), "queries": []}
for s in [tau - 0.3, tau - 0.02, tau + 0.02, tau + 0.3]:
    B = s*np.eye(d) - Y
    U = projK(B)
    nB = np.linalg.norm(B); D0 = 0 + np.sqrt(nB**2 + (np.sqrt(d)*nB - np.trace(B))**2)
    W = np.zeros((d, d)); Xf_sum = np.zeros((d, d)); viol = {"resid": 0, "shadow": 0, "ergodic": 0, "cert": 0, "identity": 0.0}
    sumXf2 = 0.0; rprev = np.inf; mono = True
    K = 20000
    for k in range(K):
        P, A = eig_parts(W)
        Qabs = smat(Qm @ svec(A))
        Wn = 0.5*(W + B - Qabs)
        r = W - Wn; nr = np.linalg.norm(r)
        if nr > rprev + 1e-12: mono = False
        rprev = nr
        Xf = smat(0.5*(Pi @ svec(A))) + 0.5*B
        # identities V004
        viol["identity"] = max(viol["identity"], np.linalg.norm(smat(Qm@svec(P)) - smat(Qm@svec(r))),
                               np.linalg.norm(smat(Pi@svec(W)) - B - 2*smat(Pi@svec(r))), np.linalg.norm(Xf - (P - r)))
        Xf_sum += Xf; sumXf2 += np.linalg.norm(Xf - U)**2
        if nr > D0/np.sqrt(k+1) + 1e-9: viol["resid"] += 1
        if np.linalg.norm(P - U) > 3*D0*(k+1)**-0.25 + 1e-7: viol["shadow"] += 1
        if np.linalg.norm(Xf_sum/(k+1) - U) > D0/np.sqrt(2*(k+1)) + 1e-7: viol["ergodic"] += 1
        # certificates FND-C009
        Xlo = Y - smat(Qm @ svec(W)); lower = np.linalg.eigvalsh(Xlo)[0]
        QP = smat(Qm @ svec(P)); rr = np.linalg.norm(QP, 2)
        upper = 1.0 if np.allclose(P, 0) else (np.sum(Y*P) + d*rr)/(np.trace(P) + d*rr)
        if lower > tau + 1e-7 or upper < tau - 1e-7: viol["cert"] += 1
        W = Wn
    P, A = eig_parts(W)
    nU = np.linalg.norm(U)
    q = {"s": s, "s-tau": s-tau, "D0": D0, "||U||": nU, "response_bounds_ok": bool((max(s-tau,0) <= nU + 1e-6) and (nU <= np.sqrt(d)*max(s-tau,0) + 1e-6)),
         "final ||P_K-U||": np.linalg.norm(P-U), "final ergodic err": np.linalg.norm(Xf_sum/K - U),
         "sum_j ||Xf_j-U||^2": sumXf2, "bound D0^2/2": D0**2/2, "residual_monotone": mono,
         "violations": viol, "final lower/upper": [lower, upper]}
    if nU > 1e-6:
        q["bracket C010 [s-||U||op, s-||U||F^2/TrU]"] = [s - np.linalg.norm(U, 2), s - nU**2/np.trace(U)]
    report["queries"].append(q)
print(json.dumps(report, indent=1, default=float))
