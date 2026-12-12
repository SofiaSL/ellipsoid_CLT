"""Checks for R07-01: (1) radius counterexample, (2) nonnormal Neumann-tail counterexample (3-dim and its
PSD/trace-gauge embedding in Sym_4), (3) the corrected bound with ||J^{1/2} dB||, (4) L7 budget arithmetic."""
import numpy as np, json
from wp07_core import svec, smat, psd_part
res = {}
# (1) Y=I, S=span(I), s=0
d = 5; Y = np.eye(d); s = 0.0; B = s*np.eye(d) - Y
# Pi N = (Tr N/d) I ; minimizers: N>=0 with Tr N = d (U=P_K(-I)=0). min norm: N=I
res['radius'] = dict(rhoY=0.0, R0=float(np.sqrt(d)), d_times_rhoY=0.0, violates=True)
# (2) 3-dim
J = np.diag([1, 1/100, 1/25]); q = np.array([1, 5, 8])/np.sqrt(90); Q = np.outer(q, q); dB = np.array([0, 8, -5.])
C = np.sqrt(J) @ Q @ np.sqrt(J); rho = float(np.linalg.eigvalsh(C).max())
ratios = []; ratios_ok = []
for k in range(1, 8):
    tail = sum(np.linalg.matrix_power(J @ Q, j) @ J @ dB for j in range(k, 400))
    ratios.append(float(np.linalg.norm(tail)/(rho**k*np.linalg.norm(J @ dB)/(1-rho))))
    ratios_ok.append(float(np.linalg.norm(tail)/(rho**k*np.linalg.norm(np.sqrt(J) @ dB)/(1-rho))))
res['nonnormal'] = dict(rho=rho, rho_exact=127/3000, ratio_report_bound=ratios, ratio_exact=10*np.sqrt(11049)/(127*np.sqrt(29)),
                        ratio_corrected_bound=ratios_ok)
# (2b) embedding in Sym_4
d = 4; p = 10
def Eij(i, j):
    E = np.zeros((d, d)); E[i, j] = E[j, i] = 1/np.sqrt(2); return E
qm = (Eij(0, 1) + 5*Eij(0, 2) + 8*Eij(0, 3))/np.sqrt(90); qv = svec(qm)
Qm = np.outer(qv, qv)
N = np.diag([1., 200, 0, 0]); U = np.diag([0, 0, 99., 24]); Bm = U - N; s = -18.5; Ym = s*np.eye(d) - Bm
Qf = lambda X: smat(Qm @ svec(X), d)
M = Qf(N) - Bm                                   # should equal N-U
lam, V = np.linalg.eigh(M); lp = np.maximum(lam, 0)
G = np.where(np.abs(lam[:, None]-lam[None, :]) > 1e-12, (lp[:, None]-lp[None, :])/np.where(np.abs(lam[:, None]-lam[None, :]) > 1e-12, lam[:, None]-lam[None, :], 1), (lam[:, None] > 0)*1.0)
Jf = lambda H: V @ (G*(V.T @ H @ V)) @ V.T
dBm = 8*Eij(0, 2) - 5*Eij(0, 3)
JQ = lambda H: Jf(Qf(H))
tail = None; ratio4 = []
for k in [1, 2, 3]:
    T = np.zeros((d, d)); H = Jf(dBm)
    for j in range(k): H = JQ(H)
    for j in range(k, 300): T += H; H = JQ(H)
    ratio4.append(float(np.linalg.norm(T)/(rho**k*np.linalg.norm(Jf(dBm))/(1-rho))))
res['embedding'] = dict(TrY=float(np.trace(Ym)), QI=float(np.linalg.norm(Qf(np.eye(d)))), QN=float(np.linalg.norm(Qf(N))),
                        QY=float(np.linalg.norm(Qf(Ym))), fixed_point_err=float(np.linalg.norm(psd_part(M) - N)), NU=float(np.linalg.norm(N@U)),
                        QdB=float(np.linalg.norm(Qf(dBm))), ratio_report_bound=ratio4)
# (4) L7 budget: dist_k^2 <= (1+kappa)^-k R^2, phi_k <= dist_{k-1}^2/2 ; need sqrt(2 phi_k)<=eps
chk = []
for kappa in [1e-4, 1e-2, 0.5, 1.0]:
    for Rr in [10.0, 1e3]:
        eps = 1e-3
        k = 1 + int(np.ceil(2*np.log(Rr/eps)/np.log(1+kappa)))
        ok = (1+kappa)**(-(k-1)/2)*Rr <= eps*(1+1e-12)
        k4 = 1 + int(np.ceil(4*np.log(Rr/eps)/kappa)); ok4 = (1+kappa)**(-(k4-1)/2)*Rr <= eps*(1+1e-12)
        kold = 1 + int(np.ceil(2*np.log(Rr/eps)/kappa)); okold = (1+kappa)**(-(kold-1)/2)*Rr <= eps*(1+1e-12)
        chk.append(dict(kappa=kappa, R=Rr, k_log=k, ok_log=bool(ok), k_4overkappa=k4, ok_4=bool(ok4), k_old_2overkappa=kold, ok_old=bool(okold)))
res['L7_budget'] = chk
json.dump(res, open('verify_counterexamples.json', 'w'), indent=1)
print(json.dumps(res, indent=1))
