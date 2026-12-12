"""ZO-WP03 float64 consistency checks (NOT certificates, NOT asymptotic evidence).
Regularized endpoint V=max_{TrX=d,z} smin_beta(X)-(mu/2)||X-I||^2-(1/(2lam))sum(<Q_i,X>+z)^2,
Q_i=(g g^T-I)/sqrt2, beta=d^2, lam=1, mu=d^-4. Checks:
 (a) sum y_i=0, dual identity P^0-mu(X-I)=sum y_i Q_i^0 (P=Gibbs density),
 (b) ||y|| <= (||P^0||_F+mu||X-I||_F)/sigma_*, sigma_*=sqrt(lambda_min Gram(Q_i^0) on 1-perp),
 (c) fitting identity g_i^T X g_i = d+sqrt2(y_i-z),
 (d) lemma J': sum y_i^2||Xg_i||^2 <= 2(lmax+|l|) sum y_i^2 (g_i^TXg_i+|l|||g_i||^2) + 2 l^2 sum y_i^2||g_i||^2."""
import numpy as np
from scipy.optimize import minimize
from scipy.linalg import expm
rng = np.random.default_rng(20261208)

def basis0(d):
    E = []
    for i in range(d):
        for j in range(i, d):
            M = np.zeros((d, d))
            if i == j: M[i, i] = 1
            else: M[i, j] = M[j, i] = 1/np.sqrt(2)
            E.append(M)
    E = np.array(E); p = len(E)
    tr = np.array([np.trace(e) for e in E])
    Qm, _ = np.linalg.qr(np.column_stack([tr/np.linalg.norm(tr), rng.standard_normal((p, p-1))]))
    return np.einsum('ik,ijl->kjl', Qm[:, 1:], E)

def run(d, m):
    beta, lam, mu = d**2, 1.0, d**-4.0
    F = basis0(d); I = np.eye(d)
    g = rng.standard_normal((m, d))
    Q = np.array([(np.outer(x, x)-I)/np.sqrt(2) for x in g])
    AQ = np.einsum('ijk,ljk->il', Q, F)          # <Q_i,F_k>
    q0 = np.array([np.trace(Qi) for Qi in Q])/d  # <Q_i,I>/d*... <Q_i,I> = Tr Q_i
    trQ = np.array([np.trace(Qi) for Qi in Q])
    def unpack(v): return v[0], v[1:]
    def negobj(v):
        z, c = unpack(v); X = I + np.tensordot(c, F, 1)
        w, U = np.linalg.eigh(X); w0 = w.min()
        e = np.exp(-beta*(w-w0)); s = w0 - np.log(e.sum())/beta
        P = (U*(e/e.sum()))@U.T
        r = trQ + AQ@c + z
        val = s - mu/2*c@c - r@r/(2*lam)
        gc = np.einsum('jk,ijk->i', P, F) - mu*c - AQ.T@r/lam
        gz = -r.sum()/lam
        return -val, -np.concatenate([[gz], gc])
    best = None
    for t in range(3):
        v0 = np.zeros(1+F.shape[0]) if t == 0 else 0.05*rng.standard_normal(1+F.shape[0])
        res = minimize(negobj, v0, jac=True, method='L-BFGS-B', options={'maxiter': 50000, 'gtol': 1e-13, 'ftol': 1e-16})
        if best is None or res.fun < best.fun: best = res
    z, c = unpack(best.x); X = I + np.tensordot(c, F, 1)
    w, U = np.linalg.eigh(X); e = np.exp(-beta*(w-w.min())); P = (U*(e/e.sum()))@U.T
    r = trQ + AQ@c + z; y = r/lam
    P0 = P - np.trace(P)/d*I
    dual_res = np.linalg.norm(P0 - mu*(X-I) - np.einsum('i,ijk->jk', y, Q - (trQ/d)[:, None, None]*I))
    Gram = AQ@AQ.T; J = np.eye(m)-np.ones((m, m))/m
    ev = np.linalg.eigvalsh(J@Gram@J); sig = np.sqrt(np.sort(ev)[1])  # drop the 1-direction zero
    bound_y = (np.linalg.norm(P0) + mu*np.linalg.norm(X-I))/sig
    fit_res = np.max(np.abs(np.einsum('ij,jk,ik->i', g, X, g) - (d + np.sqrt(2)*(y - z))))
    lmax, l = w.max(), min(0.0, w.min())
    lhs = np.sum(y**2*np.sum((g@X)**2, 1))
    gXg = np.einsum('ij,jk,ik->i', g, X, g); gg = np.sum(g**2, 1)
    rhs = 2*(lmax+abs(l))*np.sum(y**2*(gXg + abs(l)*gg)) + 2*l*l*np.sum(y**2*gg)
    print(f"d={d} m={m}: grad={np.linalg.norm(best.jac):.1e} sum_y={y.sum():.1e} dual_res={dual_res:.1e} "
          f"||y||={np.linalg.norm(y):.3e} bound={bound_y:.3e} ok={np.linalg.norm(y)<=bound_y*(1+1e-6)} "
          f"fit_res={fit_res:.1e} J'_lhs={lhs:.3e} J'_rhs={rhs:.3e} ok={lhs<=rhs*(1+1e-9)} "
          f"d||P||^2={d*np.sum(P*P):.2f} lmax={lmax:.2f} lmin={w.min():.3f}")

for d, m in [(4, 5), (5, 7), (6, 10), (6, 11), (7, 14)]:
    run(d, m)
