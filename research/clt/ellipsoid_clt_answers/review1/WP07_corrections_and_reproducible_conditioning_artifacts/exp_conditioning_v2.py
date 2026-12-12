"""R07-02: admissible-filtration test of the exact conditional-Haar query theorem (REV-L09).
Policy (identical for Haar and rank-one data): deterministic queries s = x/d (no oracle tau);
canonical DR / alternating projection N_{k+1} = (Q N_k - B)_+ from N_0 = 0; two shared-data runs
(x=+1 and x=-1) interleaved; at most J steps per run.  Every projector query x -> Qx is recorded and
added to the history V (with Qx), so the filtration is exactly the one of REV-L09.
Predictable rules (decided from the history and the new input x before Qx is revealed):
  * score the query iff ||x_perp|| > 1e-3 ||x||;
  * stop the whole instance (both runs) before any query with ||x_perp|| <= 1e-9 ||x|| (float-degenerate),
    so no executed query is ever dropped from the history.
Per query we record: seed, d, model, run, step, s, dim V, n, r, ||x||, ||x_perp||, a=<u,Qu>, Beta mean/var,
z, and predictable spectral features of u=x_perp/||x_perp|| (as a matrix).  Inputs x and outputs Qx (svec)
are saved in an npz per (d, model).  Float64; numerical evidence only."""
import numpy as np, json, sys, os
from wp07_core import instance, Ops, svec, smat, psd_part

def run_instance(d, model, seed, J, xs=(1.0, -1.0)):
    p = d*(d+1)//2; m = int(round(p/2))
    rng = np.random.default_rng(seed)
    ops = Ops(instance(d, m, model, rng))
    Qm = ops.Qm
    Vb = np.linalg.qr(np.column_stack([ops.Iv, ops.Yv]))[0]
    Ns = [np.zeros((d, d)) for _ in xs]
    Bs = [(x/d)*np.eye(d) - ops.Y for x in xs]
    recs, X_in, Y_out = [], [], []
    stopped = None
    for k in range(J):
        for ri, x in enumerate(xs):
            # next input of run ri: x_in = Q-input N_k (history-measurable)
            Nk = Ns[ri]
            if k == 0:   # N_0 = 0: the first query is Q*0 (trivial, no reveal); compute N_1 directly
                Nk = psd_part(-Bs[ri]); Ns[ri] = Nk
            xv = svec(Nk); nx = np.linalg.norm(xv)
            xp = xv - Vb @ (Vb.T @ xv); xp = xp - Vb @ (Vb.T @ xp)
            nxp = np.linalg.norm(xp)
            if nxp <= 1e-9*nx:
                stopped = dict(step=k, run=ri, reason='x_perp float-degenerate'); break
            # --- reveal ---
            yv = Qm @ xv
            Qxp = Qm @ xp
            u = xp/nxp
            a = float(u @ Qxp/nxp)
            rankQV = float(np.trace(Vb.T @ Qm @ Vb)); n = p - Vb.shape[1]; r = (p - m) - rankQV
            q = r/n; mean = q; var = 2*q*(1-q)/(n+2)
            U = smat(u, d); ev = np.linalg.eigvalsh(U)
            recs.append(dict(seed=seed, d=d, model=model, run=ri, step=k, s=x/d, dimV=int(Vb.shape[1]), n=int(n), r=float(r),
                             norm_x=float(nx), norm_xperp=float(nxp), rel_xperp=float(nxp/nx), scored=bool(nxp > 1e-3*nx),
                             a=a, beta_mean=mean, beta_var=var, z=float((a-mean)/np.sqrt(var)),
                             f_tr=float(np.sqrt(d)*ev.sum()), f3=float(np.sqrt(d)*np.sum(ev**3)), f4=float(d*np.sum(ev**4))))
            X_in.append(xv); Y_out.append(yv)
            # update history with x_perp and the new part of Q x_perp
            Vb = np.column_stack([Vb, u])
            w = Qxp - Vb @ (Vb.T @ Qxp); w = w - Vb @ (Vb.T @ w)
            if np.linalg.norm(w) > 1e-12*nxp: Vb = np.column_stack([Vb, w/np.linalg.norm(w)])
            # advance run
            Ns[ri] = psd_part(smat(yv, d) - Bs[ri])
        if stopped: break
    inv_err = float(np.linalg.norm(Qm @ Vb - Vb @ (Vb.T @ Qm @ Vb)))
    return recs, np.array(X_in), np.array(Y_out), dict(seed=seed, stopped=stopped, final_dimV=int(Vb.shape[1]), invariance_error=inv_err)

if __name__ == '__main__':
    d = int(sys.argv[1]); model = sys.argv[2]; seeds = range(int(sys.argv[3]), int(sys.argv[4])); J = int(sys.argv[5])
    out = f'cond2_d{d}_{model}_{sys.argv[3]}_{sys.argv[4]}'
    allr, Xs, Ys, meta = [], [], [], []
    base = 7_000_000 + 1000*d + (0 if model == 'rank1' else 500_000)
    for sd in seeds:
        r, X, Y, mt = run_instance(d, model, base + sd, J)
        allr += r; Xs.append(X); Ys.append(Y); meta.append(mt)
    with open(out + '.jsonl', 'w') as f:
        for r in allr: f.write(json.dumps(r) + '\n')
    json.dump(meta, open(out + '_meta.json', 'w'))
    np.savez_compressed(out + '_queries.npz', **{f'x_{m["seed"]}': X for m, X in zip(meta, Xs)}, **{f'Qx_{m["seed"]}': Y for m, Y in zip(meta, Ys)})
    print(out, len(allr))
