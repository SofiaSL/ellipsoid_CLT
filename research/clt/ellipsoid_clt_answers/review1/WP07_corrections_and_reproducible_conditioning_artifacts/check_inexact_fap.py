"""R07-09 numerical sanity check of the inexact accelerated bound (WP07-R09 lemma):
computed: Zhat_k = Q Vhat_k - B + h_k, Nhat_k = P_PSD(Zhat_k) + f_k, Vhat_{k+1} = Nhat_k + beta_k (Nhat_k - Nhat_{k-1});
exact shadow x_k = P_PSD(Zhat_k) (PSD).  Claim: phi(x_k) - E <= 2 (R + 2 sum_{i<=k} t_i eps_i)^2/(k+1)^2,
eps_i = sigma_i + 2 tau_{i-1} + tau_{i-2}  (||h_i||<=sigma_i, ||f_i||<=tau_i).  Errors: random directions of the
stated norms (worst case is not searched; this is only a consistency check)."""
import numpy as np, json
from wp07_core import *
from tau_solver import fista_restart
out = []
for d, model, seed, sig, tau_ in [(10, 'rank1', 1, 1e-4, 1e-4), (10, 'haar', 2, 1e-3, 0), (12, 'rank1', 3, 0, 1e-3), (12, 'haar', 4, 1e-3, 1e-3)]:
    p = d*(d+1)//2; m = int(round(p/2)); ops = Ops(instance(d, m, model, np.random.default_rng(seed)))
    rng = np.random.default_rng(seed + 99)
    for s in [0.0, 0.1]:
        B = s*np.eye(d) - ops.Y
        Nref, v = fista_restart(ops, s, 60000, tol=1e-30); E = phi(ops, Nref, B)[0]; R = np.linalg.norm(Nref)
        def rnd(nrm):
            G = rng.standard_normal((d, d)); G = G + G.T; return nrm*G/np.linalg.norm(G)
        Nh_prev = np.zeros((d, d)); V = np.zeros((d, d)); t = 1.0; A = 0.0; taus = [0.0, 0.0]; worst = 0.0; viol = 0
        for k in range(1, 2001):
            Z = ops.Q(V) - B + rnd(sig)
            x = psd_part(Z)
            Nh = x + rnd(tau_)
            eps_k = sig + 2*taus[-1] + taus[-2]
            A += t*eps_k                      # t = t_k here
            bound = 2*(R + 2*A)**2/(k+1)**2
            gap = phi(ops, x, B)[0] - E
            worst = max(worst, gap/bound); viol += gap > bound
            tn = 0.5*(1+np.sqrt(1+4*t*t)); V = Nh + ((t-1)/tn)*(Nh - Nh_prev); Nh_prev = Nh; t = tn
            taus.append(tau_)
        out.append(dict(d=d, model=model, s=s, sigma=sig, tau=tau_, max_gap_over_bound=worst, violations=int(viol)))
        print(out[-1], flush=True)
json.dump(out, open('check_inexact_fap.json', 'w'), indent=1)
