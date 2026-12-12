import numpy as np
from wp07_core import psd_part, phi, certificates

def fista_restart(ops, s, k, tol=0.0, N0=None, stop=None):
    """FISTA with function-value adaptive restart (O'Donoghue-Candes). Certificates are valid for any N.
    stop(N) -> bool checked every 10 iterations."""
    d = ops.d; B = s*np.eye(d) - ops.Y
    Nprev = np.zeros((d,d)) if N0 is None else N0.copy(); V = Nprev.copy(); t = 1.0
    fprev = np.inf; vals = []
    for it in range(k):
        N = psd_part(ops.Q(V) - B)
        f = phi(ops, N, B)[0]
        if f > fprev:
            t = 1.0; V = Nprev.copy()
            N = psd_part(ops.Q(V) - B); f = phi(ops, N, B)[0]
        tn = 0.5*(1+np.sqrt(1+4*t*t))
        V = N + ((t-1)/tn)*(N - Nprev)
        Nprev, t, fprev = N, tn, f
        vals.append(f)
        if f < tol: break
        if stop is not None and it % 10 == 9 and stop(N): break
    return N, np.array(vals)

def solve_tau(ops, width=1e-7, iters=20000, maxq=60):
    lo = np.linalg.eigvalsh(ops.Y)[0]; hi = 1.0
    for q in range(maxq):
        if hi - lo < width: break
        s = 0.5*(lo+hi); w = hi-lo
        def stop(N):
            l, u = certificates(ops, N, s)
            return u < s - w/8 or l > s - w/8
        N, vals = fista_restart(ops, s, iters, stop=stop)
        l, u = certificates(ops, N, s)
        lo = max(lo, l); hi = min(hi, u)
    return lo, hi
