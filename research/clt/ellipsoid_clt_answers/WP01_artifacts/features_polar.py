import numpy as np
from margin_lib import svec_idx, svec
def features_polar(d, m, rng, radial='sym'):
    """Rank-one points v_i = u_i / sqrt(c_i): u_i uniform unit directions, RHS c_i.
    radial='chi' reproduces the actual model law (c=(d-2)/chi2_d up to a common factor);
    radial='sym' uses c=1+v_d*xi, v_d^2=2/(d-4), xi = N(0,1) truncated symmetrically to |xi|<L=0.8/v_d and
    rescaled to unit variance (zero third cumulant; exact mean 1 and variance v_d^2 of the true c). Features F_i = u_i u_i^T / c_i (equal-measurement form)."""
    iu, w = svec_idx(d)
    u = rng.standard_normal((m, d)); u /= np.linalg.norm(u, axis=1, keepdims=True)
    if radial == 'chi':
        c = (d - 2) / rng.chisquare(d, size=m)
    else:
        from scipy.stats import truncnorm
        vd = np.sqrt(2.0/(d-4)); lim = 0.8/vd
        sdt = truncnorm(-lim, lim).std()
        xi = rng.standard_normal(m)
        bad = np.abs(xi) >= lim
        while bad.any():
            xi[bad] = rng.standard_normal(bad.sum()); bad = np.abs(xi) >= lim
        c = 1 + vd*xi/sdt
        assert c.min() > 0
    F = np.einsum('ia,ib->iab', u, u) / c[:, None, None]
    return svec(F, iu, w)
