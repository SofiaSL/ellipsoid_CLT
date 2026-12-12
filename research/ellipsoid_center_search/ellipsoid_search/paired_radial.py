"""Conditional radial proxy using a Haar affine plane in trace-free matrices.

With k=n-1 and P=d(d+1)/2-1, the reduced equations are H a=b,
where H is a k by P standard Gaussian matrix and ||b||²=S is determined
by the radii. For trace coordinate <I/sqrt(d),X>=1, the minimum-norm
solution a has norm²=S/chi²(P-k+1), by the Gaussian Schur complement.
Its direction is uniform. Given a, ker(H) is a uniform (P-k)-plane
orthogonal to a. Thus the trace-d affine slice is Y+Q, Y=I+sqrt(d)*a.

The lazy projector samples conditional Haar projections on demand. Each
new query reveals one vector in the plane and one in its complement.
Every primal iterate checked lies in Y+Q. Subtracting <Y,M>/d times I
from a matrix M orthogonal to Q yields a dual contrast certificate.
"""
import math
import time

import numpy as np


class HaarProjector:
    def __init__(self, rng, e, a, rank, steps):
        self.rng = rng
        self.e, self.a = e, a
        self.rank = rank
        self.corank = e.size - 2 - rank
        capacity = min(self.rank, self.corank, steps)
        self.inside = np.empty((capacity, e.size))
        self.outside = np.empty_like(self.inside)
        self.count = 0

    def __call__(self, x):
        inside = self.inside[:self.count]
        outside = self.outside[:self.count]
        known = (inside @ x) @ inside
        rest = x - (x @ self.e)*self.e - (x @ self.a)*self.a - known - ((outside @ x) @ outside)
        if self.count == self.rank:
            return known
        if self.count == self.corank:
            return known + rest
        size = np.linalg.norm(rest)
        if size < 1e-12 * max(np.linalg.norm(x), 1.0):
            return known
        # Reorthogonalizing after the small residual is normalized prevents
        # loss of accuracy near convergence.
        u = rest / size
        u -= (u @ self.e)*self.e + (u @ self.a)*self.a + (inside @ u) @ inside + (outside @ u) @ outside
        u /= np.linalg.norm(u)
        z = self.rng.standard_normal(x.size)
        z -= (z @ self.e)*self.e + (z @ self.a)*self.a + (inside @ z) @ inside + (outside @ z) @ outside + (z @ u)*u
        z /= np.linalg.norm(z)
        fraction = self.rng.beta((self.rank-self.count)/2, (self.corank-self.count)/2)
        c, s = math.sqrt(fraction), math.sqrt(1-fraction)
        v = c*u + s*z
        self.inside[self.count] = v
        self.outside[self.count] = s*u - c*z
        self.count += 1
        return known + (x @ v)*v


def solve_radial(radii_squared, d, seed, max_iter=2400, device='numpy'):
    """Draw and classify one proxy instance conditional on the squared radii."""
    if device != 'numpy':
        raise ValueError("This deferred-decision sampler runs on the CPU.")
    radii = np.asarray(radii_squared, dtype=np.float64)
    n = radii.size
    p = d * (d+1) // 2
    if radii.ndim != 1 or np.any(radii <= 0) or not np.all(np.isfinite(radii)) or not 2 <= n < p:
        raise ValueError("Expected positive squared radii with 2 <= n < d(d+1)/2.")
    inverse = 1 / radii
    S = ((d+2)/2)*np.sum((1-(inverse.sum()/(inverse@inverse))*inverse)**2)
    return solve_trace_load(S, n, d, seed, max_iter)


def solve_trace_load(S, n, d, seed, max_iter=2400):
    """Classify the exact Gaussian-angular reduced model for squared trace load S."""
    started = time.monotonic()
    i, j = np.triu_indices(d)
    p = len(i)
    if not 2 <= n < p or not np.isfinite(S) or S < 0 or max_iter < 1:
        raise ValueError("Invalid Gaussian-angular dimensions, iteration limit or trace load")
    weight = np.where(i == j, 1., np.sqrt(2.))
    e = (i == j).astype(float) / math.sqrt(d)
    rng = np.random.default_rng(seed)
    # P-k+1 = p-n+1. The orthogonally invariant direction is independent of the length.
    norm = math.sqrt(S / rng.chisquare(p-n+1))
    a = rng.standard_normal(p)
    a -= (e@a)*e
    a /= np.linalg.norm(a)
    anchor = math.sqrt(d)*(e+norm*a)
    Q = HaarProjector(rng, e, a, p-n, max_iter)
    def matrix(v):
        M = np.empty((d,d))
        M[i,j] = M[j,i] = v/weight
        return M
    w = anchor.copy()
    lo, dual = -np.inf, -np.inf
    status = "unknown"
    # Tiny interior floor makes strictly feasible points easier to extract.
    # It is only a search aid. Both certificates are for the original cone.
    floor = 0.05/d
    for it in range(1,max_iter+1):
        free = Q(w)
        primal = anchor+free
        if it % 8 == 1 or it == max_iter:
            lm = np.linalg.eigvalsh(matrix(primal))[0]
            lo = max(lo, float(lm))
            if lm > 1e-8*max(1., np.linalg.norm(primal)):
                status = "feasible"
                break
            constrained = w-primal
            # The scalar part of the seed has no effect on this dual witness.
            contrast = constrained - ((anchor@constrained)/math.sqrt(d))*e
            lm = np.linalg.eigvalsh(matrix(contrast))[0]
            dual = max(dual, float(lm))
            if lm > 1e-8*max(1.,np.linalg.norm(constrained)):
                status = "infeasible"
                break
        M = matrix(2*primal-w)
        values, vectors = np.linalg.eigh(M)
        cone = (vectors*np.maximum(values, floor))@vectors.T
        w += 1.7*(cone[i,j]*weight-primal)
    return dict(status=status,iterations=it,wall_seconds=time.monotonic()-started,
                primal_margin=lo,dual_margin=dual if math.isfinite(dual) else None,
                S=float(S),anchor_norm=norm,projector_queries=Q.count)
