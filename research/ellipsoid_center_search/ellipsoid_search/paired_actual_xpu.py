"""Douglas–Rachford search on the true rank-one affine slice (Intel XPU).

The feasible slice is diag(U V U.T)=1 with U=X/sqrt(d). An accepted primal
has tiny equality residual and a positive margin exceeding its numerical
distance to this slice. A dual is independently checked on the original X.
"""
import math
import time

import numpy as np
import torch

from .solver import verify_dual


@torch.no_grad()
def solve_actual(X, max_iter=600, check_every=8):
    started = time.monotonic()
    X = np.ascontiguousarray(X, dtype=np.float64)
    if X.ndim != 2 or X.size == 0 or not np.isfinite(X).all():
        raise ValueError("Expected a finite nonempty cloud")
    n, d = X.shape
    if n > d * (d + 1) // 2 or max_iter < 1 or check_every < 1:
        raise ValueError("Expected n <= d(d+1)/2 and positive iteration limits")
    original = torch.from_numpy(X)
    u64 = original.to("xpu") / math.sqrt(d)
    u = u64.float()

    # This is the Gram matrix of V -> diag(U V U.T), in Frobenius norm.
    # The shifted Cholesky supplies a conservative numerical lower bound
    # for its smallest eigenvalue and a preconditioner for its inverse.
    gram = (u64 @ u64.T).square_()
    lower_bound = 1e-5
    gram.diagonal().sub_(lower_bound)
    factor, info = torch.linalg.cholesky_ex(gram)
    if int(info.item()):
        return dict(status="unknown", iterations=0, reason="gram_cholesky_failed",
                    wall_seconds=time.monotonic()-started)
    inv = torch.cholesky_inverse(factor.float())
    del gram, factor
    w = torch.eye(d, device="xpu")
    # Maintain an interior floor for numerical primal certificates.
    floor = 0.05 / d
    last = {}
    for it in range(1, max_iter+1):
        coefficients = inv @ (((u @ w) * u).sum(1) - 1)
        normal = u.T @ (coefficients[:, None] * u)
        primal = w - normal
        primal = (primal + primal.T) * 0.5
        if it == 1 or it % check_every == 0 or it == max_iter:
            # XPU search is float32. Recompute both certificates using
            # original float64 data. Cholesky/backward-error and spectral
            # checks are numerical, with no interval-arithmetic claim.
            dual = verify_dual(X, coefficients.double().cpu().numpy())
            if dual["accepted"]:
                dual.pop("_witness", None)
                return dict(status="infeasible", iterations=it, dual=dual,
                            wall_seconds=time.monotonic()-started)
            v = primal.double()
            for _ in range(2):
                residual = ((u64 @ v) * u64).sum(1) - 1
                delta = (inv @ residual.float()).double()
                v -= u64.T @ (delta[:, None] * u64)
            S = (v.cpu() + v.cpu().T) / (2*d)
            residual = ((original @ S) * original).sum(1) - 1
            eig = torch.linalg.eigvalsh(S)
            margin, opnorm = float(eig[0]), float(eig.abs().max())
            repair = float(residual.norm()) / (math.sqrt(lower_bound) * d)
            last = dict(min_eigenvalue=margin, remaining_correction=repair,
                        max_equality_residual=float(residual.abs().max()),
                        gram_shift=lower_bound)
            if margin > 4*repair + 1e-8*opnorm and last["max_equality_residual"] < 1e-10:
                return dict(status="feasible", iterations=it, primal=last,
                            wall_seconds=time.monotonic()-started)
        reflected = (2*primal - w).cpu()
        vals, vecs = torch.linalg.eigh(reflected)
        cone = ((vecs * vals.clamp_min(floor)) @ vecs.T).to("xpu")
        w = w + 1.7*(cone - primal)
        w = (w+w.T)*0.5
    return dict(status="unknown", iterations=max_iter, primal=last,
                wall_seconds=time.monotonic()-started)
