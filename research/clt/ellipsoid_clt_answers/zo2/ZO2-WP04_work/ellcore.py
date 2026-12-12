"""WP06 core: trace-normalized signed margin tau_tr, the nu=1 Douglas-Rachford
iteration U_theta = Proj_K(theta I - Y), finite-iterate certificates, and an
independent barrier interior-point reference solver.

Coordinate convention (Frobenius isometry)
-----------------------------------------
svec(X) lists the upper triangle (i <= j) in numpy.triu_indices(d) order
(row-major), with diagonal entries X_ii and off-diagonal entries sqrt(2)*X_ij.
Then dot(svec X, svec Y) = Tr(XY), and a canonical Frobenius Gaussian
G=(Z+Z^T)/2 has iid N(0,1) svec coordinates.  smat inverts svec.

Margin definitions (agenda DEF_MARGIN, FND-C002/C003)
-----------------------------------------------------
Rows F[i] = svec(A_i).  T = span{A_i - Abar} (dim m-1 generically),
S = T + R I, Pi = projector onto S, Q = Id - Pi,
Y = d * Pi_L I / ||Pi_L I||^2,
tau_tr = max{lambda_min X : <A_i - Abar, X> = 0 for all i, Tr X = d}
       = min{<Y,Z> : Z in S, Z PSD, Tr Z = 1}.
The same code is used for every ensemble: only the rows F differ.

Certification level used here: "fp_aposteriori".  Certificates are evaluated
against the instance data F (the floating-point feature rows define the
instance) with explicit residual repair bounds and a conservative eigenvalue
backward-error allowance.  No interval arithmetic is used, so these are
floating-point a-posteriori enclosures, not machine-verified proofs.
"""
import numpy as np
import scipy.linalg as sla
import time

EPS = np.finfo(float).eps
SQ2 = np.sqrt(2.0)


# ----------------------------------------------------------------- coordinates
class Coords:
    def __init__(self, d):
        self.d = d
        self.p = d * (d + 1) // 2
        self.iu = np.triu_indices(d)
        self.w = np.where(self.iu[0] == self.iu[1], 1.0, SQ2)
        self.vecI = self.w * (self.iu[0] == self.iu[1])  # svec(I)
        self.diag_pos = np.nonzero(self.iu[0] == self.iu[1])[0]

    def svec(self, X):
        return X[..., self.iu[0], self.iu[1]] * self.w

    def smat(self, x):
        x = np.asarray(x)
        X = np.zeros(x.shape[:-1] + (self.d, self.d))
        X[..., self.iu[0], self.iu[1]] = x / self.w
        X[..., self.iu[1], self.iu[0]] = x / self.w
        return X

    def rank_one_rows(self, V):
        """rows svec(v v^T) for the rows v of V (m x d)."""
        return V[:, self.iu[0]] * V[:, self.iu[1]] * self.w

    def trace_of_svec(self, x):
        return x[..., self.diag_pos].sum(-1)


# ------------------------------------------------------------------- ensembles
def mu_d(d):
    return d * (d + 1) / 4.0


def m_rule(d, alpha):
    """m = nearest integer to d(d+1)/4 - alpha*d (ties: round half up)."""
    return int(np.floor(mu_d(d) - alpha * d + 0.5))


def alpha_eff(d, m):
    return (mu_d(d) - m) / d


def sample_rank_one(cd, m, rng, return_points=False):
    g = rng.standard_normal((m, cd.d))
    v = g / np.sqrt(cd.d)
    F = cd.rank_one_rows(v)
    return (F, v) if return_points else F


def sample_haar(cd, m, rng):
    """m canonical Frobenius Gaussians (iid N(0,1) svec coordinates); the
    orthogonal complement of their centered contrasts is Haar of codim m-1."""
    return rng.standard_normal((m, cd.p))


# --------------------------------------------------------------- the instance
def helmert_like(m):
    """Orthonormal basis H (m x (m-1)) of 1^perp via one Householder reflector."""
    u = np.full(m, 1.0 / np.sqrt(m))
    u[0] -= 1.0
    P = np.eye(m) - 2.0 * np.outer(u, u) / (u @ u)
    return P[:, 1:]


class TraceInstance:
    """Trace-gauge data for rows F (m x p)."""

    def __init__(self, cd, F, need_complement=True):
        self.cd = cd
        d, p = cd.d, cd.p
        m = F.shape[0]
        self.F, self.m = F, m
        H = helmert_like(m)
        self.H = H
        T = F.T @ H                                # p x (m-1), spans T
        M = np.column_stack([T, cd.vecI])          # p x m, spans S
        self.T, self.M = T, M
        if need_complement:
            Qf, Rf = sla.qr(M, mode='full')
            self.Qm, self.R = Qf[:, :m], Rf[:m, :]
            self.N = Qf[:, m:]                     # orthonormal basis of S^perp
        else:
            self.Qm, self.R = sla.qr(M, mode='economic')
            self.N = None
        self.svals_M = sla.svdvals(self.R)
        self.sigma_min_M = self.svals_M[-1]
        self.cond_M = self.svals_M[0] / self.svals_M[-1]
        rmm = self.R[m - 1, m - 1]
        self.defect = abs(rmm)                     # ||Pi_L I||_F
        # Y = d * Pi_L I/||Pi_L I||^2 ; Pi_L I = q_m * r_mm
        self.y = d * self.Qm[:, m - 1] / rmm
        self.Y = cd.smat(self.y)
        self.use_N = self.N is not None and (p - m) < m
        self.normsq_v = F[:, cd.diag_pos].sum(1)   # Tr A_i

    # projectors in svec coordinates
    def Pi(self, x):
        return self.Qm @ (self.Qm.T @ x)

    def Qp(self, x):
        if self.use_N:
            return self.N @ (self.N.T @ x)
        return x - self.Qm @ (self.Qm.T @ x)

    # ---------------------------------------------------------- certificates
    def certify_primal(self, X):
        """Certified (fp_aposteriori) lower bound on tau_tr from any symmetric
        X that approximately satisfies the trace-d equal-measurement equations.
        Repair: the min-norm correction D with Pi D = Y - Pi X has
        ||D||_F <= ||residual||/sigma_min(M)."""
        cd = self.cd
        x = cd.svec(X)
        meas = self.F @ x
        cres = self.H.T @ meas                      # contrast residuals
        tres = cd.trace_of_svec(x) - cd.d
        res = np.sqrt(cres @ cres + tres * tres)
        # error allowance for forming meas: |fl(F x) - F x| <~ p eps |F||x|
        res += cd.p * EPS * np.linalg.norm(self.F) * np.linalg.norm(x)
        rep = res / (self.sigma_min_M * (1 - 1e-12))
        lam = np.linalg.eigvalsh(X)
        eigerr = 10 * cd.d * EPS * max(abs(lam[0]), abs(lam[-1]))
        return dict(lower=float(lam[0] - eigerr - rep), lam_min_raw=float(lam[0]),
                    repair_bound=float(rep), eig_err=float(eigerr),
                    constraint_residual=float(res))

    def certify_dual(self, Pmat):
        """Certified upper bound from any symmetric matrix Pmat (ideally a PSD
        matrix near S).  Z = sum_i w_i A_i + y0 I with sum w_i = 0 is formed from
        the data; Z' = Z + s I (s >= 0) is PSD; weak duality gives
        tau <= d (y0+s) / Tr Z' whenever Tr Z' > 0."""
        cd = self.cd
        x = cd.svec(Pmat)
        coef = sla.solve_triangular(self.R, self.Qm.T @ x)   # M coef ~ Pi x
        cT, y0 = coef[:-1], coef[-1]
        w = self.H @ cT
        w -= w.mean()                                      # exact sum-zero
        Zvec = self.F.T @ w
        Z = cd.smat(Zvec) + y0 * np.eye(cd.d)
        lam = np.linalg.eigvalsh(Z)
        eigerr = 10 * cd.d * EPS * max(abs(lam[0]), abs(lam[-1])) \
            + cd.p * EPS * np.linalg.norm(self.F) * np.linalg.norm(w)
        s = max(0.0, -(lam[0] - eigerr))
        trZ = float(w @ self.normsq_v) + cd.d * (y0 + s)
        if not trZ > 0:
            return dict(upper=1.0, fallback=True)
        ub = cd.d * (y0 + s) / trZ
        # relative rounding allowance on the ratio
        ub += 8 * EPS * (abs(ub) + cd.d * (abs(y0) + s) / trZ + 1e-300)
        Zn = (Z + s * np.eye(cd.d)) / trZ
        lz = np.clip((lam + s) / trZ, 0, None)
        return dict(upper=float(ub), fallback=False, shift=float(s / trZ),
                    w=w / trZ, y0=float((y0 + s) / trZ), Z=Zn, Zeig=lz)

    # ---------------------------------------------------------- DR iteration
    def dr_step(self, W, theta):
        cd = self.cd
        lam, V = np.linalg.eigh(W)
        absW = (V * np.abs(lam)) @ V.T
        Qa = cd.smat(self.Qp(cd.svec(absW)))
        Wn = 0.5 * (W - Qa + theta * np.eye(cd.d) - self.Y)
        return Wn, lam, V

    def fp_certs(self, W, lam=None, V=None):
        """Cheap FND-C009 certificates evaluated in floating point (used for
        steering only; final enclosures use certify_primal/certify_dual)."""
        cd = self.cd
        d = cd.d
        if lam is None:
            lam, V = np.linalg.eigh(W)
        wv = cd.svec(W)
        Xlo = self.Y - cd.smat(self.Qp(wv))
        lower = np.linalg.eigvalsh(Xlo)[0]
        Pm = (V * np.clip(lam, 0, None)) @ V.T
        pv = cd.svec(Pm)
        trP = cd.trace_of_svec(pv)
        if trP <= 0:
            return lower, 1.0, Xlo, Pm
        QP = cd.smat(self.Qp(pv))
        lq = np.linalg.eigvalsh(QP)
        r = max(abs(lq[0]), abs(lq[-1]))
        upper = (self.y @ pv + d * r) / (trP + d * r)
        return lower, upper, Xlo, Pm


def dr_margin(inst, h, time_limit=600.0, max_iter=2_000_000, check_every=20,
              res_frac=0.02, max_query_iter=100_000, record_trace=False,
              anderson=0, W0=None, theta0=None, use_extrap=False):
    """Certified bracket [lower, upper] for tau_tr using only the nu=1 map
    T_theta(W) = (W - Q|W| + theta I - Y)/2 and the FND-C009 certificates.

    Query policy (a certificate-driven version of FND-C011):
      * a query at theta runs T_theta from the current W (warm start; the
        certificates are valid for any W, so warm starts never affect
        validity), until either the iterate residual ||W - T W||_F drops below
        res_frac*h, or the target width is reached, or (for a query below the
        current upper bound) the lower certificate reaches theta - h/4;
      * phase 'dink': theta starts at 1 (always >= tau) and is replaced by the
        certified upper bound after each query (Dinkelbach step), until it
        moves by less than 4h;
      * phase 'extrap': three queries at theta = hi+6h, hi+4h, hi+2h; the
        corresponding primal certificates X_lo(theta) = Y - Q W are combined
        affinely (linear and quadratic Richardson extrapolation toward
        theta = hi).  Affine combinations preserve Pi X = Y, so the result is
        certified like any other primal point;
      * default (use_extrap=False) is the pure probe policy from the first
        query on; the dink/extrap phases are optional;
      * phase 'probe': theta <- upper - h/2 if the last query
        showed tau < theta, otherwise theta <- (lower+upper)/2.
    A query that hits max_query_iter is abandoned and the next query uses
    the midpoint.  Budget exhaustion returns the current certified bracket
    with termination_reason 'budget_*' (never a feasibility label).
    """
    cd = inst.cd
    d = cd.d
    t0 = time.time()
    W = np.zeros((d, d)) if W0 is None else W0.copy()
    c = inst.certify_primal(inst.Y)          # Y itself is primal feasible
    best_lo, lo_rec = c['lower'], c
    X_best = inst.Y.copy()
    lamY = c['lam_min_raw']
    best_hi, hi_rec = 1.0, None
    theta = 1.0 if theta0 is None else float(theta0)
    nq, it, qit = 1, 0, 0
    trace, queries = [], []
    reason = 'budget_iterations'
    hist_W, hist_F = [], []
    phase, extrapolated = ('dink' if use_extrap else 'probe'), False
    while it < max_iter:
        Wn, lam, V = inst.dr_step(W, theta)
        if anderson:
            fW = (Wn - W).ravel()
            hist_W.append(W.ravel().copy()); hist_F.append(fW.copy())
            if len(hist_W) > anderson + 1:
                hist_W.pop(0); hist_F.pop(0)
            if len(hist_W) >= 2:
                dF = np.diff(np.array(hist_F), axis=0).T
                dX = np.diff(np.array(hist_W), axis=0).T
                gam = np.linalg.lstsq(dF, fW, rcond=1e-10)[0]
                Wa = (W.ravel() + fW - (dX + dF) @ gam).reshape(d, d)
                Wa = 0.5 * (Wa + Wa.T)
                if np.all(np.isfinite(Wa)) and np.linalg.norm(Wa - W) < 10 * np.linalg.norm(fW) + 1e-12:
                    Wn = Wa
        it += 1
        qit += 1
        if it % check_every:
            W = Wn
            continue
        res = float(np.linalg.norm(Wn - W))
        W = Wn
        lo, hi, Xlo, Pm = inst.fp_certs(W)
        if lo > best_lo:
            cp = inst.certify_primal(Xlo)
            if cp['lower'] > best_lo:
                best_lo, lo_rec = cp['lower'], cp
                X_best = Xlo.copy()
        if hi < best_hi:
            cdl = inst.certify_dual(Pm)
            if cdl['upper'] < best_hi:
                best_hi, hi_rec = cdl['upper'], cdl
        if record_trace:
            trace.append((it, theta, float(lo), float(hi), res, best_lo, best_hi))
        if best_hi - best_lo <= h:
            reason = 'width_reached'
            break
        if time.time() - t0 > time_limit:
            reason = 'budget_time'
            break
        if phase == 'dink':
            res_tol = res_frac * max(h, 0.05 * (theta - best_lo))
            done_q = res < res_tol or qit >= max_query_iter
        elif phase == 'extrap':
            done_q = res < res_frac * h or qit >= max_query_iter
        else:
            done_q = (res < res_frac * h) or (theta < best_hi and best_lo >= theta - h / 4) \
                or qit >= max_query_iter
        if done_q:
            queries.append(dict(phase=phase, theta=theta, iters=qit, res=res, lo=best_lo,
                                hi=best_hi, abandoned=bool(qit >= max_query_iter)))
            nq += 1
            qit = 0
            hist_W, hist_F = [], []
            if phase == 'dink':
                if best_hi < theta and theta - best_hi > 4 * h:
                    theta = best_hi
                else:
                    phase = 'extrap'
                    ext_hi = best_hi
                    ext_thetas = [ext_hi + 6 * h, ext_hi + 4 * h, ext_hi + 2 * h]
                    ext_X = []
                    theta = ext_thetas[0]
            elif phase == 'extrap':
                ext_X.append((theta, Xlo.copy()))
                if len(ext_X) < len(ext_thetas):
                    theta = ext_thetas[len(ext_X)]
                else:
                    # affine combinations of primal-feasible points stay feasible:
                    # Richardson extrapolation of X(theta) to theta -> current upper bound
                    (ta, Xa), (tb, Xb), (tc, Xc) = ext_X
                    cands = []
                    for ts in [best_hi, best_hi - h / 2, best_hi + h / 2]:
                        cands.append(Xc + (Xc - Xb) * (ts - tc) / (tc - tb))
                        la = ((ts - tb) * (ts - tc)) / ((ta - tb) * (ta - tc))
                        lb = ((ts - ta) * (ts - tc)) / ((tb - ta) * (tb - tc))
                        lc = ((ts - ta) * (ts - tb)) / ((tc - ta) * (tc - tb))
                        cands.append(la * Xa + lb * Xb + lc * Xc)
                    for Xe in cands:
                        Xe = 0.5 * (Xe + Xe.T)
                        cp = inst.certify_primal(Xe)
                        if cp['lower'] > best_lo:
                            best_lo, lo_rec = cp['lower'], cp
                            X_best = Xe.copy()
                            extrapolated = True
                    if best_hi - best_lo <= h:
                        reason = 'width_reached'
                        break
                    phase = 'probe'
                    theta = max(best_hi - h / 2, best_lo + h / 2)
            else:
                if best_hi < theta:
                    theta_new = best_hi - h / 2
                else:
                    theta_new = 0.5 * (best_lo + best_hi)
                theta = max(theta_new, best_lo + h / 2)
    out = dict(lower=float(best_lo), upper=float(best_hi), iterations=it,
               theta_queries=nq, termination_reason=reason,
               elapsed=time.time() - t0, lamY=float(lamY), primal_rec=lo_rec,
               dual_rec=hi_rec, W=W, theta=float(theta), queries=queries,
               X_best=X_best, final_phase=phase, lower_from_extrapolation=extrapolated)
    if record_trace:
        out['trace'] = trace
    return out


# ------------------------------------------------------ interior-point oracle
def ipm_max_lambda_min(cd, X0, N, gap_tol=1e-7, max_newton=400, mu0=1.0,
                       sigma=0.2, verbose=False):
    """Independent reference: maximize lambda_min(X) over the affine slice
    X = X0 + smat(N z) (N: p x n orthonormal-ish columns) by a primal barrier
    path-following method on  t + mu log det(X - tI).
    Returns (X, Zc, t, mu): Zc = mu (X - tI)^{-1} is the approximate dual."""
    d, p = cd.d, cd.p
    n = N.shape[1]
    Nm = cd.smat(N.T)                    # n x d x d
    z = np.zeros(n)
    t = np.linalg.eigvalsh(X0)[0] - 1.0
    mu = mu0
    Id = np.eye(d)

    def Fval(z, t):
        return X0 + cd.smat(N @ z) - t * Id

    Fm = Fval(z, t)
    newton = 0
    while newton < max_newton:
        Lc = np.linalg.cholesky(Fm)
        Li = sla.solve_triangular(Lc, Id, lower=True)     # L^{-1}
        Finv = Li.T @ Li
        # gradient of phi = t + mu logdet F (maximize)
        gz = mu * np.einsum('kij,ji->k', Nm, Finv)
        gt = 1.0 - mu * np.trace(Finv)
        g = np.append(gz, gt)
        # Hessian = -mu * Gram of L^{-1} A L^{-T}
        B = Li @ Nm @ Li.T                                 # n x d x d
        Bt = -(Li @ Li.T)
        Bs = cd.svec(np.concatenate([B, Bt[None]], 0))     # (n+1) x p
        G = Bs @ Bs.T
        try:
            cf = sla.cho_factor(mu * G)
            dx = sla.cho_solve(cf, g)
        except np.linalg.LinAlgError:
            dx = np.linalg.lstsq(mu * G, g, rcond=None)[0]
        lam2 = g @ dx
        # damped Newton step (self-concordant: step 1/(1+lambda) is safe)
        step = 1.0 if lam2 < 0.25 * mu else 1.0 / (1.0 + np.sqrt(lam2 / mu))
        while True:
            zn, tn = z + step * dx[:-1], t + step * dx[-1]
            Fn = Fval(zn, tn)
            try:
                np.linalg.cholesky(Fn)
                break
            except np.linalg.LinAlgError:
                step *= 0.5
        z, t, Fm = zn, tn, Fn
        newton += 1
        if mu * d < gap_tol:
            final_steps = locals().get('final_steps', 0) + 1
            if lam2 < 1e-10 * mu or final_steps > 40:
                break
        elif lam2 < 1e-3 * mu:
            mu *= sigma
    X = X0 + cd.smat(N @ z)
    Fi = np.linalg.inv(Fm)
    Zc = mu * 0.5 * (Fi + Fi.T)
    return X, Zc, float(t), float(mu), newton


def ipm_trace_margin(inst, gap_tol=1e-7):
    t0 = time.time()
    X, Zc, t, mu, nn = ipm_max_lambda_min(inst.cd, inst.Y, inst.N, gap_tol=gap_tol)
    cp = inst.certify_primal(X)
    cdual = inst.certify_dual(Zc)
    return dict(lower=cp['lower'], upper=cdual['upper'], X=X, Zc=Zc, primal_rec=cp,
                dual_rec=cdual, newton=nn, elapsed=time.time() - t0, mu=mu)


# ---------------------------------------------------------- affine margins
class AffineInstance:
    """tau_aff(b) = max{lambda_min X : <A_i, X> = b_i}, rows F (m x p) full rank."""

    def __init__(self, cd, F, b=None):
        self.cd, self.F = cd, F
        m = F.shape[0]
        self.m = m
        self.b = np.ones(m) if b is None else np.asarray(b, float)
        Qf, Rf = sla.qr(F.T, mode='full')
        self.Qr, self.R = Qf[:, :m], Rf[:m, :]
        self.N = Qf[:, m:]
        self.sv = sla.svdvals(self.R)
        self.set_rhs(self.b)

    def set_rhs(self, b):
        self.b = np.asarray(b, float)
        # min-norm solution: F x = b, x = Qr R^{-T} b
        self.x0 = self.Qr @ sla.solve_triangular(self.R, self.b, trans='T')
        self.X0 = self.cd.smat(self.x0)

    def certify_primal(self, X):
        cd = self.cd
        x = cd.svec(X)
        r = self.F @ x - self.b
        res = np.linalg.norm(r) + cd.p * EPS * np.linalg.norm(self.F) * np.linalg.norm(x)
        rep = res / self.sv[-1]
        lam = np.linalg.eigvalsh(X)
        eigerr = 10 * cd.d * EPS * max(abs(lam[0]), abs(lam[-1]))
        return dict(lower=float(lam[0] - eigerr - rep), repair_bound=float(rep))

    def certify_dual(self, Zmat):
        """Z = sum y_i A_i (rows A_i PSD).  If Z is PSD: tau <= b.y / Tr Z.
        Otherwise split Z = Z_+ - Z_- and use the a-priori bound
        lambda_max(X) <= t + (sum b - t Tr Ctot)/lambda_min(Ctot), Ctot = sum A_i,
        valid for any feasible X with lambda_min X = t, which gives
        tau <= (b.y + sum(b) TrZ_-/lmin) / (TrZ_+ - TrZ_- + TrCtot TrZ_-/lmin)
        whenever the denominator is positive.  Eigenvalues within the
        backward-error allowance are counted on the unfavourable side."""
        cd = self.cd
        x = cd.svec(Zmat)
        y = sla.solve_triangular(self.R, self.Qr.T @ x)
        Z = cd.smat(self.F.T @ y)
        lam = np.linalg.eigvalsh(Z)
        eigerr = 10 * cd.d * EPS * max(abs(lam[0]), abs(lam[-1])) \
            + cd.p * EPS * np.linalg.norm(self.F) * np.linalg.norm(y)
        if not hasattr(self, '_ctot'):
            Ct = cd.smat(self.F.sum(0))
            lc = np.linalg.eigvalsh(Ct)
            self._ctot = (float(np.trace(Ct)), float(lc[0] * (1 - 1e-12) - 10 * cd.d * EPS * lc[-1]))
        trC, lminC = self._ctot
        trp = float(np.sum(np.clip(lam - eigerr, 0, None)))
        trm = float(np.sum(np.clip(-lam + eigerr, 0, None)))
        by = float(self.b @ y)
        sb = float(self.b.sum())
        if trm > 0 and lminC > 0:
            den = trp - trm + trC * trm / lminC
            num = by + sb * trm / lminC
        else:
            den, num = trp - trm, by
        trZ = float(y @ self.F[:, cd.diag_pos].sum(1))
        if not den > 0:
            return dict(upper=np.inf, y=y / max(trZ, 1e-300), ok=False)
        ub = num / den
        ub += 8 * EPS * (abs(ub) + abs(by) / den + 1e-300)
        return dict(upper=float(ub), y=y / trZ, ok=True, Z=Z / trZ, negative_part_trace=trm / max(trZ, 1e-300))

    def margin(self, gap_tol=1e-7):
        X, Zc, t, mu, nn = ipm_max_lambda_min(self.cd, self.X0, self.N, gap_tol=gap_tol)
        cp = self.certify_primal(X)
        cdl = self.certify_dual(Zc)
        return dict(lower=cp['lower'], upper=cdl['upper'], y=cdl['y'], X=X,
                    ok=cdl['ok'], newton=nn)


# ---------------------------------------------------------------- utilities
C_STAR = 16.0 / (9.0 * np.pi ** 2)
SIGMA2 = 4.0 / np.pi ** 2 - 0.25


def witness_diagnostics(inst, X, Zn, Zeig):
    """Scales of the trace-gauge witness pair."""
    d = inst.cd.d
    lamX = np.linalg.eigvalsh(X)
    gaps = lamX - lamX[0]
    zs = np.sort(Zeig)[::-1]
    zr = zs / zs[0] if zs[0] > 0 else zs
    numrank = int(np.sum(zr > 1e-4))
    eff_rank = float((zs.sum()) ** 2 / (zs @ zs)) if zs[0] > 0 else 0.0
    nz_gap = float(gaps[numrank]) if numrank < d else float('nan')
    return dict(witness_frobenius_norm=float(np.linalg.norm(Zn)),
                witness_operator_norm=float(zs[0]),
                effective_rank=eff_rank, numerical_rank_rel1e4=numrank,
                smallest_nonzero_complementary_eigenvalue_estimate=nz_gap,
                primal_gap_second=float(gaps[1]))


# ------------------------------------------------ accelerated variant (WP07-L4)
def fap_margin(inst, h, time_limit=600.0, max_iter=2_000_000, check_every=10,
               res_frac=0.02, max_query_iter=200_000, restart=True, min_query=100, sign_only=False):
    """Same certified bracket as dr_margin, but each theta query runs the
    accelerated alternating projection of WP07 (FISTA with step 1 on the dual
    energy phi_s(N) = ||B + Pi N||_F^2/2 over N PSD, B = theta I - Y), with
    function-value adaptive restart.  With W = B - Q N this is the nu=1 map with
    deterministic momentum on the negative part; U_theta = (B + Pi N_*) and the
    breakpoint tau are unchanged.  Certificates: primal X = Y + Q N (Pi X = Y
    for any N), dual from P = B + Pi N (in S, shifted to PSD inside
    certify_dual).  Both are valid for every iterate, so momentum and restarts
    never affect validity.  Query policy = probe policy of dr_margin."""
    cd = inst.cd
    d = cd.d
    Id = np.eye(d)
    t0 = time.time()
    c = inst.certify_primal(inst.Y)
    best_lo, lo_rec, X_best = c['lower'], c, inst.Y.copy()
    lamY = c['lam_min_raw']
    best_hi, hi_rec = 1.0, None
    theta = 1.0
    N = np.zeros((d, d))
    Nprev, V, tk = N.copy(), N.copy(), 1.0
    phi_prev = np.inf
    nq, it, qit, restarts = 1, 0, 0, 0
    queries = []
    reason = 'budget_iterations'

    def Qmat(X):
        return cd.smat(inst.Qp(cd.svec(X)))

    while it < max_iter:
        B = theta * Id - inst.Y
        G = Qmat(V) - B
        lam, E = np.linalg.eigh(G)
        Nn = (E * np.clip(lam, 0, None)) @ E.T
        it += 1; qit += 1
        if it % check_every == 0:
            QN = Qmat(Nn)
            Xp = B + Nn - QN                      # B + Pi N  (in S)
            phi = 0.5 * np.sum(Xp * Xp)
            if restart and phi > phi_prev:
                tk, V = 1.0, Nn.copy()
                restarts += 1
            phi_prev = phi
            res = float(np.linalg.norm(Nn - Nprev))
            Xlo = inst.Y + QN
            lo = np.linalg.eigvalsh(Xlo)[0]
            if lo > best_lo:
                cp = inst.certify_primal(Xlo)
                if cp['lower'] > best_lo:
                    best_lo, lo_rec, X_best = cp['lower'], cp, Xlo.copy()
            lx = np.linalg.eigvalsh(Xp)
            Zc = Xp + max(-lx[0], 0) * Id
            trZ = np.trace(Zc)
            hi_fp = float(np.sum(inst.Y * Zc) / trZ) if trZ > 1e-14 else 1.0
            if hi_fp < best_hi:
                cdl = inst.certify_dual(Xp)
                if cdl['upper'] < best_hi:
                    best_hi, hi_rec = cdl['upper'], cdl
            if best_hi - best_lo <= h:
                reason = 'width_reached'
                Nprev = Nn
                break
            if sign_only and (best_lo >= 0 or best_hi < 0):
                reason = 'sign_resolved'
                break
            if time.time() - t0 > time_limit:
                reason = 'budget_time'
                break
            done_q = (res < res_frac * h and qit >= min_query) or (theta < best_hi and best_lo >= theta - h / 4) \
                or qit >= max_query_iter
            if done_q:
                queries.append(dict(theta=theta, iters=qit, res=res, lo=best_lo, hi=best_hi))
                theta_new = best_hi - h / 2 if best_hi < theta else 0.5 * (best_lo + best_hi)
                theta = max(theta_new, best_lo + h / 2)
                nq += 1; qit = 0
                tk, V, Nprev, phi_prev = 1.0, Nn.copy(), Nn.copy(), np.inf
                continue
        tn = 0.5 * (1 + np.sqrt(1 + 4 * tk * tk))
        V = Nn + ((tk - 1) / tn) * (Nn - Nprev)
        Nprev, tk = Nn, tn
    return dict(lower=float(best_lo), upper=float(best_hi), iterations=it, theta_queries=nq,
                termination_reason=reason, elapsed=time.time() - t0, lamY=float(lamY),
                primal_rec=lo_rec, dual_rec=hi_rec, X_best=X_best, queries=queries,
                restarts=restarts, solver='FAP (FISTA dual, adaptive restart)')
