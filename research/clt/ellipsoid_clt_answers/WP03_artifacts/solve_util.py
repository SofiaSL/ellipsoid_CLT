import cvxpy as cp, warnings
def robust_solve(prob):
    last='fail'
    for kw in [dict(solver=cp.CLARABEL,tol_gap_abs=1e-10,tol_gap_rel=1e-10,tol_feas=1e-10),
               dict(solver=cp.CLARABEL,tol_gap_abs=1e-8,tol_gap_rel=1e-8,tol_feas=1e-8),
               dict(solver=cp.CLARABEL), dict(solver=cp.SCS,eps=1e-9,max_iters=200000)]:
        try:
            with warnings.catch_warnings():
                warnings.simplefilter('ignore'); prob.solve(**kw)
            if prob.status=='optimal': return 'optimal' if kw['solver']==cp.CLARABEL else 'optimal_scs'
            if prob.status=='optimal_inaccurate': last='inaccurate'
        except cp.error.SolverError:
            pass
    return last
