#!/usr/bin/env python3
"""Independent spectral check of the trace-cone first variation.

This is a numerical calibration, not a proof of an asymptotic theorem.
"""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import json
import math
import time
from pathlib import Path
import numpy as np

OUT = Path(__file__).parent / "cone_deformation_check.json"

def projected_energy(eigenvalues, t):
    """Exact spectral active-set formula in real arithmetic."""
    h = np.sort(eigenvalues)[::-1]
    d = len(h)
    a = 2*t+t*t
    k = np.arange(d+1)
    sums = np.concatenate(([0.], np.cumsum(h)))
    shifts = (t*h.mean()-a*sums/d)/(1+a*k/d)
    lower = np.concatenate(([np.inf], h))
    upper = np.concatenate((h, [-np.inf]))
    valid = (lower+shifts >= -1e-12) & (upper+shifts <= 1e-12)
    choices = np.flatnonzero(valid)
    if not len(choices):
        raise RuntimeError("No spectral active set found")
    shift = shifts[choices[0]]
    x = np.maximum(h+shift, 0.)
    energy = float(x@x+a*x.sum()**2/d)
    residual = float(abs(shift - t*h.mean() + a*x.mean()))
    return energy, residual

def main():
    seed = 712091523
    plan = [(16,4000),(32,4000),(64,3000),(128,2000),(256,1000)]
    c_values = [-2.,-1.,1.,2.]
    results = []
    started = time.time()
    for d,n in plan:
        rng = np.random.default_rng(np.random.SeedSequence([seed,d]))
        rows = []
        derivatives = []
        max_residual = 0.
        max_remainder_ratio = 0.
        for _ in range(n):
            a = rng.standard_normal((d,d))
            h = np.linalg.eigvalsh((a+a.T)/2)
            hp = np.maximum(h,0.)
            hm = np.maximum(-h,0.)
            f0 = float(hp@hp)
            der = float(-2*hp.sum()*hm.sum()/d)
            derivatives.append(der/d**2)
            diffs = []
            for c in c_values:
                t = c/d
                ft,resid = projected_energy(h,t)
                diffs.append((ft-f0)/d)
                max_residual = max(max_residual,resid)
                max_remainder_ratio = max(max_remainder_ratio,
                    abs(ft-f0-t*der)/(t*t*float(h@h)))
            rows.append(diffs)
        rows = np.asarray(rows)
        derivatives = np.asarray(derivatives)
        result = dict(d=d,n=n,mean_D_over_d2=float(derivatives.mean()),
            se_D_over_d2=float(derivatives.std(ddof=1)/math.sqrt(n)),
            maximum_active_set_residual=max_residual,
            maximum_observed_remainder_ratio=max_remainder_ratio,
            deformations=[
                dict(c=c,predicted_limit=-16*c/(9*math.pi**2),
                     mean_energy_difference_over_d=float(rows[:,j].mean()),
                     standard_error=float(rows[:,j].std(ddof=1)/math.sqrt(n)))
                for j,c in enumerate(c_values)])
        results.append(result)
        print(json.dumps(result),flush=True)
        OUT.write_text(json.dumps(dict(status="partial",seed=seed,plan=plan,
            results=results,elapsed_seconds=time.time()-started),indent=2)+"\n")
    OUT.write_text(json.dumps(dict(status="complete",seed=seed,plan=plan,
        results=results,elapsed_seconds=time.time()-started,
        theoretical_derivative_limit=-16/(9*math.pi**2),
        interpretation="Numerical first-variation and sign calibration only; no asymptotic proof.",
        float64_rigorous=False),indent=2)+"\n")

if __name__ == "__main__":
    main()
