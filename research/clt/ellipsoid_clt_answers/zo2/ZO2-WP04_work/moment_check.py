"""Exact check of E<Q,W>^k, k<=4, for Q=(gg^T-I)/sqrt2 via cumulants of sum_i l_i(z_i^2-1)/sqrt2,
against Monte Carlo; and E<H,W>^k for canonical Frobenius Gaussian H."""
import numpy as np
rng=np.random.default_rng(5); d=5
A=rng.standard_normal((d,d)); W=(A+A.T)/2; l=np.linalg.eigvalsh(W)
F2=(l**2).sum(); T3=(l**3).sum(); T4=(l**4).sum()
pred_Q=[0.0, F2, 2*np.sqrt(2)*T3, 3*F2**2+12*T4]; pred_H=[0.0,F2,0.0,3*F2**2]
n=4_000_000; z=rng.standard_normal((n,d)); s=((z**2-1)@l)/np.sqrt(2)
mcQ=[np.mean(s**k) for k in (1,2,3,4)]
print('pred_Q',pred_Q); print('mc_Q  ',mcQ)
