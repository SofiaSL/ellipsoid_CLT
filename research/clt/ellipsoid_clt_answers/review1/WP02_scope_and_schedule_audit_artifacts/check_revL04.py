"""Float64 numerical check (not an exact certificate) of REV-L04 and of the same-ensemble sanity check.
f_lam(z)=z^2/(lam+z^2); Y Rademacher, Z standard normal (no randomness: quadrature)."""
import numpy as np, sympy as sp
from scipy.integrate import quad
z = sp.symbols('z')
for lam in [1e-1, 1e-2, 1e-3, 1e-4]:
    EY = 1 / (lam + 1)  # f(+-1)
    EZ = quad(lambda x: x**2 / (lam + x**2) * np.exp(-x**2 / 2) / np.sqrt(2 * np.pi), -40, 40, points=[0], limit=400, epsabs=1e-14)[0]
    f = z**2 / (lam + z**2)
    f4 = float(sp.diff(f, z, 4).subs(z, 0)); f6 = float(sp.diff(f, z, 6).subs(z, 0))
    print(f"lam={lam:g}  EfY-EfZ={EY-EZ:.6e}  sqrt(pi*lam/2)={np.sqrt(np.pi*lam/2):.6e}  "
          f"quartic=(EY4-EZ4)f4(0)/24={(1-3)*f4/24:.4e} (-2*(-12/lam^2)/24=2/lam^2={2/lam**2:.4e})  "
          f"sixth majorant at t=0 >= (EY6+EZ6)|f6(0)|/720={(1+15)*abs(f6)/720:.4e} (16/lam^3={16/lam**3:.4e})  "
          f"same-ensemble (Y vs Y'): true difference 0, majorant >= {2*abs(f6)/720:.4e}")
