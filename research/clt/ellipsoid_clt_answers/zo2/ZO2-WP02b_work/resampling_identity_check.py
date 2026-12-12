"""Exact (rational) check of the corrected double-resampling identity (ZO2-C07 repair).
Setting: independent u_1..u_n, each uniform on a finite set; eta_i = sigma_i(u_i) * f_i(u_{-i}),
with E sigma_i = 0 (own-decoupled: test f_i independent of u_i, bracket sigma_i centered).
Delta_j eta_i = eta_i - eta_i^[j], eta_i^[j] = eta_i with u_j replaced by an independent copy u_j''.
Claim (T4): E(sum eta)^2 = sum_i E eta_i^2 + sum_{i!=j} E[Delta_j eta_i * Delta_i eta_j]
          = sum_i E eta_i^2 + sum_{i!=j} E[eta_i (eta_j - eta_j^[i])].
Also evaluates the misindexed version (cross term with both factors' tests resampled in i too early),
which vanishes identically and therefore fails (Rademacher example eta_1=eta_2=e1 e2: 4 vs 2)."""
import itertools, json, random
from fractions import Fraction as Fr

random.seed(3)
n, S = 3, [0, 1, 2]
sig = [{0: Fr(1), 1: Fr(-2), 2: Fr(1)}, {0: Fr(2), 1: Fr(-1), 2: Fr(-1)}, {0: Fr(1), 1: Fr(0), 2: Fr(-1)}]
ftab = [{k: Fr(random.randint(-4, 4)) for k in itertools.product(S, repeat=n - 1)} for _ in range(n)]

def eta(i, u):
    return sig[i][u[i]] * ftab[i][tuple(u[k] for k in range(n) if k != i)]

def E(fun, nvar):
    tot = Fr(0); cnt = 0
    for w in itertools.product(S, repeat=nvar):
        tot += fun(w); cnt += 1
    return tot / cnt

lhs = E(lambda u: sum(eta(i, u) for i in range(n)) ** 2, n)
diag = sum(E(lambda u, i=i: eta(i, u) ** 2, n) for i in range(n))
cross_sym = Fr(0); cross_one = Fr(0)
for i in range(n):
    for j in range(n):
        if i == j: continue
        def f(w, i=i, j=j):  # w = (u_1..u_n, u_i'', u_j'')
            u = list(w[:n]); ui2, uj2 = w[n], w[n + 1]
            uj = u.copy(); uj[j] = uj2  # u with j resampled
            ui = u.copy(); ui[i] = ui2  # u with i resampled
            return (eta(i, u) - eta(i, uj)) * (eta(j, u) - eta(j, ui))
        cross_sym += E(f, n + 2)
        def g(w, i=i, j=j):
            u = list(w[:n]); ui = u.copy(); ui[i] = w[n]
            return eta(i, u) * (eta(j, u) - eta(j, ui))
        cross_one += E(g, n + 1)
out = {'E(sum eta)^2': str(lhs), 'diag': str(diag), 'cross_symmetric_double_resampling': str(cross_sym),
       'cross_one_sided': str(cross_one), 'identity_holds': lhs == diag + cross_sym == diag + cross_one,
       'misindexed_formula_value(diag only)': str(diag)}
# Rademacher regression from the handoff
r = [(a, b) for a in (-1, 1) for b in (-1, 1)]
true2 = Fr(sum((2 * a * b) ** 2 for a, b in r), 4)
cr = Fr(0)
for (a, b) in r:
    for a2 in (-1, 1):
        for b2 in (-1, 1):
            cr += Fr((a * b - a * b2) * (a * b - a2 * b), 16)
out['rademacher'] = {'true_second_moment': str(true2), 'diag': '2', 'cross_symmetric': str(2 * cr),
                     'diag_plus_cross': str(2 + 2 * cr)}
print(json.dumps(out, indent=1))
json.dump(out, open('resampling_identity_out.json', 'w'), indent=1)
