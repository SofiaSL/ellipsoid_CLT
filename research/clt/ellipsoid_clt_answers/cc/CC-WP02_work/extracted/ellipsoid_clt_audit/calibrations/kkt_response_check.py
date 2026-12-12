#!/usr/bin/env python3
"""Finite-dimensional calibration of the retained-intercept KKT derivatives.

This checks a deterministic smooth SDP-like optimization against reoptimized
finite differences. It is not a test of the critical asymptotics. Dependencies:
NumPy and SciPy. Run: python kkt_response_check.py
"""

import json
import numpy as np
from scipy.linalg import expm, expm_frechet
from scipy.optimize import minimize


def main():
    seed = 12082028
    rng = np.random.default_rng(seed)
    d, m = 3, 4
    lam, mu, beta = 0.7, 0.2, 3.0

    basis = []
    for a in range(d):
        for b in range(a + 1, d):
            C = np.zeros((d, d))
            C[a, b] = C[b, a] = 1 / np.sqrt(2)
            basis.append(C)
    for a in range(1, d):
        diag = np.r_[np.ones(a), -a, np.zeros(d - a - 1)]
        basis.append(np.diag(diag / np.sqrt(a * (a + 1))))
    basis = np.asarray(basis)
    n = len(basis)
    P = np.eye(m) - np.ones((m, m)) / m

    B = rng.normal(size=(m, d, d))
    B = (B + B.transpose(0, 2, 1)) / 2
    A = rng.normal(size=(d, d))
    A = (A + A.T) / 2
    A -= np.trace(A) * np.eye(d) / d
    A /= np.linalg.norm(A)

    def solve(rows, initial=None):
        b = np.einsum("iab,kab->ik", rows, basis)
        a = np.trace(rows, axis1=1, axis2=2)
        centered_b, centered_a = P @ b, P @ a

        def objective_and_gradient(x):
            X = np.eye(d) + np.einsum("k,kab->ab", x, basis)
            E = expm(-beta * X)
            normalizer = np.trace(E)
            rho = E / normalizer
            residual = centered_b @ x + centered_a
            value = (
                np.log(normalizer) / beta
                + mu * np.dot(x, x) / 2
                + np.dot(residual, residual) / (2 * lam)
            )
            gradient = (
                -np.einsum("ab,kab->k", rho, basis)
                + mu * x
                + centered_b.T @ residual / lam
            )
            return value, gradient

        solution = minimize(
            objective_and_gradient,
            np.zeros(n) if initial is None else initial,
            jac=True,
            method="BFGS",
            options={"gtol": 1e-12, "maxiter": 2000},
        )
        gradient = objective_and_gradient(solution.x)[1]
        return -solution.fun, solution.x, np.linalg.norm(gradient)

    value, x, stationarity = solve(B)
    X = np.eye(d) + np.einsum("k,kab->ab", x, basis)
    E = expm(-beta * X)
    normalizer = np.trace(E)
    b = np.einsum("iab,kab->ik", B, basis)
    centered_b = b - b.mean(axis=0)
    residual = np.einsum("iab,ab->i", B, X)
    residual -= residual.mean()

    # The Hessian of minus the smooth minimum on the traceless space.
    K = np.empty((n, n))
    for j, C in enumerate(basis):
        derivative_exp = expm_frechet(-beta * X, -beta * C, compute_expm=False)
        derivative_rho = (
            derivative_exp / normalizer
            - E * np.trace(derivative_exp) / normalizer**2
        )
        K[:, j] = -np.einsum("ab,kab->k", derivative_rho, basis)
    inverse_hessian = np.linalg.inv(
        K + mu * np.eye(n) + centered_b.T @ centered_b / lam
    )

    a_coordinates = np.einsum("ab,kab->k", A, basis)
    inner_X_A = np.sum(A * X)
    response = residual[0] * a_coordinates + inner_X_A * centered_b[0]
    analytic_gradient = -residual[0] * inner_X_A / lam
    analytic_hessian = (
        -(1 - 1 / m) * inner_X_A**2 / lam
        + response @ inverse_hessian @ response / lam**2
    )

    checks = []
    for step in [1e-3, 5e-4, 2e-4]:
        plus, minus = B.copy(), B.copy()
        plus[0] += step * A
        minus[0] -= step * A
        value_plus, _, stationarity_plus = solve(plus, x)
        value_minus, _, stationarity_minus = solve(minus, x)
        checks.append(
            {
                "step": step,
                "finite_difference_gradient": (value_plus - value_minus) / (2 * step),
                "finite_difference_hessian": (value_plus - 2 * value + value_minus) / step**2,
                "plus_stationarity_norm": float(stationarity_plus),
                "minus_stationarity_norm": float(stationarity_minus),
            }
        )
    print(
        json.dumps(
            {
                "purpose": "Finite-d KKT sign/factor calibration only; no asymptotic inference",
                "seed": seed,
                "d": d,
                "m": m,
                "lambda": lam,
                "mu": mu,
                "beta": beta,
                "stationarity_norm": float(stationarity),
                "analytic_gradient": float(analytic_gradient),
                "analytic_hessian": float(analytic_hessian),
                "checks": checks,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
