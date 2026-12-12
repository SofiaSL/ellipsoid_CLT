"""Meaningful mathematical regression tests; run with unittest discovery."""
import unittest

import numpy as np
from scipy import linalg

from ellipsoid_search.solver import (
    _to_original, adjoint, centered, forward, project_spectraplex,
    solve, tracefree, verify_dual, whiten,
)


class SolverTests(unittest.TestCase):
    def test_operator_adjoint(self):
        rng = np.random.default_rng(7)
        X = rng.normal(size=(23, 7))
        S = rng.normal(size=(7, 7))
        S = (S + S.T) / 2
        y = centered(rng.normal(size=23))
        self.assertAlmostEqual(float(forward(X, S) @ y), float(np.sum(S * adjoint(X, y))), places=11)

    def test_column_whitening_is_congruence(self):
        rng = np.random.default_rng(8)
        X = rng.normal(size=(25, 6)) * np.arange(1, 7)
        B, R, scale = whiten(X)
        T = rng.normal(size=(6, 6))
        T = T @ T.T
        np.testing.assert_allclose(B.T @ B, np.eye(6) * 25 / 6, atol=1e-12)
        np.testing.assert_allclose(forward(B, T), forward(X, _to_original(T, R, scale)), rtol=2e-13)

    def test_projection(self):
        M = np.array([[2., 1., -2.], [1., -4., 1.], [-2., 1., 1.]])
        P = project_spectraplex(M, 0.03)
        self.assertAlmostEqual(float(np.trace(P)), 1.0, places=13)
        self.assertGreaterEqual(float(linalg.eigvalsh(P)[0]), 0.01 - 1e-13)

    def test_explicit_infeasibility(self):
        # S_11=1 and 4 S_11=1 are incompatible.
        X = np.array([[1., 0.], [0., 1.], [2., 0.]])
        cert = verify_dual(X, np.array([-2., 1., 1.]))
        self.assertTrue(cert["accepted"])
        answer = solve(X, dtype="float64", max_iter=100, check_every=10)
        self.assertEqual(answer["status"], "infeasible")

    def test_dual_cancellation_is_not_a_certificate(self):
        # This is feasible with S=1/9.  A signed dot product may round to a
        # tiny positive number; a purely relative eigenvalue test is unsafe.
        X = np.full((3, 1), 3.0)
        rng = np.random.default_rng(1729)
        rng.standard_normal(3)
        y = rng.standard_normal(3)
        cert = verify_dual(X, y)
        self.assertFalse(cert["accepted"])
        self.assertGreater(cert["accumulation_guard"], 0)
        self.assertEqual(solve(X)["status"], "feasible")

    def test_invalid_verification_parameters_are_rejected(self):
        X = np.eye(2)
        for value in [0.0, -1.0, np.nan, np.inf]:
            with self.assertRaises(ValueError):
                solve(X, certificate_tol=value)
            with self.assertRaises(ValueError):
                solve(X, equality_tol=value)
            with self.assertRaises(ValueError):
                verify_dual(X, np.array([1., -1.]), certificate_tol=value)
        with self.assertRaises(ValueError):
            solve(X, cg_maxiter=0)

    def test_primal_witness(self):
        X = np.array([[1., 0.], [0., 1.], [2**-0.5, 2**-0.5]])
        answer = solve(X, dtype="float32", max_iter=100, check_every=10)
        self.assertEqual(answer["status"], "feasible")
        S = answer["_witness"]
        self.assertGreater(linalg.eigvalsh(S)[0], 0)
        np.testing.assert_allclose(forward(X, S), 1, atol=1e-10)

    def test_underdetermined_rows(self):
        X = np.random.default_rng(12).normal(size=(3, 7))
        answer = solve(X)
        self.assertEqual(answer["status"], "feasible")
        np.testing.assert_allclose(forward(X, answer["_witness"]), 1, atol=1e-10)

    def test_two_dimensional_exact_linear_reference(self):
        # With d=2,n=3 the three equalities uniquely determine the symmetric
        # matrix.  This reference does not use the optimization implementation.
        rng = np.random.default_rng(20261210)
        tested = 0
        for _ in range(50):
            X = rng.normal(size=(3, 2))
            A = np.column_stack((X[:, 0]**2, 2*X[:, 0]*X[:, 1], X[:, 1]**2))
            if np.linalg.cond(A) > 1e7:
                continue
            a, b, c = np.linalg.solve(A, np.ones(3))
            ref = linalg.eigvalsh(np.array([[a, b], [b, c]]))
            if abs(ref[0]) < 1e-7 * max(abs(ref).max(), 1):
                continue
            expected = "feasible" if ref[0] > 0 else "infeasible"
            answer = solve(X, dtype="float64", max_iter=5000, check_every=25)
            self.assertEqual(answer["status"], expected)
            tested += 1
        self.assertGreaterEqual(tested, 40)

    def test_limit_remains_unknown(self):
        X = np.random.default_rng(1267).normal(size=(288, 32))
        answer = solve(X, max_iter=1)
        self.assertEqual(answer["status"], "unknown")

    def test_prefix_warm_coordinates(self):
        X = np.random.default_rng(400).normal(size=(30, 8))
        first = solve(X[:12], dtype="float64", max_iter=500, check_every=25)
        second = solve(X[:16], dtype="float64", max_iter=1000, check_every=25, warm=first["_warm"])
        cold = solve(X[:16], dtype="float64", max_iter=1000, check_every=25)
        self.assertEqual(second["status"], cold["status"])


if __name__ == "__main__":
    unittest.main()
