"""Finite exact calibrations for the conditional CDF and the comparison SDPs."""

import math
import unittest

import numpy as np
from scipy.special import betainc
from threadpoolctl import threadpool_limits

from scripts.global_capacity import capacity, conditional_cdf, gaussian_gram_design


class CapacityTests(unittest.TestCase):
    def test_radial_density_against_two_row_exact_law(self):
        theta = np.array([1.0, -1.0]) / math.sqrt(2)
        radii = np.linspace(0.0, math.sqrt(2), 21)
        a = radii / math.sqrt(2)
        for d in (2, 9, 32):
            for beta in (np.array([0.5, 0.5]), np.array([0.35, 0.65])):
                # Given theta, w1/w2 is (beta2/beta1)*G2/G1 conditioned on >=1,
                # for two independent Gamma(d,1) variables.
                b = beta[1] / beta[0]
                z = (1 + a) / (1 + a + b * (1 - a))
                direct = betainc(d, d, z)
                at_one = betainc(d, d, 1 / (1 + b))
                expected = (direct - at_one) / (1 - at_one)
                computed = conditional_cdf(d, beta, theta, radii)
                np.testing.assert_allclose(computed, expected, atol=3e-10, rtol=0)

    def test_analytic_diagonal_capacity(self):
        rows = np.array([np.diag([2.0, 0.0]), np.diag([0.0, 2.0])])
        theta = np.array([1.0, -1.0]) / math.sqrt(2)
        x = capacity(rows, theta, np.array([0.8, 1.2]), 1e-6, 1500)
        self.assertLessEqual(x["lower"], math.sqrt(2))
        self.assertGreaterEqual(x["upper"], math.sqrt(2))
        self.assertLess(x["upper"] - x["lower"], 1e-6)
        self.assertEqual(x["raw"], "feasible")

    def test_gaussian_gram_capacity_with_common_rotated_noise(self):
        with threadpool_limits(limits=1):
            for d in (8, 12, 16):
                m = d * (d + 1) // 4
                rng = np.random.default_rng(40213 + d)
                R, ghost = rng.chisquare(d, (2, m))
                w = d / R
                theta = w / w.mean() - 1
                theta /= np.linalg.norm(theta)
                b = np.sqrt(2 * ghost / R)
                noise = rng.normal(size=(m, d, d))
                noise = (noise + noise.transpose(0, 2, 1)) / 2
                noise -= (noise.trace(axis1=1, axis2=2) / d)[:, None, None] * np.eye(d)
                p, q = 1 / b, theta / b
                h = np.linalg.norm(p)
                q_perp = q - p * (p @ q) / (h * h)
                q_perp /= np.linalg.norm(q_perp)
                e = np.full(m, 1 / math.sqrt(m))
                v = np.zeros(m)
                v[:2] = np.array([1.0, -1.0]) / math.sqrt(2)

                def reflection(source, target):
                    direction = source - target
                    direction /= np.linalg.norm(direction)
                    return np.eye(m) - 2 * np.outer(direction, direction)

                rot1 = reflection(p / h, e)
                rot2 = reflection(rot1 @ q_perp, v)
                rot = rot2 @ rot1
                h_rotated = np.einsum("mn,nij->mij", rot, noise)
                original = capacity(
                    np.eye(d) + b[:, None, None] * noise, theta, R / d, 2e-5, 6000
                )
                canonical, axis = gaussian_gram_design(h_rotated, p @ p, p @ q, q @ q)
                # The new equations have p mapped to 1 and q to axis. A
                # synthetic positive radius vector here validates those
                # transformed equations and does not affect the capacity.
                reduced = capacity(canonical, axis, 1 / (1 + 0.5 * axis), 2e-5, 6000)
                self.assertLessEqual(
                    max(original["lower"], reduced["lower"]),
                    min(original["upper"], reduced["upper"]),
                )
                self.assertLess(original["upper"] - original["lower"], 2e-5)
                self.assertLess(reduced["upper"] - reduced["lower"], 2e-5)


if __name__ == "__main__":
    unittest.main()
