import json
import math
import unittest

import numpy as np
from scipy.special import ndtr

from ellipsoid_search.analysis import _objective, summarize, wilson_interval


def counts_records(d, beta=0.31, sigma=0.42, each=2000, offsets=(-0.7, -0.3, 0.1, 0.5, 0.9, 1.3)):
    records = []
    for offset in offsets:
        n = round(d * d / 4 + offset * d)
        x = (n - 0.5 - d * d / 4) / d
        yes = round(each * ndtr((beta - x) / sigma))
        for rep in range(each):
            records.append({"type": "trial", "d": d, "n": n, "trial_id": f"{d}:{n}:{rep}", "status": "feasible" if rep < yes else "infeasible"})
    return records


class AnalysisTests(unittest.TestCase):
    def test_wilson(self):
        lo, hi = wilson_interval(50, 100)
        self.assertAlmostEqual((lo + hi) / 2, 0.5)
        self.assertLess(lo, 0.5)
        self.assertGreater(hi, 0.5)
        self.assertEqual(wilson_interval(0, 10)[0], 0.0)

    def test_fit_recovers_free_center_and_width(self):
        report = summarize(counts_records(100))
        fit = report["dimensions"][0]["fit"]
        self.assertEqual(fit["status"], "ok")
        self.assertAlmostEqual(fit["beta"], 0.31, delta=0.002)
        self.assertAlmostEqual(fit["width_over_d"], 0.42, delta=0.002)
        self.assertGreater(fit["beta_se"], 0)
        json.dumps(report, allow_nan=False)

    def test_unknown_veto_and_probability_bounds(self):
        records = counts_records(40, each=20)
        target = records[0].copy()
        target["status"] = "unknown"
        records[0] = target
        report = summarize(records)
        fit = report["dimensions"][0]["fit"]
        self.assertEqual(fit["status"], "withheld_unknown_outcomes")
        first = report["dimensions"][0]["grid"][0]
        self.assertEqual(first["unknown"], 1)
        self.assertAlmostEqual(first["empirical_probability_bounds"][1] - first["empirical_probability_bounds"][0], 1 / 20)

    def test_retries_not_new_samples_and_resolution_retained(self):
        row = {"type": "trial", "d": 10, "n": 25, "trial_id": "a", "status": "unknown"}
        report = summarize([row, {**row, "status": "feasible"}, row])
        self.assertEqual(report["trial_count"], 1)
        self.assertEqual(report["retry_records_not_counted_as_samples"], 2)
        self.assertEqual(report["dimensions"][0]["grid"][0]["feasible"], 1)

    def test_contradictory_decisions_are_rejected(self):
        row = {"type": "trial", "d": 10, "n": 25, "trial_id": "a", "status": "feasible"}
        with self.assertRaises(ValueError):
            summarize([row, {**row, "status": "infeasible"}])

    def test_extrapolates_center(self):
        records = []
        for d in (40, 60, 90, 130, 180):
            records.extend(counts_records(d, beta=0.28 + 1.8 / d, each=2000))
        result = summarize(records)["finite_size_models"]["beta"]
        self.assertEqual(result["linear_inverse_d"]["status"], "ok")
        self.assertAlmostEqual(result["linear_inverse_d"]["limit"], 0.28, delta=0.003)
        self.assertEqual(result["quadratic_inverse_d"]["status"], "ok")

    def test_threshold_unknowns_preserve_bounds(self):
        rows = [{"type": "threshold", "d": 20, "rep": 0, "lo": 100, "hi": 102},
                {"type": "threshold", "d": 20, "rep": 1, "lo": 105, "hi": 130}]
        result = summarize(rows)["thresholds"][0]
        self.assertEqual(result["mean_threshold_bounds"], [102.5, 116.0])
        self.assertEqual(result["inference_status"], "wide_intervals")
        self.assertAlmostEqual(result["mean_beta_bounds"][0], 0.125)
        self.assertAlmostEqual(result["mean_beta_bounds"][1], 0.8)

    def test_threshold_retries_intersect(self):
        row = {"type": "threshold", "d": 20, "rep": 0, "lo": 100, "hi": 120}
        result = summarize([row, {**row, "lo": 108, "hi": 110}])["thresholds"][0]
        self.assertEqual(result["replicates"], 1)
        self.assertEqual(result["mean_threshold_bounds"], [108.0, 110.0])

    def test_continuity_convention_changes_only_constant_center(self):
        records = counts_records(100)
        f0 = summarize(records, continuity_correction=0)["dimensions"][0]["fit"]
        f1 = summarize(records, continuity_correction=0.5)["dimensions"][0]["fit"]
        self.assertAlmostEqual(f0["center"] - f1["center"], 0.5, places=5)
        self.assertAlmostEqual(f0["width"], f1["width"], places=5)

    def test_objective_gradient_and_hessian(self):
        x = np.array([-0.6, 0.0, 0.7])
        yes, no = np.array([95.0, 70.0, 20.0]), np.array([5.0, 30.0, 80.0])
        theta = np.array([0.2, math.log(0.5)])
        value, grad, hessian = _objective(theta, x, yes, no)
        eps = 1e-5
        for j in range(2):
            step = np.zeros(2)
            step[j] = eps
            plus = _objective(theta + step, x, yes, no)
            minus = _objective(theta - step, x, yes, no)
            self.assertAlmostEqual((plus[0] - minus[0]) / (2 * eps), grad[j], places=5)
            np.testing.assert_allclose((plus[1] - minus[1]) / (2 * eps), hessian[:, j], rtol=1e-6, atol=1e-6)

    def test_separation_withholds_fit(self):
        records = []
        for n in (20, 25, 30):
            for rep in range(10):
                records.append({"type": "trial", "d": 10, "n": n, "trial_id": f"{n}:{rep}", "status": "feasible" if n < 25 else "infeasible"})
        self.assertEqual(summarize(records)["dimensions"][0]["fit"]["status"], "insufficient_transition_coverage")


if __name__ == "__main__":
    unittest.main()
