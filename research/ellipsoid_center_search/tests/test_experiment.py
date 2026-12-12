import json
from pathlib import Path
import sys
import tempfile
from types import ModuleType
import unittest
from unittest.mock import patch

import numpy as np

from ellipsoid_search.experiment import Checkpoint, grid_jobs, read_records, run_threshold, trial_rng


class ExperimentTests(unittest.TestCase):
    def test_reproducible_prefix_extension(self):
        a = trial_rng(13, 8, 0, 1, threshold=True)
        b = trial_rng(13, 8, 0, 1, threshold=True)
        extended = np.concatenate((a.standard_normal((9, 8)), a.standard_normal((14, 8))))
        np.testing.assert_array_equal(extended, b.standard_normal((23, 8)))

    def test_grid_clouds_independent_of_order_and_shards(self):
        all_jobs = list(grid_jobs([8, 16], [-.5, 0, .25], 3, 42))
        shards = sum([list(grid_jobs([8, 16], [-.5, 0, .25], 3, 42, shard_index=i, shards=3))
                      for i in range(3)], [])
        self.assertEqual({j['trial_id'] for j in all_jobs}, {j['trial_id'] for j in shards})
        self.assertEqual(len(all_jobs), len(shards))
        x = trial_rng(42, 8, 16, 0).standard_normal((16, 8))
        y = trial_rng(42, 8, 17, 0).standard_normal((16, 8))
        self.assertFalse(np.array_equal(x, y))

    def test_resume_retry_does_not_increase_sample_count(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'run.jsonl'
            base = dict(type='trial', trial_id='grid:1:8:16:0', seed=1, d=8,n=16,rep=0)
            with Checkpoint(path) as out:
                out.append(dict(base, status='unknown'))
                out.append(dict(base, status='feasible'))
            self.assertEqual(len(read_records([path])), 1)
            self.assertEqual(read_records([path])[0]['status'], 'feasible')
            with path.open('a') as out:
                out.write('{"interrupted":')
            with Checkpoint(path):
                pass
            self.assertEqual(len(read_records([path])), 1)

    def test_disagreement_is_never_silently_averaged(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'run.jsonl'
            base = dict(type='trial', trial_id='same', d=8,n=16)
            with Checkpoint(path) as out:
                out.append(dict(base,status='feasible'))
                out.append(dict(base,status='infeasible'))
            with self.assertRaises(ValueError):
                read_records([path])

    def test_threshold_retries_intersect_checked_brackets(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'thresholds.jsonl'
            base = dict(type='threshold', trial_id='threshold:1:10:0:0',
                        seed=1, d=10, rep=0, target_width=1)
            with Checkpoint(path) as out:
                out.append(dict(base, lo=25, hi=28, width=3, status='unresolved'))
                out.append(dict(base, lo=23, hi=26, width=3, status='unresolved'))
            rows = read_records([path])
            self.assertEqual(len(rows), 1)
            self.assertEqual((rows[0]['lo'], rows[0]['hi']), (25, 26))
            self.assertEqual(rows[0]['width'], 1)

    def test_disjoint_threshold_retries_raise(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'thresholds.jsonl'
            base = dict(type='threshold', trial_id='threshold:1:10:0:0',
                        seed=1, d=10, rep=0, target_width=1)
            with Checkpoint(path) as out:
                out.append(dict(base, lo=25, hi=26, width=1, status='bracketed'))
                out.append(dict(base, lo=30, hi=31, width=1, status='bracketed'))
            with self.assertRaises(ValueError):
                read_records([path])

    def test_prefix_search_recovers_every_threshold_with_exact_mock(self):
        fake_solver = ModuleType('ellipsoid_search.solver')
        config = {'threads': 1, 'solver': {}}
        for d in (4, 5, 8, 12):
            for threshold in range(d, d*(d+1)//2 + 1):
                with self.subTest(d=d, threshold=threshold):
                    fake_solver.solve = lambda X, warm=None, **kwargs: {
                        'status': 'feasible' if len(X) <= threshold else 'infeasible'
                    }
                    with patch.dict(sys.modules, {'ellipsoid_search.solver': fake_solver}):
                        row = run_threshold(d, 0, 123, config, bracket_width=0, max_calls=100)
                    self.assertEqual((row['lo'], row['hi']), (threshold, threshold))
                    self.assertEqual(row['width'], 0)
                    self.assertEqual(row['status'], 'bracketed')

    def test_unknown_prefixes_preserve_true_inclusive_threshold(self):
        fake_solver = ModuleType('ellipsoid_search.solver')
        config = {'threads': 1, 'solver': {}}
        for d in (4, 8, 12):
            for threshold in range(d, d*(d+1)//2 + 1):
                with self.subTest(d=d, threshold=threshold):
                    def solve(X, warm=None, **kwargs):
                        n = len(X)
                        return {'status': 'unknown' if abs(n-threshold) <= 1 else
                                ('feasible' if n <= threshold else 'infeasible')}
                    fake_solver.solve = solve
                    with patch.dict(sys.modules, {'ellipsoid_search.solver': fake_solver}):
                        row = run_threshold(d, 0, 123, config, bracket_width=0, max_calls=100)
                    self.assertLessEqual(row['lo'], threshold)
                    self.assertGreaterEqual(row['hi'], threshold)
                    self.assertEqual(row['width'], row['hi']-row['lo'])
                    queried = [item['n'] for item in row['queries']]
                    self.assertEqual(len(queried), len(set(queried)))

    def test_all_unknown_prefixes_never_move_structural_bounds(self):
        fake_solver = ModuleType('ellipsoid_search.solver')
        fake_solver.solve = lambda X, warm=None, **kwargs: {'status': 'unknown'}
        with patch.dict(sys.modules, {'ellipsoid_search.solver': fake_solver}):
            row = run_threshold(8, 0, 123, {'threads': 1, 'solver': {}},
                                bracket_width=0, max_calls=7)
        self.assertEqual((row['lo'], row['hi']), (8, 36))
        self.assertEqual(row['status'], 'unresolved')


if __name__ == '__main__':
    unittest.main()
