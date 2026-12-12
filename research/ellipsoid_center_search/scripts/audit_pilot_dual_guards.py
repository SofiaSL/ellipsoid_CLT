"""Recheck stored pilot margins against an upper bound for the added guard.

Run from the package root. This is a numerical audit, not interval arithmetic.
The normalized dual coefficients have l2 norm at most one in real arithmetic,
so sum |y_i| ||x_i||^2 <= sqrt(n) max_i ||x_i||^2. This permits a conservative
check from the stored eigenvalue margins and regenerated input clouds without
rerunning the optimizer or needing to store each coefficient vector.
"""
import json
import math
from pathlib import Path

import numpy as np

from ellipsoid_search.experiment import json_safe, read_records, trial_rng


def audit(path="examples/pilot.jsonl"):
    rows = read_records([path])
    results = []
    eps = np.finfo(float).eps
    for row in rows:
        if row["status"] != "infeasible":
            continue
        check = row["details"]["dual_check"]
        n, d = row["n"], row["d"]
        X = trial_rng(row["seed"], d, n, row["rep"]).standard_normal((n, d))
        max_norm2 = float(np.max(np.einsum("ij,ij->i", X, X)))
        opnorm = check["minimum_eigenvalue"] / check["relative_margin"]
        gamma = (n + 3) * eps / (1 - (n + 3) * eps)
        extra = gamma * math.sqrt(n) * max_norm2 + 16 * d * eps * opnorm
        # Adding the allowance again is harmless for any checks already made
        # with the new solver: the audit is deliberately conservative.
        augmented_guard = check["guard"] + extra
        results.append({
            "trial_id": row["trial_id"],
            "minimum_eigenvalue": check["minimum_eigenvalue"],
            "conservative_augmented_guard": augmented_guard,
            "passes": bool(check["minimum_eigenvalue"] > augmented_guard),
        })
    return json_safe({
        "purpose": "Audit all accepted pilot dual margins after adding absolute formation roundoff",
        "checks": len(results),
        "all_pass": all(result["passes"] for result in results),
        "smallest_margin_to_guard_ratio": min(
            result["minimum_eigenvalue"] / result["conservative_augmented_guard"]
            for result in results),
        "results": results,
    })


if __name__ == "__main__":
    result = audit()
    Path("examples/pilot_dual_guard_audit.json").write_text(json.dumps(result, indent=2) + "\n")
    print({key: value for key, value in result.items() if key != "results"})
    if not result["all_pass"]:
        raise SystemExit("An earlier margin needs a full precision rerun")
