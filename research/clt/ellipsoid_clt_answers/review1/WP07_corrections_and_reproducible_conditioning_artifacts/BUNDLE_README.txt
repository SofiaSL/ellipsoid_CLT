WP07 review-1 bundle.
review1/: R07-02 conditioning rerun (exp_conditioning_v2.py, analyze_conditioning_v2.py, per-seed jsonl, query npz),
counterexample checks (verify_counterexamples.py), inexact FAP check (check_inexact_fap.py), generator make_review_answer.py.
round1_WP07_artifacts/: all round-1 scripts and outputs (the 12 listed artifacts plus logs).
Requirements: python3, numpy (tested 2.4.6), scipy not required. Run scripts from inside their directory, e.g.
  cd review1 && python3 exp_conditioning_v2.py 16 haar 0 200 8 && python3 analyze_conditioning_v2.py
All numerics are float64 numerical evidence, not exact-arithmetic certificates.
