# Paired angular capacities

The primary experiment samples independent inverse-radius directions and angular designs at three fixed offsets. The estimated quantity is the true fitting probability minus the one-leg fitting probability after integrating their shared inverse radius conditional on its direction and the beta ratios. Positive offset means fewer sample points. The output includes all 1,728 independent pairs and floating-point bounds for all 3,456 capacities. [Primary results](summary.json) · [Trial records](trials.jsonl)

| Dimension | Offset −0.4 | Center | Offset +0.4 |
|---|---:|---:|---:|
| 16 | +0.0767 | +0.0513 | +0.0035 |
| 24 | +0.0263 | −0.0082 | −0.0279 |
| 32 | +0.0324 | +0.0172 | +0.0040 |

At dimension 32 the approximate pointwise 95% sampling intervals, in the same order, are [−0.0239, 0.0887], [−0.0512, 0.0855], and [−0.0488, 0.0568]. The lower and upper SDP scores enter the intervals separately. The sample uses 192 pairs per cell. Each capacity bracket has width at most 0.001. Direct primal or dual checks on the original measurement matrices classified all but two raw trials. The conditional-CDF probability integral transforms gave a pooled Kolmogorov–Smirnov statistic of 0.0263 with p-value 0.180. The intervals apply to individual finite-dimensional cells.

The frozen-background experiment uses 20 independent sets of radii per cell. Each set receives two independent groups of 20 angular draws for each model, yielding 14,400 capacity solves. The one-leg Gaussian design uses the three Gram entries of the conditional row-coordinate vectors. The output compares empirical Wasserstein distances between models to same-model split-sample distances on the same sample size. It also uses independent replica products to estimate the squared conditional fitting-probability gap and pairwise absolute differences to estimate the integrated squared difference of the two conditional capacity CDFs. Sampling intervals use the independent backgrounds as units. All 180 backgrounds have finite numerical bounds. [Conditional results](frozen/summary.json) · [Conditional capacity bounds](frozen/backgrounds.jsonl)

The full-radial calibration reuses the primary draws and rotates the stored one-leg Gaussian experiment into canonical row coordinates. For the same rotated noise it computes the Gaussian capacity with constant angular coefficient. It compares normal CDF scores centered at the predicted inverse-radius location with the proposed additive shift of one over the square root of two. These scores test the proposed asymptotic approximation. The primary experiment integrates the finite-dimensional conditional radial density directly. [Calibration results](calibration/summary.json) · [Paired calibration records](calibration/trials.jsonl)

From the project directory, use a fresh output directory for each run. The recorded draws are reproducible with the following arguments.

```bash
.venv/bin/python scripts/global_capacity.py /tmp/ellipsoid-capacities --pairs 192 --dimensions 16 24 32 --workers 14
.venv/bin/python scripts/frozen_capacity.py /tmp/ellipsoid-capacities/frozen
.venv/bin/python scripts/gaussian_radial_calibration.py /tmp/ellipsoid-capacities
.venv/bin/python -m unittest discover -s tests -p test_global_capacity.py
```

The tests compare the radial integral with a two-row beta law at equal and unequal beta ratios, bracket an analytic two-dimensional SDP, and compare Gram-reduced and original Gaussian SDPs on the same noise. Directions and squared radii follow the row normalizations in the model. The solver uses NumPy and SciPy in double precision. Capacity assertions concern numerical primal and dual checks. The experiment supplies finite-dimensional estimates of the proposed comparisons.
