# Lean dependencies of the Gaussian ellipsoid CLT

The [public solution](../solution.lean) applies
`EllipsoidFitting.CriticalCLT.ellipsoid_threshold_CLT`. The theorem takes
no hypotheses. This page follows its dependencies from the conclusion
back to the estimates used in the proof.

| Step | Lean source | Role |
|---|---|---|
| Weak convergence | [`ellipsoid_threshold_CLT`](../roadmap/ellipsoid_clt.lean) | Convert the prefix CDF to a Gaussian law and scale by the standard deviation. |
| Exact upper tails | [`tail_lastFit`](../roadmap/ellipsoid_clt_threshold.lean) | Identify the tail at each integer with the probability of a fit. |
| Fitting profile | [`shiftedFitProfile`](../roadmap/ellipsoid_clt_rank_one_upper.lean) | Combine the pilot law, completion and exclusion. |
| Pilot fluctuations | [`pilotLaw`](../roadmap/ellipsoid_clt_rank_one_lower.lean) | Track the statistical dimension after exposing the first block. |
| Completion | [`pilotCompletion`](../roadmap/ellipsoid_clt_rank_one_lower.lean) | Supply a fitting witness on a surplus. |
| Exclusion | [`pilotExclusion`](../roadmap/ellipsoid_clt_rank_one_upper.lean) | Rule out unrestricted fits on a deficit. |

## Pilot fluctuations

The [initial energy CLT](../roadmap/ellipsoid_clt_goe_limit.lean) uses
[Gaussian interpolation](../roadmap/ellipsoid_clt_gaussian_covariance.lean)
and [mixed traces](../roadmap/ellipsoid_clt_goe_words.lean).
[Fourier inversion](../roadmap/ellipsoid_clt_fourier_correction.lean)
and [integration of the polynomial correction](../roadmap/ellipsoid_clt_coefficient.lean)
determine the drift per row. The proof controls the accumulated errors by
[stopping](../roadmap/ellipsoid_clt_adaptive.lean) and
[summation](../roadmap/ellipsoid_clt_summation.lean).
[Concentration](../roadmap/ellipsoid_clt_pilot_concentration.lean)
transfers the resulting law to statistical dimension.

## Completing a fit

A [separator](../roadmap/ellipsoid_clt_separator_complete.lean) for failure
would yield weights on the reserved rows. A
[Gaussian comparison](../roadmap/ellipsoid_clt_separator_primal_width.lean),
[transfer to rank-one samples](../roadmap/ellipsoid_clt_separator_transfer.lean)
and [sampling](../roadmap/ellipsoid_clt_sampling.lean) control those weights.
The [support estimate](../roadmap/ellipsoid_clt_support_bridge.lean)
then produces a witness incompatible with separation.

## Excluding a fit

The [coupling](../roadmap/ellipsoid_clt_joint_coupling.lean) compares the
dimensions of two sections of the same cloud. The
[stopping argument](../roadmap/ellipsoid_clt_joint_stop.lean) charges a
failed history only once. Applied to the nonnegative increase in dimension
when the cap is removed, it gives
[`Level.Joint.uncap`](../roadmap/ellipsoid_clt_joint_uncap.lean).
[Shifted Gaussian energies](../roadmap/ellipsoid_clt_level_free_simultaneous.lean)
bound the support of the unrestricted section. The
[score estimate](../roadmap/ellipsoid_clt_score_reduction.lean) and
[directional test](../roadmap/ellipsoid_clt_offset_directional.lean)
apply to every possible fitting witness.

[Read the mathematical argument](critical-clt.md) ·
[Inspect the dependency graph](../blueprint/index.html) · [Verify locally](building.md)
