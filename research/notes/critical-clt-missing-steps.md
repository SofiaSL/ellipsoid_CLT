# Proof inventory for the critical window

**Both critical-window laws are proved in Lean.** The [rank-one lower bound](../../roadmap/ellipsoid_clt_rank_one_lower.lean)
and [matching upper bound](../../roadmap/ellipsoid_clt_rank_one_upper.lean) give
`shiftedFitProfile`. The [threshold CLT](../../roadmap/ellipsoid_clt.lean) has no
remaining hypotheses. The [signed response](../../roadmap/ellipsoid_clt_signed_gap.lean)
has a strictly positive limit at every fixed critical offset.

For a schedule `CriticalScale m α`, write
$m=d(d+1)/4-(\kappa+\alpha)d+o(d)$, $\kappa=16/(9\pi^2)$ and
$\sigma^2=4/\pi^2-1/4$. Let $P_T$ and $P_J$ be the actual and one-leg
fitting probabilities. The two limits are
$$
\lim P_T = \underbrace{\Phi((\alpha+3\kappa/25)/\sigma)}_{\text{sectionProfile}(\alpha)},
\qquad
\lim P_J = \underbrace{\Phi(\alpha/\sigma)}_{\text{profile}(\alpha)}.
$$
Together with the [proved comparison remainder](../../roadmap/ellipsoid_clt_transfer.lean),
these give the exact limit for the signed sum at every fixed offset.
This is why `signed_angular_ghost_balance` has been retired. No upper bound is needed
to refute balance. [Proof guide](critical-clt.md) · [Statement checks](../../scripts/check_critical_clt.lean)

## Actual points and the successive sections

[Lean definitions and implications](../../roadmap/ellipsoid_clt_sections.lean) ·
[Finite capped fit](../../roadmap/ellipsoid_clt_capped.lean) ·
[Disproof and proposed sharpness argument](signed-angular-disproof.pdf)

Let $K_j$ consist of PSD matrices $X$ with $\|X\|_{\rm op}\le 10\operatorname{tr}(X)/d$
and $g_i^\top Xg_i=(1-4/d)\operatorname{tr}(X)$ for the first $j$ points.
Set $r=\lfloor d(\log d)^{1000}\rfloor$ and $j=m-r$. The pilot statistic is
$\delta(K_j)=\mathbb E_G\|\Pi_{K_j}G\|_F^2$ for an independent standard Gaussian
in the symmetric matrix space. For each fixed $\epsilon\in\mathbb R$ let
$E_\epsilon=\{\delta(K_j)\ge r+\epsilon d\}$.

[The dependency check](../../scripts/check_clt_dependencies.lean) lists the
shortest paths in the actual and surrogate graphs. `ellipsoid_threshold_CLT`
uses `shiftedFitProfile`, which combines the three results below. The alternative
reduction `rankOne_fluctuation_CLT_of_scores` is preserved for reference.

### Pilot law

**Proved in Lean.** [`initialEnergyCLT`](../../roadmap/ellipsoid_clt_goe_limit.lean)
centers the projection energy at $d(d+1)/4$ and gives variance
$\sigma^2+1/2$ after division by $d$. [Cap removal](../../roadmap/ellipsoid_clt_initial_uncap.lean)
costs at most $8\exp(-d/12500)$ in probability for $d\ge 50$.
[Gaussian interpolation](../../roadmap/ellipsoid_clt_gaussian_covariance.lean)
expresses the characteristic-function derivative through the gradient overlap.
[Mixed GOE trace moments](../../roadmap/ellipsoid_clt_goe_words.lean) and
[polynomial approximation](../../roadmap/ellipsoid_clt_goe_overlap.lean) give its
$L^1$ limit. The [Chebyshev series](../../roadmap/ellipsoid_clt_goe_chebyshev.lean)
evaluates the variance integral exactly.

1. **`PilotStepEstimate`.** For fixed $u$, write
   $\psi_l=\mathbb E_G\exp(iu\|\Pi_{K_l}G\|^2/d)$. Show that, up to a stopping
   index $\tau$ with $\Pr(\tau < j)\to0$,
   $$
   \sum_{l<j}\left|\mathbb E\left[1_{\{l<\tau\}}\left(
     \psi_{l+1}-(\sqrt{1-2iu/d}-2iuD_*/d^2)\psi_l\right)\right]\right|\to0 .
   $$
   Verify the one-row expansion and uniform errors in
   [§§1–5](signed-angular-sections.md#1-an-exact-formula-for-the-change-in-projection-energy),
   the [mixed trace moments](signed-angular-diameter.md#mixed-trace-moments-below-the-transition)
   and the signed correction in §6, especially equations (16)–(17). Apply the
   intrinsic-volume recursion of §7 to the Gaussian comparison row.

   The [Gaussian recursion](../../roadmap/ellipsoid_clt_section_characteristic.lean),
   [row translation and fresh-row conditioning](../../roadmap/ellipsoid_clt_row_gaussian.lean),
   [sign cancellation](../../roadmap/ellipsoid_clt_row_fourier.lean) and
   [exact Fourier integral for every fixed level](../../roadmap/ellipsoid_clt_fourier_correction.lean)
   are proved. Integration by parts on the line $1+iu$ gives the Hermite
   recursion. The limiting polynomial integrates to $b^2(88/25+(a-4)^2)$.
   The [central transform](../../roadmap/ellipsoid_clt_row_expansion.lean)
   and [frequency tail](../../roadmap/ellipsoid_clt_row_frequency.lean)
   have explicit deterministic sufficient conditions.

   Two local estimates suffice by [`pilotStep_of_truncation`](../../roadmap/ellipsoid_clt_summation.lean).

   * **Proved.** [`TruncatedEstimate`](../../roadmap/ellipsoid_clt_row_truncated.lean) bounds the fresh truncated loss bias and the
     boundary escape probability for a prefix within $d(\log d)^{70}$ of
     its expected width trajectory. The [second moment](../../roadmap/ellipsoid_clt_row_second.lean),
     [truncation reduction](../../roadmap/ellipsoid_clt_row_tail.lean) and
     [maximal prefix estimate](../../roadmap/ellipsoid_clt_width_control.lean) are proved.
   * **Proved.** [`localComparison`](../../roadmap/ellipsoid_clt_row_local.lean) uses the
     [middle](../../roadmap/ellipsoid_clt_mixed_polynomial.lean) and
     [late](../../roadmap/ellipsoid_clt_late_estimate.lean) polynomial estimates.
     The [radial identity](../../roadmap/ellipsoid_clt_row_radial_average.lean)
     controls the shift in the Gaussian density. The [shifted energy recurrence](../../roadmap/ellipsoid_clt_shift_step.lean)
     and [backward tilts](../../roadmap/ellipsoid_clt_shift_iteration.lean) give
     an exponential estimate at every late prefix. [Gaussian regression](../../roadmap/ellipsoid_clt_shift_regression.lean)
     turns the terminal inequalities for both signs into the two required
     [mixed moments](../../roadmap/ellipsoid_clt_shift_terminal.lean).
     The [stopping argument](../../roadmap/ellipsoid_clt_adaptive.lean) sums
     the errors without selecting good histories measurably.

**Proved in Lean.** [`pilotLaw_of_energy`](../../roadmap/ellipsoid_clt_pilot_law.lean)
derives `PilotLaw` from these two inputs. The [multiplier expansion](../../roadmap/ellipsoid_clt_coefficient.lean)
has error $o(d^{-2})$ per equation. Summing the stopped recursion gives the
drift $2D_*j/d^2\to D_*/2=\kappa_T$ and cancels the extra $1/2$ in the variance
parameter. This first gives tightness of the probe energy about $r$ on scale $d$.
The [projection gradient](../../roadmap/ellipsoid_clt_energy_gradient.lean) and
[Gaussian Poincaré bound](../../roadmap/ellipsoid_clt_pilot_concentration.lean)
then control the conditional variance by $(\pi^2/2)\delta(K_j)$.
Conditional Chebyshev bounds show that the probe error is $o_{\mathbb P}(d)$.
[Gaussian tails](../../roadmap/ellipsoid_clt_pilot_tails.lean) follow by Lévy and Portmanteau.

### Completion on a surplus

**Proved in Lean.** [`Separator.separatorSpread`](../../roadmap/ellipsoid_clt_separator_complete.lean)
gives regular weights as in [equation (4)](signed-angular-pilot.md#2-sampling-the-last-rows).
A [Gaussian min-max gap](../../roadmap/ellipsoid_clt_separator_primal_width.lean)
transfers to [rank-one rows](../../roadmap/ellipsoid_clt_separator_transfer.lean).
[Concentration](../../roadmap/ellipsoid_clt_separator_concentration.lean) and a
[union bound over sparse heads](../../roadmap/ellipsoid_clt_separator_heads.lean)
give the positive margin. A [permutation variance bound](../../roadmap/ellipsoid_clt_sampling.lean)
then samples the last block without selecting a certificate measurably.

2. **Proved in Lean.** For `PilotSupport`, On $E_\epsilon$ for fixed $\epsilon>0$, show that
   every regular weight has negative score at some trace-one pilot witness,
   except with vanishing probability. Use the [last block estimate](signed-angular-pilot.md),
   [diameter bound](signed-angular-diameter.md) and the two polynomial tests
   from equation (11) of §5. [`pilotSupport_of_flat`](../../roadmap/ellipsoid_clt_support_alignment.lean)
   reduces this to `FlatSupportEstimate`. It absorbs the cubic and quartic
   losses using alignment and flatness. The
   [uniform pairing (10)](../../roadmap/ellipsoid_clt_support_gain.lean) is now proved.
   The reference is the normalized projection of the identity, measurable in the
   pilot alone. [Refreshing the last rows](../../roadmap/ellipsoid_clt_refresh.lean)
   permits the use of [empirical moment bounds](../../roadmap/ellipsoid_clt_residual_sample.lean),
   including a [signed third moment](../../roadmap/ellipsoid_clt_residual.lean)
   bounded by $80/\sqrt d$. Discarding large coefficients and normalizing
   cost $o(1/L)$ in the [relative pairing](../../roadmap/ellipsoid_clt_response.lean).
   With the unrounded cutoff $a/\sqrt d$ the remaining norm is at least $1/4$.
   The proof uses flatness $4a$ and sends $a$ to zero.
   **`SupportGainEstimate`** only needs the simultaneous support gain (9).
   [The comparison in (7)](../../roadmap/ellipsoid_clt_spectral_comparison.lean)
   now follows from the ordered eigenvalue bounds outside a set of probability
   at most $d^{-10}$. The proof includes [averaging over rotations](../../roadmap/ellipsoid_clt_orbit.lean),
   [Gaussian trace errors](../../roadmap/ellipsoid_clt_spectral_trace.lean) and the
   [weighted radial variance](../../roadmap/ellipsoid_clt_spectral_sample.lean).
   **Proved.** [`Spectral.inwardEstimate`](../../roadmap/ellipsoid_clt_inward.lean)
   supplies these eigenvalue bounds. The [sample](../../roadmap/ellipsoid_clt_empirical_sample.lean)
   and [GOE](../../roadmap/ellipsoid_clt_empirical_goe.lean) Stieltjes estimates
   control the phase of a [logarithmic potential](../../roadmap/ellipsoid_clt_transport_phase.lean).
   The cubic and quartic [cancellations](../../roadmap/ellipsoid_clt_transport_expansion.lean)
   give an error proportional to the local semicircle height plus a small edge
   term. A [finite counting argument](../../roadmap/ellipsoid_clt_transport_quantile.lean)
   then proves the inward bound for every ordered eigenvalue, including both extremes.
   The [outward estimate](../../roadmap/ellipsoid_clt_outward.lean) gives the
   reverse comparison used on a deficit.

   [`gain_of_fixed_weights`](../../roadmap/ellipsoid_clt_support_from_mean.lean)
   proves simultaneous support gain from a fixed-weight estimate. It uses
   concentration, permutation symmetry, averaging within bins and rounding.
   [`Spectral.pilotSupport`](../../roadmap/ellipsoid_clt_support_bridge.lean)
   follows using the inward estimate and the final-prefix specialization of
   [`Shift.simultaneous`](../../roadmap/ellipsoid_clt_shift_terminal.lean).

**Proved in Lean.** [`pilotCompletion_of_support`](../../roadmap/ellipsoid_clt_last_block.lean)
uses strict separation of the compact convex measurement image. A regular
separator would have strictly positive score on every witness. The union bound
on the exceptional events gives `PilotCompletion`. Together with `PilotLaw`,
`sectionLowerBound_of_pilot` yields the lower profile.

### Exclusion on a deficit

For $\epsilon>0$, an unrestricted fit despite $\delta(K_j)<r-\epsilon d$ has
probability tending to zero. The [proof of `pilotExclusion`](../../roadmap/ellipsoid_clt_rank_one_upper.lean)
uses a directional score test. The earlier `ThreeSliceEstimate` is a separate
sufficient condition and is unused in this proof.

1. **Couple the levels.** The same rows drive the pilot cones at $4$ and $4+x$,
   $|x|\le 1$. [Close projections](../../roadmap/ellipsoid_clt_joint_distance.lean)
   and [Gaussian translation](../../roadmap/ellipsoid_clt_joint_translation.lean)
   give a [second moment bound](../../roadmap/ellipsoid_clt_joint_second.lean)
   for the difference of the two dimension increments. The [stopping argument](../../roadmap/ellipsoid_clt_joint_stop.lean)
   stops at the first large deviation or excessive conditional drift. The [summable bounds](../../roadmap/ellipsoid_clt_joint_rate.lean)
   handle both ends of the pilot range. This proves `Level.Joint.transport_limit`.
   The change in dimension divided by $d$ tends to $-\kappa x^2/4$.
2. **Remove the cap.** The free cone contains the capped cone. A one-sided
   [drift estimate](../../roadmap/ellipsoid_clt_level_free_drift.lean) controls their
   nonnegative dimension difference. The [stopped gap](../../roadmap/ellipsoid_clt_joint_uncap.lean)
   is uniformly $o_{\mathbb P}(d)$ over the pilot prefixes. The [shifted energy bounds](../../roadmap/ellipsoid_clt_level_free_simultaneous.lean)
   hold on the same good histories.
3. **Control the last block.** [Combining the limits](../../roadmap/ellipsoid_clt_score_limits.lean)
   gives `Offset.Score.FreeEstimate`. [Gaussian integration by parts](../../roadmap/ellipsoid_clt_score_stein.lean)
   and the [last-block comparison](../../roadmap/ellipsoid_clt_score_transfer.lean)
   control the dependence of the chosen direction on the rows.
   [Score calibration](../../roadmap/ellipsoid_clt_score_reduction.lean) gives
   `Offset.scoreEstimate`.
4. **Exclude unrestricted fits.** For a signed step $s$ the test uses a lower
   score at $-s$ and upper scores at $0$ and $2s$. The [diameter bound](../../roadmap/ellipsoid_clt_offset_diameter.lean)
   and [directional reduction](../../roadmap/ellipsoid_clt_offset_directional.lean)
   apply to every possible witness. A fixed deficit precludes score zero
   outside the exceptional event. With `pilotLaw` and `pilotCompletion`,
   `section_limit_iff_pilotExclusion` gives the exact profile. Finally
   `deficitFitProb_zero` removes the positive margin.

## One-leg reference law

[`oneLeg_fit_profile`](../../roadmap/ellipsoid_clt_proxy.lean) is proved with the
standard Lean axioms. The [dependency audit](../../scripts/check_clt_dependencies.lean)
checks its entire proof, including the six former proxy gaps and all five
former Haar gaps.

* [Projection energy](../../roadmap/ellipsoid_clt_haar_energy.lean) admits a
  mean-square linearization. The [semicircle slope](../../roadmap/ellipsoid_clt_goe_semicircle.lean)
  and [uniform integrability](../../roadmap/ellipsoid_clt_goe_variance.lean)
  give the deformed mean and variance.
* For any closed convex cone with a strictly positive linear functional,
  let $P_k$ denote the probability of a nonzero section by $k$ independent
  Gaussian hyperplanes. The [one-cut identity](../../roadmap/ellipsoid_clt_section_transform.lean)
  gives $L_K(s)=(1-s)\Pr(\Pi_K G=0)+s\mathbb E_a L_{K\cap a^\perp}(s)$
  for the projection-energy Laplace transform at $(s^{-2}-1)/2$.
  The [polar boundary argument](../../roadmap/ellipsoid_clt_cone_cut.lean)
  gives $1-\Pr(\Pi_KG=0)=(P_0+P_1)/2$.
  [Iteration](../../roadmap/ellipsoid_clt_conic_law.lean) terminates at the
  dimension bound. The intrinsic tail at degree $k+1$ is $(P_k+P_{k+1})/2$.
  This proves the mixture identity and interlacing together.
* [Analytic continuation](../../roadmap/ellipsoid_clt_intrinsic.lean) extracts
  the intrinsic-degree CLT from the projection CLT. [Haar calibration](../../roadmap/ellipsoid_clt_haar.lean)
  then uses the adjacent integer cutoffs.
* [Trace splitting](../../roadmap/ellipsoid_clt_trace_swap.lean) and rotations
  conditional on the radial inputs reduce fitting to a crossing of independent
  capacity and load. The triangular-array CLT, Gaussian deconvolution and
  independent crossing limit are proved in the proxy module.
