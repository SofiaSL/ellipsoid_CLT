import Ellipsoid.CLT.covariance_mixed
import Ellipsoid.CLT.covariance_compact

/-! # Local covariance estimates for two systems

For any sequence of old cones in the common interior, first choose a
fixed ray interval, then send d to infinity. The loss covariance and both
mixed terms converge uniformly in the correlation. Their sum controls
the error in the single-cut drift.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow

variable {K M : ∀ d, SectionCone (MatE d)} {a b r : ℕ → ℝ} {p : ℝ}

/-- Interior geometry for one system. The small parameter r controls
the cap, inverse projection length and normalized trace shift.
Paper: Companion Section 8. -/
structure Interior (p : ℝ) (r a : ℕ → ℝ) (K : ∀ d, SectionCone (MatE d)) : Prop where
  regular : ∀ᶠ d in atTop, Regular (r d) (a d) (K d)
  radius_lower : ∀ᶠ d in atTop, p ≤ radius (K d)

/-- Inputs on the ray of the first system. A pair of systems may have
different cutoffs, good sets and constants in the two orders.
Paper: Companion Section 8.3, Lemma 8.2. -/
def RayInputs (a b : ℕ → ℝ) (K M : ∀ d, SectionCone (MatE d)) : Prop :=
  CompactRays a b K M ∧ ∃ (T δ e : ℕ → ℝ) (C u : ℝ), 0 < u ∧
    Tendsto T atTop atTop ∧ Tendsto e atTop (𝓝 0) ∧
    Tendsto (fun d => |δ d| * (T d + (T d)^3)) atTop (𝓝 0) ∧
    ∀ᶠ d in atTop, 0 ≤ e d ∧ RayTails (a d) (T d) C u (δ d) (K d) ∧
      ∀ c ∈ Icc (0:ℝ) 1, RayWindow c (a d) (T d) (e d) (K d) (M d)

private lemma remainder_small (hp : 0 < p) (hr : Tendsto r atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ d in atTop, momentRemainder p (r d) R < ε := by
  have h₁ := (tendsto_const_nhds (x :=
    4 * (2*(1/p) + (1/p)^2) * (3000000000 / p^6 + 3000000000 / p^6))).div_atTop
      ((tendsto_id.const_mul_atTop hp).atTop_pow₀ (by decide : (2:ℕ) ≠ 0))
  have h₂ := ((hr.pow 2).const_mul 230000).const_mul (2*(1/p)/3 + (1/p)^2/6)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at h₂
  filter_upwards [h₁.eventually_lt_const (half_pos hε)] with R hR
  filter_upwards [h₂.eventually_lt_const (half_pos hε)] with d hd
  exact (add_lt_add hR hd).trans_eq (add_halves ε)

private lemma shifted_small {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (p : ℝ) :
    Tendsto (fun d => windowError p (e d)) atTop (𝓝 0) := by
  simpa [windowError] using (((he.add (he.div_const (p^3))).const_mul 2).add he)

/-- The full mixed estimate, uniformly up to and including the endpoints
of the correlation interval. The fourth moments give 2bq − b²/2 on the
original ray, and radial regression restores b²/2.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem mixed_uniform (hp : 0 < p) (hr : Tendsto r atTop (𝓝 0))
    (hx : Interior p r a K) (hy : Interior p r b M) (hi : RayInputs a b K M)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ c ∈ Icc (0:ℝ) 1,
      |mixedLeft c (a d) (K d) (M d) -
        2 * ratio c (K d) (M d) * overlap c (K d) (M d)| < ε := by
  obtain ⟨hc,T,δ,e,C,u,hu,hT,he,hδ,hi⟩ := hi
  have hz : 0 < ε/5 := by positivity
  have ht := tailIntegral_small (by unfold tailConstant; norm_num : 0 ≤ tailConstant) hu hδ _ hz
  obtain ⟨R,hR,ht,hf⟩ := ((eventually_gt_atTop 0).and
    (ht.and (remainder_small hp hr _ hz))).exists
  have hg := ((tendsto_const_nhds (x := C)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt.const_mul 11
  rw [Real.sqrt_zero, mul_zero] at hg
  filter_upwards [eventually_gt_atTop (0:ℕ), hx.regular, hy.regular,
    hr.eventually_le_const zero_lt_one, hx.radius_lower, hy.radius_lower, hi,
    hT.eventually (eventually_ge_atTop R), (shifted_small he p).eventually_lt_const hz,
    ht, hc.small R hR _ hz, hf, hg.eventually_lt_const hz]
      with d hd hk hm hr' hk' hm' hi' hRT he' ht' hc' hf' hg'
  intro c h
  refine (mixed_estimate hd hr' hk hm h hp hk' hm' hR hRT hi'.1
    (hi'.2.2 c h) hi'.2.1).trans_lt ?_
  exact (add_lt_add (add_lt_add (add_lt_add he' ht') (add_lt_add (hc' c h) hf')) hg').trans_eq
    (by ring)

/-- Sum the error in (8.4) and the errors in both orders of (8.5) for
the same pair of old cones. Neither history depends on the fresh row.
Paper: Companion Proposition 8.3, equation (8.6). -/
theorem localError_uniform (hp : 0 < p) (hr : Tendsto r atTop (𝓝 0))
    (hx : Interior p r a K) (hy : Interior p r b M)
    (hK : Tendsto (fun d => lossError (a d) (K d)) atTop (𝓝 0))
    (hM : Tendsto (fun d => lossError (b d) (M d)) atTop (𝓝 0))
    (hi : RayInputs a b K M) (hj : RayInputs b a M K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ c ∈ Icc (0:ℝ) 1, localError c (a d) (b d) (K d) (M d) < ε := by
  have hz : 0 < ε/3 := by positivity
  filter_upwards [loss_covariance_uniform hx.regular hy.regular hr hK hM _ hz,
    mixed_uniform hp hr hx hy hi _ hz, mixed_uniform hp hr hy hx hj _ hz] with d hf hg hh
  intro c hc
  have h := hh c hc
  rw [overlap_comm hc (M d) (K d)] at h
  rw [localError, mixedRight_eq_mixedLeft hc]
  exact (add_lt_add (add_lt_add (hf c hc) (hg c hc)) h).trans_eq (by ring)

end EllipsoidFitting.CriticalCLT.CovarianceCut
