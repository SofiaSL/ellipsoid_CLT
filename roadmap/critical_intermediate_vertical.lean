import roadmap.critical_intermediate_transverse

/-! At the calibrated aspect, wrapped stems beyond one third of a logarithm have
Frobenius second moment at most `512² d^(7/9)`. Their scalar pairing with the
projected identity therefore fits the `d^(2/5)` budget on either sample. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne MPInverse CompressedLiftGram VerticalRawEvaluation
  HorizontalMPEvolution VerticalLongFiniteCoefficients VerticalTailVariance

open private deep_stem_integrable short_cap_room from roadmap.critical_vertical_deep_stems
open private inverse_gates from roadmap.critical_vertical_polynomial
open private abs_pair_le from roadmap.critical_vertical_scalar_polynomial

/-- The native receiver retaining just the first third-logarithmic block of
wrapped stems and the full source term. -/
noncomputable def thirdLogReceiver {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (H : FramedCombination) : Mat d :=
  (∑ l ∈ Finset.range ⌈Real.log (d:ℝ)/3⌉₊, verticalLevel v l H) +
    ((1-γ)⁻¹*γ) • evaluateFramed v H

/-- The native receiver differs from the shorter receiver by exactly the
omitted stems with their original long-cap coefficients. -/
theorem nativeReceiver_sub_thirdLogReceiver {d m : ℕ} (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : γ ≠ 1) (H : FramedCombination) (hd : 1 ≤ Real.log (d:ℝ)) :
    nativeReceiver v γ H - thirdLogReceiver v γ H =
      deepStems v γ ⌈1280*Real.log (d:ℝ)⌉₊ ⌈Real.log (d:ℝ)/3⌉₊ H := by
  have hshort : ⌈Real.log (d:ℝ)/3⌉₊ ≤ ⌈4*Real.log (d:ℝ)⌉₊ := Nat.ceil_le_ceil (by linarith)
  have hcap := (Nat.add_le_add_right hshort 2).trans (short_cap_room hd)
  unfold nativeReceiver thirdLogReceiver
  rw [raw_eq_prefix_add_deep v hγ H hcap]
  abel

/-- The calibrated third-log tail has energy at most `512² d^(7/9)` uniformly
in the original cap, including when the interval of omitted stems is empty. -/
theorem third_log_stem_energy {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (N : ℕ → ℕ) :
    ∀ᶠ d : ℕ in atTop, let T := ⌈Real.log (d:ℝ)/3⌉₊
      let H := source ε c (witness hε hu).size d
      let Z := fun v : Fin (m d) → Fin d → ℝ => deepStems v (aspect d (m d)) (N d) T H
      (∫ v, frobInner (Z v) (Z v) ∂gaussianSample d (m d)) ≤ 512^2*(d:ℝ)^(7/9:ℝ) := by
  have he := calibrated_stem_energy_at_power hε hu (1/3) fam N
  norm_num [div_eq_inv_mul] at he ⊢
  exact he

/-- At the third-log cap the native Frobenius norm fits within `d^(2/5)`
with probability tending to one, since its squared threshold exceeds the
second moment by a factor of order `d^(1/45)`. -/
theorem third_log_stem_frob_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (N : ℕ → ℕ) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let T := ⌈Real.log (d:ℝ)/3⌉₊
      let H := source ε c (witness hε hu).size d
      let Z := deepStems v (aspect d (m d)) (N d) T H
      frobInner Z Z ≤ ((d:ℝ)^(2/5:ℝ))^2) := by
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/45)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (512^2:ℝ)
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [third_log_stem_energy hε hu fam N,eventually_gt_atTop (0:ℕ)] with d he hd
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  let Z := fun v : Fin (m d) → Fin d → ℝ => deepStems v (aspect d (m d)) (N d)
    ⌈Real.log (d:ℝ)/3⌉₊ (source ε c (witness hε hu).size d)
  let E := fun v => frobInner (Z v) (Z v)
  have hi : Integrable E (gaussianSample d (m d)) := deep_stem_integrable _ _ _ _
  have hp := GaussianPairCollisionProbability.nonnegative_moment_tail_le (gaussianSample d (m d))
    E (fun _ => frobInner_self_nonneg _) 1 (by simpa using hi) (((d:ℝ)^(2/5:ℝ))^2) _
    (by positivity) (by simpa only [E,Z,pow_one] using he)
  simp only [not_le]
  apply hp.trans
  apply ENNReal.ofReal_le_ofReal
  rw [pow_one,←Real.rpow_mul_natCast hd0.le,mul_div_assoc,←Real.rpow_sub hd0]
  norm_num

/-- Projecting onto the identity line multiplies the admissible error by at most 64. -/
theorem third_log_stem_pairing_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (N : ℕ → ℕ) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let T := ⌈Real.log (d:ℝ)/3⌉₊
      let H := source ε c (witness hε hu).size d
      |frobInner (projPerp v (1:Mat d)) (deepStems v (aspect d (m d)) (N d) T H)| ≤
        64*(d:ℝ)^(2/5:ℝ)) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  apply ((third_log_stem_frob_good hε hu fam N).and (inverse_gates ha)).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,eventually_ge_atTop (1:ℕ)]
    with d hg hm hd v h
  have hM := (gramMatrix_inv_eq_rankOne (by omega : d ≠ 0) v (isUnit_det_of_mp_window hg.1 hg.2 h.2.1)).1
  have hy := (WishartProjection.frob_projected_identity_le_wishartStatistic hm.2.2.ne' v hM).trans h.2.2.1
  exact abs_pair_le (by norm_num) (by positivity) (by norm_num;exact hy) h.1

/-- The reference-pairing task can be tested on the third-log native receiver
with an error of order d^(2/5) on both samples. -/
theorem third_log_reference_error_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let H := source ε c (witness hε hu).size d
      let Y := projPerp v (1:Mat d)
      |frobInner Y (collisionConvolution v γ H + (1-γ)⁻¹ • evaluateFramed v H) -
        frobInner Y (thirdLogReceiver v γ H)| ≤ (10^11+64)*(d:ℝ)^(2/5:ℝ)) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  apply ((native_pair_error_good_all_slacks hε hu (by norm_num : (0:ℝ) < 2/5) fam).and
    (third_log_stem_pairing_good hε hu fam (fun d => ⌈1280*Real.log (d:ℝ)⌉₊))).mono
  filter_upwards [ha.aspect_range,hlog] with d hg hd v h
  let γ := aspect d (m d)
  let H := source ε c (witness hε hu).size d
  let Y := projPerp v (1:Mat d)
  have he := nativeReceiver_sub_thirdLogReceiver v (by dsimp [γ]; linarith [hg.2] : γ ≠ 1) H hd
  have hs := h.2
  change |frobInner Y (deepStems v γ ⌈1280*Real.log (d:ℝ)⌉₊ ⌈Real.log (d:ℝ)/3⌉₊ H)| ≤ _ at hs
  rw [←he,frobInner_sub_right] at hs
  have hp : |frobInner Y (nativeReceiver v γ H) -
      frobInner Y (collisionConvolution v γ H + (1-γ)⁻¹ • evaluateFramed v H)| ≤ _ := h.1
  rw [abs_sub_comm] at hp
  apply (abs_sub_le _ (frobInner Y (nativeReceiver v γ H)) _).trans
  exact (add_le_add hp hs).trans_eq (by ring)

end EllipsoidFitting.Roadmap.VerticalPolynomial
