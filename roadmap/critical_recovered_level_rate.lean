import roadmap.critical_recovered_escape

/-! # Simultaneous random collision control at the polynomial recurrence radius

The fourth moment costs fifteen powers of the common tree and horizon scale.
A union bound pays one more power for the levels. Testing at the inverse fifth
power of the degree spends another twenty powers in the fourth moment. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  HorizontalJoin HorizontalPins ActualMixedCollision CorePhysical

private theorem all_levels_failure {d m J : ℕ} (f : DerivationTree →₀ ℝ)
    {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (hfourth : ∀ n, n+1 < J →
      (∑ c : Fin 4 → Bool, ∑ W : SupportedOriginalWickInput f (4*(n+2)),
        |collisionFourthTerm d m c W|) ≤ A) :
    gaussianSample d m {v | ¬∀ s ∈ Finset.Ico 1 J, ‖randomCollisionPart f s v‖ ≤ r} ≤
      ENNReal.ofReal ((J:ℝ)*A/r^4) := by
  have hfail := randomCollision_failure_le_fourth d m J f hr
  simp only [not_forall, exists_prop, not_le] at ⊢
  apply hfail.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity)))
  calc
    randomCollisionFourthMoment d m J f ≤ ∑ _s ∈ Finset.Ico 1 J,A := by
      apply Finset.sum_le_sum
      intro s hs
      have ⟨hs₁,hsJ⟩ := Finset.mem_Ico.mp hs
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      rw [collision_fourth_eq_wick_sum]
      exact (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun W _ => le_abs_self _).trans (hfourth n hsJ)
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hA

/-- At either calibrated sample, all positive locations up to the full escape
horizon meet the production radius `K⁻⁵/C` simultaneously for any fixed
`C > 0`, provided the degree grows at exponent strictly below one thirty-sixth. -/
theorem calibrated_random_collision_level_rate {ε C : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hdegree : exponent ε < 1/36) (hC : 0 < C) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀ s ∈ Finset.Ico 1 (levels ε d),
        ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤
          polynomialCollisionRadius (degree ε) d / C) := by
  obtain ⟨α,hα,hsmall⟩ := exists_between hdegree
  let S := (witness hε hu).size
  let J := levels ε
  let H := fun d => max (S d) (J d+1)
  let f := retainedWith ε c S
  let B := 2*recoveredTiltedConstant 300000000
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (recoveredTiltedConstant_nonneg _)
  have hH : ∀ᶠ d : ℕ in atTop,(H d:ℝ) ≤ (d:ℝ)^α :=
    (calibrated_escape_schedule_bounds hε hu hα).mono fun _ h => h.1
  have hm := recovered_fourth_on_schedule (S:=S) (J:=J) f (M₀:=300000000)
    (by norm_num) (κ:=α) (by linarith) hH (calibrated_profile_inputs hε hu fam)
  let t := 1-36*α
  have ht : 0 < t := by dsimp [t]; linarith
  have hlim := ENNReal.tendsto_ofReal (((tendsto_rpow_neg_atTop ht).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (B*C^4))
  simp only [mul_zero,ENNReal.ofReal_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (.of_forall fun _ => zero_le)
  filter_upwards [hH,hm,(degree_tendsto hu).eventually_gt_atTop 0,
    eventually_ge_atTop (1:ℕ)] with d hH hm hK hd
  have hK' : 0 < (degree ε d:ℝ) := Nat.cast_pos.mpr hK
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hJ : J d ≤ H d := le_trans (Nat.le_succ _) (Nat.le_max_right ..)
  have hKJ := polynomialEscapeLength_ge (degree ε) d
  have hKH : (degree ε d:ℝ) ≤ H d := by
    exact_mod_cast le_trans (by dsimp only [J,levels]; omega : degree ε d ≤ J d) hJ
  have hr : 0 < polynomialCollisionRadius (degree ε) d / C := by
    unfold polynomialCollisionRadius
    positivity
  apply (all_levels_failure (f d) hr (by positivity : 0 ≤ B*(H d:ℝ)^15/d) hm).trans
  apply ENNReal.ofReal_le_ofReal
  have hweight := mul_le_mul (Nat.cast_le.mpr hJ : (J d:ℝ) ≤ H d)
    (pow_le_pow_left₀ hK'.le hKH 20) (by positivity) (by positivity)
  calc
    _ = (B*C^4)*(((J d:ℝ)*(degree ε d:ℝ)^20)*(H d:ℝ)^15/d) := by
      rw [polynomialCollisionRadius,Real.rpow_neg hK'.le,Real.rpow_ofNat]
      field_simp
    _ ≤ (B*C^4)*((H d:ℝ)^36/d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hweight (by positivity : 0 ≤ (H d:ℝ)^15)).trans_eq (by ring)) hd'.le
    _ ≤ (B*C^4)*(((d:ℝ)^α)^36/d) := by gcongr
    _ = (B*C^4)*(d:ℝ)^(-t) := by
      have hdiv (u : ℝ) : (d:ℝ)^u/d=(d:ℝ)^(u-1) := by rw [Real.rpow_sub hd',Real.rpow_one]
      rw [←Real.rpow_mul_natCast hd'.le,hdiv]
      congr 2
      dsimp only [t]
      ring

end EllipsoidFitting.Roadmap.ProfileEscape
