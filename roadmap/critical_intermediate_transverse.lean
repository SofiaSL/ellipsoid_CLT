import roadmap.critical_vertical_unit_path
import roadmap.critical_profile_escape_rate
import roadmap.critical_window_tasks

/-! # A short native comparison for the full vertical error

On the calibrated samples the wrapped stems have Frobenius energy decreasing
geometrically with depth. Truncating at seven quarters of the logarithm leaves
an operator error of order `d^(-a)` for every `a < 1/12`. The comparison of
the remaining stems with the full-sample projection suffices for both vertical
channels when the inverse cube is larger than this error.
-/

open Filter Topology MeasureTheory Matrix Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness CompressedLiftGram VerticalRawEvaluation HorizontalMPEvolution
  VerticalLongFiniteCoefficients VerticalTailVariance MPForcedRecurrence

open private calibrated_aspect_close from roadmap.critical_vertical_unit_path
open private deep_stem_integrable short_cap_room from roadmap.critical_vertical_deep_stems

/-- The cutoff for the full matrix comparison, including both calibrated samples. -/
noncomputable def operatorStemCutoff (d : ℕ) : ℕ := ⌈(7/4:ℝ)*Real.log d⌉₊

private theorem stem_power_bound {d : ℕ} (hd : 0 < d) (b : ℝ) :
    (71/100:ℝ)^⌈b*Real.log (d:ℝ)⌉₊ ≤ (d:ℝ)^(-b/3) := by
  have ratio : (71/100:ℝ) ≤ Real.exp (-(1/3:ℝ)) := calc
    _ ≤ (1-1/24:ℝ)^8 := by norm_num
    _ ≤ (Real.exp (-(1/24:ℝ)))^8 := pow_le_pow_left₀ (by norm_num)
      (by linarith only [Real.add_one_le_exp (-(1/24:ℝ))]) _
    _ = _ := by rw [←Real.exp_nat_mul]; norm_num
  have hT := Nat.le_ceil (b*Real.log (d:ℝ))
  calc _ ≤ (Real.exp (-(1/3:ℝ)))^⌈b*Real.log (d:ℝ)⌉₊ := pow_le_pow_left₀ (by norm_num) ratio _
       _ = _ := by rw [←Real.exp_nat_mul]
       _ ≤ _ := by
         rw [Real.rpow_def_of_pos (by exact_mod_cast hd : (0:ℝ)< d)]
         apply Real.exp_le_exp.mpr
         linarith only [hT]

/-- Starting at depth `ceil(b log d)`, the full deep-stem energy is at most
`512² d^(1-2b/3)` at every raw cap on either calibrated sample. -/
theorem calibrated_stem_energy_at_power {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (b : ℝ)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (N : ℕ → ℕ) :
    ∀ᶠ d : ℕ in atTop, let H := source ε c (witness hε hu).size d
      let Z := fun v : Fin (m d) → Fin d → ℝ => deepStems v (aspect d (m d)) (N d) ⌈b*Real.log (d:ℝ)⌉₊ H
      (∫ v, frobInner (Z v) (Z v) ∂gaussianSample d (m d)) ≤ 512^2*(d:ℝ)^(1-2*b/3) := by
  filter_upwards [ProfileEscape.calibrated_profile_inputs hε hu fam,calibrated_aspect_close hε hu fam,
    (positiveLocalizedActivation_mass_tendsto.comp (degree_tendsto hu)).eventually_le_const
      (by norm_num : (1:ℝ)<4)] with d ⟨hd,_,_,hf,_,hm,_⟩ hγ hc
  let K := degree ε d
  let f := retainedWith ε c (witness hε hu).size d
  have coeff : (∑j : Fin (12*K+2+1), activationCoefficients K j.val^2) ≤ 4 := by
    rw [←show (∑j : Fin (12*K+2+1),primalActivationCoefficients K j.val^2) =
      ∑j : Fin (12*K+2+1),activationCoefficients K j.val^2 by simp only [primalActivationCoefficients,neg_sq],
      primalActivationCoefficients_mass]
    exact hc
  have he := deep_stem_energy_at_ratio (d:=d) (m:=m d) (N:=N d) (T:=⌈b*Real.log (d:ℝ)⌉₊) hd
    (by unfold aspect; positivity : 0 ≤ aspect d (m d)) (by linarith) (q:=71/100) (by norm_num) (by norm_num)
    (by linarith) (le_of_eq (by unfold aspect; ring)) f hf hm coeff
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  apply he.trans
  calc _ ≤ (d:ℝ)*(512*(d:ℝ)^(-b/3))^2 := by gcongr; exact stem_power_bound hd b
       _ = _ := by
         rw [mul_pow,←Real.rpow_mul_natCast hd0.le,mul_left_comm]
         nth_rw 1 [←Real.rpow_one (d:ℝ)]
         rw [←Real.rpow_add hd0]
         congr 2
         push_cast
         ring

/-- The omitted native stems satisfy an operator bound on the original Gaussian
sample, uniformly in the choice of the raw cap. -/
theorem calibrated_operator_stem_good {ε a : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (ha : a < 1/12)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (N : ℕ → ℕ) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (deepStems v (aspect d (m d)) (N d) (operatorStemCutoff d)
        (source ε c (witness hε hu).size d)) ((d:ℝ)^(-a))) := by
  let Z := fun d (v : Fin (m d) → Fin d → ℝ) => deepStems v (aspect d (m d)) (N d) (operatorStemCutoff d)
    (source ε c (witness hε hu).size d)
  have ht := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1/6-2*a)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (512^2:ℝ)
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [calibrated_stem_energy_at_power hε hu (7/4) fam N,eventually_gt_atTop (0:ℕ)] with d h hd
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  let E := fun v => frobInner (Z d v) (Z d v)
  rw [show (1-2*(7/4)/3:ℝ) = -(1/6) by norm_num] at h
  have hI : Integrable E (gaussianSample d (m d)) := deep_stem_integrable _ _ _ _
  have hp := GaussianPairCollisionProbability.nonnegative_moment_tail_le (gaussianSample d (m d))
    E (fun _ => frobInner_self_nonneg _) 1 (by simpa using hI) (((d:ℝ)^(-a))^2) _
    (by positivity) (by simpa only [pow_one,E,Z,operatorStemCutoff] using h)
  apply (measure_mono (s:={v | ¬QFBound (Z d v) ((d:ℝ)^(-a))}) (t:={v | ((d:ℝ)^(-a))^2 < E v}) ?_).trans
    (hp.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro v hv
    change ((d:ℝ)^(-a))^2 < E v
    change ¬QFBound (Z d v) ((d:ℝ)^(-a)) at hv
    apply lt_of_not_ge
    intro he
    apply hv (QFBound_of_frobInner_self_le ?_ (Real.rpow_nonneg hd0.le _) he)
    simp only [Z,deepStems,Matrix.IsSymm,Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun l _ => ((verticalLevel_isSymm v l _).smul _).eq
  · rw [pow_one,←Real.rpow_mul_natCast hd0.le,mul_div_assoc,←Real.rpow_sub hd0]
    apply le_of_eq
    congr 2
    push_cast
    ring

/-- The short unweighted native stem sum and the exact full-sample correction. -/
noncomputable def shortNativeComparison {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  (∑ l ∈ Finset.range (operatorStemCutoff d), verticalLevel v l H) + corrPrimal v γ (evaluateFramed v H)

/-- The sole remaining test compares the short unweighted stems to the exact
projection of the same source, after trace subtraction. -/
def ShortNativeComparisonTask (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ r : ℕ → ℝ, r =o[atTop] inverseDegreeCube (degree ε) ∧
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (verticalTraceFreePart (shortNativeComparison v (aspect d (m d)) (source ε c S d))) (r d))

/-- The raw inverse and finite-label errors and the omitted stems all fit the
inverse-cube budget. One short full-sample operator comparison then implies
the vertical certificate. -/
theorem vertical_of_short_native_comparison {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hupper : 1/2-ε < 1/12)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hshort : ShortNativeComparisonTask ε m c (witness hε hu).size) :
    Nonempty (VerticalEstimate ε m c (witness hε hu).size) := by
  let S := (witness hε hu).size
  let N := fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊
  obtain ⟨a,hat,ha⟩ := exists_between hupper
  obtain ⟨r,hr,hR⟩ := hshort
  have hs := witness_size_le hε hu
  obtain ⟨ha₀,hc⟩ : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧
      (∀ᶠ d : ℕ in atTop, c d 1 = 0) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(witness hε hu).endpointPrimalAdmissible,
        (witness hε hu).eventually_primal_coefficients.mono (fun _ h => h.1)⟩
    · exact ⟨(witness hε hu).endpointDualAdmissible,
        (witness hε hu).eventually_dual_coefficients.mono (fun _ h => h.1)⟩
  have inputs := ProfileEscape.calibrated_profile_inputs hε hu fam
  have hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1 := by
    filter_upwards [inputs,hc] with d h h₁
    unfold retainedWith
    rw [retained_leadingVariance_eq _ _ _ _ h₁]
    exact h.2.2.2.2.2.1
  have hM := inputs.mono (fun d h => h.2.2.2.2.2.2)
  obtain ⟨f,hf,hF⟩ := near_finite_forcing hε hu c S _ hs ha₀ hc hv (by norm_num) hM
  have hi : (fun d : ℕ => (degree ε d:ℝ)/(d:ℝ)) =o[atTop] inverseDegreeCube (degree ε) := by
    simpa only [pow_one, Real.rpow_one] using pow_div_dimension hu 1 (t:=1)
      (by unfold exponent; push_cast; linarith)
  have hi' : nearInverseRadius ε =o[atTop] inverseDegreeCube (degree ε) := hi.const_mul_left _
  have ht := (hi.trans_tendsto (quadraticDegree.slack_tendsto (degree_tendsto hu))).const_mul 31
  have hI := feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
    (vertical_inverse_near_optimal hε hu S _ hs c ha₀ hc hv)
  let t := fun d : ℕ => (d:ℝ)^(-a)
  have ht' : t =o[atTop] inverseDegreeCube (degree ε) := neg_power_small hε hu hat
  refine ⟨⟨fun d => ((r d+2*t d)+2*nearInverseRadius ε d)+2*f d,
    ((hr.add (ht'.const_mul_left 2)).add (hi'.const_mul_left 2)).add (hf.const_mul_left 2),?_⟩⟩
  apply (((hR.and (calibrated_operator_stem_good hε hu ha fam N)).and hI).and hF).mono
  filter_upwards [hc,ha₀.aspect_range,eventually_gt_atTop (0:ℕ),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1]
    with d h₁ hγ hd hlog v hg
  let γ := aspect d (m d)
  let H := source ε c S d
  let Z := deepStems v γ (N d) (operatorStemCutoff d) H
  let F := finiteCoefficientRawResponse H v γ (N d)
  let U := shortNativeComparison v γ H
  let A := rawVerticalError v γ H
  let B := verticalSignedCollisionError v γ H
  change 1 ≤ Real.log (d:ℝ) at hlog
  have hroom : operatorStemCutoff d+2 ≤ N d := by
    apply le_trans _ (short_cap_room hlog)
    apply Nat.add_le_add_right
    apply Nat.ceil_le_ceil
    have hpos : 0 ≤ Real.log (d:ℝ) := by linarith
    linarith
  have hraw : A = U+Z := by
    dsimp only [A,U,Z,rawVerticalError,shortNativeComparison,N]
    rw [raw_eq_prefix_add_deep v (by dsimp [γ]; linarith only [hγ.2] : γ≠1) H hroom]
    abel
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _
    (retained_support_proper _ _ _ _ h₁)
  have hsplit : verticalTraceFreePart (B-F) = verticalTraceFreeRemainder v γ H := by
    dsimp only [B,F,N,verticalSignedCollisionError]
    rw [actual_horizontalRawMPError_eq_finite_add_remainder H hH]
    unfold verticalTraceFreeRemainder
    rw [show ∀ X Y W : Mat d, (X+Y-W)-X=Y-W by intro X Y W; abel]
    rfl
  have total := ((hg.1.1.1.add (verticalTraceFreePart_qf hd hg.1.1.2)).sub
    (verticalTraceFreePart_qf hd hg.1.2)).sub (verticalTraceFreePart_qf hd hg.2)
  change QFBound (((verticalTraceFreePart U+verticalTraceFreePart Z)-verticalTraceFreePart (A-B))-
    verticalTraceFreePart F) _ at total
  have hadd : verticalTraceFreePart U + verticalTraceFreePart Z = verticalTraceFreePart (U+Z) := by
    simp only [verticalTraceFreePart,Matrix.trace_add,add_div,add_smul]
    abel
  rw [hadd,←hraw,←verticalTraceFreePart_sub,sub_sub_cancel,←verticalTraceFreePart_sub,hsplit] at total
  exact total

end EllipsoidFitting.Roadmap.VerticalPolynomial
