import proof.polynomial.vertical.trace
import graph.polynomial.finite_forcing
import graph.offdiag.projected.diagonal_padded_eventual
import graph.polynomial.vertical.diagonal
import graph.offdiag.schur.original.source

/-!
# Diagonal response

This module collects the following parts, each in its own section:

- `forcing`: Removing finite-label forcing from the polynomial vertical residual
- `diagonal`: Projected polynomial diagonal at the calibrated vertical cutoff
- `diagonal_response`: Two-step diagonal response of the actual polynomial witness
-/

/-! ## `forcing` -/

section

/-! # Removing finite-label forcing from the polynomial vertical residual

The complete primitive response to finite-label exclusions has a vanishing
operator tail at inverse fourth-power degree. Its diagonal vanishes exactly.
The remainder consists of positive initial collisions, later contraction
remainders, and the projected diagonal.
-/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  VerticalLongFiniteCoefficients CompressedLiftGram VerticalRawEvaluation MPInverse WrapTelescope
  MPForcedRecurrence

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

noncomputable def finiteForcingRadius (d : ℕ) : ℝ := 1/(K d:ℝ)^4

theorem finiteForcingRadius_small : finiteForcingRadius =o[atTop] inverseDegreeCube K := by
  have h := quadraticDegree.neg_power polynomialDegree.tendsto_degree (by norm_num : (3:ℝ)<4)
  unfold finiteForcingRadius
  simpa only [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,one_div] using h

/-- The complete finite-label forcing has an unconditional operator estimate
at the actual logarithmic cutoff of the polynomial witness. -/
theorem finite_forcing_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (finiteCoefficientRawResponse (horizontalSource c d) v (aspect d (m d)) (T d))
      (finiteForcingRadius d)}) atTop (𝓝 0) := by
  let C := 45*(polynomialSizeCutoff+1)+12
  let P := 512*primitiveFrobConstant^2*2^5*15^2*5^2*C^2
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  have hlim (p : ℕ) (hp : p+3< polynomialRoot) :
      Tendsto (fun d => (K d:ℝ)^p/(d:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (polynomialDegree.pow_div_dimension p (t:=1) (by rw [polynomialExponent, ← div_eq_mul_one_div, div_lt_one (by norm_num [polynomialRoot])]; exact_mod_cast hp)).trans_tendsto
        (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have h19 := (hlim 19 (by decide)).const_mul (1+P)
  simp only [mul_zero] at h19
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h19) (.of_forall fun _ => zero_le)
  filter_upwards [eventually_offdiagGram_window_failure_le,
    PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    (hlim 2 (by decide)).eventually_le_const (inv_pos.mpr hC),ha.aspect_range,hc,hv,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with d hgate hcap hdim hg hc hv hk hd
  let k : ℝ := K d
  let N := T d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let W := 3*D*S+1+3*(N+2)
  let γ := aspect d (m d)
  let μ := gaussianSample d (m d)
  let H := horizontalSource c d
  let f := retained (c d) (K d) D S
  let G := fun v : Fin (m d) → Fin d → ℝ => QFBound (offdiagGram v-(1+γ) • (1 : Mat (m d)))
    (2*Real.sqrt γ*(1001/1000 : ℝ))
  let F := fun v : Fin (m d) → Fin d → ℝ => QFBound (finiteCoefficientRawResponse H v γ N)
    (finiteForcingRadius d)
  have hcal : 2*((m d:ℝ)/(d:ℝ)^2)=γ := by unfold γ aspect; ring
  have hk' : 1 ≤ k := by dsimp [k];exact_mod_cast hk
  have hkp : 0 < k := zero_lt_one.trans_le hk'
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0:ℝ) < d := zero_lt_one.trans_le hd1
  have hD : (D:ℝ)+1 ≤ 15*k := by dsimp [D,k];push_cast;linarith
  have hN : (N:ℝ) ≤ k := by dsimp only [N,k];exact_mod_cast hcap.2.2
  have hS := (localizedSizeCutoff_bounds polynomialWitness.cutoff_pos.le (K d)).2
  change (S:ℝ) ≤ polynomialSizeCutoff*k+1 at hS
  have hS' : (S:ℝ) ≤ (polynomialSizeCutoff+1)*k := by linarith
  have hD' : (D:ℝ) ≤ 15*k := by linarith
  have hW : (W:ℝ)+1 ≤ C*k^2 := by
    dsimp only [W,C]
    push_cast
    nlinarith only [mul_le_mul hD' hS' (Nat.cast_nonneg _) (by positivity),
      hN, hk', one_le_pow₀ hk' (n:=2),mul_nonneg (sub_nonneg.mpr hk') hkp.le]
  have hWd : W+1 ≤ d := by
    have hkd := (div_le_iff₀ hd').mp hdim
    have h := mul_le_mul_of_nonneg_left hkd hC.le
    rw [←mul_assoc,mul_inv_cancel₀ hC.ne',one_mul] at h
    exact_mod_cast hW.trans h
  have hR : 0 < finiteForcingRadius d := by change 0 < 1/k^4; positivity
  have hM := hv
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hM
  have hG : μ {v | ¬G v} ≤ ENNReal.ofReal (1/(4*(d:ℝ)^2)) :=
    hgate (m d) γ hcal hg.1 hg.2
  have hF : μ {v | G v ∧ ¬F v} ≤ ENNReal.ofReal (P*(k^19/d)) := by
    apply (finiteCoefficientRawResponse_mass_failure hg.1 hg.2 (by linarith only [hcal])
      f (retained_support_proper _ _ _ _ hc) (retained_support_cost _ _ _ _) hM
      _ (activationCoefficients_abs_le _) hWd hR).trans
    apply ENNReal.ofReal_le_ofReal
    have hN' : (N:ℝ)+1 ≤ 2*k := by linarith
    have hW' : (W:ℝ) ≤ C*k^2 := by linarith only [hW]
    change primitiveFrobConstant^2*(N+1:ℝ)^5*8*(D+1:ℝ)^2*5^2*d*(8*(W:ℝ)/d)^2/(1/k^4)^2 ≤ _
    calc
      _ = (512*primitiveFrobConstant^2)*((N+1:ℝ)^5)*((D+1:ℝ)^2)*5^2*(W:ℝ)^2*k^8/d := by field_simp;ring
      _ ≤ (512*primitiveFrobConstant^2)*((2*k)^5)*((15*k)^2)*5^2*(C*k^2)^2*k^8/d := by gcongr
      _ = _ := by dsimp [P]; ring
  have hsub : {v | ¬F v} ⊆ {v | ¬G v} ∪ {v | G v ∧ ¬F v} := fun v h => by
    by_cases hh : G v
    · exact Or.inr ⟨hh,h⟩
    · exact Or.inl hh
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans ((add_le_add hG hF).trans ?_)
  rw [←ENNReal.ofReal_add (by positivity) (by dsimp [P]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hk19 := one_le_pow₀ hk' (n:=19)
  change 1/(4*(d:ℝ)^2)+P*(k^19/d) ≤ (1+P)*(k^19/d)
  field_simp
  nlinarith only [one_le_mul_of_one_le_of_one_le hk19 hd1]

private theorem finite_response_trace {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ) (γ : ℝ) (N : ℕ) :
    (finiteCoefficientRawResponse H v γ N).trace=0 := by
  have hdiag (j : ℕ) (i : Fin d) : finiteCoefficientPrimitive H v γ j i i=0 := by
    have h := forcingPrimitive_offdiag _ _ j (usedRowCorrection_offdiag H v)
      (fun r _ => finiteCoefficientForcing_offdiag H hH v γ r)
    have he := congrArg (fun M : Mat d => M i i) h
    simpa [offdiagProjection_apply,SeedAlgebra.seedOffDiag,finiteCoefficientPrimitive] using he.symm
  simp [finiteCoefficientRawResponse,rawPrimitiveConvolution,Matrix.trace,Matrix.diag,
    Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,offdiagLiftConstraint_polynomial_split,
    offdiagLift_apply,SeedAlgebra.seedOffDiag,hdiag]

/-- The centered positive initial and subsequent collision remainders together
with their projected-diagonal correction. -/
noncomputable def verticalTraceFreeRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  let M := rawPrimitiveConvolution v γ
    (forcingPrimitive (-horizontalPositiveInitialCollision H v) (collisionRemainderForcing H v)) (T d) -
    (1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v (evaluateFramed v H))
  M - (M.trace/d) • (1 : Mat d)

noncomputable def verticalRemainderRadius (d : ℕ) : ℝ := finiteForcingRadius d + verticalTraceRadius d

theorem verticalRemainderRadius_small : verticalRemainderRadius =o[atTop] inverseDegreeCube K :=
  finiteForcingRadius_small.add verticalTraceRadius_small

theorem raw_vertical_of_traceFree_remainder {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1)
    (r : ℕ → ℝ)
    (hr : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (verticalTraceFreeRemainder v (aspect d (m d)) (horizontalSource c d)) (r d)}) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (rawVerticalError v (aspect d (m d)) (horizontalSource c d)) (r d+verticalRemainderRadius d)}) atTop (𝓝 0) := by
  simp only [verticalRemainderRadius,←add_assoc]
  apply raw_vertical_of_traceFree_collision c ha hc hv
  apply failure_tendsto_zero_of_le_add hr (finite_forcing_probability c ha hc hv)
  filter_upwards [hc] with d h1
  let H := horizontalSource c d
  let γ := aspect d (m d)
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)
  have hmat (v : Fin (m d) → Fin d → ℝ) :
      verticalTraceFreeCollisionError v γ H =
        verticalTraceFreeRemainder v γ H + finiteCoefficientRawResponse H v γ (T d) := by
    simp only [verticalTraceFreeCollisionError,verticalSignedCollisionError,verticalTraceFreeRemainder,
      actual_horizontalRawMPError_eq_finite_add_remainder H hH,Matrix.trace_sub,Matrix.trace_add,
      finite_response_trace H hH,zero_add]
    abel
  apply (measure_mono _).trans (measure_union_le _ _)
  intro v hv
  by_cases h : QFBound (verticalTraceFreeRemainder v γ H) (r d)
  · exact Or.inr (fun hF => hv (by rw [hmat]; exact h.add hF))
  · exact Or.inl h

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `diagonal` -/

section

/-! # Projected polynomial diagonal at the calibrated vertical cutoff

Replacing the inverse in the diagonal lift by the polynomial of degree
`T-2` costs a vanishing radius for the complete retained source.  The
estimate includes the projection, the scalar multiplier, and the trace
subtraction used in the vertical comparison. -/

open Filter Topology MeasureTheory Matrix Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  CompressedLiftGram MPInverse VerticalLongFiniteCoefficients VerticalRawEvaluation WrapTelescope MPForcedRecurrence

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

noncomputable def verticalTraceFreePart {d : ℕ} (M : Mat d) :=
  M - (M.trace / d) • (1 : Mat d)

theorem verticalTraceFreePart_sub {d : ℕ} (X Y : Mat d) :
    verticalTraceFreePart (X-Y) = verticalTraceFreePart X - verticalTraceFreePart Y := by
  simp only [verticalTraceFreePart,Matrix.trace_sub,sub_div,sub_smul]
  abel

theorem verticalTraceFreePart_qf {d : ℕ} (hd : 0< d) {M : Mat d} {r : ℝ}
    (h : QFBound M r) : QFBound (verticalTraceFreePart M) (2*r) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht : |M.trace/d| ≤ r := by
    rw [abs_div,abs_of_nonneg hd'.le,div_le_iff₀ hd',mul_comm]
    exact MiddleTailSourceVariance.abs_trace_le_of_qfBound h
  have hI : QFBound (1 : Mat d) 1 := by
    refine ⟨Matrix.isSymm_one,fun x => ?_⟩
    have hx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
    simp [abs_of_nonneg hx]
  exact (h.sub (hI.smul (M.trace/d))).mono (by simpa only [mul_one,two_mul] using add_le_add_right ht r)

noncomputable def verticalDiagonalPolynomial {d : ℕ} (γ : ℝ) :=
  mpInversePolynomial γ (T d - 2)

/-- The trace-free vertical remainder with the polynomial inside its
projected diagonal. The centering uses the trace of the whole response. -/
noncomputable def verticalPolynomialDiagonalRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  verticalTraceFreePart (rawPrimitiveConvolution v γ
    (forcingPrimitive (-horizontalPositiveInitialCollision H v) (collisionRemainderForcing H v)) (T d) -
    (1-γ)⁻¹ • projPerp v (offdiagPolynomialLiftDiagonal v
      (verticalDiagonalPolynomial (d:=d) γ) (evaluateFramed v H)))

/-- The inverse replacement, including trace-free projection, costs at
most the previous inverse radius at polynomial degree. -/
theorem vertical_diagonal_inverse_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    ∀ᶠ d : ℕ in atTop, gaussianSample d (m d) {v | ¬QFBound
      (verticalTraceFreeRemainder v (aspect d (m d)) (horizontalSource c d) -
       verticalPolynomialDiagonalRemainder v (aspect d (m d)) (horizontalSource c d))
      (verticalInverseRadius d)} ≤ ENNReal.ofReal (31*((K d:ℝ)/(d:ℝ))) := by
  filter_upwards [eventually_projectedOffdiagPolynomialDiagonal_sub_two_failure_le_calibrated 1280
    (by norm_num),ha.aspect_range,hc,hv,eventually_ge_atTop (1:ℕ),
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d hdiag hg h1 hvar hd hk
  let γ := aspect d (m d)
  let H := horizontalSource c d
  let R : ℝ := 75*(K d:ℝ)*(d:ℝ)
  let p := verticalDiagonalPolynomial (d:=d) γ
  let P := fun v : Fin (m d) → Fin d → ℝ => projPerp v (offdiagPolynomialLiftDiagonal v p (evaluateFramed v H))
  let I := fun v : Fin (m d) → Fin d → ℝ => projPerp v (offdiagInverseLiftDiagonal v (evaluateFramed v H))
  let B := 51232*(1+R)/(d:ℝ)^4
  let μ := gaussianSample d (m d)
  let S := {v : Fin (m d) → Fin d → ℝ | ¬QFBound (evaluateFramed v H) R}
  let A := {v : Fin (m d) → Fin d → ℝ | QFBound (evaluateFramed v H) R ∧ ¬QFBound (P v-I v) B}
  have hS : μ S ≤ ENNReal.ofReal (30*((K d:ℝ)/(d:ℝ))) := horizontal_source_qf_failure hd hk c h1 hvar
  have hcal : 2*((m d:ℝ)/(d:ℝ)^2)=γ := by dsimp [γ,aspect]; ring
  have hA : μ A ≤ ENNReal.ofReal (3/(8*(d:ℝ)^2)) := by
    simpa only [A,B,P,I,p,γ,verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using
      hdiag (m d) 0 γ R (fun v => evaluateFramed v H) hcal hg.1 hg.2 (by dsimp [R]; positivity)
  have hk1 : 1 ≤ (K d:ℝ) := by exact_mod_cast hk
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hdpos : 0 < (d:ℝ) := zero_lt_one.trans_le hd1
  have ha' : |(1-γ)⁻¹| ≤ 4 := by
    have hh : γ ≤ 3/4 := hg.2
    rw [abs_inv,abs_of_pos (by linarith : 0<1-γ),←one_div,div_le_iff₀ (by linarith)]
    linarith
  have hB : 8*B ≤ verticalInverseRadius d := by
    have hkd := one_le_mul_of_one_le_of_one_le hk1 hd1
    have hc : 1+R ≤ 76*((K d:ℝ)*d) := by dsimp [R]; linarith
    have hpow : 1 ≤ (d:ℝ)^2 := one_le_pow₀ hd1
    calc
      8*B ≤ 8*(51232*(76*((K d:ℝ)*d))/(d:ℝ)^4) := by dsimp only [B]; gcongr
      _ = 31149056*((K d:ℝ)/(d:ℝ))/(d:ℝ)^2 := by field_simp; ring
      _ ≤ 31149056*((K d:ℝ)/(d:ℝ)) := div_le_self (by positivity) hpow
      _ ≤ verticalInverseRadius d := by unfold verticalInverseRadius; gcongr; norm_num
  have hsub : {v | ¬QFBound (verticalTraceFreeRemainder v γ H -
      verticalPolynomialDiagonalRemainder v γ H) (verticalInverseRadius d)} ⊆ S ∪ A := by
    intro v h
    by_cases hs : QFBound (evaluateFramed v H) R
    · refine Or.inr ⟨hs,fun hp => h ?_⟩
      have he : verticalTraceFreeRemainder v γ H - verticalPolynomialDiagonalRemainder v γ H =
          verticalTraceFreePart ((1-γ)⁻¹ • (P v-I v)) := by
        change verticalTraceFreePart (_ - (1-γ)⁻¹ • I v) -
          verticalTraceFreePart (_ - (1-γ)⁻¹ • P v) = _
        rw [←verticalTraceFreePart_sub,smul_sub]
        congr 1
        abel
      rw [he]
      exact (verticalTraceFreePart_qf hd (hp.smul _)).mono ((by
        have h0 : 0 ≤ B := by dsimp [B,R]; positivity
        nlinarith only [mul_le_mul_of_nonneg_right ha' h0] : 2*(|(1-γ)⁻¹| * B) ≤ 8*B).trans hB)
    · exact Or.inl hs
  apply ((measure_mono hsub).trans (measure_union_le S A)).trans ((add_le_add hS hA).trans ?_)
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  nlinarith only [one_le_mul_of_one_le_of_one_le hk1 hd1]

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `diagonal_response` -/

section

/-! # Two-step diagonal response of the actual polynomial witness -/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  CompressedLiftGram MPInverse VerticalLongFiniteCoefficients VerticalRawEvaluation WrapTelescope
  MPForcedRecurrence GramRankOne PolynomialDiagonal

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

noncomputable def verticalDiagonalTrial {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := aeval (offdiagGram v) p *ᵥ constraintMap v (evaluateFramed v H)
  trialResponse v w (trialWeights v γ p w) (trialCoordinates v γ p w)

noncomputable def verticalDiagonalTrialRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  verticalTraceFreePart (rawPrimitiveConvolution v γ
    (forcingPrimitive (-horizontalPositiveInitialCollision H v) (collisionRemainderForcing H v)) (T d) -
    (1-γ)⁻¹ • verticalDiagonalTrial v γ H)

theorem diagonal_trial_source_gates {d m : ℕ} (hd : 1≤ d) (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1/4≤γ) (hγ' : γ≤3/4) (H : FramedCombination)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ)))
    (hC : ‖H2Covariance.h2Gram v‖ ≤ 2)
    (hP : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) (verticalDiagonalPolynomial (d:=d) γ)‖ ≤ ((d:ℝ)⁻¹)^2)
    {U : ℝ} (hU : 0≤ U) (hE : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤ U^2) :
    let p := verticalDiagonalPolynomial (d:=d) γ
    let G := offdiagGram v
    let w := aeval G p *ᵥ constraintMap v (evaluateFramed v H)
    ‖1-G*aeval G p‖ ≤ 4*((d:ℝ)⁻¹)^2 ∧ ‖traceFreeDiagonalCoordinates v‖ ≤ 2 ∧
      euclidean ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w) ≤ 404*U ∧ euclidean w ≤ 202*U := by
  let p := verticalDiagonalPolynomial (d:=d) γ
  let G := offdiagGram v
  let P := aeval G p
  let X := evaluateFramed v H
  let g := constraintMap v X
  let w := P *ᵥ g
  let C := traceFreeDiagonalCoordinates v
  have hd' : 1≤(d:ℝ) := by exact_mod_cast hd
  have hδ1 : ((d:ℝ)⁻¹)^2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hd')
  have hP' : ‖P‖ ≤ 101 := by
    calc
      _=‖(P-G⁻¹)+G⁻¹‖ := by rw [sub_add_cancel]
      _≤‖P-G⁻¹‖+‖G⁻¹‖ := norm_add_le _ _
      _≤1+100 := add_le_add (by rw [norm_sub_rev];exact hP.trans hδ1)
        (norm_inverse_le_of_mp_window hγ hγ' hG)
      _=_ := by norm_num
  have hη : ‖1-G*P‖ ≤ 4*((d:ℝ)⁻¹)^2 := by
    have hi : G*G⁻¹=1 := Matrix.mul_nonsing_inv _ (isUnit_det_of_mp_window hγ hγ' hG)
    calc
      _=‖G*(G⁻¹-P)‖ := by rw [Matrix.mul_sub,hi]
      _≤‖G‖*‖G⁻¹-P‖ := norm_mul_le _ _
      _≤_ := mul_le_mul (norm_offdiagGram_le_four_of_window v hγ hγ' hG) hP (norm_nonneg _) (by norm_num)
  have hC2 := traceFreeDiagonalCoordinates_transpose_norm_sq_le_two_of_h2 (by omega) v hC
  have hCT : ‖Cᵀ‖ ≤ 2 := by change ‖Cᵀ‖^2≤2 at hC2; nlinarith
  have hC' : ‖C‖ ≤ 2 := by simpa only [realMatrix_l2_opNorm_transpose] using hCT
  have hoff : offdiagProjection d X=X := by
    have hz (i : Fin d) : X i i=0 := by
      simp only [X,evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,
        Matrix.smul_apply,smul_eq_mul,FramedShape.matrix_diag_eq_zero,mul_zero,Finset.sum_const_zero]
    ext i j
    by_cases hij : i=j
    · subst j; simp [offdiagProjection_apply,SeedAlgebra.seedOffDiag,hz]
    · simp [offdiagProjection_apply,SeedAlgebra.seedOffDiag,hij]
  have he : euclidean g ≤ 2*U := by
    apply (sq_le_sq₀ (euclidean_nonneg _) (by positivity : 0≤2*U)).mp
    rw [euclidean_sq]
    exact (constraintMap_energy_le_frob_of_mp_window v hγ hγ' hG X hoff).trans
      ((mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ)≤4)).trans_eq (by ring))
  have hw : euclidean w ≤ 202*U :=
    (euclidean_mulVec P g).trans ((mul_le_mul hP' he (euclidean_nonneg _) (by norm_num)).trans_eq (by ring))
  have hu : euclidean (Cᵀ *ᵥ w) ≤ 404*U :=
    (euclidean_mulVec _ _).trans ((mul_le_mul hCT hw (euclidean_nonneg _) (by norm_num)).trans_eq (by ring))
  exact ⟨hη,hC',hu,hw⟩

private theorem diagonal_trial_of_gates {d m : ℕ} (hd : 1≤ d) (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1/4≤γ) (hγ' : γ≤3/4) (H : FramedCombination)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ)))
    (hC : ‖H2Covariance.h2Gram v‖ ≤ 2)
    (hP : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) (verticalDiagonalPolynomial (d:=d) γ)‖ ≤ ((d:ℝ)⁻¹)^2)
    {b U : ℝ} (hb : ‖centeredPolynomialKernel v γ (verticalDiagonalPolynomial (d:=d) γ)‖ ≤ b)
    (hb1 : b≤1) (hU : 0≤ U) (hE : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤ U^2) :
    QFBound (verticalPolynomialDiagonalRemainder v γ H-verticalDiagonalTrialRemainder v γ H)
      (3232*(b^2+160*((d:ℝ)⁻¹)^2)*U) := by
  let p := verticalDiagonalPolynomial (d:=d) γ
  let G := offdiagGram v
  let P := aeval G p
  let X := evaluateFramed v H
  let g := constraintMap v X
  let w := P *ᵥ g
  let C := traceFreeDiagonalCoordinates v
  obtain ⟨hη,hC',hu,_⟩ := diagonal_trial_source_gates hd v hγ hγ' H hG hC hP hU hE
  have hr := second_order_error (by omega) v hγ hγ' hG p w hb hb1 hη hC' hu
  have hγi : |(1-γ)⁻¹| ≤ 4 := by
    rw [abs_inv,abs_of_pos (by linarith : 0<1-γ),←one_div,div_le_iff₀ (by linarith)]
    linarith
  have hid : verticalPolynomialDiagonalRemainder v γ H-verticalDiagonalTrialRemainder v γ H =
      verticalTraceFreePart ((1-γ)⁻¹ • (verticalDiagonalTrial v γ H-
      projPerp v (offdiagPolynomialLiftDiagonal v p X))) := by
    unfold verticalPolynomialDiagonalRemainder verticalDiagonalTrialRemainder
    rw [←verticalTraceFreePart_sub,smul_sub]
    congr 1
    change (_ - (1-γ)⁻¹ • projPerp v (offdiagPolynomialLiftDiagonal v p X)) - (_ - _) = _
    abel
  rw [hid]
  have hn := hr.neg
  rw [neg_sub] at hn
  apply (verticalTraceFreePart_qf hd (hn.smul ((1-γ)⁻¹))).mono
  have hs : 0≤(b^2+40*(4*((d:ℝ)⁻¹)^2))*(404*U) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right hγi hs]

/-- A high-probability Frobenius bound for the full signed input. -/
theorem diagonal_input_energy_failure {d m : ℕ} (hd : 1≤ d) (hk : 1≤ K d)
    (c : ℕ → ℕ → ℝ) (hc : c d 1=0)
    (hv : leadingVariance (aspect d m)
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    gaussianSample d m {v | (d:ℝ)*(K d:ℝ)^4 <
      frobInner (evaluateFramed v (horizontalSource c d)) (evaluateFramed v (horizontalSource c d))} ≤
      ENNReal.ofReal (11250/(K d:ℝ)^2) := by
  let μ := gaussianSample d m
  let D := 12*K d+2
  let H := horizontalSource c d
  let E := fun v : Fin m → Fin d → ℝ => frobInner (evaluateFramed v H) (evaluateFramed v H)
  let R := (d:ℝ)*(K d:ℝ)^4
  have hk' : 1≤(K d:ℝ) := by exact_mod_cast hk
  have hk0 : 0<(K d:ℝ) := zero_lt_one.trans_le hk'
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hR : 0< R := by dsimp only [R];positivity
  have hM := hv
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hM
  have hE : ∫ v, E v ∂μ ≤ 2*(D+1:ℝ)^2 * 5^2 * d :=
    horizontal_source_energy hd (γ:=aspect d m) (by unfold aspect; positivity)
      (by unfold aspect; apply le_of_eq; ring) _ (retained_support_proper _ _ _ _ hc) hM _
      (by norm_num) (activationCoefficients_abs_le _)
  have hI : Integrable E μ := by
    simp only [E, frobInner_eq_sum, ←sq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      ((evaluateFramed_isPolyFn H i j).pow 2).integrable))
  have he := (hI.div_const R).measure_le_integral
    (Eventually.of_forall fun v => div_nonneg (frobInner_self_nonneg _) hR.le)
    (s := {v | R< E v}) (fun v h => (le_div_iff₀ hR).mpr (by simpa only [one_mul] using h.le))
  apply he.trans
  rw [integral_div]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right hE hR.le).trans
  have hD : (D:ℝ)+1 ≤ 15*(K d:ℝ) := by dsimp [D];push_cast;linarith
  have hh := pow_le_pow_left₀ (by positivity : 0≤(D:ℝ)+1) hD 2
  dsimp only [R]
  rw [div_le_div_iff₀ hR (sq_pos_of_pos hk0)]
  nlinarith only [mul_le_mul_of_nonneg_right hh (show 0≤(d:ℝ)*(K d:ℝ)^2 by positivity)]

/-- A radius small compared with the inverse-cubic activation slack. -/
noncomputable def verticalDiagonalTrialRadius (d : ℕ) : ℝ :=
  520352*((K d:ℝ)^2/(d:ℝ)^(1/6:ℝ))

theorem verticalDiagonalTrialRadius_small :
    verticalDiagonalTrialRadius =o[atTop] inverseDegreeCube polynomialDegree :=
  (polynomialDegree.pow_div_dimension 2 (t:=1/6) (by norm_num)).const_mul_left 520352

theorem diagonal_kernel_rate :
    ∀ᶠ d : ℕ in atTop,
      schurPaddedFixedCenteredInverseRadius*(sharpenedTraceOrder 0 d:ℝ)^2*(d:ℝ)^(-1/2:ℝ)
        ≤ (d:ℝ)^(-1/3:ℝ) := by
  let C := schurPaddedFixedCenteredInverseRadius
  have hlog := ((isLittleO_log_rpow_rpow_atTop (6:ℝ) (by norm_num : (0:ℝ)<1/6)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul |C|
  rw [mul_zero] at hlog
  filter_upwards [(sharpenedTraceOrder_isLittleO_log_cube 0).def zero_lt_one,
    hlog.eventually_le_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop (1:ℕ)] with d hq hlog hd
  have hd' : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd'
  have hq' : (sharpenedTraceOrder 0 d:ℝ) ≤ Real.log (d:ℝ)^3 := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hd') 3),one_mul] using hq
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hq' 2
  have hC : |C| *(Real.log (d:ℝ)^6) ≤ (d:ℝ)^(1/6:ℝ) := by
    have hh : |C| * (Real.log (d:ℝ)^6)/(d:ℝ)^(1/6:ℝ) ≤ 1 := by
      simpa only [Function.comp_apply,Real.rpow_ofNat,mul_div_assoc] using hlog
    simpa only [one_mul] using (div_le_iff₀ (Real.rpow_pos_of_pos hd0 _)).mp hh
  calc
    _ ≤ (|C| *(Real.log (d:ℝ)^6))*(d:ℝ)^(-1/2:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (le_abs_self C) (by simpa only [←pow_mul] using hpow) (sq_nonneg _) (abs_nonneg _)
    _ ≤ (d:ℝ)^(1/6:ℝ)*(d:ℝ)^(-1/2:ℝ) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by rw [←Real.rpow_add hd0];norm_num

private theorem diagonal_trial_rate {d : ℕ} (hd : 1≤ d) :
    3232*(((d:ℝ)^(-1/3:ℝ))^2+160*((d:ℝ)⁻¹)^2)*(Real.sqrt d*(K d:ℝ)^2) ≤ verticalDiagonalTrialRadius d := by
  have hd' : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd'
  have he : ((d:ℝ)⁻¹)^2 ≤ ((d:ℝ)^(-1/3:ℝ))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hd' (by norm_num)
  calc
    _ ≤ 3232*(((d:ℝ)^(-1/3:ℝ))^2+160*((d:ℝ)^(-1/3:ℝ))^2)*(Real.sqrt d*(K d:ℝ)^2) := by gcongr
    _ = _ := by
      rw [←Real.rpow_ofNat ((d:ℝ)^(-1/3:ℝ)),←Real.rpow_mul hd0.le,Real.sqrt_eq_rpow,verticalDiagonalTrialRadius]
      have hh : (d:ℝ)^((-1/3:ℝ)*2)*(d:ℝ)^(1/2:ℝ)=((d:ℝ)^(1/6:ℝ))⁻¹ := by
        rw [←Real.rpow_add hd0,←Real.rpow_neg hd0.le];norm_num
      rw [div_eq_mul_inv ((K d:ℝ)^2),←hh]
      ring

/-- The finite Schur response approximates the full projected polynomial
diagonal for the actual horizontal input, with vanishing failure probability. -/
theorem vertical_diagonal_trial_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (verticalPolynomialDiagonalRemainder v (aspect d (m d)) (horizontalSource c d) -
       verticalDiagonalTrialRemainder v (aspect d (m d)) (horizontalSource c d))
      (verticalDiagonalTrialRadius d)}) atTop (𝓝 0) := by
  have hdk := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp polynomialDegree.tendsto_degree)
  have hzeroK : Tendsto (fun d => 11250/(K d:ℝ)^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,mul_zero,div_eq_mul_inv] using hdk.const_mul 11250
  have hzeroD : Tendsto (fun d : ℕ => 1/(d:ℝ)^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,one_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hzero := ENNReal.tendsto_ofReal (hzeroD.add hzeroK)
  simp only [zero_add,ENNReal.ofReal_zero] at hzero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero (.of_forall fun _ => zero_le)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 7
  filter_upwards [ha.aspect_range,hc,hv,eventually_ge_atTop (1:ℕ),polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    eventually_offdiagGram_window_failure_le,H2Covariance.eventually_h2Gram_norm_failure_le,
    SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num),
    eventually_schurPaddedFixedCenteredInverse_failure_le 0 1280 (by norm_num),hlog,diagonal_kernel_rate]
    with d hg h1 hvar hd hk hG hJ hP hB hlog hrate
  let γ := aspect d (m d)
  let μ := gaussianSample d (m d)
  let H := horizontalSource c d
  let p := verticalDiagonalPolynomial (d:=d) γ
  let b := (d:ℝ)^(-1/3:ℝ)
  let G := {v : Fin (m d) → Fin d → ℝ | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat (m d))) (2*Real.sqrt γ*(1001/1000:ℝ))}
  let J := {v : Fin (m d) → Fin d → ℝ | 2 < ‖H2Covariance.h2Gram v‖}
  let B := {v : Fin (m d) → Fin d → ℝ | b < ‖centeredPolynomialKernel v γ p‖}
  let E := {v : Fin (m d) → Fin d → ℝ | (d:ℝ)*(K d:ℝ)^4 < frobInner (evaluateFramed v H) (evaluateFramed v H)}
  have hd' : 1≤(d:ℝ) := by exact_mod_cast hd
  have hm : 0 < m d := by
    by_contra! h
    have hz : m d=0 := by omega
    have := hg.1
    simp [aspect,hz] at this
    linarith
  have hcal : 2*((m d:ℝ)/(d:ℝ)^2) = γ := by dsimp only [γ,aspect]; ring
  have hG' : μ G ≤ ENNReal.ofReal (1/(4*(d:ℝ)^2)) := hG (m d) γ hcal hg.1 hg.2
  have hJ' : μ J ≤ ENNReal.ofReal (1/(16*(d:ℝ)^2)) := hJ (m d) γ hcal (by linarith only [hg.1]) hg.2
  have hB' : μ B ≤ ENNReal.ofReal (1/(4*(d:ℝ)^2)) := by
    refine (measure_mono (s := B) ?_).trans
      (hB (m d) 0 0 γ hm hcal hg.1 hg.2 (by simpa only [rawVertexBudget,Nat.zero_add,Nat.mul_zero,Nat.cast_ofNat,Function.comp_apply] using hlog))
    intro v (hv : b < ‖centeredPolynomialKernel v γ p‖)
    simpa only [Set.mem_ofPred_eq,verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max,centeredPolynomialKernel,p] using lt_of_le_of_lt hrate hv
  have hE' : μ E ≤ ENNReal.ofReal (11250/(K d:ℝ)^2) := diagonal_input_energy_failure hd hk c h1 hvar
  have hsub : {v | ¬QFBound (verticalPolynomialDiagonalRemainder v γ H-verticalDiagonalTrialRemainder v γ H)
      (verticalDiagonalTrialRadius d)} ⊆ G ∪ (J ∪ (B ∪ E)) := by
    intro v h
    by_contra! hn
    simp only [Set.mem_union,not_or] at hn
    have hgV : QFBound (offdiagGram v-(1+γ) • (1 : Mat (m d))) (2*Real.sqrt γ*(1001/1000:ℝ)) := not_not.mp hn.1
    have hpV : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖ ≤ ((d:ℝ)⁻¹)^2 := by
      simpa only [p,verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using hP (m d) 0 γ v hg.1 hg.2 hgV
    apply h
    apply (diagonal_trial_of_gates hd v hg.1 hg.2 H hgV (le_of_not_gt hn.2.1) hpV (le_of_not_gt hn.2.2.1)
      (Real.rpow_le_one_of_one_le_of_nonpos hd' (by norm_num)) (U:=Real.sqrt d*(K d:ℝ)^2) (by positivity) ?_).mono (diagonal_trial_rate hd)
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul]
    exact le_of_not_gt hn.2.2.2
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans
    ((add_le_add hG' ((measure_union_le _ _).trans (add_le_add hJ' ((measure_union_le _ _).trans
      (add_le_add hB' hE'))))).trans ?_)
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hd0 : 0<(d:ℝ) := zero_lt_one.trans_le hd'
  suffices hh : 1/(4*(d:ℝ)^2)+1/(16*(d:ℝ)^2)+1/(4*(d:ℝ)^2) ≤ 1/(d:ℝ)^2 by linarith only [hh]
  field_simp
  norm_num

/-- Full inverse and projected-diagonal replacement in the centered comparison. -/
theorem vertical_diagonal_total_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (verticalTraceFreeRemainder v (aspect d (m d)) (horizontalSource c d) -
       verticalDiagonalTrialRemainder v (aspect d (m d)) (horizontalSource c d))
      (verticalInverseRadius d+verticalDiagonalTrialRadius d)}) atTop (𝓝 0) := by
  have hlim := (polynomialDegree.pow_div_dimension 1 (t:=1) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have hzero : Tendsto (fun d => ENNReal.ofReal (31*((K d:ℝ)/(d:ℝ)))) atTop (𝓝 0) := by
    simpa only [pow_one,Real.rpow_one,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hlim.const_mul 31)
  apply failure_tendsto_zero_of_le_add hzero (vertical_diagonal_trial_probability c ha hc hv)
  filter_upwards [vertical_diagonal_inverse_probability c ha hc hv] with d hinv
  let γ := aspect d (m d)
  let H := horizontalSource c d
  let A := {v : Fin (m d) → Fin d → ℝ | ¬QFBound
    (verticalTraceFreeRemainder v γ H-verticalPolynomialDiagonalRemainder v γ H) (verticalInverseRadius d)}
  let B := {v : Fin (m d) → Fin d → ℝ | ¬QFBound
    (verticalPolynomialDiagonalRemainder v γ H-verticalDiagonalTrialRemainder v γ H) (verticalDiagonalTrialRadius d)}
  apply ((measure_mono ?_).trans (measure_union_le A B)).trans (add_le_add hinv le_rfl)
  intro v hv
  by_cases h : v∈A
  · exact Or.inl h
  · apply Or.inr
    intro hb
    have ha : QFBound (verticalTraceFreeRemainder v γ H-verticalPolynomialDiagonalRemainder v γ H)
        (verticalInverseRadius d) := not_not.mp h
    exact hv (by simpa only [sub_add_sub_cancel] using ha.add hb)

theorem vertical_diagonal_total_radius_small :
    (fun d => verticalInverseRadius d+verticalDiagonalTrialRadius d) =o[atTop] inverseDegreeCube polynomialDegree :=
  verticalInverseRadius_small.add verticalDiagonalTrialRadius_small

end EllipsoidFitting.Quantitative.polynomialWitness

end
