import proof.polynomial.vertical.diagonal_response
import proof.polynomial.vertical.single
import graph.offdiag.lift

/-!
# Coordinate receiver

This module collects the following parts, each in its own section:

- `single`: The single-coordinate image and finite root-return defect at the calibrated polynomial degree
- `coordinate_receiver`: From squared coordinate energy to a true inverse response
-/

/-! ## `single` -/

section

/-! # The single-coordinate image and finite root-return defect at the calibrated polynomial degree -/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  VerticalLongFiniteCoefficients RemainingScaffold.VerticalLong RemainingScaffold.VerticalLong.SingleHitDefect CompressedLiftGram VerticalRawEvaluation
  MPInverse WrapTelescope MPForcedRecurrence

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The positive-spectrum single-coordinate response and its finite root-return
defect simultaneously satisfy the inverse-fourth-power radius. -/
theorem single_image_defect_depth_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬(IsUnit (offdiagGram v).det ∧
      QFBound (principalImageResponse (horizontalSource c d) v (aspect d (m d)) (T d))
      (finiteForcingRadius d) ∧ QFBound (principalKernelEndpoint (horizontalSource c d) v (aspect d (m d)) (T d))
        (finiteForcingRadius d) ∧ QFBound (centeredFiniteDefectResponse (horizontalSource c d) v
        (aspect d (m d)) (T d)) (finiteForcingRadius d) ∧
      ∀ j ≤ T d, frobInner (principalCreatedSource (horizontalSource c d) v j)
        (principalCreatedSource (horizontalSource c d) v j) ≤ (d:ℝ)*((15/16:ℝ)^j)^2)}) atTop (𝓝 0) := by
  let C := 45*(polynomialSizeCutoff+1)+12
  let P := 4*C^2*(2:ℝ)^146*(4*C)^15*15^2*5^2
  let Q := 256*primitiveFrobConstant^2*(4*C)^2+1
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  have hQ : 0< Q := by dsimp only [Q]; positivity
  have hlim (p : ℕ) (hp : p+3< polynomialRoot) :
      Tendsto (fun d => (K d:ℝ)^p/(d:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (polynomialDegree.pow_div_dimension p (t:=1) (by rw [polynomialExponent, ← div_eq_mul_one_div, div_lt_one (by norm_num [polynomialRoot])]; exact_mod_cast hp)).trans_tendsto
        (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have hrate := (hlim 37 (by decide)).const_mul (1+P)
  simp only [mul_zero] at hrate
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrate) (.of_forall fun _ => zero_le)
  filter_upwards [eventually_offdiagGram_window_failure_le,
    PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    eventually_principalImage_receiver_decay 1280 (by norm_num),
    (hlim 2 (by decide)).eventually_le_const (inv_pos.mpr (show 0<8*C by positivity)),
    (hlim 8 (by decide)).eventually_le_const zero_lt_one,
    (hlim 16 (by decide)).eventually_le_const (inv_pos.mpr hQ),ha.aspect_range,hc,hv,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with d hgate hcap hdec hroom hi8 hi16 hg hc hv hk hd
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
  let F := fun v : Fin (m d) → Fin d → ℝ => IsUnit (offdiagGram v).det ∧ QFBound (principalImageResponse H v γ N) (finiteForcingRadius d) ∧
    QFBound (principalKernelEndpoint H v γ N) (finiteForcingRadius d) ∧ QFBound (centeredFiniteDefectResponse H v γ N) (finiteForcingRadius d) ∧
    ∀ j ≤ N, frobInner (principalCreatedSource H v j) (principalCreatedSource H v j) ≤ (d:ℝ)*((15/16:ℝ)^j)^2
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
  let V := 3*(D*S)+1
  let W' := V+N+3
  have hV : (V:ℝ)+1 ≤ C*k^2 := by
    apply le_trans _ hW
    exact_mod_cast (show V+1 ≤ W+1 by dsimp only [V,W]; simp only [Nat.mul_assoc]; omega)
  have hW' : (W':ℝ) ≤ (4*C)*k^2 := by
    have h : W' ≤ 4*(W+1) := by dsimp only [W',V,W]; simp only [Nat.mul_assoc]; omega
    have h' : (W':ℝ) ≤ 4*((W:ℝ)+1) := by exact_mod_cast h
    linarith only [h',hW]
  have hR : 0 < finiteForcingRadius d := by change 0 < 1/k^4; positivity
  have hM := hv
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hM
  have hG : μ {v | ¬G v} ≤ ENNReal.ofReal (1/(4*(d:ℝ)^2)) :=
    hgate (m d) γ hcal hg.1 hg.2
  have hF : μ {v | G v ∧ ¬F v} ≤ ENNReal.ofReal (P*(k^37/d)) := by
    have hmd : (m d:ℝ)/(d:ℝ)^2 ≤ 1 := by linarith only [hcal,hg.2]
    have hm' : m d ≤ d^2 := by exact_mod_cast ((div_le_iff₀ (sq_pos_of_pos hd')).mp hmd).trans_eq (one_mul _)
    have hN' : (N:ℝ)+1 ≤ 2*k := by linarith
    have hcap' : 2*(V+N)+2 ≤ d := by
      have hroom' := (div_le_iff₀ hd').mp hroom
      have hh := mul_le_mul_of_nonneg_left hroom' (show 0 ≤ 8*C by positivity)
      rw [←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul] at hh
      have hW'' : (V:ℝ)+(N:ℝ)+3 ≤ (4*C)*k^2 := by exact_mod_cast hW'
      exact_mod_cast (show 2*((V:ℝ)+N)+2 ≤ d by linarith only [hW'',hh])
    have hW'' : (V:ℝ)+(N:ℝ)+2 ≤ (4*C)*k^2 := by
      have he : (V:ℝ)+(N:ℝ)+3 ≤ (4*C)*k^2 := by exact_mod_cast hW'
      linarith
    have hI : (8000000*(N+1:ℝ)^2*(15/16:ℝ)^N)^2*d ≤ (finiteForcingRadius d)^2 := by
      have he := hdec 0
      change 8000000*(mpLongInverseCap 1280 d 0+1:ℝ)^2*(15/16:ℝ)^(mpLongInverseCap 1280 d 0) ≤ _ at he
      simp only [mpLongInverseCap,Nat.zero_max] at he
      change 8000000*(N+1:ℝ)^2*(15/16:ℝ)^N ≤ _ at he
      have hn : (d:ℝ)^(-10:ℝ) = ((d:ℝ)^10)⁻¹ := by rw [Real.rpow_neg hd'.le,Real.rpow_ofNat]
      rw [hn] at he
      apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2) hd'.le).trans
      change _ ≤ (1/k^4)^2
      have h8 : k^8 ≤ d := by simpa only [one_mul] using (div_le_iff₀ hd').mp hi8
      have h19 : (d:ℝ) ≤ (d:ℝ)^19 := by simpa using pow_le_pow_right₀ hd1 (by decide : 1 ≤ 19)
      field_simp
      exact h8.trans h19
    have hDef : primitiveFrobConstant^2*(N+1:ℝ)^4*((d:ℝ)*(4*(V+N+2:ℝ)/d)^2) ≤ (finiteForcingRadius d)^2 := by
      have hcoef := (div_le_iff₀ hd').mp hi16
      have he := mul_le_mul_of_nonneg_left hcoef hQ.le
      rw [←mul_assoc,mul_inv_cancel₀ hQ.ne',one_mul] at he
      have hsmall : 256*primitiveFrobConstant^2*(4*C)^2*k^16 ≤ d := by
        apply le_trans _ he
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp only [Q]
        linarith
      change _ ≤ (1/k^4)^2
      calc
        _ ≤ primitiveFrobConstant^2*(2*k)^4*((d:ℝ)*(4*((4*C)*k^2)/d)^2) := by gcongr
        _ ≤ _ := by
          field_simp
          nlinarith only [hsmall,mul_le_mul_of_nonneg_right hsmall hd'.le]
    have hp := single_responses_failure (D:=D) («T» := N) hd hm' hg.1 hg.2 (by linarith only [hcal])
      f (retained_support_proper _ _ _ _ hc) (retained_support_cost _ _ _ _) hM
      (activationCoefficients (K d)) (activationCoefficients_abs_le (K d)) hR.le hcap' hI hDef
    apply (measure_mono ?_).trans (hp.trans ?_)
    · rintro v ⟨hgV,hfV⟩
      refine ⟨hgV,?_⟩
      by_contra! hn
      exact hfV ⟨isUnit_det_of_mp_window hg.1 hg.2 hgV,hn.1,hn.2.1,hn.2.2⟩
    apply ENNReal.ofReal_le_ofReal
    change 2*(N+1:ℝ)*(V+1:ℝ)^2*(2:ℝ)^146*(V+N+2:ℝ)^15*(D+1:ℝ)^2*5^2/d ≤ _
    calc
      _ ≤ 2*(2*k)*(C*k^2)^2*(2:ℝ)^146*((4*C)*k^2)^15*(15*k)^2*5^2/d := by gcongr
      _ = _ := by dsimp only [P]; ring
  have hsub : {v | ¬F v} ⊆ {v | ¬G v} ∪ {v | G v ∧ ¬F v} := fun v h => by
    by_cases hh : G v
    · exact Or.inr ⟨hh,h⟩
    · exact Or.inl hh
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans ((add_le_add hG hF).trans ?_)
  rw [←ENNReal.ofReal_add (by positivity) (by dsimp [P]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hk37 := one_le_pow₀ hk' (n:=37)
  change 1/(4*(d:ℝ)^2)+P*(k^37/d) ≤ (1+P)*(k^37/d)
  field_simp
  nlinarith only [one_le_mul_of_one_le_of_one_le hk37 hd1]

theorem single_image_defect_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬(IsUnit (offdiagGram v).det ∧
      QFBound (principalImageResponse (horizontalSource c d) v (aspect d (m d)) (T d))
      (finiteForcingRadius d) ∧ QFBound (principalKernelEndpoint (horizontalSource c d) v (aspect d (m d)) (T d))
        (finiteForcingRadius d) ∧ QFBound (centeredFiniteDefectResponse (horizontalSource c d) v
        (aspect d (m d)) (T d)) (finiteForcingRadius d))}) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (single_image_defect_depth_probability c ha hc hv) (.of_forall fun _ => zero_le)
  exact .of_forall fun _ => measure_mono fun _ hbad h =>
    hbad ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `coordinate_receiver` -/

section

/-! # From squared coordinate energy to a true inverse response -/

open Filter Topology Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof MPInverse CompressedLiftGram

/-- On the MP window any symmetric response dominated in squared Frobenius
energy by polynomial energy divided by d has a vanishing K⁻⁴ error. -/
theorem window_energy_probability {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (M : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Mat d)
    (E : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → ℝ) (h0 : ∀d v,0≤ E d v)
    (q : ℕ) (hq : ((q:ℝ)+8+3)*polynomialExponent<1) (A : ℝ) (hA : 0≤ A)
    (hI : ∀ᶠ d in atTop,Integrable (E d) (gaussianSample d (m d)))
    (hE : ∀ᶠ d in atTop,(∫v,E d v ∂gaussianSample d (m d))≤ A*(polynomialDegree d:ℝ)^q/d)
    (hF : ∀ᶠ d in atTop,∀v : Fin (m d) → Fin d → ℝ,
      QFBound (offdiagGram v-(1+aspect d (m d)) • (1:Mat (m d))) (2*Real.sqrt (aspect d (m d))*(1001/1000:ℝ)) →
      (M d v).IsSymm ∧ frobInner (M d v) (M d v)≤40000*E d v) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound (M d v) (finiteForcingRadius d)}) atTop (𝓝 0) := by
  have hlim := (polynomialDegree.pow_div_dimension (q+8) (t:=1) (by push_cast; linarith only [hq])).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  simp only [Real.rpow_one] at hlim
  have hrate := hlim.const_mul (1+40000*A)
  simp only [mul_zero] at hrate
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrate) (.of_forall fun _ => zero_le)
  filter_upwards [eventually_offdiagGram_window_failure_le,hI,hE,hF,ha.aspect_range,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d hgate hi he hctrl hg hk hd
  let k : ℝ := polynomialDegree d
  let γ := aspect d (m d)
  let G := fun v : Fin (m d) → Fin d → ℝ => QFBound (offdiagGram v-(1+γ) • (1:Mat (m d))) (2*Real.sqrt γ*(1001/1000:ℝ))
  let μ := gaussianSample d (m d)
  have hk1 : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk1
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hR : 0< finiteForcingRadius d := by change 0<1/k^4;positivity
  have hB : 40000*(∫v,E d v ∂μ)/(finiteForcingRadius d)^2 ≤ 40000*A*k^(q+8)/d := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤40000)) (sq_nonneg _)).trans_eq
    change 40000*(A*k^q/d)/(1/k^4)^2=_
    rw [pow_add]
    field_simp
  have he' : μ {v | (finiteForcingRadius d)^2<40000*E d v} ≤ ENNReal.ofReal (40000*A*k^(q+8)/d) := by
    apply (((hi.const_mul 40000).div_const ((finiteForcingRadius d)^2)).measure_le_integral
      (.of_forall fun v => div_nonneg (by exact mul_nonneg (by norm_num) (h0 d v)) (sq_nonneg _))
      (fun _ hx => (one_le_div (sq_pos_of_pos hR)).mpr (le_of_lt hx))).trans
    rw [integral_div,integral_const_mul]
    exact ENNReal.ofReal_le_ofReal hB
  have hw : μ {v | ¬G v} ≤ ENNReal.ofReal (1/(4*(d:ℝ)^2)) :=
    hgate _ _ (by unfold γ aspect;ring) hg.1 hg.2
  apply (measure_mono (t:={v | ¬G v}∪{v | (finiteForcingRadius d)^2<40000*E d v}) ?_).trans
  · apply ((measure_union_le _ _).trans (add_le_add hw he')).trans
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
    have hkp := one_le_pow₀ hk1 (n:=q+8)
    change 1/(4*(d:ℝ)^2)+40000*A*k^(q+8)/d ≤ (1+40000*A)*(k^(q+8)/d)
    field_simp
    nlinarith only [one_le_mul_of_one_le_of_one_le hkp hd1]
  intro v hbad
  by_cases hh : G v
  · right
    change (finiteForcingRadius d)^2<40000*E d v
    apply lt_of_not_ge
    intro hsmall
    exact hbad (QFBound_of_frobInner_self_le (hctrl v hh).1 hR.le ((hctrl v hh).2.trans hsmall))
  · exact Or.inl hh

/-- Polynomial coordinate energy divided by the dimension gives a true
same-sample inverse response of radius K⁻⁴ with vanishing failure. -/
theorem inverse_coordinate_probability {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (z : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Fin (m d) → ℝ)
    (q : ℕ) (hq : ((q:ℝ)+8+3)*polynomialExponent<1) (A : ℝ) (hA : 0≤ A)
    (hI : ∀ᶠ d in atTop,Integrable (fun v => ∑r,(z d v r)^2) (gaussianSample d (m d)))
    (hE : ∀ᶠ d in atTop,(∫v,∑r,(z d v r)^2 ∂gaussianSample d (m d))≤ A*(polynomialDegree d:ℝ)^q/d) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (offdiagLift v ((offdiagGram v)⁻¹ *ᵥ z d v)) (finiteForcingRadius d)}) atTop (𝓝 0) := by
  apply window_energy_probability ha _ (fun d v => ∑r,(z d v r)^2) (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) q hq A hA hI hE
  filter_upwards [ha.aspect_range] with d hg
  intro v hh
  refine ⟨offdiagLift_isSymm _ _,(offdiagLift_mulVec_frob_le_of_mp_window v hg.1 hg.2 hh _ _).trans ?_⟩
  have hi := norm_inverse_le_of_mp_window hg.1 hg.2 hh
  simp only [dotProduct,←pow_two]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hi 2] :
    4*‖(offdiagGram v)⁻¹‖^2≤40000) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

end EllipsoidFitting.Quantitative.polynomialWitness

end
