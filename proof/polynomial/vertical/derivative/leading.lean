import proof.polynomial.vertical.derivative
import proof.polynomial.vertical.diagonal_response
import proof.polynomial.vertical.rsc.probability
import proof.polynomial.vertical.coordinate_receiver
import graph.polynomial.vertical.recurrent_normal
import model.invariance

/-!
# Leading

This module collects the following parts, each in its own section:

- `receiver`: Removing the initial derivative cutoff on the actual Gaussian sample
- `leading`: The explicit leading old-row receiver of the initial derivative
-/

/-! ## `receiver` -/

section

/-! # Removing the initial derivative cutoff on the actual Gaussian sample -/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied CompressedLiftGram
  MPInverse WrapTelescope MPInsertion MPInsertion.GaussianIBP

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

noncomputable def derivativeInverseReceiver {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) : Mat d :=
  offdiagLift v ((offdiagGram v)⁻¹ *ᵥ sourceDerivativeInitialCoordinates H v)

/-- In the occupied derivative term the complete finite prefix can be
replaced by the true inverse at radius 2/d^9. -/
theorem derivative_inverse_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (sourceDerivativeInitialRawResponse (horizontalSource c d) v (aspect d (m d)) (T d) -
        derivativeInverseReceiver (horizontalSource c d) v) (2/(d:ℝ)^9)}) atTop (𝓝 0) := by
  let C := 45*(polynomialSizeCutoff+1)+2
  let A := 256*C^2*(4*C)^2*15^2*5^2
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  have hlim := (polynomialDegree.pow_div_dimension 10 (t:=1) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  simp only [Real.rpow_one] at hlim
  have hrate := hlim.const_mul (1+A)
  simp only [mul_zero] at hrate
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrate) (.of_forall fun _ => zero_le)
  filter_upwards [eventually_offdiagGram_window_failure_le,
    eventually_rawPrimitivePrefix_sub_inverse_le 1280 (by norm_num),
    PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    ha.aspect_range,hc,hv,polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with d hgate htail hcap hg h1 hvar hk hd
  let k : ℝ := K d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let H := horizontalSource c d
  let γ := aspect d (m d)
  let f := retained (c d) (K d) D S
  let μ := gaussianSample d (m d)
  let E := fun v : Fin (m d) → Fin d → ℝ => ∑r,(sourceDerivativeInitialCoordinates H v r)^2
  let G := fun v : Fin (m d) → Fin d → ℝ => QFBound (offdiagGram v-(1+γ) • (1 : Mat (m d)))
    (2*Real.sqrt γ*(1001/1000:ℝ))
  have hk' : 1 ≤ k := by dsimp only [k]; exact_mod_cast hk
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hD : (D:ℝ)+1 ≤ 15*k := by dsimp [D,k]; push_cast; linarith
  have hS := (localizedSizeCutoff_bounds polynomialWitness.cutoff_pos.le (K d)).2
  change (S:ℝ) ≤ polynomialSizeCutoff*k+1 at hS
  have hV : (V:ℝ)+1 ≤ C*k^2 := by
    have hd' : (D:ℝ)≤15*k := by linarith
    have hs' : (S:ℝ)≤(polynomialSizeCutoff+1)*k := by linarith
    dsimp only [V,C]
    push_cast
    nlinarith only [mul_le_mul hd' hs' (Nat.cast_nonneg _) (by positivity : 0≤15*k),one_le_pow₀ hk' (n:=2)]
  have h4V : 4*(V:ℝ)+1 ≤ (4*C)*k^2 := by linarith only [hV]
  have hf := retained_support_proper (c d) (K d) D S h1
  have hH := properHorizontalPolynomial_mem_horizontalSpace (activationCoefficients (K d)) D f hf
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  have hi : Integrable E μ := integrable_finsetSum _ fun r _ => ((sourceDerivativeInitialCoordinates_isPolyFn H hH r).pow 2).integrable
  have hmass : (∫v,E v ∂μ)≤ A*k^10 := by
    apply (derivative_coordinates_energy hd (γ:=γ) (by dsimp [γ,aspect]; positivity)
      (by dsimp [γ,aspect]; apply le_of_eq; ring) f hf (retained_support_cost _ _ _ _) hvar
      (activationCoefficients (K d)) (activationCoefficients_abs_le _)).trans
    change 256*(V+1:ℝ)^2*(4*V+1:ℝ)^2*(D+1:ℝ)^2*5^2 ≤ _
    calc
      _ ≤ 256*(C*k^2)^2*((4*C)*k^2)^2*(15*k)^2*5^2 := by gcongr
      _ = _ := by dsimp only [A]; ring
  have hE : μ {v | (d:ℝ)^2 < E v} ≤ ENNReal.ofReal (A*k^10/(d:ℝ)^2) := by
    apply ((hi.div_const ((d:ℝ)^2)).measure_le_integral
      (.of_forall fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
      (fun _ hx => (one_le_div (sq_pos_of_pos hd')).mpr (le_of_lt hx))).trans
    rw [integral_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hmass (sq_nonneg _))
  have hG := hgate (m d) γ (by dsimp [γ,aspect]; ring) hg.1 hg.2
  apply (measure_mono (t := {v | ¬G v} ∪ {v | (d:ℝ)^2 < E v}) ?_).trans
  · apply ((measure_union_le _ _).trans (add_le_add hG hE)).trans
    rw [←ENNReal.ofReal_add (by positivity) (by dsimp [A]; positivity)]
    apply ENNReal.ofReal_le_ofReal
    change 1/(4*(d:ℝ)^2)+A*k^10/(d:ℝ)^2 ≤ (1+A)*(k^10/d)
    have ha : 0≤ A := by dsimp [A]; positivity
    have hn := one_le_pow₀ hk' (n:=10)
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hd1 (mul_nonneg ha (pow_nonneg (by positivity : 0≤ k) 10)),
      one_le_mul_of_one_le_of_one_le hn hd1]
  intro v hbad
  by_cases hgV : G v
  · apply Or.inr
    change (d:ℝ)^2< E v
    apply lt_of_not_ge
    intro he
    apply hbad
    let N := T d
    have hcut : mpLongInverseCap 1280 d (N+1)-2+1=N := by
      change max (N+1) N-2+1=N
      have := hcap.2.1
      change 2≤ N at this
      omega
    have ht := htail (m d) (N+1) (offdiagGram v) γ hg.1 hg.2 hgV
    rw [hcut,Real.rpow_neg hd'.le,Real.rpow_ofNat] at ht
    rw [sourceDerivativeInitialRawResponse_eq_prefix,sourceDerivativeInitial_eq_offdiagLift,
      offdiagLift_matrix_polynomial_intertwine,derivativeInverseReceiver,←map_sub,←Matrix.sub_mulVec]
    apply (offdiagLift_mulVec_qfBound_of_mp_window v hg.1 hg.2 hgV _ _
      (inv_nonneg.mpr (pow_nonneg hd'.le 10)) hd'.le ht (by simpa only [E,dotProduct,pow_two] using he)).mono
    apply le_of_eq
    field_simp
  · exact Or.inl hgV

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `leading` -/

section

/-! # The explicit leading old-row receiver of the initial derivative

On the off-diagonal Gram window the exact inverse derivative splits into the
occupied-normal receiver, two leading boundary-rooted terms, and the
remaining old-row receiver. The first and last have polynomially small
energy on the actual horizontal source. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied CompressedLiftGram
  MPInverse MPInsertion MPInsertion.GaussianIBP InitialSourceDerivative

local notation "K" => polynomialDegree

noncomputable def leadingDerivativeReceiver {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) : Mat d :=
  -JacobiKernel.offdiagReceiver v (rscLeadSequence H v 0)

private theorem initial_normal_inverse_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
      (offdiagLift v ((offdiagGram v)⁻¹ *ᵥ signedNormalOccupiedSampleWeight (horizontalSource c d) v))
      (finiteForcingRadius d)) := by
  let C := 45*(polynomialSizeCutoff+1)+2
  let A := C^2*256*(7*C)^4*15^2*5^2
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  apply inverse_coordinate_probability ha _ 14 (by norm_num) A (by dsimp [A];positivity)
  · exact .of_forall fun d => by
      simpa only [pow_one,dotProduct,←pow_two] using
        integrable_signedNormalOccupied_energy_pow (m:=m d) (d:=d) (horizontalSource c d) 1
  filter_upwards [ha.aspect_range,hc,hv,polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with d hg hc hv hk hd
  let k : ℝ := K d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let f := retained (c d) (K d) D S
  let γ := aspect d (m d)
  have hk1 : 1≤ k := by dsimp [k];exact_mod_cast hk
  have hD : (D:ℝ)+1 ≤ 15*k := by dsimp [D,k];push_cast;linarith
  have hS := (localizedSizeCutoff_bounds polynomialWitness.cutoff_pos.le (K d)).2
  change (S:ℝ) ≤ polynomialSizeCutoff*k+1 at hS
  have hV : (V:ℝ)+1 ≤ C*k^2 := by
    have hd' : (D:ℝ)≤15*k := by linarith
    have hs' : (S:ℝ)≤(polynomialSizeCutoff+1)*k := by linarith
    dsimp only [V,C]
    push_cast
    nlinarith only [mul_le_mul hd' hs' (Nat.cast_nonneg _) (by positivity : 0≤15*k),one_le_pow₀ hk1 (n:=2)]
  have hW : 4*((V:ℝ)+1)+3 ≤ 7*C*k^2 := by linarith only [hV,Nat.cast_nonneg (α:=ℝ) V]
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hv
  have hM := normal_source_energy (m:=m d) (D:=D) (T:=0) hd (γ:=γ) (by linarith only [hg.1]) (by linarith only [hg.2])
    (by unfold γ aspect; apply le_of_eq;ring) f (retained_support_proper _ _ _ _ hc) (retained_support_cost _ _ _ _)
    hv (activationCoefficients (K d)) (activationCoefficients_abs_le _) none (by decide)
  simp only [normalSourceLinear_none,dotProduct,←pow_two,Nat.add_zero] at hM
  refine hM.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d))
  change (V+1:ℝ)^2*256*((4*(V+1)+3:ℕ):ℝ)^4*(D+1:ℝ)^2*5^2 ≤ A*k^14
  push_cast
  calc _ ≤ (C*k^2)^2*256*(7*C*k^2)^4*(15*k)^2*5^2 := by gcongr
    _ = _ := by dsimp [A];ring

/-- After subtracting the two explicit leading boundary roots, the inverse
derivative has a vanishing failure probability at twice the forcing radius. -/
theorem derivative_leading_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (derivativeInverseReceiver (horizontalSource c d) v - leadingDerivativeReceiver (horizontalSource c d) v)
      (2*finiteForcingRadius d)}) atTop (𝓝 0) := by
  let W := fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
    (offdiagGram v-(1+aspect d (m d)) • (1:Mat (m d))) (2*Real.sqrt (aspect d (m d))*(1001/1000:ℝ))
  have hw : GaussianSampleGood W := by
    have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul ((4:ℝ)⁻¹)
    have ht' : Tendsto (fun d : ℕ => ENNReal.ofReal (1/(4*(d:ℝ)^2))) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,
        one_div,mul_inv,mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht' (.of_forall fun _ => zero_le)
    filter_upwards [eventually_offdiagGram_window_failure_le,ha.aspect_range] with d h hg
    exact h _ _ (by unfold aspect;ring) hg.1 hg.2
  let H := fun d => horizontalSource c d
  let r := fun d => ((1/2000:ℝ)*finiteForcingRadius d)
  have hr : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      frobInner (rscRestField (H d) v) (rscRestField (H d) v) ≤ (r d)^2) := by
    simpa only [GaussianSampleGood,not_le,H,r] using rsc_rest_probability c hc hv (α:=1/2000) (by norm_num)
  apply ((hw.and (initial_normal_inverse_probability c ha hc hv)).and hr).mono
  filter_upwards [ha.aspect_range] with d hg v hh
  obtain ⟨⟨hW,hN⟩,hR⟩ := hh
  have hu := isUnit_det_of_mp_window hg.1 hg.2 hW
  have hR' := JacobiKernel.qfBound_offdiagReceiver v hg.1 hg.2 hW (rscRestField_offDiag (H d) v)
    (show 0≤ r d by dsimp [r,finiteForcingRadius];positivity) hR
  have he : derivativeInverseReceiver (H d) v - leadingDerivativeReceiver (H d) v =
      offdiagLift v ((offdiagGram v)⁻¹ *ᵥ signedNormalOccupiedSampleWeight (H d) v) -
        JacobiKernel.offdiagReceiver v (rscRestField (H d) v) := by
    unfold derivativeInverseReceiver leadingDerivativeReceiver
    rw [sourceDerivativeReceiver_eq _ _ hu]
    abel
  rw [he]
  simpa only [r,show ∀ a : ℝ, a+2000*((1/2000)*a)=2*a by intro a;ring] using hN.sub hR'

end EllipsoidFitting.Quantitative.polynomialWitness

end
