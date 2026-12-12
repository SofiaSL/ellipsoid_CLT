import proof.polynomial.vertical.projected.split
import proof.polynomial.vertical.measured_stem_pins
import proof.polynomial.vertical.propagated_constraints

/-!
# Tail

This module collects the following parts, each in its own section:

- `centered_receiver`: Inverse-image error associated with the centered double correction
- `deleted_receiver`: The true projected source up to its fresh deleted-row measurement
- `tail`: Geometric tail of the true Gram projection of the signed field
-/

/-! ## `centered_receiver` -/

section

/-! # Inverse-image error associated with the centered double correction -/

open Filter Topology Matrix Polynomial MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
set_option maxHeartbeats 900000
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative OriginalEstimatesProof CompressedLiftGram GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  DoubleHitMoments UsedBoundaryMoments DoubleHit ProperRecursion VerticalLongNormalOccupied
  HomogeneousSourceSlices HorizontalSpaceSupport VerticalLongFiniteCoefficients VerticalTailVariance FreshBoundaryCovariance
variable {d m : ℕ}

noncomputable def matrixCoordinateMap : PolyMat (Fin m × Fin d) d →ₗ[ℝ] (Fin d × Fin d → SamplePoly d m) where
  toFun X := fun ij => X ij.1 ij.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def correctionEnergy (H : FramedCombination) (T : ℕ) (v : Fin m → Fin d → ℝ) : ℝ :=
  let X := signedCenteredPolynomial H T
  let M := evalPolyMatrix (fun ij => v ij.1 ij.2) X
  2*(frobInner M M+∑r,(MvPolynomial.eval (fun ij => v ij.1 ij.2) (centeredCorrectionMap X r))^2)

theorem correction_energy_expected (H : FramedCombination) (T : ℕ) :
    let X := signedCenteredPolynomial (d:=d) (m:=m) H T
    (∫v,correctionEnergy H T v ∂gaussianSample d m)=2*(fieldEnergy (matrixCoordinateMap X)+fieldEnergy (centeredCorrectionMap X)) := by
  intro X₀
  let Z := hilbertEnergyPolynomial (matrixCoordinateMap X₀)
  let W := hilbertEnergyPolynomial (centeredCorrectionMap X₀)
  have he (v : Fin m → Fin d → ℝ) : correctionEnergy H T v=2*(MvPolynomial.eval (fun ij => v ij.1 ij.2) Z+MvPolynomial.eval (fun ij => v ij.1 ij.2) W) := by
    simp only [correctionEnergy,Z,W,hilbertEnergyPolynomial,map_sum,map_mul,Fintype.sum_prod_type,
      frobInner_eq_sum,pow_two,evalPolyMatrix_apply,matrixCoordinateMap,LinearMap.coe_mk,X₀]
    rfl
  simp_rw [he]
  rw [integral_const_mul,integral_add (integrable_eval Z) (integrable_eval W)]
  rfl

theorem correction_energy_window {γ : ℝ} (hg : 1/4≤γ) (hu : γ≤3/4) (H : FramedCombination) (T : ℕ)
    (v : Fin m → Fin d → ℝ) (hw : QFBound (offdiagGram v-(1+γ) • (1:Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ))) :
    (centeredCorrectionImage H v T).IsSymm ∧ frobInner (centeredCorrectionImage H v T)
      (centeredCorrectionImage H v T)≤40000*correctionEnergy H T v := by
  let X₀ := signedCenteredPolynomial (d:=d) (m:=m) H T
  let M := evalPolyMatrix (fun ij => v ij.1 ij.2) X₀
  let z := fun r => MvPolynomial.eval (fun ij => v ij.1 ij.2) (centeredCorrectionMap X₀ r)
  let U := offdiagLift v ((offdiagGram v)⁻¹ *ᵥ z)
  have hz (i : Fin d) : M i i=0 := by
    change MvPolynomial.eval _ (fourthFull i i _+secondFull i i _)=0
    simp [fourthFull,secondFull]
  have h1 : frobInner (constraintImage v M) (constraintImage v M) ≤ frobInner M M :=
    CompressedLiftGram.offdiagInverseProjection_frob_le v (MPInverse.isUnit_det_of_mp_window hg hu hw) _ (offdiagProjection_eq_self_of_diag_zero _ hz)
  have h2 := offdiagLift_mulVec_frob_le_of_mp_window v hg hu hw (offdiagGram v)⁻¹ z
  have hnorm := MPInverse.norm_inverse_le_of_mp_window hg hu hw
  have h2' : frobInner U U ≤ 40000*∑r,(z r)^2 := by
    apply h2.trans
    simp only [dotProduct,←pow_two]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hnorm 2] :
      4*‖(offdiagGram v)⁻¹‖^2≤40000) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  change (constraintImage v M-U).IsSymm ∧ frobInner (constraintImage v M-U) (constraintImage v M-U) ≤ 40000*(2*(frobInner M M+∑r,(z r)^2))
  constructor
  · exact (offdiagLift_isSymm _ _).sub (offdiagLift_isSymm _ _)
  · have hy := frob_scaled_sub_young 1 (constraintImage v M) U
    linarith only [hy,h1,h2',frobInner_self_nonneg M]

private theorem twice_sum_le_four {x y u : ℝ} (hx : x≤ u) (hy : y≤ u) : 2*(x+y)≤4*u := by linarith only [hx,hy]

theorem correction_energy_bound {D S T : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hg : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    let W := (V+T+2:ℝ)
    let R := 65536*(4*W+7)^6
    (∫v,correctionEnergy H T v ∂gaussianSample d m)≤
      4*(((T+1:ℝ)*(V+1:ℝ))^2*R*((2:ℝ)^145*W^14*(D+1:ℝ)^2*B^2/d)) := by
  intro H V W R
  have hW0 : 0≤ W := by dsimp only [W];positivity
  have hR : 1≤ R := by dsimp [R];have := one_le_pow₀ (by linarith only [hW0] : 1≤4*W+7) (n:=6);linarith
  let U := ((T+1:ℝ)*(V+1:ℝ))^2*R*((2:ℝ)^145*W^14*(D+1:ℝ)^2*B^2/d)
  let X₀ := signedCenteredPolynomial (d:=d) (m:=m) H T
  have he {β : Type} [Fintype β] (L : PolyMat (Fin m × Fin d) d →ₗ[ℝ] (β → SamplePoly d m))
      (hl : ∀n,1≤ n → n≤4*(V+T) → ∀Y : PolyMat (Fin m × Fin d) d,(∀i j,Y i j∈chaosSubmodule d n) →
        fieldEnergy (L (centeredFieldMap Y))≤ R*fieldEnergy (fun ij : Fin d × Fin d => centeredFieldMap Y ij.1 ij.2)) :
      fieldEnergy (L X₀)≤ U :=
    signed_centered_energy_transfer hd hm' hg hu hcal f hf hs hm b hb L R (zero_le_one.trans hR) hl
  have hflat : fieldEnergy (matrixCoordinateMap X₀)≤ U := by
    apply he
    intro n hn hv Y hY
    exact le_mul_of_one_le_left (fieldEnergy_nonneg _) hR
  have hcorr : fieldEnergy (centeredCorrectionMap X₀)≤ U := by
    apply he
    intro n hn hn' Y hY
    apply (correction_centered_energy hd hn Y hY).trans
    apply mul_le_mul_of_nonneg_right _ (fieldEnergy_nonneg _)
    have hnc : (n:ℝ)≤4*W := by dsimp only [W];exact_mod_cast (show n≤4*(V+T+2) by omega)
    dsimp only [R]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [hnc]) 6) (by norm_num)
  rw [correction_energy_expected]
  change 2*(fieldEnergy (matrixCoordinateMap X₀)+fieldEnergy (centeredCorrectionMap X₀))≤4*U
  exact twice_sum_le_four hflat hcorr

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
  RemainingScaffold.VerticalLong.SingleHitDefect MPInverse MPInsertion.GaussianIBP GaussianPolynomialEnergy
  GaussianMehler GaussianCreationMoment CompressedLiftGram DoubleHitMoments VerticalTailVariance
local notation "K" => polynomialDegree
local notation "Horizon" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

private theorem correction_constant (C k d : ℝ) :
    4*((2*k*(C*k^2))^2*(65536*((4*C+7)*k^2)^6)*((2:ℝ)^145*(C*k^2)^14*(15*k)^2*5^2/d))=
      (4*(2*C)^2*65536*(4*C+7)^6*(2:ℝ)^145*C^14*15^2*5^2)*k^48/d := by
  generalize 4*C+7 = a
  ring

/-- Both the centered-double projection and its combined mixed/occupied correction
are negligible at the full signed stem depth. -/
theorem centered_correction_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound (centeredCorrectionImage (horizontalSource c d) v (Horizon d))
      (finiteForcingRadius d)}) atTop (𝓝 0) := by
  let C := 45*(polynomialSizeCutoff+1)+10
  let A := 4*(2*C)^2*65536*(4*C+7)^6*(2:ℝ)^145*C^14*15^2*5^2
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  apply window_energy_probability ha _ (fun d => correctionEnergy (horizontalSource c d) (Horizon d))
    (fun d v => by dsimp only [correctionEnergy];exact mul_nonneg (by norm_num) (add_nonneg (frobInner_self_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))) 48 (by norm_num) A (by dsimp only [A];positivity)
  · exact .of_forall fun d => (IsPolyFn.smul (f:=fun v : Fin (m d) → Fin d → ℝ => _) (c:=2) (by
      apply IsPolyFn.add
      · simp only [frobInner_eq_sum]
        apply IsPolyFn.sum;intro i hi;apply IsPolyFn.sum;intro j hj
        exact IsPolyFn.mul ⟨_,fun _ => rfl⟩ ⟨_,fun _ => rfl⟩
      · apply IsPolyFn.sum;intro r hr;exact IsPolyFn.pow ⟨_,fun _ => rfl⟩ 2)).integrable
  · filter_upwards [PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),hc,hv,ha.aspect_range,
      polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d hcap h1 hvar hg hk hd
    let k : ℝ := K d
    let D := 12*K d+2
    let S := polynomialWitness.size d
    let N := Horizon d
    let V := 3*(D*S)+1
    let W := (V+N+2:ℝ)
    let R := 65536*(4*W+7)^6
    let γ := aspect d (m d)
    let f := retained (c d) (K d) D S
    have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
    have hk1 : 1≤ k := by dsimp only [k];exact_mod_cast hk
    have ⟨hD,hN,hV,hW,_,_⟩ := coordinate_witness_dimensions hk hcap.2.2
    change (D:ℝ)+1≤15*k at hD
    change (N:ℝ)+1≤2*k at hN
    change (V:ℝ)+1≤ C*k^2 at hV
    change W≤ C*k^2 at hW
    have hW' : 4*W+7≤(4*C+7)*k^2 := by nlinarith only [hW,one_le_pow₀ hk1 (n:=2)]
    have hW0 : 0≤ W := by dsimp [W];positivity
    have hR : 1≤ R := by dsimp [R];have := one_le_pow₀ (by linarith only [hW0] : 1≤4*W+7) (n:=6);linarith
    have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by dsimp [γ,aspect];ring
    have hγ : 0≤γ := by dsimp [γ,aspect];positivity
    have hγ' : γ≤1 := by linarith only [hg.2]
    have hm' : m d≤ d^2 := by
      have h : (m d:ℝ)/(d:ℝ)^2≤1 := by linarith only [hcal,hγ']
      exact_mod_cast (div_le_one (sq_pos_of_pos hd0)).mp h
    rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
    let U := ((N+1:ℝ)*(V+1:ℝ))^2*R*((2:ℝ)^145*W^14*(D+1:ℝ)^2*5^2/d)
    have hbound : (∫v,correctionEnergy (horizontalSource c d) N v ∂gaussianSample d (m d))≤4*U :=
      correction_energy_bound (D:=D) (T:=N) hd hm' hγ hγ' hcal.le f (retained_support_proper _ _ _ _ h1)
        (retained_support_cost _ _ _ _) hvar (activationCoefficients (K d)) (activationCoefficients_abs_le _)
    apply hbound.trans
    change 4*U≤ A*k^48/d
    have hNV : ((N+1:ℝ)*(V+1:ℝ))^2 ≤ ((2*k)*(C*k^2))^2 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul hN hV (by positivity) (by positivity)) 2
    have hRi : R ≤ 65536*((4*C+7)*k^2)^6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hW' 6) (by norm_num)
    have hterm : (2:ℝ)^145*W^14*(D+1:ℝ)^2*5^2/d ≤ (2:ℝ)^145*(C*k^2)^14*(15*k)^2*5^2/d :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW0 hW 14) (by positivity))
        (pow_le_pow_left₀ (by positivity) hD 2) (by positivity) (by positivity)) (by norm_num)) hd0.le
    let upper := 4*((2*k*(C*k^2))^2*(65536*((4*C+7)*k^2)^6)*((2:ℝ)^145*(C*k^2)^14*(15*k)^2*5^2/d))
    have hmajor : 4*U≤ upper := by
      have h1 : 0≤ R := zero_le_one.trans hR
      have h2 : 0≤((2*k)*(C*k^2))^2 := sq_nonneg _
      have h3 : 0≤(2:ℝ)^145*W^14*(D+1:ℝ)^2*5^2/d := by positivity
      have h4 : 0≤((2*k)*(C*k^2))^2*(65536*((4*C+7)*k^2)^6) := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hNV hRi h1 h2) hterm h3 h4) (by norm_num)
    exact hmajor.trans_eq (correction_constant C k d)
  · filter_upwards [ha.aspect_range] with d hg
    intro v hw
    exact correction_energy_window hg.1 hg.2 (horizontalSource c d) (Horizon d) v hw

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `deleted_receiver` -/

section

/-! # The true projected source up to its fresh deleted-row measurement -/

open Filter Topology Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
  RemainingScaffold.VerticalLong.SingleHitDefect MPInverse MPInsertion.GaussianIBP GaussianPolynomialEnergy
  GaussianMehler GaussianCreationMoment CompressedLiftGram DoubleHitMoments VerticalTailVariance
local notation "K" => polynomialDegree
local notation "Horizon" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

private theorem add_qf_probability {m : ℕ → ℕ}
    {X Y : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Mat d} {a b : ℕ → ℝ}
    (hX : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound (X d v) (a d)}) atTop (𝓝 0))
    (hY : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound (Y d v) (b d)}) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound (X d v+Y d v) (a d+b d)}) atTop (𝓝 0) := by
  apply failure_tendsto_zero_of_le_add hX hY
  exact .of_forall fun d => (measure_mono (t:={v | ¬QFBound (X d v) (a d)}∪{v | ¬QFBound (Y d v) (b d)})
    (fun v h => by by_cases hx : QFBound (X d v) (a d);exact Or.inr fun hy => h (hx.add hy);exact Or.inl hx)).trans (measure_union_le _ _)

/-- Up to 5K⁻⁴ with vanishing failure, the only remaining inverse image of
the signed created polynomial is the ordinary Gaussian measurement of the
exclusive source with the measured row deleted. -/
theorem created_image_deleted_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (constraintImage v (evalPolyMatrix (fun ij => v ij.1 ij.2) (signedCreatedPolynomial (horizontalSource c d) (Horizon d)))-
        coordinateInverse v (signedDeletedCoordinates (horizontalSource c d) (Horizon d))) (5*finiteForcingRadius d)}) atTop (𝓝 0) := by
  let P (d : ℕ) := signedCreatedPolynomial (d:=d) (m:=m d) (horizontalSource c d) (Horizon d)
  let X (d : ℕ) (v : Fin (m d) → Fin d → ℝ) := coordinateInverse v (mixedCoordinateMap (P d))
  let Y (d : ℕ) (v : Fin (m d) → Fin d → ℝ) := occupiedCreatedImage (horizontalSource c d) v (Horizon d)
  let Z (d : ℕ) (v : Fin (m d) → Fin d → ℝ) := offdiagLift v ((offdiagGram v)⁻¹ *ᵥ
    exclusiveHessianCoordinates (horizontalSource c d) (Horizon d) v)
  let U (d : ℕ) (v : Fin (m d) → Fin d → ℝ) := centeredCorrectionImage (horizontalSource c d) v (Horizon d)
  let a := finiteForcingRadius
  have hx : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound (X d v) (a d)}) atTop (𝓝 0) := by
    have hh := created_image_pure_probability c ha hc hv
    simp_rw [image_sub_pure] at hh
    exact hh
  have hy : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound (Y d v) (a d)}) atTop (𝓝 0) :=
    occupied_created_image_probability c ha hc hv
  have hz : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound (Z d v) (a d)}) atTop (𝓝 0) :=
    exclusive_hessian_probability c ha hc hv
  have hu : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound (U d v) (a d)}) atTop (𝓝 0) :=
    centered_correction_probability c ha hc hv
  have h := add_qf_probability (add_qf_probability (add_qf_probability hx hy) hz) (add_qf_probability hu hu)
  apply h.congr' (.mono hc ?_)
  intro d h1
  have hH : horizontalSource c d∈horizontalSpace :=
    properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper (c d) (K d) _ (polynomialWitness.size d) h1)
  have he := fun v : Fin (m d) → Fin d → ℝ => image_sub_signed_deleted (horizontalSource c d) hH v (Horizon d)
  simp_rw [he]
  have hxy (v : Fin (m d) → Fin d → ℝ) : coordinateInverse v (centeredCorrectionMap (P d))=X d v+Y d v := by
    rw [centeredCorrectionMap,LinearMap.add_apply,map_add]
    rfl
  change gaussianSample d (m d) {v | ¬QFBound ((X d v+Y d v+Z d v)+(U d v+U d v)) ((a d+a d+a d)+(a d+a d))} =
    gaussianSample d (m d) {v | ¬QFBound ((coordinateInverse v (centeredCorrectionMap (P d))+Z d v)+(2:ℝ) • U d v) (5*a d)}
  simp_rw [hxy,two_smul,show (a d+a d+a d)+(a d+a d)=5*a d by ring]

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `tail` -/

section

/-! # Geometric tail of the true Gram projection of the signed field -/

open Filter Topology MeasureTheory Matrix Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  VerticalLongNormalOccupied RemainingScaffold.VerticalLong.SingleHitDefect
  MPInsertion.GaussianIBP CompressedLiftGram MPInverse VerticalLongFiniteCoefficients

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- Depth needed to control the projected tail of the single-coordinate collision. -/
noncomputable def projectedSourceDepth (d : ℕ) : ℕ := ⌈16*Real.log (d:ℝ)⌉₊

private theorem decay_at_projected_depth {d L : ℕ} (hd : 0 < d)
    (hL : projectedSourceDepth d ≤ L) : (15/16:ℝ)^L ≤ (d:ℝ)⁻¹ := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hL' : 16*Real.log (d:ℝ) ≤ L := (Nat.le_ceil _).trans (Nat.cast_le.mpr hL)
  have hlog : Real.log (15/16:ℝ) ≤ -(1/16) := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<15/16)]
  rw [←Real.rpow_natCast,←Real.rpow_neg_one,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<15/16),
    Real.rpow_def_of_pos hd']
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg L (α:=ℝ)),hL']

theorem projected_source_tail {d m L N : ℕ} (hd : 0 < d) (hL : projectedSourceDepth d ≤ L) (hN : L ≤ N)
    (v : Fin m → Fin d → ℝ) (H : FramedCombination) (hG : IsUnit (offdiagGram v).det)
    (he : ∀ j ≤ N, frobInner (principalCreatedSource H v j) (principalCreatedSource H v j) ≤
      (d:ℝ)*((15/16:ℝ)^j)^2) :
    QFBound (constraintImage v (signedCreatedField H v N - signedCreatedField H v L))
      (16/Real.sqrt d) := by
  let X := fun j => principalCreatedSource H v j
  let q : ℝ := 15/16
  have hLN : L+1 ≤ N+1 := by omega
  have hp (j : ℕ) (hj : j∈Finset.Ico (L+1) (N+1)) :
      QFBound ((-1:ℝ)^j • constraintImage v (X j)) (Real.sqrt d*q^j) := by
    have hh := offdiagInverseProjection_frob_le v hG (X j)
      (offdiagProjection_eq_self_of_diag_zero _ (principalCreatedSource_diag H v j))
    have ha : QFBound (constraintImage v (X j)) (Real.sqrt d*q^j) := by
      apply QFBound_of_frobInner_self_le (offdiagLift_isSymm _ _) (by dsimp only [q]; positivity)
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      exact hh.trans (he j (by have := (Finset.mem_Ico.mp hj).2; omega))
    simpa only [abs_neg_one_pow,one_mul] using ha.smul ((-1:ℝ)^j)
  have hx : constraintImage v (signedCreatedField H v N-signedCreatedField H v L) =
      ∑j∈Finset.Ico (L+1) (N+1),(-1:ℝ)^j • constraintImage v (X j) := by
    simp only [signedCreatedField,←sum_principalCreatedSource_eq_jointCreated_finite_signed_stem,
      map_sub,map_sum,map_smul,Finset.sum_Ico_eq_sub _ hLN,X]
  rw [hx]
  apply (QFBound.sum _ hp).mono
  rw [←Finset.mul_sum,geom_sum_Ico' (by norm_num [q] : q≠1) hLN]
  have hge : 0≤ q^(N+1) := by dsimp only [q]; positivity
  have hq : q^(L+1) ≤ (d:ℝ)⁻¹ :=
    decay_at_projected_depth hd (hL.trans (Nat.le_add_right _ _))
  have hsum : (q^(L+1)-q^(N+1))/(1-q) ≤ 16*(d:ℝ)⁻¹ := by
    have hden : 1-q=(1/16:ℝ) := by norm_num [q]
    rw [hden,div_div_eq_mul_div,div_one]
    linarith only [hq,hge]
  apply (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)).trans_eq
  have hs := Real.sq_sqrt (Nat.cast_nonneg d (α:=ℝ))
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  field_simp [hd'.ne',(Real.sqrt_pos.mpr hd').ne']
  nlinarith only [hs]

/-- At either calibrated sample, truncation after 16 log d costs at most
16 / √d even after applying the true, sample-dependent Gram projection. -/
theorem projected_source_tail_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (constraintImage v (signedCreatedField (horizontalSource c d) v (T d) -
        signedCreatedField (horizontalSource c d) v (projectedSourceDepth d))) (16/Real.sqrt d)})
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (single_image_defect_depth_probability c ha hc hv) (.of_forall fun _ => zero_le)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  apply measure_mono
  intro v hbad h
  apply hbad
  have hlog := Real.log_nonneg (show (1:ℝ)≤ d by exact_mod_cast hd)
  apply projected_source_tail (by omega) le_rfl (Nat.ceil_mono (by nlinarith only [hlog])) v _
    h.1 h.2.2.2.2

end EllipsoidFitting.Quantitative.polynomialWitness

end
