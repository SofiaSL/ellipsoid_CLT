import proof.polynomial.vertical.projected.centered_source
import proof.polynomial.vertical.coordinate_receiver
import proof.vertical.long_single_ward
import proof.polynomial.vertical.projected.hessian_energy
import proof.polynomial.vertical.projected.row_deletion
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Split

This module collects the following parts, each in its own section:

- `receiver`: Removing the mixed contraction from the true inverse image
- `split`: Splitting the actual projected source at its measured row
-/

/-! ## `receiver` -/

section

/-! # Removing the mixed contraction from the true inverse image -/
open Filter Topology Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  VerticalLongNormalOccupied DoubleHitMoments SingleHitMoments ProperRecursion CompressedLiftGram

variable {d m : ℕ}

/-- The two pure contractions, creation–creation and annihilation–annihilation,
of the exact same measured polynomial. -/
noncomputable def pureCoordinates (K : PolyMat (Fin m × Fin d) d) (r : Fin m) : SamplePoly d m :=
  doubleCreationRow r K+((d:ℝ)⁻¹)^2 • sourceDoubleDerivativeRow r K

theorem constraint_row_eq_pure_add_mixed (K : PolyMat (Fin m × Fin d) d) (hz : ∀i,K i i=0) (r : Fin m) :
    sourceConstraintRow r K=pureCoordinates K r+mixedCoordinates K r := by
  simp only [sourceConstraintRow,pureCoordinates,doubleCreationRow,sourceDoubleDerivativeRow,
    mixedCoordinates,initialDerivativeCoordinatesPolynomial,LinearMap.coe_mk,AddHom.coe_mk,
    Fintype.sum_prod_type,Finset.smul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i=j
  · subst j
    simp [hz,gaussianCreation]
  · have hh := gaussianCreation_twice (r,i) (r,j) (by simpa using hij) (K i j)
    rw [hh]
    change _=(_+_)+_ • (gaussianCreation (r,i) _+gaussianCreation (r,j) _)
    unfold gaussianCreation
    rw [pderiv_comm (r,j) (r,i)]
    simp only [MvPolynomial.smul_eq_C_mul,map_pow]
    ring

theorem signed_created_diag (H : FramedCombination) (T : ℕ) (i : Fin d) :
    signedCreatedPolynomial (d:=d) (m:=m) H T i i=0 := by
  change oneCreatedFull i i _+oneCreatedFull i i _=0
  simp [oneCreatedFull]

noncomputable def pureCreatedImage (H : FramedCombination) (v : Fin m → Fin d → ℝ) (T : ℕ) : Mat d :=
  offdiagLift v ((offdiagGram v)⁻¹ *ᵥ fun r => MvPolynomial.eval (fun x => v x.1 x.2)
    (pureCoordinates (signedCreatedPolynomial H T) r))

theorem image_sub_pure (H : FramedCombination) (v : Fin m → Fin d → ℝ) (T : ℕ) :
    constraintImage v (evalPolyMatrix (fun x => v x.1 x.2) (signedCreatedPolynomial H T))-pureCreatedImage H v T=
      offdiagLift v ((offdiagGram v)⁻¹ *ᵥ fun r => MvPolynomial.eval (fun x => v x.1 x.2)
        (mixedCoordinates (signedCreatedPolynomial H T) r)) := by
  rw [constraintImage_apply,←universalConstraintPolynomial_eval]
  simp only [universalConstraintPolynomial_apply,constraint_row_eq_pure_add_mixed _ (signed_created_diag H T),map_add]
  unfold pureCreatedImage
  rw [←Pi.add_def,Matrix.mulVec_add,map_add,add_sub_cancel_left]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
  RemainingScaffold.VerticalLong.SingleHitDefect MPInverse MPInsertion.GaussianIBP GaussianPolynomialEnergy
  GaussianMehler GaussianCreationMoment CompressedLiftGram DoubleHitMoments VerticalTailVariance

local notation "K" => polynomialDegree
local notation "Horizon" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- Uniform bounds on both the horizontal support and the signed stem depth. -/
theorem coordinate_witness_dimensions {d N : ℕ} (hk : 1≤ K d) (hcap : N≤ K d) :
    let k : ℝ := K d
    let D := 12*K d+2
    let S := polynomialWitness.size d
    let V := 3*(D*S)+1
    let C := 45*(polynomialSizeCutoff+1)+10
    (D:ℝ)+1≤15*k ∧ (N:ℝ)+1≤2*k ∧ (V:ℝ)+1≤ C*k^2 ∧
      (V+N+2:ℝ)≤ C*k^2 ∧ 4*(V+N+2:ℝ)+5≤(4*C+5)*k^2 ∧ (V+N+4:ℝ)≤ C*k^2 := by
  intro k D S V C
  let W := (V+N+2:ℝ)
  have hk1 : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk1
  have hD : (D:ℝ)+1≤15*k := by dsimp [D,k];push_cast;linarith
  have hN : (N:ℝ)≤ k := by dsimp only [k];exact_mod_cast hcap
  have hS := (localizedSizeCutoff_bounds polynomialWitness.cutoff_pos.le (K d)).2
  change (S:ℝ)≤ polynomialSizeCutoff*k+1 at hS
  have hS' : (S:ℝ)≤(polynomialSizeCutoff+1)*k := by linarith
  have hW : W ≤ C*k^2 := by
    dsimp only [W,V,C];push_cast
    nlinarith only [mul_le_mul (by linarith : (D:ℝ)≤15*k) hS' (Nat.cast_nonneg _) (by positivity),hk1,hN,
      one_le_pow₀ hk1 (n:=2),mul_nonneg (sub_nonneg.mpr hk1) hk0.le]
  have hW0 : 0≤ W := by dsimp [W]; positivity
  have hVc : (V:ℝ)+1≤ C*k^2 := by dsimp only [W] at hW;linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hNc : (N:ℝ)+1≤2*k := by linarith
  have hW' : 4*W+5 ≤ (4*C+5)*k^2 := by nlinarith only [hW,one_le_pow₀ hk1 (n:=2)]
  refine ⟨hD,hNc,hVc,hW,hW',?_⟩
  dsimp only [V,C];push_cast
  nlinarith only [mul_le_mul (by linarith : (D:ℝ)≤15*k) hS' (Nat.cast_nonneg _) (by positivity),hk1,hN,
    one_le_pow₀ hk1 (n:=2),mul_nonneg (sub_nonneg.mpr hk1) hk0.le]

/-- Removing every mixed contraction in the signed projected source costs
radius K⁻⁴ with vanishing failure at the original stem horizon. -/
theorem created_image_pure_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (constraintImage v (evalPolyMatrix (fun x => v x.1 x.2) (signedCreatedPolynomial (horizontalSource c d) (Horizon d)))-
        pureCreatedImage (horizontalSource c d) v (Horizon d)) (finiteForcingRadius d)}) atTop (𝓝 0) := by
  let C := 45*(polynomialSizeCutoff+1)+10
  let A := (2*C)^2*256*(4*C+5)^2*(2:ℝ)^146*C^15*15^2*5^2
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  let z (d : ℕ) (v : Fin (m d) → Fin d → ℝ) (r : Fin (m d)) := MvPolynomial.eval (fun x => v x.1 x.2)
    (mixedCoordinates (signedCreatedPolynomial (horizontalSource c d) (Horizon d)) r)
  simp_rw [image_sub_pure]
  apply inverse_coordinate_probability ha z 42 (by norm_num) A (by dsimp only [A];positivity)
  · exact .of_forall fun d => integrable_finsetSum _ (fun r _ => (IsPolyFn.pow (show IsPolyFn (fun v => z d v r) from ⟨_,fun _ => rfl⟩) 2).integrable)
  filter_upwards [PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),hc,hv,ha.aspect_range,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d hcap h1 hvar hg hk hd
  let k : ℝ := K d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let N := Horizon d
  let W := (V+N+2:ℝ)
  let γ := aspect d (m d)
  let f := retained (c d) (K d) D S
  have hk1 : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have ⟨hD,hNc,hVc,hW,hW',_⟩ := coordinate_witness_dimensions hk hcap.2.2
  change (D:ℝ)+1≤15*k at hD
  change (N:ℝ)+1≤2*k at hNc
  change (V:ℝ)+1≤ C*k^2 at hVc
  change W≤ C*k^2 at hW
  change 4*W+5≤(4*C+5)*k^2 at hW'
  have hcal : 2*((m d:ℝ)/(d:ℝ)^2)=γ := by unfold γ aspect;ring
  have hm' : m d≤ d^2 := by
    have h : (m d:ℝ)/(d:ℝ)^2≤1 := by linarith only [hcal,hg.2]
    exact_mod_cast (div_le_one (sq_pos_of_pos hd0)).mp h
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  have hM := mixed_signed_energy (T:=N) (D:=D) hd hm' (show 0≤γ by dsimp [γ,aspect];positivity)
    (show γ≤1 by linarith only [hg.2]) (show (m d:ℝ)/(d:ℝ)^2≤γ/2 by linarith only [hcal])
    f (retained_support_proper _ _ _ _ h1) (retained_support_cost _ _ _ _) hvar (activationCoefficients (K d)) (activationCoefficients_abs_le _)
  let P := mixedCoordinates (signedCreatedPolynomial (d:=d) (m:=m d) (horizontalSource c d) N)
  have hE : (∫v,∑r,(z d v r)^2 ∂gaussianSample d (m d)) = fieldEnergy P := by
    change _=∫v : Fin (m d) → Fin d → ℝ,MvPolynomial.eval (fun rc => v rc.1 rc.2) (hilbertEnergyPolynomial P) ∂gaussianSample d (m d)
    simp only [hilbertEnergyPolynomial,map_sum,map_pow,z,P,N]
  rw [hE]
  apply hM.trans
  change ((N+1:ℝ)*(V+1:ℝ))^2*(256*(4*W+5)^2/d)*((2:ℝ)^146*W^15*(D+1:ℝ)^2*5^2) ≤ _
  have hw0 : 0≤ W := by dsimp [W];positivity
  calc
    _ ≤ ((2*k)*(C*k^2))^2*(256*((4*C+5)*k^2)^2/d)*((2:ℝ)^146*(C*k^2)^15*(15*k)^2*5^2) := by gcongr
    _ = _ := by change _=A*k^42/d;dsimp only [A];ring

/-- The pure second derivative of the exclusive source contributes a
vanishing true inverse response at radius K⁻⁴. -/
theorem exclusive_hessian_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (offdiagLift v ((offdiagGram v)⁻¹ *ᵥ exclusiveHessianCoordinates (horizontalSource c d) (Horizon d) v))
      (finiteForcingRadius d)}) atTop (𝓝 0) := by
  let C := 45*(polynomialSizeCutoff+1)+10
  let A := 64*2^2*15^2*5^2*C^2
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  apply inverse_coordinate_probability ha (fun d => exclusiveHessianCoordinates (horizontalSource c d) (Horizon d)) 8 (by norm_num) A (by dsimp only [A];positivity)
  · exact .of_forall fun d => integrable_finsetSum _ (fun r _ => (IsPolyFn.pow (show IsPolyFn (fun v : Fin (m d) → Fin d → ℝ =>
      exclusiveHessianCoordinates (horizontalSource c d) (Horizon d) v r) from ⟨_,fun _ => rfl⟩) 2).integrable)
  filter_upwards [PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),hc,hv,ha.aspect_range,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d hcap h1 hvar hg hk hd
  let k : ℝ := K d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let N := Horizon d
  let V := 3*(D*S)+1
  let W := (V+N+4:ℝ)
  let γ := aspect d (m d)
  let f := retained (c d) (K d) D S
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have ⟨hD,hNc,_,_,_,hW⟩ := coordinate_witness_dimensions hk hcap.2.2
  change (D:ℝ)+1≤15*k at hD
  change (N:ℝ)+1≤2*k at hNc
  change W≤ C*k^2 at hW
  have hcal : 2*((m d:ℝ)/(d:ℝ)^2)=γ := by unfold γ aspect;ring
  have hm' : m d≤ d^2 := by
    have h : (m d:ℝ)/(d:ℝ)^2≤1 := by linarith only [hcal,hg.2]
    exact_mod_cast (div_le_one (sq_pos_of_pos hd0)).mp h
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  have hcE : (∫v,∑r : Fin (m d),(exclusiveHessianCoordinates (horizontalSource c d) N v r)^2 ∂gaussianSample d (m d))≤
      64*(N+1:ℝ)^2*(D+1:ℝ)^2*5^2*W^2/d := by
    have hγ : 0≤γ := by dsimp [γ,aspect];positivity
    have hu : γ≤1 := by linarith only [hg.2]
    have hmcal : (m d:ℝ)/(d:ℝ)^2≤γ/2 := by linarith only [hcal]
    have hmass : orderedMass γ f≤1 := hvar
    rw [show horizontalSource c d=properHorizontalPolynomial (activationCoefficients (K d)) D f from rfl]
    generalize hmn : m d = M at hm' hmcal ⊢
    cases M with
    | zero => simp only [Finset.univ_eq_empty,Finset.sum_empty,integral_zero];positivity
    | succ n =>
      simpa only [W,V,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using exclusive_hessian_energy (D:=D) (T:=N) hd hm' hγ hu hmcal
        f (retained_support_proper _ _ _ _ h1) (retained_support_cost _ _ _ _) hmass (activationCoefficients (K d)) (activationCoefficients_abs_le _)
  apply hcE.trans
  have hw0 : 0≤ W := by dsimp [W];positivity
  calc
    _ ≤ 64*(2*k)^2*(15*k)^2*5^2*(C*k^2)^2/d := by gcongr
    _ = _ := by change _=A*k^8/d;dsimp only [A];ring

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `split` -/

section

/-! # Splitting the actual projected source at its measured row -/
open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  DoubleHitMoments UsedBoundaryMoments DoubleHit ProperRecursion VerticalLongNormalOccupied
  HomogeneousSourceSlices HorizontalSpaceSupport VerticalLongFiniteCoefficients VerticalTailVariance FreshBoundaryCovariance
  OriginalEstimatesProof CompressedLiftGram
variable {d m : ℕ}

theorem exclusive_source_polynomial (τ : FramedShape) (hr : τ.DegreeFourRows) (hc : τ.RegularColumns) :
    jointCreatedOperator (τ.toShape.matrixPolynomial d m)=exclusiveSource τ+(2:ℝ) • centeredFieldMap (τ.toShape.matrixPolynomial d m) := by
  apply Matrix.ext
  intro a b
  apply MvPolynomial.funext
  intro x
  let v (r : Fin m) (i : Fin d) := x (r,i)
  have he := congrFun (congrFun (exclusive_source_eval τ hr hc v) a) b
  have he' : MvPolynomial.eval x (jointCreatedOperator (τ.toShape.matrixPolynomial d m) a b) =
      MvPolynomial.eval x (exclusiveSource τ a b)+(2:ℝ)*nativeCenteredSource τ v a b := by
    simpa only [v,Matrix.add_apply,two_smul,evalPolyMatrix_apply,two_mul] using he
  rw [he']
  simp only [Matrix.add_apply,Matrix.smul_apply,map_add,MvPolynomial.smul_eval]
  congr 2
  unfold nativeCenteredSource
  rw [freshDoubleCollision_sub_leading_eq_fourth_add_second]
  change _ = MvPolynomial.eval x ((fourthFieldPolynomial (τ.toShape.matrixPolynomial d m) a b)+
    secondFieldPolynomial (τ.toShape.matrixPolynomial d m) a b)
  rw [map_add]
  exact (congrArg₂ (·+·) (fourthFieldPolynomial_source_eval τ hr hc v a b) (secondFieldPolynomial_source_eval τ hr hc v a b)).symm

theorem signed_created_eq_exclusive_add_centered (H : FramedCombination) (hH : H∈horizontalSpace) (T : ℕ) :
    signedCreatedPolynomial (d:=d) (m:=m) H T=signedExclusivePolynomial H T+(2:ℝ) • signedCenteredPolynomial H T := by
  let U := -finiteSignedActualStemPolynomial (d:=d) (m:=m) H T
  have hG := horizontalSpace_support hH
  have hh (j : ℕ) : jointCreatedOperator (stemSourcePolynomial (d:=d) (m:=m) H j) =
      exclusiveStemPolynomial H j+(2:ℝ) • centeredFieldMap (stemSourcePolynomial H j) := by
    simp only [stemSourcePolynomial,exclusiveStemPolynomial,map_sum,map_smul,Finset.smul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro τ hτ
    rw [exclusive_source_polynomial _ (FramedShape.stem_degreeFourRows _ (InitialWrapHermite.degreeFourRows_of_horizontalShape (hG τ hτ)))
      (FramedShape.stem_regularColumns _ (InitialRootedWick.horizontal_source_regularColumns (hG τ hτ)))]
    simp only [smul_add,smul_smul,mul_comm (H τ) (2:ℝ)]
  unfold signedCreatedPolynomial signedExclusivePolynomial signedCenteredPolynomial finiteSignedActualStemPolynomial
  rw [←Fin.sum_univ_eq_sum_range]
  simp only [map_neg,map_sum,map_smul,hh,smul_add,Finset.sum_add_distrib,neg_add_rev,
    neg_smul,Finset.sum_neg_distrib,smul_neg,Finset.smul_sum,smul_smul]
  rw [add_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]


theorem signed_exclusive_diag (H : FramedCombination) (hH : H∈horizontalSpace) (T : ℕ) (i : Fin d) :
    signedExclusivePolynomial (d:=d) (m:=m) H T i i=0 := by
  have he := congrFun (congrFun (signed_created_eq_exclusive_add_centered (d:=d) (m:=m) H hH T) i) i
  have hz : signedCenteredPolynomial (d:=d) (m:=m) H T i i=0 := by
    change fourthFull i i _+secondFull i i _=0
    simp [fourthFull,secondFull]
  simpa only [signed_created_diag,Matrix.add_apply,Matrix.smul_apply,hz,smul_zero,add_zero] using he.symm

noncomputable def coordinateInverse (v : Fin m → Fin d → ℝ) :
    (Fin m → SamplePoly d m) →ₗ[ℝ] Mat d where
  toFun P := offdiagLift v ((offdiagGram v)⁻¹ *ᵥ fun r => MvPolynomial.eval (fun x => v x.1 x.2) (P r))
  map_add' P Q := by simp only [Pi.add_apply,map_add,←Pi.add_def,Matrix.mulVec_add,map_add]
  map_smul' c P := by
    simp only [Pi.smul_apply,MvPolynomial.smul_eval,RingHom.id_apply]
    change offdiagLift v ((offdiagGram v)⁻¹ *ᵥ (c • (fun r => MvPolynomial.eval (fun x : Fin m × Fin d => v x.1 x.2) (P r))))=_
    rw [Matrix.mulVec_smul,map_smul]

noncomputable def signedDeletedCoordinates (H : FramedCombination) (T : ℕ) (r : Fin m) : SamplePoly d m :=
  ∑j : Fin (T+1),(-(-1:ℝ)^j.val) • ∑τ∈H.support,H τ • sourceConstraintRow r (deletedExclusiveSource (FramedShape.stem j.val τ) r)

theorem exclusive_creation_sub_occupied_signed (H : FramedCombination) (hH : H∈horizontalSpace) (T : ℕ) (r : Fin m) :
    doubleCreationRow r (signedExclusivePolynomial (d:=d) H T)-occupiedCreationMap (signedExclusivePolynomial H T) r=
      signedDeletedCoordinates H T r := by
  have hG := horizontalSpace_support hH
  change doubleCreationRow r _-doubleCreationRow r (createdOccupiedRowMask r _)=_
  simp only [signedExclusivePolynomial,exclusiveStemPolynomial,signedDeletedCoordinates,map_sum,map_smul]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [←smul_sub,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [←smul_sub]
  exact congrArg (H τ • ·) (exclusive_creation_sub_occupied _ (FramedShape.stem_degreeFourRows _
    (InitialWrapHermite.degreeFourRows_of_horizontalShape (hG τ hτ))) r)

noncomputable def centeredCorrectionImage (H : FramedCombination) (v : Fin m → Fin d → ℝ) (T : ℕ) : Mat d :=
  constraintImage v (evalPolyMatrix (fun x => v x.1 x.2) (signedCenteredPolynomial H T))-
    coordinateInverse v (centeredCorrectionMap (signedCenteredPolynomial H T))

/-- The exact same-sample inverse splits into the row-deleted measurement,
the two thin contractions of the joint field, the exclusive Hessian, and the
centered-double correction. -/
theorem image_sub_signed_deleted (H : FramedCombination) (hH : H∈horizontalSpace) (v : Fin m → Fin d → ℝ) (T : ℕ) :
    constraintImage v (evalPolyMatrix (fun x => v x.1 x.2) (signedCreatedPolynomial H T))-
      coordinateInverse v (signedDeletedCoordinates H T) =
    coordinateInverse v (centeredCorrectionMap (signedCreatedPolynomial H T))+
      offdiagLift v ((offdiagGram v)⁻¹ *ᵥ exclusiveHessianCoordinates H T v)+(2:ℝ) • centeredCorrectionImage H v T := by
  let X₀ := signedExclusivePolynomial (d:=d) (m:=m) H T
  let D₀ := signedCenteredPolynomial (d:=d) (m:=m) H T
  let Z : Fin m → SamplePoly d m := fun r => ((d:ℝ)⁻¹)^2 • sourceDoubleDerivativeRow r X₀
  have hmeasure : constraintImage v (evalPolyMatrix (fun x => v x.1 x.2) X₀)=
      coordinateInverse v (signedDeletedCoordinates H T+centeredCorrectionMap X₀+Z) := by
    rw [constraintImage_apply,←universalConstraintPolynomial_eval]
    apply congrArg (fun z => offdiagLift v ((offdiagGram v)⁻¹ *ᵥ z))
    funext r
    apply congrArg (MvPolynomial.eval (fun x : Fin m × Fin d => v x.1 x.2))
    rw [universalConstraintPolynomial_apply,constraint_row_eq_pure_add_mixed _ (signed_exclusive_diag H hH T)]
    have h := exclusive_creation_sub_occupied_signed (d:=d) H hH T r
    change doubleCreationRow r X₀-occupiedCreation X₀ r=_ at h
    simp only [Pi.add_apply]
    rw [←h]
    change (doubleCreationRow r X₀+Z r)+mixedCoordinates X₀ r =
      ((doubleCreationRow r X₀-occupiedCreation X₀ r)+(mixedCoordinates X₀ r+occupiedCreation X₀ r))+Z r
    abel
  rw [signed_created_eq_exclusive_add_centered H hH T]
  change constraintImage v (evalPolyMatrix (fun x => v x.1 x.2) (X₀+(2:ℝ) • D₀))-_=
    coordinateInverse v (centeredCorrectionMap (X₀+(2:ℝ) • D₀))+coordinateInverse v Z+
    (2:ℝ) • (constraintImage v (evalPolyMatrix (fun x => v x.1 x.2) D₀)-coordinateInverse v (centeredCorrectionMap D₀))
  rw [map_add,map_smul,map_add,map_smul,hmeasure]
  simp only [map_add,map_smul]
  module

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
