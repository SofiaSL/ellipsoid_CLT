import proof.vertical.long_double_decomposition
import proof.vertical.long_single_defect_moment
import graph.vertical.finite.forcing
import graph.vertical.initial.derivative.terminal

/-!
# Long single image probability

This module collects the following parts, each in its own section:

- `long_single_created_geometric`
- `long_single_defect_transfer`
- `long_single_image`
- `long_single_image_probability`
-/

/-! ## `long_single_created_geometric` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  SingleHitMoments DoubleHitMoments UsedBoundaryMoments VerticalLongNormalOccupied HomogeneousSourceSlices
  DoubleHit HorizontalSpaceSupport HorizontalMPEvolution MPForcedRecurrence
  VerticalLongFiniteCoefficients CompressedLiftGram
variable {d m Dv T : ℕ}

private theorem fixedWord32_small_mono {D R : ℕ} (hDR : D ≤ R)
    (hsmall : (2*(fixedWordCoreBase (32*R) : ℝ))/d ≤ 1/2) :
    (2*(fixedWordCoreBase (32*D) : ℝ))/d ≤ 1/2 := by
  have hm := fixedWordCoreBase_mono (Nat.mul_le_mul_left 32 hDR)
  have hc : (2 : ℝ)*(fixedWordCoreBase (32*D) : ℝ) ≤
      2*(fixedWordCoreBase (32*R) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hm
  exact (div_le_div_of_nonneg_right hc (Nat.cast_nonneg d)).trans hsmall

private theorem integral_source_frob16_depth_le (hd : 0 < d)
    (H : FramedCombination)
    (hgrammar : ∀τ ∈ H.support, ProperHorizontalShape τ)
    (hsymm : ∀v : Fin m → Fin d → ℝ, (evaluateFramed v H).IsSymm)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (j : ℕ) (hj : j ≤ T) :
    (∫v : Fin m → Fin d → ℝ,
      frobInner (evaluateFramed v (sourceMap H (FreshBoundaryCovariance.boundarySourceDepth j)))
        (evaluateFramed v (sourceMap H (FreshBoundaryCovariance.boundarySourceDepth j)))^16
        ∂gaussianSample d m) ≤
      (d : ℝ)^17*(4*(A*4^Dv)*(7/8 : ℝ)^j)^32 := by
  cases j with
  | zero =>
    simpa only [FreshBoundaryCovariance.boundarySourceDepth,pow_zero,mul_one] using
      integral_sourceMap_frob16_of_support_le hd H hgrammar hsymm hsize hA hL1 hγ hγ1
        hcal hsmall none (by simp)
  | succ r =>
    have hs := integral_actualStem_frob16_geometric_le hd H hgrammar hsize hA hL1 hγ hγ1
      hcal r (fixedWord32_small_mono (by omega : Dv+r+1 ≤ Dv+T+2) hsmall)
    apply hs.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (d:ℝ)^17)
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ (7/8:ℝ)^(r+1))
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right hA (one_le_pow₀ (by norm_num))) (by norm_num)

private theorem singleHitMomentNumerator_nonneg (D : ℕ) : 0 ≤ singleHitMomentNumerator D := by
  unfold singleHitMomentNumerator freshRowMomentConstant columnOccupancyMomentConstant
  positivity

private theorem singleHitMomentNumerator_mono {D E : ℕ} (h : D ≤ E) :
    singleHitMomentNumerator D ≤ singleHitMomentNumerator E := by
  have h' : (D:ℝ) ≤ E := Nat.cast_le.mpr h
  unfold singleHitMomentNumerator freshRowMomentConstant columnOccupancyMomentConstant
  gcongr

/-- The geometric source coefficient has fixed polynomial metadata growth. -/
theorem jointCreated_geometric_coefficient_le (Dv T : ℕ) :
    (Dv+1 : ℝ)*8*(singleHitMomentNumerator (4*(Dv+T))+1) ≤
      (2 : ℝ)^145*(Dv+T+2 : ℝ)^15 := by
  let D := 4*(Dv+T)
  let W : ℝ := Dv+T+2
  have hc : 1 ≤ columnOccupancyMomentConstant D := by
    unfold columnOccupancyMomentConstant
    have h : 1 ≤ 512*(D+1 : ℝ)^2+1 := by nlinarith [sq_nonneg (D+1 : ℝ)]
    nlinarith [sq_nonneg (512*(D+1 : ℝ)^2)]
  have hcn : 0 ≤ columnOccupancyMomentConstant D := by linarith
  have hsd : singleHitMomentNumerator D ≤ doubleHitMomentNumerator D := by
    unfold singleHitMomentNumerator doubleHitMomentNumerator
    apply mul_le_mul_of_nonneg_left _ (by unfold freshRowMomentConstant; positivity)
    nlinarith
  have hW : 1 ≤ W := by dsimp [W]; linarith [Nat.cast_nonneg Dv (α:=ℝ),Nat.cast_nonneg T (α:=ℝ)]
  have hD : (D+4 : ℝ) ≤ 4*W := by
    dsimp [D,W]
    push_cast
    linarith
  have hmd : 4*(singleHitMomentNumerator D+1) ≤ 4*(doubleHitMomentNumerator D+1) := by
    linarith
  have hNum : 4*(singleHitMomentNumerator D+1) ≤ (2:ℝ)^144*W^14 :=
    hmd.trans (doubleHit_source_constant_le hW hD)
  have hDv : (Dv+1:ℝ) ≤ W := by dsimp [W]; linarith [Nat.cast_nonneg T (α:=ℝ)]
  have hsN : 0 ≤ singleHitMomentNumerator D := singleHitMomentNumerator_nonneg D
  calc
    _ = (Dv+1:ℝ)*2*(4*(singleHitMomentNumerator D+1)) := by dsimp [D]; ring
    _ ≤ W*2*((2:ℝ)^144*W^14) := by
      gcongr
    _ = _ := by dsimp [W]; ring

/-- A centered principal source has only one explicit dimension factor in its
32nd Frobenius moment and retains all geometric decay of the actual stem. -/
theorem integral_jointCreated_stem_squareSlice_geometric_le
    (hd : 0 < d) (hm : (m : ℝ) ≤ (d : ℝ)^2)
    (H : FramedCombination) (hgrammar : ∀τ∈H.support, ProperHorizontalShape τ)
    (hsymm : ∀(n : ℕ) (v : Fin m → Fin d → ℝ), (evaluateFramed v (framedSquareSlice H n)).IsSymm)
    (hsize : ∀τ∈H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4) (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (n j : ℕ) (hn : n ≤ Dv) (hj : j ≤ T) :
    (∫v : Fin m → Fin d → ℝ,
      frobInner
        (evalPolyMatrix (fun rc=>v rc.1 rc.2)
          (jointCreatedOperator (stemSourcePolynomial (framedSquareSlice H n) j)))
        (evalPolyMatrix (fun rc=>v rc.1 rc.2)
          (jointCreatedOperator (stemSourcePolynomial (framedSquareSlice H n) j)))^16
          ∂gaussianSample d m) ≤
      (d : ℝ)*(8*(singleHitMomentNumerator (4*(Dv+T))+1)*(A*4^Dv)*(7/8 : ℝ)^j)^32 := by
  by_cases hn0 : n=0
  · subst n
    rw [framedSquareSlice_zero_of_horizontal_support H hgrammar]
    simp only [stemSourcePolynomial,Finsupp.support_zero,Finset.sum_empty,map_zero,
      frobInner_eq_sum,Matrix.zero_apply,mul_zero,Finset.sum_const_zero,
      zero_pow (by decide : 16≠0),integral_zero]
    positivity
  let G := framedSquareSlice H n
  let depth := FreshBoundaryCovariance.boundarySourceDepth j
  let D := 4*(n+j)
  let K := stemSourcePolynomial (d:=d) (m:=m) G j
  let Num := singleHitMomentNumerator (4*(Dv+T))
  let B : ℝ := 4*(A*4^Dv)*(7/8 : ℝ)^j
  have hcost : sourceDepthCost depth=j := by cases j <;> rfl
  have hK : ∀a b, K a b∈chaosSubmodule d D := by
    intro a b
    dsimp [K]
    rw [stemSourcePolynomial_eq_sourceMap]
    have hh := sourceMap_squareSlice_chaos (d:=d) (m:=m) H hgrammar n depth a b
    rw [hcost] at hh
    exact hh
  have hmoment := jointCreatedOperator_moment_sixteen_le hd D (by dsimp [D]; omega) K hK
  have hNum : 0 ≤ Num := singleHitMomentNumerator_nonneg _
  have hsingle : 0 ≤ singleHitMomentNumerator D := singleHitMomentNumerator_nonneg _
  have hdR : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hN : singleHitMomentNumerator D ≤ Num :=
    singleHitMomentNumerator_mono (by dsimp [D]; omega)
  have hcoef : 4*(m : ℝ)*(d : ℝ)*singleHitMomentNumerator D/(d : ℝ)^4 ≤
      (2*(Num+1))^2/(d : ℝ) := by
    calc
      _ ≤ 4*(d : ℝ)^2*(d : ℝ)*Num/(d : ℝ)^4 := by gcongr
      _ = 4*Num/(d : ℝ) := by field_simp
      _ ≤ _ := by gcongr; nlinarith only [sq_nonneg (Num + 1/2)]
  have hE : 0 ≤ expectation d m (hilbertEnergyPolynomial (fun ij : Fin d×Fin d => K ij.1 ij.2)^16) := by
    apply expectation_nonneg
    intro v
    simp only [map_pow,hilbertEnergyPolynomial,map_sum]
    positivity
  have hmom := hmoment.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hcoef 16) hE)
  have hG : ∀τ∈G.support,ProperHorizontalShape τ :=
    fun τ hτ => hgrammar τ (framedSquareSlice_support_subset H n hτ)
  have hsource := integral_source_frob16_depth_le hd G hG (hsymm n)
    (fun τ hτ => hsize τ (framedSquareSlice_support_subset H n hτ)) hA
    ((framedSquareSlice_l1_le H n).trans hL1) hγ hγ1 hcal hsmall j hj
  have hs : expectation d m (hilbertEnergyPolynomial (fun ij : Fin d×Fin d => K ij.1 ij.2)^16) ≤
      (d : ℝ)^17*B^32 := by
    simpa only [K,stemSourcePolynomial_eq_sourceMap,expectation,LinearMap.coe_mk,AddHom.coe_mk,
      hilbertEnergyPolynomial,map_pow,map_sum,map_mul,Fintype.sum_prod_type,
      framedPolynomial_eval,frobInner_eq_sum,pow_two,depth,B] using hsource
  have hh := hmom.trans (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ ((2*(Num+1))^2/(d:ℝ))^16))
  have he : ((2*(Num+1))^2/(d:ℝ))^16*((d:ℝ)^17*B^32)=
      (d:ℝ)*(8*(Num+1)*(A*4^Dv)*(7/8:ℝ)^j)^32 := by
    dsimp [B]
    field_simp
    <;> ring
  rw [he] at hh
  simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,hilbertEnergyPolynomial,
    map_pow,map_sum,map_mul,Fintype.sum_prod_type,frobInner_eq_sum,pow_two,
    evalPolyMatrix_apply,Num,K,G] using hh

noncomputable def principalCreatedStemSourceLinear (v : Fin m → Fin d → ℝ) (j : ℕ) :
    FramedCombination →ₗ[ℝ] Mat d :=
  (evalPolyMatrix (fun rc=>v rc.1 rc.2)).toLinearMap.comp
    (jointCreatedOperator.comp (Finsupp.linearCombination ℝ (fun τ : FramedShape =>
      (FramedShape.stem j τ).toShape.matrixPolynomial d m)))

theorem principalCreatedStemSourceLinear_apply (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    principalCreatedStemSourceLinear v j H =
      evalPolyMatrix (fun rc=>v rc.1 rc.2) (jointCreatedOperator (stemSourcePolynomial H j)) := rfl

/-- The whole signed actual source retains geometric depth decay after centering
the two principal single-hit branches. Only the finite number of source degrees
appears in the coefficient; there is no dimension-dependent output loss. -/
theorem integral_jointCreated_stem_geometric_le
    (hd : 0 < d) (hm : (m : ℝ) ≤ (d : ℝ)^2)
    (H : FramedCombination) (hgrammar : ∀τ∈H.support, ProperHorizontalShape τ)
    (hsymm : ∀(n : ℕ) (v : Fin m → Fin d → ℝ), (evaluateFramed v (framedSquareSlice H n)).IsSymm)
    (hsize : ∀τ∈H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4) (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (j : ℕ) (hj : j ≤ T) :
    (∫v : Fin m → Fin d → ℝ,
      frobInner
        (evalPolyMatrix (fun rc=>v rc.1 rc.2)
          (jointCreatedOperator (stemSourcePolynomial H j)))
        (evalPolyMatrix (fun rc=>v rc.1 rc.2)
          (jointCreatedOperator (stemSourcePolynomial H j)))^16
          ∂gaussianSample d m) ≤
      (d : ℝ)*((Dv+1 : ℝ)*
        (8*(singleHitMomentNumerator (4*(Dv+T))+1)*(A*4^Dv)*(7/8 : ℝ)^j))^32 := by
  let R : ℝ := 8*(singleHitMomentNumerator (4*(Dv+T))+1)*(A*4^Dv)*(7/8 : ℝ)^j
  have hS : ∀τ∈H.support,τ.squares≤ Dv := by
    intro τ hτ
    have hv := hsize τ hτ
    change τ.squares+(τ.interior+2)≤ Dv at hv
    omega
  have hi (n : ℕ) (_hn : n∈Finset.range (Dv+1)) :
      Integrable (fun v : Fin m → Fin d → ℝ =>
        (∑ij : Fin d×Fin d,(principalCreatedStemSourceLinear v j (framedSquareSlice H n) ij.1 ij.2)^2)^16)
        (gaussianSample d m) := by
    have hfn (a b : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
        principalCreatedStemSourceLinear v j (framedSquareSlice H n) a b) :=
      ⟨jointCreatedOperator (stemSourcePolynomial (framedSquareSlice H n) j) a b, fun _=>rfl⟩
    simpa only [Fintype.sum_prod_type,frobInner_eq_sum,pow_two] using
      frob_pow_integrable (fun v : Fin m → Fin d → ℝ =>
        principalCreatedStemSourceLinear v j (framedSquareSlice H n)) hfn 16
  have hMom (n : ℕ) (hn : n∈Finset.range (Dv+1)) :
      (∫v : Fin m → Fin d → ℝ,
        (∑ij : Fin d×Fin d,(principalCreatedStemSourceLinear v j (framedSquareSlice H n) ij.1 ij.2)^2)^16
          ∂gaussianSample d m) ≤ (d : ℝ)*R^32 := by
    have hh := integral_jointCreated_stem_squareSlice_geometric_le hd hm H hgrammar hsymm hsize
      hA hL1 hγ hγ1 hcal hsmall n j (by have hn' := Finset.mem_range.mp hn; omega) hj
    simpa only [Fintype.sum_prod_type,frobInner_eq_sum,pow_two,R,
      principalCreatedStemSourceLinear_apply] using hh
  have hh := integral_hilbert_sum_sixteen_le (gaussianSample d m) (Finset.range (Dv+1))
    (fun n v (ij : Fin d×Fin d) => principalCreatedStemSourceLinear v j (framedSquareSlice H n) ij.1 ij.2)
    (d : ℝ) R hi hMom
  have hlin (v : Fin m → Fin d → ℝ) (ij : Fin d×Fin d) :
      principalCreatedStemSourceLinear v j H ij.1 ij.2=
        ∑n∈Finset.range (Dv+1),principalCreatedStemSourceLinear v j (framedSquareSlice H n) ij.1 ij.2 := by
    have hs := congrArg (fun G => principalCreatedStemSourceLinear v j G) (sum_framedSquareSlice H Dv hS)
    rw [map_sum] at hs
    simpa only [Matrix.sum_apply] using congrArg (fun M : Mat d => M ij.1 ij.2) hs.symm
  simp_rw [←hlin] at hh
  simpa only [Fintype.sum_prod_type,frobInner_eq_sum,pow_two,R,
    principalCreatedStemSourceLinear_apply,Finset.card_range,Nat.cast_add,Nat.cast_one] using hh

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_defect_transfer` -/

section

open Polynomial Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  VerticalLongFiniteCoefficients HorizontalMPEvolution CompressedLiftGram MPForcedRecurrence
  GaussianMehler GaussianCreationMoment DoubleHit
variable {d m : ℕ}

/-- The actual centered root-return defect source, retaining both orientations. -/
noncomputable def centeredDefectSource (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) : Mat d :=
  evalPolyMatrix (fun rc => v rc.1 rc.2)
    (jointCreatedOperator (rootReturnDefectPolynomial H j))

/-- Moments of the literal forcing sources at the actual finite cutoff. -/
noncomputable def centeredDefectMomentSum (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (T : ℕ) : ℝ :=
  ∑j∈Finset.range T, frobInner (centeredDefectSource H v j) (centeredDefectSource H v j)^16

theorem centeredDefectSource_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) : (centeredDefectSource H v j).IsSymm := by
  apply Matrix.ext
  intro a b
  change MvPolynomial.eval _ (oneCreatedFull b a _+oneCreatedFull a b _)=
    MvPolynomial.eval _ (oneCreatedFull a b _+oneCreatedFull b a _)
  rw [add_comm]

theorem centeredDefectSource_diag (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) (a : Fin d) : centeredDefectSource H v j a a=0 := by
  change MvPolynomial.eval _ (oneCreatedFull a a _+oneCreatedFull a a _)=0
  simp [oneCreatedFull]

theorem centeredDefectSource_isPolyFn (H : FramedCombination) (j : ℕ) (a b : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredDefectSource H v j a b) :=
  ⟨jointCreatedOperator (rootReturnDefectPolynomial H j) a b, fun _ => rfl⟩

theorem centeredDefectSource_frob_integrable (H : FramedCombination) (j : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ =>
      frobInner (centeredDefectSource H v j) (centeredDefectSource H v j)^16)
      (gaussianSample d m) :=
  frob_pow_integrable _ (centeredDefectSource_isPolyFn H j) 16

theorem centeredDefectMomentSum_integrable (H : FramedCombination) (T : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ => centeredDefectMomentSum H v T)
      (gaussianSample d m) :=
  integrable_finsetSum _ (fun j _ => centeredDefectSource_frob_integrable H j)

theorem centeredDefectMomentSum_nonneg (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (T : ℕ) : 0≤ centeredDefectMomentSum H v T :=
  Finset.sum_nonneg (fun _ _ => by positivity)

theorem integral_centeredDefectMomentSum_le (H : FramedCombination) (T : ℕ) (B : ℝ)
    (hB : 0≤ B)
    (hsource : ∀j< T, (∫v : Fin m → Fin d → ℝ,
      frobInner (centeredDefectSource H v j) (centeredDefectSource H v j)^16
        ∂gaussianSample d m)≤ B) :
    (∫v : Fin m → Fin d → ℝ, centeredDefectMomentSum H v T ∂gaussianSample d m)≤
      (T+1 : ℝ)*B := by
  unfold centeredDefectMomentSum
  rw [integral_finsetSum _ (fun j _ => centeredDefectSource_frob_integrable H j)]
  calc
    _ ≤ ∑_j∈Finset.range T, B :=
      Finset.sum_le_sum (fun j hj => hsource j (Finset.mem_range.mp hj))
    _ = (T : ℝ)*B := by simp
    _ ≤ (T+1 : ℝ)*B := mul_le_mul_of_nonneg_right (by linarith) hB

/-- The alternating defect prefix is the zero-initial response to its literal
negative centered root-return forcing. No source hypothesis is introduced. -/
theorem eval_jointCreated_signedPrefix_eq_forcingPrimitive
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (j : ℕ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2)
      (jointCreatedOperator (signedRootReturnDefectPrefix H j))=
      forcingPrimitive 0 (fun i => -centeredDefectSource H v i) j := by
  induction j with
  | zero => simp only [signedRootReturnDefectPrefix_zero, map_zero, forcingPrimitive_zero]
  | succ j ih =>
    rw [signedRootReturnDefectPrefix_succ, map_sub, map_neg, map_sub, map_neg,
      ih, forcingPrimitive_succ]
    rfl

theorem centeredFiniteDefectResponse_eq_forcing_response
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    centeredFiniteDefectResponse H v γ T=
      rawPrimitiveConvolution v γ
        (forcingPrimitive 0 (fun j => -centeredDefectSource H v j)) T := by
  simp only [centeredFiniteDefectResponse, jointCreatedRawResponse, map_sum, map_smul,
    eval_offdiagConstraintPoly_aeval, eval_jointCreated_signedPrefix_eq_forcingPrimitive,
    rawPrimitiveConvolution]

theorem centeredDefectSource_zero (v : Fin m → Fin d → ℝ) (j : ℕ) :
    centeredDefectSource 0 v j=0 := by
  simp only [centeredDefectSource, rootReturnDefectPolynomial, Finsupp.support_zero,
    Finset.sum_empty, map_zero]

theorem centeredFiniteDefectResponse_zero (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    centeredFiniteDefectResponse 0 v γ T=0 := by
  have hp (j : ℕ) : forcingPrimitive (0 : Mat d)
      (fun i => -centeredDefectSource 0 v i) j=0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [forcingPrimitive_succ, centeredDefectSource_zero, neg_zero, ih, sub_zero]
  rw [centeredFiniteDefectResponse_eq_forcing_response]
  simp only [rawPrimitiveConvolution, hp, map_zero, smul_zero, Finset.sum_const_zero]

theorem centeredFiniteDefectResponse_isSymm
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    (centeredFiniteDefectResponse H v γ T).IsSymm := by
  rw [centeredFiniteDefectResponse_eq_forcing_response]
  apply rawPrimitiveConvolution_isSymm
  intro j _
  apply forcingPrimitive_isSymm
  · simp [Matrix.IsSymm]
  · intro r _
    exact (centeredDefectSource_isSymm H v r).neg

/-- Polynomial cutoff loss for the actual centered finite-defect response.
The spectral gate is used only by this deterministic receiver estimate. -/
theorem centeredFiniteDefectResponse_frob_sixteen_le_on_gate
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (T : ℕ) :
    frobInner (centeredFiniteDefectResponse H v γ T) (centeredFiniteDefectResponse H v γ T)^16 ≤
      primitiveFrobConstant^32*(T+1 : ℝ)^79*centeredDefectMomentSum H v T := by
  let B : ℝ := ∑j∈Finset.range T,
    frobInner (centeredDefectSource H v j) (centeredDefectSource H v j)
  have hB : 0≤ B := Finset.sum_nonneg (fun _ _ => frobInner_self_nonneg _)
  have he (r : ℕ) (hr : r< T) :
      frobInner (-centeredDefectSource H v r) (-centeredDefectSource H v r)≤ B := by
    simpa only [B, frobInner_eq_sum, Matrix.neg_apply, neg_mul_neg] using
      (Finset.single_le_sum (s:=Finset.range T) (f:=fun j =>
        frobInner (centeredDefectSource H v j) (centeredDefectSource H v j))
        (fun _ _ => frobInner_self_nonneg _) (Finset.mem_range.mpr hr))
  have heo (r : ℕ) :
      offdiagProjection d (-centeredDefectSource H v r)= -centeredDefectSource H v r := by
    apply offdiagProjection_eq_self_of_diag_zero
    intro a
    simp only [Matrix.neg_apply, centeredDefectSource_diag, neg_zero]
  have hh := finite_forcing_response_frob_le v hγ hγ1 hG (0 : Mat d)
    (fun r => -centeredDefectSource H v r) T hB (map_zero _) (fun r _ => heo r)
    (by simpa only [frobInner_eq_sum, Matrix.zero_apply, zero_mul, Finset.sum_const_zero] using hB) he
  rw [←centeredFiniteDefectResponse_eq_forcing_response] at hh
  have hp := pow_le_pow_left₀ (frobInner_self_nonneg _) hh 16
  have hj := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s:=Finset.range T) (p:=(16 : ℝ)) (by norm_num)
    (fun j _ => frobInner_self_nonneg (centeredDefectSource H v j))
  norm_num only [show (16 : ℝ)-1=15 by norm_num, Real.rpow_ofNat, Finset.card_range] at hj
  have hj' : B^16≤(T+1 : ℝ)^15*centeredDefectMomentSum H v T := by
    apply hj.trans
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg T) (by linarith) 15)
      (centeredDefectMomentSum_nonneg H v T)
  have hm := mul_le_mul_of_nonneg_left hj'
    (show 0≤(primitiveFrobConstant^2*(T+1 : ℝ)^4)^16 by positivity)
  apply hp.trans
  convert hm using 1 <;> simp only [mul_pow, ←pow_mul]
  ring

/-- Fixed-sixteen-moment transfer for the actual centered finite-defect
response. Its hypothesis is the literal root-return source moment sum, and
the spectral gate is used only in the deterministic primitive estimate. -/
theorem centeredFiniteDefectResponse_coarse_failure_le_of_moments
    {Dv T : ℕ} (hd : 0 < d) (H : FramedCombination) {A C γ : ℝ} (hApos : 0< A)
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hMean : (∫v : Fin m → Fin d → ℝ, centeredDefectMomentSum H v T ∂gaussianSample d m) ≤
      (T+1 : ℝ)*(d : ℝ)^17*(C*(A*4^Dv)/d)^32)
    (hnumeric : primitiveFrobConstant^32*(T+1 : ℝ)^80*C^32 ≤ (d : ℝ)/128) :
    gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ¬QFBound (centeredFiniteDefectResponse H v γ T)
        (A*4^Dv*(d : ℝ)^(-3/8 : ℝ))} ≤ ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
  have hdR : (0 : ℝ)< d := by exact_mod_cast hd
  let F : ℝ := A*4^Dv
  let R : ℝ := F*(d : ℝ)^(-3/8 : ℝ)
  let K : ℝ := primitiveFrobConstant^32*(T+1 : ℝ)^79
  have hF : 0< F := by dsimp [F]; positivity
  have hR : 0< R := mul_pos hF (Real.rpow_pos_of_pos hdR _)
  have hK : 0≤ K := by dsimp [K]; positivity
  have hi := ((centeredDefectMomentSum_integrable (d:=d) (m:=m) H T).const_mul K).div_const (R^32)
  have hsub (v : Fin m → Fin d → ℝ) (hv :
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ¬QFBound (centeredFiniteDefectResponse H v γ T) R) :
      1≤ K*centeredDefectMomentSum H v T/R^32 := by
    have hbad : R^2< frobInner (centeredFiniteDefectResponse H v γ T) (centeredFiniteDefectResponse H v γ T) := by
      apply lt_of_not_ge
      intro hh
      exact hv.2 (QFBound_of_frobInner_self_le (centeredFiniteDefectResponse_isSymm H v γ T) hR.le hh)
    have hp := pow_le_pow_left₀ (sq_nonneg R) hbad.le 16
    have hresp := centeredFiniteDefectResponse_frob_sixteen_le_on_gate H v hγ hγ1 hv.1 T
    apply (le_div_iff₀ (pow_pos hR _)).mpr
    simpa only [one_mul, ←pow_mul] using hp.trans hresp
  have hmeasure : gaussianSample d m {v |
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ¬QFBound (centeredFiniteDefectResponse H v γ T) R} ≤
      ENNReal.ofReal (∫v : Fin m → Fin d → ℝ,
        K*centeredDefectMomentSum H v T/R^32 ∂gaussianSample d m) :=
    hi.measure_le_integral (Filter.Eventually.of_forall (fun v => div_nonneg
      (mul_nonneg hK (centeredDefectMomentSum_nonneg H v T)) (pow_nonneg hR.le 32))) hsub
  apply hmeasure.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div, integral_const_mul]
  have hupper := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMean hK)
    (pow_nonneg hR.le 32)
  apply hupper.trans
  calc
    _ = primitiveFrobConstant^32*(T+1 : ℝ)^80*
        ((d : ℝ)^17*(C*F/d)^32/(F*(d : ℝ)^(-3/8 : ℝ))^32) := by
      dsimp only [K, R, F]
      rw [show (T+1 : ℝ)^80=(T+1 : ℝ)^79*(T+1 : ℝ) from pow_succ _ _]
      simp only [div_eq_mul_inv, mul_assoc]
    _ = (primitiveFrobConstant^32*(T+1 : ℝ)^80*C^32)*(d : ℝ)^(-3 : ℝ) := by
      rw [finite_forcing_moment_quotient hdR hF]
      simp only [mul_assoc]
    _ ≤ ((d : ℝ)/128)*(d : ℝ)^(-3 : ℝ) :=
      mul_le_mul_of_nonneg_right hnumeric (Real.rpow_nonneg hdR.le _)
    _ = 1/(128*(d : ℝ)^2) := by
      rw [show (-3 : ℝ)=-(3 : ℝ) by norm_num, Real.rpow_neg hdR.le, Real.rpow_ofNat]
      field_simp [hdR.ne']

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_image` -/

section

open Matrix Polynomial Filter MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  CompressedLiftGram MPInverse WrapTelescope HorizontalMPEvolution
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied
variable {d m : ℕ}

/-- The literal positive-spectrum projection, with the actual sample Gram inverse. -/
noncomputable def constraintImage (v : Fin m → Fin d → ℝ) : Mat d →ₗ[ℝ] Mat d :=
  (offdiagLift v).comp ((offdiagGram v)⁻¹.mulVecLin.comp (constraintMap v))

theorem constraintImage_apply (v : Fin m → Fin d → ℝ) (K : Mat d) :
    constraintImage v K=offdiagLift v ((offdiagGram v)⁻¹*ᵥconstraintMap v K) := rfl

theorem constraintImage_polynomial (v : Fin m → Fin d → ℝ) (p : ℝ[X]) (K : Mat d) :
    aeval (offdiagLiftConstraint v) p (constraintImage v K)=
      offdiagLift v ((aeval (offdiagGram v) p*(offdiagGram v)⁻¹)*ᵥconstraintMap v K) := by
  rw [constraintImage_apply,offdiagLift_matrix_polynomial_intertwine,Matrix.mulVec_mulVec]

/-- The zero mode is retained exactly, rather than assigned MP decay. -/
theorem polynomial_response_eq_kernel_add_image (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (p : ℝ[X]) (K : Mat d) :
    aeval (offdiagLiftConstraint v) p K=
      p.coeff 0 • (K-constraintImage v K)+
        aeval (offdiagLiftConstraint v) p (constraintImage v K) := by
  rw [offdiagLiftConstraint_polynomial_split,aeval_divX_eq_inverse_mul _ hG,
    constraintImage_polynomial,constraintImage_apply]
  have hc : (offdiagGram v)⁻¹*aeval (offdiagGram v) p=
      aeval (offdiagGram v) p*(offdiagGram v)⁻¹ := by
    have hcomm : aeval (offdiagGram v) p*offdiagGram v=
        offdiagGram v*aeval (offdiagGram v) p := by
      simpa only [map_mul,aeval_X] using congrArg
        (fun q : ℝ[X]=>aeval (offdiagGram v) q) (mul_comm p X)
    calc
      _ = ((offdiagGram v)⁻¹*aeval (offdiagGram v) p)*
          (offdiagGram v*(offdiagGram v)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hG,mul_one]
      _ = (offdiagGram v)⁻¹*(aeval (offdiagGram v) p*offdiagGram v)*
          (offdiagGram v)⁻¹ := by noncomm_ring
      _ = _ := by rw [hcomm,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hG,one_mul]
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mulVec,
    Matrix.smul_mulVec,map_sub,map_smul,hc,smul_sub]
  abel

theorem image_polynomial_frob_le (v : Fin m → Fin d → ℝ) {γ B : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (p : ℝ[X])
    (hB : 0≤ B) (hp : ‖aeval (offdiagGram v) p‖≤ B)
    (K : Mat d) (hK : offdiagProjection d K=K) :
    frobInner (aeval (offdiagLiftConstraint v) p (constraintImage v K))
      (aeval (offdiagLiftConstraint v) p (constraintImage v K))≤(400*B)^2*frobInner K K := by
  rw [constraintImage_polynomial]
  have hn : ‖aeval (offdiagGram v) p*(offdiagGram v)⁻¹‖≤ B*100 :=
    (norm_mul_le _ _).trans (mul_le_mul hp (norm_inverse_le_of_mp_window hγ hγ1 hG)
      (norm_nonneg _) hB)
  have hf := offdiagLift_mulVec_frob_le_of_mp_window v hγ hγ1 hG
    (aeval (offdiagGram v) p*(offdiagGram v)⁻¹) (constraintMap v K)
  have hm := mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by norm_num : (0 : ℝ)≤4))
    (constraintMap_energy_le_frob_of_mp_window v hγ hγ1 hG K hK)
    (by simpa using dotProduct_star_self_nonneg (constraintMap v K)) (by positivity)
  apply hf.trans
  convert hm using 1
  ring

/-- All primitive cutoffs, including zero and one, have the same positive-band envelope. -/
theorem norm_rawPrimitive_le_geometric {G : Mat m} {γ : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (n : ℕ) : ‖aeval G (rawMPPrimitivePolynomial γ n)‖≤
      20000*(n+1 : ℝ)*(15/16 : ℝ)^n := by
  have hb : ‖aeval G (rawMPPrimitivePolynomial γ n)‖≤17440 :=
    norm_rawMPPrimitivePolynomial_le_of_zero_or_window (isSymm_of_shifted_qfBound hG)
      hγ hγ1 (fun x hx => Or.inr (spectrum_abs_sub_le_of_shifted_qfBound hG hx)) n
  rcases n with _ | n
  · norm_num at hb ⊢; exact hb.trans (by norm_num)
  rcases n with _ | n
  · norm_num at hb ⊢; exact hb.trans (by norm_num)
  have hh := norm_rawMPPrimitive_add_two_le_of_mp_window hγ hγ1 hG n
  apply hh.trans
  simp only [show n+1+1=n+2 by omega,pow_add,pow_two]
  push_cast
  nlinarith [mul_nonneg (show (0 : ℝ)≤ n+3 by positivity)
    (show (0 : ℝ)≤(15/16)^n by positivity)]

noncomputable def principalCreatedSource (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) : Mat d :=
  evalPolyMatrix (fun rc=>v rc.1 rc.2) (jointCreatedOperator (-stemSourcePolynomial H j))

theorem principalCreatedSource_diag (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) (a : Fin d) : principalCreatedSource H v j a a=0 := by
  change MvPolynomial.eval _ (oneCreatedFull a a _+oneCreatedFull a a _)=0
  simp [oneCreatedFull]

noncomputable def principalImageResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  ∑j∈Finset.range (T+1),(-1 : ℝ)^j •
    aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (T-j))
      (constraintImage v (principalCreatedSource H v j))

noncomputable def principalKernelResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  ∑j∈Finset.range (T+1),(-1 : ℝ)^j •
    ((rawMPPrimitivePolynomial γ (T-j)).coeff 0 •
      (principalCreatedSource H v j-constraintImage v (principalCreatedSource H v j)))

/-- The split is for the actual signed stems at the literal finite cutoff. -/
theorem principalCreatedResponse_eq_kernel_add_image
    (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (γ : ℝ) (T : ℕ) :
    principalCreatedResponse H v γ T=
      principalKernelResponse H v γ T+principalImageResponse H v γ T := by
  simp only [principalCreatedResponse,jointCreatedRawResponse,map_sum,map_smul,
    eval_offdiagConstraintPoly_aeval,principalImageResponse,principalKernelResponse,
    ←Finset.sum_add_distrib,←smul_add]
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (fun K : Mat d => (-1 : ℝ)^j • K)
    (polynomial_response_eq_kernel_add_image v hG _ (principalCreatedSource H v j))

/-- Decay from both ends of the actual convolution: the positive receiver
controls early stems, and the source decay controls the late stems. -/
theorem principalImageResponse_frob_le (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) {γ B : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (T : ℕ) (hB : 0≤ B)
    (hsource : ∀j≤ T, frobInner (principalCreatedSource H v j) (principalCreatedSource H v j)≤
      B*((15/16 : ℝ)^j)^2) :
    frobInner (principalImageResponse H v γ T) (principalImageResponse H v γ T)≤
      (8000000*(T+1 : ℝ)^2*(15/16 : ℝ)^T)^2*B := by
  let term := fun j => (-1 : ℝ)^j •
    aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (T-j))
      (constraintImage v (principalCreatedSource H v j))
  have he (j : ℕ) (hj : j∈Finset.range (T+1)) :
      frobInner (term j) (term j)≤(8000000*(T+1 : ℝ)*(15/16 : ℝ)^T)^2*B := by
    have hjT : j≤ T := by have := Finset.mem_range.mp hj; omega
    have hOff : offdiagProjection d (principalCreatedSource H v j)=principalCreatedSource H v j :=
      offdiagProjection_eq_self_of_diag_zero _ (principalCreatedSource_diag H v j)
    have hh := image_polynomial_frob_le v hγ hγ1 hG
      (rawMPPrimitivePolynomial γ (T-j)) (by positivity)
      (norm_rawPrimitive_le_geometric hγ hγ1 hG (T-j)) _ hOff
    have hsign : ((-1 : ℝ)^j)^2=1 := by
      rw [←pow_mul,Nat.mul_comm j 2,pow_mul]; norm_num
    dsimp only [term]
    rw [frob_smul_self,hsign,one_mul]
    apply hh.trans
    have hn : ((T-j : ℕ)+1 : ℝ)≤ T+1 := by exact_mod_cast (show T-j+1≤ T+1 by omega)
    have hp : (15/16 : ℝ)^(T-j)*(15/16 : ℝ)^j=(15/16 : ℝ)^T := by
      rw [←pow_add,Nat.sub_add_cancel hjT]
    calc
      _ ≤ (400*(20000*((T-j : ℕ)+1 : ℝ)*(15/16 : ℝ)^(T-j)))^2*
          (B*((15/16 : ℝ)^j)^2) :=
        mul_le_mul_of_nonneg_left (hsource j hjT) (sq_nonneg _)
      _ = (8000000*((T-j : ℕ)+1 : ℝ)*((15/16 : ℝ)^(T-j)*(15/16 : ℝ)^j))^2*B := by ring
      _ = (8000000*((T-j : ℕ)+1 : ℝ)*(15/16 : ℝ)^T)^2*B := by rw [hp]
      _ ≤ _ := by gcongr
  have hs := frob_sum_le_card (Finset.range (T+1)) term
  have hh := mul_le_mul_of_nonneg_left (Finset.sum_le_sum he)
    (show (0 : ℝ)≤(Finset.range (T+1)).card by positivity)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh hs
  change frobInner (principalImageResponse H v γ T) (principalImageResponse H v γ T)≤_ at hs
  apply hs.trans
  convert hh using 1
  push_cast
  ring

theorem principalCreatedSource_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) : (principalCreatedSource H v j).IsSymm := by
  apply Matrix.ext
  intro a b
  change MvPolynomial.eval _ (oneCreatedFull b a _+oneCreatedFull a b _)=
    MvPolynomial.eval _ (oneCreatedFull a b _+oneCreatedFull b a _)
  rw [add_comm]

theorem principalImageResponse_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : (principalImageResponse H v γ T).IsSymm := by
  apply Matrix.IsSymm.ext
  intro a b
  simp only [principalImageResponse,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have ht : (aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (T-j))
      (constraintImage v (principalCreatedSource H v j))).IsSymm := by
    rw [constraintImage_polynomial]
    exact offdiagLift_isSymm v _
  rw [ht.apply a b]

theorem principalCreatedSource_isPolyFn (H : FramedCombination) (j : ℕ) (a b : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>principalCreatedSource H v j a b) :=
  ⟨jointCreatedOperator (-stemSourcePolynomial H j) a b, fun _=>rfl⟩

theorem principalCreatedSource_frob_integrable (H : FramedCombination) (j : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ=>
      frobInner (principalCreatedSource H v j) (principalCreatedSource H v j)^16)
      (gaussianSample d m) := frob_pow_integrable _ (principalCreatedSource_isPolyFn H j) 16

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_image_probability` -/

section

open Matrix Polynomial Filter MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  CompressedLiftGram MPInverse WrapTelescope HorizontalMPEvolution
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied Quantitative
variable {d m : ℕ}

/-- A polynomial moment statistic; the spectral event is not inserted in its integral. -/
noncomputable def principalGeometricMomentSum (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (T : ℕ) : ℝ :=
  ∑j∈Finset.range (T+1),
    frobInner (principalCreatedSource H v j) (principalCreatedSource H v j)^16/
      ((15/16 : ℝ)^j)^32

theorem principalGeometricMomentSum_integrable (H : FramedCombination) (T : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ=>principalGeometricMomentSum H v T)
      (gaussianSample d m) :=
  integrable_finsetSum _ (fun j _=>(principalCreatedSource_frob_integrable H j).div_const _)

theorem principalGeometricMomentSum_nonneg (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (T : ℕ) : 0≤ principalGeometricMomentSum H v T :=
  Finset.sum_nonneg (fun _ _=>by positivity)

/-- One moment event controls every actual stem at its geometric scale. -/
theorem principalGeometricMomentSum_controls_sources (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (T : ℕ) {R : ℝ} (hR : 0≤ R)
    (hgood : principalGeometricMomentSum H v T≤ R^16) :
    ∀j≤ T, frobInner (principalCreatedSource H v j) (principalCreatedSource H v j)≤
      R*((15/16 : ℝ)^j)^2 := by
  intro j hj
  have hterm := Finset.single_le_sum (s:=Finset.range (T+1))
    (f:=fun k=>frobInner (principalCreatedSource H v k) (principalCreatedSource H v k)^16/
      ((15/16 : ℝ)^k)^32) (fun k _=>by positivity)
    (Finset.mem_range.mpr (by omega : j< T+1))
  have hp : frobInner (principalCreatedSource H v j) (principalCreatedSource H v j)^16≤
      (R*((15/16 : ℝ)^j)^2)^16 := by
    have hh := (div_le_iff₀ (by positivity : (0 : ℝ)<((15/16 : ℝ)^j)^32)).mp
      (hterm.trans hgood)
    simpa only [mul_pow,←pow_mul,Nat.mul_assoc,show 2*16=32 by omega] using hh
  exact (pow_le_pow_iff_left₀ (frobInner_self_nonneg _) (by positivity) (by norm_num : 16≠0)).mp hp

theorem integral_principalGeometricMomentSum_le (H : FramedCombination) (T : ℕ)
    {C F : ℝ} (_hC : 0≤ C) (_hF : 0≤ F)
    (hmoment : ∀j≤ T, (∫v : Fin m → Fin d → ℝ,
      frobInner (principalCreatedSource H v j) (principalCreatedSource H v j)^16
        ∂gaussianSample d m)≤(d : ℝ)*(C*F*(7/8 : ℝ)^j)^32) :
    (∫v : Fin m → Fin d → ℝ,principalGeometricMomentSum H v T ∂gaussianSample d m)≤
      (T+1 : ℝ)*(d : ℝ)*(C*F)^32 := by
  unfold principalGeometricMomentSum
  rw [integral_finsetSum _ (fun j _=>(principalCreatedSource_frob_integrable H j).div_const _)]
  have ht (j : ℕ) (hj : j∈Finset.range (T+1)) :
      (∫v : Fin m → Fin d → ℝ,
        frobInner (principalCreatedSource H v j) (principalCreatedSource H v j)^16/
          ((15/16 : ℝ)^j)^32 ∂gaussianSample d m)≤(d : ℝ)*(C*F)^32 := by
    rw [integral_div]
    apply (div_le_div_of_nonneg_right (hmoment j (by have := Finset.mem_range.mp hj;omega))
      (by positivity)).trans
    apply (div_le_iff₀ (by positivity : (0 : ℝ)<((15/16 : ℝ)^j)^32)).mpr
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤7/8) (by norm_num : (7/8 : ℝ)≤15/16) j) 32)
      (by positivity)) (Nat.cast_nonneg d)
  calc
    _ ≤ ∑j∈Finset.range (T+1),(d : ℝ)*(C*F)^32 := Finset.sum_le_sum ht
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul];push_cast;ring

/-- The deliberately coarse source gate has a complete 1/128 failure reserve. -/
theorem principalGeometricMomentSum_failure_le (hd : 0< d) (H : FramedCombination)
    (T : ℕ) {C F : ℝ} (hF : 0< F)
    (hMean : (∫v : Fin m → Fin d → ℝ,principalGeometricMomentSum H v T
      ∂gaussianSample d m)≤(T+1 : ℝ)*(d : ℝ)*(C*F)^32)
    (hnumeric : 128*(T+1 : ℝ)*C^32≤(d : ℝ)^61) :
    gaussianSample d m {v | (F^2*(d : ℝ)^4)^16< principalGeometricMomentSum H v T}≤
      ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
  have hdR : (0 : ℝ)< d := by exact_mod_cast hd
  let R : ℝ := (F^2*(d : ℝ)^4)^16
  have hR : 0< R := by dsimp [R]; positivity
  have hi := (principalGeometricMomentSum_integrable (d:=d) (m:=m) H T).div_const R
  have hm := hi.measure_le_integral (s := {v | R< principalGeometricMomentSum H v T})
    (Filter.Eventually.of_forall (fun v=>div_nonneg (principalGeometricMomentSum_nonneg H v T) hR.le))
    (fun v (hv : R< principalGeometricMomentSum H v T)=>
      (le_div_iff₀ hR).mpr (by simpa only [one_mul] using hv.le))
  apply hm.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div]
  apply (div_le_div_of_nonneg_right hMean hR.le).trans
  have he : (T+1 : ℝ)*(d : ℝ)*(C*F)^32/R=(T+1 : ℝ)*C^32/(d : ℝ)^63 := by
    dsimp [R]
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul]
    field_simp [hF.ne',hdR.ne']
    ring
  rw [he]
  apply (div_le_div_iff₀ (pow_pos hdR _) (by positivity : 0<128*(d : ℝ)^2)).mpr
  have hh := mul_le_mul_of_nonneg_right hnumeric (sq_nonneg (d : ℝ))
  convert hh using 1 <;> ring

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
