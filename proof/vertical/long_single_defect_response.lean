import proof.vertical.long_double_source_transport
import proof.vertical.long
import graph.vertical.finite.coefficient_initial
import graph.vertical.triple_creation_occupied

/-!
# Long single defect response

This module collects the following parts, each in its own section:

- `long_double_source_moment`
- `long_double_component_moment`: Actual centered double-hit initial/later component moments. The root return weight is retained on the old source before transport. Both forcing terms use the proved source estimate, with one common or
- `long_single_profile`
- `long_single_defect_response`
-/

/-! ## `long_double_source_moment` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  HorizontalSpaceSupport HomogeneousSourceSlices VerticalLongNormalOccupied FreshBoundaryCovariance
  UsedBoundaryMoments GaussianPolynomialEnergy GaussianMehler MPInsertion.GaussianIBP
  DoubleHitMoments
variable {d m Dv T : ℕ}

theorem integral_centeredSource_squareSlice_sixteen_of_support_le
    (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2)
    (H : FramedCombination) (hgrammar : ∀τ∈H.support,ProperHorizontalShape τ)
    (hsymm : ∀(n : ℕ) (v : Fin m → Fin d → ℝ),(evaluateFramed v (framedSquareSlice H n)).IsSymm)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2)
    (n : ℕ) (hn : n≤ Dv) (depth : Option ℕ) (hdepth : ∀r,depth=some r → r≤ T) :
    (∫v : Fin m → Fin d → ℝ,frobInner (centeredSourceLinear v depth (framedSquareSlice H n))
      (centeredSourceLinear v depth (framedSquareSlice H n))^16 ∂gaussianSample d m)≤
      (d : ℝ)^17*((2 : ℝ)^144*(Dv+T+2 : ℝ)^14*(A*4^Dv)/d)^32 := by
  by_cases hn0 : n=0
  · subst n
    rw [framedSquareSlice_zero_of_horizontal_support H hgrammar]
    simp only [map_zero,frobInner_eq_sum,Matrix.zero_apply,mul_zero,
      Finset.sum_const_zero,zero_pow (by decide : 16≠0),integral_zero]
    positivity
  let G := framedSquareSlice H n
  let D := 4*(n+sourceDepthCost depth)
  let W : ℝ := Dv+T+2
  let K := framedPolynomial d m (sourceMap G depth)
  let Num := doubleHitMomentNumerator D
  have hG : ∀τ∈G.support,ProperHorizontalShape τ :=
    fun τ hτ => hgrammar τ (framedSquareSlice_support_subset H n hτ)
  have hrow := sourceMap_degreeFourRows G hG depth
  have hcol := sourceMap_regularColumns G hG depth
  have hK : ∀i j, K i j∈chaosSubmodule d D :=
    sourceMap_squareSlice_chaos H hgrammar n depth
  have hDpos : 1≤ D := by dsimp [D]; omega
  have hmoment := centeredFieldPolynomial_moment_sixteen_le hd D hDpos K hK
  have hNum : 0≤ Num := by
    dsimp [Num,doubleHitMomentNumerator,freshRowMomentConstant,columnOccupancyMomentConstant]
    positivity
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  have hcoef : (m : ℝ)*Num/(d : ℝ)^4≤ Num/(d : ℝ)^2 := by
    calc
      _ ≤ (d : ℝ)^2*Num/(d : ℝ)^4 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm hNum) (pow_nonneg hdR.le 4)
      _ = _ := by field_simp [hdR.ne']
  have hE : 0≤ expectation d m
      (hilbertEnergyPolynomial (fun ij : Fin d×Fin d => K ij.1 ij.2)^16) := by
    apply expectation_nonneg
    intro v
    simp only [map_pow,hilbertEnergyPolynomial,map_sum]
    positivity
  have hmoment' := hmoment.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcoef 16) hE)
  have hmom : (∫v : Fin m → Fin d → ℝ,
      frobInner (centeredSourceLinear v depth G) (centeredSourceLinear v depth G)^16
        ∂gaussianSample d m)≤
      (Num/(d : ℝ)^2)^16*(∫v : Fin m → Fin d → ℝ,
        frobInner (evaluateFramed v (sourceMap G depth))
          (evaluateFramed v (sourceMap G depth))^16 ∂gaussianSample d m) := by
    simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,hilbertEnergyPolynomial,
      map_pow,map_sum,map_mul,Fintype.sum_prod_type,K,
      ←centeredSourceLinear_eq_eval G depth hrow hcol,framedPolynomial_eval,
      frobInner_eq_sum,pow_two] using hmoment'
  have hsource := integral_sourceMap_frob16_of_support_le hd G hG (hsymm n)
    (fun τ hτ => hsize τ (framedSquareSlice_support_subset H n hτ)) hA
    ((framedSquareSlice_l1_le H n).trans hL1) hγ hγ1 hcal hsmall depth hdepth
  have hcost : sourceDepthCost depth≤ T+1 := by
    cases depth with
    | none => simp only [sourceDepthCost]; omega
    | some r => have hr := hdepth r rfl; simp only [sourceDepthCost]; omega
  have hW : 1≤ W := by dsimp [W]; linarith [Nat.cast_nonneg Dv (α:=ℝ),Nat.cast_nonneg T (α:=ℝ)]
  have hD : (D+4 : ℝ)≤4*W := by
    dsimp [D,W]
    exact_mod_cast (show 4*(n+sourceDepthCost depth)+4≤4*(Dv+T+2) by omega)
  have hNcoeff : Num≤(Num+1)^2 := by nlinarith only [hNum,sq_nonneg Num]
  have habsorb := normal_moment_prefactor_absorb (d:=(d : ℝ))
    (S:=Num) (B:=Num+1) (F:=A*4^Dv) (Nat.cast_nonneg d) hNum hNcoeff hmom hsource
  apply habsorb.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hdR.le 17)
  apply pow_le_pow_left₀ (by positivity)
  have hc : 4*(Num+1)≤(2 : ℝ)^144*W^14 :=
    doubleHit_source_constant_le hW hD
  calc
    _ = (4*(Num+1))*(A*4^Dv)/d := by ring
    _ ≤ ((2 : ℝ)^144*W^14)*(A*4^Dv)/d := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (by positivity)) (Nat.cast_nonneg d)
    _ = _ := by dsimp [W]

theorem integral_centeredSource_sixteen_of_support_le
    (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2)
    (H : FramedCombination) (hgrammar : ∀τ∈H.support,ProperHorizontalShape τ)
    (hsymm : ∀(n : ℕ) (v : Fin m → Fin d → ℝ),(evaluateFramed v (framedSquareSlice H n)).IsSymm)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2)
    (depth : Option ℕ) (hdepth : ∀r,depth=some r → r≤ T) :
    (∫v : Fin m → Fin d → ℝ,frobInner (centeredSourceLinear v depth H)
      (centeredSourceLinear v depth H)^16 ∂gaussianSample d m)≤
      (d : ℝ)^17*((2 : ℝ)^144*(Dv+T+2 : ℝ)^15*(A*4^Dv)/d)^32 := by
  let W : ℝ := Dv+T+2
  let R : ℝ := (2 : ℝ)^144*W^14*(A*4^Dv)/d
  have hS : ∀τ∈H.support,τ.squares≤ Dv := by
    intro τ hτ
    have hv := hsize τ hτ
    change τ.squares+(τ.interior+2)≤ Dv at hv
    omega
  have hi (n : ℕ) (_hn : n∈Finset.range (Dv+1)) :
      Integrable (fun v : Fin m → Fin d → ℝ =>
        (∑ij : Fin d×Fin d,(centeredSourceLinear v depth (framedSquareSlice H n) ij.1 ij.2)^2)^16)
        (gaussianSample d m) := by
    simpa only [Fintype.sum_prod_type,frobInner_eq_sum,pow_two] using
      centeredSourceLinear_integrable (d:=d) (m:=m) (framedSquareSlice H n) depth
  have hMom (n : ℕ) (hn : n∈Finset.range (Dv+1)) :
      (∫v : Fin m → Fin d → ℝ,
        (∑ij : Fin d×Fin d,(centeredSourceLinear v depth (framedSquareSlice H n) ij.1 ij.2)^2)^16
          ∂gaussianSample d m)≤(d : ℝ)^17*R^32 := by
    have hh := integral_centeredSource_squareSlice_sixteen_of_support_le hd hm H hgrammar hsymm hsize
      hA hL1 hγ hγ1 hcal hsmall n (by have hn' := Finset.mem_range.mp hn; omega) depth hdepth
    simpa only [Fintype.sum_prod_type,frobInner_eq_sum,pow_two,R,W] using hh
  have hh := integral_hilbert_sum_sixteen_le (gaussianSample d m) (Finset.range (Dv+1))
    (fun n v (ij : Fin d×Fin d) => centeredSourceLinear v depth (framedSquareSlice H n) ij.1 ij.2)
    ((d : ℝ)^17) R hi hMom
  have hlin (v : Fin m → Fin d → ℝ) (ij : Fin d×Fin d) :
      centeredSourceLinear v depth H ij.1 ij.2=
        ∑n∈Finset.range (Dv+1),centeredSourceLinear v depth (framedSquareSlice H n) ij.1 ij.2 := by
    rw [centeredSourceLinear_sum_slices H Dv hS v depth]
    simp only [Matrix.sum_apply]
  simp_rw [←hlin] at hh
  have hh' : (∫v : Fin m → Fin d → ℝ,frobInner (centeredSourceLinear v depth H)
      (centeredSourceLinear v depth H)^16 ∂gaussianSample d m)≤
      (d : ℝ)^17*(((Finset.range (Dv+1)).card : ℝ)*R)^32 := by
    simpa only [Fintype.sum_prod_type,frobInner_eq_sum,pow_two] using hh
  apply hh'.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg d) 17)
  apply pow_le_pow_left₀ (by dsimp [R,W]; positivity)
  have hcard : ((Finset.range (Dv+1)).card : ℝ)≤ W := by
    simp only [Finset.card_range,Nat.cast_add,Nat.cast_one]
    dsimp [W]
    linarith [Nat.cast_nonneg T (α:=ℝ)]
  have hR : 0≤ R := by dsimp [R,W]; positivity
  calc
    _ ≤ W*R := mul_le_mul_of_nonneg_right hcard hR
    _ = _ := by dsimp [R,W]; ring

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

end

/-! ## `long_double_component_moment` -/

section

/-!
Actual centered double-hit initial/later component moments. The root return
weight is retained on the old source before transport. Both forcing terms
use the proved source estimate, with one common original-input radius.
-/

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  FreshBoundaryCovariance UsedBoundaryMoments VerticalLongNormalOccupied
  HorizontalSpaceSupport HomogeneousSourceSlices HorizontalSourceMoments
  VerticalRepeatedRowSplit VerticalLongFiniteCoefficients CompressedLiftGram
variable {d m Dv T : ℕ}

private theorem integral_frob_add_sixteen_le (X Y : (Fin m  →  Fin d  →  ℝ)  →  Mat d)
    (M R : ℝ)
    (hiX : Integrable (fun v => frobInner (X v) (X v)^16) (gaussianSample d m))
    (hiY : Integrable (fun v => frobInner (Y v) (Y v)^16) (gaussianSample d m))
    (hX : (∫v,frobInner (X v) (X v)^16 ∂gaussianSample d m)≤ M*R^32)
    (hY : (∫v,frobInner (Y v) (Y v)^16 ∂gaussianSample d m)≤ M*R^32) :
    (∫v,frobInner (X v+Y v) (X v+Y v)^16 ∂gaussianSample d m)≤ M*(2*R)^32 := by
  let w : Fin 2  →  (Fin m  →  Fin d  →  ℝ)  →  (Fin d×Fin d)  →  ℝ :=
    fun b v ij => if b=0 then X v ij.1 ij.2 else Y v ij.1 ij.2
  have hi (b : Fin 2) (_hb : b∈(Finset.univ : Finset (Fin 2))) :
      Integrable (fun v => (∑ij : Fin d×Fin d,(w b v ij)^2)^16) (gaussianSample d m) := by
    fin_cases b
    · simpa [w,frobInner_eq_sum,Fintype.sum_prod_type,pow_two] using hiX
    · simpa [w,frobInner_eq_sum,Fintype.sum_prod_type,pow_two] using hiY
  have hm (b : Fin 2) (_hb : b∈(Finset.univ : Finset (Fin 2))) :
      (∫v,(∑ij : Fin d×Fin d,(w b v ij)^2)^16 ∂gaussianSample d m)≤ M*R^32 := by
    fin_cases b
    · simpa [w,frobInner_eq_sum,Fintype.sum_prod_type,pow_two] using hX
    · simpa [w,frobInner_eq_sum,Fintype.sum_prod_type,pow_two] using hY
  have hh := integral_hilbert_sum_sixteen_le (gaussianSample d m)
    (Finset.univ : Finset (Fin 2)) w M R hi hm
  simpa only [w,Fin.sum_univ_two,Fin.isValue,ite_true,one_ne_zero,ite_false,
    Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,
    frobInner_eq_sum,Fintype.sum_prod_type,Matrix.add_apply,pow_two] using hh

private theorem root_depth_room (H : FramedCombination)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    (hdim : Dv+3*(T+2)+1≤ d) {n : ℕ} (hn : n≤ T) :
    ∀τ∈H.support,(sourceShape (boundarySourceDepth n) τ).interior+3≤ d := by
  intro τ hτ
  have hs := hsize τ hτ
  change τ.squares+(τ.interior+2)≤ Dv at hs
  cases n with
  | zero => change τ.interior+3≤ d; omega
  | succ n =>
    change (FramedShape.stem n τ.wrap).interior+3≤ d
    have hi : (FramedShape.stem n τ.wrap).interior=τ.interior+2+2*n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change (FramedShape.stem n τ.wrap).interior+2=τ.interior+2+2*(n+1)
        omega
    omega

theorem integral_centeredSource_rootWeighted_sixteen_le (hd : 0< d)
    (hm : (m : ℝ)≤(d : ℝ)^2) (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2)
    (depth : Option ℕ) (hdepth : ∀r,depth=some r → r≤ T)
    (hroom : ∀τ∈H.support,(sourceShape depth τ).interior+3≤ d) :
    (∫v : Fin m  →  Fin d  →  ℝ, frobInner
      (centeredSourceLinear v depth (rootBoundaryWeightedSource H d depth))
      (centeredSourceLinear v depth (rootBoundaryWeightedSource H d depth))^16 ∂gaussianSample d m)≤
      (d : ℝ)^17*((2 : ℝ)^144*(Dv+T+2 : ℝ)^15*(A*4^Dv)/d)^32 := by
  let G := rootBoundaryWeightedSource H d depth
  have hsub : G.support⊆H.support := weightedSourceCombination_support _ H
  have hgrammar : ∀τ∈G.support,ProperHorizontalShape τ :=
    fun τ hτ => horizontalSpace_support hH τ (hsub hτ)
  have hsymm (n : ℕ) (v : Fin m  →  Fin d  →  ℝ) :
      (evaluateFramed v (framedSquareSlice G n)).IsSymm :=
    evaluate_squareSlice_rootBoundaryWeightedSource_isSymm v H hH n depth
  have hw : ∀τ∈H.support,|rootBoundaryWeight d depth τ|≤1 := by
    intro τ hτ
    rw [rootBoundaryWeight,abs_of_nonneg (rootPairCoefficient_nonneg _ d)]
    exact rootPairCoefficient_le_one _ (hroom τ hτ)
  have hsizeG : ∀τ∈G.support,τ.toShape.vertexCount≤ Dv := fun τ hτ => hsize τ (hsub hτ)
  have hLG : finiteCoefficientL1 G≤ A :=
    (weightedSourceCombination_l1_le (rootBoundaryWeight d depth) H hw).trans (by simpa using hL1)
  exact integral_centeredSource_sixteen_of_support_le hd hm G hgrammar hsymm hsizeG hA hLG
    hγ hγ1 hcal hsmall depth hdepth

private theorem centered_component_radius_le {A : ℝ} (hA : 0≤ A) :
    2*((2 : ℝ)^144*(Dv+T+2 : ℝ)^15*(A*4^Dv)/d) ≤
      (2 : ℝ)^148*(Dv+T+2 : ℝ)^15*(A*4^Dv)/d := by
  calc
    _ = (2*(2 : ℝ)^144)*((Dv+T+2 : ℝ)^15*(A*4^Dv)/d) := by ring
    _ ≤ (2 : ℝ)^148*((Dv+T+2 : ℝ)^15*(A*4^Dv)/d) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- The actual initial centered double-hit forcing has the common fixed32 component
radius, with no premise on an artificial source field. -/
theorem integral_centeredInitial_sixteen_le (hd : 0< d)
    (hm : (m : ℝ)≤(d : ℝ)^2) (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2) :
    (∫v : Fin m  →  Fin d  →  ℝ, frobInner (centeredInitial H v)
      (centeredInitial H v)^16 ∂gaussianSample d m)≤
      (d : ℝ)^17*((2 : ℝ)^148*(Dv+T+2 : ℝ)^15*(A*4^Dv)/d)^32 := by
  have hsource := integral_centeredSource_sixteen_of_support_le hd hm H
    (horizontalSpace_support hH) (fun n v=>evaluate_framedSquareSlice_isSymm v H hH n)
    hsize hA hL1 hγ hγ1 hcal hsmall none (by simp)
  have hi : (∫v : Fin m  →  Fin d  →  ℝ, frobInner (centeredInitial H v)
      (centeredInitial H v)^16 ∂gaussianSample d m)≤
      (d : ℝ)^17*((2 : ℝ)^144*(Dv+T+2 : ℝ)^15*(A*4^Dv)/d)^32 := by
    simpa only [centeredInitial_eq,frobInner_eq_sum,Matrix.neg_apply,neg_mul_neg] using hsource
  apply hi.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤(d : ℝ)^17)
  apply pow_le_pow_left₀ (by positivity)
  have hR : 0≤(2 : ℝ)^144*(Dv+T+2 : ℝ)^15*(A*4^Dv)/d := by positivity
  exact (by nlinarith : (2 : ℝ)^144*(Dv+T+2 : ℝ)^15*(A*4^Dv)/d ≤
    2*((2 : ℝ)^144*(Dv+T+2 : ℝ)^15*(A*4^Dv)/d)).trans (centered_component_radius_le hA)

/-- Both signed parts of every actual centered double-hit forcing are controlled:
the old source is root-weighted before source transport, and the next
wrapped source retains its own original coefficients. -/
theorem integral_centeredForcing_sixteen_le (hd : 0< d)
    (hm : (m : ℝ)≤(d : ℝ)^2) (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hdim : Dv+3*(T+2)+1≤ d)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2)
    (n : ℕ) (hn : n< T) :
    (∫v : Fin m  →  Fin d  →  ℝ, frobInner (centeredForcing H v n)
      (centeredForcing H v n)^16 ∂gaussianSample d m)≤
      (d : ℝ)^17*((2 : ℝ)^148*(Dv+T+2 : ℝ)^15*(A*4^Dv)/d)^32 := by
  have hdepth : ∀r,boundarySourceDepth n=some r → r≤ T := by
    intro r hr
    cases n with
    | zero => change none=some r at hr; cases hr
    | succ n => change some n=some r at hr; have he := Option.some.inj hr; omega
  have hroot := integral_centeredSource_rootWeighted_sixteen_le hd hm H hH hsize hA hL1
    hγ hγ1 hcal hsmall (boundarySourceDepth n) hdepth (root_depth_room H hsize hdim (by omega))
  have hnext := integral_centeredSource_sixteen_of_support_le hd hm H
    (horizontalSpace_support hH) (fun n v=>evaluate_framedSquareSlice_isSymm v H hH n)
    hsize hA hL1 hγ hγ1 hcal hsmall (some n) (by intro r hr; have he:=Option.some.inj hr; omega)
  have hsum := integral_frob_add_sixteen_le
    (fun v : Fin m  →  Fin d  →  ℝ=>centeredSourceLinear v (boundarySourceDepth n)
      (rootBoundaryWeightedSource H d (boundarySourceDepth n)))
    (fun v : Fin m  →  Fin d  →  ℝ=>centeredSourceLinear v (some n) H)
    ((d : ℝ)^17) ((2 : ℝ)^144*(Dv+T+2 : ℝ)^15*(A*4^Dv)/d)
    (centeredSourceLinear_integrable _ _) (centeredSourceLinear_integrable _ _) hroot hnext
  have hh : (∫v : Fin m  →  Fin d  →  ℝ, frobInner (centeredForcing H v n)
      (centeredForcing H v n)^16 ∂gaussianSample d m)≤
      (d : ℝ)^17*(2*((2 : ℝ)^144*(Dv+T+2 : ℝ)^15*(A*4^Dv)/d))^32 := by
    simpa only [centeredForcing_eq,frobInner_eq_sum,Matrix.neg_apply,neg_mul_neg] using hsum
  apply hh.trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (centered_component_radius_le hA) 32) (by positivity)

/-- Fixed32 control of the complete actual initial/later centered double-hit forcing
family. All hypotheses concern the original signed horizontal input. -/
theorem integral_centeredMomentSum_source_le (hd : 0< d)
    (hm : (m : ℝ)≤(d : ℝ)^2) (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2)
    (hdim : Dv+3*(T+2)+1≤ d) :
    (∫v : Fin m  →  Fin d  →  ℝ,centeredMomentSum H v T ∂gaussianSample d m)≤
      (T+1 : ℝ)*(d : ℝ)^17*((2 : ℝ)^148*(Dv+T+2 : ℝ)^15*(A*4^Dv)/d)^32 := by
  have hi := integral_centeredInitial_sixteen_le hd hm H hH hsize hA hL1 hγ hγ1 hcal hsmall
  have he := fun n hn=>integral_centeredForcing_sixteen_le hd hm H hH hsize hA hL1
    hγ hγ1 hcal hdim hsmall n hn
  simpa only [mul_assoc] using integral_centeredMomentSum_le H T _ hi he

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

end

/-! ## `long_single_profile` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy
  MPInsertion.GaussianIBP HomogeneousSourceSlices VerticalRepeatedRowSplit MPForcedRecurrence
variable {d m : ℕ}

/-- The same original signed source, with exactly j wraps. -/
noncomputable def stemSourcePolynomial (H : FramedCombination) (j : ℕ) : PolyMat (Fin m×Fin d) d :=
  ∑τ∈H.support,H τ • (FramedShape.stem j τ).toShape.matrixPolynomial d m

/-- Every literal finite root-return coefficient is retained in this
defect. No smallness or capacity is needed for its definition. -/
noncomputable def rootReturnDefectPolynomial (H : FramedCombination) (j : ℕ) : PolyMat (Fin m×Fin d) d :=
  ∑τ∈H.support,H τ • ((rootPairCoefficient (FramedShape.stem j τ) d-1) •
    (FramedShape.stem j τ).toShape.matrixPolynomial d m)

noncomputable def signedRootReturnDefectPrefix (H : FramedCombination) (j : ℕ) : PolyMat (Fin m×Fin d) d :=
  ∑i∈Finset.range j,(-1 : ℝ)^(j-i) • rootReturnDefectPolynomial H i

theorem stemSourcePolynomial_zero (H : FramedCombination) :
    stemSourcePolynomial (d:=d) (m:=m) H 0=framedPolynomial d m H := by
  simp only [stemSourcePolynomial,FramedShape.stem,framedPolynomial,
    Finsupp.linearCombination_apply,Finsupp.sum]

theorem actualFreshSourceForcingPolynomial_eq_stem_and_defect (H : FramedCombination) (j : ℕ) :
    actualFreshSourceForcingPolynomial (d:=d) (m:=m) H j =
      -stemSourcePolynomial H (j+1)-stemSourcePolynomial H j-rootReturnDefectPolynomial H j := by
  simp only [actualFreshSourceForcingPolynomial,stemSourcePolynomial,
    rootReturnDefectPolynomial,FramedShape.stem,sub_smul,one_smul,smul_sub,
    smul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel

theorem signedRootReturnDefectPrefix_zero (H : FramedCombination) :
    signedRootReturnDefectPrefix (d:=d) (m:=m) H 0=0 := by
  simp only [signedRootReturnDefectPrefix,Finset.range_zero,Finset.sum_empty]

theorem signedRootReturnDefectPrefix_succ (H : FramedCombination) (j : ℕ) :
    signedRootReturnDefectPrefix (d:=d) (m:=m) H (j+1)=
      -rootReturnDefectPolynomial H j-signedRootReturnDefectPrefix H j := by
  unfold signedRootReturnDefectPrefix
  rw [Finset.sum_range_succ]
  have hs : (∑i∈Finset.range j,(-1 : ℝ)^(j+1-i) • rootReturnDefectPolynomial (d:=d) (m:=m) H i)=
      -(∑i∈Finset.range j,(-1 : ℝ)^(j-i) • rootReturnDefectPolynomial H i) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have he : j+1-i=(j-i)+1 := by have hh:=Finset.mem_range.mp hi;omega
    rw [he,pow_succ,mul_neg_one,neg_smul]
  rw [hs,show j+1-j=1 by omega,pow_one,neg_one_smul]
  abel

/-- Exact principal signed-stem profile of the actual source primitive.
The complete finite root-return defect remains explicit. This does not
identify the single-hit response with insertion. -/
theorem actualFreshSourcePrimitivePolynomial_eq_stem_and_finite_defect
    (H : FramedCombination) (j : ℕ) :
    actualFreshSourcePrimitivePolynomial (d:=d) (m:=m) H j =
      -stemSourcePolynomial H j+signedRootReturnDefectPrefix H j := by
  induction j with
  | zero =>
    rw [signedRootReturnDefectPrefix_zero,add_zero,stemSourcePolynomial_zero]
    rfl
  | succ j ih =>
    change actualFreshSourceForcingPolynomial H j-actualFreshSourcePrimitivePolynomial H j=_
    rw [actualFreshSourceForcingPolynomial_eq_stem_and_defect,ih,
      signedRootReturnDefectPrefix_succ]
    abel

noncomputable def rootReturnCoefficientAt (d n j : ℕ) : ℝ :=
  ((d-(2*(n+j)+1)).descFactorial 2 : ℝ)/(d : ℝ)^2

theorem rootPairCoefficient_stem_fixed_square (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns) (n j : ℕ) (hs : τ.squares=n) :
    rootPairCoefficient (FramedShape.stem j τ) d=rootReturnCoefficientAt d n j := by
  have hc:=source_column_count_eq_twice_squares_add_one (FramedShape.stem j τ)
    (FramedShape.stem_degreeFourRows j hrow) (FramedShape.stem_regularColumns j hcol)
  rw [FramedShape.stem_squares,hs] at hc
  have hc' : (FramedShape.stem j τ).interior+2=2*(n+j)+1 := by omega
  simp only [rootPairCoefficient,rootReturnCoefficientAt,hc']

/-- On a square-homogeneous original source, the defect is a scalar
multiple of the same signed stem source, preserving all cancellations. -/
theorem rootReturnDefectPolynomial_squareSlice (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (hcol : ∀τ∈H.support,τ.RegularColumns)
    (n j : ℕ) :
    rootReturnDefectPolynomial (d:=d) (m:=m) (framedSquareSlice H n) j=
      (rootReturnCoefficientAt d n j-1) • stemSourcePolynomial (framedSquareSlice H n) j := by
  simp only [rootReturnDefectPolynomial,stemSourcePolynomial,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  obtain ⟨hτ,hs⟩ := Finset.mem_filter.mp hτ
  rw [rootPairCoefficient_stem_fixed_square τ (hrow τ hτ) (hcol τ hτ) n j hs]
  exact smul_comm _ _ _

/-- The scalar finite defect has its actual 1/d suppression, with the
literal capacity sufficient for both descending-factorial labels. -/
theorem abs_rootReturnCoefficientAt_sub_one_le (n j : ℕ)
    (hcapacity : 2*(n+j)+2≤ d) :
    |rootReturnCoefficientAt d n j-1|≤(4*(n+j : ℕ)+3 : ℝ)/(d : ℝ) := by
  have hd : (0 : ℝ)< d := by exact_mod_cast (show 0< d by omega)
  let c : ℝ := (2*(n+j)+1 : ℕ)
  have hcap : c+1≤(d : ℝ) := by dsimp [c];exact_mod_cast hcapacity
  have hc : 0≤ c := by dsimp [c];positivity
  have hn0 : 2*(n+j)+1≤ d := by omega
  have hcast : ((d-(2*(n+j)+1) : ℕ) : ℝ)=(d : ℝ)-c := Nat.cast_sub hn0
  have hcast' : ((d-(2*(n+j)+2) : ℕ) : ℝ)=(d : ℝ)-(c+1) := by
    rw [Nat.cast_sub hcapacity]
    dsimp [c]
    push_cast
    ring
  have he : rootReturnCoefficientAt d n j=((d : ℝ)-c)*((d : ℝ)-(c+1))/(d : ℝ)^2 := by
    unfold rootReturnCoefficientAt
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.mul_one,
      Nat.sub_zero,Nat.sub_sub,Nat.cast_mul,hcast]
    rw [show 2*(n+j)+1+1=2*(n+j)+2 by omega,hcast']
    ring
  have hle : rootReturnCoefficientAt d n j≤1 := by
    rw [he]
    apply (div_le_one (sq_pos_of_pos hd)).mpr
    simpa only [pow_two] using mul_le_mul (sub_le_self (d : ℝ) hc)
      (sub_le_self (d : ℝ) (by linarith only [hc]))
      (by linarith only [hcap]) hd.le
  rw [abs_of_nonpos (by linarith only [hle])]
  have hrem : 1-rootReturnCoefficientAt d n j=(2*c+1)/(d : ℝ)-c*(c+1)/(d : ℝ)^2 := by
    rw [he]
    field_simp [ne_of_gt hd]
    ring
  have hec : (4*(n+j : ℕ)+3 : ℝ)=2*c+1 := by dsimp [c];push_cast;ring
  rw [hec]
  have hsmall : 0≤ c*(c+1)/(d : ℝ)^2 := by positivity
  linarith only [hrem,hsmall]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong

end

/-! ## `long_single_defect_response` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  WrapProductBridge SeedFirstWrapContractions FreshBoundaryCovariance
  HorizontalMPEvolution MPForcedRecurrence VerticalLongFiniteCoefficients
  VerticalLongNormalOccupied WrapTelescope VerticalRepeatedRowSplit HomogeneousSourceSlices

variable {d m : ℕ}

noncomputable def singleMaskLinear (r : Fin m) (i : Fin d) :
    SamplePoly d m →ₗ[ℝ] SamplePoly d m :=
  (LinearMap.id-rowOccupancyLinear r).comp (columnOccupancyLinear i)

theorem singleMaskLinear_sourceLabel (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (r : Fin m) (i : Fin d)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) :
    singleMaskLinear r i (sourceLabelPolynomial τ s c) =
      if r ∉ Set.range s ∧ i ∈ Set.range c then sourceLabelPolynomial τ s c else 0 := by
  change columnOccupancyLinear i (sourceLabelPolynomial τ s c)-
    rowOccupancyLinear r (columnOccupancyLinear i (sourceLabelPolynomial τ s c)) = _
  rw [columnOccupancy_sourceLabel τ hcol s c i]
  by_cases hi : i ∈ Set.range c
  · rw [ite_eq_left hi, rowOccupancy_sourceLabel τ hrow s c r]
    by_cases hr : r ∈ Set.range s <;> simp_all
  · simp only [ite_eq_right hi, map_zero, sub_zero]
    simp [hi]

noncomputable def selectedNative (sel : Fin d × Fin d → Fin d) (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑r : Fin m, ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
      if r ∉ Set.range s ∧ sel (i,j) ∈ Set.range c then interaction τ v r s c i j else 0

theorem selectedNative_fst (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    selectedNative Prod.fst τ v = freshSingleACollision τ v := rfl

theorem selectedNative_snd (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    selectedNative Prod.snd τ v = freshSingleBCollision τ v := rfl

noncomputable def selectedRootRow (r : Fin m) (i j k : Fin d) :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] SamplePoly d m where
  toFun K := ∑u : Fin d, ∑v : Fin d,
    MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*MvPolynomial.X (r,u)*MvPolynomial.X (r,v)*
      singleMaskLinear r k (K u v)
  map_add' K L := by
    simp only [Matrix.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' a K := by
    simp only [Matrix.smul_apply, map_smul, mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

noncomputable def selectedCollisionPolynomial (sel : Fin d × Fin d → Fin d) :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] PolyMat (Fin m×Fin d) d where
  toFun K := fun i j => if i = j then 0 else ∑r : Fin m, selectedRootRow r i j (sel (i,j)) K
  map_add' K L := by
    apply Matrix.ext
    intro i j
    change (if i = j then 0 else ∑r : Fin m, selectedRootRow r i j (sel (i,j)) (K+L)) =
      (if i = j then 0 else ∑r : Fin m, selectedRootRow r i j (sel (i,j)) K)+
      (if i = j then 0 else ∑r : Fin m, selectedRootRow r i j (sel (i,j)) L)
    by_cases hij : i = j <;> simp [hij, map_add, Finset.sum_add_distrib]
  map_smul' a K := by
    apply Matrix.ext
    intro i j
    change (if i = j then 0 else ∑r : Fin m, selectedRootRow r i j (sel (i,j)) (a • K)) =
      a • (if i = j then 0 else ∑r : Fin m, selectedRootRow r i j (sel (i,j)) K)
    by_cases hij : i = j <;> simp [hij, map_smul, Finset.smul_sum]

theorem selectedRootRow_single (r : Fin m) (i j k u v : Fin d) (P : SamplePoly d m) :
    selectedRootRow r i j k (Matrix.single u v P) =
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*MvPolynomial.X (r,u)*MvPolynomial.X (r,v)*
        singleMaskLinear r k P := by
  simp only [selectedRootRow, LinearMap.coe_mk, AddHom.coe_mk, Matrix.single_apply,
    apply_ite, map_zero, mul_zero, ite_and]
  simp

theorem selectedRootRow_source (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (r : Fin m) (i j k : Fin d) :
    selectedRootRow r i j k (τ.toShape.matrixPolynomial d m) =
      ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
        if r ∉ Set.range s ∧ k ∈ Set.range c then
          MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*MvPolynomial.X (r,c 0)*MvPolynomial.X (r,c 1)*
            sourceLabelPolynomial τ s c else 0 := by
  rw [source_matrixPolynomial_eq_label_singles, map_sum]
  simp only [map_sum, selectedRootRow_single, singleMaskLinear_sourceLabel τ hrow hcol,
    mul_ite, mul_zero]

theorem selectedCollisionPolynomial_eval_source (sel : Fin d × Fin d → Fin d)
    (τ : FramedShape) (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2) (selectedCollisionPolynomial sel (τ.toShape.matrixPolynomial d m)) =
      selectedNative sel τ v := by
  ext i j
  change MvPolynomial.eval (fun rc => v rc.1 rc.2)
    (if i = j then 0 else ∑r : Fin m, selectedRootRow r i j (sel (i,j))
      (τ.toShape.matrixPolynomial d m)) = _
  by_cases hij : i = j
  · simp only [selectedNative, ite_eq_left hij, map_zero]
  · simp only [selectedNative, ite_eq_right hij, selectedRootRow_source τ hrow hcol, map_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    split_ifs
    · simp only [map_mul, MvPolynomial.eval_X, sourceLabelPolynomial_eval, interaction]
      rfl
    · exact map_zero _

theorem selectedCollisionPolynomial_eval_framed (sel : Fin d × Fin d → Fin d)
    (H : FramedCombination) (hrow : ∀τ∈H.support, τ.DegreeFourRows)
    (hcol : ∀τ∈H.support, τ.RegularColumns) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2) (selectedCollisionPolynomial sel (framedPolynomial d m H)) =
      ∑τ∈H.support, H τ • selectedNative sel τ v := by
  simp only [framedPolynomial, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [selectedCollisionPolynomial_eval_source sel τ (hrow τ hτ) (hcol τ hτ)]

private theorem stem_succ_eq_stem_wrap (τ : FramedShape) (n : ℕ) :
    FramedShape.stem (n+1) τ = FramedShape.stem n τ.wrap := by
  induction n with
  | zero => rfl
  | succ n ih => change (FramedShape.stem (n+1) τ).wrap = (FramedShape.stem n τ.wrap).wrap; rw [ih]

theorem selectedCollisionPolynomial_eval_actualForcing (sel : Fin d × Fin d → Fin d)
    (H : FramedCombination) (hrow : ∀τ∈H.support, τ.DegreeFourRows)
    (hcol : ∀τ∈H.support, τ.RegularColumns) (v : Fin m → Fin d → ℝ) (n : ℕ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2)
      (selectedCollisionPolynomial sel (actualFreshSourceForcingPolynomial H n)) =
        boundaryForcingOf H (fun τ => selectedNative sel τ v) n := by
  have he : evalPolyMatrix (fun rc => v rc.1 rc.2)
      (selectedCollisionPolynomial sel (actualFreshSourceForcingPolynomial H n)) =
      -(∑τ∈H.support, H τ •
        (rootPairCoefficient (FramedShape.stem n τ) d • selectedNative sel (FramedShape.stem n τ) v+
          selectedNative sel (FramedShape.stem n τ).wrap v)) := by
    simp only [actualFreshSourceForcingPolynomial, map_neg, map_sum, map_smul, map_add]
    congr 1
    apply Finset.sum_congr rfl
    intro τ hτ
    rw [selectedCollisionPolynomial_eval_source sel _ (FramedShape.stem_degreeFourRows n (hrow τ hτ))
        (FramedShape.stem_regularColumns n (hcol τ hτ)) v,
      selectedCollisionPolynomial_eval_source sel _
        (FramedShape.wrap_degreeFourRows (FramedShape.stem_degreeFourRows n (hrow τ hτ)))
        (FramedShape.wrap_regularColumns (FramedShape.stem_regularColumns n (hcol τ hτ))) v]
  rw [he]
  cases n with
  | zero => rfl
  | succ n => simp only [stem_succ_eq_stem_wrap, boundaryForcingOf]

theorem selectedCollisionPolynomial_eval_actualPrimitive (sel : Fin d × Fin d → Fin d)
    (H : FramedCombination) (hrow : ∀τ∈H.support, τ.DegreeFourRows)
    (hcol : ∀τ∈H.support, τ.RegularColumns) (v : Fin m → Fin d → ℝ) (n : ℕ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2)
      (selectedCollisionPolynomial sel (actualFreshSourcePrimitivePolynomial H n)) =
        forcingPrimitive (boundaryInitialOf H (fun τ => selectedNative sel τ v))
          (boundaryForcingOf H (fun τ => selectedNative sel τ v)) n := by
  induction n with
  | zero =>
    simp only [actualFreshSourcePrimitivePolynomial, forcingPrimitive_zero, map_neg,
      selectedCollisionPolynomial_eval_framed sel H hrow hcol, boundaryInitialOf]
  | succ n ih =>
    change evalPolyMatrix (fun rc => v rc.1 rc.2)
      (selectedCollisionPolynomial sel (actualFreshSourceForcingPolynomial H n-
        actualFreshSourcePrimitivePolynomial H n)) = _
    rw [map_sub, map_sub, selectedCollisionPolynomial_eval_actualForcing sel H hrow hcol v n,
      ih, forcingPrimitive_succ]

noncomputable def selectedPolynomialRawResponse (sel : Fin d × Fin d → Fin d)
    (P : ℕ → PolyMat (Fin m×Fin d) d) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  evalPolyMatrix (fun rc => v rc.1 rc.2)
    (∑j∈Finset.range (T+1), (-1 : ℝ)^j •
      aeval offdiagConstraintPoly (rawMPPrimitivePolynomial γ (T-j)) (selectedCollisionPolynomial sel (P j)))

/-- The new polynomial response is the original native single-hit branch
with its literal initial/later profiles, root coefficients and endpoints. -/
theorem selectedPolynomialRawResponse_eq_native (sel : Fin d × Fin d → Fin d)
    (H : FramedCombination) (hrow : ∀τ∈H.support, τ.DegreeFourRows)
    (hcol : ∀τ∈H.support, τ.RegularColumns) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    selectedPolynomialRawResponse sel (actualFreshSourcePrimitivePolynomial H) v γ T =
      nativeFreshResponse H v γ T (fun τ => selectedNative sel τ v) := by
  simp only [selectedPolynomialRawResponse, map_sum, map_smul, eval_offdiagConstraintPoly_aeval,
    selectedCollisionPolynomial_eval_actualPrimitive sel H hrow hcol, nativeFreshResponse,
    rawPrimitiveConvolution]

noncomputable def principalResponse (sel : Fin d × Fin d → Fin d)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  selectedPolynomialRawResponse sel (fun j => -stemSourcePolynomial H j) v γ T

noncomputable def finiteDefectResponse (sel : Fin d × Fin d → Fin d)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  selectedPolynomialRawResponse sel (signedRootReturnDefectPrefix H) v γ T

theorem selected_native_response_eq_principal_add_finite_defect (sel : Fin d × Fin d → Fin d)
    (H : FramedCombination) (hrow : ∀τ∈H.support, τ.DegreeFourRows)
    (hcol : ∀τ∈H.support, τ.RegularColumns) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    nativeFreshResponse H v γ T (fun τ => selectedNative sel τ v) =
      principalResponse sel H v γ T + finiteDefectResponse sel H v γ T := by
  rw [←selectedPolynomialRawResponse_eq_native sel H hrow hcol]
  simp only [selectedPolynomialRawResponse, principalResponse, finiteDefectResponse,
    actualFreshSourcePrimitivePolynomial_eq_stem_and_finite_defect,
    map_add, smul_add, Finset.sum_add_distrib]

theorem singleARaw_eq_principal_add_finite_defect
    (H : FramedCombination) (hrow : ∀τ∈H.support, τ.DegreeFourRows)
    (hcol : ∀τ∈H.support, τ.RegularColumns) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    singleARaw H v γ T = principalResponse Prod.fst H v γ T + finiteDefectResponse Prod.fst H v γ T := by
  simpa only [selectedNative_fst, singleARaw] using
    selected_native_response_eq_principal_add_finite_defect Prod.fst H hrow hcol v γ T

theorem singleBRaw_eq_principal_add_finite_defect
    (H : FramedCombination) (hrow : ∀τ∈H.support, τ.DegreeFourRows)
    (hcol : ∀τ∈H.support, τ.RegularColumns) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    singleBRaw H v γ T = principalResponse Prod.snd H v γ T + finiteDefectResponse Prod.snd H v γ T := by
  simpa only [selectedNative_snd, singleBRaw] using
    selected_native_response_eq_principal_add_finite_defect Prod.snd H hrow hcol v γ T

theorem selected_signedPrefix_eq_forcingPrimitive (sel : Fin d × Fin d → Fin d)
    (H : FramedCombination) (j : ℕ) :
    selectedCollisionPolynomial (m:=m) sel (signedRootReturnDefectPrefix H j) =
      forcingPrimitive 0 (fun i => -selectedCollisionPolynomial sel (rootReturnDefectPolynomial H i)) j := by
  induction j with
  | zero => simp only [signedRootReturnDefectPrefix_zero, map_zero, forcingPrimitive_zero]
  | succ j ih =>
    rw [signedRootReturnDefectPrefix_succ, map_sub, map_neg, ih, forcingPrimitive_succ]

/-- Exact finite-defect prefix response. The alternating signs collapse
before any absolute values, and all genuine raw receivers remain. -/
theorem finiteDefectResponse_eq_prefix_raw_responses (sel : Fin d × Fin d → Fin d)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    finiteDefectResponse sel H v γ T =
      ∑M∈Finset.range T, rawPrimitiveConvolution v γ
        (fun i => evalPolyMatrix (fun rc => v rc.1 rc.2)
          (selectedCollisionPolynomial sel (rootReturnDefectPolynomial H i))) M := by
  cases T with
  | zero =>
    simp [finiteDefectResponse, selectedPolynomialRawResponse, signedRootReturnDefectPrefix_zero]
  | succ N =>
    unfold finiteDefectResponse selectedPolynomialRawResponse
    simp_rw [selected_signedPrefix_eq_forcingPrimitive]
    rw [polynomial_forcing_response_eq_raw_prefix offdiagConstraintPoly
      (fun j => rawMPPrimitivePolynomial γ j)
      (fun i => selectedCollisionPolynomial sel (rootReturnDefectPolynomial H i)) N]
    simp only [map_sum, map_smul, eval_offdiagConstraintPoly_aeval, rawPrimitiveConvolution]

/-- A fixed-square root-return defect stays a scalar times the SAME
signed selected native source, after applying its exact coordinate gate. -/
theorem selected_rootDefect_squareSlice (sel : Fin d × Fin d → Fin d)
    (H : FramedCombination) (hrow : ∀τ∈H.support, τ.DegreeFourRows)
    (hcol : ∀τ∈H.support, τ.RegularColumns) (n i : ℕ) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2)
      (selectedCollisionPolynomial sel (rootReturnDefectPolynomial (framedSquareSlice H n) i)) =
      (rootReturnCoefficientAt d n i-1) •
        evalPolyMatrix (fun rc => v rc.1 rc.2)
          (selectedCollisionPolynomial sel (stemSourcePolynomial (framedSquareSlice H n) i)) := by
  rw [rootReturnDefectPolynomial_squareSlice H hrow hcol n i, map_smul, map_smul]

/-- The full finite-defect response retains its actual scalar coefficients
inside each same-source raw response, before any absolute value is taken. -/
theorem finiteDefectResponse_squareSlice_eq_weighted_prefix
    (sel : Fin d × Fin d → Fin d) (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (hcol : ∀τ∈H.support, τ.RegularColumns)
    (n : ℕ) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    finiteDefectResponse sel (framedSquareSlice H n) v γ T =
      ∑M∈Finset.range T, rawPrimitiveConvolution v γ
        (fun i => (rootReturnCoefficientAt d n i-1) •
          evalPolyMatrix (fun rc => v rc.1 rc.2)
            (selectedCollisionPolynomial sel (stemSourcePolynomial (framedSquareSlice H n) i))) M := by
  rw [finiteDefectResponse_eq_prefix_raw_responses]
  simp only [selected_rootDefect_squareSlice sel H hrow hcol n]

/-- The actual selected finite-defect component has a literal d^-32
factor in its fixed32 moment integrand. No source moment bound is assumed. -/
theorem selected_rootDefect_squareSlice_frob_sixteen_le
    (sel : Fin d × Fin d → Fin d) (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (hcol : ∀τ∈H.support, τ.RegularColumns)
    (n i : ℕ) (hcapacity : 2*(n+i)+2 ≤ d) (v : Fin m → Fin d → ℝ) :
    let D := evalPolyMatrix (fun rc => v rc.1 rc.2)
      (selectedCollisionPolynomial sel (rootReturnDefectPolynomial (framedSquareSlice H n) i))
    let S := evalPolyMatrix (fun rc => v rc.1 rc.2)
      (selectedCollisionPolynomial sel (stemSourcePolynomial (framedSquareSlice H n) i))
    frobInner D D^16 ≤ ((4*(n+i : ℕ)+3 : ℝ)/(d : ℝ))^32 * frobInner S S^16 := by
  dsimp only
  rw [selected_rootDefect_squareSlice sel H hrow hcol n i v, frob_smul_self, mul_pow]
  have hδ := abs_rootReturnCoefficientAt_sub_one_le n i hcapacity
  have hsq := pow_le_pow_left₀ (abs_nonneg (rootReturnCoefficientAt d n i-1)) hδ 2
  rw [sq_abs] at hsq
  have hp := pow_le_pow_left₀ (sq_nonneg (rootReturnCoefficientAt d n i-1)) hsq 16
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [←pow_mul, show (2 : ℕ)*16=32 by norm_num] using hp

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
