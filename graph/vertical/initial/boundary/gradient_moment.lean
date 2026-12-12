import graph.vertical.initial.boundary.gradient
import graph.vertical.initial.derivative.divergence
import graph.vertical.gaussian.cubic_tensor_moment

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option maxRecDepth 8192

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  GaussianPolynomialEnergy GaussianMehler MPInsertion.GaussianIBP HomogeneousSourceSlices
  HorizontalSpaceSupport UsedBoundaryMoments CompressedLiftGram
variable {d m Dv T : ℕ}

private theorem tensor_source_coefficient (x y z : ℝ) :
    (1024*z^5*(4*x)^4)^16*(z^17*(4*y)^32) = z^97*(2048*x^2*y)^32 := by
  ring

/-- All four derivatives are taken on one copy of the original source. -/
theorem expectation_initialBoundaryGradientThirdTensor_squareSlice_sixteen_le
    (hd : 0< d) (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2)
    (n : ℕ) (hn : n≤ Dv) :
    expectation d m (hilbertEnergyPolynomial (initialBoundaryGradientThirdTensorField
      (fun ij : Fin d×Fin d=>framedPolynomial d m (framedSquareSlice H n) ij.1 ij.2))^16)≤
      (d : ℝ)^97*(4096*(Dv+1 : ℝ)^2*(A*4^Dv))^32 := by
  let G:=framedSquareSlice H n
  let K : Fin d×Fin d→ SamplePoly d m:=fun ij=>framedPolynomial d m G ij.1 ij.2
  have hgrammar : ∀τ∈G.support,ProperHorizontalShape τ :=
    fun τ hτ=>horizontalSpace_support hH τ (framedSquareSlice_support_subset H n hτ)
  have hK (ij : Fin d×Fin d) : K ij∈chaosSubmodule d (4*n) := by
    simpa only [K,G,sourceMap_none,sourceDepthCost,Nat.add_zero] using
      sourceMap_squareSlice_chaos H (horizontalSpace_support hH) n none ij.1 ij.2
  have hs:=integral_sourceMap_frob16_of_support_le (T:=T) hd G hgrammar
    (fun v=>evaluate_framedSquareSlice_isSymm v H hH n)
    (fun τ hτ=>hsize τ (framedSquareSlice_support_subset H n hτ)) hA
    ((framedSquareSlice_l1_le H n).trans hL1) hγ hγ1 hcal hsmall none (by simp)
  have hs' : expectation d m (hilbertEnergyPolynomial K^16)≤
      (d : ℝ)^17*(4*(A*4^Dv))^32 := by
    simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,hilbertEnergyPolynomial,
      map_pow,map_sum,Fintype.sum_prod_type,sourceMap_none,K,framedPolynomial_eval,
      frobInner_eq_sum,pow_two,map_mul] using hs
  have hh:=initialBoundaryGradientThirdTensor_moment_le hd (4*n) K hK 16
  push_cast at hh
  apply (hh.trans (mul_le_mul_of_nonneg_left hs' (by positivity))).trans
  have hdegree : (4*n+1 : ℝ)≤4*(Dv+1 : ℝ) := by
    have hnR : (n : ℝ)≤ Dv := by exact_mod_cast hn
    linarith only [hnR]
  have hcoeff : (1024*(d : ℝ)^5*(4*n+1 : ℝ)^4)^16 ≤
      (1024*(d : ℝ)^5*(4*(Dv+1 : ℝ))^4)^16 := by gcongr
  apply (mul_le_mul_of_nonneg_right hcoeff (by positivity : 0≤(d : ℝ)^17*(4*(A*4^Dv))^32)).trans
  calc
    _=(d : ℝ)^97*(2048*(Dv+1 : ℝ)^2*(A*4^Dv))^32 := tensor_source_coefficient _ _ _
    _≤_ := by gcongr; norm_num

private theorem initialBoundaryGradientThirdTensorField_sum {I : Type*}
    (s : Finset I) (K : I → Fin d×Fin d→ SamplePoly d m) :
    initialBoundaryGradientThirdTensorField (∑n∈s,K n)=
      ∑n∈s,initialBoundaryGradientThirdTensorField (K n) := by
  funext z
  simp only [initialBoundaryGradientThirdTensorField,initialBoundaryGradientThirdTensor,
    initialBoundaryGradient,Finset.sum_apply,map_sum,map_add]
  simp only [←Finset.sum_add_distrib]
  rw [Finset.sum_comm]

/-- High moment of the actual signed source tensor, with only polynomial
source-degree cost and no repetition of the source for each sample row. -/
theorem expectation_initialBoundaryGradientThirdTensor_sixteen_le
    (hd : 0< d) (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2) :
    expectation d m (hilbertEnergyPolynomial (initialBoundaryGradientThirdTensorField
      (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2))^16)≤
      (d : ℝ)^97*(4096*(Dv+1 : ℝ)^3*(A*4^Dv))^32 := by
  let K (G : FramedCombination) : Fin d×Fin d→ SamplePoly d m :=
    fun ij=>framedPolynomial d m G ij.1 ij.2
  let J := Fin m×(Fin d×(Fin d×(Fin d×Fin d)))
  let P (G : FramedCombination) : J→ SamplePoly d m :=initialBoundaryGradientThirdTensorField (K G)
  let R : ℝ:=4096*(Dv+1 : ℝ)^2*(A*4^Dv)
  have hS : ∀τ∈H.support,τ.squares≤ Dv := by
    intro τ hτ
    have hv:=hsize τ hτ
    change τ.squares+(τ.interior+2)≤ Dv at hv
    omega
  have hKsum : K H=∑n∈Finset.range (Dv+1),K (framedSquareSlice H n) := by
    have hh:=congrArg (fun G : FramedCombination=>framedPolynomial d m G)
      (sum_framedSquareSlice H Dv hS)
    funext ij
    simpa only [K,framedPolynomial,map_sum,Matrix.sum_apply,Finset.sum_apply] using
      (congrArg (fun M=>M ij.1 ij.2) hh).symm
  have hPsum : P H=∑n∈Finset.range (Dv+1),P (framedSquareSlice H n) := by
    dsimp only [P]
    rw [hKsum,initialBoundaryGradientThirdTensorField_sum]
  have hi (n : ℕ) (_hn : n∈Finset.range (Dv+1)) :
      Integrable (fun v : Fin m → Fin d → ℝ=>
        (∑z : J,(MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) z))^2)^16)
        (gaussianSample d m) := by
    apply (integrable_eval (hilbertEnergyPolynomial (P (framedSquareSlice H n))^16)).congr
    exact Filter.Eventually.of_forall (fun v=>by simp only [map_pow,hilbertEnergyPolynomial,map_sum])
  have hMom (n : ℕ) (hn : n∈Finset.range (Dv+1)) :
      (∫v : Fin m → Fin d → ℝ,
        (∑z : J,(MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) z))^2)^16
          ∂gaussianSample d m)≤(d : ℝ)^97*R^32 := by
    have hh:=expectation_initialBoundaryGradientThirdTensor_squareSlice_sixteen_le hd H hH hsize
      hA hL1 hγ hγ1 hcal hsmall n (by have hn':=Finset.mem_range.mp hn;omega)
    simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,map_pow,hilbertEnergyPolynomial,
      map_sum,P,K,R] using hh
  have hs:=integral_hilbert_sum_sixteen_le (gaussianSample d m) (Finset.range (Dv+1))
    (fun n v (z : J)=>MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) z))
    ((d : ℝ)^97) R
  have hh:=hs (by intro n hn; exact hi n hn) (by intro n hn; exact hMom n hn)
  have hEval (v : Fin m → Fin d → ℝ) (z : J) :
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P H z)=
        ∑n∈Finset.range (Dv+1),
          MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) z) := by
    rw [hPsum]
    simp only [Finset.sum_apply,map_sum]
  simp only [expectation,LinearMap.coe_mk,AddHom.coe_mk,map_pow,hilbertEnergyPolynomial,map_sum]
  change (∫v : Fin m→ Fin d→ℝ,(∑z : J,
    (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P H z))^2)^16 ∂gaussianSample d m) ≤ _
  simp_rw [hEval]
  apply hh.trans_eq
  have hR : ((Finset.range (Dv+1)).card : ℝ)*R=
      4096*(Dv+1 : ℝ)^3*(A*4^Dv) := by
    rw [Finset.card_range]
    push_cast
    dsimp only [R]
    ring
  rw [hR]

theorem integrable_initialBoundaryGradientTotalTensorEnergy_pow
    (H : FramedCombination) (q : ℕ) :
    Integrable (fun v : Fin m→ Fin d→ℝ => initialBoundaryGradientTotalTensorEnergy H v^q)
      (gaussianSample d m) := by
  have hh := integrable_eval (hilbertEnergyPolynomial (initialBoundaryGradientThirdTensorField
    (fun ij : Fin d×Fin d => framedPolynomial d m H ij.1 ij.2))^q)
  simpa only [map_pow,←initialBoundaryGradientTotalTensorEnergy_eq_eval] using hh

theorem integral_initialBoundaryGradientTotalTensorEnergy_sixteen_le
    (hd : 0< d) (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2) :
    (∫v : Fin m→ Fin d→ℝ,initialBoundaryGradientTotalTensorEnergy H v^16
      ∂gaussianSample d m) ≤
      (d : ℝ)^97*(4096*(Dv+1 : ℝ)^3*(A*4^Dv))^32 := by
  have hh := expectation_initialBoundaryGradientThirdTensor_sixteen_le hd H hH hsize
    hA hL1 hγ hγ1 hcal hsmall
  simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,map_pow,
    ←initialBoundaryGradientTotalTensorEnergy_eq_eval] using hh

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP HorizontalSpaceSupport
variable {d m : ℕ}

theorem initialSourceBoundaryGradient_update_eq_cubic
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m→ Fin d→ℝ) (r : Fin m) (i : Fin d) (x : Fin d→ℝ) :
    initialSourceBoundaryGradient H (Function.update v r x) r i=
      (1/6 : ℝ)*(∑a : Fin d,∑b : Fin d,∑c : Fin d,
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) (initialSourceBoundaryGradientThirdTensor H r i a b c)*
          cubicHermiteFeature d x a b c) := by
  let P:=initialBoundaryGradient (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2) r i
  have hpoly : freezeOtherSampleRows v r P=
      (1/6 : ℝ) • ∑a : Fin d,∑b : Fin d,∑c : Fin d,
        creationOperator d (r,a) (creationOperator d (r,b) (creationOperator d (r,c)
          (MvPolynomial.C (MvPolynomial.eval (fun rc=>v rc.1 rc.2)
            (initialSourceBoundaryGradientThirdTensor H r i a b c))))) := by
    dsimp only [P]
    rw [initialBoundaryGradient_eq_third_creation_tensor H hH r i]
    simp only [map_smul,map_sum,freezeOtherSampleRows_creation,
      freeze_initialSourceBoundaryGradientThirdTensor_eq_C H hH]
  have hh:=congrArg (MvPolynomial.eval (fun rc : Fin m×Fin d=>x rc.2)) hpoly
  rw [freezeOtherSampleRows_eval v (fun _=>x) r P] at hh
  have he : (fun rc : Fin m×Fin d=>if rc.1=r then x rc.2 else v rc.1 rc.2)=
      (fun rc=>Function.update v r x rc.1 rc.2) := by
    funext rc
    by_cases h : rc.1=r
    · simp only [h,ite_true,Function.update_self]
    · simp only [ite_eq_right h,Function.update_of_ne h]
  rw [he] at hh
  have hf (a b c : Fin d) :
      cubicHermiteFeature d (fun rc : Fin m×Fin d=>x rc.2) (r,a) (r,b) (r,c)=
        cubicHermiteFeature d x a b c := by
    unfold cubicHermiteFeature
    simp only [Prod.mk.injEq,true_and]
    split_ifs <;> rfl
  simp only [MvPolynomial.smul_eval,map_sum,eval_creation_triple_C,hf] at hh
  exact hh

theorem measurable_initialSourceBoundaryGradient_update
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m→ Fin d→ℝ) (r : Fin m) (i : Fin d) :
    Measurable (fun x : Fin d→ℝ=>initialSourceBoundaryGradient H (Function.update v r x) r i) := by
  have he : (fun x : Fin d→ℝ=>initialSourceBoundaryGradient H (Function.update v r x) r i)=
      (fun x=>(1/6 : ℝ)*(∑a : Fin d,∑b : Fin d,∑c : Fin d,
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) (initialSourceBoundaryGradientThirdTensor H r i a b c)*
          cubicHermiteFeature d x a b c)) :=
    funext (initialSourceBoundaryGradient_update_eq_cubic H hH v r i)
  rw [he]
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro a _
  apply Finset.measurable_sum
  intro b _
  apply Finset.measurable_sum
  intro c _
  apply Measurable.const_mul
  unfold cubicHermiteFeature
  split_ifs <;> fun_prop

private theorem conditional_cubic_fourth
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m→ Fin d→ℝ) (r : Fin m) (i : Fin d) :
    Integrable (fun x : Fin d→ℝ=>initialSourceBoundaryGradient H (Function.update v r x) r i^4)
        (gaussianPoint d) ∧
      (∫x : Fin d→ℝ,initialSourceBoundaryGradient H (Function.update v r x) r i^4 ∂gaussianPoint d)≤
        (3072/(d : ℝ)^3*initialBoundaryGradientTensorEnergy H v r i)^2 := by
  let T : PUnit.{1}→ Fin d→ Fin d→ Fin d→ℝ :=fun _ a b c=>
    MvPolynomial.eval (fun rc=>v rc.1 rc.2) (initialSourceBoundaryGradientThirdTensor H r i a b c)
  let p (x : Fin d→ℝ) : ℝ:=cubicTensorValue d T x PUnit.unit
  have hpoint (x : Fin d→ℝ) :
      initialSourceBoundaryGradient H (Function.update v r x) r i=(1/6 : ℝ)*p x := by
    exact initialSourceBoundaryGradient_update_eq_cubic H hH v r i x
  have hfun : (fun x : Fin d→ℝ=>(∑j : PUnit.{1},(cubicTensorValue d T x j)^2)^2)=
      (fun x=>p x^4) := by
    funext x
    simp only [Fintype.sum_unique,←pow_mul]
    rfl
  have hT : (∑j : PUnit.{1},∑a : Fin d,∑b : Fin d,∑c : Fin d,T j a b c^2)=
      initialBoundaryGradientTensorEnergy H v r i := by
    simp only [Fintype.sum_unique,T,initialBoundaryGradientTensorEnergy]
  have hi:=integrable_gaussianPoint_cubicTensorEnergy_pow T 2
  have hm:=integral_gaussianPoint_cubicTensorEnergy_pow_le T 2
  rw [hfun] at hi hm
  rw [hT] at hm
  have he : (fun x : Fin d→ℝ=>initialSourceBoundaryGradient H (Function.update v r x) r i^4)=
      (fun x=>(1/6 : ℝ)^4*p x^4) := by
    funext x
    rw [hpoint,mul_pow]
  constructor
  · rw [he]
    exact hi.const_mul _
  · rw [he,integral_const_mul]
    apply (mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ)≤(1/6)^4)).trans_eq
    ring

theorem integrable_initialSourceBoundaryGradient_update_fourth
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m→ Fin d→ℝ) (r : Fin m) (i : Fin d) :
    Integrable (fun x : Fin d→ℝ=>initialSourceBoundaryGradient H (Function.update v r x) r i^4)
      (gaussianPoint d) := (conditional_cubic_fourth H hH v r i).1

theorem integral_initialSourceBoundaryGradient_update_fourth_le
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m→ Fin d→ℝ) (r : Fin m) (i : Fin d) :
    (∫x : Fin d→ℝ,initialSourceBoundaryGradient H (Function.update v r x) r i^4 ∂gaussianPoint d)≤
      (3072/(d : ℝ)^3*initialBoundaryGradientTensorEnergy H v r i)^2 :=
  (conditional_cubic_fourth H hH v r i).2

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

