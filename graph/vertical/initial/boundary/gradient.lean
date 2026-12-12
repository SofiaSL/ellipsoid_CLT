import graph.vertical.initial.derivative.divergence
import proof.vertical.long_single_initial_covariance_algebra
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Gradient

This module collects the following parts, each in its own section:

- `gradient_row`
- `gradient_tensor`
-/

/-! ## `gradient_row` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP HorizontalSpaceSupport
  RemainingScaffold.VerticalLong.SingleHitDefect
variable {d m : ℕ}

/-- The derivative of the literal original source sees only its occupied
row component; no occupied replacement of the source field is made. -/
theorem framedPolynomial_pderiv_eq_occupied (H : FramedCombination)
    (hH : H∈horizontalSpace) (r : Fin m) (a i j : Fin d) :
    MvPolynomial.pderiv (r,a) (framedPolynomial d m H i j)=
      MvPolynomial.pderiv (r,a) (signedOccupiedSourceMatrix H r i j) := by
  have hrow : ∀τ∈H.support,τ.DegreeFourRows := fun τ hτ =>
    InitialWrapHermite.degreeFourRows_of_horizontalShape (horizontalSpace_support hH τ hτ)
  have hz := freshSourceLinear_framed_derivative_zero (d:=d) H hrow r a i j
  rw [freshSourceLinear_framed_eq_source_sub_occupied H hrow r,
    Matrix.sub_apply,map_sub] at hz
  exact sub_eq_zero.mp hz

/-- The degree is three in the selected sample row, independently of the
number of other source squares. -/
theorem framedPolynomial_pderiv_row_degree_three (H : FramedCombination)
    (hH : H∈horizontalSpace) (r : Fin m) (a i j : Fin d) :
    rowNumberOperator r (MvPolynomial.pderiv (r,a) (framedPolynomial d m H i j))=
      (3 : ℝ) • MvPolynomial.pderiv (r,a) (framedPolynomial d m H i j) := by
  have hrow : ∀τ∈H.support,τ.DegreeFourRows := fun τ hτ =>
    InitialWrapHermite.degreeFourRows_of_horizontalShape (horizontalSpace_support hH τ hτ)
  rw [framedPolynomial_pderiv_eq_occupied H hH r a i j]
  simpa only [show (4 : ℝ)-1=3 by norm_num] using
    rowNumber_pderiv_eigenvector r (signedOccupiedSourceMatrix H r i j) 4
      (signedOccupiedSourceMatrix_row_degree H hrow r i j) a

theorem initialBoundaryGradient_row_degree_three (H : FramedCombination)
    (hH : H∈horizontalSpace) (r : Fin m) (i : Fin d) :
    rowNumberOperator r (initialBoundaryGradient
      (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2) r i)=
      (3 : ℝ) • initialBoundaryGradient
        (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2) r i := by
  simp only [initialBoundaryGradient,rowNumberOperator_sum,rowNumberOperator_add,
    framedPolynomial_pderiv_row_degree_three H hH,smul_add,Finset.smul_sum]

/-- Boundary nonincidence holds entrywise, before summing any source or
physical boundary labels. -/
theorem proper_source_entry_mixed_boundary_zero (τ : FramedShape)
    (hτ : ProperHorizontalShape τ) (r : Fin m) (i j : Fin d) :
    MvPolynomial.pderiv (r,i) (MvPolynomial.pderiv (r,j)
      (τ.toShape.matrixPolynomial d m i j))=0 := by
  rw [source_matrixPolynomial_eq_label_singles]
  simp only [Matrix.sum_apply,map_sum]
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro c _
  rw [Matrix.single_apply]
  split_ifs with hij
  · rcases hij with ⟨rfl,rfl⟩
    exact proper_sourceLabel_mixed_boundary_zero τ hτ s c r
  · simp only [map_zero]

theorem framedPolynomial_entry_mixed_boundary_zero (H : FramedCombination)
    (hH : H∈horizontalSpace) (r : Fin m) (i j : Fin d) :
    MvPolynomial.pderiv (r,i) (MvPolynomial.pderiv (r,j)
      (framedPolynomial d m H i j))=0 := by
  simp only [framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum,
    Matrix.sum_apply,Matrix.smul_apply,map_sum,Derivation.map_smul]
  apply Finset.sum_eq_zero
  intro τ hτ
  rw [proper_source_entry_mixed_boundary_zero τ (horizontalSpace_support hH τ hτ) r i j,
    smul_zero]

/-- Each output coordinate of the actual row gradient omits its own
Gaussian input coordinate. This is stronger than vanishing total divergence. -/
theorem initialBoundaryGradient_pderiv_self_zero (H : FramedCombination)
    (hH : H∈horizontalSpace) (r : Fin m) (i : Fin d) :
    MvPolynomial.pderiv (r,i) (initialBoundaryGradient
      (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2) r i)=0 := by
  simp only [initialBoundaryGradient,map_sum,map_add]
  apply Finset.sum_eq_zero
  intro j _
  rw [framedPolynomial_entry_mixed_boundary_zero H hH r i j]
  rw [pderiv_comm (r,i) (r,j),framedPolynomial_entry_mixed_boundary_zero H hH r j i]
  exact add_zero _

theorem initialDerivativeCoordinatesPolynomial_eq_boundaryGradient_mul
    (H : FramedCombination) (hH : H∈horizontalSpace) (r : Fin m) :
    initialDerivativeCoordinatesPolynomial
      (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2) r=
      (d : ℝ)⁻¹ • ∑i : Fin d,MvPolynomial.X (r,i)*initialBoundaryGradient
        (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2) r i := by
  rw [initialDerivativeCoordinatesPolynomial_eq_divergence]
  simp only [initialDerivativeDivergenceField,rowField_divergence,
    creationOperator,LinearMap.coe_mk,AddHom.coe_mk,
    initialBoundaryGradient_pderiv_self_zero H hH,smul_zero,sub_zero]

theorem sourceDerivativeInitialCoordinates_eq_boundaryGradient_eval
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m→ Fin d→ℝ) (r : Fin m) :
    sourceDerivativeInitialCoordinates H v r=
      -(d : ℝ)⁻¹ * ∑i : Fin d,v r i * MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (initialBoundaryGradient
          (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2) r i) := by
  rw [sourceDerivativeInitialCoordinates_eq_creation_eval H hH v r,
    initialDerivativeCoordinatesPolynomial_eq_boundaryGradient_mul H hH r]
  simp only [MvPolynomial.smul_eval,map_sum,map_mul,MvPolynomial.eval_X,neg_mul]

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment GaussianGraphChaos MPInsertion.GaussianIBP HorizontalSpaceSupport
  RemainingScaffold.VerticalLong.SingleHitDefect
variable {d m : ℕ}

/-- Retain one entire Gaussian row and freeze every other original row. -/
noncomputable def freezeOtherSampleRows (v : Fin m→ Fin d→ℝ) (r : Fin m) :
    SamplePoly d m→ₐ[ℝ]SamplePoly d m :=
  MvPolynomial.bind₁ (fun rc : Fin m×Fin d=>
    if rc.1=r then MvPolynomial.X rc else MvPolynomial.C (v rc.1 rc.2))

theorem freezeOtherSampleRows_eval (v w : Fin m→ Fin d→ℝ) (r : Fin m)
    (P : SamplePoly d m) :
    MvPolynomial.eval (fun rc=>w rc.1 rc.2) (freezeOtherSampleRows v r P)=
      MvPolynomial.eval (fun rc=>if rc.1=r then w rc.1 rc.2 else v rc.1 rc.2) P := by
  change MvPolynomial.eval₂Hom (RingHom.id ℝ) (fun rc : Fin m×Fin d=>w rc.1 rc.2)
    (MvPolynomial.bind₁ _ P)=_
  rw [MvPolynomial.eval₂Hom_bind₁]
  simp only [apply_ite,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',RingHom.id_apply]
  rfl

theorem freezeOtherSampleRows_X (v : Fin m→ Fin d→ℝ) (r s : Fin m) (a : Fin d) :
    freezeOtherSampleRows v r (MvPolynomial.X (s,a))=
      if s=r then MvPolynomial.X (s,a) else MvPolynomial.C (v s a) := by
  simp only [freezeOtherSampleRows,MvPolynomial.bind₁_X_right]

theorem freezeOtherSampleRows_aeval (v : Fin m→ Fin d→ℝ) (r s : Fin m)
    (a : Fin d) (p : ℝ[X]) :
    freezeOtherSampleRows v r (aeval (MvPolynomial.X (s,a) : SamplePoly d m) p)=
      if s=r then aeval (MvPolynomial.X (s,a)) p else MvPolynomial.C (p.eval (v s a)) := by
  rw [←Polynomial.aeval_algHom_apply,freezeOtherSampleRows_X]
  by_cases h : s=r
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]
    exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (v s a) p

theorem freezeOtherSampleRows_pderiv (v : Fin m→ Fin d→ℝ) (r : Fin m)
    (a : Fin d) (P : SamplePoly d m) :
    freezeOtherSampleRows v r (MvPolynomial.pderiv (r,a) P)=
      MvPolynomial.pderiv (r,a) (freezeOtherSampleRows v r P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.pderiv_C,map_zero,freezeOtherSampleRows,
      MvPolynomial.bind₁_C_right,MvPolynomial.pderiv_C]
  | add P Q hP hQ => simp only [map_add,hP,hQ]
  | mul_X P rc hP =>
    rcases rc with ⟨s,b⟩
    simp only [MvPolynomial.pderiv_mul,map_add,map_mul,hP,freezeOtherSampleRows_X]
    by_cases hsr : s=r
    · subst s
      simp only [ite_true,MvPolynomial.pderiv_X,Pi.single_apply]
      split_ifs <;> simp only [map_one,map_zero]
    · have hne : (s,b)≠(r,a) := fun h=>hsr (congrArg Prod.fst h)
      simp only [ite_eq_right hsr,MvPolynomial.pderiv_C,
        MvPolynomial.pderiv_X_of_ne hne,map_zero,mul_zero,add_zero]

/-- Once the other rows are fixed, every occupied original source labeling
is a genuine fourth chaos polynomial, not just a polynomial of bounded degree. -/
theorem freeze_sourceLabel_mem_fourth_chaos (v : Fin m→ Fin d→ℝ)
    (τ : FramedShape) (hτ : τ.DegreeFourRows)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) (q : Fin τ.squares) :
    freezeOtherSampleRows v (s q) (sourceLabelPolynomial τ s c)∈chaosSubmodule d 4 := by
  let B : ℝ := ∏q'∈Finset.univ.erase q,∏e : Fin (τ.interior+2),
    (sampleHermite d (τ.edge q' e)).eval (v (s q') (c e))
  let R : SamplePoly d m := ∏e : Fin (τ.interior+2),
    aeval (MvPolynomial.X (s q,c e) : SamplePoly d m) (sampleHermite d (τ.edge q e))
  have he : freezeOtherSampleRows v (s q) (sourceLabelPolynomial τ s c)=B • R := by
    unfold sourceLabelPolynomial
    rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q),map_mul]
    have hfirst : freezeOtherSampleRows v (s q)
        (∏e : Fin (τ.interior+2),aeval (MvPolynomial.X (s q,c e) : SamplePoly d m)
          (sampleHermite d (τ.edge q e)))=R := by
      simp only [map_prod,freezeOtherSampleRows_aeval,ite_true,R]
    rw [hfirst]
    have hrest : freezeOtherSampleRows v (s q)
        (∏q'∈Finset.univ.erase q,∏e : Fin (τ.interior+2),
          aeval (MvPolynomial.X (s q',c e) : SamplePoly d m) (sampleHermite d (τ.edge q' e)))=
        MvPolynomial.C B := by
      simp only [map_prod,B]
      apply Finset.prod_congr rfl
      intro q' hq'
      have hne : s q'≠s q := fun h=>(Finset.mem_erase.mp hq').1 (s.injective h)
      simp only [freezeOtherSampleRows_aeval,ite_eq_right hne]
    rw [hrest,MvPolynomial.smul_eq_C_mul,mul_comm]
  rw [he]
  apply Submodule.smul_mem
  let label : Fin (τ.interior+2) ↪ Fin m×Fin d :=
    ⟨fun e=>(s q,c e),fun a b h=>c.injective (congrArg Prod.snd h)⟩
  have hr:=injective_hermite_product_mem_chaosSubmodule d label (fun e=>τ.edge q e)
  have hdegree : (∑e : Fin (τ.interior+2),τ.edge q e)=4 := hτ q q.isLt
  change R∈chaosSubmodule d (∑e : Fin (τ.interior+2),τ.edge q e) at hr
  rw [hdegree] at hr
  exact hr

theorem freeze_signedOccupiedSourceMatrix_mem_fourth_chaos
    (v : Fin m→ Fin d→ℝ) (H : FramedCombination) (hH : H∈horizontalSpace)
    (r : Fin m) (i j : Fin d) :
    freezeOtherSampleRows v r (signedOccupiedSourceMatrix H r i j)∈chaosSubmodule d 4 := by
  simp only [signedOccupiedSourceMatrix,occupiedSourceMatrixPolynomial,
    Matrix.sum_apply,Matrix.smul_apply,map_sum,map_smul]
  apply Submodule.sum_mem
  intro τ hτ
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro s _
  split_ifs with hr
  · obtain ⟨q,rfl⟩:=hr
    simp only [Matrix.sum_apply,map_sum]
    apply Submodule.sum_mem
    intro c _
    rw [Matrix.single_apply]
    split_ifs
    · exact freeze_sourceLabel_mem_fourth_chaos v τ
        (InitialWrapHermite.degreeFourRows_of_horizontalShape (horizontalSpace_support hH τ hτ)) s c q
    · simp only [map_zero]
      exact Submodule.zero_mem _
  · simp only [Matrix.zero_apply,map_zero]
    exact Submodule.zero_mem _

/-- The literal signed contracted gradient becomes an actual degree-three
Gaussian chaos after freezing the other source rows. -/
theorem freeze_initialBoundaryGradient_mem_third_chaos
    (v : Fin m→ Fin d→ℝ) (H : FramedCombination) (hH : H∈horizontalSpace)
    (r : Fin m) (i : Fin d) :
    freezeOtherSampleRows v r (initialBoundaryGradient
      (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2) r i)∈chaosSubmodule d 3 := by
  simp only [initialBoundaryGradient,map_sum,map_add]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.add_mem
  · rw [framedPolynomial_pderiv_eq_occupied H hH r j i j,freezeOtherSampleRows_pderiv]
    exact pderiv_mem_chaosSubmodule d 4 _
      (freeze_signedOccupiedSourceMatrix_mem_fourth_chaos v H hH r i j) (r,j)
  · rw [framedPolynomial_pderiv_eq_occupied H hH r j j i,freezeOtherSampleRows_pderiv]
    exact pderiv_mem_chaosSubmodule d 4 _
      (freeze_signedOccupiedSourceMatrix_mem_fourth_chaos v H hH r j i) (r,j)

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `gradient_tensor` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP HorizontalSpaceSupport
variable {d m : ℕ}

noncomputable def gradientFamily {A : Type*} (P : A→ SamplePoly d m) :
    (Fin m×Fin d)×A→ SamplePoly d m :=fun z=>MvPolynomial.pderiv z.1 (P z.2)

noncomputable def fourthGradientFamily {A : Type*} (P : A→ SamplePoly d m) :=
  gradientFamily (gradientFamily (gradientFamily (gradientFamily P)))

theorem hilbertEnergy_gradientFamily {A : Type*} [Fintype A] (P : A→ SamplePoly d m) :
    hilbertEnergyPolynomial (gradientFamily P)=gradientEnergyPolynomial P := by
  simp only [hilbertEnergyPolynomial,gradientFamily,gradientEnergyPolynomial]
  rw [Fintype.sum_prod_type,Finset.sum_comm]

theorem gradientFamily_mem_chaos {A : Type*} (D : ℕ) (P : A→ SamplePoly d m)
    (hP : ∀a,P a∈chaosSubmodule d D) (z : (Fin m×Fin d)×A) :
    gradientFamily P z∈chaosSubmodule d (D-1) :=
  pderiv_mem_chaosSubmodule d D (P z.2) (hP z.2) z.1

theorem fourthGradientFamily_moment_le {A : Type} [Fintype A]
    (hd : 0< d) (D : ℕ) (P : A→ SamplePoly d m)
    (hP : ∀a,P a∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (fourthGradientFamily P)^q)≤
      ((4*(d : ℝ)*(D+1 : ℝ))^4)^q*expectation d m (hilbertEnergyPolynomial P^q) := by
  let C : ℝ:=4*(d : ℝ)*(D+1 : ℝ)
  have hC : 0≤ C := by dsimp only [C]; positivity
  have hstep {B : Type} [Fintype B] (L : ℕ) (hLD : L≤ D)
      (Q : B→ SamplePoly d m) (hQ : ∀b,Q b∈chaosSubmodule d L) :
      expectation d m (hilbertEnergyPolynomial (gradientFamily Q)^q)≤
        C^q*expectation d m (hilbertEnergyPolynomial Q^q) := by
    rw [hilbertEnergy_gradientFamily]
    apply (gradient_chaos_moment_le hd L Q hQ q).trans
    apply mul_le_mul_of_nonneg_right _ (by
      apply expectation_nonneg
      intro v
      simp only [map_pow,hilbertEnergyPolynomial,map_sum]
      positivity)
    apply pow_le_pow_left₀ (by positivity)
    dsimp only [C]
    gcongr
  have h1:=hstep (B:=A) D le_rfl P hP
  have hP1:=gradientFamily_mem_chaos D P hP
  have h2:=hstep (D-1) (by omega) (gradientFamily P) hP1
  have hP2:=gradientFamily_mem_chaos (D-1) (gradientFamily P) hP1
  have h3:=hstep (D-1-1) (by omega) (gradientFamily (gradientFamily P)) hP2
  have hP3:=gradientFamily_mem_chaos (D-1-1) (gradientFamily (gradientFamily P)) hP2
  have h4:=hstep (D-1-1-1) (by omega)
    (gradientFamily (gradientFamily (gradientFamily P))) hP3
  apply (h4.trans (mul_le_mul_of_nonneg_left
    (h3.trans (mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left h1 (pow_nonneg hC q)))
      (pow_nonneg hC q))) (pow_nonneg hC q))).trans_eq
  change C^q*(C^q*(C^q*(C^q*expectation d m (hilbertEnergyPolynomial P^q))))=
    (C^4)^q*expectation d m (hilbertEnergyPolynomial P^q)
  rw [←pow_mul,show 4*q=q+q+q+q by omega]
  simp only [pow_add,mul_assoc]

/-- The actual coefficient tensor before the fixed factor1/6 in the cubic
Hermite reconstruction. All three derivatives are in the selected row. -/
noncomputable def initialBoundaryGradientThirdTensor
    (K : Fin d×Fin d→ SamplePoly d m) (r : Fin m) (i a b c : Fin d) : SamplePoly d m :=
  MvPolynomial.pderiv (r,c) (MvPolynomial.pderiv (r,b)
    (MvPolynomial.pderiv (r,a) (initialBoundaryGradient K r i)))

noncomputable def initialBoundaryGradientThirdTensorField
    (K : Fin d×Fin d→ SamplePoly d m) :
    Fin m×(Fin d×(Fin d×(Fin d×Fin d)))→ SamplePoly d m :=
  fun z=>initialBoundaryGradientThirdTensor K z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

private theorem sum_pair_square_le {I : Type*} [Fintype I] (a b : I→ℝ) :
    (∑j,(a j+b j))^2≤2*(Fintype.card I : ℝ)*(∑j,(a j^2+b j^2)) := by
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
    (fun j=>a j+b j) (fun _=>(1 : ℝ))
  have hc' : (∑j,(a j+b j))^2≤(Fintype.card I : ℝ)*(∑j,(a j+b j)^2) := by
    simpa only [mul_one,one_mul,one_pow,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_comm] using hc
  have hh : (∑j,(a j+b j)^2)≤2*(∑j,(a j^2+b j^2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    nlinarith [sq_nonneg (a j-b j)]
  exact hc'.trans ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq (by ring))

private theorem selected_fourth_gradient_energy_le
    (K : Fin d×Fin d→ SamplePoly d m) (e : (Fin d×Fin d)≃(Fin d×Fin d))
    (v : Fin m→ Fin d→ℝ) :
    (∑r : Fin m,∑i : Fin d,∑a : Fin d,∑b : Fin d,∑c : Fin d,∑j : Fin d,
      (MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (MvPolynomial.pderiv (r,c) (MvPolynomial.pderiv (r,b)
          (MvPolynomial.pderiv (r,a) (MvPolynomial.pderiv (r,j) (K (e (i,j))))))))^2)≤
      MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (hilbertEnergyPolynomial (fourthGradientFamily K)) := by
  let emb : (Fin m×(Fin d×(Fin d×(Fin d×(Fin d×Fin d))))) ↪
      ((Fin m×Fin d)×((Fin m×Fin d)×((Fin m×Fin d)×((Fin m×Fin d)×(Fin d×Fin d))))) :=
    ⟨fun z=>((z.1,z.2.2.2.2.1),((z.1,z.2.2.2.1),
      ((z.1,z.2.2.1),((z.1,z.2.2.2.2.2),e (z.2.1,z.2.2.2.2.2))))),
      (show Function.LeftInverse
        (fun z=> (z.1.1,((e.symm z.2.2.2.2).1,(z.2.2.1.2,(z.2.1.2,(z.1.2,z.2.2.2.1.2))))))
        (fun z=>((z.1,z.2.2.2.2.1),((z.1,z.2.2.2.1),
          ((z.1,z.2.2.1),((z.1,z.2.2.2.2.2),e (z.2.1,z.2.2.2.2.2)))))) from by
          intro z
          simp only [Equiv.symm_apply_apply]).injective⟩
  let f (z : ((Fin m×Fin d)×((Fin m×Fin d)×((Fin m×Fin d)×((Fin m×Fin d)×(Fin d×Fin d)))))) : ℝ :=
    (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (fourthGradientFamily K z))^2
  have hh : (∑z∈(Finset.univ.map emb),f z)≤∑z,f z :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _=>sq_nonneg _)
  rw [Finset.sum_map] at hh
  simpa only [f,emb,hilbertEnergyPolynomial,map_sum,map_pow,Fintype.sum_prod_type,
    fourthGradientFamily,gradientFamily,Function.Embedding.coeFn_mk] using hh

theorem initialBoundaryGradientThirdTensor_energy_le
    (K : Fin d×Fin d→ SamplePoly d m) (v : Fin m→ Fin d→ℝ) :
    MvPolynomial.eval (fun rc=>v rc.1 rc.2)
      (hilbertEnergyPolynomial (initialBoundaryGradientThirdTensorField K))≤
      4*(d : ℝ)*MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (hilbertEnergyPolynomial (fourthGradientFamily K)) := by
  let a (r : Fin m) (i a b c j : Fin d) : ℝ :=
    MvPolynomial.eval (fun rc=>v rc.1 rc.2) (MvPolynomial.pderiv (r,c)
      (MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a) (MvPolynomial.pderiv (r,j) (K (i,j))))))
  let b (r : Fin m) (i a b c j : Fin d) : ℝ :=
    MvPolynomial.eval (fun rc=>v rc.1 rc.2) (MvPolynomial.pderiv (r,c)
      (MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a) (MvPolynomial.pderiv (r,j) (K (j,i))))))
  have hp (r : Fin m) (i aa bb cc : Fin d) :
      (∑j,(a r i aa bb cc j+b r i aa bb cc j))^2≤
        2*(d : ℝ)*(∑j,((a r i aa bb cc j)^2+(b r i aa bb cc j)^2)) := by
    simpa only [Fintype.card_fin] using sum_pair_square_le (a r i aa bb cc) (b r i aa bb cc)
  have ha:=selected_fourth_gradient_energy_le K (Equiv.refl _) v
  have hb:=selected_fourth_gradient_energy_le K (Equiv.prodComm _ _) v
  simp only [hilbertEnergyPolynomial,initialBoundaryGradientThirdTensorField,
    initialBoundaryGradientThirdTensor,initialBoundaryGradient,map_sum,map_pow,map_add,
    Fintype.sum_prod_type]
  change (∑r : Fin m,∑i : Fin d,∑aa : Fin d,∑bb : Fin d,∑cc : Fin d,
      (∑j,(a r i aa bb cc j+b r i aa bb cc j))^2)≤_
  calc
    _≤∑r : Fin m,∑i : Fin d,∑aa : Fin d,∑bb : Fin d,∑cc : Fin d,
        2*(d : ℝ)*(∑j,((a r i aa bb cc j)^2+(b r i aa bb cc j)^2)) := by
      apply Finset.sum_le_sum; intro r _
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro aa _
      apply Finset.sum_le_sum; intro bb _
      apply Finset.sum_le_sum; intro cc _
      exact hp r i aa bb cc
    _=2*(d : ℝ)*((∑r : Fin m,∑i : Fin d,∑aa : Fin d,∑bb : Fin d,∑cc : Fin d,∑j,(a r i aa bb cc j)^2)+
        (∑r : Fin m,∑i : Fin d,∑aa : Fin d,∑bb : Fin d,∑cc : Fin d,∑j,(b r i aa bb cc j)^2)) := by
      simp only [Finset.sum_add_distrib,←Finset.mul_sum]
    _≤2*(d : ℝ)*(MvPolynomial.eval (fun rc=>v rc.1 rc.2) (hilbertEnergyPolynomial (fourthGradientFamily K))+
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) (hilbertEnergyPolynomial (fourthGradientFamily K))) := by
      exact mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity)
    _=_ := by simp only [hilbertEnergyPolynomial,map_sum,map_pow,Fintype.sum_prod_type]; ring

theorem initialBoundaryGradientThirdTensor_moment_le
    (hd : 0< d) (D : ℕ) (K : Fin d×Fin d→ SamplePoly d m)
    (hK : ∀ij,K ij∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (initialBoundaryGradientThirdTensorField K)^q)≤
      (1024*(d : ℝ)^5*(D+1 : ℝ)^4)^q * expectation d m (hilbertEnergyPolynomial K^q) := by
  have he : expectation d m (hilbertEnergyPolynomial (initialBoundaryGradientThirdTensorField K)^q)≤
      (4*(d : ℝ))^q*expectation d m (hilbertEnergyPolynomial (fourthGradientFamily K)^q) := by
    calc
      _≤ expectation d m ((4*(d : ℝ))^q • (hilbertEnergyPolynomial (fourthGradientFamily K)^q)) := by
        apply integral_mono (integrable_eval _) (integrable_eval _)
        intro v
        simp only [map_pow,MvPolynomial.smul_eval,←mul_pow]
        exact pow_le_pow_left₀ (by simp only [hilbertEnergyPolynomial,map_sum,map_pow]; positivity)
          (initialBoundaryGradientThirdTensor_energy_le K v) q
      _=_ := by rw [map_smul]; rfl
  apply (he.trans (mul_le_mul_of_nonneg_left
    (fourthGradientFamily_moment_le hd D K hK q) (by positivity))).trans_eq
  rw [←mul_assoc,←mul_pow]
  congr 2
  ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP HorizontalSpaceSupport
variable {d m : ℕ}

noncomputable def initialSourceBoundaryGradient (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) (r : Fin m) (i : Fin d) : ℝ :=
  MvPolynomial.eval (fun rc=>v rc.1 rc.2) (initialBoundaryGradient
    (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2) r i)

noncomputable def initialSourceBoundaryGradientThirdTensor (H : FramedCombination)
    (r : Fin m) (i a b c : Fin d) : SamplePoly d m :=
  initialBoundaryGradientThirdTensor
    (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2) r i a b c

noncomputable def initialBoundaryGradientTensorEnergy (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) (r : Fin m) (i : Fin d) : ℝ :=
  ∑a : Fin d,∑b : Fin d,∑c : Fin d,
    (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (initialSourceBoundaryGradientThirdTensor H r i a b c))^2

noncomputable def initialBoundaryGradientTotalTensorEnergy (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) : ℝ :=∑r : Fin m,∑i : Fin d,initialBoundaryGradientTensorEnergy H v r i

theorem initialBoundaryGradientTensorEnergy_nonneg (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) (r : Fin m) (i : Fin d) :
    0 ≤ initialBoundaryGradientTensorEnergy H v r i := by
  unfold initialBoundaryGradientTensorEnergy
  positivity

theorem initialBoundaryGradientTotalTensorEnergy_eq_eval (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) :
    initialBoundaryGradientTotalTensorEnergy H v=
      MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (hilbertEnergyPolynomial (initialBoundaryGradientThirdTensorField
          (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2))) := by
  simp only [initialBoundaryGradientTotalTensorEnergy,initialBoundaryGradientTensorEnergy,
    initialSourceBoundaryGradientThirdTensor,hilbertEnergyPolynomial,
    initialBoundaryGradientThirdTensorField,map_sum,map_pow,Fintype.sum_prod_type]

theorem eq_C_eval_of_mem_chaos_zero {σ : Type*} [Fintype σ]
    (d : ℕ) (P : MvPolynomial σ ℝ) (hP : P∈chaosSubmodule d 0) (x : σ→ℝ) :
    P=MvPolynomial.C (MvPolynomial.eval x P) := by
  have hs : chaosSubmodule (σ:=σ) d 0≤(Algebra.linearMap ℝ (MvPolynomial σ ℝ)).range := by
    apply Submodule.span_le.mpr
    rintro Q ⟨n,hn,rfl⟩
    have hz (i : σ) : n i=0 := by
      have hh:=Finset.single_le_sum (fun j (_ : j∈Finset.univ)=>Nat.zero_le (n j)) (Finset.mem_univ i)
      omega
    refine ⟨1,?_⟩
    simp only [hermiteTensorPolynomial,hz,sampleHermite_zero,map_one,Finset.prod_const_one,
      Algebra.linearMap_apply]
  obtain ⟨c,hc⟩:=hs hP
  change MvPolynomial.C c=P at hc
  rw [←hc,MvPolynomial.eval_C]

theorem freeze_initialSourceBoundaryGradientThirdTensor_mem_chaos_zero
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m→ Fin d→ℝ) (r : Fin m) (i a b c : Fin d) :
    freezeOtherSampleRows v r (initialSourceBoundaryGradientThirdTensor H r i a b c)∈chaosSubmodule d 0 := by
  unfold initialSourceBoundaryGradientThirdTensor initialBoundaryGradientThirdTensor
  rw [freezeOtherSampleRows_pderiv,freezeOtherSampleRows_pderiv,freezeOtherSampleRows_pderiv]
  exact pderiv_mem_chaosSubmodule d 1 _
    (pderiv_mem_chaosSubmodule d 2 _
      (pderiv_mem_chaosSubmodule d 3 _
        (freeze_initialBoundaryGradient_mem_third_chaos v H hH r i) (r,a)) (r,b)) (r,c)

theorem freeze_initialSourceBoundaryGradientThirdTensor_eq_C
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m→ Fin d→ℝ) (r : Fin m) (i a b c : Fin d) :
    freezeOtherSampleRows v r (initialSourceBoundaryGradientThirdTensor H r i a b c)=
      MvPolynomial.C (MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (initialSourceBoundaryGradientThirdTensor H r i a b c)) := by
  have hh:=eq_C_eval_of_mem_chaos_zero d _
    (freeze_initialSourceBoundaryGradientThirdTensor_mem_chaos_zero H hH v r i a b c)
    (fun rc=>v rc.1 rc.2)
  simpa only [freezeOtherSampleRows_eval,ite_self] using hh

theorem initialSourceBoundaryGradientThirdTensor_eval_update
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m→ Fin d→ℝ) (r : Fin m) (x : Fin d→ℝ) (i a b c : Fin d) :
    MvPolynomial.eval (fun rc=>Function.update v r x rc.1 rc.2)
      (initialSourceBoundaryGradientThirdTensor H r i a b c)=
      MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (initialSourceBoundaryGradientThirdTensor H r i a b c) := by
  have hh:=congrArg (MvPolynomial.eval (fun rc=>Function.update v r x rc.1 rc.2))
    (freeze_initialSourceBoundaryGradientThirdTensor_eq_C H hH v r i a b c)
  rw [freezeOtherSampleRows_eval,MvPolynomial.eval_C] at hh
  have he : (fun rc : Fin m×Fin d=>if rc.1=r then Function.update v r x rc.1 rc.2 else v rc.1 rc.2)=
      (fun rc=>Function.update v r x rc.1 rc.2) := by
    funext rc
    by_cases h : rc.1=r
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h,Function.update_of_ne h]
  rw [he] at hh
  exact hh

theorem initialBoundaryGradientTensorEnergy_update
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m→ Fin d→ℝ) (r : Fin m) (x : Fin d→ℝ) (i : Fin d) :
    initialBoundaryGradientTensorEnergy H (Function.update v r x) r i=
      initialBoundaryGradientTensorEnergy H v r i := by
  simp only [initialBoundaryGradientTensorEnergy,
    initialSourceBoundaryGradientThirdTensor_eval_update H hH v r x]

theorem rowNumberOperator_eq_sum_creation_pderiv (r : Fin m) (P : SamplePoly d m) :
    rowNumberOperator r P=∑a : Fin d,creationOperator d (r,a) (MvPolynomial.pderiv (r,a) P) := rfl

/-- Exact cubic Hermite reconstruction before evaluation. Its coefficients
are the actual third derivatives, not a selected or surrogate source tensor. -/
theorem row_third_creation_third_derivative (r : Fin m) (P : SamplePoly d m)
    (hP : rowNumberOperator r P=(3 : ℝ) • P) :
    (∑a : Fin d,∑b : Fin d,∑c : Fin d,creationOperator d (r,a)
      (creationOperator d (r,b) (creationOperator d (r,c)
        (MvPolynomial.pderiv (r,c) (MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a) P))))))=
      (6 : ℝ) • P := by
  have hfirst (a : Fin d) : rowNumberOperator r (MvPolynomial.pderiv (r,a) P)=
      (2 : ℝ) • MvPolynomial.pderiv (r,a) P := by
    simpa only [show (3 : ℝ)-1=2 by norm_num] using rowNumber_pderiv_eigenvector r P 3 hP a
  have hsecond (a b : Fin d) : rowNumberOperator r
      (MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a) P))=
      MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a) P) := by
    simpa only [show (2 : ℝ)-1=1 by norm_num,one_smul] using
      rowNumber_pderiv_eigenvector r _ 2 (hfirst a) b
  have hc (a b : Fin d) : (∑c : Fin d,creationOperator d (r,c)
      (MvPolynomial.pderiv (r,c) (MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a) P))))=
      MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a) P) := by
    rw [←rowNumberOperator_eq_sum_creation_pderiv,hsecond]
  simp_rw [←map_sum]
  simp_rw [hc,←rowNumberOperator_eq_sum_creation_pderiv,hfirst,map_smul]
  rw [←Finset.smul_sum,←rowNumberOperator_eq_sum_creation_pderiv,hP,smul_smul]
  norm_num

theorem initialBoundaryGradient_eq_third_creation_tensor (H : FramedCombination)
    (hH : H∈horizontalSpace) (r : Fin m) (i : Fin d) :
    initialBoundaryGradient (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2) r i=
      (1/6 : ℝ) • ∑a : Fin d,∑b : Fin d,∑c : Fin d,creationOperator d (r,a)
        (creationOperator d (r,b) (creationOperator d (r,c)
          (initialSourceBoundaryGradientThirdTensor H r i a b c))) := by
  have hh:=row_third_creation_third_derivative r _ (initialBoundaryGradient_row_degree_three H hH r i)
  change _=(6 : ℝ) • _ at hh
  dsimp only [initialSourceBoundaryGradientThirdTensor,initialBoundaryGradientThirdTensor]
  rw [hh,smul_smul]
  norm_num

theorem freezeOtherSampleRows_creation (v : Fin m→ Fin d→ℝ) (r : Fin m)
    (a : Fin d) (P : SamplePoly d m) :
    freezeOtherSampleRows v r (creationOperator d (r,a) P)=
      creationOperator d (r,a) (freezeOtherSampleRows v r P) := by
  simp only [creationOperator,LinearMap.coe_mk,AddHom.coe_mk,map_sub,map_mul,map_smul,
    freezeOtherSampleRows_X,ite_true,freezeOtherSampleRows_pderiv]

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
