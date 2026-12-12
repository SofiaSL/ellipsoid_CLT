import roadmap.critical_glue_root_cost_tail
import roadmap.critical_glue_fiber_root_count
import roadmap.critical_glue_kernel_cost_energy
import graph.polynomial.vertical.column_influence
import roadmap.critical_glue_block_projection
import roadmap.critical_glue

/-!
# Critical glue row

This module collects the following parts, each in its own section:

- `critical_glue_row_quartic`: The contracted root kernel is conditionally quartic on its own sample row
- `critical_glue_row_normalized`: Normalizing the root-row moment by its exterior energy
- `critical_glue_row_maximum`: Maximum root weight under a common exterior quartic energy
- `critical_glue_row_structure_count`: Reserving the shared root row at fixed total tree cost
-/

/-! ## `critical_glue_row_quartic` -/

section

/-! # The contracted root kernel is conditionally quartic on its own sample row

The contracted overlap row has Hermite degree six. Erasing the two distinct
external columns removes one incidence at each, leaving degree four on that
row for trees of every cost. Freezing all other rows and collecting equal
one-row modes gives the exact conditional second moment. -/

open MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph GaussianMehler GaussianPolynomialEnergy BipartiteShape HorizontalJoin Quantitative
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private noncomputable def stripRoot (z : PairRecord f d m) := eraseOuter (glueIndex z 0) z.source z.target
private def rowMode (F : FourierIndex d m) (s : Fin m) : FourierIndex d 1 := fun _ => F s
private def outsideMode (F : FourierIndex d m) (s : Fin m) : FourierIndex d m := fun r k => if r=s then 0 else F r k

theorem contracted_root_row_degree (z : PairRecord f d m) (hz : glueOverlap z) :
    (∑ c,(eraseOuter (glueIndex z 0) z.source z.target (overlapRow z hz) c).val)=4 := by
  let r := overlapRow z hz
  have hsix : (∑c,(glueIndex z 0 r c).val)=6 := by
    rw [glueIndex,dite_eq_left hz,glueBranch]
    exact (contracted_row_degree_six_iff z.2.2 r z.glue (overlapRow_spec z hz).1
      (overlapRow_spec z hz).2.1 (overlapRow_spec z hz).2.2 r).mpr rfl
  have hi : glueIndex z 0 r z.source=1 := (glueIndex_source z hz 0 r).trans (ite_eq_left rfl)
  have hj : glueIndex z 0 r z.target=1 := by
    rw [glueIndex,dite_eq_left hz,glue_target_unit,ite_eq_left (show r=overlapRow z hz from rfl)]
  have he (c : Fin d) : (stripRoot z r c).val+(if c=z.source then 1 else 0)+(if c=z.target then 1 else 0)=(glueIndex z 0 r c).val := by
    by_cases h : c=z.source
    · subst c
      simp [stripRoot,eraseOuter,hi,glue_source_ne_target z hz.1]
    by_cases h' : c=z.target
    · subst c
      simp [stripRoot,eraseOuter,hj,h]
    · simp [stripRoot,eraseOuter,h,h']
  have H := Finset.sum_congr (s₁:=Finset.univ) rfl fun c _ => he c
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hsix] at H
  change (∑ c,(stripRoot z r c).val)=4
  omega

private theorem update_factor (F : FourierIndex d m) (v : Fin m → Fin d → ℝ) (s : Fin m) (x : Fin 1 → Fin d → ℝ) :
    coordinateHermite F (Function.update v s (x 0)) =
      coordinateHermite (outsideMode F s) v*coordinateHermite (rowMode F s) x := by
  let H (a : Fin m) := ∏ k,(sampleHermite d (F a k)).eval ((Function.update v s (x 0)) a k)
  let G (a : Fin m) := ∏ k,(sampleHermite d (outsideMode F s a k)).eval (v a k)
  have h (a : Fin m) : H a=G a*(if a=s then ∏ k,(sampleHermite d (F s k)).eval (x 0 k) else 1) := by
    by_cases ha : a=s
    · subst a
      simp [H,G,outsideMode]
    · simp [H,G,outsideMode,ha]
  change (∏ a,H a)=(∏ a,G a)*coordinateHermite _ _
  simp only [h,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true,coordinateHermite,rowMode,Fin.prod_univ_one]

private theorem outside_congr (F : FourierIndex d m) (s : Fin m) {v w : Fin m → Fin d → ℝ}
    (h : ∀r,r≠s → v r=w r) : coordinateHermite (outsideMode F s) v=coordinateHermite (outsideMode F s) w := by
  apply Finset.prod_congr rfl
  intro r _
  by_cases hr : r=s
  · subst r
    simp [outsideMode]
  · rw [h r hr]

/-- Signed coefficients of the root kernel in the Hermite basis of its own
row, with every other sample row evaluated at its original value. -/
noncomputable def glueRootRowCoefficients (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) (i j : Fin d) (s : Fin m) : FourierIndex d 1 →₀ ℝ :=
  ∑ z : PairRecord f d m, if h : glueOverlap z then
    if (P z ∧ z.source=i ∧ z.target=j) ∧ overlapRow z h=s then
      Finsupp.single (rowMode (stripRoot z) s)
        ((glueFactor d 0*a z.1 z.2.1)*coordinateHermite (outsideMode (stripRoot z) s) v) else 0 else 0

theorem glueRootRowCoefficients_eval (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) (i j : Fin d) (s : Fin m) (x : Fin 1 → Fin d → ℝ) :
    fourierEval x (glueRootRowCoefficients f a P v i j s)=glueRootKernel f a P 0 (Function.update v s (x 0)) i j s := by
  rw [glueRootRowCoefficients,map_sum,glueRootKernel]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs with h hz
  · have he : stripRoot z=eraseOuter (glueBranch z h 0) i j := by
      simp only [stripRoot,glueIndex,dite_eq_left h,hz.1.2.1,hz.1.2.2]
    rw [←he,update_factor, fourierEval,Finsupp.linearCombination_single,smul_eq_mul,mul_assoc]
  all_goals exact map_zero _

theorem glueRootRowCoefficients_support (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) (i j : Fin d) (s : Fin m)
    {F : FourierIndex d 1} (hF : F∈(glueRootRowCoefficients f a P v i j s).support) : indexDegree F=4 := by
  by_contra hn
  apply Finsupp.mem_support_iff.mp hF
  simp only [glueRootRowCoefficients,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro z _
  split_ifs with h hz
  · apply Finsupp.single_eq_of_ne
    intro he
    apply hn
    rw [he]
    simp only [indexDegree,rowMode,Fin.sum_univ_one]
    rw [←hz.2]
    exact contracted_root_row_degree z h
  all_goals rfl

theorem glueRootRowCoefficients_outside (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) (s : Fin m) {v w : Fin m → Fin d → ℝ}
    (h : ∀r,r≠s → v r=w r) : glueRootRowCoefficients f a P v i j s=glueRootRowCoefficients f a P w i j s := by
  unfold glueRootRowCoefficients
  apply Finset.sum_congr rfl
  intro z _
  split_ifs
  · rw [outside_congr _ s h]
  all_goals rfl

private theorem coeff_poly (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) (s : Fin m) (F : FourierIndex d 1) :
    IsPolyFn (fun v => glueRootRowCoefficients f a P v i j s F) := by
  simp only [glueRootRowCoefficients,Finsupp.finsetSum_apply]
  apply IsPolyFn.sum
  intro z _
  split_ifs
  · simp only [Finsupp.single_apply]
    split_ifs
    · exact (coordinateHermite_isPolyFn _).smul _
    · exact IsPolyFn.const _
  all_goals exact IsPolyFn.const _

/-- The exact conditional second moment of the contracted kernel on its
own row, expressed by the squared *collected* quartic mode coefficients. -/
noncomputable def glueRootRowEnergy (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) (i j : Fin d) (s : Fin m) : ℝ :=
  ∑ F : FourierIndex d 1,(glueRootRowCoefficients f a P v i j s F)^2*fourierWeight F

theorem glueRootRowEnergy_nonneg (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) (i j : Fin d) (s : Fin m) : 0≤ glueRootRowEnergy f a P v i j s :=
  Finset.sum_nonneg (fun F _ => mul_nonneg (sq_nonneg _) (fourierWeight_nonneg F))

theorem glueRootRowEnergy_poly (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) (s : Fin m) :
    IsPolyFn (fun v => glueRootRowEnergy f a P v i j s) :=
  IsPolyFn.sum _ (fun F _ => ((coeff_poly f a P i j s F).pow 2).mul (IsPolyFn.const _))

theorem glueRootRowEnergy_measurable (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) (s : Fin m) : Measurable (fun v => glueRootRowEnergy f a P v i j s) :=
  (glueRootRowEnergy_poly f a P i j s).continuous.measurable

theorem glueRootRowEnergy_outside (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) (s : Fin m) {v w : Fin m → Fin d → ℝ}
    (h : ∀r,r≠s → v r=w r) : glueRootRowEnergy f a P v i j s=glueRootRowEnergy f a P w i j s := by
  simp only [glueRootRowEnergy,glueRootRowCoefficients_outside f a P i j s h]

theorem glueRootRowEnergy_update (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) (i j : Fin d) (s : Fin m) (x : Fin d → ℝ) :
    glueRootRowEnergy f a P (Function.update v s x) i j s=glueRootRowEnergy f a P v i j s :=
  glueRootRowEnergy_outside f a P i j s (fun _ hr => Function.update_of_ne hr ..)

theorem glueRootRowEnergy_eq_integral (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) (i j : Fin d) (s : Fin m) :
    glueRootRowEnergy f a P v i j s =
      ∫ x,(glueRootKernel f a P 0 (Function.update v s x) i j s)^2 ∂gaussianPoint d := by
  let C := glueRootRowCoefficients f a P v i j s
  rw [←(measurePreserving_funUnique (gaussianPoint d) (Fin 1)).integral_comp']
  change _=∫ x : Fin 1 → Fin d → ℝ,(glueRootKernel f a P 0 (Function.update v s (x 0)) i j s)^2 ∂gaussianSample d 1
  simp_rw [←glueRootRowCoefficients_eval,integral_fourierEval_sq]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro F _ h
  simp [Finsupp.notMem_support_iff.mp h]

/-- After fixing the exterior sample, the signed kernel is fourth homogeneous
Hermite chaos on its own row, at every tree cost simultaneously. -/
theorem glueRootKernel_row_quartic (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) (i j : Fin d) (s : Fin m) :
    ∃ W : SamplePoly d 1, W∈chaosSubmodule d 4 ∧ ∀ x : Fin 1 → Fin d → ℝ,
      MvPolynomial.eval (fun y => x y.1 y.2) W=glueRootKernel f a P 0 (Function.update v s (x 0)) i j s := by
  let C := glueRootRowCoefficients f a P v i j s
  let deg (F : FourierIndex d 1) (x : Fin 1 × Fin d) := (F x.1 x.2).val
  let W := ∑ F∈C.support,C F • hermiteTensorPolynomial d (deg F)
  refine ⟨W,Submodule.sum_mem _ (fun F hF => Submodule.smul_mem _ _ ?_),?_⟩
  · have he : ∑ x,deg F x=4 := (Fintype.sum_prod_type _).trans (glueRootRowCoefficients_support f a P v i j s hF)
    rw [←he]
    exact hermiteTensor_mem_chaosSubmodule _ _
  · intro x
    rw [←glueRootRowCoefficients_eval,fourierEval_apply]
    simp only [W,C,map_sum,MvPolynomial.smul_eval,hermiteTensorPolynomial_eval,Fintype.prod_prod_type,deg,coordinateHermite]

/-- Cost-independent high moments in the fresh root row, with its exact
outside-measurable conditional energy. -/
theorem glueRootKernel_row_moment (hd : 0< d) (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) (i j : Fin d) (s : Fin m) (q : ℕ) :
    (∫ x,((glueRootKernel f a P 0 (Function.update v s x) i j s)^2)^q ∂gaussianPoint d)≤
      ((8*(q:ℝ))^4*glueRootRowEnergy f a P v i j s)^q := by
  obtain ⟨W,hW,he⟩ := glueRootKernel_row_quartic f a P v i j s
  have hm := homogeneous_sample_moment hd 4 q (fun _ : Fin 1 => W) (fun _ => hW)
  simp only [hilbertEnergyPolynomial,Fin.sum_univ_one,expectation,LinearMap.coe_mk,AddHom.coe_mk,map_pow,he] at hm
  rw [glueRootRowEnergy_eq_integral]
  have htransport (p : ℕ) :
      (∫ x,((glueRootKernel f a P 0 (Function.update v s x) i j s)^2)^p ∂gaussianPoint d)=
      ∫ x : Fin 1 → Fin d → ℝ, ((glueRootKernel f a P 0 (Function.update v s (x 0)) i j s)^2)^p ∂gaussianSample d 1 :=
    ((measurePreserving_funUnique (gaussianPoint d) (Fin 1)).integral_comp' _).symm
  rw [htransport q]
  have h₁ := htransport 1
  simp only [pow_one] at h₁
  rw [h₁]
  exact hm

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_row_normalized` -/

section

/-! # Normalizing the root-row moment by its exterior energy

The exact exterior variance is invariant while the root row is integrated.
Dividing the higher conditional moment by a power of that variance, with
a positive regularizer, bounds the resulting unconditional expectation by
a *first* exterior moment. -/

open MeasureTheory Matrix Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open private preserving_pi_update from graph.polynomial.vertical.column_influence
variable {d m : ℕ}

/-- Independent refresh of a single sample row preserves the product Gaussian law. -/
theorem integral_glue_row_refresh (s : Fin m) (F : (Fin m → Fin d → ℝ) → ℝ) (hF : Integrable F (gaussianSample d m)) :
    (∫v,∫x,F (Function.update v s x) ∂gaussianPoint d ∂gaussianSample d m)=∫v,F v ∂gaussianSample d m := by
  let U := fun p : (Fin m → Fin d → ℝ) × (Fin d → ℝ) => Function.update p.1 s p.2
  have h : MeasurePreserving U ((gaussianSample d m).prod (gaussianPoint d)) (gaussianSample d m) :=
    preserving_pi_update (gaussianPoint d) s
  rw [←integral_prod (fun p => F (U p)) (h.integrable_comp_of_integrable hF)]
  have hm : AEStronglyMeasurable F (Measure.map U ((gaussianSample d m).prod (gaussianPoint d))) := by
    rw [h.map_eq]
    exact hF.aestronglyMeasurable
  exact (integral_map h.measurable.aemeasurable hm).symm.trans (congrArg (fun μ => ∫v,F v ∂μ) h.map_eq)

theorem integral_glueRootRowEnergy (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) (s : Fin m) :
    (∫v,glueRootRowEnergy f a P v i j s ∂gaussianSample d m) =
      ∫v,(glueRootKernel f a P 0 v i j s)^2 ∂gaussianSample d m := by
  simp_rw [glueRootRowEnergy_eq_integral]
  exact integral_glue_row_refresh s (fun v => (glueRootKernel f a P 0 v i j s)^2)
    ((glueRootKernel_poly f a P 0 i j s).pow 2).integrable

noncomputable def normalizedRootRow (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) (s : Fin m) (n : ℕ) (τ : ℝ) (v : Fin m → Fin d → ℝ) : ℝ :=
  ((glueRootKernel f a P 0 v i j s)^2)^(n+1)/(glueRootRowEnergy f a P v i j s+τ)^n

theorem normalizedRootRow_integrable (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) (s : Fin m) (n : ℕ) {τ : ℝ} (hτ : 0<τ) :
    Integrable (normalizedRootRow f a P i j s n τ) (gaussianSample d m) := by
  have hK := (((glueRootKernel_poly f a P 0 i j s).pow 2).pow (n+1))
  have hE := glueRootRowEnergy_measurable f a P i j s
  apply (hK.integrable.div_const (τ^n)).mono'
  · exact (hK.continuous.measurable.div ((hE.add measurable_const).pow_const n)).aestronglyMeasurable
  · filter_upwards with v
    let E := glueRootRowEnergy f a P v i j s
    have hE0 : 0≤ E := glueRootRowEnergy_nonneg ..
    have hW : τ≤ E+τ := by linarith
    change ‖_/((E+τ)^n)‖ ≤ _/τ^n
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hτ _) (pow_le_pow_left₀ hτ.le hW _)

/-- The unconditional normalized moment pays only the expected single-row
variance, uniformly over total tree cost and other sample-row contacts. -/
theorem normalizedRootRow_integral (hd : 0< d) (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) (s : Fin m) (n : ℕ) {τ : ℝ} (hτ : 0<τ) :
    (∫v,normalizedRootRow f a P i j s n τ v ∂gaussianSample d m) ≤
      ((8*((n:ℝ)+1))^4)^(n+1)*((∫v,(glueRootKernel f a P 0 v i j s)^2 ∂gaussianSample d m)+τ) := by
  let c := (8*((n:ℝ)+1))^4
  have hc : 0≤ c := by dsimp only [c]; positivity
  let V := fun v => glueRootRowEnergy f a P v i j s
  have hI : Integrable (fun v => V v+τ) (gaussianSample d m) := (glueRootRowEnergy_poly f a P i j s).integrable.add (integrable_const _)
  have hEval : (∫v,V v+τ ∂gaussianSample d m)=(∫v,(glueRootKernel f a P 0 v i j s)^2 ∂gaussianSample d m)+τ := by
    rw [integral_add (glueRootRowEnergy_poly f a P i j s).integrable (integrable_const _),integral_const,probReal_univ,one_smul,
      integral_glueRootRowEnergy]
  rw [←hEval,←integral_const_mul,←integral_glue_row_refresh s _ (normalizedRootRow_integrable f a P i j s n hτ)]
  apply integral_mono_of_nonneg _ (hI.const_mul (c^(n+1))) _
  · exact Eventually.of_forall fun v => integral_nonneg (fun x => by
      unfold normalizedRootRow
      have h := glueRootRowEnergy_nonneg f a P (Function.update v s x) i j s
      positivity)
  · filter_upwards with v
    have hV : 0≤ V v := glueRootRowEnergy_nonneg ..
    have hW : 0< V v+τ := by linarith
    simp only [normalizedRootRow,glueRootRowEnergy_update,integral_div]
    have hm := glueRootKernel_row_moment hd f a P v i j s (n+1)
    simp only [Nat.cast_add,Nat.cast_one] at hm
    apply (div_le_div_of_nonneg_right hm (pow_nonneg hW.le n)).trans
    apply (div_le_iff₀ (pow_pos hW n)).mpr
    change (c*V v)^(n+1)≤(c^(n+1)*(V v+τ))*(V v+τ)^n
    rw [mul_pow,mul_assoc,←pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV (by linarith) _) (pow_nonneg hc _)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_row_maximum` -/

section

/-! # Maximum root weight under a common exterior quartic energy

The common conditional energy need only have a first moment. For every
positive integer q, a block of b rows costs at most 2(8q)^4 b^(1/q).
The row weights on the original sample may be dependent. -/

open MeasureTheory Matrix Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
variable {d m : ℕ}

/-- Integration of the maximum of the actual squared row weights. The
parameter B can be any positive upper bound for the q-th root of the block
cardinality. -/
theorem glueRootKernel_block_max_energy (hd : 0< d) (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) (J : Finset (Fin m)) (r : Fin m) (hr : r∈J)
    (hcommon : ∀v s,s∈J → glueRootRowEnergy f a P v i j s=glueRootRowEnergy f a P v i j r)
    (q : ℕ) (hq : 0< q) {B : ℝ} (hB : 0< B) (hcard : (J.card:ℝ)≤ B^q) :
    (∫v,J.sup' ⟨r,hr⟩ (fun s => (glueRootKernel f a P 0 v i j s)^2) ∂gaussianSample d m) ≤
      2*(8*(q:ℝ))^4*B*(∫v,(glueRootKernel f a P 0 v i j r)^2 ∂gaussianSample d m) := by
  cases q with
  | zero => omega
  | succ n =>
    let μ := gaussianSample d m
    let X := fun (s : Fin m) v => (glueRootKernel f a P 0 v i j s)^2
    let V := fun v => glueRootRowEnergy f a P v i j r
    let U := ∫v,X r v ∂μ
    let c := (8*((n:ℝ)+1))^4
    let A := c*B
    have hc : 0< c := by dsimp only [c]; positivity
    have hA : 0< A := mul_pos hc hB
    have hU : 0≤ U := integral_nonneg fun _ => sq_nonneg _
    have hV (v) : 0≤ V v := glueRootRowEnergy_nonneg ..
    have hmass : ∫v,V v ∂μ = U := integral_glueRootRowEnergy ..
    have hprice : (J.card:ℝ)*c^(n+1)≤ A*A^n := by
      rw [←pow_succ',show A=c*B from rfl,mul_pow,mul_comm]
      exact mul_le_mul_of_nonneg_left hcard (pow_nonneg hc.le _)
    have hXs (s) (hs : s∈J) : ∫v,X s v ∂μ=U := by
      rw [←hmass]
      exact (integral_glueRootRowEnergy f a P i j s).symm.trans
        (integral_congr_ae (Eventually.of_forall fun v => hcommon v s hs))
    change (∫v,J.sup' ⟨r,hr⟩ (fun s => X s v) ∂μ) ≤ _
    have hgoal : 2*(8*((n+1:ℕ):ℝ))^4*B*U=2*A*U := by dsimp only [A,c]; push_cast; ring
    rw [hgoal]
    apply le_of_forall_pos_le_add
    intro e he
    let τ := e/(2*A)
    have hτ : 0<τ := div_pos he (by positivity)
    let N := fun s => normalizedRootRow f a P i j s n τ
    have hN (s) (v) : 0≤ N s v := by
      dsimp only [N,normalizedRootRow]
      have := glueRootRowEnergy_nonneg f a P v i j s
      positivity
    have hNI (s) : Integrable (N s) μ := normalizedRootRow_integrable f a P i j s n hτ
    have hNm (s) (hs : s∈J) : (∫v,N s v ∂μ)≤ c^(n+1)*(U+τ) := by
      have hm := normalizedRootRow_integral hd f a P i j s n hτ
      change _ ≤ c^(n+1)*((∫v,X s v ∂μ)+τ) at hm
      rwa [hXs s hs] at hm
    have hW : Integrable (fun v => V v+τ) μ := (glueRootRowEnergy_poly f a P i j r).integrable.add (integrable_const _)
    have htotal : Integrable (fun v => A*(V v+τ)+(∑ s∈J,N s v)/A^n) μ :=
      (hW.const_mul _).add ((integrable_finsetSum _ (fun s _ => hNI s)).div_const _)
    apply (integral_mono_of_nonneg (g:=fun v => A*(V v+τ)+(∑ s∈J,N s v)/A^n)
      (Eventually.of_forall fun v => (sq_nonneg _).trans (Finset.le_sup' (s:=J) (fun z => X z v) hr)) htotal ?_).trans
    · rw [integral_add (hW.const_mul _) ((integrable_finsetSum _ (fun s _ => hNI s)).div_const _),
        integral_const_mul,integral_add (glueRootRowEnergy_poly f a P i j r).integrable (integrable_const _),
        hmass,integral_const,probReal_univ,one_smul,integral_div,integral_finsetSum _ (fun s _ => hNI s)]
      have ht : (∑s∈J,∫v,N s v ∂μ)/A^n ≤ A*(U+τ) := by
        apply (div_le_iff₀ (pow_pos hA n)).mpr
        calc _ ≤ ∑ _s∈J,c^(n+1)*(U+τ) := Finset.sum_le_sum hNm
             _ = ((J.card:ℝ)*c^(n+1))*(U+τ) := by simp [nsmul_eq_mul,mul_assoc]
             _ ≤ _ := (mul_le_mul_of_nonneg_right hprice (by positivity)).trans_eq (by ring)
      have heq : A*τ=e/2 := by dsimp only [τ]; field_simp
      linarith only [heq,ht]
    · filter_upwards with v
      apply Finset.sup'_le
      intro s hs
      have hWpos : 0< V v+τ := add_pos_of_nonneg_of_pos (hV _) hτ
      have hK : 0≤ X s v := sq_nonneg _
      have hz : 0≤(∑s∈J,N s v)/A^n := div_nonneg (Finset.sum_nonneg fun s _ => hN s v) (pow_nonneg hA.le n)
      by_cases hlow : X s v≤ A*(V v+τ)
      · linarith only [hlow,hz]
      have hlarge : X s v*(A*(V v+τ))^n ≤ (X s v)^(n+1) :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hA.le hWpos.le) (le_of_not_ge hlow) n) hK).trans_eq (pow_succ' ..).symm
      have hpart : X s v ≤ N s v/A^n := by
        apply (le_div_iff₀ (pow_pos hA n)).mpr
        dsimp only [N,normalizedRootRow]
        rw [hcommon v s hs]
        apply (le_div_iff₀ (pow_pos hWpos n)).mpr
        simpa only [mul_pow,mul_assoc] using hlarge
      exact (hpart.trans (div_le_div_of_nonneg_right (Finset.single_le_sum (fun z _ => hN z v) hs) (pow_nonneg hA.le n))).trans
        (le_add_of_nonneg_left (mul_nonneg hA.le hWpos.le))

/-- An arbitrary positive dimension slack buys all sample-row maxima when
the number of rows in the block is at most d². The energy bound E may still
contain every dimension or large-cost saving from the pinned-row count. -/
theorem glueRootKernel_block_max_slack (hd : 0< d) (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) (J : Finset (Fin m)) (r : Fin m) (hr : r∈J)
    (hcommon : ∀v s,s∈J → glueRootRowEnergy f a P v i j s=glueRootRowEnergy f a P v i j r)
    (q : ℕ) (hq : 0< q) {δ E : ℝ} (hδ : 2≤δ*(q:ℝ)) (hcard : J.card≤ d^2)
    (hE : (∫v,(glueRootKernel f a P 0 v i j r)^2 ∂gaussianSample d m)≤ E) :
    (∫v,J.sup' ⟨r,hr⟩ (fun s => (glueRootKernel f a P 0 v i j s)^2) ∂gaussianSample d m) ≤
      2*(8*(q:ℝ))^4*(d:ℝ)^δ*E := by
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hc : (J.card:ℝ)≤((d:ℝ)^δ)^q := by
    rw [←Real.rpow_mul_natCast hd0.le]
    apply (show (J.card:ℝ)≤(d:ℝ)^2 by exact_mod_cast hcard).trans
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hd1 hδ
  exact (glueRootKernel_block_max_energy hd f a P i j J r hr hcommon q hq (Real.rpow_pos_of_pos hd0 δ) hc).trans
    (mul_le_mul_of_nonneg_left hE (by positivity))

/-- Choosing the moment order just above log d gives an explicit
logarithmic loss for all blocks of at most d² sample rows. -/
theorem glueRootKernel_block_max_log (hd : 0< d) (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) (J : Finset (Fin m)) (r : Fin m) (hr : r∈J)
    (hcommon : ∀v s,s∈J → glueRootRowEnergy f a P v i j s=glueRootRowEnergy f a P v i j r)
    (hcard : J.card≤ d^2) {E : ℝ} (hE : (∫v,(glueRootKernel f a P 0 v i j r)^2 ∂gaussianSample d m)≤ E) :
    (∫v,J.sup' ⟨r,hr⟩ (fun s => (glueRootKernel f a P 0 v i j s)^2) ∂gaussianSample d m) ≤
      2*(8*(Real.log d+1))^4*Real.exp 2*E := by
  let q := ⌊Real.log d⌋₊+1
  have hq : 0< q := Nat.succ_pos _
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hl := Real.log_nonneg (show (1:ℝ)≤ d by exact_mod_cast hd)
  have hqlo : Real.log d<(q:ℝ) := by simpa only [q,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (Real.log d)
  have hqhi : (q:ℝ)≤ Real.log d+1 := by simpa only [q,Nat.cast_add,Nat.cast_one,add_le_add_iff_right] using Nat.floor_le hl
  have hc : (J.card:ℝ)≤(Real.exp 2)^q := by
    apply (show (J.card:ℝ)≤(d:ℝ)^2 by exact_mod_cast hcard).trans
    rw [←Real.exp_nat_mul,←Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_pow,Real.log_exp]
    push_cast
    linarith only [hqlo]
  have hh := glueRootKernel_block_max_energy hd f a P i j J r hr hcommon q hq (Real.exp_pos 2) hc
  apply hh.trans
  have hU : 0≤∫v,(glueRootKernel f a P 0 v i j r)^2 ∂gaussianSample d m := integral_nonneg (fun _ => sq_nonneg _)
  have hmul : 2*(8*(q:ℝ))^4*Real.exp 2≤2*(8*(Real.log d+1))^4*Real.exp 2 := by gcongr
  exact mul_le_mul hmul hE hU (by positivity)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_row_structure_count` -/

section

/-! # Reserving the shared root row at fixed total tree cost

A pair of total cost R and g shared rows uses exactly R−g sample rows.
A clean row block contains the shared root row and uses no other row of
the record. Every summand has the same multiplicity in the block average.
-/

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape FramedShape HorizontalJoin Quantitative
open private rowMap rowRepeats_eq from roadmap.critical_nonback_geometry_asymmetric_count
open private choose_avoiding_half from roadmap.critical_glue_block_sampling
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

def physicalRoot (z : PairRecord f d m) : Fin m := z.2.2.leftSquare (glueRoot z.1.val)

/-- Only the shared root of a surviving record may touch a reserved sample row. -/
def cleanGlueRows (J : Finset (Fin m)) (z : PairRecord f d m) : Prop :=
  physicalRoot z∈J ∧ J⊆insert (physicalRoot z) z.2.2.sampleLabelsᶜ

theorem physicalRoot_mem (z : PairRecord f d m) : physicalRoot z∈z.2.2.sampleLabels :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem sampleLabels_card_add_repeats (z : PairRecord f d m) :
    z.2.2.sampleLabels.card+rowRepeats z.2.2=z.1.val.cost+z.2.1.val.cost := by
  have hx : Finset.univ.image (rowMap z.2.2)=z.2.2.sampleLabels := by
    ext r
    simp only [PairLabeling.sampleLabels,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,rfl⟩
      rcases FramedShape.join_square_cover _ _ j with ⟨a,rfl⟩|⟨a,rfl⟩
      · exact Or.inl ⟨a,(joinSquareMap_left ..).symm⟩
      · exact Or.inr ⟨a,(joinSquareMap_right ..).symm⟩
    · rintro (⟨a,rfl⟩|⟨a,rfl⟩)
      · exact ⟨_,joinSquareMap_left _ _ _ _ a⟩
      · exact ⟨_,joinSquareMap_right _ _ _ _ a⟩
  have hc := z.2.2.sampleLabels_card_le
  simp only [FramedShape.toShape_squares,FramedShape.join,Cactus.encode_squares] at hc
  unfold rowRepeats RepeatCount.mapHits
  rw [hx]
  simp only [FramedShape.toShape_squares,FramedShape.join,Cactus.encode_squares]
  omega

/-- Exact multiplicity of one original labeled summand in the clean row blocks. -/
theorem clean_row_blocks_card (z : PairRecord f d m) (R g l : ℕ) (h : rowRepeats z.2.2=g)
    (hR : z.1.val.cost+z.2.1.val.cost=R) (hl : 1≤ l) :
    ((Finset.univ.powersetCard l).filter (fun J => cleanGlueRows J z)).card =
      (m-(R-g)).choose (l-1) := by
  let r := physicalRoot z
  let U := insert r z.2.2.sampleLabelsᶜ
  have hs := sampleLabels_card_add_repeats z
  have hU : U.card-1=m-(R-g) := by
    have hr : r∉z.2.2.sampleLabelsᶜ := by simpa only [Finset.notMem_compl] using physicalRoot_mem z
    simp only [U,Finset.card_insert_of_notMem hr,Finset.card_compl,Fintype.card_fin,Nat.add_sub_cancel]
    omega
  have heq : (Finset.univ.powersetCard l).filter (fun J => cleanGlueRows J z) =
      (U.powersetCard l).filter (fun J => ({r}:Finset _)⊆J) := by
    ext J
    rw [Finset.mem_filter,Finset.mem_filter]
    simp only [Finset.mem_powersetCard,Finset.subset_univ,true_and,
      Finset.singleton_subset_iff,cleanGlueRows,U,r]
    tauto
  rw [heq,Finset.card_filter_powersetCard_subset {r} U l (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
    (by simpa using hl),Finset.card_singleton,hU]

/-- Summing signed matrices over clean row blocks reconstructs exactly
the same signed matrix at any contraction branch. -/
theorem clean_row_blocks_sum (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R g l : ℕ) (hP : ∀z,P z → rowRepeats z.2.2=g ∧ z.1.val.cost+z.2.1.val.cost=R)
    (hl : 1≤ l) (n : Fin 3) (v : Fin m → Fin d → ℝ) :
    ∑ J∈Finset.univ.powersetCard l,glueSector f a (fun z => P z ∧ cleanGlueRows J z) n v =
      (((m-(R-g)).choose (l-1):ℕ):ℝ) • glueSector f a P n v := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,glueSector,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hp : P z ∧ z.source=i ∧ z.target=j
  · obtain ⟨hp0,hi,hj⟩ := hp
    simp only [hp0,hi,hj,eq_self,true_and,and_true,ite_true,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
      clean_row_blocks_card z R g l (hP z hp0).1 (hP z hp0).2 hl]
  · have hz (J : Finset (Fin m)) : ¬((P z ∧ cleanGlueRows J z) ∧ z.source=i ∧ z.target=j) := fun h => hp ⟨h.1.1,h.2⟩
    simp [hp,hz]

/-- Reserving a fraction comparable to 1/R of the rows costs at most 4R
in the reconstruction. -/
def glueRowBlockSize (m R : ℕ) := (m-1)/(2*R)+1

/-- Sampling one marked label and avoiding all other used labels costs
at most four times the number of used labels. -/
theorem one_label_sampling_loss (m R : ℕ) (hR : 1≤ R) (hfit : R≤ m) :
    m.choose (glueRowBlockSize m R) ≤ 4*R*(m-R).choose (glueRowBlockSize m R-1) := by
  let k := (m-1)/(2*R)
  have hl : glueRowBlockSize m R=k+1 := rfl
  have hlo : 2*R*k≤ m-1 := Nat.mul_div_le _ _
  have hhi : m-1<2*R*(k+1) := Nat.lt_mul_div_succ _ (by omega : 0<2*R)
  have hbad : 2*(R-1)*k≤ m-1 := (Nat.mul_le_mul_right k (by omega)).trans hlo
  have avoid := choose_avoiding_half (m-1) (R-1) k (by omega) hbad
  have hc : (k+1)*m.choose (k+1)=m*(m-1).choose k := by
    have hh := Nat.add_one_mul_choose_eq (m-1) k
    rw [Nat.sub_add_cancel (by omega : 1≤ m)] at hh
    simpa only [Nat.mul_comm] using hh.symm
  have ha : (m-1-(R-1)).choose k≤(m-R).choose k := Nat.choose_le_choose k (by omega)
  have hd : m≤2*R*(k+1) := by omega
  rw [hl,Nat.add_sub_cancel]
  apply Nat.le_of_mul_le_mul_left (c:=k+1) _ (by positivity)
  calc _ = m*(m-1).choose k := hc
       _ ≤ (2*R*(k+1))*(2*(m-R).choose k) := Nat.mul_le_mul hd (avoid.trans (Nat.mul_le_mul_left _ ha))
       _ = _ := by ring

theorem clean_row_sampling_loss (m R g : ℕ) (hR : 1≤ R) (_hg : 1≤ g) (hfit : R≤ m) :
    m.choose (glueRowBlockSize m R) ≤ 4*R*(m-(R-g)).choose (glueRowBlockSize m R-1) :=
  (one_label_sampling_loss m R hR hfit).trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))

end EllipsoidFitting.Roadmap.FirstFluctuation

end
