import graph.offdiag.schur.cyclic.polynomial_moment
import graph.offdiag.tracefree.diagonal
import graph.core.physical_circle
import graph.offdiag.schur.random.centered_norm_moment

/-!
# Projector

This module collects the following parts, each in its own section:

- `projector_collapse`: The exact signed angular kernel of the ACTUAL cyclic trace. Every output coordinate is summed before any absolute value. The real nextIndex gluing pairs outgoing1_b with incoming0_(next b); its two tr
- `projector_sectors`: Signed cyclic-projector sectors for the actual centered Schur moment. The original Gram-port inequalities stay inside each numerical sector. No dimension estimate or counting assertion is assumed.
-/

/-! ## `projector_collapse` -/

section

/-! The exact signed angular kernel of the ACTUAL cyclic trace.
Every output coordinate is summed before any absolute value. The real
nextIndex gluing pairs outgoing1_b with incoming0_(next b); its two true
W columns collapse to the coordinate projector. No Wick or dimension
estimate and no independence assertion is used. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite OriginalEstimatesProof

private noncomputable def cyclicAngularLabelsEquiv (j d : ℕ) :
    (Fin j→ Fin d) ≃ {e : TraceEndpoints j d //CyclicTraceEndpoints e} where
  toFun x:=⟨fun b=>(x b,x (nextIndex b)),fun _=>rfl⟩
  invFun e:=fun b=>(e.val b).1
  left_inv x:=rfl
  right_inv e:=by
    apply Subtype.ext
    funext b
    exact Prod.ext rfl (e.property b).symm

private noncomputable def cyclicAngularNext (j : ℕ) : Equiv.Perm (Fin j) :=
  Equiv.ofBijective nextIndex ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨traceNextIndex_injective,rfl⟩)

private theorem cyclicAngular_weight_symm {d : ℕ} (a b : Fin d) :
    traceFreeDiagonalWeight a b=traceFreeDiagonalWeight b a := by
  unfold traceFreeDiagonalWeight
  by_cases h : a=b
  · subst b
    rfl
  · simp only [h,Ne.symm h,ite_false]

private theorem cyclicAngular_column_covariance {d : ℕ} (hd : d≠0) (a b : Fin d) :
    (∑x : Fin d,traceFreeDiagonalWeight x a*traceFreeDiagonalWeight x b)=
      diagonalCoordinateProjector d a b := by
  simp_rw [cyclicAngular_weight_symm]
  simpa only [diagonalCoordinateProjector,traceFreeDiagonalWeight] using
    sum_traceFreeDiagonalWeight_mul hd a b

private theorem cyclicAngular_rootWeight {j d : ℕ}
    (c : SchurCyclicRoot j→ Fin d) (x : Fin j→ Fin d) :
    VerticalTraceFreeDiagonalWick.rootWeight
      (schurCyclicRootOutput (fun b=>(x b,x (nextIndex b)))) c=
      ∏b : Fin j,traceFreeDiagonalWeight (x b) (c (b,0))*
        traceFreeDiagonalWeight (x (nextIndex b)) (c (b,1)) := by
  simp only [VerticalTraceFreeDiagonalWick.rootWeight,SchurCyclicRoot,
    Fintype.prod_prod_type,Fin.prod_univ_two,schurCyclicRootOutput,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]

private theorem cyclicAngular_sum_instance {X : Type*} {FX GX : Fintype X}
    (f : X→ℝ) (a : ℝ) (h : (∑x∈@Finset.univ X FX,f x)=a) :
    (∑x∈@Finset.univ X GX,f x)=a := by
  have hx : FX=GX:=Subsingleton.elim _ _
  cases hx
  exact h

/-- Exact actual cyclic angular collapse. The residual offdiagonal
projector entries retain their genuine signs and their1/d factors. -/
theorem schurCyclicRootWeight_sum_cyclic_eq_projector {j d : ℕ} (hj : 0 < j)
    (c : SchurCyclicRoot j→ Fin d) :
    (∑e : TraceEndpoints j d,if CyclicTraceEndpoints e then
      VerticalTraceFreeDiagonalWick.rootWeight (schurCyclicRootOutput e) c else 0)=
      ∏b : Fin j,diagonalCoordinateProjector d (c (b,1)) (c (nextIndex b,0)) := by
  have hd : d≠0 := by
    have hc:=(c (⟨0,hj⟩,0)).isLt
    omega
  let E:=cyclicAngularNext j
  have hnext (b : Fin j) : E b=nextIndex b:=rfl
  have hw (x : Fin j→ Fin d) :
      VerticalTraceFreeDiagonalWick.rootWeight
        (schurCyclicRootOutput (fun b=>(x b,x (nextIndex b)))) c=
        ∏b : Fin j,traceFreeDiagonalWeight (x b) (c (b,0))*
          traceFreeDiagonalWeight (x b) (c (E.symm b,1)) := by
    have hp:=Equiv.prod_comp E (fun b : Fin j=>traceFreeDiagonalWeight (x b) (c (E.symm b,1)))
    have hp' : (∏b : Fin j,traceFreeDiagonalWeight (x (nextIndex b)) (c (b,1)))=
        ∏b : Fin j,traceFreeDiagonalWeight (x b) (c (E.symm b,1)) := by
      simp only [Equiv.symm_apply_apply] at hp
      simpa only [hnext] using hp
    rw [cyclicAngular_rootWeight,Finset.prod_mul_distrib,hp',←Finset.prod_mul_distrib]
  calc
    _ = ∑e : {e : TraceEndpoints j d //CyclicTraceEndpoints e},
        VerticalTraceFreeDiagonalWick.rootWeight (schurCyclicRootOutput e.val) c := by
      rw [←Finset.sum_filter]
      rw [Finset.sum_subtype _ (p:=fun e : TraceEndpoints j d=>CyclicTraceEndpoints e)
        (F:=inferInstance) (by simp)]
    _ = ∑x : Fin j→ Fin d,VerticalTraceFreeDiagonalWick.rootWeight
        (schurCyclicRootOutput (fun b=>(x b,x (nextIndex b)))) c :=
      ((cyclicAngularLabelsEquiv j d).sum_comp (fun e=>
        VerticalTraceFreeDiagonalWick.rootWeight (schurCyclicRootOutput e.val) c)).symm
    _ = ∑x : Fin j→ Fin d,∏b : Fin j,
        traceFreeDiagonalWeight (x b) (c (b,0))*
          traceFreeDiagonalWeight (x b) (c (E.symm b,1)) :=
      Finset.sum_congr rfl (fun x _=>hw x)
    _ = ∏b : Fin j,∑x : Fin d,
        traceFreeDiagonalWeight x (c (b,0))*
          traceFreeDiagonalWeight x (c (E.symm b,1)) := by
      apply cyclicAngular_sum_instance
      exact (Fintype.prod_sum (fun (b : Fin j) (x : Fin d)=>
        traceFreeDiagonalWeight x (c (b,0))*
          traceFreeDiagonalWeight x (c (E.symm b,1)))).symm
    _ = ∏b : Fin j,diagonalCoordinateProjector d (c (b,0)) (c (E.symm b,1)) := by
      apply Finset.prod_congr rfl
      intro b _
      exact cyclicAngular_column_covariance hd _ _
    _ = ∏b : Fin j,diagonalCoordinateProjector d (c (nextIndex b,0)) (c (b,1)) := by
      have hp:=Equiv.prod_comp E (fun b : Fin j=>
        diagonalCoordinateProjector d (c (b,0)) (c (E.symm b,1)))
      simp only [Equiv.symm_apply_apply] at hp
      simpa only [hnext] using hp.symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro b _
      exact (diagonalCoordinateProjector_isSymm d).apply _ _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `projector_sectors` -/

section

/-! Signed cyclic-projector sectors for the actual centered Schur moment.
The original Gram-port inequalities stay inside each numerical sector.
No dimension estimate or counting assertion is assumed. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite OriginalEstimatesProof
variable {j d m : ℕ}

/-- Only the retained identity terms impose endpoint-coordinate equalities. -/
def SchurCyclicProjectorSector (S : Finset (Fin j))
    (c : SchurCyclicRoot j → Fin d) : Prop :=
  ∀b ∈ S,c (b,1)=c (nextIndex b,0)

/-- The inactive projector edges pay their actual signed inverse dimension. -/
theorem schurCyclicProjector_product_eq_sectors
    (c : SchurCyclicRoot j → Fin d) :
    (∏b : Fin j,diagonalCoordinateProjector d (c (b,1)) (c (nextIndex b,0))) =
      ∑S : Finset (Fin j),if SchurCyclicProjectorSector S c then
        (-(d : ℝ)⁻¹)^(j-S.card) else 0 := by
  have he (b : Fin j) : diagonalCoordinateProjector d
      (c (b,1)) (c (nextIndex b,0)) =
      (if c (b,1)=c (nextIndex b,0) then (1 : ℝ) else 0)+(-(d : ℝ)⁻¹) := by
    simp only [diagonalCoordinateProjector,traceFreeDiagonalWeight]
    by_cases h : c (b,1)=c (nextIndex b,0)
    · simp [h,sub_eq_add_neg]
    · simp [h,sub_eq_add_neg]
  simp_rw [he]
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro S _
  have hc : Sᶜ.card=j-S.card := by simp only [Finset.card_compl,Fintype.card_fin]
  have hp : (∏b ∈ S,if c (b,1)=c (nextIndex b,0) then (1 : ℝ) else 0) =
      if SchurCyclicProjectorSector S c then 1 else 0 := by
    by_cases hs : SchurCyclicProjectorSector S c
    · simp only [ite_eq_left hs]
      apply Finset.prod_eq_one
      intro b hb
      simp only [ite_eq_left (hs b hb)]
    · rw [ite_eq_right hs]
      obtain ⟨b,hb,hn⟩ := by simpa only [SchurCyclicProjectorSector,not_forall] using hs
      exact Finset.prod_eq_zero hb (ite_eq_right hn)
  rw [hp,Finset.prod_const,hc]
  split_ifs <;> simp

/-- This bound is taken AFTER the cyclic output sum and keeps every
active equality as well as every inactive inverse-dimension payment. -/
theorem abs_sum_schurCyclicProjector_le_sectors {X : Type*} [Fintype X]
    (c : X → SchurCyclicRoot j → Fin d) (w : X → ℝ)
    (hw : ∀x,0 ≤ w x) :
    |∑x,(∏b : Fin j,diagonalCoordinateProjector d
      (c x (b,1)) (c x (nextIndex b,0)))*w x| ≤
      ∑S : Finset (Fin j),(d : ℝ)⁻¹^(j-S.card)*
        ∑x,if SchurCyclicProjectorSector S (c x) then w x else 0 := by
  simp_rw [schurCyclicProjector_product_eq_sectors,Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑S : Finset (Fin j),|∑x,
        (if SchurCyclicProjectorSector S (c x) then
          (-(d : ℝ)⁻¹)^(j-S.card) else 0)*w x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro S _
      calc
        _ ≤ ∑x,|(if SchurCyclicProjectorSector S (c x) then
            (-(d : ℝ)⁻¹)^(j-S.card) else 0)*w x| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          by_cases h : SchurCyclicProjectorSector S (c x)
          · simp only [ite_eq_left h,abs_mul,abs_pow,abs_neg,abs_inv,
              abs_of_nonneg (show (0 : ℝ) ≤ d from Nat.cast_nonneg d),abs_of_nonneg (hw x)]
          · simp only [ite_eq_right h,zero_mul,abs_zero,mul_zero]

/-- The genuine centered Schur moment after its signed output-coordinate
contraction. Every numerical Gram tail and survivor remains coupled. -/
theorem schurRandomCenteredCyclicWickMass_eq_projectors
    (l : Fin j → ℕ) (hj : 0 < j) :
    schurRandomCenteredCyclicWickMass l d m =
      ∑A : SchurCyclicSamples l m,∑D : SchurCyclicCoordinates l d,
        if SchurCyclicCoordinateValid D then
          ∑c : SchurCyclicRoot j → Fin d,
            (∏b : Fin j,diagonalCoordinateProjector d
              (c (b,1)) (c (nextIndex b,0))) *
              (Nat.card (SchurEndpointSurvivingPairing A D c) : ℝ) *
                (d : ℝ)⁻¹^(2*((∑b,l b)+j))
        else 0 := by
  unfold schurRandomCenteredCyclicWickMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro D _
  by_cases hD : SchurCyclicCoordinateValid D
  · simp only [hD,and_true,ite_true]
    have he (e : TraceEndpoints j d) :
        (if CyclicTraceEndpoints e then
          ∑c : SchurCyclicRoot j → Fin d,
            VerticalTraceFreeDiagonalWick.rootWeight (schurCyclicRootOutput e) c *
              (Nat.card (SchurEndpointSurvivingPairing A D c) : ℝ) *
                (d : ℝ)⁻¹^(2*((∑b,l b)+j)) else 0) =
        ∑c : SchurCyclicRoot j → Fin d,
          (if CyclicTraceEndpoints e then
            VerticalTraceFreeDiagonalWick.rootWeight (schurCyclicRootOutput e) c else 0) *
            (Nat.card (SchurEndpointSurvivingPairing A D c) : ℝ) *
              (d : ℝ)⁻¹^(2*((∑b,l b)+j)) := by
      by_cases h : CyclicTraceEndpoints e <;> simp only [h,ite_true,ite_false,
        zero_mul,Finset.sum_const_zero]
    simp_rw [he]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [←Finset.sum_mul,←Finset.sum_mul,
      schurCyclicRootWeight_sum_cyclic_eq_projector hj]
  · simp only [hD,and_false,ite_false,Finset.sum_const_zero]

end EllipsoidFitting.Graph.CompressedLiftGram

end
