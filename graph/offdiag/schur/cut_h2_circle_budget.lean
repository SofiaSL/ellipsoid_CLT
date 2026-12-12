import graph.offdiag.schur.component.label_symmetry
import graph.offdiag.schur.projected_label_bound
import graph.offdiag.schur.h2

/-!
# Cut h2 circle budget

This module collects the following parts, each in its own section:

- `single_root_component_cancellation`: Complete signed cancellation of an actual one-root label component
- `cut_h2_circle_budget`: Source H₂ cut classes consume exactly the cut continuation budget
-/

/-! ## `single_root_component_cancellation` -/

section

/-! # Complete signed cancellation of an actual one-root label component

A component may contain arbitrary genuine source/Gram constraints and
need not be a free output circle. If precisely one projected root lies
in it, simultaneously translating its actual numerical coordinates is
a true bijection of the SAME raw-matching label fiber. Averaging all
translations cancels that complete fiber before taking absolute values.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open GramRankOne
variable {I : Type*} [Fintype I]

noncomputable local instance schurCancellationQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

def rootConstraintClass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b : I) : Quotient (coordinateConstraintSetoid τ l s P):=
  coordinateConstraintClass τ l s P (rootCircleClass τ l s P b)

theorem generatedRootCoefficient_recolor_single_root {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (K : Quotient (coordinateConstraintSetoid τ l s P)) (b0 : I)
    (hSingle : ∀b,rootConstraintClass τ l s P b=K ↔b=b0)
    (π : Equiv.Perm (Fin d)) (X : GeneratedLabels τ l s P d m) (a : Fin d) :
    generatedRootCoefficient (generatedLabelsRecolorEquiv τ l s P K π X) a=
      traceFreeDiagonalWeight a (π (X.circle (rootCircleClass τ l s P b0)))*
        ∏b∈Finset.univ.erase b0,traceFreeDiagonalWeight a (X.circle (rootCircleClass τ l s P b)):=by
  unfold generatedRootCoefficient
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ b0)]
  apply congrArg₂ (fun x y : ℝ=>x*y)
  · rw [generatedLabelsRecolorEquiv_circle]
    have h0 : coordinateConstraintClass τ l s P (rootCircleClass τ l s P b0)=K:=
      (hSingle b0).mpr rfl
    rw [ite_eq_left h0]
  · apply Finset.prod_congr rfl
    intro b hb
    rw [generatedLabelsRecolorEquiv_circle]
    have hn : coordinateConstraintClass τ l s P (rootCircleClass τ l s P b)≠K:=by
      intro h
      exact (Finset.mem_erase.mp hb).1 ((hSingle b).mp h)
    rw [ite_eq_right hn]

theorem sum_traceFreeDiagonalWeight_translate {d : ℕ} (hd : d≠0) (a c : Fin d) :
    (∑t : Fin d,traceFreeDiagonalWeight a (finCycle t c))=0:=by
  let : NeZero d:=⟨hd⟩
  calc
    _=∑t : Fin d,traceFreeDiagonalWeight a (finCycle c t):=by
      apply Finset.sum_congr rfl
      intro t _
      rw [finCycle_apply,finCycle_apply,add_comm]
    _=∑t : Fin d,traceFreeDiagonalWeight a t:=Equiv.sum_comp (finCycle c) _
    _=0:=VerticalTraceFreeDiagonalWick.sum_traceFreeDiagonalWeight hd a

/-- This cancellation is on the full true generated label fiber, including
all row embeddings and coordinate properness constraints. -/
theorem generatedRootCoefficient_sum_eq_zero_of_single_root_component {d m : ℕ}
    (hd : d≠0) (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (K : Quotient (coordinateConstraintSetoid τ l s P)) (b0 : I)
    (hSingle : ∀b,rootConstraintClass τ l s P b=K ↔b=b0) (a : Fin d) :
    (∑X : GeneratedLabels τ l s P d m,generatedRootCoefficient X a)=0:=by
  have hEach (X : GeneratedLabels τ l s P d m) :
      (∑t : Fin d,generatedRootCoefficient (generatedLabelsRecolorEquiv τ l s P K (finCycle t) X) a)=0:=by
    simp_rw [generatedRootCoefficient_recolor_single_root τ l s P K b0 hSingle]
    rw [←Finset.sum_mul,sum_traceFreeDiagonalWeight_translate hd,zero_mul]
  have hInvariant (t : Fin d) :
      (∑X : GeneratedLabels τ l s P d m,
        generatedRootCoefficient (generatedLabelsRecolorEquiv τ l s P K (finCycle t) X) a)=
      ∑X : GeneratedLabels τ l s P d m,generatedRootCoefficient X a:=
    generatedLabelsRecolor_sum_comp τ l s P K (finCycle t) (fun X=>generatedRootCoefficient X a)
  have hTotal : (d : ℝ)*(∑X : GeneratedLabels τ l s P d m,generatedRootCoefficient X a)=0:=by
    calc
      _=∑_t : Fin d,∑X : GeneratedLabels τ l s P d m,generatedRootCoefficient X a:=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      _=∑t : Fin d,∑X : GeneratedLabels τ l s P d m,
          generatedRootCoefficient (generatedLabelsRecolorEquiv τ l s P K (finCycle t) X) a:=by
        apply Finset.sum_congr rfl
        intro t _
        exact (hInvariant t).symm
      _=∑X : GeneratedLabels τ l s P d m,∑t : Fin d,
          generatedRootCoefficient (generatedLabelsRecolorEquiv τ l s P K (finCycle t) X) a:=Finset.sum_comm
      _=0:=by
        apply Finset.sum_eq_zero
        intro X _
        exact hEach X
  exact (mul_eq_zero.mp hTotal).resolve_left (Nat.cast_ne_zero.mpr hd)

/-- The final identity uses genuine ORIGINAL numerical labels and the
same original raw Wick matching. It is not an assumed quotient oracle. -/
theorem sameRaw_root_label_sum_eq_zero_of_single_root_component {d m : ℕ}
    (hd : d≠0) (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (K : Quotient (coordinateConstraintSetoid τ l s P)) (b0 : I)
    (hSingle : ∀b,rootConstraintClass τ l s P b=K ↔b=b0) (a : Fin d) :
    (∑X : SameRawLabels τ l s P d m,∏b : I,traceFreeDiagonalWeight a (X.rootCircle b))=0:=by
  have he:=sameRawGeneratedLabelsEquiv.sum_comp
    (fun X : GeneratedLabels τ l s P d m=>generatedRootCoefficient X a)
  change (∑X : SameRawLabels τ l s P d m,∏b : I,traceFreeDiagonalWeight a (X.rootCircle b))=
    ∑X : GeneratedLabels τ l s P d m,generatedRootCoefficient X a at he
  exact he.trans (generatedRootCoefficient_sum_eq_zero_of_single_root_component hd τ l s P K b0 hSingle a)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `cut_h2_circle_budget` -/

section

/-! # Source H₂ cut classes consume exactly the cut continuation budget

The split is the actual original-slot row-cut predicate, not a supplied
mask. Every source-H₂ circle in a cut class is counted once; its same-class
cardinality-minus-two certificate pays it. The cut and uncut costs sum
exactly to the one true circle continuation budget.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I]

noncomputable local instance schurCutH2BudgetQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

def CircleClassHasRowCut (τ : I→ FramedShape) (l : I→ℕ) (P : RawPairing τ l (fun _=>0))
    (K : Quotient (circleSetoid τ l (fun _=>0) P)) : Prop:=
  ∃R : Quotient (rowSetoid τ l (fun _=>0) P),
    (circleRowCutBoundary τ l (fun _=>0) P R K).Nonempty

noncomputable def cutCircleContinuationCost (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) : ℕ:=
  ∑K : Quotient (circleSetoid τ l (fun _=>0) P),if CircleClassHasRowCut τ l P K then
    (quotientPhysicalSupport (circleSetoid τ l (fun _=>0) P) K).card-2 else 0

noncomputable def uncutCircleContinuationCost (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) : ℕ:=
  ∑K : Quotient (circleSetoid τ l (fun _=>0) P),if CircleClassHasRowCut τ l P K then 0 else
    (quotientPhysicalSupport (circleSetoid τ l (fun _=>0) P) K).card-2

 theorem cut_uncut_circleContinuationCost (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) :
    cutCircleContinuationCost τ l P+uncutCircleContinuationCost τ l P=
      quotientContinuationCost (circleSetoid τ l (fun _=>0) P):=by
  unfold cutCircleContinuationCost uncutCircleContinuationCost quotientContinuationCost
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro K _
  by_cases h : CircleClassHasRowCut τ l P K <;> simp only [h,ite_true,ite_false,add_zero,zero_add]

noncomputable def cutSourceH2Circles (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) : Finset (Circle τ l):=
  Finset.univ.filter (fun c=>IsSourceH2Circle τ l c ∧
    CircleClassHasRowCut τ l P (Quotient.mk (circleSetoid τ l (fun _=>0) P) c))

 theorem cutSourceH2Circles_card_le_cutContinuation (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0)) :
    (cutSourceH2Circles τ l P).card≤ cutCircleContinuationCost τ l P:=by
  classical
  let A:=cutSourceH2Circles τ l P
  have hpoint (K : Quotient (circleSetoid τ l (fun _=>0) P)) :
      (A.filter (fun c=>Quotient.mk (circleSetoid τ l (fun _=>0) P) c=K)).card≤
        if CircleClassHasRowCut τ l P K then
          (quotientPhysicalSupport (circleSetoid τ l (fun _=>0) P) K).card-2 else 0:=by
    by_cases hcut : CircleClassHasRowCut τ l P K
    · rw [ite_eq_left hcut]
      obtain ⟨R,hR⟩:=hcut
      have hb:=sourceH2CirclesInClass_card_le_continuation_of_rowCut τ l hshape P R K hR
      have hsub : A.filter (fun c=>Quotient.mk (circleSetoid τ l (fun _=>0) P) c=K)⊆
          sourceH2CirclesInClass τ l P K:=by
        intro c hc
        obtain ⟨hcA,hcK⟩:=Finset.mem_filter.mp hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcK⟩,
          (Finset.mem_filter.mp hcA).2.1⟩
      exact (Finset.card_le_card hsub).trans hb
    · have he : A.filter (fun c=>Quotient.mk (circleSetoid τ l (fun _=>0) P) c=K)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro c hc
        obtain ⟨hcA,hcK⟩:=Finset.mem_filter.mp hc
        have hh:=(Finset.mem_filter.mp hcA).2.2
        rw [hcK] at hh
        exact hcut hh
      rw [he,Finset.card_empty,ite_eq_right hcut]
  have hs:=Finset.sum_card_fiberwise_eq_card_filter A
    (Finset.univ : Finset (Quotient (circleSetoid τ l (fun _=>0) P)))
    (Quotient.mk (circleSetoid τ l (fun _=>0) P))
  simp only [Finset.mem_univ,Finset.filter_true] at hs
  unfold cutCircleContinuationCost
  change A.card≤_
  rw [←hs]
  exact Finset.sum_le_sum (fun K _=>hpoint K)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
