import graph.offdiag.schur.uncut_row_label
import graph.offdiag.schur.normal.incidence_equiv
import graph.finite.quotient.boundary_merge
import graph.offdiag.schur.normal.h2_receiver
import graph.vertical.root.pair.source.collision_expansion

/-!
# H2

This module collects the following parts, each in its own section:

- `cut_circle_charge`: An actual row-cut crossing pays source H₂ circles sharply
- `any_port_receiver_charge`: An actual H₁ receiver of a normal source H₂ row pays circle excess
- `any_port_anomaly_count`: Actual normal-row H₂-to-H₁ anomalies fit the circle budget
- `factor_row_unique`: At most one actual H₂ factor at each Schur physical row
-/

/-! ## `cut_circle_charge` -/

section

/-! # An actual row-cut crossing pays source H₂ circles sharply

A source H₂ circle has both original Gaussian ports on one source row.
It therefore never crosses a generated row cut. One true crossing circle
forces a second by the original matching parity, leaving two non-H₂
physical circles in the SAME generated circle class. All source-H₂
circles of that class fit in its exact continuation excess, without a
three-times-cardinality or independent witness-address loss.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I]

noncomputable local instance schurH2CutQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

omit [Fintype I] in
/-- Exact original-factor coverage of a physical H₂ source circle. -/
theorem source_h2_circle_port_factor (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I)
    (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2)) (h2 : (τ b).edge q c=2)
    (z : GlobalSlots (sectorDegree τ l (fun _=>0)))
    (hz : factorCircle τ l z.1=.inl ⟨b,c⟩) :
    z.1=.inl ⟨b,.inl (.inl (q,c))⟩:=by
  let u0 : VerticalRootPairGramWick.SourceRowSlots (τ b) q:=⟨c,⟨0,by omega⟩⟩
  let u1 : VerticalRootPairGramWick.SourceRowSlots (τ b) q:=⟨c,⟨1,by omega⟩⟩
  let z0 : {w : GlobalSlots (sectorDegree τ l (fun _=>0)) // factorCircle τ l w.1=.inl ⟨b,c⟩}:=
    ⟨sourceRawSlot τ l (fun _=>0) b q u0,rfl⟩
  let z1 : {w : GlobalSlots (sectorDegree τ l (fun _=>0)) // factorCircle τ l w.1=.inl ⟨b,c⟩}:=
    ⟨sourceRawSlot τ l (fun _=>0) b q u1,rfl⟩
  have hn : z1≠z0:=by
    intro he
    have hv:=congrArg (fun w : {w : GlobalSlots (sectorDegree τ l (fun _=>0)) //
      factorCircle τ l w.1=.inl ⟨b,c⟩}=>w.val.2.val) he
    change (1 : ℕ)=0 at hv
    omega
  obtain ⟨u,hu,hunique⟩:=(Nat.card_eq_two_iff' z0).mp
    (physicalCircleFiber_card_two τ l hshape (.inl ⟨b,c⟩))
  let w : {w : GlobalSlots (sectorDegree τ l (fun _=>0)) // factorCircle τ l w.1=.inl ⟨b,c⟩}:=⟨z,hz⟩
  by_cases he : w=z0
  · exact congrArg (fun a=>a.val.1) he
  · have he' : w=z1:=(hunique w he).trans (hunique z1 hn).symm
    exact congrArg (fun a=>a.val.1) he'

def IsSourceH2Circle (τ : I→ FramedShape) (l : I→ℕ) : Circle τ l→ Prop
  | .inl ⟨b,c⟩=>∃q : Fin (τ b).squares,(τ b).edge q c=2
  | .inr _=>False

 theorem sourceH2Circle_not_rowCutBoundary (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (R : Quotient (rowSetoid τ l (fun _=>0) P))
    (C : Quotient (circleSetoid τ l (fun _=>0) P)) (c : Circle τ l)
    (hc : IsSourceH2Circle τ l c) :
    c∉circleRowCutBoundary τ l (fun _=>0) P R C:=by
  intro hboundary
  have hcount:=((Finset.mem_filter.mp hboundary).2).2
  cases c with
  | inr c=>exact hc
  | inl c=>
    rcases c with ⟨b,c⟩
    obtain ⟨q,h2⟩:=hc
    let F:={z : GlobalSlots (sectorDegree τ l (fun _=>0)) //
      factorCircle τ l z.1=.inl ⟨b,c⟩ ∧
        Quotient.mk (rowSetoid τ l (fun _=>0) P) (factorRow τ l z.1)=R}
    have hcard : Nat.card F=1:=hcount
    have hp : 0< Fintype.card F:=by rw [←Nat.card_eq_fintype_card,hcard];omega
    obtain ⟨w⟩:=Fintype.card_pos_iff.mp hp
    have hwrow : factorRow τ l w.val.1=.inl ⟨b,q⟩:=by
      rw [source_h2_circle_port_factor τ l hshape b q c h2 w.val w.property.1]
      rfl
    have hr : Quotient.mk (rowSetoid τ l (fun _=>0) P) (.inl ⟨b,q⟩)=R:=by
      rw [←hwrow]
      exact w.property.2
    let f : Fin 2→ F:=fun i=>
      ⟨sourceRawSlot τ l (fun _=>0) b q ⟨c,Fin.cast h2.symm i⟩,rfl,hr⟩
    have hi : Function.Injective f:=by
      intro i j he
      exact Fin.ext (congrArg (fun a : F=>a.val.2.val) he)
    have hb:=Nat.card_le_card_of_injective f hi
    rw [Nat.card_fin,hcard] at hb
    omega

noncomputable def sourceH2CirclesInClass (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (C : Quotient (circleSetoid τ l (fun _=>0) P)) :
    Finset (Circle τ l):=
  (quotientPhysicalSupport (circleSetoid τ l (fun _=>0) P) C).filter (IsSourceH2Circle τ l)

/-- A genuine crossing certificate pays every source-H₂ physical circle
in this same class by exactly its cardinality-minus-two budget. -/
theorem sourceH2CirclesInClass_card_le_continuation_of_rowCut
    (τ : I→ FramedShape) (l : I→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l (fun _=>0))
    (R : Quotient (rowSetoid τ l (fun _=>0) P))
    (C : Quotient (circleSetoid τ l (fun _=>0) P))
    (hcross : (circleRowCutBoundary τ l (fun _=>0) P R C).Nonempty) :
    (sourceH2CirclesInClass τ l P C).card≤
      (quotientPhysicalSupport (circleSetoid τ l (fun _=>0) P) C).card-2:=by
  classical
  obtain ⟨c,hc⟩:=hcross
  obtain ⟨c',hc',hne⟩:=circleRowCutBoundary_has_other τ l hshape P R C c hc
  let A:=sourceH2CirclesInClass τ l P C
  let S:=quotientPhysicalSupport (circleSetoid τ l (fun _=>0) P) C
  have hnot (e : Circle τ l) (he : e∈circleRowCutBoundary τ l (fun _=>0) P R C) : e∉A:=by
    intro heA
    exact sourceH2Circle_not_rowCutBoundary τ l hshape P R C e
      (Finset.mem_filter.mp heA).2 he
  have hmem (e : Circle τ l) (he : e∈circleRowCutBoundary τ l (fun _=>0) P R C) : e∈S:=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.1⟩
  have hsub : insert c (insert c' A)⊆S:=by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hmem _ hc
    · rcases Finset.mem_insert.mp he with rfl | he
      · exact hmem _ hc'
      · exact (Finset.mem_filter.mp he).1
  have hcnot : c∉insert c' A:=by
    simp only [Finset.mem_insert,not_or]
    exact ⟨hne.symm,hnot c hc⟩
  have hb:=Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hcnot,Finset.card_insert_of_notMem (hnot c' hc')] at hb
  change A.card≤ S.card-2
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `any_port_receiver_charge` -/

section

/-! # An actual H₁ receiver of a normal source H₂ row pays circle excess

Normality is the cardinality of the genuine generated row support, not a
numerical no-collision premise. If one original H₂ port lands in an H₁
factor, its physical receiver circle has exactly one port in that row
class. Original source injections exclude a second old-source port;
incidence injectivity excludes a second port at the receiver row. Actual
cut parity then pays all source H₂ circles in this class by its exact
continuation budget.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I] {d m : ℕ}

noncomputable local instance schurH2AnyPortReceiverChargeQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

section Actual
variable (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (b : I) (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (h2 : (τ b).edge q c=2) (j : Fin ((τ b).edge q c))
include hshape h2

 theorem normal_source_h2_h1_receiver_atPort_has_rowCut
    (hnormal : Nat.card {r : Row τ l //
      Quotient.mk (rowSetoid τ l (fun _=>0) W.val) r=
        Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl ⟨b,q⟩)}=2)
    (h1 : sectorDegree τ l (fun _=>0)
      (W.val.val (sourceSlot τ l (fun b=>(0,X b)) b q ⟨c,j⟩)).1=1) :
    (circleRowCutBoundary τ l (fun _=>0) W.val
      (Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl ⟨b,q⟩))
      (Quotient.mk (circleSetoid τ l (fun _=>0) W.val) (.inl ⟨b,c⟩))).Nonempty:=by
  classical
  let x : VerticalDiagonalMixedRootWick.Assignment I d:=fun b=>(0,X b)
  let u0 : VerticalRootPairGramWick.SourceRowSlots (τ b) q:=⟨c,j⟩
  let z:=sourceSlot τ l x b q u0
  let y:=W.val.val z
  let r:=factorRow τ l y.1
  let t:=factorCircle τ l y.1
  let R:=Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl ⟨b,q⟩)
  let K:=Quotient.mk (circleSetoid τ l (fun _=>0) W.val) (.inl ⟨b,c⟩)
  have hyR : Quotient.mk (rowSetoid τ l (fun _=>0) W.val) r=R:=
    Quotient.sound (rowSetoid_mate τ l (fun _=>0) W.val z)
  have hyK : Quotient.mk (circleSetoid τ l (fun _=>0) W.val) t=K:=
    Quotient.sound (circleSetoid_mate τ l (fun _=>0) W.val z)
  have hrne : r≠.inl ⟨b,q⟩:=source_slot_mate_row_ne τ l S C A D x W b q u0
  let V:={a : Row τ l //Quotient.mk (rowSetoid τ l (fun _=>0) W.val) a=R}
  let a0 : V:=⟨.inl ⟨b,q⟩,rfl⟩
  let a1 : V:=⟨r,hyR⟩
  have h10 : a1≠a0:=by intro he;exact hrne (congrArg Subtype.val he)
  obtain ⟨v,hv,hunique⟩:=(Nat.card_eq_two_iff' a0).mp hnormal
  have hcover (a : Row τ l) (ha : Quotient.mk (rowSetoid τ l (fun _=>0) W.val) a=R) :
      a=.inl ⟨b,q⟩ ∨a=r:=by
    let a' : V:=⟨a,ha⟩
    by_cases he : a'=a0
    · exact Or.inl (congrArg Subtype.val he)
    · exact Or.inr (congrArg Subtype.val ((hunique a' he).trans (hunique a1 h10).symm))
  have htne : t≠.inl ⟨b,c⟩:=source_slot_mate_interior_circle_ne τ l S C A D x W b q u0
    (source_index_ge_two_is_interior (τ b) (hshape b) q c (by omega))
  have hone (w : GlobalSlots (sectorDegree τ l (fun _=>0)))
      (hwt : factorCircle τ l w.1=t)
      (hwR : Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (factorRow τ l w.1)=R) : w=y:=by
    rcases hcover (factorRow τ l w.1) hwR with hrow | hrow
    · obtain ⟨u,hu⟩:=sourceRawSlot_covers τ l (fun _=>0) b q ⟨w,hrow⟩
      change sourceRawSlot τ l (fun _=>0) b q u=w at hu
      have hwu : Quotient.mk (circleSetoid τ l (fun _=>0) W.val) (.inl ⟨b,u.1⟩)=K:=by
        change Quotient.mk (circleSetoid τ l (fun _=>0) W.val)
          (factorCircle τ l (sourceRawSlot τ l (fun _=>0) b q u).1)=K
        rw [hu,hwt]
        exact hyK
      have huc : u.1=c:=sourceCircleClass_injective τ l S C A D x W b hwu
      have hcw : factorCircle τ l w.1=.inl ⟨b,c⟩:=by
        rw [←hu]
        change (Sum.inl (⟨b,u.1⟩ : SourceCircles τ) : Circle τ l)=.inl ⟨b,c⟩
        rw [huc]
      exact False.elim (htne (hwt.symm.trans hcw))
    · have hf : w.1=y.1:=factorRowCircle_injective τ l (Prod.ext hrow hwt)
      by_contra hne
      have hh:=two_distinct_slots_same_factor_degree_ge_two τ l (fun _=>0) w y hne hf
      rw [hf] at hh
      change 2 ≤ sectorDegree τ l (fun _=>0) y.1 at hh
      have hy1 : sectorDegree τ l (fun _=>0) y.1=1:=h1
      omega
  have hcount : circleRowSlotCount τ l (fun _=>0) W.val R t=1:=by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨y,rfl,hyR⟩,?_⟩
    intro w
    exact Subtype.ext (hone w.val w.property.1 w.property.2)
  exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyK,hcount⟩⟩

 theorem normal_source_h2_h1_receiver_atPort_pays_circle_continuation
    (hnormal : Nat.card {r : Row τ l //
      Quotient.mk (rowSetoid τ l (fun _=>0) W.val) r=
        Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl ⟨b,q⟩)}=2)
    (h1 : sectorDegree τ l (fun _=>0)
      (W.val.val (sourceSlot τ l (fun b=>(0,X b)) b q ⟨c,j⟩)).1=1) :
    (sourceH2CirclesInClass τ l W.val
      (Quotient.mk (circleSetoid τ l (fun _=>0) W.val) (.inl ⟨b,c⟩))).card≤
        (quotientPhysicalSupport (circleSetoid τ l (fun _=>0) W.val)
          (Quotient.mk (circleSetoid τ l (fun _=>0) W.val) (.inl ⟨b,c⟩))).card-2:=
  sourceH2CirclesInClass_card_le_continuation_of_rowCut τ l hshape W.val _ _
    (normal_source_h2_h1_receiver_atPort_has_rowCut τ l S C A D X W hshape b q c h2 j hnormal h1)

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `any_port_anomaly_count` -/

section

/-! # Actual normal-row H₂-to-H₁ anomalies fit the circle budget

The bad physical circles are computed from the SAME actual raw pairing:
a genuine generated-normal source row and an original H₁ receiver.
Fiberwise parity leaves two non-H₂ circles, paying all bad source circles
by the true quotient continuation sum. No independently chosen witnesses
or receiver addresses enter the count.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I]

noncomputable local instance schurAnyPortBadH2QuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

def IsNormalRowH2AnyH1Anomaly (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (a : Circle τ l) : Prop:=
  ∃(b : I)(q : Fin (τ b).squares)(c : Fin ((τ b).interior+2))
    (_h2 : (τ b).edge q c=2),a=.inl ⟨b,c⟩ ∧
      Nat.card {r : Row τ l //Quotient.mk (rowSetoid τ l (fun _=>0) P) r=
        Quotient.mk (rowSetoid τ l (fun _=>0) P) (.inl ⟨b,q⟩)}=2 ∧
      ∃j : Fin ((τ b).edge q c),sectorDegree τ l (fun _=>0)
        (P.val (sourceRawSlot τ l (fun _=>0) b q ⟨c,j⟩)).1=1

omit [Fintype I] in
noncomputable def normalRowH2AnyH1Anomalies (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) : Finset (Circle τ l):=
  Finset.univ.filter (IsNormalRowH2AnyH1Anomaly τ l P)

 omit [Fintype I] in
 theorem normalRowH2AnyH1Anomaly_is_sourceH2 (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (a : Circle τ l)
    (ha : IsNormalRowH2AnyH1Anomaly τ l P a) : IsSourceH2Circle τ l a:=by
  obtain ⟨b,q,c,h2,rfl,_,_⟩:=ha
  exact ⟨q,h2⟩

 theorem normalRowH2AnyH1Anomalies_card_le_circleContinuation {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    (normalRowH2AnyH1Anomalies τ l W.val).card≤
      quotientContinuationCost (circleSetoid τ l (fun _=>0) W.val):=by
  classical
  let B:=normalRowH2AnyH1Anomalies τ l W.val
  have hpoint (K : Quotient (circleSetoid τ l (fun _=>0) W.val)) :
      (B.filter (fun c=>Quotient.mk (circleSetoid τ l (fun _=>0) W.val) c=K)).card≤
        (quotientPhysicalSupport (circleSetoid τ l (fun _=>0) W.val) K).card-2:=by
    by_cases hempty : B.filter (fun c=>Quotient.mk (circleSetoid τ l (fun _=>0) W.val) c=K)=∅
    · rw [hempty,Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨a,ha⟩:=Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨haB,haK⟩:=Finset.mem_filter.mp ha
    obtain ⟨b,q,c,h2,hac,hnormal,h1⟩:=(Finset.mem_filter.mp haB).2
    obtain ⟨j,h1⟩:=h1
    have h1' : sectorDegree τ l (fun _=>0)
        (W.val.val (sourceSlot τ l (fun b=>(0,X b)) b q ⟨c,j⟩)).1=1:=by
      change sectorDegree τ l (fun _=>0)
        (W.val.val (sourceSlot τ l (fun b=>(0,X b)) b q ⟨c,j⟩)).1=1 at h1
      exact h1
    have hb:=normal_source_h2_h1_receiver_atPort_pays_circle_continuation
      τ l S C A D X W hshape b q c h2 j hnormal h1'
    have hcK : Quotient.mk (circleSetoid τ l (fun _=>0) W.val) (.inl ⟨b,c⟩)=K:=by
      rw [←hac]
      exact haK
    rw [hcK] at hb
    have hsub : B.filter (fun c=>Quotient.mk (circleSetoid τ l (fun _=>0) W.val) c=K)⊆
        sourceH2CirclesInClass τ l W.val K:=by
      intro e he
      obtain ⟨heB,heK⟩:=Finset.mem_filter.mp he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,heK⟩,?_⟩
      exact normalRowH2AnyH1Anomaly_is_sourceH2 τ l W.val e (Finset.mem_filter.mp heB).2
    exact (Finset.card_le_card hsub).trans hb
  have hs:=Finset.sum_card_fiberwise_eq_card_filter B
    (Finset.univ : Finset (Quotient (circleSetoid τ l (fun _=>0) W.val)))
    (Quotient.mk (circleSetoid τ l (fun _=>0) W.val))
  simp only [Finset.mem_univ,Finset.filter_true] at hs
  unfold quotientContinuationCost
  change B.card≤∑K : Quotient (circleSetoid τ l (fun _=>0) W.val),
    ((quotientPhysicalSupport (circleSetoid τ l (fun _=>0) W.val) K).card-2)
  rw [←hs]
  exact Finset.sum_le_sum (fun K _=>hpoint K)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `factor_row_unique` -/

section

/-! # At most one actual H₂ factor at each Schur physical row

All proper physical circles have two original slots, bounding every
literal Hermite degree by two. The proper-source grammar excludes two H₂
circles on one old row; the only other H₂ factor is the single output
root at position zero. These are exact original-color facts.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I]

 theorem sectorDegree_le_two_of_proper_source (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (f : Factor τ l) :
    sectorDegree τ l (fun _=>0) f≤2:=by
  let F:={z : GlobalSlots (sectorDegree τ l (fun _=>0)) //
    factorCircle τ l z.1=factorCircle τ l f}
  let e : Fin (sectorDegree τ l (fun _=>0) f)→ F:=fun i=>⟨⟨f,i⟩,rfl⟩
  have hi : Function.Injective e:=by
    intro i j he
    exact Fin.ext (congrArg (fun z : F=>z.val.2.val) he)
  have h:=Nat.card_le_card_of_injective e hi
  rw [Nat.card_fin] at h
  exact h.trans_eq (physicalCircleFiber_card_two τ l hshape (factorCircle τ l f))

 theorem sectorDegree_two_cases (τ : I→ FramedShape) (l : I→ℕ) (f : Factor τ l)
    (hf : sectorDegree τ l (fun _=>0) f=2) :
    (∃(b : I)(q : Fin (τ b).squares)(c : Fin ((τ b).interior+2)),
      f=.inl ⟨b,.inl (.inl (q,c))⟩ ∧(τ b).edge q c=2) ∨
      ∃b : I,f=.inr b:=by
  cases f with
  | inr b=>exact Or.inr ⟨b,rfl⟩
  | inl f=>
    rcases f with ⟨b,f⟩
    cases f with
    | inr f=>change (1 : ℕ)=2 at hf;omega
    | inl f=>
      cases f with
      | inr u=>change (1 : ℕ)=2 at hf;omega
      | inl f=>
        rcases f with ⟨q,c⟩
        exact Or.inl ⟨b,q,c,rfl,hf⟩

 theorem sectorDegree_two_factorRow_injective (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (f g : Factor τ l)
    (hf : sectorDegree τ l (fun _=>0) f=2) (hg : sectorDegree τ l (fun _=>0) g=2)
    (hr : factorRow τ l f=factorRow τ l g) : f=g:=by
  rcases sectorDegree_two_cases τ l f hf with ⟨b,q,c,rfl,hc⟩ | ⟨b,rfl⟩
  · rcases sectorDegree_two_cases τ l g hg with ⟨b',q',c',rfl,hc'⟩ | ⟨b',rfl⟩
    · change (Sum.inl (⟨b,q⟩ : VerticalRootPairGramWick.SourceRows τ) : Row τ l)=.inl ⟨b',q'⟩ at hr
      have hb:=congrArg Sigma.fst (Sum.inl.inj hr)
      change b=b' at hb
      subst b'
      have hq : q=q':=Fin.ext (congrArg (fun a : VerticalRootPairGramWick.SourceRows τ=>a.2.val) (Sum.inl.inj hr))
      subst q'
      have hcc:=VerticalRootPairGramWick.source_two_h2_circles_row_eq_forces_circle_eq
        (hshape b) q c c' hc hc'
      subst c'
      rfl
    · cases hr
  · rcases sectorDegree_two_cases τ l g hg with ⟨b',q',c',rfl,hc'⟩ | ⟨b',rfl⟩
    · cases hr
    · have hb:=congrArg (rowCopy τ l) hr
      change b=b' at hb
      exact congrArg Sum.inr hb

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
