import graph.offdiag.schur.generated_circle_commutation
import graph.offdiag.schur.endpoint.pt_count
import graph.offdiag.schur.source.boundary_angular_pair
import graph.two.slot_row_mate_recovery
import graph.quartic.row_cycle_splice

/-! Actual Schur original-slot data for the proved paired exploration.
The bad set is computed from true generated row/circle supports, original
row returns, actual large PT slots, and output roots, then saturated by
the true row quotient. The actual Wick involution satisfies every local
cover identity. No bad-set cardinality or global reader is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type*} [Fintype I]

noncomputable def generatedRowFiberCard (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (r : Row τ l) : ℕ:=
  Nat.card {a : Row τ l //Quotient.mk (rowSetoid τ l (fun _=>0) P) a=
    Quotient.mk (rowSetoid τ l (fun _=>0) P) r}

noncomputable def generatedCircleFiberCard (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (c : Circle τ l) : ℕ:=
  Nat.card {a : Circle τ l //Quotient.mk (circleSetoid τ l (fun _=>0) P) a=
    Quotient.mk (circleSetoid τ l (fun _=>0) P) c}

def SchurCoverBadAt (τ : I→ FramedShape) (l : I→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l (fun _=>0)) (r : Row τ l) : Prop:=
  generatedRowFiberCard τ l P r≠2 ∨ (∃b,r=Sum.inr ⟨b,0⟩) ∨
    (∃z : GlobalSlots (sectorDegree τ l (fun _=>0)),factorRow τ l z.1=r ∧factorRow τ l (P.val z).1=r) ∨
    ∃z : GlobalSlots (sectorDegree τ l (fun _=>0)),factorRow τ l z.1=r ∧
      (z∈largePairSlots (rawSlotMatching τ l (fun _=>0) P) (sourceAngularMatching τ l hshape) ∨
        generatedCircleFiberCard τ l P (factorCircle τ l z.1)≠2)

noncomputable def schurCoverBadRows (τ : I→ FramedShape) (l : I→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l (fun _=>0)) : Finset (Row τ l):=
  Finset.univ.filter (fun r=>∃a : Row τ l,
    Quotient.mk (rowSetoid τ l (fun _=>0) P) a=Quotient.mk (rowSetoid τ l (fun _=>0) P) r ∧
      SchurCoverBadAt τ l hshape P a)

 theorem schurCover_badAt_mem (τ : I→ FramedShape) (l : I→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l (fun _=>0)) (r : Row τ l) (h : SchurCoverBadAt τ l hshape P r) :
    r∈schurCoverBadRows τ l hshape P:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,rfl,h⟩

 theorem schurCoverBadRows_same_class (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0)) (r s : Row τ l)
    (hrs : Quotient.mk (rowSetoid τ l (fun _=>0) P) r=Quotient.mk (rowSetoid τ l (fun _=>0) P) s) :
    r∈schurCoverBadRows τ l hshape P ↔s∈schurCoverBadRows τ l hshape P:=by
  simp only [schurCoverBadRows,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,hb⟩
    exact ⟨a,ha.trans hrs,hb⟩
  · rintro ⟨a,ha,hb⟩
    exact ⟨a,ha.trans hrs.symm,hb⟩

 theorem schurCover_output_mem (τ : I→ FramedShape) (l : I→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l (fun _=>0)) (b : I) : Sum.inr ⟨b,0⟩∈schurCoverBadRows τ l hshape P:=
  schurCover_badAt_mem τ l hshape P _ (Or.inr (Or.inl ⟨b,rfl⟩))

section Good
variable (τ : I→ FramedShape) (l : I→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l (fun _=>0)) (r : Row τ l) (hr : r∉schurCoverBadRows τ l hshape P)
include hr

 theorem schurCover_good_row_two : generatedRowFiberCard τ l P r=2:=by
  by_contra h
  exact hr (schurCover_badAt_mem τ l hshape P r (Or.inl h))

 theorem schurCover_good_no_return (z : GlobalSlots (sectorDegree τ l (fun _=>0))) (hz : factorRow τ l z.1=r) :
    factorRow τ l (P.val z).1≠r:=by
  intro hp
  exact hr (schurCover_badAt_mem τ l hshape P r (Or.inr (Or.inr (Or.inl ⟨z,hz,hp⟩))))

 theorem schurCover_good_not_large (z : GlobalSlots (sectorDegree τ l (fun _=>0))) (hz : factorRow τ l z.1=r) :
    z∉largePairSlots (rawSlotMatching τ l (fun _=>0) P) (sourceAngularMatching τ l hshape):=by
  intro hp
  exact hr (schurCover_badAt_mem τ l hshape P r (Or.inr (Or.inr (Or.inr ⟨z,hz,Or.inl hp⟩))))

 theorem schurCover_good_circle_two (z : GlobalSlots (sectorDegree τ l (fun _=>0))) (hz : factorRow τ l z.1=r) :
    generatedCircleFiberCard τ l P (factorCircle τ l z.1)=2:=by
  by_contra hp
  exact hr (schurCover_badAt_mem τ l hshape P r (Or.inr (Or.inr (Or.inr ⟨z,hz,Or.inr hp⟩))))

 theorem schurCover_good_whole_row
    (z w : GlobalSlots (sectorDegree τ l (fun _=>0))) (hz : factorRow τ l z.1=r) (hw : factorRow τ l w.1=r) :
    factorRow τ l (P.val z).1=factorRow τ l (P.val w).1:=by
  let K:=rowSetoid τ l (fun _=>0) P
  let V:={a : Row τ l //Quotient.mk K a=Quotient.mk K r}
  let a0 : V:=⟨r,rfl⟩
  let a1 : V:=⟨factorRow τ l (P.val z).1,
    (Quotient.sound (rowSetoid_mate τ l (fun _=>0) P z)).trans (congrArg (Quotient.mk K) hz)⟩
  let a2 : V:=⟨factorRow τ l (P.val w).1,
    (Quotient.sound (rowSetoid_mate τ l (fun _=>0) P w)).trans (congrArg (Quotient.mk K) hw)⟩
  have h1 : a1≠a0:=fun h=>schurCover_good_no_return τ l hshape P r hr z hz (congrArg Subtype.val h)
  have h2 : a2≠a0:=fun h=>schurCover_good_no_return τ l hshape P r hr w hw (congrArg Subtype.val h)
  obtain ⟨a,ha,hu⟩:=(Nat.card_eq_two_iff' a0).mp (schurCover_good_row_two τ l hshape P r hr)
  exact congrArg Subtype.val ((hu a1 h1).trans (hu a2 h2).symm)

end Good

noncomputable def schurPairedCoverData (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0)) :
    QuarticPairedCoverData (GlobalSlots (sectorDegree τ l (fun _=>0))) (Row τ l) where
  row z:=factorRow τ l z.1
  circle:=physicalCircleMatching τ l hshape
  angle:=sourceAngularMatching τ l hshape
  badRows:=schurCoverBadRows τ l hshape P
  rowChart r _:=angularRowSlotsEquiv τ l hshape r
  angle_chart r _ u:=by
    have h:=sourceAngularMatching_chart τ l hshape r u.1 u.2
    have he (j : Fin 2) : Equiv.swap (0 : Fin 2) 1 j=j.rev:=by fin_cases j <;> rfl
    rw [he] at h
    exact h.symm
  knownBadMate z:=P.val z.val

 theorem schurPairedCoverData_actual_valid {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2) :
    (schurPairedCoverData τ l hshape W.val).Valid (rawSlotMatching τ l (fun _=>0) W.val):=by
  let P:=W.val
  let B:=schurCoverBadRows τ l hshape P
  let T:=sourceAngularMatching τ l hshape
  have hPT:=schurEndpoint_no_common_mate τ l S C A D X W hshape hD T
    (sourceAngularMatching_row τ l hshape) (sourceAngularMatching_walk_rev τ l hshape)
  refine ⟨fun _ _=>rfl,?_,?_,?_,?_,?_⟩
  · intro r hr u
    exact schurCover_good_whole_row τ l hshape P r hr
      (angularRowSlotsEquiv τ l hshape r u).val (angularRowSlotsEquiv τ l hshape r (0,0)).val
      (angularRowSlotsEquiv τ l hshape r u).property (angularRowSlotsEquiv τ l hshape r (0,0)).property
  · intro r hr
    let z:=(angularRowSlotsEquiv τ l hshape r (0,0)).val
    have hz : factorRow τ l z.1=r:=(angularRowSlotsEquiv τ l hshape r (0,0)).property
    have he : Quotient.mk (rowSetoid τ l (fun _=>0) P) (factorRow τ l (P.val z).1)=
        Quotient.mk (rowSetoid τ l (fun _=>0) P) r:=
      (Quotient.sound (rowSetoid_mate τ l (fun _=>0) P z)).trans
        (congrArg (Quotient.mk (rowSetoid τ l (fun _=>0) P)) hz)
    intro hb
    exact hr ((schurCoverBadRows_same_class τ l hshape P _ r he).mp hb)
  · intro r hr
    exact schurCover_good_no_return τ l hshape P r hr _ (angularRowSlotsEquiv τ l hshape r (0,0)).property
  · intro z hz
    exact pairMatchings_commute_of_not_mem_largePairSlots (rawSlotMatching τ l (fun _=>0) P) T hPT z
      (schurCover_good_not_large τ l hshape P _ hz z rfl)
  · intro z hz
    exact generatedNormalCircle_matching_commute τ l hshape P z
      (schurCover_good_circle_two τ l hshape P _ hz z rfl)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
