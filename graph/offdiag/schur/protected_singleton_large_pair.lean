import graph.offdiag.schur.source.slot_connectivity
import graph.offdiag.schur.source.boundary_angular_pair
import graph.offdiag.schur.endpoint.pt_count
import graph.offdiag.schur.normal.h2_factor_alignment
import graph.two.slot_row_mate_recovery
import graph.vertical.initial.mp_defect

/-!
# Protected singleton large pair

This module collects the following parts, each in its own section:

- `budget_h2_factor_alignment`: Every source H₂ outside the genuine budget has one whole-factor receiver
- `constraint_slot_closure`: The actual constraint-color kernel follows from local original generators
- `protected_singleton_large_pair`: Every singleton protected Schur circle pays a genuine large PT slot. A source boundary return commuting with T would put both distinct source boundary columns on the same original source row, which is
-/

/-! ## `budget_h2_factor_alignment` -/

section

/-! # Every source H₂ outside the genuine budget has one whole-factor receiver

The exceptional set is computed from the original matching. Its complement
forces the actual row fiber to have two elements and excludes every original
H₁ receiver by the actual row-cut witness. Both original ports therefore
land in a single genuine degree-two factor, without a receiver address or
alignment premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I] {d m : ℕ}

noncomputable local instance schurBudgetAlignmentQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

 theorem sourceH2_nonanomaly_factor_alignment
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b)) (a : SourceH2Incidence τ)
    (hgood : a∉sourceH2Anomalies τ l W.val) :
    ∃g : Factor τ l,sectorDegree τ l (fun _=>0) g=2 ∧
      ∀i : Fin 2,(W.val.val (sourceH2IncidenceSlot τ l a i)).1=g:=by
  classical
  have hg : ¬CircleClassHasRowCut τ l W.val
      (Quotient.mk (circleSetoid τ l (fun _=>0) W.val) (sourceH2IncidenceCircle τ l a)) ∧
      (quotientPhysicalSupport (rowSetoid τ l (fun _=>0) W.val)
        (Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (sourceH2IncidenceRow τ l a))).card=2:=by
    simpa only [sourceH2Anomalies,Finset.mem_filter,Finset.mem_univ,true_and,
      not_or,not_not] using hgood
  have hn : Nat.card {r : Row τ l //
      Quotient.mk (rowSetoid τ l (fun _=>0) W.val) r=
        Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl ⟨a.1,a.2.val.1⟩)}=2:=by
    let F:=quotientPhysicalSupport (rowSetoid τ l (fun _=>0) W.val)
      (Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (sourceH2IncidenceRow τ l a))
    let e : {r : Row τ l //
        Quotient.mk (rowSetoid τ l (fun _=>0) W.val) r=
          Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl ⟨a.1,a.2.val.1⟩)} ≃ F:=
      Equiv.subtypeEquivRight (fun r=>by
        change _ ↔ r∈quotientPhysicalSupport (rowSetoid τ l (fun _=>0) W.val)
          (Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (sourceH2IncidenceRow τ l a))
        constructor
        · intro h
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
        · intro h
          exact (Finset.mem_filter.mp h).2)
    have hc:=Nat.card_congr e
    have hf : Nat.card F=F.card:=by simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact hc.trans (hf.trans hg.2)
  have hnot : (Sum.inl (⟨a.1,a.2.val.2⟩ : SourceCircles τ) : Circle τ l)∉
      normalRowH2AnyH1Anomalies τ l W.val:=by
    intro hbad
    obtain ⟨b,q,c,h2,he,hnormal,j,h1⟩:=(Finset.mem_filter.mp hbad).2
    have hc : (.inl ⟨b,c⟩ : Circle τ l)=sourceH2IncidenceCircle τ l a:=he.symm
    have h1' : sectorDegree τ l (fun _=>0)
        (W.val.val (sourceSlot τ l (fun b=>(0,X b)) b q ⟨c,j⟩)).1=1:=by
      change sectorDegree τ l (fun _=>0)
        (W.val.val (sourceSlot τ l (fun b=>(0,X b)) b q ⟨c,j⟩)).1=1 at h1
      exact h1
    have hw:=normal_source_h2_h1_receiver_atPort_has_rowCut
      τ l S C A D X W hshape b q c h2 j hnormal h1'
    apply hg.1
    rw [←hc]
    exact ⟨_,hw⟩
  obtain ⟨g,hg2,hports⟩:=normal_source_h2_nonanomaly_factor_alignment
    τ l S C A D X W hshape a.1 a.2.val.1 a.2.val.2 a.2.property hn hnot
  refine ⟨g,hg2,?_⟩
  intro i
  have h:=hports (Fin.cast a.2.property.symm i)
  change (W.val.val (sourceH2IncidenceSlot τ l a i)).1=g at h
  exact h

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `constraint_slot_closure` -/

section

/-! # The actual constraint-color kernel follows from local original generators

Physical-circle pairs and original Wick mates give the genuine generated
circle quotient. Proper source paths join its source constraint generators;
one literal two-column Gram endpoint joins each Gram constraint generator.
Thus these local relations generate the full coordinate-constraint kernel.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {I : Type*} [Fintype I]

section Closure
variable (τ : I→ FramedShape) (l : I→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
  (P : RawPairing τ l (fun _=>0))
  (K : Setoid (GlobalSlots (sectorDegree τ l (fun _=>0))))
  (hP : matchingSetoid (rawSlotMatching τ l (fun _=>0) P)≤ K)
  (hC : Setoid.ker (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>factorCircle τ l z.1)≤ K)
  (hS : sourceRowSlotSetoid τ l≤ K)
  (hG : ∀(b : I)(e : Fin (l b)),K.r
    (gramCircleSlot τ l (fun _=>0) b e 0 0) (gramCircleSlot τ l (fun _=>0) b e 1 0))

 include hP hC in
 omit [Fintype I] in
 theorem schurPhysicalCircleClass_respects_generated :
    circleSetoid τ l (fun _=>0) P≤ Setoid.ker (schurPhysicalCircleClass τ l hshape K):=by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z=>
    calc
      schurPhysicalCircleClass τ l hshape K (factorCircle τ l (P.val z).1)=Quotient.mk K (P.val z):=
        schurPhysicalCircleClass_slot τ l hshape K hC (P.val z)
      _=Quotient.mk K z:=Quotient.sound (hP (Or.inr rfl))
      _=schurPhysicalCircleClass τ l hshape K (factorCircle τ l z.1):=
        (schurPhysicalCircleClass_slot τ l hshape K hC z).symm

noncomputable def schurGeneratedCircleClass : Quotient (circleSetoid τ l (fun _=>0) P)→ Quotient K:=
  Quotient.lift (schurPhysicalCircleClass τ l hshape K)
    (fun _ _ h=>schurPhysicalCircleClass_respects_generated τ l hshape P K hP hC h)

 include hS hG in
 omit [Fintype I] in
 theorem schurGeneratedCircleClass_respects_constraints :
    coordinateConstraintSetoid τ l (fun _=>0) P≤
      Setoid.ker (schurGeneratedCircleClass τ l hshape P K hP hC):=by
  apply Setoid.eqvGen_le
  intro C D h
  cases h with
  | source b c d=>exact schurPhysicalCircleClass_source τ l hshape K hC hS b c d
  | gram b e=>
    change schurPhysicalCircleClass τ l hshape K (.inr (.inl ⟨b,(e,0)⟩))=
      schurPhysicalCircleClass τ l hshape K (.inr (.inl ⟨b,(e,1)⟩))
    calc
      _=Quotient.mk K (gramCircleSlot τ l (fun _=>0) b e 0 0):=by
        simpa only [gramCircleSlot_circle] using
          schurPhysicalCircleClass_slot τ l hshape K hC (gramCircleSlot τ l (fun _=>0) b e 0 0)
      _=Quotient.mk K (gramCircleSlot τ l (fun _=>0) b e 1 0):=Quotient.sound (hG b e)
      _= _:=by
        simpa only [gramCircleSlot_circle] using
          (schurPhysicalCircleClass_slot τ l hshape K hC (gramCircleSlot τ l (fun _=>0) b e 1 0)).symm

noncomputable def schurConstraintSlotClass : ConstraintColor τ l P→ Quotient K:=
  Quotient.lift (schurGeneratedCircleClass τ l hshape P K hP hC)
    (fun _ _ h=>schurGeneratedCircleClass_respects_constraints τ l hshape P K hP hC hS hG h)

 omit [Fintype I] in
 theorem schurConstraintSlotClass_slot (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    schurConstraintSlotClass τ l hshape P K hP hC hS hG (slotConstraintColor τ l P z)=Quotient.mk K z:=
  schurPhysicalCircleClass_slot τ l hshape K hC z

 include hshape hP hC hS hG in
 omit [Fintype I] in
 theorem coordinateConstraintKernel_le_of_original_generators :
    Setoid.ker (slotConstraintColor τ l P)≤ K:=by
  intro x y hxy
  apply Quotient.exact
  exact (schurConstraintSlotClass_slot τ l hshape P K hP hC hS hG x).symm.trans
    ((congrArg (schurConstraintSlotClass τ l hshape P K hP hC hS hG) hxy).trans
      (schurConstraintSlotClass_slot τ l hshape P K hP hC hS hG y))

end Closure
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `protected_singleton_large_pair` -/

section

/-! Every singleton protected Schur circle pays a genuine large PT slot.
A source boundary return commuting with T would put both distinct source
boundary columns on the same original source row, which is impossible.
No identification of the last walk sample with an old source row is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite InitialRootedWick HorizontalSpaceSupport MatchingEdges
variable {I : Type*} [Fintype I]

 theorem generated_singleton_circle_forces_closed
    (τ : I→ FramedShape) (l : I→ℕ) (P : RawPairing τ l (fun _=>0)) (c : Circle τ l)
    (hc : (generatedPhysicalCircleSupport τ l (fun _=>0) P c).card=1)
    (z : GlobalSlots (sectorDegree τ l (fun _=>0))) (hz : factorCircle τ l z.1=c) :
    factorCircle τ l (P.val z).1=c:=by
  obtain ⟨a,ha⟩:=Finset.card_eq_one.mp hc
  have hmem : c∈generatedPhysicalCircleSupport τ l (fun _=>0) P c:=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hp : factorCircle τ l (P.val z).1∈generatedPhysicalCircleSupport τ l (fun _=>0) P c:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [←hz]
    exact Quotient.sound (circleSetoid_mate τ l (fun _=>0) P z)
  rw [ha] at hmem hp
  exact (Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hmem).symm

section Actual
variable {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ)
  (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
  (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
  (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)

include S C A D X W hshape hD
 theorem sourceBoundary_internal_mate_forces_largePairSlot
    (b : I) (q : Fin (τ b).squares) (a : VerticalRootPairGramWick.SourceRowSlots (τ b) q) (u : Fin 2)
    (hc : a.1=sourceBoundaryCircle (τ b) u)
    (hmate : W.val.val (sourceRawSlot τ l (fun _=>0) b q a)=sourceBoundarySlot τ l b u) :
    sourceRawSlot τ l (fun _=>0) b q a∈largePairSlots
      (rawSlotMatching τ l (fun _=>0) W.val) (sourceAngularMatching τ l hshape):=by
  by_contra hn
  have hPT:=schurEndpoint_no_common_mate τ l S C A D X W hshape hD
    (sourceAngularMatching τ l hshape) (sourceAngularMatching_row τ l hshape)
    (sourceAngularMatching_walk_rev τ l hshape)
  have hcomm:=pairMatchings_commute_of_not_mem_largePairSlots
    (rawSlotMatching τ l (fun _=>0) W.val) (sourceAngularMatching τ l hshape) hPT
    (sourceRawSlot τ l (fun _=>0) b q a) hn
  change W.val.val ((sourceAngularMatching τ l hshape).val
    (sourceRawSlot τ l (fun _=>0) b q a))=
      (sourceAngularMatching τ l hshape).val
        (W.val.val (sourceRawSlot τ l (fun _=>0) b q a)) at hcomm
  rw [hmate,sourceAngularMatching_boundary_pair] at hcomm
  have hr : factorRow τ l ((sourceAngularMatching τ l hshape).val
      (sourceRawSlot τ l (fun _=>0) b q a)).1=.inl ⟨b,q⟩:=
    sourceAngularMatching_row τ l hshape _
  obtain ⟨v,hv⟩:=sourceRawSlot_covers τ l (fun _=>0) b q
    ⟨(sourceAngularMatching τ l hshape).val (sourceRawSlot τ l (fun _=>0) b q a),hr⟩
  have hmatev : W.val.val (sourceRawSlot τ l (fun _=>0) b q v)=sourceBoundarySlot τ l b u.rev:=
    (congrArg W.val.val hv).trans hcomm
  have hcoord:=congrArg Prod.snd (W.property (sourceRawSlot τ l (fun _=>0) b q v))
  rw [hmatev] at hcoord
  change C b (sourceBoundaryCircle (τ b) u.rev)=C b v.1 at hcoord
  have hcol : sourceBoundaryCircle (τ b) u.rev=v.1:=(C b).injective hcoord
  have hp : 0<(τ b).edge q (sourceBoundaryCircle (τ b) u):=by
    have h : 0<(τ b).edge q a.1:=Nat.zero_lt_of_lt a.2.isLt
    exact h.trans_eq (congrArg (fun c : Fin ((τ b).interior+2)=>(τ b).edge q c) hc)
  have hp' : 0<(τ b).edge q (sourceBoundaryCircle (τ b) u.rev):=by
    have h : 0<(τ b).edge q v.1:=Nat.zero_lt_of_lt v.2.isLt
    exact h.trans_eq (congrArg (fun c : Fin ((τ b).interior+2)=>(τ b).edge q c) hcol.symm)
  have hboth : 0<(τ b).edge q 0 ∧ 0<(τ b).edge q 1:=by
    fin_cases u
    · exact ⟨hp,hp'⟩
    · exact ⟨hp',hp⟩
  rcases ChildTransport.row_endpoint_nonincidence (hshape b) q with hzero | hone <;> omega

/-- The old-source witness is a true original Gaussian slot. Internal
source singleton circles are excluded as part of this proof. -/
 theorem singletonSourceCircle_has_largePairSlot
    (b : I) (c : Fin ((τ b).interior+2))
    (hc : (generatedPhysicalCircleSupport τ l (fun _=>0) W.val (.inl ⟨b,c⟩)).card=1) :
    ∃(q : Fin (τ b).squares)(a : VerticalRootPairGramWick.SourceRowSlots (τ b) q),a.1=c ∧
      sourceRawSlot τ l (fun _=>0) b q a∈largePairSlots
        (rawSlotMatching τ l (fun _=>0) W.val) (sourceAngularMatching τ l hshape):=by
  have hcard : 0< Fintype.card (SourceCircleSlots (τ b) c):=by
    rw [sourceCircleSlots_card_column,horizontal_source_regularColumns (hshape b),ite_eq_left c.isLt]
    split_ifs <;> omega
  obtain ⟨⟨q,t⟩⟩:=Fintype.card_pos_iff.mp hcard
  let a : VerticalRootPairGramWick.SourceRowSlots (τ b) q:=⟨c,t⟩
  let z:=sourceRawSlot τ l (fun _=>0) b q a
  have hz : factorCircle τ l z.1=.inl ⟨b,c⟩:=rfl
  have hp:=generated_singleton_circle_forces_closed τ l W.val (.inl ⟨b,c⟩) hc z hz
  obtain ⟨v,hv⟩:=sourcePhysicalCircleSlot_covers τ l (fun _=>0) b c (W.val.val z) hp
  cases v with
  | inl v=>
    have hrow:=congrArg Prod.fst (W.property z)
    rw [←hv] at hrow
    change S b v.1=S b q at hrow
    have hq : v.1=q:=(S b).injective hrow
    have hf : (W.val.val z).1=z.1:=by
      rw [←hv]
      apply congrArg (fun r : Fin (τ b).squares=>(Sum.inl ⟨b,Sum.inl (Sum.inl (r,c))⟩ : Factor τ l))
      exact hq
    exact (W.val.property.2 z hf).elim
  | inr v=>
    have hm : W.val.val (sourceRawSlot τ l (fun _=>0) b q a)=sourceBoundarySlot τ l b v.val:=hv.symm
    refine ⟨q,a,rfl,?_⟩
    exact sourceBoundary_internal_mate_forces_largePairSlot τ l S C A D X W hshape hD
      b q a v.val v.property.symm hm

 theorem outputRoot_circle_not_singleton (b : I) :
    (generatedPhysicalCircleSupport τ l (fun _=>0) W.val (.inr (.inr b))).card≠1:=by
  intro hc
  let z:=rootCircleSlot τ l (fun _=>0) b ⟨0,by change 0<2;omega⟩
  have hp:=generated_singleton_circle_forces_closed τ l W.val (.inr (.inr b)) hc z rfl
  exact rootCircleSlot_mate_circle_ne τ l (fun _=>0) W.val b _ hp

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
