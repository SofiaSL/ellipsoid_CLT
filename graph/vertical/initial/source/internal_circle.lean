import graph.vertical.initial.exceptional_circle_support
import graph.vertical.initial.full.trace
import graph.vertical.initial.rooted.positive_deficit
import graph.vertical.initial.source.row_pruning

/-!
# Internal circle

This module collects the following parts, each in its own section:

- `circle_singleton`: A singleton physical source circle meets a known duplicate root
- `internal_circle`: Internal source-circle edges meet the actual known root cut
-/

/-! ## `circle_singleton` -/

section

/-! # A singleton physical source circle meets a known duplicate root

The literal source has at least one old incidence at every proper source
circle. If its physical circle class is a singleton, the actual mate of
that old incidence stays in the same literal source circle. Same-copy old
mates are excluded by source injections and original Hermite colors, so
its mate is in the physical root and that root is old. No whole-wrap
injectivity or all-repeated marking of the completed pairing is used.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

/-- A physical source node has no outer-port representatives. -/
theorem physicalCircle_eq_source_forces_literal {K : ℕ} (τ : Fin K → FramedShape)
    (b : Fin K) (e : Fin ((τ b).interior+2)) (z : CircleOccurrence τ)
    (hz : physicalCircle τ z=Sum.inl ⟨b,e⟩) : z=sourceCircle τ b e := by
  rcases z with ⟨c,z⟩
  cases z with
  | inl f =>
    exact congrArg (fun a : SourceCircleIndex τ => sourceCircle τ a.1 a.2)
      (Sum.inl.inj hz)
  | inr u =>
    change (if u.val=0 then Sum.inr ((traceSuccessor K).symm c) else Sum.inr c)=
      (Sum.inl ⟨b,e⟩ : TraceCircleIndex τ) at hz
    split_ifs at hz

/-- The elementary argument needs only one actual old incidence. -/
theorem source_circle_singleton_implies_rootIsOld_of_slot
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (W : Pairing p (fun _ => 0)) (b : Fin K) (e : Fin ((τ b).interior+2))
    (x : SourceCircleSlots (τ b) e)
    (hsingle : ∀ c : TraceCircleIndex τ,
      circleClass p c=circleClass p (Sum.inl ⟨b,e⟩) → c=Sum.inl ⟨b,e⟩) :
    RootIsOld p b := by
  let z := W.val.val (sourceCircleSlot τ (fun _ => 0) b e x)
  have hs := congrArg Prod.fst (W.property (sourceCircleSlot τ (fun _ => 0) b e x))
  have hc := congrArg Prod.snd (W.property (sourceCircleSlot τ (fun _ => 0) b e x))
  change Quotient.mk p.square (factorRow τ z.1)=
    Quotient.mk p.square (Sum.inl ⟨b,x.1⟩) at hs
  change Quotient.mk p.circle (factorCircle τ z.1)=
    Quotient.mk p.circle (sourceCircle τ b e) at hc
  have hclass : circleClass p (slotCircle τ z)=circleClass p (Sum.inl ⟨b,e⟩) := by
    rw [circleClass_slotCircle]
    exact hc
  have hphysical := hsingle (slotCircle τ z) hclass
  have hliteral := physicalCircle_eq_source_forces_literal τ b e (factorCircle τ z.1) hphysical
  have hcopy : z.1.1=b := by
    simpa only [factorCircle_copy,sourceCircle] using congrArg Sigma.fst hliteral
  have hne : z.1≠(sourceCircleSlot τ (fun _ => 0) b e x).1 :=
    W.val.property.2 (sourceCircleSlot τ (fun _ => 0) b e x)
  rcases hm : z with ⟨⟨c,f⟩,r⟩
  rw [hm] at hs hc hliteral hcopy hne
  change c=b at hcopy
  subst c
  have hne' : (⟨b,f⟩ : CopyFactor τ)≠⟨b,Sum.inl (x.1,e)⟩ := hne
  cases f with
  | inl y =>
    have hrow : y.1=x.1 := p.source_square_injective b y.1 x.1 (Quotient.exact hs)
    have hcircle : y.2=e := p.source_circle_injective b y.2 e (Quotient.exact hc)
    exact False.elim (hne' (congrArg (fun y => (⟨b,Sum.inl y⟩ : CopyFactor τ))
      (Prod.ext hrow hcircle)))
  | inr u =>
    exact ⟨x.1,p.square.symm (Quotient.exact hs)⟩

/-- Proper horizontal columns provide the actual old incidence internally. -/
theorem source_circle_singleton_implies_rootIsOld
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (W : Pairing p (fun _ => 0)) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (b : Fin K) (e : Fin ((τ b).interior+2))
    (hsingle : ∀ c : TraceCircleIndex τ,
      circleClass p c=circleClass p (Sum.inl ⟨b,e⟩) → c=Sum.inl ⟨b,e⟩) :
    RootIsOld p b := by
  have hpos : 0 < Fintype.card (SourceCircleSlots (τ b) e) := by
    rw [sourceCircleSlots_card_column,horizontal_source_regularColumns (hshape b) e,ite_eq_left e.isLt]
    split_ifs <;> norm_num
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hpos
  exact source_circle_singleton_implies_rootIsOld_of_slot p W b e x hsingle

/-- The singleton circle is incident to the actual known role-support cut. -/
theorem source_circle_singleton_root_mem_role_support
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (W : Pairing p (fun _ => 0)) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (b : Fin K) (e : Fin ((τ b).interior+2))
    (hsingle : ∀ c : TraceCircleIndex τ,
      circleClass p c=circleClass p (Sum.inl ⟨b,e⟩) → c=Sum.inl ⟨b,e⟩) :
    Sum.inr b∈rootedRowRoleSupport p := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,Or.inl ?_⟩
  change ¬¬RootIsOld p b
  exact not_not_intro (source_circle_singleton_implies_rootIsOld p W hshape b e hsingle)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `internal_circle` -/

section

/-! # Internal source-circle edges meet the actual known root cut

A mate remaining in the same copy as an old source slot must be in that
copy's root. Consequently, an internal edge at a physical source circle
identifies the root with the old row and touches a genuine duplicate-root
role token. Normal row classes avoiding the known roles therefore have
crossing physical-circle entries, without whole-wrap injectivity.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

theorem source_slot_mate_same_copy_root_class
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (q : Fin (τ b).squares) (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q)
    (hcopy : (W.val.val (sourceRowSlot τ k b q x)).1.1=b) :
    p.square.r (Sum.inr b) (Sum.inl ⟨b,q⟩) := by
  have hs := congrArg Prod.fst (W.property (sourceRowSlot τ k b q x))
  have hc := congrArg Prod.snd (W.property (sourceRowSlot τ k b q x))
  have hne := W.val.property.2 (sourceRowSlot τ k b q x)
  rcases hm : W.val.val (sourceRowSlot τ k b q x) with ⟨⟨c,f⟩,r⟩
  rw [hm] at hs hc hne hcopy
  change c=b at hcopy
  subst c
  cases f with
  | inl y =>
    have hrow : y.1=q := p.source_square_injective b y.1 q (Quotient.exact hs)
    have hcircle : y.2=x.1 := p.source_circle_injective b y.2 x.1 (Quotient.exact hc)
    exact False.elim (hne (congrArg (fun y => (⟨b,Sum.inl y⟩ : CopyFactor τ))
      (Prod.ext hrow hcircle)))
  | inr u => exact Quotient.exact hs

/-- A same-physical-source-circle edge is incident to the corresponding
root class. No singleton class assumption is needed. -/
theorem source_internal_physical_edge_root_class
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (W : Pairing p (fun _ => 0)) (b : Fin K)
    (q : Fin (τ b).squares) (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q)
    (hinternal : slotCircle τ (W.val.val (sourceRowSlot τ (fun _ => 0) b q x))=
      Sum.inl ⟨b,x.1⟩) :
    p.square.r (Sum.inr b) (Sum.inl ⟨b,q⟩) := by
  apply source_slot_mate_same_copy_root_class p (fun _ => 0) W b q x
  have hlit := physicalCircle_eq_source_forces_literal τ b x.1
    (factorCircle τ (W.val.val (sourceRowSlot τ (fun _ => 0) b q x)).1) hinternal
  simpa only [factorCircle_copy,sourceCircle] using congrArg Sigma.fst hlit

theorem source_internal_physical_edge_implies_rootIsOld
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (W : Pairing p (fun _ => 0)) (b : Fin K)
    (q : Fin (τ b).squares) (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q)
    (hinternal : slotCircle τ (W.val.val (sourceRowSlot τ (fun _ => 0) b q x))=
      Sum.inl ⟨b,x.1⟩) : RootIsOld p b :=
  ⟨q,p.square.symm (source_internal_physical_edge_root_class p W b q x hinternal)⟩

/-- The actual duplicate-root token rules out every internal physical
circle edge from an old row whose class avoids the known role support. -/
theorem source_slot_mate_circle_ne_self_of_role_support_absent
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (W : Pairing p (fun _ => 0)) (b : Fin K)
    (q : Fin (τ b).squares) (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q)
    (habsent : ∀ y∈rootedRowRoleSupport p,
      Quotient.mk p.square y≠Quotient.mk p.square (Sum.inl ⟨b,q⟩)) :
    slotCircle τ (W.val.val (sourceRowSlot τ (fun _ => 0) b q x))≠
      slotCircle τ (sourceRowSlot τ (fun _ => 0) b q x) := by
  intro hinternal
  change slotCircle τ (W.val.val (sourceRowSlot τ (fun _ => 0) b q x))=
    Sum.inl ⟨b,x.1⟩ at hinternal
  have hroot := source_internal_physical_edge_root_class p W b q x hinternal
  have hold : RootIsOld p b := ⟨q,p.square.symm hroot⟩
  have hknown : Sum.inr b∈rootedRowRoleSupport p := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Or.inl ?_⟩
    change ¬¬RootIsOld p b
    exact not_not_intro hold
  exact habsent (Sum.inr b) hknown (Quotient.sound hroot)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
