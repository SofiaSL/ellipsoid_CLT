import graph.vertical.root.pair.compact.dirty_cover
import graph.vertical.root.pair.fixed.source
import graph.finite.quotient.singleton_sector_counts
import graph.vertical.root.pair.compact.collision_hit_partition
import graph.vertical.root.pair.singleton.circle_selfmates

/-!
# Dirty edge resource

This module collects the following parts, each in its own section:

- `entered_retained_count`: A literal entered-retained fault injects into one original fixed retained Gaussian slot. Its cost depends only on the original horizontal source and fixed hooks, never on the introduced stem or respon
- `large_circle_edge_count`: Every Gram edge touching a full circle class of size at least three injects into one actual physical circle. All original fixed/ghost circles remain in the quotient cost. Singleton classes are kept se
- `profile_angular_large`: The angular fault charge for an arbitrary combined profile uses its literal ORIGINAL source/Gram presentation. No fixed-palette labelability or auxiliary stem-length resource is imposed.
- `dirty_edge_resource`: The complete literal dirty-edge cover on the genuine original structural/no-leading domain has only large circle, retained source and actual angular failures. Singleton Gram circles are excluded by th
-/

/-! ## `entered_retained_count` -/

section

/-! A literal entered-retained fault injects into one original fixed
retained Gaussian slot. Its cost depends only on the original horizontal
source and fixed hooks, never on the introduced stem or response lengths. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport
variable {B : Type} [Fintype B]
variable (σ : B → FramedShape) (κ : B → Fin 3) (L : B ⊕ B → ℕ)
local notation "r₀" => retainedDegree σ κ

 def retainedSlotAt (z : GlobalSlots (retainedDegree σ κ)) :
    GlobalSlots (MultiWalkSource.degree (retainedDegree σ κ) L) := ⟨.inl z.1, z.2⟩

 omit [Fintype B] in
 theorem retainedSlotAt_exists
    (z : GlobalSlots (MultiWalkSource.degree (retainedDegree σ κ) L))
    (h : edgeOfFactor L z.1 = none) :
    ∃ x : GlobalSlots (retainedDegree σ κ), z = retainedSlotAt σ κ L x := by
  rcases z with ⟨f, q⟩
  cases f with
  | inl f => exact ⟨⟨f, q⟩, rfl⟩
  | inr f => cases h

variable (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)

noncomputable def enteredRetainedMateAt
    (a : {a : MultiWalkSource.Edge L // EnteredRetained σ κ L P a}) :
    GlobalSlots (retainedDegree σ κ) :=
  Classical.choose (retainedSlotAt_exists σ κ L
    (P.val (gramSlot (retainedDegree σ κ) L a.val 0 0)) a.property)

 omit [Fintype B] in
 theorem enteredRetainedMateAt_spec
    (a : {a : MultiWalkSource.Edge L // EnteredRetained σ κ L P a}) :
    P.val (gramSlot (retainedDegree σ κ) L a.val 0 0) =
      retainedSlotAt σ κ L (enteredRetainedMateAt σ κ L P a) :=
  Classical.choose_spec (retainedSlotAt_exists σ κ L
    (P.val (gramSlot (retainedDegree σ κ) L a.val 0 0)) a.property)

 omit [Fintype B] in
 theorem enteredRetainedMateAt_injective : Function.Injective (enteredRetainedMateAt σ κ L P) := by
  intro a b hab
  apply Subtype.ext
  have he := (enteredRetainedMateAt_spec σ κ L P a).trans
    ((congrArg (retainedSlotAt σ κ L) hab).trans (enteredRetainedMateAt_spec σ κ L P b).symm)
  exact (gramSlot_injective (retainedDegree σ κ) L (P.val.injective he)).1

 theorem enteredRetained_card_le_slots :
    Nat.card {a : MultiWalkSource.Edge L // EnteredRetained σ κ L P a} ≤
      Nat.card (GlobalSlots (retainedDegree σ κ)) :=
  Nat.card_le_card_of_injective (enteredRetainedMateAt σ κ L P)
    (enteredRetainedMateAt_injective σ κ L P)

private theorem retained_degree_sum_original :
    (∑ f : RetainedFactor σ, retainedDegree σ κ f) =
      ∑ b : B, ((∑ f : VerticalRootPairWick.Factor (σ b),
        VerticalRootPairWick.degree (σ b) (κ b) f) + 4) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Fintype.sum_sum_type, retainedDegree, VerticalRootPairWick.degree,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  omega

 theorem retainedSlot_card_le_original
    (hσ : ∀ b, ProperHorizontalShape (σ b)) :
    Nat.card (GlobalSlots (retainedDegree σ κ)) ≤ 4 * (∑ b : B, (σ b).squares) + 12 * Fintype.card B := by
  calc
    _ = ∑ f : RetainedFactor σ, retainedDegree σ κ f := by
      rw [Nat.card_sigma]
      simp only [Nat.card_fin]
    _ = ∑ b : B, ((∑ f : VerticalRootPairWick.Factor (σ b),
        VerticalRootPairWick.degree (σ b) (κ b) f) + 4) := retained_degree_sum_original σ κ
    _ ≤ ∑ b : B, 4 * ((σ b).squares + 3) := by
      apply Finset.sum_le_sum
      intro b _
      have ht := VerticalRootPairWick.total_degree_with_coefficient (σ b)
        (fun q => degreeFourRows_of_horizontalShape (hσ b) q q.isLt) (κ b)
      omega
    _ = _ := by
      simp only [Nat.mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
      omega

 theorem enteredRetained_card_le_original
    (hσ : ∀ b, ProperHorizontalShape (σ b)) :
    Nat.card {a : MultiWalkSource.Edge L // EnteredRetained σ κ L P a} ≤
      4 * (∑ b : B, (σ b).squares) + 12 * Fintype.card B :=
  (enteredRetained_card_le_slots σ κ L P).trans (retainedSlot_card_le_original σ κ hσ)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `large_circle_edge_count` -/

section

/-! Every Gram edge touching a full circle class of size at least three
injects into one actual physical circle. All original fixed/ghost circles
remain in the quotient cost. Singleton classes are kept separate. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource
variable {B : Type} [Fintype B]
variable (σ : B → FramedShape) (κ : B → Fin 3) (L : B ⊕ B → ℕ) (next : B → B)
variable (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)

 def LargeCircleEdgeAt (a : MultiWalkSource.Edge L) : Prop :=
  ∃ u : Fin 2, 3 ≤ (quotientPhysicalSupport (circleSetoidAt σ κ L next P)
    (Quotient.mk _ (gramCircleAt σ L a u))).card

noncomputable def largeCircleEdgeCode
    (a : {a : MultiWalkSource.Edge L // LargeCircleEdgeAt σ κ L next P a}) :
    {c : CircleAt σ L // c ∈ QuotientNormalCut.largeRows (circleSetoidAt σ κ L next P)} :=
  ⟨gramCircleAt σ L a.val (Classical.choose a.property),
    (QuotientNormalCut.mem_largeRows _ _).mpr (Classical.choose_spec a.property)⟩

 theorem largeCircleEdgeCode_injective : Function.Injective (largeCircleEdgeCode σ κ L next P) := by
  intro a b hab
  have he : gramCircleAt σ L a.val (Classical.choose a.property) =
      gramCircleAt σ L b.val (Classical.choose b.property) := congrArg Subtype.val hab
  apply Subtype.ext
  exact congrArg (fun c : GramCircles L => (⟨c.1, c.2.1⟩ : MultiWalkSource.Edge L)) (Sum.inr.inj he)

 theorem largeCircleEdge_card_le :
    Nat.card {a : MultiWalkSource.Edge L // LargeCircleEdgeAt σ κ L next P a} ≤
      3 * quotientContinuationCost (circleSetoidAt σ κ L next P) := by
  have h := Nat.card_le_card_of_injective (largeCircleEdgeCode σ κ L next P)
    (largeCircleEdgeCode_injective σ κ L next P)
  have hc : Nat.card {c : CircleAt σ L //
      c ∈ QuotientNormalCut.largeRows (circleSetoidAt σ κ L next P)} =
      (QuotientNormalCut.largeRows (circleSetoidAt σ κ L next P)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact h.trans (hc.trans_le (QuotientNormalCut.largeRows_card_le _))
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `profile_angular_large` -/

section

/-! The angular fault charge for an arbitrary combined profile uses its
literal ORIGINAL source/Gram presentation. No fixed-palette labelability
or auxiliary stem-length resource is imposed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport RootPairTrace MatchingEdges OriginalEstimatesProof

private theorem angularFailure_card_lengthCast {B : Type} [Fintype B]
    (σ : B→ FramedShape) (κ : B→ Fin 3) {L M : B⊕B→ℕ} (h : L=M)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L) :
    Nat.card {a : MultiWalkSource.Edge M //
      EnteredAngularFailure σ κ M (rawLengthCast (retainedDegree σ κ) h P) a}=
    Nat.card {a : MultiWalkSource.Edge L //EnteredAngularFailure σ κ L P a} := by
  cases h
  rfl

variable {K : ℕ}

theorem profile_enteredAngularFailure_card_le_largePairSlots
    (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (L : Fin K⊕Fin K→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (G : ∀b,SourceGeometry (stemFamily σ (sourceProfile L) b))
    (h : StructurallyAdmissibleAt σ κ L nextIndex P) :
    Nat.card {a : MultiWalkSource.Edge L //EnteredAngularFailure σ κ L P a}≤
      (largePairSlots (rawSlotMatching (stemFamily σ (sourceProfile L)) κ (gramProfile L)
        (originalProfileRaw σ κ L hσ P))
        (matching (stemFamily σ (sourceProfile L)) κ (gramProfile L) G)).card := by
  have hQ : StructurallyAdmissibleAt σ κ (walkLength (sourceProfile L) (gramProfile L))
      nextIndex (profileRaw σ κ L P) :=
    (structurallyAdmissibleAt_lengthCast_iff σ κ (combinedLength_eq L).symm nextIndex P).mpr h
  have hc:=enteredAngularFailure_card_le_original_largePairSlots σ (sourceProfile L) κ
    (gramProfile L) hσ nextIndex (profileRaw σ κ L P) G hQ
  have he:=angularFailure_card_lengthCast σ κ (combinedLength_eq L).symm P
  change Nat.card {a : MultiWalkSource.Edge (walkLength (sourceProfile L) (gramProfile L)) //
      EnteredAngularFailure σ κ (walkLength (sourceProfile L) (gramProfile L))
        (profileRaw σ κ L P) a}=
    Nat.card {a : MultiWalkSource.Edge L //EnteredAngularFailure σ κ L P a} at he
  exact he.symm.le.trans hc

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `dirty_edge_resource` -/

section

/-! The complete literal dirty-edge cover on the genuine original
structural/no-leading domain has only large circle, retained source and
actual angular failures. Singleton Gram circles are excluded by their
actual one-edge leading interval unless an entered fault is present. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport
variable {B : Type} [Fintype B]
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (next : B→ B)
variable (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)

 theorem dirtyEdge_large_retained_angular_cover
    (hs : StructurallyAdmissibleAt σ κ L next P)
    (hn : AllNoLeading (retainedDegree σ κ) L P) (a : MultiWalkSource.Edge L)
    (hd : ¬∃b,CleanPartner (retainedDegree σ κ) L P a b) :
    LargeCircleEdgeAt σ κ L next P a ∨EnteredRetained σ κ L P a ∨
      EnteredAngularFailure σ κ L P a := by
  rcases dirtyEdge_failure_cover σ κ L next P a
      (structurallyAdmissibleAt_allGramProper σ κ L next P hs) hd with hC|hf
  · obtain ⟨u,hu⟩:=hC
    by_cases h1 : (quotientPhysicalSupport (circleSetoidAt σ κ L next P)
        (Quotient.mk _ (gramCircleAt σ L a u))).card=1
    · exact Or.inr (singletonGramCircle_forces_entered_fault σ κ L next P hs hn a u h1)
    · have hp : 0<(quotientPhysicalSupport (circleSetoidAt σ κ L next P)
          (Quotient.mk _ (gramCircleAt σ L a u))).card:=
        Finset.card_pos.mpr (quotientPhysicalSupport_nonempty _ _)
      exact Or.inl ⟨u,by omega⟩
  · exact Or.inr hf

abbrev CompactDirtyFaultCode:=
  {a : MultiWalkSource.Edge L // LargeCircleEdgeAt σ κ L next P a}⊕
    ({a : MultiWalkSource.Edge L // EnteredRetained σ κ L P a}⊕
      {a : MultiWalkSource.Edge L // EnteredAngularFailure σ κ L P a})

noncomputable def compactDirtyFaultCode
    (hs : StructurallyAdmissibleAt σ κ L next P)
    (hn : AllNoLeading (retainedDegree σ κ) L P)
    (a : DirtyEdge (retainedDegree σ κ) L P) : CompactDirtyFaultCode σ κ L next P:=
  if hL : LargeCircleEdgeAt σ κ L next P a.val then .inl ⟨a.val,hL⟩ else
    if hR : EnteredRetained σ κ L P a.val then .inr (.inl ⟨a.val,hR⟩) else
      .inr (.inr ⟨a.val,Or.resolve_left (Or.resolve_left
        (dirtyEdge_large_retained_angular_cover σ κ L next P hs hn a.val a.property) hL) hR⟩)

def compactDirtyFaultUnderlying : CompactDirtyFaultCode σ κ L next P→ MultiWalkSource.Edge L
  | .inl a=>a.val
  | .inr (.inl a)=>a.val
  | .inr (.inr a)=>a.val

 theorem compactDirtyFaultCode_underlying
    (hs : StructurallyAdmissibleAt σ κ L next P)
    (hn : AllNoLeading (retainedDegree σ κ) L P)
    (a : DirtyEdge (retainedDegree σ κ) L P) :
    compactDirtyFaultUnderlying σ κ L next P (compactDirtyFaultCode σ κ L next P hs hn a)=a.val := by
  unfold compactDirtyFaultCode
  split_ifs <;> rfl

 theorem compactDirtyFaultCode_injective
    (hs : StructurallyAdmissibleAt σ κ L next P)
    (hn : AllNoLeading (retainedDegree σ κ) L P) :
    Function.Injective (compactDirtyFaultCode σ κ L next P hs hn) := by
  intro a b h
  apply Subtype.ext
  exact (compactDirtyFaultCode_underlying σ κ L next P hs hn a).symm.trans
    ((congrArg (compactDirtyFaultUnderlying σ κ L next P) h).trans
      (compactDirtyFaultCode_underlying σ κ L next P hs hn b))

 theorem dirtyEdge_card_le_fault_cards
    (hs : StructurallyAdmissibleAt σ κ L next P)
    (hn : AllNoLeading (retainedDegree σ κ) L P) :
    Nat.card (DirtyEdge (retainedDegree σ κ) L P)≤
      Nat.card {a : MultiWalkSource.Edge L // LargeCircleEdgeAt σ κ L next P a}+
      Nat.card {a : MultiWalkSource.Edge L // EnteredRetained σ κ L P a}+
      Nat.card {a : MultiWalkSource.Edge L // EnteredAngularFailure σ κ L P a} := by
  have h:=Nat.card_le_card_of_injective (compactDirtyFaultCode σ κ L next P hs hn)
    (compactDirtyFaultCode_injective σ κ L next P hs hn)
  simp only [CompactDirtyFaultCode,Nat.card_sum] at h
  omega

 theorem dirtyEdge_card_le_original_resources
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (hs : StructurallyAdmissibleAt σ κ L next P)
    (hn : AllNoLeading (retainedDegree σ κ) L P) :
    Nat.card (DirtyEdge (retainedDegree σ κ) L P)≤
      3*quotientContinuationCost (circleSetoidAt σ κ L next P)+
      4*(∑b : B,(σ b).squares)+12*Fintype.card B+
      Nat.card {a : MultiWalkSource.Edge L // EnteredAngularFailure σ κ L P a} := by
  have hd:=dirtyEdge_card_le_fault_cards σ κ L next P hs hn
  have hc:=largeCircleEdge_card_le σ κ L next P
  have hr:=enteredRetained_card_le_original σ κ L P hσ
  omega
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
