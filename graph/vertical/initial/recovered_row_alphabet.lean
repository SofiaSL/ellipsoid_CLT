import graph.vertical.initial.trace.component_anchors
import graph.vertical.initial.normal.row_cut_recovery
import graph.vertical.initial.actual.row_compression_fields
import graph.vertical.initial.row.flag_transport

/-!
# Recovered row alphabet

This module collects the following parts, each in its own section:

- `regular_trace_cut`: Exact anchor alternatives for the actual regular trace cut
- `recovered_row_alphabet`: A uniform packet-decoded row alphabet has no normal-selector cost
-/

/-! ## `regular_trace_cut` -/

section

/-! # Exact anchor alternatives for the actual regular trace cut

Rows are removed by their whole role-token class; circles are removed by
actual chronological irregularity. Every component is anchored at the
forced trace-zero fiber, a true row-packet boundary, or a literal removed
circle boundary. The last alternative still needs its own lookup code.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

noncomputable def regularNetworkCut {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Finset (NetworkVertex τ) :=
  Finset.univ.filter (fun v => match v with
    | Sum.inl a => a∉normalRows p
    | Sum.inr c => c∉regularPhysicalCircles p)

@[simp] theorem row_mem_regularNetworkCut {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (a : RowOccurrence τ) :
    (Sum.inl a : NetworkVertex τ)∈regularNetworkCut p ↔ a∉normalRows p := by
  simp only [regularNetworkCut,Finset.mem_filter,Finset.mem_univ,true_and]

@[simp] theorem circle_mem_regularNetworkCut {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (c : TraceCircleIndex τ) :
    (Sum.inr c : NetworkVertex τ)∈regularNetworkCut p ↔ c∉regularPhysicalCircles p := by
  simp only [regularNetworkCut,Finset.mem_filter,Finset.mem_univ,true_and]

theorem retained_row_is_normal {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (a : RowOccurrence τ)
    (ha : (Sum.inl a : NetworkVertex τ)∉regularNetworkCut p) : a∈normalRows p := by
  by_contra h
  exact ha ((row_mem_regularNetworkCut p a).mpr h)

theorem retained_circle_is_regular {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (c : TraceCircleIndex τ)
    (hc : (Sum.inr c : NetworkVertex τ)∉regularNetworkCut p) :
    RegularCircleClass p (circleClass p c) := by
  apply (mem_regularPhysicalCircles p c).mp
  by_contra h
  exact hc ((circle_mem_regularNetworkCut p c).mpr h)

/-- This exhaustive geometric cover identifies exactly the unresolved
seed case. It assumes no mate lookup at a removed exceptional circle. -/
theorem regular_trace_component_anchor_cases {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hK : 0 < K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (C : TraceComponent τ (regularNetworkCut p)) :
    ∃ a : TraceCut.Retained (regularNetworkCut p),
      Quotient.mk (traceComponentSetoid τ (regularNetworkCut p)) a=C ∧
      ((a.val=Sum.inr (Sum.inr ⟨0,hK⟩) ∧
          RegularCircleClass p (circleClass p (Sum.inr ⟨0,hK⟩))) ∨
        (∃ z : RootSkeleton.FullSlots τ,
          slotRow τ z∉normalRows p ∧
          RegularCircleClass p (circleClass p (slotCircle τ z)) ∧
          a.val=Sum.inr (slotCircle τ z)) ∨
        (∃ z : RootSkeleton.FullSlots τ,
          ¬RegularCircleClass p (circleClass p (slotCircle τ z)) ∧
          slotRow τ z∈normalRows p ∧ a.val=Sum.inl (slotRow τ z))) := by
  obtain ⟨a,ha,hanchor⟩ := trace_component_has_actual_slot_anchor τ hK hshape
    (regularNetworkCut p) C
  refine ⟨a,ha,?_⟩
  rcases hanchor with htrace | ⟨d,hd,z,hz⟩
  · refine Or.inl ⟨htrace,?_⟩
    apply retained_circle_is_regular p
    rw [←htrace]
    exact a.property
  · rcases hz with ⟨hdrow,hacircle⟩ | ⟨hdcircle,harow⟩
    · have hremoved : slotRow τ z∉normalRows p := by
        apply (row_mem_regularNetworkCut p _).mp
        rw [←hdrow]
        exact hd
      have hregular : RegularCircleClass p (circleClass p (slotCircle τ z)) := by
        apply retained_circle_is_regular p
        rw [←hacircle]
        exact a.property
      exact Or.inr (Or.inl ⟨z,hremoved,hregular,hacircle⟩)
    · have hremoved : ¬RegularCircleClass p (circleClass p (slotCircle τ z)) := by
        intro hreg
        have hc : slotCircle τ z∈regularPhysicalCircles p :=
          (mem_regularPhysicalCircles p _).mpr hreg
        have hn : slotCircle τ z∉regularPhysicalCircles p := by
          apply (circle_mem_regularNetworkCut p _).mp
          rw [←hdcircle]
          exact hd
        exact hn hc
      have hnormal : slotRow τ z∈normalRows p := by
        apply retained_row_is_normal p
        rw [←harow]
        exact a.property
      exact Or.inr (Or.inr ⟨z,hremoved,hnormal,harow⟩)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `recovered_row_alphabet` -/

section

/-! # A uniform packet-decoded row alphabet has no normal-selector cost

Even an arbitrary packet has a mate edge at every literal role token.
Consequently its decoded normal rows avoid the role support. Packet fibers
can therefore be counted with the remaining row slots only. Actual metadata
embed in this uniform dependent alphabet; no rooted pattern is an index.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton RootedRolePacket
open OriginalEstimatesProof.JointRowPartition

section
variable {K : ℕ} (τ : Fin K→ FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))

/-- Every stored literal role token is in the packet's decoded domain,
including for arbitrary packets which need not arise from a graph. -/
theorem packetDecodedNormalRows_disjoint_support (X : Finset (RowOccurrence τ))
    (P : ActualPacket X.card (Fintype.card (RowOccurrence τ))) :
    Disjoint X (packetDecodedNormalRows τ hshape X P) := by
  apply Finset.disjoint_left.mpr
  intro a ha hn
  have hnone : ¬∃ y : FullSlots τ,
      packetMateGraph hshape (fun i => (canonicalRoleEnumeration τ X i).val)
        (canonicalRowRead τ) P (fullRowSlot τ hshape a 0) y :=
    (Finset.mem_filter.mp hn).2
  let i := (canonicalRoleEnumeration τ X).symm ⟨a,ha⟩
  let q : Quotient P.1 := Quotient.mk _ i
  let u : ClassSlots P.1 q := (Sum.inl ⟨i,rfl⟩,0)
  apply hnone
  refine ⟨packetSlotReader hshape (fun i => (canonicalRoleEnumeration τ X i).val)
    (canonicalRowRead τ) P q ((P.2 q).2.2.val u),q,u,?_,rfl⟩
  change fullRowSlot τ hshape (canonicalRoleEnumeration τ X i).val 0=
    fullRowSlot τ hshape a 0
  rw [show canonicalRoleEnumeration τ X i=⟨a,ha⟩ from
    (canonicalRoleEnumeration τ X).apply_symm_apply ⟨a,ha⟩]

theorem packetDecodedNormalRows_card_le (X : Finset (RowOccurrence τ))
    (P : ActualPacket X.card (Fintype.card (RowOccurrence τ))) :
    (packetDecodedNormalRows τ hshape X P).card≤ Fintype.card (RowOccurrence τ)-X.card := by
  have hu := Finset.card_le_univ (X∪packetDecodedNormalRows τ hshape X P)
  rw [Finset.card_union_of_disjoint (packetDecodedNormalRows_disjoint_support τ hshape X P)] at hu
  omega

abbrev RecoveredRowAlphabet (X : Finset (RowOccurrence τ)) :=
  Σ P : ActualPacket X.card (Fintype.card (RowOccurrence τ)),
    packetDecodedNormalRows τ hshape X P→ ExplorationRowCell

noncomputable instance recoveredRowAlphabetFintype (X : Finset (RowOccurrence τ)) :
    Fintype (RecoveredRowAlphabet τ hshape X) := Fintype.ofFinite _

/-- No independent selector for the normal domain occurs in this bound. -/
theorem recoveredRowAlphabet_card_le (X : Finset (RowOccurrence τ)) :
    Nat.card (RecoveredRowAlphabet τ hshape X)≤
      10590^X.card*(Fintype.card (RowOccurrence τ))^(2*X.card)*
        17010^(Fintype.card (RowOccurrence τ)-X.card) := by
  let : Fintype (ActualPacket X.card (Fintype.card (RowOccurrence τ))) := Fintype.ofFinite _
  have hf (P : ActualPacket X.card (Fintype.card (RowOccurrence τ))) :
      Nat.card (packetDecodedNormalRows τ hshape X P→ ExplorationRowCell)≤
        17010^(Fintype.card (RowOccurrence τ)-X.card) := by
    rw [Nat.card_fun,explorationRowCell_card,Nat.card_eq_fintype_card,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide : 0<17010)
      (packetDecodedNormalRows_card_le τ hshape X P)
  calc
    _=∑ P : ActualPacket X.card (Fintype.card (RowOccurrence τ)),
        Nat.card (packetDecodedNormalRows τ hshape X P→ ExplorationRowCell) := Nat.card_sigma
    _≤∑ _P : ActualPacket X.card (Fintype.card (RowOccurrence τ)),
        17010^(Fintype.card (RowOccurrence τ)-X.card) := Finset.sum_le_sum (fun P _ => hf P)
    _=Nat.card (ActualPacket X.card (Fintype.card (RowOccurrence τ)))*
        17010^(Fintype.card (RowOccurrence τ)-X.card) := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id]
    _≤((10590*(Fintype.card (RowOccurrence τ))^2)^X.card)*
        17010^(Fintype.card (RowOccurrence τ)-X.card) :=
      Nat.mul_le_mul_right _ (card_ActualPacket_le _ _ (Finset.card_le_univ X))
    _=_ := by rw [mul_pow,←pow_mul]

abbrev RecoverableRowData := {D : ActualRowCompressionData τ //
  D.normal=packetDecodedNormalRows τ hshape D.support D.packet}

noncomputable def recoverableRowCode (D : RecoverableRowData τ hshape) :
    Σ X : Finset (RowOccurrence τ),RecoveredRowAlphabet τ hshape X := by
  rcases D with ⟨⟨X,P,R,f⟩,h⟩
  change R=packetDecodedNormalRows τ hshape X P at h
  subst R
  exact ⟨X,P,f⟩

noncomputable def expandRecoveredRowCode
    (c : Σ X : Finset (RowOccurrence τ),RecoveredRowAlphabet τ hshape X) :
    ActualRowCompressionData τ :=
  ⟨c.1,c.2.1,packetDecodedNormalRows τ hshape c.1 c.2.1,c.2.2⟩

theorem expand_recoverableRowCode (D : RecoverableRowData τ hshape) :
    expandRecoveredRowCode τ hshape (recoverableRowCode τ hshape D)=D.val := by
  rcases D with ⟨⟨X,P,R,f⟩,h⟩
  change R=packetDecodedNormalRows τ hshape X P at h
  subst R
  rfl

theorem recoverableRowCode_injective : Function.Injective (recoverableRowCode τ hshape) := by
  intro D E h
  apply Subtype.ext
  have he := congrArg (expandRecoveredRowCode τ hshape) h
  simpa only [expand_recoverableRowCode] using he

/-- Actual metadata for ALL patterns enter one uniform packet-fiber code. -/
noncomputable def actualRecoveredRowCode (hK : 0< K) (input : ActualRowCompressionInput τ) :
    Σ X : Finset (RowOccurrence τ),RecoveredRowAlphabet τ hshape X :=
  recoverableRowCode τ hshape ⟨actualRowCompressionData τ hK hshape input,
    actualRowCompressionData_normal_recovered τ hK hshape input⟩

end
end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
