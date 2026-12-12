import graph.vertical.root.pair.intrinsic.terminal_collision_kernel
import graph.vertical.root.pair.clean.stream_dimension
import graph.vertical.root.pair.joint_free_euler
import graph.vertical.root.pair.compact.collision_hit_partition
import graph.finite.collision.retained_hit_mask
import graph.vertical.root.pair.clean.terminal_original
import graph.vertical.root.pair.dirty_edge_resource
import graph.multi.walk.clean.full_signed_family

/-!
# Enumeration resources

This module collects the following parts, each in its own section:

- `collision_dimensions`: Exact original Gaussian dimension bookkeeping after the ACTUAL terminal/H quotient re-splitting. The retained object is a finite quotient, not a collision-modified raw network. Every fixed and ghost c
- `collision_hit_factor`: The original exact joint hit mask and both ranks survive the actual canonical inherited-Code inverse. These are properties of the constructed terminal charts, not hypotheses on a supplied global decom
- `enumeration_resources`: The literal geometric terminal layer has derived finite length and slot bounds. No count bound or classifier is a field.
-/

/-! ## `collision_dimensions` -/

section

/-! Exact original Gaussian dimension bookkeeping after the ACTUAL
terminal/H quotient re-splitting. The retained object is a finite quotient,
not a collision-modified raw network. Every fixed and ghost circle remains.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision
open MultiWalkSource.RawCleanUnitState
variable {K N : ℕ}
noncomputable local instance terminalDimensionQuotientFintype {A : Type} [Finite A]
    (s : Setoid A) : Fintype (Quotient s):=Fintype.ofFinite _
variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (next : Fin K→ Fin K)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (H : Finset (IntrinsicUnit X))

theorem terminal_classCounts_add_units :
    rowClassCountAt σ κ X.length X.raw=
      rowClassCountAt σ κ (cleanStreamEquiv X).1.val.length (cleanStreamEquiv X).1.val.raw+
        Nat.card (IntrinsicUnit X) ∧
    circleClassCountAt σ κ X.length next X.raw=
      circleClassCountAt σ κ (cleanStreamEquiv X).1.val.length next (cleanStreamEquiv X).1.val.raw+
        2*Nat.card (IntrinsicUnit X) := by
  have hr:=Nat.card_congr (terminalGlobalWitness σ κ next X).rowClass
  have hc:=Nat.card_congr (terminalGlobalWitness σ κ next X).circleClass
  refine ⟨?_,?_⟩
  · simpa only [WriterRowClass,rowClassCountAt,Nat.card_sum] using hr
  · simpa only [WriterCircleClass,circleClassCountAt,Nat.card_sum,Nat.card_prod,
      Nat.card_fin,Nat.mul_comm] using hc

theorem terminal_edgeCount_add_units :
    edgeCountAt σ X.length=edgeCountAt σ (cleanStreamEquiv X).1.val.length+
      2*Nat.card (IntrinsicUnit X) := by
  obtain ⟨hr,hc⟩:=terminal_classCounts_add_units σ κ (fun b=>b) X
  have hd:=cleanStream_classDeficitAt σ κ (fun b=>b) X
  unfold classDeficitAt at hd
  rw [hr,hc] at hd
  omega

noncomputable def terminalRetainedEdgeCount
    (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (H : Finset (IntrinsicUnit X)) : ℕ:=
  edgeCountAt σ (cleanStreamEquiv X).1.val.length+2*H.card

theorem retained_intrinsic_unit_card : Nat.card {z : IntrinsicUnit X //z∈H}=H.card := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_coe H

theorem terminalRetainedEdgeCount_add_fresh :
    edgeCountAt σ X.length=terminalRetainedEdgeCount σ κ X H+
      2*Fintype.card {z : IntrinsicUnit X //z∉H} := by
  have he:=terminal_edgeCount_add_units σ κ X
  rw [Nat.card_eq_fintype_card] at he
  have hf:=Fintype.card_subtype_compl (fun z : IntrinsicUnit X=>z∈H)
  rw [Fintype.card_coe] at hf
  have hH:=Finset.card_le_univ H
  unfold terminalRetainedEdgeCount
  omega

theorem terminalRetainedRow_initial_card :
    Nat.card (Quotient (⊥ : Setoid (RetainedUnitRowCarrier σ κ (cleanStreamEquiv X).1.val X H)))=
      rowClassCountAt σ κ (cleanStreamEquiv X).1.val.length (cleanStreamEquiv X).1.val.raw+H.card := by
  rw [Nat.card_congr (Setoid.quotientBotEquiv :
    Quotient (⊥ : Setoid (RetainedUnitRowCarrier σ κ (cleanStreamEquiv X).1.val X H))≃
      RetainedUnitRowCarrier σ κ (cleanStreamEquiv X).1.val X H),Nat.card_sum]
  rw [retained_intrinsic_unit_card σ κ X H]
  rfl

theorem terminalRetainedCircle_initial_card :
    Nat.card (RetainedUnitCircleClass σ κ next (cleanStreamEquiv X).1.val X H)=
      circleClassCountAt σ κ (cleanStreamEquiv X).1.val.length next (cleanStreamEquiv X).1.val.raw+
        2*H.card := by
  rw [Nat.card_congr (Setoid.quotientBotEquiv :
    RetainedUnitCircleClass σ κ next (cleanStreamEquiv X).1.val X H≃
      RetainedUnitCircleCarrier σ κ next (cleanStreamEquiv X).1.val X H),
    Nat.card_sum,Nat.card_prod,Nat.card_fin,retained_intrinsic_unit_card σ κ X H]
  unfold WriterCircleClass circleClassCountAt
  omega

theorem terminalRetainedRow_card_add_rank (c : TerminalRetainedSourceRowCodes σ κ next X H) :
    Nat.card (Quotient (terminal c))+rank c=
      rowClassCountAt σ κ (cleanStreamEquiv X).1.val.length (cleanStreamEquiv X).1.val.raw+H.card :=
  (terminal_card_add_rank c).trans (terminalRetainedRow_initial_card σ κ X H)

theorem terminalRetainedCircle_card_add_rank (e : TerminalRetainedSourceCircleCodes σ κ next X H) :
    Nat.card (Quotient (terminal e))+rank e=
      circleClassCountAt σ κ (cleanStreamEquiv X).1.val.length next (cleanStreamEquiv X).1.val.raw+
        2*H.card :=
  (terminal_card_add_rank e).trans (terminalRetainedCircle_initial_card σ κ next X H)

noncomputable def terminalRetainedCollisionDeficit
    (c : TerminalRetainedSourceRowCodes σ κ next X H)
    (e : TerminalRetainedSourceCircleCodes σ κ next X H) : ℤ:=
  2*(terminalRetainedEdgeCount σ κ X H : ℤ)+1-
    (2*(Nat.card (Quotient (terminal c)) : ℤ)+(Nat.card (Quotient (terminal e)) : ℤ))

theorem terminalRetainedCollisionDeficit_eq_add_rank
    (c : TerminalRetainedSourceRowCodes σ κ next X H)
    (e : TerminalRetainedSourceCircleCodes σ κ next X H) :
    terminalRetainedCollisionDeficit σ κ next X H c e=classDeficitAt σ κ X.length next X.raw+
      2*(rank c : ℤ)+(rank e : ℤ) := by
  have hr:=terminalRetainedRow_card_add_rank σ κ next X H c
  have hc:=terminalRetainedCircle_card_add_rank σ κ next X H e
  have hd:=cleanStream_classDeficitAt σ κ next X
  unfold terminalRetainedCollisionDeficit terminalRetainedEdgeCount classDeficitAt at *
  omega

theorem terminalRetained_normalized_color_weight_aspect
    (c : TerminalRetainedSourceRowCodes σ κ next X H)
    (e : TerminalRetainedSourceCircleCodes σ κ next X H)
    (d m : ℕ) (hd : 0< d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (m : ℝ)^(Nat.card (Quotient (terminal c)))*(d : ℝ)^(Nat.card (Quotient (terminal e)))*
      (d : ℝ)⁻¹^(2*terminalRetainedEdgeCount σ κ X H)=
      (γ/2)^(Nat.card (Quotient (terminal c)))*
        (d : ℝ)^(1-classDeficitAt σ κ X.length next X.raw-2*(rank c : ℤ)-(rank e : ℤ)) := by
  have hw:=normalizedGeneratedColorWeight_aspect (terminalRetainedEdgeCount σ κ X H)
    (Nat.card (Quotient (terminal c))) (Nat.card (Quotient (terminal e))) d m hd hcal
  change _=(γ/2)^(Nat.card (Quotient (terminal c)))*
    (d : ℝ)^(1-terminalRetainedCollisionDeficit σ κ next X H c e) at hw
  have hz : 1-terminalRetainedCollisionDeficit σ κ next X H c e=
      1-classDeficitAt σ κ X.length next X.raw-2*(rank c : ℤ)-(rank e : ℤ) := by
    rw [terminalRetainedCollisionDeficit_eq_add_rank]
    ring
  rw [hz] at hw
  exact hw

theorem terminalInheritedUntouchedSourceRowCode_rank
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw)
    (c : TerminalUntouchedSourceRowCodes σ κ next X H) :
    rank (terminalInheritedUntouchedSourceRowCode σ κ next X H hs c)=rank c.val :=
  inheritedUntouchedCodeEquiv_rank (terminalUntouchedSourceRowChart σ κ next X H)
    (sourceRowForbiddenAt σ X.length)
    (untouchedSourceRowChart_separation σ κ next (cleanStreamEquiv X).1.val X
      (terminalGlobalWitness σ κ next X) H hs) c

theorem terminalInheritedUntouchedSourceCircleCode_rank
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw)
    (e : TerminalUntouchedSourceCircleCodes σ κ next X H) :
    rank (terminalInheritedUntouchedSourceCircleCode σ κ next X H hs e)=rank e.val :=
  inheritedUntouchedCodeEquiv_rank (terminalUntouchedSourceCircleChart σ κ next X H)
    (sourceCircleForbiddenAt σ X.length)
    (untouchedSourceCircleChart_separation σ κ next (cleanStreamEquiv X).1.val X
      (terminalGlobalWitness σ κ next X) H hs) e
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `collision_hit_factor` -/

section

/-! The original exact joint hit mask and both ranks survive the actual
canonical inherited-Code inverse. These are properties of the constructed
terminal charts, not hypotheses on a supplied global decomposition. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}
noncomputable local instance terminalHitFactorQuotientFintype {A : Type} [Finite A]
    (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _
variable (σ : B → FramedShape) (κ : B → Fin 3) (next : B → B)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (H : Finset (IntrinsicUnit X))

theorem terminalRowChartHits_eq
    {rs : List (MultiWalkSource.Row (SourceRows σ) (B ⊕ B) X.length × MultiWalkSource.Row (SourceRows σ) (B ⊕ B) X.length)}
    (c : Code _ (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw) rs) :
    chartUnitHits (terminalRowQuotientEquiv σ κ next X) c = rowHitUnits X c := by
  have he (z : IntrinsicUnit X) :
      (terminalRowQuotientEquiv σ κ next X).symm (.inr z) = Quotient.mk _ (unitRow X z) := by
    apply (terminalRowQuotientEquiv σ κ next X).injective
    rw [Equiv.apply_symm_apply, terminalRowQuotientEquiv_mk_unit]
  simp only [chartUnitHits, rowHitUnits, he]

theorem terminalCircleChartHits_eq
    {cs : List (CircleAt σ X.length × CircleAt σ X.length)}
    (c : Code _ (circleSetoidAt σ κ X.length next X.raw) cs) :
    chartCoordinateHits (terminalCircleQuotientEquiv σ κ next X) c =
      circleHitUnits σ κ next X c := by
  have he (z : IntrinsicUnit X) (u : Fin 2) :
      (terminalCircleQuotientEquiv σ κ next X).symm (.inr (z,u)) =
        Quotient.mk _ (unitCircle σ κ X z u) := by
    apply (terminalCircleQuotientEquiv σ κ next X).injective
    rw [Equiv.apply_symm_apply, terminalCircleQuotientEquiv_mk_unit]
  simp only [chartCoordinateHits, circleHitUnits, he]

theorem terminalSourceRowCode_untouched_iff
    (c : Code _ (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw)
      (sourceRowForbiddenAt σ X.length)) :
    (∀ j : {z : IntrinsicUnit X // z ∉ H},
      (terminalUntouchedSourceRowChart σ κ next X H).symm (.inr j) ∉ support c) ↔
      rowHitUnits X c ⊆ H := by
  change (∀ j : {z : IntrinsicUnit X // z ∉ H},
      (retainedUnitQuotientChart (terminalRowQuotientEquiv σ κ next X) H).symm (.inr j) ∉ support c) ↔ _
  rw [retainedUnitQuotientChart_untouched_iff, terminalRowChartHits_eq]

theorem terminalSourceCircleCode_untouched_iff
    (c : Code _ (circleSetoidAt σ κ X.length next X.raw)
      (sourceCircleForbiddenAt σ X.length)) :
    (∀ j : {z : IntrinsicUnit X // z ∉ H} × Fin 2,
      (terminalUntouchedSourceCircleChart σ κ next X H).symm (.inr j) ∉ support c) ↔
      circleHitUnits σ κ next X c ⊆ H := by
  change (∀ j : {z : IntrinsicUnit X // z ∉ H} × Fin 2,
      (retainedCoordinateQuotientChart (Fin 2) (terminalCircleQuotientEquiv σ κ next X) H).symm
        (.inr j) ∉ support c) ↔ _
  rw [retainedCoordinateQuotientChart_untouched_iff, terminalCircleChartHits_eq]

noncomputable def terminalRetainedHitMask
    (c : TerminalRetainedSourceRowCodes σ κ next X H)
    (e : TerminalRetainedSourceCircleCodes σ κ next X H) : Finset (IntrinsicUnit X) :=
  retainedUnitHits H c ∪ retainedCoordinateHits H e

theorem terminalInheritedSourceRowCode_rank
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw)
    (c : TerminalUntouchedSourceRowCodes σ κ next X H) :
    rank (terminalInheritedUntouchedSourceRowCode σ κ next X H hs c) = rank c.val :=
  inheritedUntouchedCodeEquiv_rank _ _ _ c

theorem terminalInheritedSourceCircleCode_rank
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw)
    (e : TerminalUntouchedSourceCircleCodes σ κ next X H) :
    rank (terminalInheritedUntouchedSourceCircleCode σ κ next X H hs e) = rank e.val :=
  inheritedUntouchedCodeEquiv_rank _ _ _ e

theorem terminalInheritedSourceCode_hitMask
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw)
    (c : TerminalUntouchedSourceRowCodes σ κ next X H)
    (e : TerminalUntouchedSourceCircleCodes σ κ next X H) :
    terminalHitUnits σ κ next X (terminal c.val) (terminal e.val) =
      terminalRetainedHitMask σ κ next X H
        (terminalInheritedUntouchedSourceRowCode σ κ next X H hs c)
        (terminalInheritedUntouchedSourceCircleCode σ κ next X H hs e) := by
  rw [← collisionHitUnits_eq_terminal]
  change rowHitUnits X c.val ∪ circleHitUnits σ κ next X e.val = _
  rw [← terminalRowChartHits_eq σ κ next X c.val,
    ← terminalCircleChartHits_eq σ κ next X e.val]
  have hr := chartUnitHits_inherited (terminalRowQuotientEquiv σ κ next X) H
    (sourceRowForbiddenAt σ X.length)
    (untouchedSourceRowChart_separation σ κ next (cleanStreamEquiv X).1.val X
      (terminalGlobalWitness σ κ next X) H hs) c
  have hc := chartCoordinateHits_inherited (terminalCircleQuotientEquiv σ κ next X) H
    (sourceCircleForbiddenAt σ X.length)
    (untouchedSourceCircleChart_separation σ κ next (cleanStreamEquiv X).1.val X
      (terminalGlobalWitness σ κ next X) H hs) e
  exact congrArg₂ (· ∪ ·) hr hc
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `enumeration_resources` -/

section

/-! The literal geometric terminal layer has derived finite length and
slot bounds. No count bound or classifier is a field. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

theorem cleanStream_terminal_eq_of_no_units
    (X : RawCleanUnitState r α N) (hz : ∀i,X.units i=0) :
    (cleanStreamEquiv X).1.val=X := by
  let S:=cleanStripSystem (r:=r) (α:=α) (N:=N)
  have hn : S.Relation X (fun _=>[]) X:=FiniteStripSystem.Relation.nil hz
  exact ((S.encodeEquiv_relation X).code_unique X (fun _=>[]) X hn rfl).1
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport OriginalEstimatesProof
open MultiWalkSource.RawCleanUnitState
variable {q N : ℕ}

noncomputable def lengthBudget (σ : Fin (2*q)→ FramedShape) (h : ℕ) : ℕ:=
  8*(∑b : Fin (2*q),(σ b).squares)+32*(2*q)+172*h

noncomputable def slotBudget (σ : Fin (2*q)→ FramedShape) (h : ℕ) : ℕ:=
  4*(∑b : Fin (2*q),(σ b).squares)+12*(2*q)+4*lengthBudget σ h

abbrev TerminalLayer (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3) (h N : ℕ):=
  {X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N //
    (∀i,X.units i=0) ∧ ResidualAdmissibleState σ κ nextIndex X ∧
      classDeficitAt σ κ X.length nextIndex X.raw ≤ (q : ℤ)+(h : ℤ)}

variable (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)

theorem terminalLayer_length_le (hσ : ∀b,ProperHorizontalShape (σ b)) (h : ℕ) (hq : 0 < q)
    (T : TerminalLayer σ κ h N) :
    (∑j,T.val.length j) ≤ lengthBudget σ h := by
  have hb:=cleanStream_terminal_size_le_original_budget σ κ hσ T.val
    T.property.2.1.1 T.property.2.1.2 hq
  rw [cleanStream_terminal_eq_of_no_units T.val T.property.1] at hb
  have hd:=T.property.2.2
  rw [classDeficitAt_eq_originalProfileRaw σ κ T.val.length hσ T.val.raw nextIndex] at hd
  have hi : ((∑j,T.val.length j) : ℤ) ≤ (lengthBudget σ h : ℤ) := by
    dsimp only [lengthBudget]
    push_cast
    omega
  exact_mod_cast hi

theorem cleanStream_mem_terminalLayer (h : ℕ)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (hs : ResidualAdmissibleState σ κ nextIndex X)
    (hd : classDeficitAt σ κ X.length nextIndex X.raw ≤ (q : ℤ)+(h : ℤ)) :
    (∀i,(cleanStreamEquiv X).1.val.units i=0) ∧
      ResidualAdmissibleState σ κ nextIndex (cleanStreamEquiv X).1.val ∧
      classDeficitAt σ κ (cleanStreamEquiv X).1.val.length nextIndex (cleanStreamEquiv X).1.val.raw ≤ 
        (q : ℤ)+(h : ℤ) := by
  refine ⟨(cleanStreamEquiv X).1.property,?_,?_⟩
  · exact (cleanStreamEquiv_residualAdmissible_iff σ κ nextIndex X).mp hs
  · rw [←cleanStream_classDeficitAt σ κ nextIndex X]
    exact hd

theorem compact_slots_card (L : Fin (2*q)⊕Fin (2*q)→ℕ) :
    Nat.card (GlobalSlots (MultiWalkSource.degree (retainedDegree σ κ) L))=
      Nat.card (GlobalSlots (retainedDegree σ κ))+4*(∑j,L j) := by
  have hr : Nat.card (GlobalSlots (retainedDegree σ κ))=
      ∑f : RetainedFactor σ,retainedDegree σ κ f := by
    rw [Nat.card_sigma]
    simp only [Nat.card_fin]
  rw [Nat.card_sigma]
  simp only [Nat.card_fin,Fintype.sum_sum_type,MultiWalkSource.degree,
    Sum.elim_inl,Sum.elim_inr]
  rw [hr]
  congr 1
  rw [Fintype.sum_sigma]
  calc
    _=∑j : Fin (2*q)⊕Fin (2*q),4*L j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        nsmul_eq_mul,mul_one,Nat.cast_id]
      omega
    _=_ := by
      simpa only [Fintype.sum_sum_type] using (Finset.mul_sum (Finset.univ : Finset (Fin (2*q)⊕Fin (2*q))) L 4).symm

theorem terminalLayer_slots_le (hσ : ∀b,ProperHorizontalShape (σ b)) (h : ℕ) (hq : 0 < q)
    (T : TerminalLayer σ κ h N) :
    Nat.card (GlobalSlots (MultiWalkSource.degree (retainedDegree σ κ) T.val.length)) ≤ slotBudget σ h := by
  rw [compact_slots_card σ κ T.val.length]
  have hr:=retainedSlot_card_le_original σ κ hσ
  simp only [Fintype.card_fin] at hr
  have hl:=terminalLayer_length_le σ κ hσ h hq T
  dsimp only [slotBudget]
  omega

private theorem slots_card_lengthEq {F I : Type} (d : F→ℕ) {l k : I→ℕ} (he : l=k) :
    Nat.card (GlobalSlots (MultiWalkSource.degree d l))=
      Nat.card (GlobalSlots (MultiWalkSource.degree d k)) := by
  cases he
  rfl

theorem originalProfile_slots_card (hσ : ∀b,ProperHorizontalShape (σ b))
    (L : Fin (2*q)⊕Fin (2*q)→ℕ) :
    Nat.card (GlobalSlots (productDegree (stemFamily σ (sourceProfile L)) κ (gramProfile L)))=
      Nat.card (GlobalSlots (MultiWalkSource.degree (retainedDegree σ κ) L)) := by
  have ho:=slotMap_card_eq σ (sourceProfile L) κ (gramProfile L) hσ
  exact ho.symm.trans (slots_card_lengthEq (retainedDegree σ κ) (combinedLength_eq L))

theorem terminalLayer_originalSlots_le (hσ : ∀b,ProperHorizontalShape (σ b)) (h : ℕ) (hq : 0 < q)
    (T : TerminalLayer σ κ h N) :
    Nat.card (GlobalSlots (productDegree (stemFamily σ (sourceProfile T.val.length)) κ
      (gramProfile T.val.length))) ≤ slotBudget σ h := by
  rw [originalProfile_slots_card σ κ hσ T.val.length]
  exact terminalLayer_slots_le σ κ hσ h hq T

abbrev BoundedLengths (b : ℕ):=
  {L : Fin (2*q)⊕Fin (2*q)→ℕ // (∑j,L j) ≤ b}

noncomputable def boundedLengthCode (b : ℕ) (L : BoundedLengths (q:=q) b) :
    Fin (2*q)⊕Fin (2*q)→ Fin (b+1):=fun j=>⟨L.val j,by
  have hj : L.val j ≤ ∑k,L.val k:=
    Finset.single_le_sum (fun k hk=>Nat.zero_le (L.val k)) (Finset.mem_univ j)
  omega⟩

theorem boundedLengthCode_injective (b : ℕ) :
    Function.Injective (boundedLengthCode (q:=q) b) := by
  intro L M he
  apply Subtype.ext
  funext j
  exact congrArg Fin.val (congrFun he j)

instance boundedLengthsFinite (b : ℕ) : Finite (BoundedLengths (q:=q) b):=
  Finite.of_injective (boundedLengthCode (q:=q) b) (boundedLengthCode_injective b)

noncomputable def terminalLayerLengthCode (hσ : ∀b,ProperHorizontalShape (σ b)) (h : ℕ) (hq : 0 < q)
    (T : TerminalLayer σ κ h N) :
    ΣL : BoundedLengths (q:=q) (lengthBudget σ h),
      {X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N // X.length=L.val}:=
  ⟨⟨T.val.length,terminalLayer_length_le σ κ hσ h hq T⟩,⟨T.val,rfl⟩⟩

theorem terminalLayerLengthCode_injective (hσ : ∀b,ProperHorizontalShape (σ b))
    (h : ℕ) (hq : 0 < q) :
    Function.Injective (terminalLayerLengthCode σ κ hσ h hq (N:=N)) := by
  intro T U he
  apply Subtype.ext
  exact congrArg (fun c : (ΣL : BoundedLengths (q:=q) (lengthBudget σ h),
    {X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N //X.length=L.val})=>c.2.val) he

theorem terminalLayer_finite (hσ : ∀b,ProperHorizontalShape (σ b))
    (h : ℕ) (hq : 0 < q) : Finite (TerminalLayer σ κ h N):=
  Finite.of_injective (terminalLayerLengthCode σ κ hσ h hq)
    (terminalLayerLengthCode_injective σ κ hσ h hq)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

end
