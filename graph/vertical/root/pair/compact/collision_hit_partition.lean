import graph.vertical.root.pair.compact.circle_model
import graph.vertical.root.pair.compact.dirty_cover
import graph.vertical.root.pair.geometry.gram_slot_transport
import graph.finite.collision.untouched_quotient
import graph.vertical.root.pair.clean.stream_dimension
import graph.vertical.root.pair.compact.source
import graph.vertical.root.pair.compact.port_pairs
import graph.vertical.root.pair.complete_compact_source_collision

/-!
# Collision hit partition

This module collects the following parts, each in its own section:

- `angular_large`: A computed second-port failure lies on a genuine large original PT component. The no-common-mate premise is proved from the ORIGINAL coupled source labels, so no contracted-label source injection is a
- `collision_hit_partition`: Exact finite partition of the actual compact source collision mass by the original intrinsic unit-hit mask. The kernel and both collision signs stay coupled. No untouched-kernel independence is assume
-/

/-! ## `angular_large` -/

section

/-! A computed second-port failure lies on a genuine large original PT
component. The no-common-mate premise is proved from the ORIGINAL coupled
source labels, so no contracted-label source injection is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport RootPairTrace MatchingEdges
variable {B : Type} [Fintype B]

theorem enteredAngularFailure_mem_original_largePairSlots {d m : ℕ}
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))
    (G : ∀b,SourceGeometry (stemFamily σ r b))
    (Y : SameRawNumericLabels (stemFamily σ r) κ l next
      (rawPairingEquiv σ r κ l hσ P) d m)
    (a : MultiWalkSource.Edge (walkLength r l))
    (hf : EnteredAngularFailure σ κ (walkLength r l) P a) :
    slotEquiv σ r κ l hσ (gramSlot (retainedDegree σ κ) (walkLength r l) a 0 0)∈
      largePairSlots (rawSlotMatching (stemFamily σ r) κ l (rawPairingEquiv σ r κ l hσ P))
        (matching (stemFamily σ r) κ l G) := by
  let Q:=rawPairingEquiv σ r κ l hσ P
  let E:=slotEquiv σ r κ l hσ
  let W : GlobalNumericPairing (productDegree (stemFamily σ r) κ l)
      (productCoordinate (stemFamily σ r) l Y.sourceRows Y.sourceCircles (walkOutput l Y.walkRows)
        Y.outerLeft Y.outerRight (fun b=>pathLabels (Y.walkRows b) (Y.gramCircles b))):=⟨Q,Y.preserving⟩
  have hPT:=matching_no_common_original_mate (stemFamily σ r) κ l Y.sourceRows Y.sourceCircles
    Y.walkRows Y.gramCircles Y.outerLeft Y.outerRight W G Y.outer_distinct Y.gram_distinct
  by_contra hn
  have hc:=pairMatchings_commute_of_not_mem_largePairSlots
    (rawSlotMatching (stemFamily σ r) κ l Q) (matching (stemFamily σ r) κ l G) hPT
    (E (gramSlot (retainedDegree σ κ) (walkLength r l) a 0 0)) hn
  rcases hf with ⟨b,v,t,hm,hfail⟩
  have he0 : Q.val (E (gramSlot (retainedDegree σ κ) (walkLength r l) a 0 0))=
      E (gramSlot (retainedDegree σ κ) (walkLength r l) b v t) :=
    (rawPairingEquiv_mate σ r κ l hσ P _).trans (congrArg E hm)
  change Q.val ((matching (stemFamily σ r) κ l G).val
      (E (gramSlot (retainedDegree σ κ) (walkLength r l) a 0 0)))=
    (matching (stemFamily σ r) κ l G).val
      (Q.val (E (gramSlot (retainedDegree σ κ) (walkLength r l) a 0 0))) at hc
  have ht0 : (matching (stemFamily σ r) κ l G).val
      (E (gramSlot (retainedDegree σ κ) (walkLength r l) a 0 0))=
      E (gramSlot (retainedDegree σ κ) (walkLength r l) a 1 0) :=
    matching_compact_gramSlot σ r κ l hσ G a 0 0
  have hleft : Q.val ((matching (stemFamily σ r) κ l G).val
      (E (gramSlot (retainedDegree σ κ) (walkLength r l) a 0 0)))=
      E (P.val (gramSlot (retainedDegree σ κ) (walkLength r l) a 1 0)) :=
    (congrArg Q.val ht0).trans (rawPairingEquiv_mate σ r κ l hσ P _)
  have hright : (matching (stemFamily σ r) κ l G).val
      (Q.val (E (gramSlot (retainedDegree σ κ) (walkLength r l) a 0 0)))=
      E (gramSlot (retainedDegree σ κ) (walkLength r l) b v.rev t) :=
    (congrArg (matching (stemFamily σ r) κ l G).val he0).trans
      (matching_compact_gramSlot σ r κ l hσ G b v t)
  exact hfail (E.injective (hleft.symm.trans (hc.trans hright)))

theorem structurallyAdmissible_enteredAngularFailure_mem_largePairSlots
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))
    (G : ∀b,SourceGeometry (stemFamily σ r b))
    (h : StructurallyAdmissibleAt σ κ (walkLength r l) next P)
    (a : MultiWalkSource.Edge (walkLength r l))
    (hf : EnteredAngularFailure σ κ (walkLength r l) P a) :
    slotEquiv σ r κ l hσ (gramSlot (retainedDegree σ κ) (walkLength r l) a 0 0)∈
      largePairSlots (rawSlotMatching (stemFamily σ r) κ l (rawPairingEquiv σ r κ l hσ P))
        (matching (stemFamily σ r) κ l G) := by
  let Y:=SourceCollision.canonicalStructuralNumeric (stemFamily σ r) κ l next
    (rawPairingEquiv σ r κ l hσ P)
    ((structurallyAdmissibleAt_iff_original σ r κ l hσ next P).mp h)
  exact enteredAngularFailure_mem_original_largePairSlots σ r κ l hσ next P G Y a hf

/-- Every angular-fault edge consumes a distinct genuine large original slot. -/
theorem enteredAngularFailure_card_le_original_largePairSlots
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))
    (G : ∀b,SourceGeometry (stemFamily σ r b))
    (h : StructurallyAdmissibleAt σ κ (walkLength r l) next P) :
    Nat.card {a : MultiWalkSource.Edge (walkLength r l) //
      EnteredAngularFailure σ κ (walkLength r l) P a}≤
    (largePairSlots (rawSlotMatching (stemFamily σ r) κ l (rawPairingEquiv σ r κ l hσ P))
      (matching (stemFamily σ r) κ l G)).card := by
  let E:=slotEquiv σ r κ l hσ
  let f : {a : MultiWalkSource.Edge (walkLength r l) //
      EnteredAngularFailure σ κ (walkLength r l) P a}→
      {z //z∈largePairSlots
        (rawSlotMatching (stemFamily σ r) κ l (rawPairingEquiv σ r κ l hσ P))
        (matching (stemFamily σ r) κ l G)} := fun a=>
    ⟨E (gramSlot (retainedDegree σ κ) (walkLength r l) a.val 0 0),
      structurallyAdmissible_enteredAngularFailure_mem_largePairSlots
        σ r κ l hσ next P G h a.val a.property⟩
  have hi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    exact (gramSlot_injective (retainedDegree σ κ) (walkLength r l)
      (E.injective (congrArg Subtype.val he))).1
  have hc:=Nat.card_le_card_of_injective f hi
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hc

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `collision_hit_partition` -/

section

/-! Exact finite partition of the actual compact source collision mass
by the original intrinsic unit-hit mask. The kernel and both collision
signs stay coupled. No untouched-kernel independence is assumed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision HorizontalSpaceSupport
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B]
variable (σ : B → FramedShape) (κ : B → Fin 3) (next : B → B) {N : ℕ}
variable (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
local notation "R" => MultiWalkSource.rowSetoid (retainedDegree σ κ)
  (retainedAttachment σ) X.length X.raw
local notation "C" => circleSetoidAt σ κ X.length next X.raw

noncomputable def compactSourceHitValue (d m : ℕ) (H : Finset (IntrinsicUnit X))
    (weight : ℕ → ℕ → ℝ) (F : (Quotient R → Fin m) → (Quotient C → Fin d) → ℝ) : ℝ :=
  jointFilteredSignedSum R C (sourceRowForbiddenAt σ X.length) (sourceCircleForbiddenAt σ X.length)
    (fun tR tC => terminalHitUnits σ κ next X tR tC = H) weight
    (fun f g => if CompactPortProperAt σ κ X.length next X.raw g then F f g else 0)

theorem complete_compact_collision_sum_eq_hit_partition (d m : ℕ)
    (F : (Quotient R → Fin m) → (Quotient C → Fin d) → ℝ) :
    (∑ rc : Code _ R (sourceRowForbiddenAt σ X.length),
      signedTerm (fun f => ∑ cc : Code _ C (sourceCircleForbiddenAt σ X.length),
        signedTerm (fun g => if CompactPortProperAt σ κ X.length next X.raw g then F f g else 0) cc) rc) =
      ∑ H : Finset (IntrinsicUnit X), compactSourceHitValue σ κ next X d m H (fun _ _ => 1) F := by
  rw [nested_signedTerm_sum_eq_joint]
  exact jointFilteredSignedSum_partition R C (sourceRowForbiddenAt σ X.length)
    (sourceCircleForbiddenAt σ X.length) (terminalHitUnits σ κ next X) (fun _ _ => 1)
    (fun f g => if CompactPortProperAt σ κ X.length next X.raw g then F f g else 0)

theorem compactSourceHitValue_of_pair_permutations (d m : ℕ)
    (H : Finset (IntrinsicUnit X)) (weight : ℕ → ℕ → ℝ)
    (F : (Quotient R → Fin m) → (Quotient C → Fin d) → ℝ)
    (rs : List (MultiWalkSource.Row (SourceRows σ) (B ⊕ B) X.length ×
      MultiWalkSource.Row (SourceRows σ) (B ⊕ B) X.length))
    (cs : List (CircleAt σ X.length × CircleAt σ X.length))
    (hr : rs.Perm (sourceRowForbiddenAt σ X.length))
    (hc : cs.Perm (sourceCircleForbiddenAt σ X.length)) :
    jointFilteredSignedSum R C rs cs
      (fun tR tC => terminalHitUnits σ κ next X tR tC = H) weight
      (fun f g => if CompactPortProperAt σ κ X.length next X.raw g then F f g else 0) =
      compactSourceHitValue σ κ next X d m H weight F := by
  exact jointFilteredSignedSum_perm hr hc R C _ weight _

/-- The COMPLETE original source family is partitioned by the actual
intrinsic hit mask of any genuine labeled raw State representing it. -/
theorem complete_original_collision_sum_eq_hit_partition
    (r l : B → ℕ) (hσ : ∀ b, ProperHorizontalShape (σ b))
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))
    (labels : CleanRunLabels (retainedDegree σ κ) (retainedAttachment σ) (walkLength r l) P N)
    (hrows : NoSingletonRows (retainedDegree σ κ) (retainedAttachment σ) (walkLength r l) P)
    (d m : ℕ)
    (F : SourceCollision.RowLabels (stemFamily σ r) κ l (rawPairingEquiv σ r κ l hσ P) m →
      SourceCollision.CircleLabels (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P) d → ℝ) :
    (∑ rc : SourceCollision.RowCodes (stemFamily σ r) κ l (rawPairingEquiv σ r κ l hσ P),
      SourceCollision.sourceCollisionTerm (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P)
        d m F rc) =
      let Y : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N :=
        ⟨walkLength r l,P,labels,hrows⟩
      ∑ H : Finset (IntrinsicUnit Y), compactSourceHitValue σ κ next Y d m H (fun _ _ => 1)
        (fun f g => F (f ∘ (protectedRowQuotientEquiv σ r κ l hσ P).symm)
          (g ∘ (circleAtActualQuotientEquiv σ r κ l hσ next P).symm)) := by
  rw [complete_original_collision_sum_eq_compact_full σ r κ l hσ next P F]
  exact complete_compact_collision_sum_eq_hit_partition σ κ next
    (⟨walkLength r l,P,labels,hrows⟩ : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    d m (fun f g => F (f ∘ (protectedRowQuotientEquiv σ r κ l hσ P).symm)
      (g ∘ (circleAtActualQuotientEquiv σ r κ l hσ next P).symm))
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
