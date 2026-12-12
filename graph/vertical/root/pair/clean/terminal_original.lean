import graph.vertical.root.pair.dirty_edge_resource
import graph.multi.walk.clean.terminal_size_bound
import graph.vertical.root.pair.geometry.join_slack
import graph.vertical.root.pair.fixed.source
import graph.vertical.root.pair.exact_cut_mark_ledger
import graph.vertical.root.pair.reduced_continuation_charge

/-!
# Terminal original

This module collects the following parts, each in its own section:

- `terminal_original_resource`: The terminal of the genuine complete stream reader has bounded original-source resources. The proof combines the actual dirty classifier, original angular slot charge and least-strand cap count on the
- `terminal_original_budget`: The actual original structural/no-leading State has a canonical original numerical witness. Its genuine row/loop exclusions give the checked joint continuation charge, so the complete clean terminal c
-/

/-! ## `terminal_original_resource` -/

section

/-! The terminal of the genuine complete stream reader has bounded
original-source resources. The proof combines the actual dirty classifier,
original angular slot charge and least-strand cap count on the ORIGINAL
raw state. No continuation-cost invariance or stem-length budget is used. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport RootPairTrace MatchingEdges OriginalEstimatesProof
open MultiWalkSource.RawCleanUnitState
variable {K N : ℕ}

theorem cleanStream_terminal_size_le_original_resources
    (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (G : ∀b,SourceGeometry (stemFamily σ (sourceProfile X.length) b))
    (hs : StructurallyAdmissibleAt σ κ X.length nextIndex X.raw)
    (hn : AllNoLeading (retainedDegree σ κ) X.length X.raw) :
    (∑j,(cleanStreamEquiv X).1.val.length j)≤
      8*(∑b : Fin K,(σ b).squares)+26*K+
      3*quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw)+
      6*quotientContinuationCost (circleSetoidAt σ κ X.length nextIndex X.raw)+
      2*(largePairSlots (rawSlotMatching (stemFamily σ (sourceProfile X.length)) κ
        (gramProfile X.length) (originalProfileRaw σ κ X.length hσ X.raw))
        (matching (stemFamily σ (sourceProfile X.length)) κ (gramProfile X.length) G)).card := by
  have hd:=dirtyEdge_card_le_original_resources σ κ X.length nextIndex X.raw hσ hs hn
  have ha:=profile_enteredAngularFailure_card_le_largePairSlots σ κ X.length hσ X.raw G hs
  have ht:=RawCleanUnitState.cleanStreamEquiv_terminal_size_le_original_charge X
  simp only [Fintype.card_sum,Fintype.card_fin] at hd ht
  omega

theorem residualCleanStream_terminal_size_le_original_resources
    (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (X : {X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N //
      ResidualAdmissibleState σ κ nextIndex X})
    (G : ∀b,SourceGeometry (stemFamily σ (sourceProfile X.val.length) b)) :
    (∑j,(residualCleanStreamEquiv σ κ nextIndex X).1.val.length j)≤
      8*(∑b : Fin K,(σ b).squares)+26*K+
      3*quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.val.length X.val.raw)+
      6*quotientContinuationCost (circleSetoidAt σ κ X.val.length nextIndex X.val.raw)+
      2*(largePairSlots (rawSlotMatching (stemFamily σ (sourceProfile X.val.length)) κ
        (gramProfile X.val.length) (originalProfileRaw σ κ X.val.length hσ X.val.raw))
        (matching (stemFamily σ (sourceProfile X.val.length)) κ (gramProfile X.val.length) G)).card := by
  exact cleanStream_terminal_size_le_original_resources σ κ hσ X.val G X.property.1 X.property.2

/-- The original large-slot term is charged by the genuine original raw
class deficit. This remains a finite resource estimate, before any
numerical collision sum or signed response-kernel estimate. -/
theorem cleanStream_terminal_size_le_original_defect {q : ℕ}
    (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (G : ∀b,SourceGeometry (stemFamily σ (sourceProfile X.length) b))
    (hs : StructurallyAdmissibleAt σ κ X.length nextIndex X.raw)
    (hn : AllNoLeading (retainedDegree σ κ) X.length X.raw) (hq : 0< q) :
    ((∑j,(cleanStreamEquiv X).1.val.length j) : ℤ)≤
      8*((∑b : Fin (2*q),(σ b).squares) : ℤ)+26*(2*(q : ℤ))+
      3*(quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw) : ℤ)+
      6*(quotientContinuationCost (circleSetoidAt σ κ X.length nextIndex X.raw) : ℤ)+
      40*(generatedClassDeficit (stemFamily σ (sourceProfile X.length)) κ (gramProfile X.length)
        nextIndex (originalProfileRaw σ κ X.length hσ X.raw)-(q : ℤ)) := by
  have ht:=cleanStream_terminal_size_le_original_resources σ κ hσ X G hs hn
  have ht' : ((∑j,(cleanStreamEquiv X).1.val.length j) : ℤ)≤
      8*((∑b : Fin (2*q),(σ b).squares) : ℤ)+26*(2*(q : ℤ))+
      3*(quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw) : ℤ)+
      6*(quotientContinuationCost (circleSetoidAt σ κ X.length nextIndex X.raw) : ℤ)+
      2*((largePairSlots (rawSlotMatching (stemFamily σ (sourceProfile X.length)) κ
        (gramProfile X.length) (originalProfileRaw σ κ X.length hσ X.raw))
        (matching (stemFamily σ (sourceProfile X.length)) κ (gramProfile X.length) G)).card : ℤ) := by
    exact_mod_cast ht
  have he:=large_pair_slots_card_le_twenty_excess (stemFamily σ (sourceProfile X.length)) κ
    (gramProfile X.length) G (originalProfileRaw σ κ X.length hσ X.raw)
    (originalProfileNumeric σ κ X.length hσ X.raw hs) hq
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `terminal_original_budget` -/

section

/-! The actual original structural/no-leading State has a canonical
original numerical witness. Its genuine row/loop exclusions give the
checked joint continuation charge, so the complete clean terminal costs
only the ORIGINAL horizontal source, copy count and actual deficit excess.
No stem-length baseline or continuation resource premise is introduced. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport OriginalEstimatesProof RootPairTrace
open MultiWalkSource.RawCleanUnitState
variable {q N : ℕ}

 theorem originalState_joint_continuation_le_excess
    (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (hs : StructurallyAdmissibleAt σ κ X.length nextIndex X.raw)
    (hn : AllNoLeading (retainedDegree σ κ) X.length X.raw) (hq : 0< q) :
    2*(quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw) : ℤ)+
      (quotientContinuationCost (circleSetoidAt σ κ X.length nextIndex X.raw) : ℤ)≤
      22*(generatedClassDeficit (stemFamily σ (sourceProfile X.length)) κ (gramProfile X.length)
        nextIndex (originalProfileRaw σ κ X.length hσ X.raw)-(q : ℤ))+2*(q : ℤ)-2 := by
  let r:=sourceProfile X.length
  let l:=gramProfile X.length
  let Q:=originalProfileRaw σ κ X.length hσ X.raw
  let Y:=originalProfileNumeric σ κ X.length hσ X.raw hs
  let O : ProtectedFreeEar.Word (stemFamily σ r) κ nextIndex _ _ l:=⟨Q,Y⟩
  have hrowsProfile : NoSingletonRows (retainedDegree σ κ) (retainedAttachment σ)
      (walkLength r l) (profileRaw σ κ X.length X.raw):=
    (noSingletonRows_lengthCast_iff (retainedDegree σ κ) (retainedAttachment σ)
      (combinedLength_eq X.length).symm X.raw).mpr X.rows
  have hrows : ∀a : PhysicalRow (stemFamily σ r) l,∃b,b≠a ∧
      (generatedRowSetoid (stemFamily σ r) κ l O.1).r b a:=
    (noSingletonRows_iff_original_rows σ r κ l hσ (profileRaw σ κ X.length X.raw)).mp hrowsProfile
  have hnoProfile : AllNoLeading (retainedDegree σ κ) (walkLength r l)
      (profileRaw σ κ X.length X.raw):=
    (allNoLeading_lengthCast_iff (retainedDegree σ κ) (combinedLength_eq X.length).symm X.raw).mpr hn
  have hno : FreeLinearInterval.NoLeadingWord (stemFamily σ r) κ nextIndex O:=
    (allNoLeading_iff_original σ r κ l hσ nextIndex (profileRaw σ κ X.length X.raw) Y).mp hnoProfile
  have hloop : ∀b (e : Fin (l b)),¬ProtectedFreeEar.loopAt (stemFamily σ r) κ nextIndex O b e:=
    FreeLinearInterval.NoLeadingWord.no_loopAt (stemFamily σ r) κ nextIndex O hno
  have hcharge:=reduced_stem_joint_continuation_root_join_charge σ r l κ hσ O hq hrows hloop
  have hr : generatedRowContinuationCost (stemFamily σ r) κ l Q=
      quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw):=
    originalProfileRaw_rowCost σ κ X.length hσ X.raw
  have hc : generatedCircleContinuationCost (stemFamily σ r) κ l nextIndex Q=
      quotientContinuationCost (circleSetoidAt σ κ X.length nextIndex X.raw):=
    originalProfileRaw_circleCost σ κ X.length hσ X.raw
  have hj:=angularJoinSlack_nonneg (stemFamily σ r) κ l (stemFamilySourceGeometry σ r hσ) Q
  simp only [O] at hcharge
  rw [hr,hc] at hcharge
  dsimp only [r,l,Q] at hcharge hj
  omega

 theorem cleanStream_terminal_size_le_original_budget
    (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (hs : StructurallyAdmissibleAt σ κ X.length nextIndex X.raw)
    (hn : AllNoLeading (retainedDegree σ κ) X.length X.raw) (hq : 0< q) :
    ((∑j,(cleanStreamEquiv X).1.val.length j) : ℤ)≤
      8*((∑b : Fin (2*q),(σ b).squares) : ℤ)+32*(2*(q : ℤ))+
      172*(generatedClassDeficit (stemFamily σ (sourceProfile X.length)) κ (gramProfile X.length)
        nextIndex (originalProfileRaw σ κ X.length hσ X.raw)-(q : ℤ)) := by
  have ht:=cleanStream_terminal_size_le_original_defect σ κ hσ X
    (stemFamilySourceGeometry σ (sourceProfile X.length) hσ) hs hn hq
  have hc:=originalState_joint_continuation_le_excess σ κ hσ X hs hn hq
  omega

 theorem residualCleanStream_terminal_size_le_original_budget
    (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (X : {X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N //
      ResidualAdmissibleState σ κ nextIndex X}) (hq : 0< q) :
    ((∑j,(residualCleanStreamEquiv σ κ nextIndex X).1.val.length j) : ℤ)≤
      8*((∑b : Fin (2*q),(σ b).squares) : ℤ)+32*(2*(q : ℤ))+
      172*(generatedClassDeficit (stemFamily σ (sourceProfile X.val.length)) κ (gramProfile X.val.length)
        nextIndex (originalProfileRaw σ κ X.val.length hσ X.val.raw)-(q : ℤ)) := by
  exact cleanStream_terminal_size_le_original_budget σ κ hσ X.val X.property.1 X.property.2 hq
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
