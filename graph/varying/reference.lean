import graph.varying.reference_boundary_entry
import graph.critical.reference_owner_budget
import graph.varying.word

/-!
# Reference

This module collects the following parts, each in its own section:

- `reference_forest_entry`: Cross-word nonboundary canonical forest entries from actual histories
- `reference_mixed_transport`: Raw reference-owner mixed row reconstruction across different words
-/

/-! ## `reference_forest_entry` -/

section

/-!
# Cross-word nonboundary canonical forest entries from actual histories

The unchanged E-only forest supplies a lower-rank regular-LAST row or an
exceptional row at every nonmiddle internal entry. Its physical other slot
therefore belongs to a decoded rowpair. Actual saved middle slots are read
from the reference lookup. Together with cross-word LAST-circle completion
this recovers the entering mate in common raw addresses.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Local forest rank supplies the complete already decoded physical-other
edge. No equality of the future word or target row is assumed. -/
theorem canonical_forest_swap_ready_of_nonmiddle {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (hp : overlapMoment d p ≠ 0) (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (i : Fin k) (E : Finset (Fin (Shapes ts i).squares))
    (hE : ∀ a, a ∉ E ↔ RegularSquare ts p ⟨i,a⟩)
    (a : CriticalRowForest.Row (ts i) E) (hal : squareLast p ⟨i,a.val⟩ = i)
    (hleft : (CriticalRowForest.enter (ts i) E a).1 ≠ (Shapes ts i).left)
    (hmiddle : ¬BlockMiddleCircle p i (CriticalRowForest.enter (ts i) E a).1)
    (hex : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → RawKnownMateEdge ts us W V x)
    (hlower : ∀ b : CriticalRowForest.Row (ts i) E,
      CriticalRowForest.rank (ts i) E b < CriticalRowForest.rank (ts i) E a →
      squareLast p ⟨i,b.val⟩ = i →
      ∀ s : RowFiber ts ⟨i,b.val⟩, RawKnownMateEdge ts us W V (rowFiberSlot ts ⟨i,b.val⟩ s)) :
    RawKnownMateEdge ts us W V
      (circleSlotSwap ts (rowFiberSlot ts ⟨i,a.val⟩ (CriticalRowForest.enter (ts i) E a))) := by
  let s := CriticalRowForest.enter (ts i) E a
  have has : (Shapes ts i).index a.val s.1 ≠ 0 :=
    Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le s.2.val) s.2.isLt)
  rcases CriticalRowForest.enter_cases (ts i) E a with hh | ⟨e,he,hes⟩ | ⟨b,hrank,hne,hbs⟩
  · exact False.elim (hleft hh)
  · obtain ⟨t,ht⟩ := canonical_swap_eq_other_row_slot ts i a.val e
      (fun hh => a.property (hh.symm ▸ he)) s hes
    rw [ht]
    exact hex _ (fun hr => ((hE e).mpr hr) he)
  · have hbl := regular_last_neighbor_of_no_middle_circle ts d p hp i a.val b.val s.1
      hal ((hE b.val).mp b.property) has hbs hmiddle
    obtain ⟨t,ht⟩ := canonical_swap_eq_other_row_slot ts i a.val b.val
      (fun hh => hne (Subtype.ext hh.symm)) s hbs
    rw [ht]
    exact hlower b hrank hbl t

private theorem varying_forest_entry_ne_right {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (E : Finset (Fin (Shapes ts i).squares))
    (a : CriticalRowForest.Row (ts i) E)
    (hl : (CriticalRowForest.enter (ts i) E a).1 ≠ (Shapes ts i).left) :
    (CriticalRowForest.enter (ts i) E a).1 ≠ (Shapes ts i).right := by
  let s := CriticalRowForest.enter (ts i) E a
  have has : (Shapes ts i).index a.val s.1 ≠ 0 :=
    Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le s.2.val) s.2.isLt)
  rcases CriticalRowForest.enter_cases (ts i) E a with hh | ⟨e,he,hes⟩ | ⟨b,_,hne,hbs⟩
  · exact False.elim (hl hh)
  · exact encoded_distinct_rows_shared_circle_ne_right (ts i) a.val e s.1
      (fun hh => a.property (hh.symm ▸ he)) has hes
  · exact encoded_distinct_rows_shared_circle_ne_right (ts i) a.val b.val s.1
      (fun hh => hne (Subtype.ext hh.symm)) has hbs

/-- The actual nonboundary canonical entering mates synchronize before a
row symbol is read. The raw source/swap addresses are the source selector's
geometry output; actual mates are derived from state/reference histories. -/
theorem raw_canonical_nonboundary_entering_mates_eq {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (i : Fin k) (E : Finset (Fin (Shapes ts i).squares))
    (F : Finset (Fin (Shapes us i).squares))
    (hE : ∀ a, a ∉ E ↔ RegularSquare ts p ⟨i,a⟩)
    (hF : ∀ b, b ∉ F ↔ RegularSquare us q ⟨i,b⟩)
    (a : CriticalRowForest.Row (ts i) E) (b : CriticalRowForest.Row (us i) F)
    (hal : squareLast p ⟨i,a.val⟩ = i) (hbl : squareLast q ⟨i,b.val⟩ = i)
    (haLeft : (CriticalRowForest.enter (ts i) E a).1 ≠ (Shapes ts i).left)
    (hbLeft : (CriticalRowForest.enter (us i) F b).1 ≠ (Shapes us i).left)
    (hraw : rawSlot (rowFiberSlot ts ⟨i,a.val⟩ (CriticalRowForest.enter (ts i) E a)) =
      rawSlot (rowFiberSlot us ⟨i,b.val⟩ (CriticalRowForest.enter (us i) F b)))
    (hrawSwap : rawSlot (circleSlotSwap ts
      (rowFiberSlot ts ⟨i,a.val⟩ (CriticalRowForest.enter (ts i) E a))) =
      rawSlot (circleSlotSwap us
        (rowFiberSlot us ⟨i,b.val⟩ (CriticalRowForest.enter (us i) F b))))
    (hexP : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → RawKnownMateEdge ts us W V x)
    (hexQ : ∀ y : FourierSlotOccurrence (Shapes us),
      ¬RegularSquare us q (slotSquare us y) → RawKnownMateEdge us ts V W y)
    (hrefP : ∀ x ∈ criticalReferenceSlots p, RawKnownMateEdge ts us W V x)
    (hrefQ : ∀ y ∈ criticalReferenceSlots q, RawKnownMateEdge us ts V W y)
    (hpriorP : ∀ x : FourierSlotOccurrence (Shapes ts), x.1.1 < i →
      RegularSquare ts p (slotSquare ts x) → squareLast p (slotSquare ts x) = x.1.1 →
        RawKnownMateEdge ts us W V x)
    (hpriorQ : ∀ y : FourierSlotOccurrence (Shapes us), y.1.1 < i →
      RegularSquare us q (slotSquare us y) → squareLast q (slotSquare us y) = y.1.1 →
        RawKnownMateEdge us ts V W y)
    (hlowerP : ∀ c : CriticalRowForest.Row (ts i) E,
      CriticalRowForest.rank (ts i) E c < CriticalRowForest.rank (ts i) E a →
      squareLast p ⟨i,c.val⟩ = i →
      ∀ s : RowFiber ts ⟨i,c.val⟩, RawKnownMateEdge ts us W V (rowFiberSlot ts ⟨i,c.val⟩ s))
    (hlowerQ : ∀ c : CriticalRowForest.Row (us i) F,
      CriticalRowForest.rank (us i) F c < CriticalRowForest.rank (us i) F b →
      squareLast q ⟨i,c.val⟩ = i →
      ∀ r : RowFiber us ⟨i,c.val⟩, RawKnownMateEdge us ts V W (rowFiberSlot us ⟨i,c.val⟩ r)) :
    rawSlot (W.mate (rowFiberSlot ts ⟨i,a.val⟩ (CriticalRowForest.enter (ts i) E a))) =
      rawSlot (V.mate (rowFiberSlot us ⟨i,b.val⟩ (CriticalRowForest.enter (us i) F b))) := by
  let x := rowFiberSlot ts ⟨i,a.val⟩ (CriticalRowForest.enter (ts i) E a)
  let y := rowFiberSlot us ⟨i,b.val⟩ (CriticalRowForest.enter (us i) F b)
  by_cases hmp : BlockMiddleCircle p i (CriticalRowForest.enter (ts i) E a).1
  · obtain ⟨z,hxz,_,_,hm⟩ := hrefP x (last_internal_middle_slot_mem_reference ts d p hp i a.val
      hal _ hmp haLeft (varying_forest_entry_ne_right ts i E a haLeft))
    have hz : z = y := rawSlot_injective us (hxz.symm.trans hraw)
    simpa only [hz] using hm
  by_cases hmq : BlockMiddleCircle q i (CriticalRowForest.enter (us i) F b).1
  · obtain ⟨z,hyz,_,_,hm⟩ := hrefQ y (last_internal_middle_slot_mem_reference us d q hq i b.val
      hbl _ hmq hbLeft (varying_forest_entry_ne_right us i F b hbLeft))
    have hz : z = x := rawSlot_injective ts (hyz.symm.trans hraw.symm)
    simpa only [hz] using hm.symm
  apply raw_last_circle_mate_forced_by_prior_last_rows ts us W V x y hraw hrawSwap
    (last_circle_of_last_square_not_middle ts d p hp x hal hmp)
    (last_circle_of_last_square_not_middle us d q hq y hbl hmq) hexP hexQ hpriorP hpriorQ
  · exact canonical_forest_swap_ready_of_nonmiddle ts us d hp W V i E hE a hal haLeft hmp hexP hlowerP
  · exact canonical_forest_swap_ready_of_nonmiddle us ts d hq V W i F hF b hbl hbLeft hmq hexQ hlowerQ

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `reference_mixed_transport` -/

section

/-! # Raw reference-owner mixed row reconstruction across different words

After the source and touched target trees are revealed, the local actual
binary/optional ternary symbol reconstructs all original mates in common
literal addresses. Its good branch uses the recovered reference cut's
actual pair theorem, rather than the old expanded image cut.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem raw_row_mates_eq_of_enter_and_referencePairCode {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (d : ℕ) (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (ha : RegularSquare ts p a) (hb : RegularSquare us q b)
    (hclean : ReferenceOwnerUncut ts W a) (hclean' : ReferenceOwnerUncut us V b)
    (hal : squareLast p a = a.1) (hbl : squareLast q b = b.1)
    (htree : ts a.1 = us b.1) (hrow : a.2.val = b.2.val)
    (s : RowFiber ts a) (r : RowFiber us b)
    (hcircle : s.1.val = r.1.val) (hord : s.2.val = r.2.val)
    (he : rawSlot (W.mate (rowFiberSlot ts a s)) = rawSlot (V.mate (rowFiberSlot us b r)))
    (htargetTree : ts (W.mate (rowFiberSlot ts a s)).1.1 =
      us (V.mate (rowFiberSlot us b r)).1.1)
    (hc : FourSlot.rootedPairCode (globalPairRowCoordinates ts a s)
        (normalizedMateStar ts (globalPairRowCoordinates ts) W a ha)
        (reference_last_normalizedMateStar_preservesPairs ts d hp W a.1 a.2 ha hal hclean) =
      FourSlot.rootedPairCode (globalPairRowCoordinates us b r)
        (normalizedMateStar us (globalPairRowCoordinates us) V b hb)
        (reference_last_normalizedMateStar_preservesPairs us d hq V b.1 b.2 hb hbl hclean')) :
    ∀ (s' : RowFiber ts a) (r' : RowFiber us b), s'.1.val = r'.1.val → s'.2.val = r'.2.val →
      rawSlot (W.mate (rowFiberSlot ts a s')) = rawSlot (V.mate (rowFiberSlot us b r')) := by
  have hsource := treePairCoordinate_eq_of_raw htree s r hrow hcircle hord
  have henter := originalSlotCoordinate_eq_of_raw
    (W.mate (rowFiberSlot ts a s)) (V.mate (rowFiberSlot us b r)) htargetTree he
  rw [originalSlotCoordinate_actual_mate ts (globalPairRowCoordinates ts) W a ha s,
    originalSlotCoordinate_actual_mate us (globalPairRowCoordinates us) V b hb r] at henter
  change globalPairRowCoordinates ts a s = globalPairRowCoordinates us b r at hsource
  rw [hsource] at henter hc
  have hstar := FourSlot.rootedPairCode_determines (globalPairRowCoordinates us b r)
    (normalizedMateStar ts (globalPairRowCoordinates ts) W a ha)
    (normalizedMateStar us (globalPairRowCoordinates us) V b hb)
    (reference_last_normalizedMateStar_preservesPairs ts d hp W a.1 a.2 ha hal hclean)
    (reference_last_normalizedMateStar_preservesPairs us d hq V b.1 b.2 hb hbl hclean') henter hc
  have htargetW := mate_slotSquare ts W (rowFiberSlot ts a s) ha
  have htargetV := mate_slotSquare us V (rowFiberSlot us b r) hb
  rw [slotSquare_rowFiberSlot] at htargetW htargetV
  have hblock : (squareMate ts W a).1 = (squareMate us V b).1 := by
    have hh := congrArg Prod.fst he
    change (W.mate (rowFiberSlot ts a s)).1.1 = (V.mate (rowFiberSlot us b r)).1.1 at hh
    exact (congrArg (fun z : SquareOccurrence (Shapes ts) => z.1) htargetW).symm.trans
      (hh.trans (congrArg (fun z : SquareOccurrence (Shapes us) => z.1) htargetV))
  have hrow' : (squareMate ts W a).2.val = (squareMate us V b).2.val := by
    have hh := congrArg (fun z : RawSlot k => z.2.1) he
    exact (congrArg (fun z : SquareOccurrence (Shapes ts) => z.2.val) htargetW).symm.trans
      (hh.trans (congrArg (fun z : SquareOccurrence (Shapes us) => z.2.val) htargetV))
  have htree' : ts (squareMate ts W a).1 = us (squareMate us V b).1 := by
    have hw : (W.mate (rowFiberSlot ts a s)).1.1 = (squareMate ts W a).1 :=
      congrArg (fun z : SquareOccurrence (Shapes ts) => z.1) htargetW
    have hv : (V.mate (rowFiberSlot us b r)).1.1 = (squareMate us V b).1 :=
      congrArg (fun z : SquareOccurrence (Shapes us) => z.1) htargetV
    exact (congrArg ts hw).symm.trans (htargetTree.trans (congrArg us hv))
  intro s' r' hc' hn'
  exact raw_row_mates_eq_of_square_star_eq ts us W V a b ha hb hblock hrow' htree' hstar s' r'
    (treePairCoordinate_eq_of_raw htree s' r' hrow hc' hn')

/-- The branch has already been synchronized from the common source-side
reference cut before consuming any optional ternary symbol. -/
theorem raw_row_mates_eq_of_enter_and_referenceMixedCode {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (ha : RegularSquare ts p a) (hb : RegularSquare us q b)
    (hal : squareLast p a = a.1) (hbl : squareLast q b = b.1)
    (htree : ts a.1 = us b.1) (hrow : a.2.val = b.2.val)
    (s : RowFiber ts a) (r : RowFiber us b)
    (hcircle : s.1.val = r.1.val) (hord : s.2.val = r.2.val)
    (he : rawSlot (W.mate (rowFiberSlot ts a s)) = rawSlot (V.mate (rowFiberSlot us b r)))
    (htargetTree : ts (W.mate (rowFiberSlot ts a s)).1.1 =
      us (V.mate (rowFiberSlot us b r)).1.1)
    (hgood : ReferenceOwnerUncut ts W a ↔ ReferenceOwnerUncut us V b)
    (hc : ReferenceLastRootedCode ts d hp W a ha hal s =
      ReferenceLastRootedCode us d hq V b hb hbl r) :
    ∀ (s' : RowFiber ts a) (r' : RowFiber us b), s'.1.val = r'.1.val → s'.2.val = r'.2.val →
      rawSlot (W.mate (rowFiberSlot ts a s')) = rawSlot (V.mate (rowFiberSlot us b r')) := by
  by_cases hg : ReferenceOwnerUncut ts W a
  · have hg' := hgood.mp hg
    have hpair := congrArg Prod.fst hc
    simp only [ReferenceLastRootedCode,dite_eq_left hg,dite_eq_left hg'] at hpair
    exact raw_row_mates_eq_of_enter_and_referencePairCode ts us d hp hq W V a b ha hb
      hg hg' hal hbl htree hrow s r hcircle hord he htargetTree hpair
  · have hg' : ¬ReferenceOwnerUncut us V b := fun hh => hg (hgood.mpr hh)
    simp only [ReferenceLastRootedCode,dite_eq_right hg,dite_eq_right hg'] at hc
    have hfirst := congrArg Prod.fst hc
    have hsecond := Option.some.inj (congrArg Prod.snd hc)
    have hsix := rootedSixSplit.injective (Prod.ext hfirst hsecond)
    exact raw_row_mates_eq_of_enter_and_rootedCode ts us W V a b ha hb
      htree hrow s r hcircle hord he htargetTree hsix

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
