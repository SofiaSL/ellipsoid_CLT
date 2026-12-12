import graph.core.physical_circle
import graph.overlap.wick_witness
import graph.exceptional.zero

/-!
# Circle

This module collects the following parts, each in its own section:

- `circle_slots`: The two actual Fourier slots at a physical circle node
- `circle_swap`: The actual circle-slot swap and retained Wick transport
- `circle_stable_cut`: An actual mate-stable enlargement of physical circle cuts
- `circle_mate`: The actual global mate of a retained physical circle
-/

/-! ## `circle_slots` -/

section

/-!
# The two actual Fourier slots at a physical circle node

An internal physical node consists of one degree-two column. An outgoing
trace node consists of its right boundary and its successor's left boundary,
each of degree one. The resulting fibers are actual original Fourier slots;
neither the overlap pattern nor its Wick witness changes this partition.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev ColumnSlot {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (a : CircleOccurrence (Shapes ts)) :=
  Σ b : Fin (Shapes ts a.1).squares, Fin ((Shapes ts a.1).index b a.2)

def slotCircle {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (s : FourierSlotOccurrence (Shapes ts)) : CircleOccurrence (Shapes ts) :=
  ⟨s.1.1, s.1.2.2⟩

noncomputable def slotNode {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (s : FourierSlotOccurrence (Shapes ts)) : CircleNode ts :=
  occurrenceNode ts (slotCircle ts s)

abbrev CircleSlotFiber {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (x : CircleNode ts) :=
  Σ a : {a : CircleOccurrence (Shapes ts) // occurrenceNode ts a = x}, ColumnSlot ts a.val

theorem columnSlot_card {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (a : CircleOccurrence (Shapes ts)) :
    Nat.card (ColumnSlot ts a) =
      if a.2 = (Shapes ts a.1).left ∨ a.2 = (Shapes ts a.1).right then 1 else 2 := by
  classical
  rcases a with ⟨i, c⟩
  have hc : c.val < (Cactus.encode (ts i)).interior + 2 := c.isLt
  have hboundary : c.val < 2 ↔ c = (Shapes ts i).left ∨ c = (Shapes ts i).right := by
    constructor
    · intro hh
      have he : c.val = 0 ∨ c.val = 1 := by omega
      rcases he with he | he
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (Fin.ext he)
    · rintro (he | he)
      · rw [he]
        change (0 : ℕ) < 2
        omega
      · rw [he]
        change (1 : ℕ) < 2
        omega
  have hcolumn : (∑ b : Fin (Shapes ts i).squares, (Shapes ts i).index b c) =
      (Cactus.encode (ts i)).column c.val := by
    unfold FramedShape.column
    apply Finset.sum_congr rfl
    intro b _
    have hb : b.val < (Cactus.encode (ts i)).squares := b.isLt
    change (Cactus.encode (ts i)).edge b c = _
    simp only [FramedShape.value, hb, hc, and_self, ite_true]
  calc
    _ = ∑ b : Fin (Shapes ts i).squares, (Shapes ts i).index b c := by
      simp only [ColumnSlot, Nat.card_sigma, Nat.card_fin]
    _ = _ := hcolumn
    _ = _ := by
      rw [Cactus.encode_regularColumns (ts i)]
      simp only [hc, ite_true, hboundary]

theorem occurrenceNode_internal_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (a : CircleOccurrence (Shapes ts))
    (b : InternalCircle ts) : occurrenceNode ts a = .inl b ↔ a = b.val := by
  classical
  constructor
  · intro hh
    by_cases hl : a.2 = (Shapes ts a.1).left
    · rw [occurrenceNode, dite_eq_left hl] at hh
      cases hh
    · by_cases hr : a.2 = (Shapes ts a.1).right
      · rw [occurrenceNode, dite_eq_right hl, dite_eq_left hr] at hh
        cases hh
      · rw [occurrenceNode, dite_eq_right hl, dite_eq_right hr] at hh
        exact congrArg Subtype.val (Sum.inl.inj hh)
  · intro hh
    subst a
    rw [occurrenceNode, dite_eq_right b.property.1, dite_eq_right b.property.2]

theorem occurrenceNode_outgoing_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (a : CircleOccurrence (Shapes ts))
    (i : Fin k) : occurrenceNode ts a = .inr i ↔
      a = ⟨i, (Shapes ts i).right⟩ ∨
        a = ⟨nextIndex i, (Shapes ts (nextIndex i)).left⟩ := by
  classical
  constructor
  · rcases a with ⟨j, c⟩
    intro hh
    by_cases hl : c = (Shapes ts j).left
    · rw [occurrenceNode, dite_eq_left hl] at hh
      have hp : (successorEquiv k).symm j = i := Sum.inr.inj hh
      have hj : j = nextIndex i := by
        have he := congrArg (successorEquiv k) hp
        simpa only [Equiv.apply_symm_apply, successorEquiv_apply] using he
      subst j
      subst c
      exact Or.inr rfl
    · by_cases hr : c = (Shapes ts j).right
      · rw [occurrenceNode, dite_eq_right hl, dite_eq_left hr] at hh
        have hj : j = i := Sum.inr.inj hh
        subst j
        subst c
        exact Or.inl rfl
      · rw [occurrenceNode, dite_eq_right hl, dite_eq_right hr] at hh
        cases hh
  · rintro (rfl | rfl)
    · rw [occurrenceNode,
        dite_eq_right (Ne.symm (Cactus.encode (ts i)).boundary_distinct), dite_eq_left rfl]
    · rw [occurrenceNode, dite_eq_left rfl]
      congr 1
      exact (successorEquiv k).symm_apply_apply i

theorem nodeClass_occurrenceNode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (a : CircleOccurrence (Shapes ts)) :
    nodeClass ts p (occurrenceNode ts a) = Quotient.mk p.circle a := by
  classical
  rcases a with ⟨i, c⟩
  unfold occurrenceNode
  split_ifs with hl hr
  · change c = (Shapes ts i).left at hl
    subst c
    let j := (successorEquiv k).symm i
    have hj : nextIndex j = i := (successorEquiv k).apply_symm_apply i
    have hh := Quotient.sound (p.trace_boundary j)
    change pathRightClass p j = pathLeftClass p (nextIndex j) at hh
    rw [hj] at hh
    change pathRightClass p j = Quotient.mk p.circle ⟨i, (Shapes ts i).left⟩
    exact hh
  · change c = (Shapes ts i).right at hr
    subst c
    rfl
  · rfl

theorem nodeClass_slotNode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (s : FourierSlotOccurrence (Shapes ts)) :
    nodeClass ts p (slotNode ts s) = Quotient.mk p.circle (slotCircle ts s) :=
  nodeClass_occurrenceNode ts p _

/-- Explicitly regrouping original slots by physical node adds no labels,
slot ordinals, or choices to those original slots. -/
noncomputable def circleSlotTotalEquiv {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) :
    (Σ x : CircleNode ts, CircleSlotFiber ts x) ≃ FourierSlotOccurrence (Shapes ts) where
  toFun x := ⟨⟨x.2.1.val.1, x.2.2.1, x.2.1.val.2⟩, x.2.2.2⟩
  invFun s := ⟨slotNode ts s, ⟨⟨slotCircle ts s, rfl⟩, ⟨s.1.2.1, s.2⟩⟩⟩
  left_inv x := by
    rcases x with ⟨x, ⟨⟨⟨i, c⟩, hx⟩, ⟨b, n⟩⟩⟩
    change occurrenceNode ts ⟨i, c⟩ = x at hx
    subst x
    rfl
  right_inv s := by rcases s with ⟨⟨i, b, c⟩, n⟩; rfl

@[simp] theorem slotNode_circleSlotTotalEquiv {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (x : CircleNode ts) (s : CircleSlotFiber ts x) :
    slotNode ts (circleSlotTotalEquiv ts ⟨x, s⟩) = x := s.1.property

/-- Every physical circle node has exactly two actual Fourier slots. This
holds also for a cyclic word of length one; its two boundary slots differ. -/
theorem circleSlotFiber_card {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (x : CircleNode ts) : Nat.card (CircleSlotFiber ts x) = 2 := by
  classical
  cases x with
  | inl b =>
      have hc : Fintype.card {a : CircleOccurrence (Shapes ts) //
          occurrenceNode ts a = .inl b} = 1 := by
        simpa only [Fintype.card_subtype_eq] using Fintype.card_congr
          (Equiv.subtypeEquivRight (fun a => occurrenceNode_internal_iff ts a b))
      rw [CircleSlotFiber, Nat.card_sigma]
      calc
        _ = ∑ _a : {a : CircleOccurrence (Shapes ts) // occurrenceNode ts a = .inl b},
            (2 : ℕ) := by
          apply Finset.sum_congr rfl
          intro a _
          have ha := (occurrenceNode_internal_iff ts a.val b).mp a.property
          rw [ha, columnSlot_card]
          simp only [b.property.1, b.property.2, or_self, ite_false]
        _ = _ := by simp [hc]
  | inr i =>
      let r : CircleOccurrence (Shapes ts) := ⟨i, (Shapes ts i).right⟩
      let l : CircleOccurrence (Shapes ts) :=
        ⟨nextIndex i, (Shapes ts (nextIndex i)).left⟩
      have hne : r ≠ l := by
        intro he
        have hv := congrArg (fun a : CircleOccurrence (Shapes ts) => a.2.val) he
        change (1 : ℕ) = 0 at hv
        omega
      have hc : Fintype.card {a : CircleOccurrence (Shapes ts) //
          occurrenceNode ts a = .inr i} = 2 := by
        let e : {a : CircleOccurrence (Shapes ts) // occurrenceNode ts a = .inr i} ≃
            ({r, l} : Finset (CircleOccurrence (Shapes ts))) :=
          Equiv.subtypeEquivRight (fun a => by
            simpa only [Finset.mem_insert, Finset.mem_singleton] using
              occurrenceNode_outgoing_iff ts a i)
        simpa only [Fintype.card_coe, Finset.card_pair hne] using Fintype.card_congr e
      rw [CircleSlotFiber, Nat.card_sigma]
      calc
        _ = ∑ _a : {a : CircleOccurrence (Shapes ts) // occurrenceNode ts a = .inr i},
            (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro a _
          rcases (occurrenceNode_outgoing_iff ts a.val i).mp a.property with ha | ha
          · rw [ha, columnSlot_card]
            simp only [or_true, ite_true]
          · rw [ha, columnSlot_card]
            simp only [true_or, ite_true]
        _ = _ := by simp [hc]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `circle_swap` -/

section

/-!
# The actual circle-slot swap and retained Wick transport

Each physical node has two slots. Swapping them is intrinsic: changing the
chosen numbering of those two slots does not change the swap. A legal Wick
mate cannot stay at a retained physical node. The two-node circle-class
fiber bound therefore forces the Wick mate to commute with the circle swap
when the source and both target nodes survive the actual trace-core cuts.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem coreCircle_finTwoSwap_ne (a : Fin 2) :
    Equiv.swap (0 : Fin 2) 1 a ≠ a := by
  fin_cases a <;> simp

private theorem coreCircle_finTwoSwap_eq (a b : Fin 2) (h : a ≠ b) :
    Equiv.swap (0 : Fin 2) 1 a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

noncomputable def circleSlotFiberPairEquiv {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (x : CircleNode ts) :
    CircleSlotFiber ts x ≃ Fin 2 := by
  classical
  letI : Fintype (CircleSlotFiber ts x) := Fintype.ofFinite _
  exact Fintype.equivFinOfCardEq
    (by simpa only [Nat.card_eq_fintype_card] using circleSlotFiber_card ts x)

noncomputable def circleSlotFiberSwap {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (x : CircleNode ts) :
    Equiv.Perm (CircleSlotFiber ts x) :=
  (circleSlotFiberPairEquiv ts x).trans
    ((Equiv.swap (0 : Fin 2) 1).trans (circleSlotFiberPairEquiv ts x).symm)

theorem circleSlotFiberSwap_involutive {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (x : CircleNode ts) :
    Function.Involutive (circleSlotFiberSwap ts x) := by
  intro a
  change (circleSlotFiberPairEquiv ts x).symm
    (Equiv.swap (0 : Fin 2) 1
      ((circleSlotFiberPairEquiv ts x)
        ((circleSlotFiberPairEquiv ts x).symm
          (Equiv.swap (0 : Fin 2) 1 (circleSlotFiberPairEquiv ts x a))))) = a
  rw [Equiv.apply_symm_apply, Equiv.swap_apply_self, Equiv.symm_apply_apply]

theorem circleSlotFiberSwap_ne {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (x : CircleNode ts)
    (a : CircleSlotFiber ts x) : circleSlotFiberSwap ts x a ≠ a := by
  intro hh
  have he := congrArg (circleSlotFiberPairEquiv ts x) hh
  change (circleSlotFiberPairEquiv ts x)
    ((circleSlotFiberPairEquiv ts x).symm
      (Equiv.swap (0 : Fin 2) 1 (circleSlotFiberPairEquiv ts x a))) =
        circleSlotFiberPairEquiv ts x a at he
  rw [Equiv.apply_symm_apply] at he
  exact coreCircle_finTwoSwap_ne _ he

theorem circleSlotFiberSwap_eq_of_ne {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (x : CircleNode ts)
    (a b : CircleSlotFiber ts x) (hab : a ≠ b) :
    circleSlotFiberSwap ts x a = b := by
  apply (circleSlotFiberPairEquiv ts x).injective
  change (circleSlotFiberPairEquiv ts x)
    ((circleSlotFiberPairEquiv ts x).symm
      (Equiv.swap (0 : Fin 2) 1 (circleSlotFiberPairEquiv ts x a))) = _
  rw [Equiv.apply_symm_apply]
  exact coreCircle_finTwoSwap_eq _ _
    (fun hh => hab ((circleSlotFiberPairEquiv ts x).injective hh))

/-- The physical circle involution on the original positive Fourier slots. -/
noncomputable def circleSlotSwap {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) :
    Equiv.Perm (FourierSlotOccurrence (Shapes ts)) :=
  (circleSlotTotalEquiv ts).symm.trans
    ((Equiv.sigmaCongrRight (fun x => circleSlotFiberSwap ts x)).trans (circleSlotTotalEquiv ts))

@[simp] theorem circleSlotSwap_tagged {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (x : CircleNode ts)
    (a : CircleSlotFiber ts x) :
    circleSlotSwap ts (circleSlotTotalEquiv ts ⟨x, a⟩) =
      circleSlotTotalEquiv ts ⟨x, circleSlotFiberSwap ts x a⟩ := by
  change circleSlotTotalEquiv ts
    ((Equiv.sigmaCongrRight (fun x => circleSlotFiberSwap ts x))
      ((circleSlotTotalEquiv ts).symm (circleSlotTotalEquiv ts ⟨x, a⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem circleSlotSwap_involutive {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) : Function.Involutive (circleSlotSwap ts) := by
  intro a
  obtain ⟨⟨x, a⟩, rfl⟩ := (circleSlotTotalEquiv ts).surjective a
  rw [circleSlotSwap_tagged, circleSlotSwap_tagged]
  exact congrArg (fun u => circleSlotTotalEquiv ts ⟨x, u⟩)
    (circleSlotFiberSwap_involutive ts x a)

theorem circleSlotSwap_ne {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (a : FourierSlotOccurrence (Shapes ts)) : circleSlotSwap ts a ≠ a := by
  obtain ⟨⟨x, a⟩, rfl⟩ := (circleSlotTotalEquiv ts).surjective a
  intro hh
  rw [circleSlotSwap_tagged] at hh
  have hpair := (circleSlotTotalEquiv ts).injective hh
  exact circleSlotFiberSwap_ne ts x a (eq_of_heq (Sigma.mk.inj hpair).2)

@[simp] theorem slotNode_circleSlotSwap {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (a : FourierSlotOccurrence (Shapes ts)) :
    slotNode ts (circleSlotSwap ts a) = slotNode ts a := by
  obtain ⟨⟨x, a⟩, rfl⟩ := (circleSlotTotalEquiv ts).surjective a
  rw [circleSlotSwap_tagged, slotNode_circleSlotTotalEquiv, slotNode_circleSlotTotalEquiv]

/-- The other original slot at the same physical circle is exactly its
circle swap. No choice of fiber numbering appears in this characterization. -/
theorem circleSlotSwap_eq_of_node_eq_of_ne {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (a b : FourierSlotOccurrence (Shapes ts))
    (hnode : slotNode ts a = slotNode ts b) (hab : a ≠ b) : circleSlotSwap ts a = b := by
  obtain ⟨⟨x, a⟩, rfl⟩ := (circleSlotTotalEquiv ts).surjective a
  obtain ⟨⟨y, b⟩, rfl⟩ := (circleSlotTotalEquiv ts).surjective b
  rw [slotNode_circleSlotTotalEquiv, slotNode_circleSlotTotalEquiv] at hnode
  subst y
  rw [circleSlotSwap_tagged]
  have hab' : a ≠ b := fun hh => hab (congrArg (fun z => circleSlotTotalEquiv ts ⟨x, z⟩) hh)
  exact congrArg (fun z => circleSlotTotalEquiv ts ⟨x, z⟩)
    (circleSlotFiberSwap_eq_of_ne ts x a b hab')

theorem mate_nodeClass {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (a : FourierSlotOccurrence (Shapes ts)) :
    nodeClass ts p (slotNode ts (W.mate a)) = nodeClass ts p (slotNode ts a) := by
  rw [nodeClass_slotNode, nodeClass_slotNode]
  exact W.mate_circle_class a

private theorem coreCircle_mate_not_two_first {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence (Shapes ts))
    (ha : FirstBlockStep p a.1.1) (hb : FirstBlockStep p (W.mate a).1.1) : False := by
  have hh := congrArg (firstAppearance p.square Sigma.fst) (W.mate_square_class a)
  change squareFirst p ⟨(W.mate a).1.1, (W.mate a).1.2.1⟩ =
    squareFirst p ⟨a.1.1, a.1.2.1⟩ at hh
  rw [ha.1, hb.1] at hh
  exact W.mate_block_ne a hh

private theorem coreCircle_mate_not_two_last {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence (Shapes ts))
    (ha : LastBlockStep p a.1.1) (hb : LastBlockStep p (W.mate a).1.1) : False := by
  have hh := congrArg (lastAppearance p.square Sigma.fst) (W.mate_square_class a)
  change squareLast p ⟨(W.mate a).1.1, (W.mate a).1.2.1⟩ =
    squareLast p ⟨a.1.1, a.1.2.1⟩ at hh
  rw [ha.1, hb.1] at hh
  exact W.mate_block_ne a hh

/-- A legal actual Wick mate cannot remain at an undeleted physical circle.
For trace nodes the obstruction is first/last square time, not a false claim
that the whole circle class has only two block appearances. -/
theorem mate_slotNode_ne_of_retained {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (a : FourierSlotOccurrence (Shapes ts)) (ha : ¬Deleted ts p (slotNode ts a)) :
    slotNode ts (W.mate a) ≠ slotNode ts a := by
  intro hh
  generalize hx : slotNode ts a = x at ha hh
  cases x with
  | inl b =>
      have hs := (occurrenceNode_internal_iff ts (slotCircle ts a) b).mp hx
      have hm := (occurrenceNode_internal_iff ts (slotCircle ts (W.mate a)) b).mp hh
      exact W.mate_block_ne a
        (congrArg (fun c : CircleOccurrence (Shapes ts) => c.1) (hm.trans hs.symm))
  | inr i =>
      have hblock (s : FourierSlotOccurrence (Shapes ts))
          (hs : slotNode ts s = .inr i) : s.1.1 = i ∨ s.1.1 = nextIndex i := by
        rcases (occurrenceNode_outgoing_iff ts (slotCircle ts s) i).mp hs with hs | hs
        · exact Or.inl (congrArg Sigma.fst hs)
        · exact Or.inr (congrArg Sigma.fst hs)
      rcases coreTraceGlueCuts_retained_tags p hNo i ha with hF | hR
      · apply coreCircle_mate_not_two_first ts W a
        · rcases hblock a hx with he | he
          · simpa only [he] using hF.1
          · simpa only [he] using hF.2
        · rcases hblock (W.mate a) hh with he | he
          · simpa only [he] using hF.1
          · simpa only [he] using hF.2
      · apply coreCircle_mate_not_two_last ts W a
        · rcases hblock a hx with he | he
          · simpa only [he] using hR.1
          · simpa only [he] using hR.2
        · rcases hblock (W.mate a) hh with he | he
          · simpa only [he] using hR.1
          · simpa only [he] using hR.2

/-- The two actual slots at a retained node travel together to the other
retained physical node of their circle class. This is an actual involution
identity, without a supplied component transport or decoder. -/
theorem mate_circleSlotSwap_commute_of_retained {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (a : FourierSlotOccurrence (Shapes ts))
    (ha : ¬Deleted ts p (slotNode ts a))
    (hm : ¬Deleted ts p (slotNode ts (W.mate a)))
    (hms : ¬Deleted ts p (slotNode ts (W.mate (circleSlotSwap ts a)))) :
    W.mate (circleSlotSwap ts a) = circleSlotSwap ts (W.mate a) := by
  classical
  let C := nodeClass ts p (slotNode ts a)
  let F := retainedFiber ts p C
  have haF : slotNode ts a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, rfl⟩
  have hmF : slotNode ts (W.mate a) ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, mate_nodeClass ts W a⟩
  have hmsF : slotNode ts (W.mate (circleSlotSwap ts a)) ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hms, ?_⟩
    rw [mate_nodeClass, slotNode_circleSlotSwap]
  have hne := mate_slotNode_ne_of_retained ts hNo W a ha
  have hneS : slotNode ts (W.mate (circleSlotSwap ts a)) ≠ slotNode ts a := by
    have hs : ¬Deleted ts p (slotNode ts (circleSlotSwap ts a)) := by
      simpa only [slotNode_circleSlotSwap] using ha
    simpa only [slotNode_circleSlotSwap] using
      mate_slotNode_ne_of_retained ts hNo W (circleSlotSwap ts a) hs
  have hnodes : slotNode ts (W.mate a) =
      slotNode ts (W.mate (circleSlotSwap ts a)) := by
    by_contra hn
    have hlarge : 2 < F.card := Finset.two_lt_card.mpr
      ⟨slotNode ts a, haF, slotNode ts (W.mate a), hmF,
        slotNode ts (W.mate (circleSlotSwap ts a)), hmsF, hne.symm, hneS.symm, hn⟩
    have hsmall := retainedFiber_card_le_two ts p hNo C
    change F.card ≤ 2 at hsmall
    omega
  have hslots : W.mate a ≠ W.mate (circleSlotSwap ts a) := by
    intro he
    exact circleSlotSwap_ne ts a ((W.mate.injective he).symm)
  exact (circleSlotSwap_eq_of_node_eq_of_ne ts _ _ hnodes hslots).symm

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `circle_stable_cut` -/

section

/-!
# An actual mate-stable enlargement of physical circle cuts

Record the mates of the two slots at each original cut circle. Add the
physical nodes of those recorded mates to the cut. The enlarged cut has
at most three times as many nodes, is already stable under the actual Wick
mate, and gives the three retained-node hypotheses needed for circle-swap
commutation. No iterative closure or supplied transport is assumed.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def originalCircleCutSlots {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts)) :
    Finset (FourierSlotOccurrence (Shapes ts)) :=
  Finset.univ.filter (fun a => slotNode ts a ∈ cuts ts p)

theorem mem_originalCircleCutSlots_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (a : FourierSlotOccurrence (Shapes ts)) :
    a ∈ originalCircleCutSlots ts p ↔ Deleted ts p (slotNode ts a) := by
  classical
  simp only [originalCircleCutSlots, cuts, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- The actual two-slot fibers bound the number of original cut slots. -/
theorem originalCircleCutSlots_card_le_twice_cuts {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts)) :
    (originalCircleCutSlots ts p).card ≤ 2 * (cuts ts p).card := by
  classical
  let f : originalCircleCutSlots ts p →
      Σ x : cuts ts p, CircleSlotFiber ts x.val := fun a => by
    let z := (circleSlotTotalEquiv ts).symm a.val
    have hz : circleSlotTotalEquiv ts z = a.val :=
      (circleSlotTotalEquiv ts).apply_symm_apply a.val
    have hn : slotNode ts a.val = z.1 := by
      rw [← hz, slotNode_circleSlotTotalEquiv]
    have hm : z.1 ∈ cuts ts p := by
      rw [← hn]
      exact (Finset.mem_filter.mp a.property).2
    exact ⟨⟨z.1, hm⟩, z.2⟩
  let recover : (Σ x : cuts ts p, CircleSlotFiber ts x.val) →
      FourierSlotOccurrence (Shapes ts) := fun z => circleSlotTotalEquiv ts ⟨z.1.val, z.2⟩
  have hrecover (a : originalCircleCutSlots ts p) : recover (f a) = a.val := by
    exact (circleSlotTotalEquiv ts).apply_symm_apply a.val
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have hh := congrArg recover hab
    rw [hrecover a, hrecover b] at hh
    exact hh
  have hc := Nat.card_le_card_of_injective f hf
  have hsum : Nat.card (Σ x : cuts ts p, CircleSlotFiber ts x.val) =
      2 * (cuts ts p).card := by
    rw [Nat.card_sigma]
    simp only [circleSlotFiber_card, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, smul_eq_mul, Nat.mul_comm]
  rw [hsum] at hc
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hc

/-- Enlarging by the actual recorded preimages of original cut-circle
slots. The Wick mate is involutive, so images and preimages agree. -/
noncomputable def expandedCircleCuts {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) : Finset (CircleNode ts) :=
  cuts ts p ∪ (originalCircleCutSlots ts p).image (fun a => slotNode ts (W.mate a))

theorem mem_expandedCircleCuts_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (x : CircleNode ts) :
    x ∈ expandedCircleCuts ts W ↔ Deleted ts p x ∨
      ∃ a : FourierSlotOccurrence (Shapes ts),
        Deleted ts p (slotNode ts a) ∧ slotNode ts (W.mate a) = x := by
  classical
  simp only [expandedCircleCuts, Finset.mem_union, cuts, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_image, mem_originalCircleCutSlots_iff]

theorem cuts_subset_expandedCircleCuts {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) : cuts ts p ⊆ expandedCircleCuts ts W :=
  Finset.subset_union_left

theorem expandedCircleCuts_card_le_three_cuts {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) :
    (expandedCircleCuts ts W).card ≤ 3 * (cuts ts p).card := by
  have hu := Finset.card_union_le (cuts ts p)
    ((originalCircleCutSlots ts p).image (fun a => slotNode ts (W.mate a)))
  have hi := Finset.card_image_le
    (s := originalCircleCutSlots ts p) (f := fun a => slotNode ts (W.mate a))
  have hs := originalCircleCutSlots_card_le_twice_cuts ts p
  change (expandedCircleCuts ts W).card ≤ _
  change (cuts ts p ∪ (originalCircleCutSlots ts p).image
    (fun a => slotNode ts (W.mate a))).card ≤ _
  omega

private theorem expanded_retained_original_and_mate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence (Shapes ts))
    (ha : slotNode ts a ∉ expandedCircleCuts ts W) :
    ¬Deleted ts p (slotNode ts a) ∧ ¬Deleted ts p (slotNode ts (W.mate a)) := by
  constructor
  · intro hD
    exact ha ((mem_expandedCircleCuts_iff ts W _).mpr (Or.inl hD))
  · intro hD
    apply ha
    apply (mem_expandedCircleCuts_iff ts W _).mpr
    refine Or.inr ⟨W.mate a, hD, ?_⟩
    rw [W.mate_involutive a]

/-- A single retained-source hypothesis in the explicit enlarged cut gives
all three original retained-node hypotheses of actual mate commutation. -/
theorem expanded_retained_original_hypotheses {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence (Shapes ts))
    (ha : slotNode ts a ∉ expandedCircleCuts ts W) :
    ¬Deleted ts p (slotNode ts a) ∧
      ¬Deleted ts p (slotNode ts (W.mate a)) ∧
      ¬Deleted ts p (slotNode ts (W.mate (circleSlotSwap ts a))) := by
  have hh := expanded_retained_original_and_mate ts W a ha
  have hs : slotNode ts (circleSlotSwap ts a) ∉ expandedCircleCuts ts W := by
    simpa only [slotNode_circleSlotSwap] using ha
  exact ⟨hh.1, hh.2, (expanded_retained_original_and_mate ts W _ hs).2⟩

theorem mate_circleSlotSwap_commute_of_expanded_retained {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (a : FourierSlotOccurrence (Shapes ts))
    (ha : slotNode ts a ∉ expandedCircleCuts ts W) :
    W.mate (circleSlotSwap ts a) = circleSlotSwap ts (W.mate a) := by
  obtain ⟨h1, h2, h3⟩ := expanded_retained_original_hypotheses ts W a ha
  exact mate_circleSlotSwap_commute_of_retained ts hNo W a h1 h2 h3

/-- The one enlargement is already closed: a retained source has a retained
mate, without a further round of physical-node deletion. -/
theorem expanded_retained_mate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (a : FourierSlotOccurrence (Shapes ts))
    (ha : slotNode ts a ∉ expandedCircleCuts ts W) :
    slotNode ts (W.mate a) ∉ expandedCircleCuts ts W := by
  obtain ⟨hSource, hMate⟩ := expanded_retained_original_and_mate ts W a ha
  intro hm
  rcases (mem_expandedCircleCuts_iff ts W _).mp hm with hD | ⟨b, hDb, hnode⟩
  · exact hMate hD
  · by_cases he : W.mate a = W.mate b
    · have hab : a = b := W.mate.injective he
      exact hSource (by simpa only [← hab] using hDb)
    · have hs : circleSlotSwap ts (W.mate a) = W.mate b :=
        circleSlotSwap_eq_of_node_eq_of_ne ts _ _ hnode.symm he
      have hc := mate_circleSlotSwap_commute_of_expanded_retained ts hNo W a ha
      have hab : circleSlotSwap ts a = b := W.mate.injective (hc.trans hs)
      have hDa : Deleted ts p (slotNode ts a) := by
        simpa only [← hab, slotNode_circleSlotSwap] using hDb
      exact hSource hDa

/-- Exact mate stability of the explicitly recorded enlarged circle cut. -/
theorem mate_mem_expandedCircleCuts_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (a : FourierSlotOccurrence (Shapes ts)) :
    slotNode ts (W.mate a) ∈ expandedCircleCuts ts W ↔
      slotNode ts a ∈ expandedCircleCuts ts W := by
  classical
  constructor
  · intro hm
    by_contra ha
    exact expanded_retained_mate ts hNo W a ha hm
  · intro ha
    by_contra hm
    have hh := expanded_retained_mate ts hNo W (W.mate a) hm
    rw [W.mate_involutive a] at hh
    exact hh ha

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `circle_mate` -/

section

/-!
# The actual global mate of a retained physical circle

The target is read from one original seed slot. Actual circle-swap
commutation makes the target node independent of that seed. On the explicit
expanded physical cut this is an involution and a genuine retained-circle
permutation. Its target block may differ between its incident square rows.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def circleSeed {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (x : CircleNode ts) :
    FourierSlotOccurrence (Shapes ts) :=
  circleSlotTotalEquiv ts ⟨x, (circleSlotFiberPairEquiv ts x).symm 0⟩

@[simp] theorem slotNode_circleSeed {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (x : CircleNode ts) :
    slotNode ts (circleSeed ts x) = x :=
  slotNode_circleSlotTotalEquiv ts x _

noncomputable def circleMate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (x : CircleNode ts) : CircleNode ts :=
  slotNode ts (W.mate (circleSeed ts x))

theorem circleMate_class {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (x : CircleNode ts) :
    nodeClass ts p (circleMate ts W x) = nodeClass ts p x := by
  exact (mate_nodeClass ts W (circleSeed ts x)).trans
    (congrArg (nodeClass ts p) (slotNode_circleSeed ts x))

theorem circleMate_mem_expanded_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) (x : CircleNode ts) :
    circleMate ts W x ∈ expandedCircleCuts ts W ↔ x ∈ expandedCircleCuts ts W := by
  simpa only [circleMate, slotNode_circleSeed] using
    mate_mem_expandedCircleCuts_iff ts hNo W (circleSeed ts x)

/-- All slots at an actually retained physical circle have the same target
physical node. No circle transport is supplied by the caller. -/
theorem mate_slotNode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (a : FourierSlotOccurrence (Shapes ts))
    (ha : slotNode ts a ∉ expandedCircleCuts ts W) :
    slotNode ts (W.mate a) = circleMate ts W (slotNode ts a) := by
  classical
  let b := circleSeed ts (slotNode ts a)
  have hb : slotNode ts b = slotNode ts a := slotNode_circleSeed ts _
  have hbret : slotNode ts b ∉ expandedCircleCuts ts W := by simpa only [hb] using ha
  by_cases hab : b = a
  · change slotNode ts (W.mate a) = slotNode ts (W.mate b)
    rw [hab]
  · have hs : circleSlotSwap ts b = a :=
      circleSlotSwap_eq_of_node_eq_of_ne ts b a hb hab
    have hc := mate_circleSlotSwap_commute_of_expanded_retained ts hNo W b hbret
    have hn := congrArg (slotNode ts) hc
    rw [hs, slotNode_circleSlotSwap] at hn
    exact hn

theorem circleMate_involutive_of_retained {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) (x : CircleNode ts)
    (hx : x ∉ expandedCircleCuts ts W) : circleMate ts W (circleMate ts W x) = x := by
  have hm : slotNode ts (W.mate (circleSeed ts x)) ∉ expandedCircleCuts ts W :=
    (circleMate_mem_expanded_iff ts hNo W x).not.mpr hx
  have he := mate_slotNode ts hNo W (W.mate (circleSeed ts x)) hm
  rw [W.mate_involutive, slotNode_circleSeed] at he
  exact he.symm

theorem circleMate_ne_of_retained {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) (x : CircleNode ts)
    (hx : x ∉ expandedCircleCuts ts W) : circleMate ts W x ≠ x := by
  have hret : slotNode ts (circleSeed ts x) ∉ expandedCircleCuts ts W := by
    simpa only [slotNode_circleSeed] using hx
  have hsource := (expanded_retained_original_hypotheses ts W _ hret).1
  have he := mate_slotNode_ne_of_retained ts hNo W (circleSeed ts x) hsource
  simpa only [circleMate, slotNode_circleSeed] using he

abbrev RetainedCircle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) :=
  {x : CircleNode ts // x ∉ expandedCircleCuts ts W}

noncomputable def retainedCircleMate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) : Equiv.Perm (RetainedCircle ts W) where
  toFun x := ⟨circleMate ts W x.val, (circleMate_mem_expanded_iff ts hNo W x.val).not.mpr x.property⟩
  invFun x := ⟨circleMate ts W x.val, (circleMate_mem_expanded_iff ts hNo W x.val).not.mpr x.property⟩
  left_inv x := Subtype.ext (circleMate_involutive_of_retained ts hNo W x.val x.property)
  right_inv x := Subtype.ext (circleMate_involutive_of_retained ts hNo W x.val x.property)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
