import graph.core.square
import graph.component.transport_code
import graph.core.physical
import graph.component.exploration
import graph.core.circle

/-!
# Vertex mate

This module collects the following parts, each in its own section:

- `rooted_star_data`: Actual full Wick stars in fixed source-only row coordinates
- `mate_star_inverse`: The opposite actual row star is its inverse
- `row_exploration`: Source-only exploration of globally glued physical components
- `vertex_mate`: Actual retained physical vertex involution and edge transport
-/

/-! ## `rooted_star_data` -/

section

/-!
# Actual full Wick stars in fixed source-only row coordinates

The coordinate system is fixed on each original physical row. The actual
regular-row Wick equivalence gives a full four-slot permutation, including
repeated-Hermite slot choices. A rooted six-valued code records that single
joint permutation once its entering original target slot is known.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev GlobalRowCoordinates {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :=
  ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b ≃ FourSlot.Slot

def originalSlotCoordinate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (a : FourierSlotOccurrence (Shapes ts)) : FourSlot.Slot :=
  coord (slotSquare ts a) ⟨a.1.2.2, a.2⟩

@[simp] theorem originalSlotCoordinate_rowFiberSlot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (b : SquareOccurrence (Shapes ts)) (a : RowFiber ts b) :
    originalSlotCoordinate ts coord (rowFiberSlot ts b a) = coord b a := by
  rcases b with ⟨i,b⟩
  rfl

noncomputable def normalizedMateStar {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) :
    Equiv.Perm FourSlot.Slot :=
  (coord b).symm.trans ((mateRowEquiv ts W b hb).trans (coord (squareMate ts W b)))

theorem normalizedMateStar_actual_slot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) (a : RowFiber ts b) :
    W.mate (rowFiberSlot ts b a) =
      rowFiberSlot ts (squareMate ts W b)
        ((coord (squareMate ts W b)).symm (normalizedMateStar ts coord W b hb (coord b a))) := by
  simp only [normalizedMateStar, Equiv.trans_apply, Equiv.symm_apply_apply,
    ]
  exact mateRowEquiv_actual_slot ts W b hb a

theorem originalSlotCoordinate_actual_mate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) (a : RowFiber ts b) :
    originalSlotCoordinate ts coord (W.mate (rowFiberSlot ts b a)) =
      normalizedMateStar ts coord W b hb (coord b a) := by
  rw [mateRowEquiv_actual_slot ts W b hb, originalSlotCoordinate_rowFiberSlot]
  simp only [normalizedMateStar, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Equality of the actual target row and joint full-star permutation
determines every actual original-slot mate in this row. -/
theorem row_mates_eq_of_square_star_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    {p q : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (V : OverlapWickWitness q) (b : SquareOccurrence (Shapes ts))
    (hb : RegularSquare ts p b) (hb' : RegularSquare ts q b)
    (hsq : squareMate ts W b = squareMate ts V b)
    (hstar : normalizedMateStar ts coord W b hb = normalizedMateStar ts coord V b hb') :
    ∀ a : RowFiber ts b, W.mate (rowFiberSlot ts b a) = V.mate (rowFiberSlot ts b a) := by
  intro a
  rw [normalizedMateStar_actual_slot ts coord W b hb,
    normalizedMateStar_actual_slot ts coord V b hb']
  rw [hsq, hstar]

/-- One incoming actual target slot and one rooted code determine the full
actual star. Neither an entering image nor Wick bits are counted twice. -/
theorem row_mates_eq_of_enter_and_rootedCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    {p q : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (V : OverlapWickWitness q) (b : SquareOccurrence (Shapes ts))
    (hb : RegularSquare ts p b) (hb' : RegularSquare ts q b) (enter : RowFiber ts b)
    (he : W.mate (rowFiberSlot ts b enter) = V.mate (rowFiberSlot ts b enter))
    (hc : FourSlot.rootedCode (coord b enter) (normalizedMateStar ts coord W b hb) =
      FourSlot.rootedCode (coord b enter) (normalizedMateStar ts coord V b hb')) :
    ∀ a : RowFiber ts b, W.mate (rowFiberSlot ts b a) = V.mate (rowFiberSlot ts b a) := by
  have hsq := congrArg (slotSquare ts) he
  rw [mateRowEquiv_actual_slot ts W b hb,
    mateRowEquiv_actual_slot ts V b hb', slotSquare_rowFiberSlot,
    slotSquare_rowFiberSlot] at hsq
  have henter := congrArg (originalSlotCoordinate ts coord) he
  rw [originalSlotCoordinate_actual_mate ts coord W b hb,
    originalSlotCoordinate_actual_mate ts coord V b hb'] at henter
  have hstar := FourSlot.rootedCode_determines (coord b enter)
    (normalizedMateStar ts coord W b hb) (normalizedMateStar ts coord V b hb') henter hc
  exact row_mates_eq_of_square_star_eq ts coord W V b hb hb' hsq hstar

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `mate_star_inverse` -/

section

/-!
# The opposite actual row star is its inverse

In any fixed original-row coordinates, actual Wick involutivity determines
the entire partner-row star from the first star. It requires no independent
opposite-row local code or Wick choice.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem normalizedMateStar_at_squareMate_eq_symm {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) :
    normalizedMateStar ts coord W (squareMate ts W b)
        ((squareMate_regular_iff ts W b).mpr hb) =
      (normalizedMateStar ts coord W b hb).symm := by
  have hbm := (squareMate_regular_iff ts W b).mpr hb
  have hcomp (x : FourSlot.Slot) :
      normalizedMateStar ts coord W (squareMate ts W b) hbm
        (normalizedMateStar ts coord W b hb x) = x := by
    have hh := congrArg (originalSlotCoordinate ts coord)
      (W.mate_involutive (rowFiberSlot ts b ((coord b).symm x)))
    rw [mateRowEquiv_actual_slot ts W b hb] at hh
    rw [originalSlotCoordinate_actual_mate ts coord W (squareMate ts W b) hbm,
      originalSlotCoordinate_rowFiberSlot] at hh
    simpa only [normalizedMateStar, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply] using hh
  apply Equiv.ext
  intro x
  simpa only [Equiv.apply_symm_apply] using
    hcomp ((normalizedMateStar ts coord W b hb).symm x)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `row_exploration` -/

section

/-!
# Source-only exploration of globally glued physical components

Project actual retained bipartite paths onto square rows and choose shortest
source ranks. Every nonroot row has an entering original slot sharing one
retained physical circle with a lower-rank row. All choices depend only on
the original graph list, physical cut, and source root, never on Wick mates.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

def InPhysicalComponent {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (root : TraceCut.Retained D) (v : Vertex ts) : Prop :=
  ∃ hv : v ∉ D, Relation.ReflTransGen (TraceCut.retainedStep (Adjacent ts) D) root ⟨v,hv⟩

abbrev ComponentRow {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (root : TraceCut.Retained D) :=
  {b : SquareOccurrence (Shapes ts) // InPhysicalComponent ts D root (.inl b)}

def componentRowStep {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (root : TraceCut.Retained D)
    (a b : ComponentRow ts D root) : Prop :=
  a ≠ b ∧ ∃ x : CircleNode ts, (.inr x : Vertex ts) ∉ D ∧
    Adjacent ts (.inl a.val) (.inr x) ∧ Adjacent ts (.inl b.val) (.inr x)

theorem componentRow_connected {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (b0 : SquareOccurrence (Shapes ts))
    (hb0 : (.inl b0 : Vertex ts) ∉ D) :
    let root : TraceCut.Retained D := ⟨.inl b0,hb0⟩
    let a0 : ComponentRow ts D root := ⟨b0,hb0,.refl⟩
    ∀ b : ComponentRow ts D root,
      Relation.ReflTransGen (componentRowStep ts D root) a0 b := by
  let root : TraceCut.Retained D := ⟨.inl b0,hb0⟩
  let a0 : ComponentRow ts D root := ⟨b0,hb0,.refl⟩
  have hproject {x : TraceCut.Retained D}
      (hpath : Relation.ReflTransGen (TraceCut.retainedStep (Adjacent ts) D) root x) :
      match x.val with
      | .inl b => ∃ hb : InPhysicalComponent ts D root (.inl b),
          Relation.ReflTransGen (componentRowStep ts D root) a0 ⟨b,hb⟩
      | .inr c => ∃ b : ComponentRow ts D root,
          Relation.ReflTransGen (componentRowStep ts D root) a0 b ∧
            Adjacent ts (.inl b.val) (.inr c) := by
    induction hpath with
    | refl => exact ⟨a0.property,.refl⟩
    | @tail z w hprev hzw ih =>
      rcases z with ⟨z,hz⟩
      rcases w with ⟨w,hw⟩
      cases z with
      | inl b =>
        cases w with
        | inl b' => exact False.elim hzw
        | inr c =>
          obtain ⟨hb,hreach⟩ := ih
          exact ⟨⟨b,hb⟩,hreach,hzw⟩
      | inr c =>
        cases w with
        | inl b' =>
          obtain ⟨b,hreach,hbc⟩ := ih
          have hb' : InPhysicalComponent ts D root (.inl b') := ⟨hw,hprev.tail hzw⟩
          refine ⟨hb',?_⟩
          by_cases heq : b.val = b'
          · have hs : b = (⟨b',hb'⟩ : ComponentRow ts D root) := Subtype.ext heq
            exact hs ▸ hreach
          · exact hreach.tail ⟨fun h => heq (congrArg Subtype.val h),c,hz,hbc,hzw⟩
        | inr c' => exact False.elim hzw
  change ∀ b : ComponentRow ts D root,
    Relation.ReflTransGen (componentRowStep ts D root) a0 b
  intro b
  obtain ⟨hb,hpath⟩ := b.property
  obtain ⟨_,hreach⟩ := hproject hpath
  exact hreach

/-- The actual whole physical component has a source-fixed slot exploration.
No caller-supplied ranks, target images, or decoder compatibility are needed. -/
theorem physical_component_source_exploration {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b0 : SquareOccurrence (Shapes ts)) (hb0 : (.inl b0 : Vertex ts) ∉ D) :
    let root : TraceCut.Retained D := ⟨.inl b0,hb0⟩
    let a0 : ComponentRow ts D root := ⟨b0,hb0,.refl⟩
    ∃ (enter : ∀ a : ComponentRow ts D root, RowFiber ts a.val)
      (rank : ComponentRow ts D root → ℕ), rank a0 = 0 ∧
      ∀ a, a ≠ a0 → ∃ p, rank p < rank a ∧ p.val ≠ a.val ∧
        ∃ s : RowFiber ts p.val,
          slotNode ts (rowFiberSlot ts p.val s) = slotNode ts (rowFiberSlot ts a.val (enter a)) ∧
          (.inr (slotNode ts (rowFiberSlot ts a.val (enter a))) : Vertex ts) ∉ D := by
  classical
  let root : TraceCut.Retained D := ⟨.inl b0,hb0⟩
  let a0 : ComponentRow ts D root := ⟨b0,hb0,.refl⟩
  obtain ⟨rank,hrank,hparent⟩ := TraceTransport.exists_source_rank
    (componentRowStep ts D root) a0 (componentRow_connected ts D b0 hb0)
  have hex (a : ComponentRow ts D root) (ha : a ≠ a0) :
      ∃ p : ComponentRow ts D root, rank p < rank a ∧ p.val ≠ a.val ∧
        ∃ (s : RowFiber ts p.val) (e : RowFiber ts a.val),
          slotNode ts (rowFiberSlot ts p.val s) = slotNode ts (rowFiberSlot ts a.val e) ∧
          (.inr (slotNode ts (rowFiberSlot ts a.val e)) : Vertex ts) ∉ D := by
    obtain ⟨p,hp,hne,x,hx,hpc,hac⟩ := hparent a ha
    obtain ⟨cp,hcp,hpn⟩ := hpc
    obtain ⟨ca,hca,han⟩ := hac
    let s : RowFiber ts p.val := ⟨cp,⟨0,Nat.pos_of_ne_zero hcp⟩⟩
    let e : RowFiber ts a.val := ⟨ca,⟨0,Nat.pos_of_ne_zero hca⟩⟩
    refine ⟨p,hp,fun h => hne (Subtype.ext h),s,e,hpn.trans han.symm,?_⟩
    change (.inr (occurrenceNode ts ⟨a.val.1,ca⟩) : Vertex ts) ∉ D
    rw [han]
    exact hx
  let parent (a : ComponentRow ts D root) (ha : a ≠ a0) := (hex a ha).choose
  let enter (a : ComponentRow ts D root) : RowFiber ts a.val :=
    if ha : a = a0 then (rowFiberNumbering ts a.val).symm 0
    else (hex a ha).choose_spec.2.2.choose_spec.choose
  refine ⟨enter,rank,hrank,?_⟩
  intro a ha
  refine ⟨parent a ha,(hex a ha).choose_spec.1,(hex a ha).choose_spec.2.1,
    (hex a ha).choose_spec.2.2.choose,?_⟩
  dsimp only [enter]
  rw [dite_eq_right ha]
  exact (hex a ha).choose_spec.2.2.choose_spec.choose_spec

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `vertex_mate` -/

section

/-!
# Actual retained physical vertex involution and edge transport

Delete exceptional square occurrences and the explicit mate-stable expanded
circle cut. Actual Wick slots determine both vertex maps. The resulting
retained vertex permutation is involutive and transports every actual
positive physical incidence, even when partner blocks change along a path.
No component transport, decoder, or local pair-preservation is assumed.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

def MateVertexDeleted {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) : Vertex ts → Prop
  | .inl b => ¬RegularSquare ts p b
  | .inr x => x ∈ expandedCircleCuts ts W

noncomputable def mateVertexCuts {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) : Finset (Vertex ts) :=
  Finset.univ.filter (MateVertexDeleted ts W)

@[simp] theorem square_not_mem_mateVertexCuts_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts)) :
    (.inl b : Vertex ts) ∉ mateVertexCuts ts W ↔ RegularSquare ts p b := by
  classical
  simp only [mateVertexCuts, Finset.mem_filter, Finset.mem_univ,
    true_and, MateVertexDeleted, not_not]

@[simp] theorem circle_not_mem_mateVertexCuts_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (x : CircleNode ts) :
    (.inr x : Vertex ts) ∉ mateVertexCuts ts W ↔ x ∉ expandedCircleCuts ts W := by
  classical
  simp only [mateVertexCuts, Finset.mem_filter, Finset.mem_univ,
    true_and, MateVertexDeleted]

/-- Both components are constructed from actual original Wick mates. -/
noncomputable def mateVertex {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) : Vertex ts → Vertex ts
  | .inl b => .inl (squareMate ts W b)
  | .inr x => .inr (circleMate ts W x)

theorem mateVertex_retained {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) (v : Vertex ts)
    (hv : v ∉ mateVertexCuts ts W) : mateVertex ts W v ∉ mateVertexCuts ts W := by
  cases v with
  | inl b =>
      apply (square_not_mem_mateVertexCuts_iff ts W _).mpr
      exact (squareMate_regular_iff ts W b).mpr
        ((square_not_mem_mateVertexCuts_iff ts W b).mp hv)
  | inr x =>
      apply (circle_not_mem_mateVertexCuts_iff ts W _).mpr
      exact (circleMate_mem_expanded_iff ts hNo W x).not.mpr
        ((circle_not_mem_mateVertexCuts_iff ts W x).mp hv)

theorem mateVertex_involutive_of_retained {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) (v : Vertex ts)
    (hv : v ∉ mateVertexCuts ts W) : mateVertex ts W (mateVertex ts W v) = v := by
  cases v with
  | inl b =>
      exact congrArg Sum.inl (squareMate_involutive_of_regular ts W b
        ((square_not_mem_mateVertexCuts_iff ts W b).mp hv))
  | inr x =>
      exact congrArg Sum.inr (circleMate_involutive_of_retained ts hNo W x
        ((circle_not_mem_mateVertexCuts_iff ts W x).mp hv))

noncomputable def retainedVertexMate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    Equiv.Perm (TraceCut.Retained (mateVertexCuts ts W)) where
  toFun v := ⟨mateVertex ts W v.val, mateVertex_retained ts hNo W v.val v.property⟩
  invFun v := ⟨mateVertex ts W v.val, mateVertex_retained ts hNo W v.val v.property⟩
  left_inv v := Subtype.ext (mateVertex_involutive_of_retained ts hNo W v.val v.property)
  right_inv v := Subtype.ext (mateVertex_involutive_of_retained ts hNo W v.val v.property)

@[simp] theorem retainedVertexMate_val {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (v : TraceCut.Retained (mateVertexCuts ts W)) :
    (retainedVertexMate ts hNo W v).val = mateVertex ts W v.val := rfl

theorem slot_endpoints_adjacent {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (a : FourierSlotOccurrence (Shapes ts)) :
    Adjacent ts (.inl (slotSquare ts a)) (.inr (slotNode ts a)) := by
  refine ⟨a.1.2.2, ?_, rfl⟩
  exact Nat.ne_of_gt (Fin.pos a.2)

private theorem mate_adjacent_square_circle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (x : CircleNode ts)
    (hb : (.inl b : Vertex ts) ∉ mateVertexCuts ts W)
    (hx : (.inr x : Vertex ts) ∉ mateVertexCuts ts W)
    (hbx : Adjacent ts (.inl b) (.inr x)) :
    Adjacent ts (.inl (squareMate ts W b)) (.inr (circleMate ts W x)) := by
  obtain ⟨c, hc, hnode⟩ := hbx
  let a : FourierSlotOccurrence (Shapes ts) :=
    ⟨⟨b.1, b.2, c⟩, ⟨0, Nat.pos_of_ne_zero hc⟩⟩
  have hs : slotSquare ts a = b := by rcases b with ⟨i,b⟩; rfl
  have hn : slotNode ts a = x := hnode
  have hreg : RegularSquare ts p (slotSquare ts a) := by
    rw [hs]
    exact (square_not_mem_mateVertexCuts_iff ts W b).mp hb
  have hret : slotNode ts a ∉ expandedCircleCuts ts W := by
    rw [hn]
    exact (circle_not_mem_mateVertexCuts_iff ts W x).mp hx
  have hms := mate_slotSquare ts W a hreg
  have hmn := mate_slotNode ts hNo W a hret
  rw [hs] at hms
  rw [hn] at hmn
  have he := slot_endpoints_adjacent ts (W.mate a)
  rw [hms, hmn] at he
  exact he

/-- The actual global vertex mate transports every retained physical edge.
This includes the prescribed trace glue between distinct original blocks. -/
theorem mateVertex_adjacent {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) (v w : Vertex ts)
    (hv : v ∉ mateVertexCuts ts W) (hw : w ∉ mateVertexCuts ts W)
    (hvw : Adjacent ts v w) : Adjacent ts (mateVertex ts W v) (mateVertex ts W w) := by
  cases v with
  | inl b =>
      cases w with
      | inl a => exact False.elim hvw
      | inr x => exact mate_adjacent_square_circle ts hNo W b x hv hw hvw
  | inr x =>
      cases w with
      | inl b => exact mate_adjacent_square_circle ts hNo W b x hw hv hvw
      | inr y => exact False.elim hvw

theorem retainedVertexMate_adjacent_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (v w : TraceCut.Retained (mateVertexCuts ts W)) :
    Adjacent ts (retainedVertexMate ts hNo W v).val (retainedVertexMate ts hNo W w).val ↔
      Adjacent ts v.val w.val := by
  constructor
  · intro he
    have hh := mateVertex_adjacent ts hNo W _ _
      (retainedVertexMate ts hNo W v).property (retainedVertexMate ts hNo W w).property he
    change Adjacent ts (mateVertex ts W (mateVertex ts W v.val))
      (mateVertex ts W (mateVertex ts W w.val)) at hh
    rw [mateVertex_involutive_of_retained ts hNo W v.val v.property,
      mateVertex_involutive_of_retained ts hNo W w.val w.property] at hh
    exact hh
  · exact mateVertex_adjacent ts hNo W v.val w.val v.property w.property

/-- Complete retained physical paths travel under the actual vertex mate;
the target path is permitted to pass through different original blocks. -/
theorem retainedVertexMate_path {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (v w : TraceCut.Retained (mateVertexCuts ts W))
    (hpath : Relation.ReflTransGen (TraceCut.retainedStep (Adjacent ts) (mateVertexCuts ts W)) v w) :
    Relation.ReflTransGen (TraceCut.retainedStep (Adjacent ts) (mateVertexCuts ts W))
      (retainedVertexMate ts hNo W v) (retainedVertexMate ts hNo W w) := by
  induction hpath with
  | refl => exact .refl
  | tail hprev hstep ih =>
      exact ih.tail ((retainedVertexMate_adjacent_iff ts hNo W _ _).mpr hstep)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
