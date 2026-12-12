import graph.core.vertex_mate
import graph.core.physical
import graph.positive.deficit
import graph.core.circle_anchors
import graph.core.exceptional_encoding
import graph.cut.partition
import graph.core.square

/-!
# Mate owner partition

This module collects the following parts, each in its own section:

- `deficit_components`: Deficit-only starting-point budget for the actual global mate graph
- `compact_reconstruction`: Actual overlap and Wick recovery from compact cut metadata
- `owner_local_cut`: Actual uncut owner routes for the global mate-vertex cut
- `mate_owner_partition`: Actual joint star partition preservation in the physical trace core
-/

/-! ## `deficit_components` -/

section

/-!
# Deficit-only starting-point budget for the actual global mate graph

The square cut is precisely the actual exceptional occurrence set. Its
physical circle cut is the explicitly recorded, mate-stable enlargement.
Degree-four rows and degree-two physical circles turn these genuine cuts
into a global component budget, independent of the trace arity. The bound
is applied to the actual ordered greedy core, retaining its original deficit.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem mateVertexCuts_toLeft {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) :
    (mateVertexCuts ts W).toLeft = exceptionalSquareOccurrences p := by
  classical
  ext b
  simp only [Finset.mem_toLeft, mateVertexCuts, Finset.mem_filter,
    Finset.mem_univ, true_and, MateVertexDeleted, RegularSquare,
    exceptionalSquareOccurrences, exceptionalOccurrences, exceptionalSquares, not_not]

theorem mateVertexCuts_toRight {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) :
    (mateVertexCuts ts W).toRight = expandedCircleCuts ts W := by
  classical
  ext x
  simp only [Finset.mem_toRight, mateVertexCuts, Finset.mem_filter,
    Finset.mem_univ, true_and, MateVertexDeleted]

/-- The numerical component bound charges exceptional row occurrences and
only the original circle cut; recorded mate slots cost a factor of three. -/
theorem mate_cut_component_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hk : 0 < k)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) :
    Nat.card (TraceCut.Component (Adjacent ts) (adjacent_symm ts) (mateVertexCuts ts W)) ≤
      1 + 4 * (exceptionalSquareOccurrences p).card + 6 * (cuts ts p).card := by
  have hc := cut_component_card_le_mixed ts hk (mateVertexCuts ts W)
  rw [mateVertexCuts_toLeft, mateVertexCuts_toRight] at hc
  have he := expandedCircleCuts_card_le_three_cuts ts W
  omega

/-- A nonempty nonzero input gives an actual nonempty greedy core. Its
global mate graph needs at most `84δ+13` component seeds. -/
theorem greedy_core_mate_component_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0) (hk : 0 < k)
    (W : OverlapWickWitness (greedyActualPeakCore d k ts p h).pattern) :
    (Nat.card (TraceCut.Component
      (Adjacent (fun i => ts ((greedyActualPeakCore d k ts p h).keep i)))
      (adjacent_symm (fun i => ts ((greedyActualPeakCore d k ts p h).keep i)))
      (mateVertexCuts (fun i => ts ((greedyActualPeakCore d k ts p h).keep i)) W)) : ℤ) ≤
        84 * dimensionDeficit ts p + 13 := by
  let r := greedyActualPeakCore d k ts p h
  have hr : 0 < r.arity := greedyActualPeakCore_arity_pos d k ts p h hk
  have hc := mate_cut_component_card_le (fun i => ts (r.keep i)) hr W
  have hcInt : (Nat.card (TraceCut.Component (Adjacent (fun i => ts (r.keep i)))
      (adjacent_symm (fun i => ts (r.keep i)))
      (mateVertexCuts (fun i => ts (r.keep i)) W)) : ℤ) ≤
      1 + 4 * ((exceptionalSquareOccurrences r.pattern).card : ℤ) +
        6 * ((cuts (fun i => ts (r.keep i)) r.pattern).card : ℤ) := by
    exact_mod_cast hc
  have hs := exceptionalSquareOccurrences_card_le_six_deficit
    (fun i => ts (r.keep i)) d r.pattern r.moment_ne_zero
  rw [r.deficit_eq] at hs
  have hcut := greedy_core_cuts_card_le_ten_deficit_add_two ts d p h
  change ((cuts (fun i => ts (r.keep i)) r.pattern).card : ℤ) ≤ _ at hcut
  change (Nat.card (TraceCut.Component (Adjacent (fun i => ts (r.keep i)))
    (adjacent_symm (fun i => ts (r.keep i)))
    (mateVertexCuts (fun i => ts (r.keep i)) W)) : ℤ) ≤ _
  omega

/-- For the positive-deficit reconstruction branch, all actual global
component seeds cost a fixed multiple of the original deficit. -/
theorem greedy_core_mate_component_card_le_ninety_seven_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0) (hk : 0 < k)
    (hδ : 0 < dimensionDeficit ts p)
    (W : OverlapWickWitness (greedyActualPeakCore d k ts p h).pattern) :
    (Nat.card (TraceCut.Component
      (Adjacent (fun i => ts ((greedyActualPeakCore d k ts p h).keep i)))
      (adjacent_symm (fun i => ts ((greedyActualPeakCore d k ts p h).keep i)))
      (mateVertexCuts (fun i => ts ((greedyActualPeakCore d k ts p h).keep i)) W)) : ℤ) ≤
        97 * dimensionDeficit ts p := by
  have hc := greedy_core_mate_component_card_le ts d p h hk W
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `compact_reconstruction` -/

section

/-!
# Actual overlap and Wick recovery from compact cut metadata

The exceptional square matching and partition anchors, circle-cut anchors,
and decoded regular-row maps recover the complete actual pattern and Wick
witness. All circle class relations are reconstructed internally, including
attachments from cut classes to retained mate orbits. The shared physical
vertex cut is recovered from the same literal metadata.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Literal exceptional square support and literal circle-cut support
recover the entire physical cut used by the component decoder. -/
theorem mateVertexCuts_eq_of_compact_records {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hs : exceptionalMateRecord ts W = exceptionalMateRecord ts V)
    (hc : circleAnchorRecord ts W = circleAnchorRecord ts V) :
    mateVertexCuts ts W = mateVertexCuts ts V := by
  have hE : exceptionalSquareOccurrences p = exceptionalSquareOccurrences q :=
    congrArg Sigma.fst hs
  have hC := circleAnchorRecord_cut_eq ts W V hc
  calc
    _ = (mateVertexCuts ts W).toLeft.disjSum (mateVertexCuts ts W).toRight :=
      (Finset.toLeft_disjSum_toRight (u := mateVertexCuts ts W)).symm
    _ = (mateVertexCuts ts V).toLeft.disjSum (mateVertexCuts ts V).toRight := by
      rw [mateVertexCuts_toLeft, mateVertexCuts_toRight,
        mateVertexCuts_toLeft, mateVertexCuts_toRight, hE, hC]
    _ = _ := Finset.toLeft_disjSum_toRight (u := mateVertexCuts ts V)

/-- No circle-setoid equality is supplied: it follows from the actual
retained mates and the finite preferred-anchor record. -/
theorem patternWick_eq_of_compact_records_and_regular_rows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (hp : NoAdjacentFR p) (hq : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hslot : exceptionalMateRecord ts W = exceptionalMateRecord ts V)
    (hsquare : exceptionalSquareAnchorRecord ts p = exceptionalSquareAnchorRecord ts q)
    (hcircle : circleAnchorRecord ts W = circleAnchorRecord ts V)
    (hregular : ∀ b, RegularSquare ts p b → ∀ a : RowFiber ts b,
      W.mate (rowFiberSlot ts b a) = V.mate (rowFiberSlot ts b a)) :
    (⟨p, W⟩ : PatternWickWitness (Shapes ts)) = ⟨q, V⟩ := by
  have hm := mate_eq_of_exceptionalRecord_and_regular_rows ts W V hslot hregular
  have hc : p.circle = q.circle := by
    apply circle_setoid_eq_of_mates_and_anchor_record ts hp hq W V hcircle
    intro x _
    exact congrArg (slotNode ts) (Equiv.congr_fun hm (circleSeed ts x))
  exact patternWick_eq_of_exceptionalRecords_and_regular_rows ts W V
    hslot hsquare hregular hc

/-- The existing earlier-occurrence mate compression is also sufficient
with these compact records. Later mates follow by actual involutivity. -/
theorem patternWick_eq_of_compact_records_and_earlier {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (hp : NoAdjacentFR p) (hq : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hslot : exceptionalMateRecord ts W = exceptionalMateRecord ts V)
    (hsquare : exceptionalSquareAnchorRecord ts p = exceptionalSquareAnchorRecord ts q)
    (hcircle : circleAnchorRecord ts W = circleAnchorRecord ts V)
    (hearlier : ∀ a : FourierSlotOccurrence (Shapes ts),
      slotSquare ts a ∈ earlierRegularSquareOccurrences p → W.mate a = V.mate a) :
    (⟨p, W⟩ : PatternWickWitness (Shapes ts)) = ⟨q, V⟩ := by
  have hm := mate_eq_of_exceptionalRecord_and_earlier ts W V hslot hearlier
  apply patternWick_eq_of_compact_records_and_regular_rows ts hp hq W V
    hslot hsquare hcircle
  intro b _ a
  exact Equiv.congr_fun hm (rowFiberSlot ts b a)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `owner_local_cut` -/

section

/-!
# Actual uncut owner routes for the global mate-vertex cut

Pulling the actual physical vertex cut back into a source block gives a
concrete local cut. An owner root untouched by its Fourier cut has a retained
own-pair route avoiding that row. Expansion from derivations transports this
proved property of SquareTree; it introduces no fragment-map premise.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

def LocalCutAvoidStep (τ : BipartiteShape) (D : Finset τ.Vertex)
    (a : Fin τ.squares) (x y : τ.Vertex) : Prop :=
  τ.AvoidStep (.inl a) x y ∧ x ∉ D ∧ y ∉ D

/-- The explicit retained route property needed to recognize an own pair. -/
def OwnPairRoutes (τ : BipartiteShape) (D : Finset τ.Vertex) (a : Fin τ.squares) : Prop :=
  ∀ s q : τ.RowSlot a,
    ¬τ.ExteriorVertex a (.inr s.1) → ¬τ.ExteriorVertex a (.inr q.1) →
      (.inr s.1 : τ.Vertex) ∉ D ∧ (.inr q.1 : τ.Vertex) ∉ D ∧
        Relation.ReflTransGen (LocalCutAvoidStep τ D a) (.inr s.1) (.inr q.1)

private theorem squareTree_owned_route_retained (t : SquareTree)
    (D : Finset t.encode.toShape.Vertex) (a : Fin t.encode.toShape.squares)
    (hclean : a ∉ t.cutOwnerRoots (t.cutSlots D)) {x y : t.encode.toShape.Vertex}
    (hroute : (t.ownedShape a).ReachAvoid (.inl a) x y) :
    Relation.ReflTransGen (LocalCutAvoidStep t.encode.toShape D a) x y := by
  induction hroute with
  | refl => exact .refl
  | tail hprev hstep ih =>
      have hret := SquareTree.owned_adjacent_retained t D a hclean hstep.2.2
      exact ih.tail ⟨⟨hstep.1, hstep.2.1,
        SquareTree.owned_adjacent_original t a hstep.2.2⟩, hret.1, hret.2⟩

theorem squareTree_ownPairRoutes (t : SquareTree) (D : Finset t.encode.toShape.Vertex)
    (a : Fin t.encode.toShape.squares)
    (hclean : a ∉ t.cutOwnerRoots (t.cutSlots D)) : OwnPairRoutes t.encode.toShape D a := by
  intro s q hs hq
  have hso := (t.rowSlotOwner_eq_self_iff a s).mpr hs
  have hqo := (t.rowSlotOwner_eq_self_iff a q).mpr hq
  have hsc := (SquareTree.own_slot_retained t D a hclean a s hso).2
  have hqc := (SquareTree.own_slot_retained t D a hclean a q hqo).2
  refine ⟨hsc, hqc, ?_⟩
  have hroute := t.own_slots_reachAvoid_ownedShape a s q hso hqo
  exact squareTree_owned_route_retained t D a hclean hroute

noncomputable def localMateVertexCut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (i : Fin k) : Finset (Shapes ts i).Vertex :=
  Finset.univ.filter (fun v => localVertex ts i v ∈ mateVertexCuts ts W)

@[simp] theorem not_mem_localMateVertexCut_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (i : Fin k) (v : (Shapes ts i).Vertex) :
    v ∉ localMateVertexCut ts W i ↔ localVertex ts i v ∉ mateVertexCuts ts W := by
  classical
  simp only [localMateVertexCut, Finset.mem_filter, Finset.mem_univ, true_and]

theorem expandedShape_eq (t : Quantitative.DerivationTree) :
    (SquareTree.expand t).encode.toShape = (Cactus.encode t).toShape :=
  congrArg FramedShape.toShape (SquareTree.encode_expand t)

/-- The bad-owner test is the actual SquareTree owner test of the pullback
of the physical mate cut, after the checked expansion equality. -/
noncomputable def RowOwnerUncut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts)) : Prop :=
  let t := SquareTree.expand (ts b.1)
  let heq := expandedShape_eq (ts b.1)
  Eq.mp (congrArg (fun τ : BipartiteShape => Fin τ.squares) heq.symm) b.2 ∉
    t.cutOwnerRoots (t.cutSlots
      (Eq.mp (congrArg (fun τ : BipartiteShape => Finset τ.Vertex) heq.symm)
        (localMateVertexCut ts W b.1)))

private theorem squareTree_ownPairRoutes_transport (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (D : Finset σ.Vertex) (a : Fin σ.squares)
    (hclean : Eq.mp (congrArg (fun τ : BipartiteShape => Fin τ.squares) heq.symm) a ∉
      t.cutOwnerRoots (t.cutSlots
        (Eq.mp (congrArg (fun τ : BipartiteShape => Finset τ.Vertex) heq.symm) D))) :
    OwnPairRoutes σ D a := by
  cases heq
  exact squareTree_ownPairRoutes t D a hclean

theorem rowOwnerUncut_ownPairRoutes {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts)) (hclean : RowOwnerUncut ts W b) :
    OwnPairRoutes (Shapes ts b.1) (localMateVertexCut ts W b.1) b.2 :=
  squareTree_ownPairRoutes_transport (SquareTree.expand (ts b.1)) (Shapes ts b.1)
    (expandedShape_eq (ts b.1)) (localMateVertexCut ts W b.1) b.2 hclean

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `mate_owner_partition` -/

section

/-!
# Actual joint star partition preservation in the physical trace core

The original Wick witness supplies both the full regular-row star and the
injective retained global vertex map. An uncut own route travels under this
actual map, possibly through different target blocks. Global exterior-side
invariance then recognizes the target row's unordered two-plus-two partition.
No component partner, transport, or partition-preservation premise is supplied.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem coreOwner_localVertex_ne_square {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (b : SquareOccurrence (Shapes ts))
    (v : (Shapes ts b.1).Vertex) (hv : v ≠ .inl b.2) :
    localVertex ts b.1 v ≠ .inl b := by
  rcases b with ⟨i, a⟩
  intro hh
  cases v with
  | inl c =>
      have he : (⟨i, c⟩ : SquareOccurrence (Shapes ts)) = ⟨i, a⟩ := Sum.inl.inj hh
      have he' : c = a := eq_of_heq (Sigma.mk.inj he).2
      exact hv (congrArg Sum.inl he')
  | inr c => cases hh

private theorem coreOwner_mateVertex_ne_squareMate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b)
    (v : (Shapes ts b.1).Vertex)
    (hv : localVertex ts b.1 v ∉ mateVertexCuts ts W) (hroot : v ≠ .inl b.2) :
    mateVertex ts W (localVertex ts b.1 v) ≠ .inl (squareMate ts W b) := by
  intro hh
  have hb' : (.inl b : Vertex ts) ∉ mateVertexCuts ts W :=
    (square_not_mem_mateVertexCuts_iff ts W b).mpr hb
  have he : retainedVertexMate ts hNo W ⟨localVertex ts b.1 v, hv⟩ =
      retainedVertexMate ts hNo W ⟨.inl b, hb'⟩ := Subtype.ext hh
  have hsource := congrArg Subtype.val ((retainedVertexMate ts hNo W).injective he)
  exact coreOwner_localVertex_ne_square ts b v hroot hsource

/-- A retained local avoiding route travels under the actual global vertex
mate to a path avoiding the actual mate square. Target blocks may change. -/
theorem mateVertex_local_cut_avoid_path {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b)
    {x y : (Shapes ts b.1).Vertex}
    (h : Relation.ReflTransGen
      (LocalCutAvoidStep (Shapes ts b.1) (localMateVertexCut ts W b.1) b.2) x y)
    (hx : x ∉ localMateVertexCut ts W b.1) (hy : y ∉ localMateVertexCut ts W b.1) :
    ReachAvoidSquare ts (squareMate ts W b).1 (squareMate ts W b).2
      (mateVertex ts W (localVertex ts b.1 x))
      (mateVertex ts W (localVertex ts b.1 y)) := by
  revert hx hy
  induction h with
  | refl => intro hx hy; exact .refl
  | @tail z w hprev hstep ih =>
      intro hx hy
      have hz : localVertex ts b.1 z ∉ mateVertexCuts ts W :=
        (not_mem_localMateVertexCut_iff ts W b.1 z).mp hstep.2.1
      have hw : localVertex ts b.1 w ∉ mateVertexCuts ts W :=
        (not_mem_localMateVertexCut_iff ts W b.1 w).mp hstep.2.2
      exact (ih hx hstep.2.1).tail
        ⟨coreOwner_mateVertex_ne_squareMate ts hNo W b hb z hz hstep.1.1,
          coreOwner_mateVertex_ne_squareMate ts hNo W b hb w hw hstep.1.2.1,
          mateVertex_adjacent ts hNo W _ _ hz hw
            (localVertex_adjacent ts b.1 hstep.1.2.2)⟩

/-- At every retained source circle, the image under the actual vertex map
is exactly the circle endpoint of the full actual Wick row-star map. -/
theorem mateRowEquiv_local_circle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) (s : RowFiber ts b)
    (hs : (.inr s.1 : (Shapes ts b.1).Vertex) ∉ localMateVertexCut ts W b.1) :
    mateVertex ts W (localVertex ts b.1 (.inr s.1)) =
      localVertex ts (squareMate ts W b).1 (.inr (mateRowEquiv ts W b hb s).1) := by
  have hs' := (not_mem_localMateVertexCut_iff ts W b.1 (.inr s.1)).mp hs
  have hret : slotNode ts (rowFiberSlot ts b s) ∉ expandedCircleCuts ts W :=
    (circle_not_mem_mateVertexCuts_iff ts W _).mp hs'
  have hh := mate_slotNode ts hNo W (rowFiberSlot ts b s) hret
  rw [mateRowEquiv_actual_slot ts W b hb s] at hh
  exact congrArg Sum.inr hh.symm

/-- The full actual star preserves the unordered local pair partition at
every uncut owner root of the actual physical mate cut. Wick permutations
of repeated slots are already included in this one full star. -/
theorem mateRowEquiv_partition_preserved {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b)
    (hclean : RowOwnerUncut ts W b) :
    ∀ s q : RowFiber ts b,
      ((Shapes ts (squareMate ts W b).1).ExteriorVertex (squareMate ts W b).2
          (.inr (mateRowEquiv ts W b hb s).1) ↔
        (Shapes ts (squareMate ts W b).1).ExteriorVertex (squareMate ts W b).2
          (.inr (mateRowEquiv ts W b hb q).1)) ↔
      ((Shapes ts b.1).ExteriorVertex b.2 (.inr s.1) ↔
        (Shapes ts b.1).ExteriorVertex b.2 (.inr q.1)) := by
  classical
  let f := mateRowEquiv ts W b hb
  have hconstant (s q : RowFiber ts b)
      (hs : ¬(Shapes ts b.1).ExteriorVertex b.2 (.inr s.1))
      (hq : ¬(Shapes ts b.1).ExteriorVertex b.2 (.inr q.1)) :
      (Shapes ts (squareMate ts W b).1).ExteriorVertex (squareMate ts W b).2 (.inr (f s).1) ↔
        (Shapes ts (squareMate ts W b).1).ExteriorVertex (squareMate ts W b).2 (.inr (f q).1) := by
    obtain ⟨hsc, hqc, hroute⟩ := rowOwnerUncut_ownPairRoutes ts W b hclean s q hs hq
    have hmap := mateVertex_local_cut_avoid_path ts hNo W b hb hroute hsc hqc
    rw [mateRowEquiv_local_circle ts hNo W b hb s hsc,
      mateRowEquiv_local_circle ts hNo W b hb q hqc] at hmap
    exact incident_circle_exterior_iff_of_physical_path ts (squareMate ts W b).1
      (squareMate ts W b).2 (f s).1 (f q).1 hmap
  have hp := BipartiteShape.preserves_pairs_of_one_side_constant f
    (fun s => ¬(Shapes ts b.1).ExteriorVertex b.2 (.inr s.1))
    (fun s => (Shapes ts (squareMate ts W b).1).ExteriorVertex (squareMate ts W b).2 (.inr s.1))
    (by
      convert BipartiteShape.card_descendantRowSlot
        (Cactus.encode_parentPairs (ts b.1) b.2) (Cactus.encode_row_sum (ts b.1) b.2)
        using 1; congr!)
    (by
      convert BipartiteShape.card_parentRowSlot
        (Cactus.encode_parentPairs (ts (squareMate ts W b).1) (squareMate ts W b).2)
        using 1)
    (by
      convert BipartiteShape.card_descendantRowSlot
        (Cactus.encode_parentPairs (ts (squareMate ts W b).1) (squareMate ts W b).2)
        (Cactus.encode_row_sum (ts (squareMate ts W b).1) (squareMate ts W b).2)
        using 1) hconstant
  intro s q
  simpa only [not_iff_not] using hp s q

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
