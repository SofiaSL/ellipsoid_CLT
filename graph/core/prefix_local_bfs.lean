import graph.core.block_clamp
import graph.core.block_row_rank

/-!
# Prefix local bfs

This module collects the following parts, each in its own section:

- `component_block_tags`: Deficit-sized actual block-status metadata
- `prefix_local_bfs`: Canonical row exploration from one revealed block and its local cut
-/

/-! ## `component_block_tags` -/

section

/-!
# Deficit-sized actual block-status metadata

One F/R tag is stored per square-containing retained physical component,
and one per block touched by the exceptional square cut. Actual retained
paths preserve both tags. Every encoded block has a row, so these records
recover its full FirstBlockStep/LastBlockStep status, even when all of its
rows are exceptional. There is no independent word of trace-length bits.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem shared_retained_node_last_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (a b : SquareOccurrence (Shapes ts)) (x : CircleNode ts)
    (hx : (.inr x : Vertex ts) ∉ mateVertexCuts ts W)
    (ha : Adjacent ts (.inl a) (.inr x))
    (hb : Adjacent ts (.inl b) (.inr x)) :
    LastBlockStep p a.1 ↔ LastBlockStep p b.1 := by
  rcases shared_retained_node_same_or_tags ts hNo W a b x hx ha hb with he | hF | hR
  · rw [he]
  · have haN : ¬LastBlockStep p a.1 := fun hr =>
      encoded_first_last_disjoint ts d p h a.1 ⟨hF.1,hr⟩
    have hbN : ¬LastBlockStep p b.1 := fun hr =>
      encoded_first_last_disjoint ts d p h b.1 ⟨hF.2,hr⟩
    exact iff_of_false haN hbN
  · exact iff_of_true hR.1 hR.2

theorem componentRow_path_last_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (root : TraceCut.Retained (mateVertexCuts ts W))
    (a b : ComponentRow ts (mateVertexCuts ts W) root)
    (hab : Relation.ReflTransGen (componentRowStep ts (mateVertexCuts ts W) root) a b) :
    LastBlockStep p a.val.1 ↔ LastBlockStep p b.val.1 := by
  induction hab with
  | refl => exact Iff.rfl
  | @tail b c hpath hstep ih =>
    obtain ⟨_,x,hx,hbx,hcx⟩ := hstep
    exact ih.trans (shared_retained_node_last_iff ts d h hNo W b.val c.val x hx hbx hcx)

noncomputable def actualBlockTag {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) : Bool × Bool := (decide (FirstBlockStep p i),decide (LastBlockStep p i))

abbrev ComponentBlockTagRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :=
  (SquarePhysicalComponent ts D → Bool × Bool) ×
    (((D.toLeft).image (fun b : SquareOccurrence (Shapes ts) => b.1)) → Bool × Bool)

noncomputable def componentBlockTagRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (p : TraceOverlapPattern (Shapes ts)) : ComponentBlockTagRecord ts D :=
  (fun C => actualBlockTag ts p (physicalComponentRowRoot ts D C).val.1,
    fun i => actualBlockTag ts p i.val)

/-- The chosen component root's actual F/R tag is the tag of every retained
row in that component. The literal cut, not a target transport, chooses it. -/
theorem physical_component_blockTag_eq_root {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (D : Finset (Vertex ts)) {p : TraceOverlapPattern (Shapes ts)}
    (h : overlapMoment d p ≠ 0) (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (hD : mateVertexCuts ts W = D) (b : RetainedRow ts D) :
    actualBlockTag ts p (physicalComponentRowRoot ts D (squarePhysicalComponentOf ts D b)).val.1 =
      actualBlockTag ts p b.val.1 := by
  subst D
  let C := squarePhysicalComponentOf ts (mateVertexCuts ts W) b
  let br := physicalComponentRowRoot ts (mateVertexCuts ts W) C
  let a0 := sourceComponentRootRow ts (mateVertexCuts ts W) C
  let a := rowInOwnSourceComponent ts (mateVertexCuts ts W) b
  have hp := componentRow_connected ts (mateVertexCuts ts W) br.val br.property a
  have hF := componentRow_path_first_iff ts d h hNo W ⟨.inl br.val,br.property⟩ a0 a hp
  have hR := componentRow_path_last_iff ts d h hNo W ⟨.inl br.val,br.property⟩ a0 a hp
  apply Prod.ext
  · exact decide_eq_decide.mpr hF
  · exact decide_eq_decide.mpr hR

/-- Equal small tag records recover both actual status predicates on every
block, using a regular row when available and an exceptional-block tag
otherwise. Encoded positive cost guarantees the selected row exists. -/
theorem block_status_eq_of_componentBlockTagRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) (D : Finset (Vertex ts))
    {p q : TraceOverlapPattern (Shapes ts)} (hp : overlapMoment d p ≠ 0)
    (hq : overlapMoment d q ≠ 0) (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hD : mateVertexCuts ts W = D) (hD' : mateVertexCuts ts V = D)
    (hrec : componentBlockTagRecord ts D p = componentBlockTagRecord ts D q)
    (i : Fin k) :
    (FirstBlockStep p i ↔ FirstBlockStep q i) ∧ (LastBlockStep p i ↔ LastBlockStep q i) := by
  classical
  have hs : 0 < (Shapes ts i).squares := by
    simpa only [Shapes, FramedShape.toShape_squares, Cactus.encode_squares] using (ts i).cost_pos
  let b : SquareOccurrence (Shapes ts) := ⟨i,⟨0,hs⟩⟩
  have htag : actualBlockTag ts p i = actualBlockTag ts q i := by
    by_cases hb : (.inl b : Vertex ts) ∉ D
    · let br : RetainedRow ts D := ⟨b,hb⟩
      let C := squarePhysicalComponentOf ts D br
      have hc := congrArg (fun R : ComponentBlockTagRecord ts D => R.1 C) hrec
      have hleft := physical_component_blockTag_eq_root ts d D hp hNo W hD br
      have hright := physical_component_blockTag_eq_root ts d D hq hNo' V hD' br
      exact hleft.symm.trans (hc.trans hright)
    · have he : b ∈ D.toLeft := Finset.mem_toLeft.mpr (Classical.not_not.mp hb)
      have hi : i ∈ (D.toLeft).image (fun b : SquareOccurrence (Shapes ts) => b.1) :=
        Finset.mem_image.mpr ⟨b,he,rfl⟩
      exact congrArg (fun R : ComponentBlockTagRecord ts D => R.2 ⟨i,hi⟩) hrec
  have hF := congrArg Prod.fst htag
  have hR := congrArg Prod.snd htag
  change decide (FirstBlockStep p i) = decide (FirstBlockStep q i) at hF
  change decide (LastBlockStep p i) = decide (LastBlockStep q i) at hR
  exact ⟨decide_eq_decide.mp hF,decide_eq_decide.mp hR⟩

theorem componentBlockTagRecord_card {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    Nat.card (ComponentBlockTagRecord ts D) =
      4 ^ (Nat.card (SquarePhysicalComponent ts D) +
        ((D.toLeft).image (fun b : SquareOccurrence (Shapes ts) => b.1)).card) := by
  have hb : Nat.card (Bool × Bool) = 4 := by
    norm_num [Nat.card_prod,Nat.card_eq_fintype_card]
  have he : Nat.card ((D.toLeft).image (fun b : SquareOccurrence (Shapes ts) => b.1)) =
      ((D.toLeft).image (fun b : SquareOccurrence (Shapes ts) => b.1)).card := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [Nat.card_prod]
  simp only [Nat.card_fun,hb,he,← pow_add]

/-- There are at most four choices per actual retained physical component
and per exceptional row; the latter bound includes its block-image tags. -/
theorem componentBlockTagRecord_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    Nat.card (ComponentBlockTagRecord ts D) ≤
      4 ^ (Nat.card (PhysicalComponent ts D) + D.toLeft.card) := by
  rw [componentBlockTagRecord_card]
  have hc : Nat.card (SquarePhysicalComponent ts D) ≤ Nat.card (PhysicalComponent ts D) :=
    Nat.card_le_card_of_injective (fun C => C.val) Subtype.val_injective
  have he := Finset.card_image_le (s := D.toLeft)
    (f := fun b : SquareOccurrence (Shapes ts) => b.1)
  exact Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.add_le_add hc he)

/-- Positive-deficit greedy cores need only `103δ` two-bit tag positions,
with the original deficit unchanged by ordered peak reduction. -/
theorem greedy_core_componentBlockTagRecord_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0) (hk : 0 < k)
    (hδ : 0 < dimensionDeficit ts p)
    (W : OverlapWickWitness (greedyActualPeakCore d k ts p h).pattern) :
    Nat.card (ComponentBlockTagRecord
      (fun i => ts ((greedyActualPeakCore d k ts p h).keep i))
      (mateVertexCuts (fun i => ts ((greedyActualPeakCore d k ts p h).keep i)) W)) ≤
        4 ^ (103 * (dimensionDeficit ts p).toNat) := by
  let r := greedyActualPeakCore d k ts p h
  let u := fun i => ts (r.keep i)
  have hc := greedy_core_mate_component_card_le_ninety_seven_deficit ts d p h hk hδ W
  have he := exceptionalSquareOccurrences_card_le_six_deficit u d r.pattern r.moment_ne_zero
  rw [r.deficit_eq] at he
  have hcast : ((dimensionDeficit ts p).toNat : ℤ) = dimensionDeficit ts p :=
    Int.toNat_of_nonneg (le_of_lt hδ)
  have hcn : Nat.card (PhysicalComponent u (mateVertexCuts u W)) ≤
      97 * (dimensionDeficit ts p).toNat := by
    change (Nat.card (PhysicalComponent u (mateVertexCuts u W)) : ℤ) ≤ _ at hc
    omega
  have hen : (mateVertexCuts u W).toLeft.card ≤ 6 * (dimensionDeficit ts p).toNat := by
    rw [mateVertexCuts_toLeft]
    change (exceptionalSquareOccurrences r.pattern).card ≤ 6 * (dimensionDeficit ts p).toNat
    omega
  calc
    _ ≤ 4 ^ (Nat.card (PhysicalComponent u (mateVertexCuts u W)) +
        (mateVertexCuts u W).toLeft.card) := componentBlockTagRecord_card_le u _
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_local_bfs` -/

section

/-!
# Canonical row exploration from one revealed block and its local cut

All data in this file take a single shape and its literal vertex cut.  In
particular they do not take a trace word, a physical component representative,
an overlap pattern, or a Wick witness.  Least raw row roots and shortest-path
ranks with raw row tie breaks make the next local row unique.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.PrefixLocal

abbrev Rows (τ : BipartiteShape) (E : Finset τ.Vertex) :=
  {b : Fin τ.squares // (.inl b : τ.Vertex) ∉ E}

def Step (τ : BipartiteShape) (E : Finset τ.Vertex) (a b : Rows τ E) : Prop :=
  a ≠ b ∧ ∃ c : Fin τ.circles, (.inr c : τ.Vertex) ∉ E ∧
    τ.index a.val c ≠ 0 ∧ τ.index b.val c ≠ 0

abbrev Connected (τ : BipartiteShape) (E : Finset τ.Vertex) :=
  Relation.ReflTransGen (Step τ E)

theorem step_symm (τ : BipartiteShape) (E : Finset τ.Vertex) : Symmetric (Step τ E) := by
  rintro a b ⟨hab,c,hc,ha,hb⟩
  exact ⟨Ne.symm hab,c,hc,hb,ha⟩

theorem connected_symm (τ : BipartiteShape) (E : Finset τ.Vertex)
    {a b : Rows τ E} (h : Connected τ E a b) : Connected τ E b a := by
  induction h with
  | refl => exact .refl
  | @tail b c hp hbc ih => exact (Relation.ReflTransGen.single (step_symm τ E hbc)).trans ih

noncomputable def component (τ : BipartiteShape) (E : Finset τ.Vertex)
    (a : Rows τ E) : Finset (Rows τ E) := Finset.univ.filter (Connected τ E a)

theorem mem_component (τ : BipartiteShape) (E : Finset τ.Vertex)
    (a b : Rows τ E) : b ∈ component τ E a ↔ Connected τ E a b := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

noncomputable def root (τ : BipartiteShape) (E : Finset τ.Vertex)
    (a : Rows τ E) : Rows τ E :=
  (component τ E a).min' ⟨a,(mem_component τ E a a).mpr .refl⟩

theorem connected_root (τ : BipartiteShape) (E : Finset τ.Vertex)
    (a : Rows τ E) : Connected τ E a (root τ E a) :=
  (mem_component τ E a _).mp (Finset.min'_mem _ _)

theorem root_le (τ : BipartiteShape) (E : Finset τ.Vertex)
    (a b : Rows τ E) (h : Connected τ E a b) : root τ E a ≤ b :=
  Finset.min'_le _ _ ((mem_component τ E a b).mpr h)

theorem root_eq_of_connected (τ : BipartiteShape) (E : Finset τ.Vertex)
    {a b : Rows τ E} (h : Connected τ E a b) : root τ E a = root τ E b := by
  apply le_antisymm
  · exact root_le τ E a _ (h.trans (connected_root τ E b))
  · exact root_le τ E b _ ((connected_symm τ E h).trans (connected_root τ E a))

@[simp] theorem root_root (τ : BipartiteShape) (E : Finset τ.Vertex)
    (a : Rows τ E) : root τ E (root τ E a) = root τ E a :=
  (root_eq_of_connected τ E (connected_root τ E a)).symm

private theorem exists_root_lengthPath (τ : BipartiteShape) (E : Finset τ.Vertex)
    (a : Rows τ E) : ∃ n, TraceTransport.LengthPath (Step τ E) (root τ E a) a n :=
  TraceTransport.exists_lengthPath (connected_symm τ E (connected_root τ E a))

noncomputable def distance (τ : BipartiteShape) (E : Finset τ.Vertex)
    (a : Rows τ E) : ℕ := Nat.find (exists_root_lengthPath τ E a)

theorem distance_path (τ : BipartiteShape) (E : Finset τ.Vertex)
    (a : Rows τ E) : TraceTransport.LengthPath (Step τ E) (root τ E a) a (distance τ E a) :=
  Nat.find_spec (exists_root_lengthPath τ E a)

@[simp] theorem distance_root (τ : BipartiteShape) (E : Finset τ.Vertex)
    (a : Rows τ E) : distance τ E (root τ E a) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.find_min'
  rw [root_root]
  exact TraceTransport.LengthPath.root

theorem distance_predecessor (τ : BipartiteShape) (E : Finset τ.Vertex)
    (a : Rows τ E) (ha : a ≠ root τ E a) :
    ∃ b : Rows τ E, distance τ E b < distance τ E a ∧ Step τ E b a := by
  obtain ⟨b,m,hm,hpath,hstep⟩ := (distance_path τ E a).last ha
  have hroot : root τ E b = root τ E a :=
    root_eq_of_connected τ E (Relation.ReflTransGen.single hstep)
  have hb : distance τ E b ≤ m := by
    apply Nat.find_min'
    rw [hroot]
    exact hpath
  exact ⟨b,by omega,hstep⟩

/-- A local shortest-path rank with an injective literal row tie break. -/
noncomputable def rank (τ : BipartiteShape) (E : Finset τ.Vertex)
    (a : Rows τ E) : ℕ := distance τ E a * (τ.squares + 1) + a.val.val

theorem rank_lt_of_distance_lt (τ : BipartiteShape) (E : Finset τ.Vertex)
    {a b : Rows τ E} (h : distance τ E a < distance τ E b) : rank τ E a < rank τ E b := by
  have ha : a.val.val ≤ τ.squares := Nat.le_of_lt a.val.isLt
  have hdist : distance τ E a + 1 ≤ distance τ E b := h
  unfold rank
  calc
    _ ≤ distance τ E a * (τ.squares+1) + τ.squares := Nat.add_le_add_left ha _
    _ < (distance τ E a + 1) * (τ.squares+1) := by
      rw [Nat.add_mul,Nat.one_mul]
      omega
    _ ≤ distance τ E b * (τ.squares+1) := Nat.mul_le_mul_right _ hdist
    _ ≤ _ := Nat.le_add_right _ _

theorem rank_injective (τ : BipartiteShape) (E : Finset τ.Vertex) :
    Function.Injective (rank τ E) := by
  intro a b hab
  have ha : a.val.val < τ.squares+1 := Nat.lt_trans a.val.isLt (Nat.lt_succ_self _)
  have hb : b.val.val < τ.squares+1 := Nat.lt_trans b.val.isLt (Nat.lt_succ_self _)
  have hm := congrArg (fun n : ℕ => n % (τ.squares+1)) hab
  simp only [rank,Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.mul_zero,Nat.zero_mod,Nat.zero_add,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hm
  exact Subtype.ext (Fin.ext hm)

/-- The admissible entering circles are computed entirely inside the known
block. Only the least raw circle index is retained; ordinal zero is literal. -/
noncomputable def enteringCircles (τ : BipartiteShape) (E : Finset τ.Vertex)
    (a : Rows τ E) : Finset (Fin τ.circles) := Finset.univ.filter (fun c =>
  (.inr c : τ.Vertex) ∉ E ∧ τ.index a.val c ≠ 0 ∧
    ∃ b : Rows τ E, rank τ E b < rank τ E a ∧ τ.index b.val c ≠ 0)

theorem enteringCircles_nonempty (τ : BipartiteShape) (E : Finset τ.Vertex)
    (a : Rows τ E) (ha : a ≠ root τ E a) : (enteringCircles τ E a).Nonempty := by
  obtain ⟨b,hr,_,c,hc,hb,ha'⟩ := distance_predecessor τ E a ha
  exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,ha',b,
    rank_lt_of_distance_lt τ E hr,hb⟩⟩

noncomputable def enter (τ : BipartiteShape) (E : Finset τ.Vertex)
    (fallback : ∀ b : Fin τ.squares, τ.RowSlot b) (a : Rows τ E) : τ.RowSlot a.val :=
  if hn : (enteringCircles τ E a).Nonempty then
    ⟨(enteringCircles τ E a).min' hn,
      ⟨0,Nat.pos_of_ne_zero (Finset.mem_filter.mp (Finset.min'_mem _ hn)).2.2.1⟩⟩
  else fallback a.val

theorem enter_spec (τ : BipartiteShape) (E : Finset τ.Vertex)
    (fallback : ∀ b : Fin τ.squares, τ.RowSlot b) (a : Rows τ E)
    (ha : a ≠ root τ E a) :
    (.inr (enter τ E fallback a).1 : τ.Vertex) ∉ E ∧
      ∃ b : Rows τ E, rank τ E b < rank τ E a ∧
        τ.index b.val (enter τ E fallback a).1 ≠ 0 := by
  have hn := enteringCircles_nonempty τ E a ha
  have hc := (Finset.mem_filter.mp (Finset.min'_mem (enteringCircles τ E a) hn)).2
  have he : enter τ E fallback a =
      (⟨(enteringCircles τ E a).min' hn,⟨0,Nat.pos_of_ne_zero hc.2.1⟩⟩ : τ.RowSlot a.val) := by
    unfold enter
    exact dite_eq_left (α := τ.RowSlot a.val) hn
  rw [he]
  exact ⟨hc.1,hc.2.2⟩

/-- Component roots and the complete source data are invariant under
revealing unrelated blocks: they are functions of exactly this shape and cut. -/
theorem data_congr (τ : BipartiteShape) (E F : Finset τ.Vertex) (hEF : E = F) :
    HEq (root τ E) (root τ F) ∧ HEq (rank τ E) (rank τ F) ∧
      HEq (enteringCircles τ E) (enteringCircles τ F) := by
  subst F
  exact ⟨HEq.rfl,HEq.rfl,HEq.rfl⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.PrefixLocal

end
