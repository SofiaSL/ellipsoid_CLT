import graph.core.vertex_mate
import graph.core.mate_owner_partition
import graph.unmatched_receiver_budget

/-!
# Global owner budget

This module collects the following parts, each in its own section:

- `pair_star_codes`: Two-valued joint star codes in fixed actual pair coordinates
- `global_owner_budget`: Deficit-only budget for globally ambiguous owner stars
-/

/-! ## `pair_star_codes` -/

section

/-!
# Two-valued joint star codes in fixed actual pair coordinates

The Boolean row coordinates depend only on the original encoded shapes.
The actual globally transported Wick star preserves their unordered pair
partition at an uncut owner root. Once an entering original target slot is
known, a code in Fin 2 determines the entire original-slot mate on that row.
It includes the repeated-Hermite slot permutation and does not record a
second independent Wick choice or an extra entering image.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def physicalRowPairCoordinates {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (b : SquareOccurrence (Shapes ts)) :
    RowFiber ts b ≃ FourSlot.Slot :=
  FourSlot.pairCoordinates (fun s => (Shapes ts b.1).ExteriorVertex b.2 (.inr s.1))
    (by
      convert BipartiteShape.card_parentRowSlot (Cactus.encode_parentPairs (ts b.1) b.2)
        using 1)
    (by
      convert BipartiteShape.card_descendantRowSlot (Cactus.encode_parentPairs (ts b.1) b.2)
        (Cactus.encode_row_sum (ts b.1) b.2) using 1)

noncomputable def globalPairRowCoordinates {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) : GlobalRowCoordinates ts :=
  physicalRowPairCoordinates ts

theorem globalPairRowCoordinates_fst_eq_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (b : SquareOccurrence (Shapes ts))
    (s q : RowFiber ts b) :
    (globalPairRowCoordinates ts b s).1 = (globalPairRowCoordinates ts b q).1 ↔
      ((Shapes ts b.1).ExteriorVertex b.2 (.inr s.1) ↔
        (Shapes ts b.1).ExteriorVertex b.2 (.inr q.1)) := by
  unfold globalPairRowCoordinates physicalRowPairCoordinates
  exact FourSlot.pairCoordinates_fst_eq_iff _ _ _ s q

/-- The actual full Wick star has the good two-pair form in coordinates
chosen independently of all overlap patterns and Wick witnesses. -/
theorem normalizedMateStar_preservesPairs {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b)
    (hclean : RowOwnerUncut ts W b) :
    FourSlot.PreservesPairs (normalizedMateStar ts (globalPairRowCoordinates ts) W b hb) := by
  intro x y
  let coord := globalPairRowCoordinates ts
  let f := mateRowEquiv ts W b hb
  change (coord (squareMate ts W b) (f ((coord b).symm x))).1 =
      (coord (squareMate ts W b) (f ((coord b).symm y))).1 ↔ x.1 = y.1
  calc
    _ ↔ ((Shapes ts (squareMate ts W b).1).ExteriorVertex (squareMate ts W b).2
          (.inr (f ((coord b).symm x)).1) ↔
        (Shapes ts (squareMate ts W b).1).ExteriorVertex (squareMate ts W b).2
          (.inr (f ((coord b).symm y)).1)) :=
      globalPairRowCoordinates_fst_eq_iff ts (squareMate ts W b) _ _
    _ ↔ ((Shapes ts b.1).ExteriorVertex b.2 (.inr ((coord b).symm x).1) ↔
        (Shapes ts b.1).ExteriorVertex b.2 (.inr ((coord b).symm y).1)) :=
      mateRowEquiv_partition_preserved ts hNo W b hb hclean _ _
    _ ↔ (coord b ((coord b).symm x)).1 = (coord b ((coord b).symm y)).1 :=
      (globalPairRowCoordinates_fst_eq_iff ts b _ _).symm
    _ ↔ _ := by simp only [Equiv.apply_symm_apply]

noncomputable def goodMateStarPairCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b)
    (hclean : RowOwnerUncut ts W b) (enter : RowFiber ts b) : Fin 2 :=
  FourSlot.rootedPairCode (globalPairRowCoordinates ts b enter)
    (normalizedMateStar ts (globalPairRowCoordinates ts) W b hb)
    (normalizedMateStar_preservesPairs ts hNo W b hb hclean)

/-- One entering actual target slot plus one two-valued joint code recovers
all actual slot mates of a good source row, across different overlap patterns.
The coordinates are the same fixed source-only coordinates in both cases. -/
theorem row_mates_eq_of_enter_and_pairCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) (hb' : RegularSquare ts q b)
    (hclean : RowOwnerUncut ts W b) (hclean' : RowOwnerUncut ts V b) (enter : RowFiber ts b)
    (he : W.mate (rowFiberSlot ts b enter) = V.mate (rowFiberSlot ts b enter))
    (hc : goodMateStarPairCode ts hNo W b hb hclean enter =
      goodMateStarPairCode ts hNo' V b hb' hclean' enter) :
    ∀ a : RowFiber ts b, W.mate (rowFiberSlot ts b a) = V.mate (rowFiberSlot ts b a) := by
  have hsq := congrArg (slotSquare ts) he
  rw [mateRowEquiv_actual_slot ts W b hb,
    mateRowEquiv_actual_slot ts V b hb', slotSquare_rowFiberSlot,
    slotSquare_rowFiberSlot] at hsq
  have henter := congrArg (originalSlotCoordinate ts (globalPairRowCoordinates ts)) he
  rw [originalSlotCoordinate_actual_mate ts (globalPairRowCoordinates ts) W b hb,
    originalSlotCoordinate_actual_mate ts (globalPairRowCoordinates ts) V b hb'] at henter
  have hstar := FourSlot.rootedPairCode_determines (globalPairRowCoordinates ts b enter)
    (normalizedMateStar ts (globalPairRowCoordinates ts) W b hb)
    (normalizedMateStar ts (globalPairRowCoordinates ts) V b hb')
    (normalizedMateStar_preservesPairs ts hNo W b hb hclean)
    (normalizedMateStar_preservesPairs ts hNo' V b hb' hclean') henter hc
  exact row_mates_eq_of_square_star_eq ts (globalPairRowCoordinates ts) W V b hb hb' hsq hstar

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `global_owner_budget` -/

section

/-!
# Deficit-only budget for globally ambiguous owner stars

The uncut-owner theorem already gives two rooted choices for a full actual
Wick row star. This file counts the exceptions globally. A bad owner is the
owner label of an actual removed Fourier slot. Every physical square has
four original slots and every physical circle has two, including trace
boundary slots. Thus neither the trace length nor a vertex-budget factor
is charged to the exceptional three-valued star overhead.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def sourceLocalVertexCut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) (i : Fin k) :
    Finset (Shapes ts i).Vertex := Finset.univ.filter (fun v => localVertex ts i v ∈ D)

noncomputable def sourceRowOwnerUncut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) : Prop :=
  let t := SquareTree.expand (ts b.1)
  let heq := expandedShape_eq (ts b.1)
  Eq.mp (congrArg (fun τ : BipartiteShape => Fin τ.squares) heq.symm) b.2 ∉
    t.cutOwnerRoots (t.cutSlots
      (Eq.mp (congrArg (fun τ : BipartiteShape => Finset τ.Vertex) heq.symm)
        (sourceLocalVertexCut ts D b.1)))

@[simp] theorem sourceRowOwnerUncut_actual {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts)) :
    sourceRowOwnerUncut ts (mateVertexCuts ts W) b ↔ RowOwnerUncut ts W b := Iff.rfl

noncomputable def physicalCutSlots {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    Finset (FourierSlotOccurrence (Shapes ts)) :=
  Finset.univ.filter (fun s => (.inl (slotSquare ts s) : Vertex ts) ∈ D ∨
    (.inr (slotNode ts s) : Vertex ts) ∈ D)

/-- Recover the original Fourier slot from either one of its physical
endpoint incidence fibers. Repeated Hermite ordinals remain literal. -/
noncomputable def incidentOriginalSlot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (v : Vertex ts) :
    IncidentSlot ts v → FourierSlotOccurrence (Shapes ts) := by
  cases v with
  | inl b => exact rowFiberSlot ts b
  | inr x => exact fun s => circleSlotTotalEquiv ts ⟨x,s⟩

theorem physicalCutSlots_card_le_incidentBudget {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    (physicalCutSlots ts D).card ≤ ∑ v ∈ D, incidentBudget ts v := by
  let ownerBudgetIncidentFinite (v : Vertex ts) : Finite (IncidentSlot ts v) := by
    cases v <;> dsimp only [IncidentSlot] <;> infer_instance
  let recover : (Σ v : D, IncidentSlot ts v.val) → FourierSlotOccurrence (Shapes ts) :=
    fun z => incidentOriginalSlot ts z.1.val z.2
  have hex (s : physicalCutSlots ts D) :
      ∃ z : (Σ v : D, IncidentSlot ts v.val), recover z = s.val := by
    rcases s with ⟨⟨⟨i,⟨b,c⟩⟩,r⟩,hs⟩
    rcases (Finset.mem_filter.mp hs).2 with hb | hc
    · exact ⟨⟨⟨.inl ⟨i,b⟩,hb⟩,⟨c,r⟩⟩,rfl⟩
    · exact ⟨⟨⟨.inr (slotNode ts ⟨⟨i,b,c⟩,r⟩),hc⟩,
        ⟨⟨slotCircle ts ⟨⟨i,b,c⟩,r⟩,rfl⟩,⟨b,r⟩⟩⟩,rfl⟩
  let f : physicalCutSlots ts D → Σ v : D, IncidentSlot ts v.val :=
    fun s => (hex s).choose
  have hrec (s : physicalCutSlots ts D) : recover (f s) = s.val :=
    (hex s).choose_spec
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact (hrec a).symm.trans ((congrArg recover hab).trans (hrec b))
  calc
    _ = Nat.card (physicalCutSlots ts D) := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    _ ≤ Nat.card (Σ v : D, IncidentSlot ts v.val) := Nat.card_le_card_of_injective f hf
    _ = ∑ v : D, incidentBudget ts v.val := by
      rw [Nat.card_sigma]
      apply Finset.sum_congr rfl
      intro v _
      exact incidentSlot_card ts v.val
    _ = _ := Finset.sum_coe_sort D (incidentBudget ts)

theorem physicalCutSlots_card_le_mixed {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    (physicalCutSlots ts D).card ≤ 4 * D.toLeft.card + 2 * D.toRight.card := by
  apply (physicalCutSlots_card_le_incidentBudget ts D).trans_eq
  calc
    _ = ∑ v ∈ D.toLeft.disjSum D.toRight, incidentBudget ts v :=
      congrArg (fun E : Finset (Vertex ts) => ∑ v ∈ E, incidentBudget ts v)
        (Finset.toLeft_disjSum_toRight (u := D)).symm
    _ = _ := by
      rw [Finset.sum_disjSum]
      simp only [incidentBudget,Finset.sum_const,smul_eq_mul]
      ring

noncomputable def transportedCircleOwner (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (c : Fin σ.circles) : Option (Fin σ.squares) :=
  (t.circleOwner (Eq.mp (congrArg (fun τ : BipartiteShape => Fin τ.circles) heq.symm) c)).map
    (Eq.mp (congrArg (fun τ : BipartiteShape => Fin τ.squares) heq))

private theorem transported_cutOwner_mem_iff (t : SquareTree) (σ : BipartiteShape)
    (heq : t.encode.toShape = σ) (D : Finset σ.Vertex) (a : Fin σ.squares) :
    Eq.mp (congrArg (fun τ : BipartiteShape => Fin τ.squares) heq.symm) a ∈
      t.cutOwnerRoots (t.cutSlots
        (Eq.mp (congrArg (fun τ : BipartiteShape => Finset τ.Vertex) heq.symm) D)) ↔
      ∃ s : (Σ b : Fin σ.squares, σ.RowSlot b),
        ((.inl s.1 : σ.Vertex) ∈ D ∨ (.inr s.2.1 : σ.Vertex) ∈ D) ∧
        transportedCircleOwner t σ heq s.2.1 = some a := by
  cases heq
  have howner (c : Fin t.encode.toShape.circles) :
      transportedCircleOwner t t.encode.toShape rfl c = t.circleOwner c := by
    unfold transportedCircleOwner
    change (t.circleOwner c).map id = t.circleOwner c
    exact Option.map_id_apply
  change a ∈ t.cutOwnerRoots (t.cutSlots D) ↔
    ∃ s : t.FourierSlot,
      ((.inl s.1 : t.encode.toShape.Vertex) ∈ D ∨
        (.inr s.2.1 : t.encode.toShape.Vertex) ∈ D) ∧
        transportedCircleOwner t t.encode.toShape rfl s.2.1 = some a
  simp_rw [howner]
  exact (t.mem_cutOwnerRoots (t.cutSlots D) a).trans (by
    simp only [SquareTree.mem_cutSlots])

noncomputable def globalSlotOwner {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (s : FourierSlotOccurrence (Shapes ts)) :
    Option (SquareOccurrence (Shapes ts)) :=
  (transportedCircleOwner (SquareTree.expand (ts s.1.1)) (Shapes ts s.1.1)
    (expandedShape_eq (ts s.1.1)) s.1.2.2).map (fun b => ⟨s.1.1,b⟩)

/-- Every bad owner is identified by one original removed slot's owner
label. Multiple cuts of the same owner introduce no additional bad row. -/
theorem source_bad_owner_iff_cut_slot_label {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) :
    ¬sourceRowOwnerUncut ts D b ↔
      ∃ s ∈ physicalCutSlots ts D, globalSlotOwner ts s = some b := by
  rcases b with ⟨i,b⟩
  dsimp only [sourceRowOwnerUncut]
  rw [not_not,transported_cutOwner_mem_iff (SquareTree.expand (ts i)) (Shapes ts i)
    (expandedShape_eq (ts i)) (sourceLocalVertexCut ts D i) b]
  constructor
  · rintro ⟨s,hcut,howner⟩
    let z := rowFiberSlot ts ⟨i,s.1⟩ s.2
    refine ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · have hlocal : localVertex ts i (.inl s.1) ∈ D ∨
          localVertex ts i (.inr s.2.1) ∈ D := by
        rcases hcut with hs | hs
        · exact Or.inl (Finset.mem_filter.mp hs).2
        · exact Or.inr (Finset.mem_filter.mp hs).2
      simpa only [localVertex,slotSquare,slotNode,slotCircle,rowFiberSlot,z] using hlocal
    · change (transportedCircleOwner (SquareTree.expand (ts i)) (Shapes ts i)
        (expandedShape_eq (ts i)) s.2.1).map (fun r => (⟨i,r⟩ : SquareOccurrence (Shapes ts))) = _
      rw [howner]
      rfl
  · rintro ⟨⟨⟨j,⟨r,c⟩⟩,n⟩,hcut,howner⟩
    change (transportedCircleOwner (SquareTree.expand (ts j)) (Shapes ts j)
      (expandedShape_eq (ts j)) c).map (fun a => (⟨j,a⟩ : SquareOccurrence (Shapes ts))) = _ at howner
    obtain ⟨a,ha,hab⟩ := Option.map_eq_some_iff.mp howner
    have hji : j = i := congrArg Sigma.fst hab
    subst j
    have hab' : a = b := eq_of_heq (Sigma.mk.inj hab).2
    subst a
    refine ⟨⟨r,⟨c,n⟩⟩,?_,ha⟩
    have hc := (Finset.mem_filter.mp hcut).2
    have hlocal : localVertex ts i (.inl r) ∈ D ∨ localVertex ts i (.inr c) ∈ D := by
      simpa only [localVertex,slotSquare,slotNode,slotCircle] using hc
    rcases hlocal with hs | hs
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)

noncomputable def sourceBadOwnerRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    Finset (SquareOccurrence (Shapes ts)) :=
  Finset.univ.filter (fun b => ¬sourceRowOwnerUncut ts D b)

theorem sourceBadOwnerRows_card_le_cutSlots {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    (sourceBadOwnerRows ts D).card ≤ (physicalCutSlots ts D).card := by
  have hsub : (sourceBadOwnerRows ts D).image some ⊆
      (physicalCutSlots ts D).image (globalSlotOwner ts) := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s,hs,hlabel⟩ := (source_bad_owner_iff_cut_slot_label ts D b).mp
      (Finset.mem_filter.mp hb).2
    exact Finset.mem_image.mpr ⟨s,hs,hlabel⟩
  calc
    _ = ((sourceBadOwnerRows ts D).image some).card :=
      (Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)).symm
    _ ≤ ((physicalCutSlots ts D).image (globalSlotOwner ts)).card := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le

/-- The ambiguity budget is degree-weighted cut mass, independent of
trace length, maximal derivation cost, or the number of source components. -/
theorem sourceBadOwnerRows_card_le_mixed {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    (sourceBadOwnerRows ts D).card ≤ 4 * D.toLeft.card + 2 * D.toRight.card :=
  (sourceBadOwnerRows_card_le_cutSlots ts D).trans (physicalCutSlots_card_le_mixed ts D)

theorem actual_sourceBadOwnerRows_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) :
    (sourceBadOwnerRows ts (mateVertexCuts ts W)).card ≤
      4 * (exceptionalSquareOccurrences p).card + 6 * (cuts ts p).card := by
  have h := sourceBadOwnerRows_card_le_mixed ts (mateVertexCuts ts W)
  rw [mateVertexCuts_toLeft,mateVertexCuts_toRight] at h
  have hc := expandedCircleCuts_card_le_three_cuts ts W
  omega

/-- After actual ideal-peak removal the total number of source rows that
may need six rather than two rooted choices is at most `84δ+12`. -/
theorem greedy_core_sourceBadOwnerRows_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness (greedyActualPeakCore d k ts p h).pattern) :
    ((sourceBadOwnerRows (fun i => ts ((greedyActualPeakCore d k ts p h).keep i))
      (mateVertexCuts (fun i => ts ((greedyActualPeakCore d k ts p h).keep i)) W)).card : ℤ) ≤
      84 * dimensionDeficit ts p + 12 := by
  let r := greedyActualPeakCore d k ts p h
  have hc := actual_sourceBadOwnerRows_card_le (fun i => ts (r.keep i)) W
  have hcInt : ((sourceBadOwnerRows (fun i => ts (r.keep i))
      (mateVertexCuts (fun i => ts (r.keep i)) W)).card : ℤ) ≤
      4 * ((exceptionalSquareOccurrences r.pattern).card : ℤ) +
        6 * ((cuts (fun i => ts (r.keep i)) r.pattern).card : ℤ) := by exact_mod_cast hc
  have hs := exceptionalSquareOccurrences_card_le_six_deficit
    (fun i => ts (r.keep i)) d r.pattern r.moment_ne_zero
  rw [r.deficit_eq] at hs
  have hcut := greedy_core_cuts_card_le_ten_deficit_add_two ts d p h
  change ((cuts (fun i => ts (r.keep i)) r.pattern).card : ℤ) ≤ _ at hcut
  change ((sourceBadOwnerRows (fun i => ts (r.keep i))
    (mateVertexCuts (fun i => ts (r.keep i)) W)).card : ℤ) ≤ _
  omega

theorem greedy_core_sourceBadOwnerRows_card_le_ninety_six_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hδ : 0 < dimensionDeficit ts p)
    (W : OverlapWickWitness (greedyActualPeakCore d k ts p h).pattern) :
    ((sourceBadOwnerRows (fun i => ts ((greedyActualPeakCore d k ts p h).keep i))
      (mateVertexCuts (fun i => ts ((greedyActualPeakCore d k ts p h).keep i)) W)).card : ℤ) ≤
      96 * dimensionDeficit ts p := by
  have hc := greedy_core_sourceBadOwnerRows_card_le ts d p h W
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
