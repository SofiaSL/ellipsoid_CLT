import graph.core.adaptive_pair_stream
import graph.core.mate_owner_partition
import Mathlib.Data.Fintype.Vector
import graph.core.vertex_mate

/-!
# Global row forest

This module collects the following parts, each in its own section:

- `adaptive_pair_count`: A finite alphabet for actual half-size adaptive row streams
- `component_mate_decoder`: A concrete decoder on an actual whole physical component
- `global_row_forest`: A source-only global forest for actual retained rows
-/

/-! ## `adaptive_pair_count` -/

section

/-!
# A finite alphabet for actual half-size adaptive row streams

A completed mate-stable run has exactly one six-valued entry per row pair.
Store it as a fixed-length vector, together with one original target slot
at each source-forest root. This yields an explicit finite alphabet and an
actual reconstruction theorem with no partner-side row codes.

The code is an unweighted full-star alphabet. Its six-valued local entries
are not asserted to be the covariance-sized clean-block payloads.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem actualAdaptivePairStream_length_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (A : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hreg : ∀ b ∈ A, RegularSquare ts p b)
    (hstable : ∀ b ∈ A, squareMate ts W b ∈ A) :
    (actualAdaptivePairStream ts coord A enter rank W hreg).length = A.card / 2 := by
  classical
  have hs := adaptivePairRun_state ts coord A enter rank W hreg hstable A.card ∅
    (Finset.empty_subset A) (by intro b hb; cases hb)
  have he := adaptivePairRun_exhausts_source_support ts coord A enter rank W hreg A.card ∅
    (by simp)
  have hfinal := Finset.Subset.antisymm hs.2.1 he
  have hcount := hs.2.2.2
  rw [hfinal] at hcount
  simp only [Finset.card_empty, Nat.zero_add] at hcount
  change (adaptivePairRun ts coord A enter rank W hreg A.card ∅).2.length = A.card / 2
  omega

abbrev AdaptiveRowAlphabet {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (roots : Finset (SquareOccurrence (Shapes ts))) :=
  (roots → FourierSlotOccurrence (Shapes ts)) ×
    List.Vector (Fin 6) ((regularRowsOfCut ts D).card / 2)

noncomputable def actualAdaptiveRowRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (D : Finset (Vertex ts)) (roots : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hD : mateVertexCuts ts W = D) : AdaptiveRowAlphabet ts D roots :=
  (fun a => W.mate (rowFiberSlot ts a.val (enter a.val)),
    ⟨actualAdaptivePairStream ts coord (regularRowsOfCut ts D) enter rank W
        (regularRowsOfCut_regular ts D W hD),
      actualAdaptivePairStream_length_eq ts coord (regularRowsOfCut ts D) enter rank W
        (regularRowsOfCut_regular ts D W hD) (regularRowsOfCut_mate_stable ts D W hD)⟩)

/-- One original target per root and one local code per actual regular pair. -/
theorem adaptiveRowAlphabet_card {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (roots : Finset (SquareOccurrence (Shapes ts))) :
    Nat.card (AdaptiveRowAlphabet ts D roots) =
      Nat.card (FourierSlotOccurrence (Shapes ts)) ^ roots.card *
        6 ^ ((regularRowsOfCut ts D).card / 2) := by
  rw [Nat.card_prod]
  have hv : Nat.card (List.Vector (Fin 6) ((regularRowsOfCut ts D).card / 2)) =
      6 ^ ((regularRowsOfCut ts D).card / 2) := by
    rw [Nat.card_congr (Equiv.vectorEquivFin (Fin 6) _)]
    simp only [Nat.card_fun, Nat.card_fin]
  rw [hv]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe]

/-- Equality of these finite records derives the actual entering seeds and
stream internally; the source forest supplies only original graph data. -/
theorem actualAdaptiveRowRecord_determines_regular_mates {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (D : Finset (Vertex ts)) (roots : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    (hsource : ∀ a ∈ regularRowsOfCut ts D, a ∉ roots →
      ∃ b ∈ regularRowsOfCut ts D, rank b < rank a ∧
        ∃ c : CircleNode ts, (.inr c : Vertex ts) ∉ D ∧
          Adjacent ts (.inl b) (.inr c) ∧ slotNode ts (rowFiberSlot ts a (enter a)) = c)
    {p q : TraceOverlapPattern (Shapes ts)} (hp : NoAdjacentFR p) (hq : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hD : mateVertexCuts ts W = D) (hD' : mateVertexCuts ts V = D)
    (hrec : actualAdaptiveRowRecord ts coord D roots enter rank W hD =
      actualAdaptiveRowRecord ts coord D roots enter rank V hD') :
    ∀ b : SquareOccurrence (Shapes ts), RegularSquare ts p b →
      ∀ s : RowFiber ts b,
        W.mate (rowFiberSlot ts b s) = V.mate (rowFiberSlot ts b s) := by
  have hseed : ∀ a ∈ regularRowsOfCut ts D, a ∈ roots →
      W.mate (rowFiberSlot ts a (enter a)) = V.mate (rowFiberSlot ts a (enter a)) := by
    intro a _ ha
    exact congrFun (congrArg Prod.fst hrec) ⟨a, ha⟩
  have hstream := congrArg (fun R : AdaptiveRowAlphabet ts D roots => R.2.val) hrec
  have hall := regularRowsOfCut_stream_determines_mates ts coord D roots enter rank hsource
    hp hq W V hD hD' hseed hstream
  intro b hb s
  have hr : (.inl b : Vertex ts) ∉ D := by
    rw [← hD]
    exact (square_not_mem_mateVertexCuts_iff ts W b).mpr hb
  exact hall b hr s

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `component_mate_decoder` -/

section

/-!
# A concrete decoder on an actual whole physical component

The source component supplies its own row support, root, entering slots,
and decreasing-rank exploration. These choices precede either overlap
pattern. Equal actual component codes determine every original slot mate
in the component; no ranks, compatibility, or decoder are supplied by the
caller. The local code here is still the unrestricted joint Fin 6 code.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def componentRowsFinset {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b0 : SquareOccurrence (Shapes ts)) (hb0 : (.inl b0 : Vertex ts) ∉ D) :
    Finset (SquareOccurrence (Shapes ts)) :=
  Finset.univ.filter (fun b =>
    InPhysicalComponent ts D ⟨.inl b0, hb0⟩ (.inl b))

theorem componentRowsFinset_retained {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b0 : SquareOccurrence (Shapes ts)) (hb0 : (.inl b0 : Vertex ts) ∉ D)
    (a : componentRowsFinset ts D b0 hb0) : (.inl a.val : Vertex ts) ∉ D :=
  ((Finset.mem_filter.mp a.property).2).choose

noncomputable def componentRowsFinset_root {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b0 : SquareOccurrence (Shapes ts)) (hb0 : (.inl b0 : Vertex ts) ∉ D) :
    componentRowsFinset ts D b0 hb0 :=
  ⟨b0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0, .refl⟩⟩

noncomputable def componentRowsFinset_equiv {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b0 : SquareOccurrence (Shapes ts)) (hb0 : (.inl b0 : Vertex ts) ∉ D) :
    componentRowsFinset ts D b0 hb0 ≃ ComponentRow ts D ⟨.inl b0, hb0⟩ where
  toFun a := ⟨a.val, (Finset.mem_filter.mp a.property).2⟩
  invFun a := ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

/-- One source-only choice of entering slots gives an actual decoder for
every pair of overlaps sharing this stored physical cut. All original
square rows in the whole component are covered. -/
theorem physical_component_actual_rooted_decoder {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (D : Finset (Vertex ts)) (b0 : SquareOccurrence (Shapes ts))
    (hb0 : (.inl b0 : Vertex ts) ∉ D) :
    ∃ enter : ∀ a : componentRowsFinset ts D b0 hb0, RowFiber ts a.val,
      ∀ (p q : TraceOverlapPattern (Shapes ts)) (_hNo : NoAdjacentFR p) (_hNo' : NoAdjacentFR q)
        (W : OverlapWickWitness p) (V : OverlapWickWitness q)
        (hD : mateVertexCuts ts W = D) (hD' : mateVertexCuts ts V = D),
        actualRootedMateCode ts coord D (componentRowsFinset ts D b0 hb0)
          (componentRowsFinset_retained ts D b0 hb0)
          (componentRowsFinset_root ts D b0 hb0) enter W hD =
        actualRootedMateCode ts coord D (componentRowsFinset ts D b0 hb0)
          (componentRowsFinset_retained ts D b0 hb0)
          (componentRowsFinset_root ts D b0 hb0) enter V hD' →
        ∀ (b : SquareOccurrence (Shapes ts))
          (_hb : InPhysicalComponent ts D ⟨.inl b0, hb0⟩ (.inl b)) (s : RowFiber ts b),
          W.mate (rowFiberSlot ts b s) = V.mate (rowFiberSlot ts b s) := by
  classical
  let A := componentRowsFinset ts D b0 hb0
  let root := componentRowsFinset_root ts D b0 hb0
  let E := componentRowsFinset_equiv ts D b0 hb0
  let sourceRoot : TraceCut.Retained D := ⟨.inl b0, hb0⟩
  let sourceRowRoot : ComponentRow ts D sourceRoot := ⟨b0, hb0, .refl⟩
  obtain ⟨enter0, rank0, _, hparent⟩ := physical_component_source_exploration ts D b0 hb0
  let enter : ∀ a : A, RowFiber ts a.val := fun a => enter0 (E a)
  let rank : A → ℕ := fun a => rank0 (E a)
  have hpredecessor : ∀ a : A, a ≠ root → ∃ b : A, rank b < rank a ∧
      ∃ c : CircleNode ts, (.inr c : Vertex ts) ∉ D ∧
        Adjacent ts (.inl b.val) (.inr c) ∧
        slotNode ts (rowFiberSlot ts a.val (enter a)) = c := by
    intro a ha
    have hna : E a ≠ sourceRowRoot := by
      intro he
      apply ha
      apply E.injective
      exact he
    obtain ⟨b, hb, _, s, hnodes, hret⟩ := hparent (E a) hna
    refine ⟨E.symm b, ?_, slotNode ts (rowFiberSlot ts a.val (enter a)), hret, ?_, rfl⟩
    · change rank0 (E (E.symm b)) < rank0 (E a)
      simpa only [Equiv.apply_symm_apply] using hb
    · have hadj := slot_endpoints_adjacent ts (rowFiberSlot ts b.val s)
      rw [slotSquare_rowFiberSlot, hnodes] at hadj
      exact hadj
  refine ⟨enter, ?_⟩
  intro p q hNo hNo' W V hD hD' hcode b hb s
  let a : A := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  exact actualRootedMateCode_rows_determined ts coord D A
    (componentRowsFinset_retained ts D b0 hb0) root enter rank hpredecessor
    hNo hNo' W V hD hD' hcode a s

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `global_row_forest` -/

section

/-!
# A source-only global forest for actual retained rows

Choose one original square row in each retained physical component that
contains a square. The actual source-component exploration supplies local
entering slots and ranks. Evaluating those choices in each row's own
component gives a global source forest for all regular rows of the stored
cut. Its roots inject into the actual retained physical components.

Everything in this construction depends only on the original graph list
and the literal physical cut. No overlap, actual mate, target component,
transport compatibility, or decoder is used to choose the forest.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev PhysicalComponent {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) :=
  TraceCut.Component (Adjacent ts) (adjacent_symm ts) D

abbrev RetainedRow {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) :=
  {b : SquareOccurrence (Shapes ts) // (.inl b : Vertex ts) ∉ D}

def retainedRowClass {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (b : RetainedRow ts D) : PhysicalComponent ts D :=
  Quotient.mk _ ⟨.inl b.val, b.property⟩

abbrev SquarePhysicalComponent {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) :=
  {C : PhysicalComponent ts D // C ∈ Set.range (retainedRowClass ts D)}

noncomputable def physicalComponentRowRoot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) : RetainedRow ts D := C.property.choose

theorem physicalComponentRowRoot_class {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) :
    retainedRowClass ts D (physicalComponentRowRoot ts D C) = C.val := C.property.choose_spec

def squarePhysicalComponentOf {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : RetainedRow ts D) : SquarePhysicalComponent ts D :=
  ⟨retainedRowClass ts D b, b, rfl⟩

abbrev SourceComponentRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) :=
  ComponentRow ts D ⟨.inl (physicalComponentRowRoot ts D C).val,
    (physicalComponentRowRoot ts D C).property⟩

noncomputable def sourceComponentRootRow {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) : SourceComponentRows ts D C :=
  ⟨(physicalComponentRowRoot ts D C).val, (physicalComponentRowRoot ts D C).property, .refl⟩

noncomputable def sourceComponentEnter {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) :
    ∀ b : SourceComponentRows ts D C, RowFiber ts b.val :=
  (physical_component_source_exploration ts D (physicalComponentRowRoot ts D C).val
    (physicalComponentRowRoot ts D C).property).choose

noncomputable def sourceComponentRank {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) : SourceComponentRows ts D C → ℕ :=
  (physical_component_source_exploration ts D (physicalComponentRowRoot ts D C).val
    (physicalComponentRowRoot ts D C).property).choose_spec.choose

theorem sourceComponent_exploration {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) :
    sourceComponentRank ts D C (sourceComponentRootRow ts D C) = 0 ∧
      ∀ a : SourceComponentRows ts D C, a ≠ sourceComponentRootRow ts D C →
        ∃ b, sourceComponentRank ts D C b < sourceComponentRank ts D C a ∧
          b.val ≠ a.val ∧ ∃ s : RowFiber ts b.val,
            slotNode ts (rowFiberSlot ts b.val s) =
              slotNode ts (rowFiberSlot ts a.val (sourceComponentEnter ts D C a)) ∧
            (.inr (slotNode ts (rowFiberSlot ts a.val (sourceComponentEnter ts D C a))) :
              Vertex ts) ∉ D :=
  (physical_component_source_exploration ts D (physicalComponentRowRoot ts D C).val
    (physicalComponentRowRoot ts D C).property).choose_spec.choose_spec

noncomputable def rowInOwnSourceComponent {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : RetainedRow ts D) : SourceComponentRows ts D (squarePhysicalComponentOf ts D b) := by
  have hclass := physicalComponentRowRoot_class ts D (squarePhysicalComponentOf ts D b)
  change Quotient.mk (TraceCut.componentSetoid (Adjacent ts) (adjacent_symm ts) D)
      ⟨.inl (physicalComponentRowRoot ts D (squarePhysicalComponentOf ts D b)).val,
        (physicalComponentRowRoot ts D (squarePhysicalComponentOf ts D b)).property⟩ =
    Quotient.mk (TraceCut.componentSetoid (Adjacent ts) (adjacent_symm ts) D)
      ⟨.inl b.val, b.property⟩ at hclass
  exact ⟨b.val, b.property, Quotient.exact hclass⟩

noncomputable def globalRowRoots {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    Finset (SquareOccurrence (Shapes ts)) :=
  Finset.univ.filter (fun b =>
    ∃ C : SquarePhysicalComponent ts D, (physicalComponentRowRoot ts D C).val = b)

theorem globalRowRoots_retained {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) (hb : b ∈ globalRowRoots ts D) :
    (.inl b : Vertex ts) ∉ D := by
  obtain ⟨C, hC⟩ := (Finset.mem_filter.mp hb).2
  rw [← hC]
  exact (physicalComponentRowRoot ts D C).property

/-- At most one source root is charged to each actual retained physical
component. Circle-only components do not need an extra row-root seed. -/
theorem globalRowRoots_card_le_components {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    (globalRowRoots ts D).card ≤ Nat.card (PhysicalComponent ts D) := by
  classical
  let selected (b : globalRowRoots ts D) : SquarePhysicalComponent ts D :=
    ((Finset.mem_filter.mp b.property).2).choose
  have hselected (b : globalRowRoots ts D) :
      (physicalComponentRowRoot ts D (selected b)).val = b.val :=
    ((Finset.mem_filter.mp b.property).2).choose_spec
  let f : globalRowRoots ts D → PhysicalComponent ts D := fun b => (selected b).val
  have hf : Function.Injective f := by
    intro a b hab
    have hcomp : selected a = selected b := Subtype.ext hab
    have hroot := congrArg (fun C => (physicalComponentRowRoot ts D C).val) hcomp
    apply Subtype.ext
    exact (hselected a).symm.trans (hroot.trans (hselected b))
  have hc := Nat.card_le_card_of_injective f hf
  have hcard : Nat.card (globalRowRoots ts D) = (globalRowRoots ts D).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard] at hc
  exact hc

noncomputable def globalRowEnter {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) : RowFiber ts b :=
  if hb : (.inl b : Vertex ts) ∉ D then
    sourceComponentEnter ts D (squarePhysicalComponentOf ts D ⟨b, hb⟩)
      (rowInOwnSourceComponent ts D ⟨b, hb⟩)
  else (rowFiberNumbering ts b).symm 0

noncomputable def globalRowRank {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) : ℕ :=
  if hb : (.inl b : Vertex ts) ∉ D then
    sourceComponentRank ts D (squarePhysicalComponentOf ts D ⟨b, hb⟩)
      (rowInOwnSourceComponent ts D ⟨b, hb⟩)
  else 0

private theorem source_component_of_local_row {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) (hb : (.inl b : Vertex ts) ∉ D)
    (C : SquarePhysicalComponent ts D) (a : SourceComponentRows ts D C)
    (ha : a.val = b) : squarePhysicalComponentOf ts D ⟨b, hb⟩ = C := by
  obtain ⟨_, hpath⟩ := a.property
  have hclass : retainedRowClass ts D (physicalComponentRowRoot ts D C) =
      retainedRowClass ts D ⟨a.val, a.property.choose⟩ := Quotient.sound hpath
  have hright : retainedRowClass ts D ⟨a.val, a.property.choose⟩ =
      retainedRowClass ts D ⟨b, hb⟩ := by
    congr 1
    exact Subtype.ext ha
  apply Subtype.ext
  change retainedRowClass ts D ⟨b, hb⟩ = C.val
  exact hright.symm.trans (hclass.symm.trans (physicalComponentRowRoot_class ts D C))

private theorem globalRowRank_local {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) (hb : (.inl b : Vertex ts) ∉ D)
    (C : SquarePhysicalComponent ts D) (a : SourceComponentRows ts D C)
    (ha : a.val = b) : globalRowRank ts D b = sourceComponentRank ts D C a := by
  have hC := source_component_of_local_row ts D b hb C a ha
  subst C
  rw [globalRowRank, dite_eq_left hb]
  congr 1
  exact Subtype.ext ha.symm

/-- The concrete global forest has exactly the target-free predecessor
geometry consumed by the actual adaptive stream theorem. -/
theorem global_row_forest_source_geometry {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    ∀ a ∈ regularRowsOfCut ts D, a ∉ globalRowRoots ts D →
      ∃ b ∈ regularRowsOfCut ts D, globalRowRank ts D b < globalRowRank ts D a ∧
        ∃ c : CircleNode ts, (.inr c : Vertex ts) ∉ D ∧
          Adjacent ts (.inl b) (.inr c) ∧
          slotNode ts (rowFiberSlot ts a (globalRowEnter ts D a)) = c := by
  classical
  intro a ha hroot
  have haD : (.inl a : Vertex ts) ∉ D := (Finset.mem_filter.mp ha).2
  let ar : RetainedRow ts D := ⟨a, haD⟩
  let C := squarePhysicalComponentOf ts D ar
  let al : SourceComponentRows ts D C := rowInOwnSourceComponent ts D ar
  have hal : al ≠ sourceComponentRootRow ts D C := by
    intro he
    have hval := congrArg Subtype.val he
    apply hroot
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, C, ?_⟩
    exact hval.symm
  obtain ⟨b, hrank, _, s, hnodes, hret⟩ := (sourceComponent_exploration ts D C).2 al hal
  have hbD : (.inl b.val : Vertex ts) ∉ D := b.property.choose
  have henter : globalRowEnter ts D a = sourceComponentEnter ts D C al := by
    unfold globalRowEnter
    exact dite_eq_left (α := RowFiber ts a) haD
  have hnode : slotNode ts (rowFiberSlot ts a (globalRowEnter ts D a)) =
      slotNode ts (rowFiberSlot ts al.val (sourceComponentEnter ts D C al)) := by
    calc
      slotNode ts (rowFiberSlot ts a (globalRowEnter ts D a)) =
          slotNode ts (rowFiberSlot ts a (sourceComponentEnter ts D C al)) :=
        congrArg (fun s : RowFiber ts a => slotNode ts (rowFiberSlot ts a s)) henter
      _ = slotNode ts (rowFiberSlot ts al.val (sourceComponentEnter ts D C al)) := rfl
  have hranka : globalRowRank ts D a = sourceComponentRank ts D C al := by
    rw [globalRowRank, dite_eq_left haD]
  have hrankb : globalRowRank ts D b.val = sourceComponentRank ts D C b :=
    globalRowRank_local ts D b.val hbD C b rfl
  refine ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbD⟩, ?_,
    slotNode ts (rowFiberSlot ts a (globalRowEnter ts D a)), ?_, ?_, rfl⟩
  · rw [hranka, hrankb]
    exact hrank
  · rw [hnode]
    exact hret
  · have hadj := slot_endpoints_adjacent ts (rowFiberSlot ts b.val s)
    rw [slotSquare_rowFiberSlot, hnodes] at hadj
    rw [hnode]
    exact hadj

/-- The fully instantiated actual regular-row decoder has no caller-supplied
ranks, entering slots, source roots, or forest geometry. Only actual root
seed images and the adaptive stream are compared. -/
theorem globalRowForest_stream_determines_mates {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (D : Finset (Vertex ts))
    {p q : TraceOverlapPattern (Shapes ts)} (hp : NoAdjacentFR p) (hq : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hD : mateVertexCuts ts W = D) (hD' : mateVertexCuts ts V = D)
    (hseeds : ∀ a ∈ globalRowRoots ts D,
      W.mate (rowFiberSlot ts a (globalRowEnter ts D a)) =
        V.mate (rowFiberSlot ts a (globalRowEnter ts D a)))
    (hstream :
      actualAdaptivePairStream ts coord (regularRowsOfCut ts D)
        (globalRowEnter ts D) (globalRowRank ts D) W (regularRowsOfCut_regular ts D W hD) =
      actualAdaptivePairStream ts coord (regularRowsOfCut ts D)
        (globalRowEnter ts D) (globalRowRank ts D) V (regularRowsOfCut_regular ts D V hD')) :
    ∀ b : SquareOccurrence (Shapes ts), (.inl b : Vertex ts) ∉ D →
      ∀ s : RowFiber ts b,
        W.mate (rowFiberSlot ts b s) = V.mate (rowFiberSlot ts b s) :=
  regularRowsOfCut_stream_determines_mates ts coord D (globalRowRoots ts D)
    (globalRowEnter ts D) (globalRowRank ts D) (global_row_forest_source_geometry ts D)
    hp hq W V hD hD' (fun a _ ha => hseeds a ha) hstream

/-- In the actual nonempty positive-deficit greedy core, these concrete
source-only row roots cost at most ninety-seven original deficit units. -/
theorem greedy_core_globalRowRoots_card_le_ninety_seven_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0) (hk : 0 < k)
    (hδ : 0 < dimensionDeficit ts p)
    (W : OverlapWickWitness (greedyActualPeakCore d k ts p h).pattern) :
    ((globalRowRoots (fun i => ts ((greedyActualPeakCore d k ts p h).keep i))
      (mateVertexCuts (fun i => ts ((greedyActualPeakCore d k ts p h).keep i)) W)).card : ℤ) ≤
        97 * dimensionDeficit ts p := by
  have hroots := globalRowRoots_card_le_components
    (fun i => ts ((greedyActualPeakCore d k ts p h).keep i))
    (mateVertexCuts (fun i => ts ((greedyActualPeakCore d k ts p h).keep i)) W)
  have hc := greedy_core_mate_component_card_le_ninety_seven_deficit ts d p h hk hδ W
  have hrootsInt :
      ((globalRowRoots (fun i => ts ((greedyActualPeakCore d k ts p h).keep i))
        (mateVertexCuts (fun i => ts ((greedyActualPeakCore d k ts p h).keep i)) W)).card : ℤ) ≤
      Nat.card (PhysicalComponent (fun i => ts ((greedyActualPeakCore d k ts p h).keep i))
        (mateVertexCuts (fun i => ts ((greedyActualPeakCore d k ts p h).keep i)) W)) := by
    exact_mod_cast hroots
  exact hrootsInt.trans hc

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
