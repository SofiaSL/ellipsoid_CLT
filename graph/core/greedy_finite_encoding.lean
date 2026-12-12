import graph.core.bounded_metadata
import graph.core.global_row_forest
import graph.core.global_owner_budget

/-!
# Greedy finite encoding

This module collects the following parts, each in its own section:

- `finite_encoding`: An actual finite encoder for a core with a fixed literal physical cut
- `global_finite_encoding`: An actual global finite encoder with no independent cut record
- `greedy_finite_encoding`: The actual positive-deficit greedy core in the global finite alphabet
-/

/-! ## `finite_encoding` -/

section

/-!
# An actual finite encoder for a core with a fixed literal physical cut

Bounded exceptional metadata and one adaptive half-size row stream recover
an actual overlap pattern and every original Wick choice. The source roots,
entering slots, ranks and row coordinates are all fixed from the original
graph list and the literal cut. No target geometry, independent mate map,
decoder, or regular-row reconstruction premise is supplied.

The resulting count is unweighted. Its six-valued entries encode full row
stars and are not identified with covariance-sized clean-block payloads.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Actual inputs with a fixed literal physical cut and bounded exceptional
supports. All pattern and Wick constraints remain in the input type. -/
abbrev CoreFiniteInput {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (e c : ℕ) :=
  {P : PatternWickWitness (Shapes ts) //
    NoAdjacentFR P.1 ∧ mateVertexCuts ts P.2 = D ∧
      (exceptionalSquareOccurrences P.1).card ≤ e ∧
      (expandedCircleCuts ts P.2).card ≤ c}

/-- The finite output alphabet contains literal metadata and actual source
root seeds with one six-valued entry per regular row pair. -/
abbrev CoreFiniteAlphabet {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (e c : ℕ) :=
  BoundedCoreMetadata ts e c × AdaptiveRowAlphabet ts D (globalRowRoots ts D)

noncomputable def coreFiniteEncode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) (e c : ℕ)
    (P : CoreFiniteInput ts D e c) : CoreFiniteAlphabet ts D e c :=
  (boundedCoreMetadata ts P.val.2 e c P.property.2.2.1 P.property.2.2.2,
    actualAdaptiveRowRecord ts (globalPairRowCoordinates ts) D (globalRowRoots ts D)
      (globalRowEnter ts D) (globalRowRank ts D) P.val.2 P.property.2.1)

/-- The actual global source forest and adaptive stream determine every
regular row, while the bounded literal metadata recovers all remaining
relations and exceptional mates. Hence the complete actual input is recovered. -/
theorem coreFiniteEncode_injective {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) (e c : ℕ) :
    Function.Injective (coreFiniteEncode ts D e c) := by
  intro P Q hcode
  have hmetadata :
      boundedCoreMetadata ts P.val.2 e c P.property.2.2.1 P.property.2.2.2 =
        boundedCoreMetadata ts Q.val.2 e c Q.property.2.2.1 Q.property.2.2.2 :=
    congrArg Prod.fst hcode
  have hrows :
      actualAdaptiveRowRecord ts (globalPairRowCoordinates ts) D (globalRowRoots ts D)
          (globalRowEnter ts D) (globalRowRank ts D) P.val.2 P.property.2.1 =
        actualAdaptiveRowRecord ts (globalPairRowCoordinates ts) D (globalRowRoots ts D)
          (globalRowEnter ts D) (globalRowRank ts D) Q.val.2 Q.property.2.1 :=
    congrArg Prod.snd hcode
  have hregular := actualAdaptiveRowRecord_determines_regular_mates ts
    (globalPairRowCoordinates ts) D (globalRowRoots ts D)
    (globalRowEnter ts D) (globalRowRank ts D) (global_row_forest_source_geometry ts D)
    P.property.1 Q.property.1 P.val.2 Q.val.2 P.property.2.1 Q.property.2.1 hrows
  apply Subtype.ext
  exact patternWick_eq_of_boundedCoreMetadata_and_regular_rows ts
    P.property.1 Q.property.1 P.val.2 Q.val.2 e c
    P.property.2.2.1 Q.property.2.2.1 P.property.2.2.2 Q.property.2.2.2 hmetadata hregular

/-- Finiteness follows from the explicit actual encoder, independently of
any separate enumeration of overlap patterns. -/
theorem coreFiniteInput_finite {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) (e c : ℕ) :
    Finite (CoreFiniteInput ts D e c) :=
  Finite.of_injective (coreFiniteEncode ts D e c) (coreFiniteEncode_injective ts D e c)

theorem coreFiniteAlphabet_card {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) (e c : ℕ) :
    Nat.card (CoreFiniteAlphabet ts D e c) =
      Nat.card (BoundedCoreMetadata ts e c) *
        Nat.card (FourierSlotOccurrence (Shapes ts)) ^ (globalRowRoots ts D).card *
        6 ^ ((regularRowsOfCut ts D).card / 2) := by
  rw [Nat.card_prod, adaptiveRowAlphabet_card]
  exact (Nat.mul_assoc _ _ _).symm

/-- This bound counts full actual Wick witnesses as well as their overlap
patterns. There is no independent local record on the partner row. -/
theorem coreFiniteInput_card_le_metadata_rows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) (e c : ℕ) :
    Nat.card (CoreFiniteInput ts D e c) ≤
      Nat.card (BoundedCoreMetadata ts e c) *
        Nat.card (FourierSlotOccurrence (Shapes ts)) ^ (globalRowRoots ts D).card *
        6 ^ ((regularRowsOfCut ts D).card / 2) := by
  have h := Nat.card_le_card_of_injective (coreFiniteEncode ts D e c)
    (coreFiniteEncode_injective ts D e c)
  simpa only [coreFiniteAlphabet_card] using h

/-- An explicit finite upper bound using the literal exceptional support
budgets and actual original target-slot alphabet. -/
theorem coreFiniteInput_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) (e c : ℕ) :
    Nat.card (CoreFiniteInput ts D e c) ≤
      (((e + 1) * (max 1 (∑ i, (ts i).cost)) ^ (2 * e) *
          (max 1 (4 * e)) ^ (2 * e)) *
        ((c + 1) * (max 1 (2 * ∑ i, (ts i).cost)) ^ (2 * c))) *
        Nat.card (FourierSlotOccurrence (Shapes ts)) ^ (globalRowRoots ts D).card *
        6 ^ ((regularRowsOfCut ts D).card / 2) := by
  exact (coreFiniteInput_card_le_metadata_rows ts D e c).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (boundedCoreMetadata_card_le ts e c)))

/-- All alphabets are measured by the original graph costs. The literal
cut still fixes the source root count and retained regular-row count. -/
theorem coreFiniteInput_card_le_total_cost {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) (e c : ℕ) :
    Nat.card (CoreFiniteInput ts D e c) ≤
      (((e + 1) * (max 1 (∑ i, (ts i).cost)) ^ (2 * e) *
          (max 1 (4 * e)) ^ (2 * e)) *
        ((c + 1) * (max 1 (2 * ∑ i, (ts i).cost)) ^ (2 * c))) *
        (4 * ∑ i, (ts i).cost) ^ (globalRowRoots ts D).card *
        6 ^ ((regularRowsOfCut ts D).card / 2) := by
  simpa only [original_slot_card_eq_four_total_cost] using coreFiniteInput_card_le ts D e c

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `global_finite_encoding` -/

section

/-!
# An actual global finite encoder with no independent cut record

The exceptional metadata already stores the literal square and circle
supports. Their disjoint sum determines the physical cut and therefore the
entire source forest. The output alphabet is a dependent sum over that
metadata, rather than a second choice of a physical cut.

Option-valued source-root lookup and a plain list-valued stream accessor
allow different dependent metadata fibers to be compared without assuming
transport compatibility. Equal codes recover actual mates and then the
complete actual overlap/Wick input. All cardinal bounds are unweighted.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Both literal cut supports occur in the bounded metadata already. -/
def metadataCut {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) {e c : ℕ}
    (R : BoundedCoreMetadata ts e c) : Finset (Vertex ts) :=
  R.1.1.1.val.disjSum R.2.1.val

theorem metadataCut_toLeft_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {e c : ℕ}
    (R : BoundedCoreMetadata ts e c) : (metadataCut ts R).toLeft.card ≤ e := by
  simpa only [metadataCut, Finset.toLeft_disjSum] using R.1.1.1.property

theorem metadataCut_toRight_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {e c : ℕ}
    (R : BoundedCoreMetadata ts e c) : (metadataCut ts R).toRight.card ≤ c := by
  simpa only [metadataCut, Finset.toRight_disjSum] using R.2.1.property

theorem metadataCut_boundedCoreMetadata {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (e c : ℕ)
    (he : (exceptionalSquareOccurrences p).card ≤ e)
    (hc : (expandedCircleCuts ts W).card ≤ c) :
    metadataCut ts (boundedCoreMetadata ts W e c he hc) = mateVertexCuts ts W := by
  change (exceptionalSquareOccurrences p).disjSum (expandedCircleCuts ts W) = _
  rw [← mateVertexCuts_toLeft ts W, ← mateVertexCuts_toRight ts W]
  exact Finset.toLeft_disjSum_toRight

/-- The actual inputs have no separately conditioned physical cut. -/
abbrev CoreGlobalFiniteInput {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (e c : ℕ) :=
  {P : PatternWickWitness (Shapes ts) // NoAdjacentFR P.1 ∧
    (exceptionalSquareOccurrences P.1).card ≤ e ∧
    (expandedCircleCuts ts P.2).card ≤ c}

/-- The row alphabet is chosen from the cut reconstructed from the metadata. -/
abbrev CoreGlobalFiniteAlphabet {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (e c : ℕ) :=
  Σ R : BoundedCoreMetadata ts e c,
    AdaptiveRowAlphabet ts (metadataCut ts R) (globalRowRoots ts (metadataCut ts R))

noncomputable def coreGlobalFiniteEncode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (e c : ℕ)
    (P : CoreGlobalFiniteInput ts e c) : CoreGlobalFiniteAlphabet ts e c :=
  ⟨boundedCoreMetadata ts P.val.2 e c P.property.2.1 P.property.2.2,
    actualAdaptiveRowRecord ts (globalPairRowCoordinates ts)
      (metadataCut ts (boundedCoreMetadata ts P.val.2 e c P.property.2.1 P.property.2.2))
      (globalRowRoots ts
        (metadataCut ts (boundedCoreMetadata ts P.val.2 e c P.property.2.1 P.property.2.2)))
      (globalRowEnter ts
        (metadataCut ts (boundedCoreMetadata ts P.val.2 e c P.property.2.1 P.property.2.2)))
      (globalRowRank ts
        (metadataCut ts (boundedCoreMetadata ts P.val.2 e c P.property.2.1 P.property.2.2)))
      P.val.2 (metadataCut_boundedCoreMetadata ts P.val.2 e c
        P.property.2.1 P.property.2.2).symm⟩

/-- Look up a source-root seed in a common original-row alphabet. -/
noncomputable def coreGlobalRootSeed {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (e c : ℕ)
    (R : CoreGlobalFiniteAlphabet ts e c) (b : SquareOccurrence (Shapes ts)) :
    Option (FourierSlotOccurrence (Shapes ts)) :=
  if hb : b ∈ globalRowRoots ts (metadataCut ts R.1) then some (R.2.1 ⟨b, hb⟩) else none

/-- The adaptive stream has a nondependent list alphabet, even when its
fixed vector length depends on the literal metadata cut. -/
def coreGlobalStream {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) (e c : ℕ)
    (R : CoreGlobalFiniteAlphabet ts e c) : List (Fin 6) := R.2.2.val

/-- Equal global codes supply all actual source-root seeds and the same
adaptive stream on a common, metadata-determined source forest. -/
theorem coreGlobalFiniteEncode_injective {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (e c : ℕ) :
    Function.Injective (coreGlobalFiniteEncode ts e c) := by
  intro P Q hcode
  let Rp := boundedCoreMetadata ts P.val.2 e c P.property.2.1 P.property.2.2
  let Rq := boundedCoreMetadata ts Q.val.2 e c Q.property.2.1 Q.property.2.2
  have hR : Rp = Rq := congrArg Sigma.fst hcode
  let D := metadataCut ts Rp
  have hcut : metadataCut ts Rp = metadataCut ts Rq := congrArg (metadataCut ts) hR
  have hD : mateVertexCuts ts P.val.2 = D :=
    (metadataCut_boundedCoreMetadata ts P.val.2 e c P.property.2.1 P.property.2.2).symm
  have hDq0 : mateVertexCuts ts Q.val.2 = metadataCut ts Rq :=
    (metadataCut_boundedCoreMetadata ts Q.val.2 e c Q.property.2.1 Q.property.2.2).symm
  have hDq : mateVertexCuts ts Q.val.2 = D := hDq0.trans hcut.symm
  have hseed : ∀ b ∈ globalRowRoots ts D,
      P.val.2.mate (rowFiberSlot ts b (globalRowEnter ts D b)) =
        Q.val.2.mate (rowFiberSlot ts b (globalRowEnter ts D b)) := by
    intro b hb
    have hh := congrArg (fun R : CoreGlobalFiniteAlphabet ts e c =>
      coreGlobalRootSeed ts e c R b) hcode
    change (if _h : b ∈ globalRowRoots ts (metadataCut ts Rp) then
        some (P.val.2.mate (rowFiberSlot ts b (globalRowEnter ts (metadataCut ts Rp) b)))
      else none) =
      (if _h : b ∈ globalRowRoots ts (metadataCut ts Rq) then
        some (Q.val.2.mate (rowFiberSlot ts b (globalRowEnter ts (metadataCut ts Rq) b)))
      else none) at hh
    rw [← hcut] at hh
    split_ifs at hh with hmem
    · exact Option.some.inj hh
    · exact (hmem hb).elim
  have hstream :
      actualAdaptivePairStream ts (globalPairRowCoordinates ts) (regularRowsOfCut ts D)
          (globalRowEnter ts D) (globalRowRank ts D) P.val.2
          (regularRowsOfCut_regular ts D P.val.2 hD) =
        actualAdaptivePairStream ts (globalPairRowCoordinates ts) (regularRowsOfCut ts D)
          (globalRowEnter ts D) (globalRowRank ts D) Q.val.2
          (regularRowsOfCut_regular ts D Q.val.2 hDq) := by
    have hh := congrArg (coreGlobalStream ts e c) hcode
    change
      actualAdaptivePairStream ts (globalPairRowCoordinates ts)
          (regularRowsOfCut ts (metadataCut ts Rp))
          (globalRowEnter ts (metadataCut ts Rp)) (globalRowRank ts (metadataCut ts Rp))
          P.val.2 (regularRowsOfCut_regular ts (metadataCut ts Rp) P.val.2 hD) =
        actualAdaptivePairStream ts (globalPairRowCoordinates ts)
          (regularRowsOfCut ts (metadataCut ts Rq))
          (globalRowEnter ts (metadataCut ts Rq)) (globalRowRank ts (metadataCut ts Rq))
          Q.val.2 (regularRowsOfCut_regular ts (metadataCut ts Rq) Q.val.2 hDq0) at hh
    have htransport (D₁ D₂ : Finset (Vertex ts)) (h₁ : mateVertexCuts ts Q.val.2 = D₁)
        (h₂ : mateVertexCuts ts Q.val.2 = D₂) (heq : D₁ = D₂) :
        actualAdaptivePairStream ts (globalPairRowCoordinates ts) (regularRowsOfCut ts D₁)
            (globalRowEnter ts D₁) (globalRowRank ts D₁) Q.val.2
            (regularRowsOfCut_regular ts D₁ Q.val.2 h₁) =
          actualAdaptivePairStream ts (globalPairRowCoordinates ts) (regularRowsOfCut ts D₂)
            (globalRowEnter ts D₂) (globalRowRank ts D₂) Q.val.2
            (regularRowsOfCut_regular ts D₂ Q.val.2 h₂) := by
      cases heq
      rfl
    exact hh.trans (htransport _ D hDq0 hDq hcut.symm)
  have hall := globalRowForest_stream_determines_mates ts (globalPairRowCoordinates ts) D
    P.property.1 Q.property.1 P.val.2 Q.val.2 hD hDq hseed hstream
  have hregular : ∀ b, RegularSquare ts P.val.1 b → ∀ s : RowFiber ts b,
      P.val.2.mate (rowFiberSlot ts b s) = Q.val.2.mate (rowFiberSlot ts b s) := by
    intro b hb s
    have hbD : (.inl b : Vertex ts) ∉ D := by
      rw [← hD]
      exact (square_not_mem_mateVertexCuts_iff ts P.val.2 b).mpr hb
    exact hall b hbD s
  apply Subtype.ext
  exact patternWick_eq_of_boundedCoreMetadata_and_regular_rows ts
    P.property.1 Q.property.1 P.val.2 Q.val.2 e c
    P.property.2.1 Q.property.2.1 P.property.2.2 Q.property.2.2 hR hregular

theorem coreGlobalFiniteInput_finite {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (e c : ℕ) :
    Finite (CoreGlobalFiniteInput ts e c) :=
  Finite.of_injective (coreGlobalFiniteEncode ts e c) (coreGlobalFiniteEncode_injective ts e c)

/-- Every metadata cut has the same mixed square/circle component bound;
there is no need to count a second independent literal cut. -/
theorem metadataCut_globalRowRoots_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hk : 0 < k) {e c : ℕ}
    (R : BoundedCoreMetadata ts e c) :
    (globalRowRoots ts (metadataCut ts R)).card ≤ 1 + 4 * e + 2 * c := by
  have hr := globalRowRoots_card_le_components ts (metadataCut ts R)
  have hc := cut_component_card_le_mixed ts hk (metadataCut ts R)
  have he := metadataCut_toLeft_card_le ts R
  have hcircle := metadataCut_toRight_card_le ts R
  change (globalRowRoots ts (metadataCut ts R)).card ≤
    Nat.card (TraceCut.Component (Adjacent ts) (adjacent_symm ts) (metadataCut ts R)) at hr
  omega

theorem regularRowsOfCut_card_le_total_rows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    (regularRowsOfCut ts D).card ≤ Nat.card (SquareOccurrence (Shapes ts)) := by
  simpa only [Nat.card_eq_fintype_card] using Finset.card_le_univ (regularRowsOfCut ts D)

/-- A uniform bound for every metadata-dependent row alphabet. It keeps
only one local code per row pair and one actual target slot per source root. -/
theorem metadataCut_adaptiveRowAlphabet_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hk : 0 < k) {e c : ℕ}
    (R : BoundedCoreMetadata ts e c) :
    Nat.card (AdaptiveRowAlphabet ts (metadataCut ts R)
      (globalRowRoots ts (metadataCut ts R))) ≤
      (max 1 (Nat.card (FourierSlotOccurrence (Shapes ts)))) ^ (1 + 4 * e + 2 * c) *
        6 ^ (Nat.card (SquareOccurrence (Shapes ts)) / 2) := by
  rw [adaptiveRowAlphabet_card]
  have hroot := metadataCut_globalRowRoots_card_le ts hk R
  have hrows := regularRowsOfCut_card_le_total_rows ts (metadataCut ts R)
  apply Nat.mul_le_mul
  · exact (Nat.pow_le_pow_left (le_max_right 1 _) _).trans
      (Nat.pow_le_pow_right (le_max_left 1 _) hroot)
  · apply Nat.pow_le_pow_right (by omega : 1 ≤ 6)
    omega

/-- The global finite alphabet counts metadata once, then the row alphabet
in the cut determined by that metadata. -/
theorem coreGlobalFiniteAlphabet_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hk : 0 < k) (e c : ℕ) :
    Nat.card (CoreGlobalFiniteAlphabet ts e c) ≤
      Nat.card (BoundedCoreMetadata ts e c) *
        (max 1 (Nat.card (FourierSlotOccurrence (Shapes ts)))) ^ (1 + 4 * e + 2 * c) *
        6 ^ (Nat.card (SquareOccurrence (Shapes ts)) / 2) := by
  classical
  let : Fintype (BoundedCoreMetadata ts e c) := Fintype.ofFinite _
  calc
    _ = ∑ R : BoundedCoreMetadata ts e c,
        Nat.card (AdaptiveRowAlphabet ts (metadataCut ts R)
          (globalRowRoots ts (metadataCut ts R))) := Nat.card_sigma
    _ ≤ ∑ _R : BoundedCoreMetadata ts e c,
        (max 1 (Nat.card (FourierSlotOccurrence (Shapes ts)))) ^ (1 + 4 * e + 2 * c) *
          6 ^ (Nat.card (SquareOccurrence (Shapes ts)) / 2) :=
      Finset.sum_le_sum (fun R _ => metadataCut_adaptiveRowAlphabet_card_le ts hk R)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      exact (Nat.mul_assoc _ _ _).symm

/-- Actual complete core inputs satisfy the same explicit unweighted bound. -/
theorem coreGlobalFiniteInput_card_le_metadata_rows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hk : 0 < k) (e c : ℕ) :
    Nat.card (CoreGlobalFiniteInput ts e c) ≤
      Nat.card (BoundedCoreMetadata ts e c) *
        (max 1 (Nat.card (FourierSlotOccurrence (Shapes ts)))) ^ (1 + 4 * e + 2 * c) *
        6 ^ (Nat.card (SquareOccurrence (Shapes ts)) / 2) :=
  (Nat.card_le_card_of_injective (coreGlobalFiniteEncode ts e c)
    (coreGlobalFiniteEncode_injective ts e c)).trans
      (coreGlobalFiniteAlphabet_card_le ts hk e c)

theorem coreGlobalFiniteInput_card_le_total_cost {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hk : 0 < k) (e c : ℕ) :
    Nat.card (CoreGlobalFiniteInput ts e c) ≤
      (((e + 1) * (max 1 (∑ i, (ts i).cost)) ^ (2 * e) *
          (max 1 (4 * e)) ^ (2 * e)) *
        ((c + 1) * (max 1 (2 * ∑ i, (ts i).cost)) ^ (2 * c))) *
        (max 1 (4 * ∑ i, (ts i).cost)) ^ (1 + 4 * e + 2 * c) *
        6 ^ ((∑ i, (ts i).cost) / 2) := by
  have h := (coreGlobalFiniteInput_card_le_metadata_rows ts hk e c).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (boundedCoreMetadata_card_le ts e c)))
  simpa only [original_slot_card_eq_four_total_cost, square_occurrence_card_eq_total_cost] using h

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `greedy_finite_encoding` -/

section

/-!
# The actual positive-deficit greedy core in the global finite alphabet

The checked greedy core supplies its no-adjacent-peak certificate and the
exceptional support bounds internally. Its unchanged original deficit pays
for every metadata support and source-root seed. The resulting bound is an
unweighted count of actual complete core overlap/Wick inputs.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def greedyCoreGlobalFiniteInput {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hk : 0 < k) (hδ : 0 < dimensionDeficit ts p)
    (W : OverlapWickWitness (greedyActualPeakCore d k ts p h).pattern) :
    CoreGlobalFiniteInput (fun i => ts ((greedyActualPeakCore d k ts p h).keep i))
      (6 * (dimensionDeficit ts p).toNat) (36 * (dimensionDeficit ts p).toNat) := by
  let r := greedyActualPeakCore d k ts p h
  refine ⟨⟨r.pattern, W⟩,
    greedyActualPeakCore_noAdjacentFR_of_positive_deficit ts d p h hk hδ, ?_, ?_⟩
  · have he := exceptionalSquareOccurrences_card_le_six_deficit_toNat
      (fun i => ts (r.keep i)) d r.pattern r.moment_ne_zero
    rw [r.deficit_eq] at he
    exact he
  · exact greedy_core_expandedCircleCuts_card_le_thirty_six_deficit ts d p h hδ W

/-- The uniform metadata-dependent source-root exponent is at most `97δ`
in the positive-deficit branch. No extra cut or source-count certificate is
assumed. The remaining exponential uses the actual retained core cost. -/
theorem greedyCoreGlobalFiniteInput_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hk : 0 < k) (hδ : 0 < dimensionDeficit ts p) :
    Nat.card (CoreGlobalFiniteInput
      (fun i => ts ((greedyActualPeakCore d k ts p h).keep i))
      (6 * (dimensionDeficit ts p).toNat) (36 * (dimensionDeficit ts p).toNat)) ≤
      (((6 * (dimensionDeficit ts p).toNat + 1) *
          (max 1 (∑ i, (ts ((greedyActualPeakCore d k ts p h).keep i)).cost)) ^
            (12 * (dimensionDeficit ts p).toNat) *
          (max 1 (24 * (dimensionDeficit ts p).toNat)) ^
            (12 * (dimensionDeficit ts p).toNat)) *
        ((36 * (dimensionDeficit ts p).toNat + 1) *
          (max 1 (2 * ∑ i, (ts ((greedyActualPeakCore d k ts p h).keep i)).cost)) ^
            (72 * (dimensionDeficit ts p).toNat))) *
        (max 1 (4 * ∑ i, (ts ((greedyActualPeakCore d k ts p h).keep i)).cost)) ^
          (97 * (dimensionDeficit ts p).toNat) *
        6 ^ ((∑ i, (ts ((greedyActualPeakCore d k ts p h).keep i)).cost) / 2) := by
  let r := greedyActualPeakCore d k ts p h
  let u := fun i => ts (r.keep i)
  let δ := (dimensionDeficit ts p).toNat
  have hr : 0 < r.arity := greedyActualPeakCore_arity_pos d k ts p h hk
  have hδn : 1 ≤ δ := by dsimp only [δ]; omega
  have hexp : 1 + 4 * (6 * δ) + 2 * (36 * δ) ≤ 97 * δ := by omega
  have hseed : (max 1 (4 * ∑ i, (u i).cost)) ^ (1 + 4 * (6 * δ) + 2 * (36 * δ)) ≤
      (max 1 (4 * ∑ i, (u i).cost)) ^ (97 * δ) :=
    Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)) hexp
  have hbase := coreGlobalFiniteInput_card_le_total_cost u hr (6 * δ) (36 * δ)
  have hbound := hbase.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hseed))
  simpa only [← Nat.mul_assoc] using hbound

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
