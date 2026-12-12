import graph.sharp.actual
import graph.reference.supported_streams
import graph.reference.joint_degree
import graph.reference.last_word_faithfulness
import graph.reference.last_actual_faithfulness
import graph.reference.direction_context

/-!
# Actual

This module collects the following parts, each in its own section:

- `actual_core_input`: General actual supported reference inputs without an FR stopping restriction
- `actual_stream_encoding`: The actual reference streams in the finite sharp weighted alphabet
- `actual_joint_metadata`: A literal finite joint metadata writer for actual supported inputs
- `actual_stream_weight`: Literal projections and exact weight of the actual reference alphabet
- `actual_joint_faithfulness`: Faithfulness of the actual joint metadata and supported stream code
- `actual_minimal_injection`: Actual injection on the minimal marked source fibers
- `actual_weighted_fiber`: Actual weighted minimal-fiber mass is bounded by the sharp code mass
-/

/-! ## `actual_core_input` -/

section

/-! # General actual supported reference inputs without an FR stopping restriction

The LAST parser and its unmatched-cost allocation work before greedy FR
cancellation. Its input therefore records every actual nonzero pattern/Wick
pair of a fixed step word and deficit, including adjacent F/R positions.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative

abbrev ActualReferenceCoreInput (f : DerivationTree →₀ ℝ) (k d δ : ℕ)
    (word : Fin k → Bool × Bool) :=
  Σ ts : Fin k → f.support,
    {P : PatternWickWitness (Shapes (fun i => (ts i).val)) //
      overlapMoment d P.1 ≠ 0 ∧ word = blockFRWord P.1 ∧
        dimensionDeficit (fun i => (ts i).val) P.1 = (δ : ℤ)}

noncomputable instance actualReferenceCoreInputFintype (f : DerivationTree →₀ ℝ)
    (k d δ : ℕ) (word : Fin k → Bool × Bool) : Fintype (ActualReferenceCoreInput f k d δ word) :=
  Fintype.ofFinite _

namespace ActualReferenceCoreInput
abbrev trees {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualReferenceCoreInput f k d δ word) : Fin k → DerivationTree := fun i => (X.1 i).val
abbrev pattern {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualReferenceCoreInput f k d δ word) : TraceOverlapPattern (Shapes X.trees) := X.2.val.1
abbrev witness {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualReferenceCoreInput f k d δ word) : OverlapWickWitness X.pattern := X.2.val.2
abbrev nonzero {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualReferenceCoreInput f k d δ word) : overlapMoment d X.pattern ≠ 0 := X.2.property.1
abbrev word_eq {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualReferenceCoreInput f k d δ word) : word = blockFRWord X.pattern := X.2.property.2.1
abbrev deficit_eq {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualReferenceCoreInput f k d δ word) : dimensionDeficit X.trees X.pattern = (δ : ℤ) :=
  X.2.property.2.2
abbrev supported (f : DerivationTree →₀ ℝ) {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualReferenceCoreInput f k d δ word) : ∀ i, X.trees i ∈ f.support := fun i => (X.1 i).property

theorem deficit_nat {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualReferenceCoreInput f k d δ word) : (dimensionDeficit X.trees X.pattern).toNat = δ := by
  rw [X.deficit_eq]
  simp
end ActualReferenceCoreInput

noncomputable def actualReferenceInputWeight {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (m : ℕ) (X : ActualReferenceCoreInput f k d δ word) : ℝ :=
  (∏ i, |f (X.trees i)|) * actualWickLabelFactor X.trees d m X.pattern

noncomputable def ActualSharpCoreInput.toReference {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualSharpCoreInput f k d δ word) :
    ActualReferenceCoreInput f k d δ word :=
  ⟨X.1,⟨X.2.val,X.nonzero,X.2.property.2.2.1,X.deficit_eq⟩⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `actual_stream_encoding` -/

section

/-! # The actual reference streams in the finite sharp weighted alphabet

This constructs the real supported covariance and unmatched words, with
binary padding paid by unmatched cost and ternary padding paid by actual
exceptional/reference owners. The finite sparse metadata value is supplied
separately by its literal encoder; no decoder or counting bound is assumed.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open Quantitative CostConstrainedWords

namespace ActualReferenceCoreInput

noncomputable abbrev referenceRun {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word) :=
  actualReferenceLastTreeRun X.trees d X.pattern X.nonzero X.witness

noncomputable def referencePairCount {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word) : Fin (k / 2 + 1) :=
  ⟨X.referenceRun.compact.clean.length,by
    have hh := actualReferenceLastTreeRun_word_arity X.trees d X.pattern X.nonzero X.witness
    change 2 * X.referenceRun.compact.clean.length + X.referenceRun.trees.length = k at hh
    omega⟩

theorem reference_ordinary_length {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word) :
    X.referenceRun.trees.length = k - 2 * X.referencePairCount.val := by
  have hh := actualReferenceLastTreeRun_word_arity X.trees d X.pattern X.nonzero X.witness
  change 2 * X.referencePairCount.val + X.referenceRun.trees.length = k at hh
  omega

noncomputable def referenceCleanWord {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word) :
    Fin X.referencePairCount.val → SupportedCleanPairPayload f :=
  actualReferenceSupportedCleanWord X.trees d X.pattern X.nonzero X.witness f (X.supported f)

noncomputable def referenceOrdinaryWord {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word) :
    Fin (k - 2 * X.referencePairCount.val) → f.support :=
  fun i => actualReferenceSupportedOrdinaryWord X.trees d X.pattern X.nonzero X.witness f (X.supported f)
    ⟨i.val,by rw [X.reference_ordinary_length]; exact i.isLt⟩

theorem referenceOrdinaryWord_ofFn {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word) :
    List.ofFn (fun i => (X.referenceOrdinaryWord i).val) = X.referenceRun.trees := by
  apply List.ext_getElem
  · simp only [List.length_ofFn]
    exact X.reference_ordinary_length.symm
  · intro i hi hj
    simp only [List.getElem_ofFn,referenceOrdinaryWord,actualReferenceSupportedOrdinaryWord,List.get_eq_getElem]

noncomputable def referenceOrdinaryCost {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word) : ℕ :=
  ∑ i, ((X.referenceOrdinaryWord i).val).cost

theorem referenceOrdinaryCost_eq {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word) :
    X.referenceOrdinaryCost = (X.referenceRun.trees.map DerivationTree.cost).sum := by
  have hh := congrArg (fun L : List DerivationTree => (L.map DerivationTree.cost).sum)
    X.referenceOrdinaryWord_ofFn
  simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_def,referenceOrdinaryCost] using hh

theorem referenceOrdinaryCost_le_costCap {f : DerivationTree →₀ ℝ} {k d δ T : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) :
    X.referenceOrdinaryCost ≤ actualSharpCostCap k T δ := by
  have hdef : X.referenceOrdinaryCost ≤ 28 * T * δ := by
    rw [X.referenceOrdinaryCost_eq,actualReferenceLastTreeRun_trees_cost]
    have hh := cleanUnpairedPositions_cost_le_twenty_eight_deficit X.trees d X.pattern X.nonzero
      (fun i => hcost _ (X.1 i).property)
    rw [X.deficit_eq] at hh
    exact_mod_cast hh
  have harity : X.referenceOrdinaryCost ≤ k * T := by
    calc
      _ ≤ ∑ _i : Fin (k - 2 * X.referencePairCount.val), T := by
        apply Finset.sum_le_sum
        intro i _
        exact hcost _ (X.referenceOrdinaryWord i).property
      _ = (k - 2 * X.referencePairCount.val) * T := by simp
      _ ≤ k * T := Nat.mul_le_mul_right T (Nat.sub_le _ _)
  exact Nat.le_min.mpr ⟨hdef,harity⟩

theorem referencePrimary_le_half_cost {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word) :
    X.referenceRun.compact.primary.length ≤ X.referenceOrdinaryCost / 2 := by
  have hh := actualReferenceLastTreeRun_primary_cost_le X.trees d X.pattern X.nonzero X.witness
  change 2 * X.referenceRun.compact.primary.length ≤ (X.referenceRun.trees.map DerivationTree.cost).sum at hh
  rw [X.referenceOrdinaryCost_eq]
  omega

noncomputable def referencePrimaryWord {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word) :
    Fin (X.referenceOrdinaryCost / 2) → Fin 2 :=
  paddedSymbolWord 0 X.referenceRun.compact.primary _ X.referencePrimary_le_half_cost

theorem referenceSecondary_le {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word) :
    X.referenceRun.compact.secondary.length ≤ 56 * δ := by
  have hs := actualReferenceLastTreeRun_secondary_le X.trees d X.pattern X.nonzero X.witness
  have he := exceptionalSquareOccurrences_card_le_six_deficit X.trees d X.pattern X.nonzero
  have hc := middleStepCircleOccurrences_card_le_four_deficit X.trees d X.pattern X.nonzero
  have hw := middleStepWeight_le_four_deficit X.trees d X.pattern X.nonzero
  have hr := referenceSlots_card_le_middle_surplus X.trees d X.pattern X.nonzero
  rw [X.deficit_eq] at he hc hw
  have hsZ : ((X.referenceRun.compact.secondary.length : ℕ) : ℤ) ≤
      4 * ((exceptionalSquareOccurrences X.pattern).card : ℤ) +
        4 * ((criticalReferenceSlots X.pattern).card : ℤ) := by exact_mod_cast hs
  omega

noncomputable def referenceSecondaryWord {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word) : Fin (56 * δ) → Fin 3 :=
  paddedSymbolWord 0 X.referenceRun.compact.secondary _ X.referenceSecondary_le

end ActualReferenceCoreInput

abbrev ActualReferenceStreamAlphabet (f : DerivationTree →₀ ℝ) (k T δ : ℕ) (M : Type*) :=
  Σ p : Fin (k / 2 + 1),
    SharpCleanAlphabet f p.val (k - 2 * p.val) (actualSharpCostCap k T δ) (M × (Fin (56 * δ) → Fin 3))

noncomputable def encodeActualReferenceStreams {f : DerivationTree →₀ ℝ} {k d δ T : ℕ}
    {word : Fin k → Bool × Bool} {M : Type*}
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (X : ActualReferenceCoreInput f k d δ word) (metadataValue : M) :
    ActualReferenceStreamAlphabet f k T δ M :=
  ⟨X.referencePairCount,X.referenceCleanWord,
    ⟨⟨X.referenceOrdinaryWord,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,X.referenceOrdinaryCost_le_costCap hcost⟩⟩,
      (metadataValue,X.referenceSecondaryWord),X.referencePrimaryWord⟩⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `actual_joint_metadata` -/

section

/-! # A literal finite joint metadata writer for actual supported inputs

The initial dictionary and exact reference cut determine the finite direction
embedding. Exceptional packets and saved target slots use the universal raw
readers. Only exponential direction storage is added to the sharp address
powers of the joint packet.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative

noncomputable def referenceMiddleBlocks {k : ℕ} (word : Fin k → Bool × Bool) : Finset (Fin k) :=
  Finset.univ.filter (fun i => word i = (false,false))

namespace ActualReferenceCoreInput

theorem referenceMiddleBlocks_iff {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word) (i : Fin k) :
    i ∈ referenceMiddleBlocks word ↔ MiddleBlockStep X.pattern i := by
  rw [referenceMiddleBlocks,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,X.word_eq,blockFRWord,
    Prod.mk.injEq,decide_eq_false_iff_not,MiddleBlockStep]

theorem referenceMiddleBlocks_initialized {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word) :
    referenceMiddleBlocks word ⊆ initialReferenceTreeBlocks X.trees X.witness := by
  intro i hi
  exact middle_block_mem_initialReferenceTreeBlocks X.trees d X.nonzero X.witness i
    ((X.referenceMiddleBlocks_iff i).mp hi)

theorem referenceDirectionCapacity_le {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word)
    (fallback : DerivationTree) :
    dictionaryDirectionCapacity (initialReferenceDictionary X.trees X.witness fallback)
      (referenceMiddleBlocks word) (prefixRawCuts X.trees (referenceVertexCuts X.trees X.witness)) ≤
        450*δ := by
  have hh := dictionaryDirectionCapacity_le_actual X.trees
    (initialReferenceDictionary X.trees X.witness fallback) (referenceMiddleBlocks word)
    (prefixRawCuts X.trees (referenceVertexCuts X.trees X.witness)) X.witness
    (fun i hi => initialReferenceDictionary_at_known X.trees X.witness fallback i
      (X.referenceMiddleBlocks_initialized hi)) (fun _ => rfl)
  have hset : referenceMiddleBlocks word = Finset.univ.filter (MiddleBlockStep X.pattern) := by
    ext i
    simp only [X.referenceMiddleBlocks_iff i,Finset.mem_filter,Finset.mem_univ,true_and]
  have hS : (referenceMiddleBlocks word).card ≤ 2*δ := by
    have hs := middleStepCount_le_twice_deficit X.trees d X.pattern X.nonzero
    rw [X.deficit_eq] at hs
    rw [hset]
    change middleStepCount X.pattern ≤ 2*δ
    exact_mod_cast hs
  have he := exceptionalSquareOccurrences_card_le_six_deficit X.trees d X.pattern X.nonzero
  have hc := middleStepCircleOccurrences_card_le_four_deficit X.trees d X.pattern X.nonzero
  have hw := middleStepWeight_le_four_deficit X.trees d X.pattern X.nonzero
  have hr := referenceSlots_card_le_middle_surplus X.trees d X.pattern X.nonzero
  rw [X.deficit_eq] at he hc hw
  have heN : (exceptionalSquareOccurrences X.pattern).card ≤ 6*δ := by exact_mod_cast he
  have hrN : (criticalReferenceSlots X.pattern).card ≤ 8*δ := by omega
  omega

noncomputable def referenceDirectionCode {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word)
    (fallback : DerivationTree) : Fin (450*δ) → Bool :=
  actualFiniteReferenceDirectionCode X.trees (initialReferenceDictionary X.trees X.witness fallback)
    (referenceMiddleBlocks word) (prefixRawCuts X.trees (referenceVertexCuts X.trees X.witness))
    X.witness
    (fun i hi => initialReferenceDictionary_at_known X.trees X.witness fallback i
      (X.referenceMiddleBlocks_initialized hi)) (fun _ => rfl) (450*δ)
    (X.referenceDirectionCapacity_le fallback)

noncomputable def referenceJointMetadata {f : DerivationTree →₀ ℝ} {k d δ Dv M R : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (fallback : DerivationTree)
    (e : Fin M ≃ middleOccurrences X.pattern.square Sigma.fst)
    (refs : Fin R ≃ criticalReferenceSlots X.pattern) :
    JointRowPartition.JointReferenceSparseAlphabet M (referenceRowPoolSize k Dv) R
      (referenceSlotPoolSize k Dv) (450*δ) :=
  JointRowPartition.actualJointReferenceSparseRecord X.trees X.pattern e rfl
    (referenceRowAddress X.trees (fun i => hvertex _ (X.1 i).property)) X.witness refs
    (referenceSlotAddress X.trees (fun i => hvertex _ (X.1 i).property)) (X.referenceDirectionCode fallback)

end ActualReferenceCoreInput

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `actual_stream_weight` -/

section

/-! # Literal projections and exact weight of the actual reference alphabet

The clean payload mass is one covariance. Binary symbols are paid by the
actual unmatched cost; finite sparse metadata and ternary symbols contribute
only their finite alphabet multiplicity in the later injection sum.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open Quantitative CostConstrainedWords ProperOrbitCoefficientMass

noncomputable def referenceStreamCleanList {f : DerivationTree →₀ ℝ} {k T δ : ℕ} {M : Type*}
    (z : ActualReferenceStreamAlphabet f k T δ M) : List NormalizedTreeCleanPacket :=
  List.ofFn (fun i => forgetSupportedCleanPacket (z.2.1 i))

noncomputable def referenceStreamOrdinaryList {f : DerivationTree →₀ ℝ} {k T δ : ℕ} {M : Type*}
    (z : ActualReferenceStreamAlphabet f k T δ M) : List DerivationTree :=
  List.ofFn (fun i => (z.2.2.1.val i).val)

noncomputable def referenceStreamPrimaryList {f : DerivationTree →₀ ℝ} {k T δ : ℕ} {M : Type*}
    (z : ActualReferenceStreamAlphabet f k T δ M) : List (Fin 2) := List.ofFn z.2.2.2.2

noncomputable def referenceStreamSecondaryList {f : DerivationTree →₀ ℝ} {k T δ : ℕ} {M : Type*}
    (z : ActualReferenceStreamAlphabet f k T δ M) : List (Fin 3) := List.ofFn z.2.2.2.1.2

noncomputable def referenceStreamMetadata {f : DerivationTree →₀ ℝ} {k T δ : ℕ} {M : Type*}
    (z : ActualReferenceStreamAlphabet f k T δ M) : M := z.2.2.2.1.1

theorem encodeActualReferenceStreams_cleanList {f : DerivationTree →₀ ℝ} {k d δ T : ℕ}
    {word : Fin k → Bool × Bool} {M : Type*}
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (X : ActualReferenceCoreInput f k d δ word) (metadataValue : M) :
    referenceStreamCleanList (encodeActualReferenceStreams hcost X metadataValue) =
      X.referenceRun.compact.clean.map normalizeTreeCleanPacket :=
  actualReferenceSupportedCleanWord_ofFn X.trees d X.pattern X.nonzero X.witness f (X.supported f)

theorem encodeActualReferenceStreams_ordinaryList {f : DerivationTree →₀ ℝ} {k d δ T : ℕ}
    {word : Fin k → Bool × Bool} {M : Type*}
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (X : ActualReferenceCoreInput f k d δ word) (metadataValue : M) :
    referenceStreamOrdinaryList (encodeActualReferenceStreams hcost X metadataValue) = X.referenceRun.trees :=
  X.referenceOrdinaryWord_ofFn

theorem encodeActualReferenceStreams_primaryList {f : DerivationTree →₀ ℝ} {k d δ T : ℕ}
    {word : Fin k → Bool × Bool} {M : Type*}
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (X : ActualReferenceCoreInput f k d δ word) (metadataValue : M) :
    referenceStreamPrimaryList (encodeActualReferenceStreams hcost X metadataValue) =
      X.referenceRun.compact.primary ++
        List.replicate (X.referenceOrdinaryCost / 2 - X.referenceRun.compact.primary.length) 0 :=
  paddedSymbolWord_ofFn 0 _ _ X.referencePrimary_le_half_cost

theorem encodeActualReferenceStreams_secondaryList {f : DerivationTree →₀ ℝ} {k d δ T : ℕ}
    {word : Fin k → Bool × Bool} {M : Type*}
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (X : ActualReferenceCoreInput f k d δ word) (metadataValue : M) :
    referenceStreamSecondaryList (encodeActualReferenceStreams hcost X metadataValue) =
      X.referenceRun.compact.secondary ++ List.replicate (56 * δ - X.referenceRun.compact.secondary.length) 0 :=
  paddedSymbolWord_ofFn 0 _ _ X.referenceSecondary_le

@[simp] theorem encodeActualReferenceStreams_metadata {f : DerivationTree →₀ ℝ} {k d δ T : ℕ}
    {word : Fin k → Bool × Bool} {M : Type*}
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (X : ActualReferenceCoreInput f k d δ word) (metadataValue : M) :
    referenceStreamMetadata (encodeActualReferenceStreams hcost X metadataValue) = metadataValue := rfl

noncomputable def actualReferenceStreamWeight (f : DerivationTree →₀ ℝ) (γ : ℝ)
    {k T δ : ℕ} {M : Type*} (z : ActualReferenceStreamAlphabet f k T δ M) : ℝ :=
  sharpCleanAlphabetWeight f γ z.2

private theorem reference_ordinary_word_weight {f : DerivationTree →₀ ℝ}
    {k d δ : ℕ} {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    discountedWord ρ f X.referenceOrdinaryWord = extractedOrdinaryWordWeight ρ f X.referenceRun.trees := by
  have hp := congrArg (fun L : List DerivationTree => (L.map (fun t => |f t|)).prod)
    X.referenceOrdinaryWord_ofFn
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_def] at hp
  rw [discountedWord_eq_cost_factor hρ]
  change (∏ i, |f (X.referenceOrdinaryWord i).val|) * Real.sqrt (ρ^X.referenceOrdinaryCost) = _
  unfold extractedOrdinaryWordWeight
  rw [hp,X.referenceOrdinaryCost_eq]

theorem actualReferenceStreamWeight_encode {f : DerivationTree →₀ ℝ}
    {k d δ T : ℕ} {word : Fin k → Bool × Bool} {M : Type*}
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (X : ActualReferenceCoreInput f k d δ word) (metadataValue : M)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    actualReferenceStreamWeight f γ (encodeActualReferenceStreams hcost X metadataValue) =
      (((X.referenceRun.compact.clean.map normalizeTreeCleanPacket).map
        (normalizedCleanPacketWeight (γ/2) f)).prod) *
        extractedOrdinaryWordWeight (γ/2) f X.referenceRun.trees := by
  have hc : cleanPayloadWordWeight f γ X.referencePairCount.val X.referenceCleanWord =
      (((X.referenceRun.compact.clean.map normalizeTreeCleanPacket).map
        (normalizedCleanPacketWeight (γ/2) f)).prod) :=
    actualReferenceSupportedCleanWord_weight X.trees d X.pattern X.nonzero X.witness f (X.supported f) γ
  change cleanPayloadWordWeight f γ X.referencePairCount.val X.referenceCleanWord *
    discountedWord (γ/2) f X.referenceOrdinaryWord = _
  rw [hc,reference_ordinary_word_weight X (by linarith : 0 ≤ γ/2)]

theorem actualReferenceInputWeight_le_reference_stream_code {f : DerivationTree →₀ ℝ}
    {k d m δ T : ℕ} {word : Fin k → Bool × Bool} {M : Type*} (hd : 0 < d)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) {γ : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (X : ActualReferenceCoreInput f k d δ word) (metadataValue : M) :
    actualReferenceInputWeight m X ≤ ((d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ) *
      actualReferenceStreamWeight f γ (encodeActualReferenceStreams hcost X metadataValue) := by
  have hb := actualWickCoefficientWeight_le_referenceLast_extracted_streams X.trees hd X.pattern X.nonzero
    X.witness f hcal (by linarith) (by linarith)
  rw [X.deficit_nat] at hb
  have hreal : (dimensionDeficit X.trees X.pattern : ℝ) = (δ : ℝ) := by exact_mod_cast X.deficit_eq
  rw [hreal,Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_natCast] at hb
  rw [actualReferenceStreamWeight_encode hcost X metadataValue (by linarith : 0 ≤ γ)]
  change (∏ i, |f (X.trees i)|) * actualWickLabelFactor X.trees d m X.pattern ≤ _
  convert hb using 1
  ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `actual_joint_faithfulness` -/

section

/-! # Faithfulness of the actual joint metadata and supported stream code

On a common raw middle/reference source fiber, equal literal finite codes
recover the initial dictionary, common finite direction embedding and exact
cut. The derived parser record then recovers the varying tree word and
regular mates. No decoder, mode, or entering-image premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative JointRowPartition

theorem encodeActualReferenceJointStreams_word_and_mates
    {f : DerivationTree →₀ ℝ} {k d δ Dv T M R : ℕ} {word : Fin k → Bool × Bool}
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    (X Y : ActualReferenceCoreInput f k d δ word)
    (ep : Fin M ≃ middleOccurrences X.pattern.square Sigma.fst)
    (eq : Fin M ≃ middleOccurrences Y.pattern.square Sigma.fst)
    (rp : Fin R ≃ criticalReferenceSlots X.pattern) (rq : Fin R ≃ criticalReferenceSlots Y.pattern)
    (hmiddle : ∀ i, rawRow (ep i).val = rawRow (eq i).val)
    (hsource : ∀ r, rawSlot (rp r).val = rawSlot (rq r).val)
    (he : encodeActualReferenceStreams hcost X (X.referenceJointMetadata hvertex fallback ep rp) =
      encodeActualReferenceStreams hcost Y (Y.referenceJointMetadata hvertex fallback eq rq)) :
    X.trees = Y.trees ∧
      ∀ (x : FourierSlotOccurrence (Shapes X.trees)) (y : FourierSlotOccurrence (Shapes Y.trees)),
        rawSlot x = rawSlot y → rawSlot (X.witness.mate x) = rawSlot (Y.witness.mate y) := by
  have hmeta : X.referenceJointMetadata hvertex fallback ep rp =
      Y.referenceJointMetadata hvertex fallback eq rq := by
    simpa only [encodeActualReferenceStreams_metadata] using congrArg referenceStreamMetadata he
  have hclean := congrArg referenceStreamCleanList he
  simp only [encodeActualReferenceStreams_cleanList] at hclean
  have hreads := congrArg referenceStreamOrdinaryList he
  simp only [encodeActualReferenceStreams_ordinaryList] at hreads
  have hprimary := congrArg referenceStreamPrimaryList he
  simp only [encodeActualReferenceStreams_primaryList] at hprimary
  have hsecondary := congrArg referenceStreamSecondaryList he
  simp only [encodeActualReferenceStreams_secondaryList] at hsecondary
  let hsX := fun i => hvertex _ (X.1 i).property
  let hsY := fun i => hvertex _ (Y.1 i).property
  let middle := fun i : Fin M => rawRow (ep i).val
  let source := fun r : Fin R => rawSlot (rp r).val
  have hdata := joint_sparse_record_parser_data X.trees Y.trees X.pattern Y.pattern ep eq rfl rfl
    (referenceRowAddress X.trees hsX) (referenceRowAddress Y.trees hsY) X.witness Y.witness rp rq
    (referenceSlotAddress X.trees hsX) (referenceSlotAddress Y.trees hsY)
    (X.referenceDirectionCode fallback) (Y.referenceDirectionCode fallback)
    middle referenceRowReader source referenceSlotReader (fun _ => rfl) hmiddle
    (referenceRowReader_actual X.trees hsX) (referenceRowReader_actual Y.trees hsY)
    (fun _ => rfl) hsource (referenceSlotReader_actual X.trees hsX)
    (referenceSlotReader_actual Y.trees hsY) hmeta
  have hinit := hdata.1
  have hbytes := initialReferenceTreeBytes_eq_of_actual_ordinary_stream X.trees Y.trees d
    X.pattern Y.pattern X.nonzero Y.nonzero X.witness Y.witness hinit hreads
  let ds := initialReferenceDictionary X.trees X.witness fallback
  let es := initialReferenceDictionary Y.trees Y.witness fallback
  let KP := prefixRawCuts X.trees (referenceVertexCuts X.trees X.witness)
  let KQ := prefixRawCuts Y.trees (referenceVertexCuts Y.trees Y.witness)
  let S := referenceMiddleBlocks word
  have hde : ds = es := initialReferenceDictionary_eq_of_bytes X.trees Y.trees X.witness Y.witness
    fallback hinit hbytes
  have hKL : KP = KQ := funext hdata.2.1
  have hdP : ∀ i ∈ initialReferenceTreeBlocks X.trees X.witness, ds i = X.trees i :=
    initialReferenceDictionary_at_known X.trees X.witness fallback
  have hdQ : ∀ i ∈ initialReferenceTreeBlocks Y.trees Y.witness, ds i = Y.trees i := by
    intro i hi
    rw [hde]
    exact initialReferenceDictionary_at_known Y.trees Y.witness fallback i hi
  have hKP : ∀ i, KP i = prefixRawCuts X.trees (referenceVertexCuts X.trees X.witness) i := fun _ => rfl
  have hKQ : ∀ i, KP i = prefixRawCuts Y.trees (referenceVertexCuts Y.trees Y.witness) i := hdata.2.1
  have hBP : dictionaryDirectionCapacity ds S KP ≤ 450*δ := X.referenceDirectionCapacity_le fallback
  have hdYS : ∀ i ∈ S, es i = Y.trees i := fun i hi =>
    initialReferenceDictionary_at_known Y.trees Y.witness fallback i (Y.referenceMiddleBlocks_initialized hi)
  have hQcontext := actualFiniteReferenceDirectionCode_congr_context Y.trees es ds S KQ KP Y.witness
    hdYS (fun i hi => hdQ i (Y.referenceMiddleBlocks_initialized hi)) (fun _ => rfl) hKQ
    (Y.referenceDirectionCapacity_le fallback) hBP hde.symm hKL.symm
  have hrecord : actualJointReferenceSparseRecord X.trees X.pattern ep rfl
      (referenceRowAddress X.trees hsX) X.witness rp (referenceSlotAddress X.trees hsX)
      (actualFiniteReferenceDirectionCode X.trees ds S KP X.witness
        (fun i hi => hdP i (X.referenceMiddleBlocks_initialized hi)) hKP (450*δ) hBP) =
    actualJointReferenceSparseRecord Y.trees Y.pattern eq rfl
      (referenceRowAddress Y.trees hsY) Y.witness rq (referenceSlotAddress Y.trees hsY)
      (actualFiniteReferenceDirectionCode Y.trees ds S KP Y.witness
        (fun i hi => hdQ i (Y.referenceMiddleBlocks_initialized hi)) hKQ (450*δ) hBP) := by
    change actualJointReferenceSparseRecord X.trees X.pattern ep rfl
      (referenceRowAddress X.trees hsX) X.witness rp (referenceSlotAddress X.trees hsX)
      (X.referenceDirectionCode fallback) = _
    rw [←hQcontext]
    exact hmeta
  have hword : blockFRWord X.pattern = blockFRWord Y.pattern :=
    X.word_eq.symm.trans Y.word_eq
  have hF : ∀ i, FirstBlockStep X.pattern i ↔ FirstBlockStep Y.pattern i := by
    intro i
    exact decide_eq_decide.mp (congrArg (fun w : Fin k → Bool × Bool => (w i).1) hword)
  have hR : ∀ i, LastBlockStep X.pattern i ↔ LastBlockStep Y.pattern i := by
    intro i
    exact decide_eq_decide.mp (congrArg (fun w : Fin k → Bool × Bool => (w i).2) hword)
  have H := referenceLastParserRecord_of_joint_sparse_record X.trees Y.trees ds d X.pattern Y.pattern
    X.nonzero Y.nonzero ep eq rfl rfl (referenceRowAddress X.trees hsX)
    (referenceRowAddress Y.trees hsY) X.witness Y.witness rp rq (referenceSlotAddress X.trees hsX)
    (referenceSlotAddress Y.trees hsY) middle referenceRowReader source referenceSlotReader
    (fun _ => rfl) hmiddle (referenceRowReader_actual X.trees hsX) (referenceRowReader_actual Y.trees hsY)
    (fun _ => rfl) hsource (referenceSlotReader_actual X.trees hsX) (referenceSlotReader_actual Y.trees hsY)
    hdP hdQ S KP (fun i hi => (X.referenceMiddleBlocks_iff i).mpr hi)
    X.referenceMiddleBlocks_initialized Y.referenceMiddleBlocks_initialized hKP hKQ hF hR hBP hrecord
  refine ⟨?_,?_⟩
  · exact actualReferenceLastTreeRun_determines_tree_word X.trees Y.trees d X.pattern Y.pattern
      X.nonzero Y.nonzero X.witness Y.witness hinit H _ _ _ _ hclean hreads hprimary hsecondary
  · have hreg := actualReferenceLastTreeRun_determines_regular_mates X.trees Y.trees d X.pattern Y.pattern
      X.nonzero Y.nonzero X.witness Y.witness hinit H _ _ _ _ hclean hreads hprimary hsecondary
    intro x y hxy
    by_cases hx : RegularSquare X.trees X.pattern (slotSquare X.trees x)
    · exact hreg x y hxy hx
    · exact H.exceptionalLookupLeft x y hxy hx

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `actual_minimal_injection` -/

section

/-! # Actual injection on the minimal marked source fibers

The generated minimal pattern is determined by its literal marks and its
original-slot mate permutation. The actual reference stream code therefore
injects on each raw middle/reference source fiber without retaining the
old overlap partition in metadata.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MinimalMarkedWick

theorem encodeActualReferenceJointStreams_minimal_input
    {f : DerivationTree →₀ ℝ} {k d δ Dv T M R : ℕ} {word : Fin k → Bool × Bool}
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy)
    (X Y : ActualReferenceCoreInput f k d δ word)
    (ep : Fin M ≃ middleOccurrences X.pattern.square Sigma.fst)
    (eq : Fin M ≃ middleOccurrences Y.pattern.square Sigma.fst)
    (rp : Fin R ≃ criticalReferenceSlots X.pattern) (rq : Fin R ≃ criticalReferenceSlots Y.pattern)
    (hmiddle : ∀ i, rawRow (ep i).val = rawRow (eq i).val)
    (hsource : ∀ r, rawSlot (rp r).val = rawSlot (rq r).val)
    (hminX : ∃ hM : (marks X.trees).Realized X.pattern,
      X.pattern = MinimalMarkedWick.pattern X.witness (marks X.trees) hM)
    (hminY : ∃ hM : (marks Y.trees).Realized Y.pattern,
      Y.pattern = MinimalMarkedWick.pattern Y.witness (marks Y.trees) hM)
    (he : encodeActualReferenceStreams hcost X (X.referenceJointMetadata hvertex fallback ep rp) =
      encodeActualReferenceStreams hcost Y (Y.referenceJointMetadata hvertex fallback eq rq)) : X = Y := by
  have hfaith := encodeActualReferenceJointStreams_word_and_mates hvertex hcost fallback X Y ep eq rp rq
    hmiddle hsource he
  have ht : X.1 = Y.1 := by
    funext i
    exact Subtype.ext (congrFun hfaith.1 i)
  rcases X with ⟨ts,⟨⟨p,W⟩,hp⟩⟩
  rcases Y with ⟨us,⟨⟨q,V⟩,hq⟩⟩
  change ts = us at ht
  subst us
  let tv : Fin k → DerivationTree := fun i => (ts i).val
  have hm : W.mate = V.mate := by
    apply Equiv.ext
    intro a
    apply rawSlot_injective tv
    exact hfaith.2 a a rfl
  obtain ⟨hMp,hminp⟩ := hminX
  obtain ⟨hMq,hminq⟩ := hminY
  have hpq : p = q := hminp.trans
    ((MinimalMarkedWick.pattern_eq_of_mate_eq W V (marks tv) hMp hMq hm).trans hminq.symm)
  subst q
  have hWV : W = V := OverlapWickWitness.mate_injective hm
  subst V
  rfl

structure ActualReferenceMinimalSourceProperty
    {f : DerivationTree →₀ ℝ} {k d δ M R : ℕ} {word : Fin k → Bool × Bool}
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy)
    (middle : Fin M → RawRow k) (source : Fin R → RawSlot k)
    (X : ActualReferenceCoreInput f k d δ word) : Prop where
  middleEnumeration : ∃ e : Fin M ≃ middleOccurrences X.pattern.square Sigma.fst,
    ∀ i, rawRow (e i).val = middle i
  referenceEnumeration : ∃ r : Fin R ≃ criticalReferenceSlots X.pattern,
    ∀ i, rawSlot (r i).val = source i
  minimal : ∃ hM : (marks X.trees).Realized X.pattern,
    X.pattern = MinimalMarkedWick.pattern X.witness (marks X.trees) hM

abbrev ActualReferenceMinimalSourceFiber
    (f : DerivationTree →₀ ℝ) (k d δ M R : ℕ) (word : Fin k → Bool × Bool)
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy)
    (middle : Fin M → RawRow k) (source : Fin R → RawSlot k) :=
  {X : ActualReferenceCoreInput f k d δ word // ActualReferenceMinimalSourceProperty marks middle source X}

namespace ActualReferenceMinimalSourceFiber

noncomputable def middleEnumeration {f : DerivationTree →₀ ℝ} {k d δ M R : ℕ}
    {word : Fin k → Bool × Bool} {C : Type*} {copy : Fin k → C}
    {marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy}
    {middle : Fin M → RawRow k} {source : Fin R → RawSlot k}
    (X : ActualReferenceMinimalSourceFiber f k d δ M R word marks middle source) :
    Fin M ≃ middleOccurrences X.val.pattern.square Sigma.fst :=
  Classical.choose X.property.middleEnumeration

noncomputable def referenceEnumeration {f : DerivationTree →₀ ℝ} {k d δ M R : ℕ}
    {word : Fin k → Bool × Bool} {C : Type*} {copy : Fin k → C}
    {marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy}
    {middle : Fin M → RawRow k} {source : Fin R → RawSlot k}
    (X : ActualReferenceMinimalSourceFiber f k d δ M R word marks middle source) :
    Fin R ≃ criticalReferenceSlots X.val.pattern :=
  Classical.choose X.property.referenceEnumeration

end ActualReferenceMinimalSourceFiber

noncomputable def encodeActualReferenceMinimalFiber
    {f : DerivationTree →₀ ℝ} {k d δ Dv T M R : ℕ} {word : Fin k → Bool × Bool}
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {C : Type*} {copy : Fin k → C}
    {marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy}
    {middle : Fin M → RawRow k} {source : Fin R → RawSlot k}
    (X : ActualReferenceMinimalSourceFiber f k d δ M R word marks middle source) :
    ActualReferenceStreamAlphabet f k T δ
      (JointRowPartition.JointReferenceSparseAlphabet M (referenceRowPoolSize k Dv) R
        (referenceSlotPoolSize k Dv) (450*δ)) :=
  encodeActualReferenceStreams hcost X.val
    (X.val.referenceJointMetadata hvertex fallback X.middleEnumeration X.referenceEnumeration)

theorem encodeActualReferenceMinimalFiber_injective
    {f : DerivationTree →₀ ℝ} {k d δ Dv T M R : ℕ} {word : Fin k → Bool × Bool}
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {C : Type*} {copy : Fin k → C}
    {marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy}
    {middle : Fin M → RawRow k} {source : Fin R → RawSlot k} :
    Function.Injective (encodeActualReferenceMinimalFiber (marks := marks) (middle := middle) (source := source)
      (d := d) (δ := δ) (word := word) hvertex hcost fallback) := by
  intro X Y hXY
  apply Subtype.ext
  apply encodeActualReferenceJointStreams_minimal_input hvertex hcost fallback marks X.val Y.val
    X.middleEnumeration Y.middleEnumeration X.referenceEnumeration Y.referenceEnumeration
    (fun i => (Classical.choose_spec X.property.middleEnumeration i).trans
      (Classical.choose_spec Y.property.middleEnumeration i).symm)
    (fun i => (Classical.choose_spec X.property.referenceEnumeration i).trans
      (Classical.choose_spec Y.property.referenceEnumeration i).symm)
    X.property.minimal Y.property.minimal
  exact hXY

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `actual_weighted_fiber` -/

section

/-! # Actual weighted minimal-fiber mass is bounded by the sharp code mass

This applies the constructed injective writer to the real coefficient/Wick
weight. The sharp clean alphabet sums covariance payloads once and charges
binary reads to actual unmatched cost. Sparse metadata has the explicit
joint address degree 2M+R and only exponential remaining multiplicity.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MinimalMarkedWick CostConstrainedWords ProperOrbitCoefficientMass

abbrev ActualReferenceJointMetadata (k Dv δ M R : ℕ) :=
  JointRowPartition.JointReferenceSparseAlphabet M (referenceRowPoolSize k Dv) R
    (referenceSlotPoolSize k Dv) (450*δ)

noncomputable instance actualReferenceJointMetadataFintype (k Dv δ M R : ℕ) :
    Fintype (ActualReferenceJointMetadata k Dv δ M R) := Fintype.ofFinite _

theorem actualReferenceMinimalFiber_mass_le_sharpCodeMass
    {f : DerivationTree →₀ ℝ} {k d m δ Dv T M R : ℕ} {word : Fin k → Bool × Bool}
    (hd : 0 < d)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy)
    (middle : Fin M → RawRow k) (source : Fin R → RawSlot k) :
    (∑ X : ActualReferenceMinimalSourceFiber f k d δ M R word marks middle source,
      actualReferenceInputWeight m X.val) ≤
        ((d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ) *
          sharpAllCleanCodeMass f γ k (actualSharpCostCap k T δ)
            (ActualReferenceJointMetadata k Dv δ M R × (Fin (56*δ) → Fin 3)) := by
  classical
  let A := ActualReferenceJointMetadata k Dv δ M R
  let : Fintype A := Fintype.ofFinite _
  let : ∀ p : Fin (k/2+1),
      Fintype (SharpCleanAlphabet f p.val (k-2*p.val) (actualSharpCostCap k T δ)
        (A × (Fin (56*δ) → Fin 3))) := fun _ => by
    unfold SharpCleanAlphabet
    infer_instance
  let : Fintype (ActualReferenceStreamAlphabet f k T δ A) := Sigma.instFintype
  let : Fintype (ActualReferenceMinimalSourceFiber f k d δ M R word marks middle source) := inferInstance
  let enc : ActualReferenceMinimalSourceFiber f k d δ M R word marks middle source →
      ActualReferenceStreamAlphabet f k T δ A := encodeActualReferenceMinimalFiber hvertex hcost fallback
  let c : ℝ := (d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  calc
    _ ≤ ∑ X : ActualReferenceMinimalSourceFiber f k d δ M R word marks middle source,
        c*actualReferenceStreamWeight f γ (enc X) := by
      apply Finset.sum_le_sum
      intro X _
      exact actualReferenceInputWeight_le_reference_stream_code hd hcost hcal hγ hγ1 X.val
        (X.val.referenceJointMetadata hvertex fallback X.middleEnumeration X.referenceEnumeration)
    _ = ∑ z ∈ Finset.univ.image enc, c*actualReferenceStreamWeight f γ z := by
      rw [Finset.sum_image]
      exact fun X _ Y _ he => encodeActualReferenceMinimalFiber_injective hvertex hcost fallback he
    _ ≤ ∑ z : ActualReferenceStreamAlphabet f k T δ A, c*actualReferenceStreamWeight f γ z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => mul_nonneg hc (sharpCleanAlphabetWeight_nonneg f (by linarith) z.2))
    _ = _ := by
      rw [←Finset.mul_sum]
      congr 1
      rw [Fintype.sum_sigma]
      unfold sharpAllCleanCodeMass
      apply Finset.sum_congr rfl
      intro p _
      exact sum_sharpCleanAlphabetWeight_eq_mass f γ p.val (k-2*p.val)
        (actualSharpCostCap k T δ) (A × (Fin (56*δ) → Fin 3))

theorem actualReferenceJointMetadata_with_secondary_card_le
    (k Dv δ M R : ℕ) (hMN : M ≤ k*Dv) :
    Nat.card (ActualReferenceJointMetadata k Dv δ M R × (Fin (56*δ) → Fin 3)) ≤
      10590^M * (k*Dv)^(2*M) * (2*k*Dv^2)^R * 2^(450*δ) * 3^(56*δ) := by
  have hrow := referenceRowPoolSize_eq k Dv
  have hslot := referenceSlotPoolSize_eq k Dv
  have hm : M ≤ referenceRowPoolSize k Dv := hrow.symm ▸ hMN
  have hh := JointRowPartition.jointReferenceSparseAlphabet_card_le
    (R := R) (Nslot := referenceSlotPoolSize k Dv) (B := 450*δ) hm
  rw [hrow,hslot] at hh
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_fin]
  apply Nat.mul_le_mul_right _
  simpa only [ActualReferenceJointMetadata,hrow,hslot] using hh

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
