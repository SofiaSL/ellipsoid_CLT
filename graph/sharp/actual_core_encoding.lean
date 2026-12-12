import graph.core.prefix_supported_streams
import graph.sharp.terminal_radius
import graph.terminal.metadata_smallness
import graph.universal.metadata_polynomial_bound

/-!
# The actual sharp terminal-core input and its finite code

The input ranges over supported tree words and actual nonzero pattern/Wick
pairs of one fixed step word and positive deficit. The code contains actual
normalized clean payloads, the actual unmatched word, one universal raw
metadata record and sparse secondary vector, and a binary vector padded
only at the unmatched word's own total cost. No tree or original pattern
is hidden in metadata, and no decoder is supplied to the constructor.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open Quantitative CostConstrainedWords

abbrev ActualSharpCoreInput (f : DerivationTree →₀ ℝ) (k d δ : ℕ)
    (word : Fin k → Bool × Bool) :=
  Σ ts : Fin k → f.support,
    {P : PatternWickWitness (Shapes (fun i => (ts i).val)) //
      overlapMoment d P.1 ≠ 0 ∧ NoAdjacentFR P.1 ∧ word = blockFRWord P.1 ∧
        dimensionDeficit (fun i => (ts i).val) P.1 = (δ : ℤ)}

noncomputable instance actualSharpCoreInputFintype (f : DerivationTree →₀ ℝ)
    (k d δ : ℕ) (word : Fin k → Bool × Bool) : Fintype (ActualSharpCoreInput f k d δ word) :=
  Fintype.ofFinite _

namespace ActualSharpCoreInput

abbrev trees {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) : Fin k → DerivationTree := fun i => (X.1 i).val

abbrev pattern {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) : TraceOverlapPattern (Shapes X.trees) := X.2.val.1

abbrev witness {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) : OverlapWickWitness X.pattern := X.2.val.2

abbrev nonzero {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) : overlapMoment d X.pattern ≠ 0 := X.2.property.1

abbrev noFR {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) : NoAdjacentFR X.pattern := X.2.property.2.1

abbrev deficit_eq {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) : dimensionDeficit X.trees X.pattern = (δ : ℤ) :=
  X.2.property.2.2.2

theorem deficit_nat {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) : (dimensionDeficit X.trees X.pattern).toNat = δ := by
  rw [X.deficit_eq]
  simp

noncomputable abbrev run {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) : PrefixTreeRunResult X.trees d X.pattern X.nonzero X.witness :=
  actualPrefixTreeRun X.trees d X.pattern X.nonzero X.noFR X.witness

abbrev supported (f : DerivationTree →₀ ℝ) {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) : ∀ i, X.trees i ∈ f.support := fun i => (X.1 i).property

noncomputable def pairCount {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) : Fin (k/2+1) :=
  ⟨X.run.compact.clean.length,by
    have hh := actualPrefixTreeRun_word_arity X.trees d X.pattern X.nonzero X.noFR X.witness
    change 2*X.run.compact.clean.length+X.run.trees.length = k at hh
    omega⟩

theorem ordinary_length {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) : X.run.trees.length = k-2*X.pairCount.val := by
  have hh := actualPrefixTreeRun_word_arity X.trees d X.pattern X.nonzero X.noFR X.witness
  change 2*X.pairCount.val + X.run.trees.length = k at hh
  omega

noncomputable def cleanWord {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) : Fin X.pairCount.val → SupportedCleanPairPayload f :=
  actualSupportedCleanWord X.trees d X.pattern X.nonzero X.noFR X.witness f (X.supported f)

noncomputable def ordinaryWord {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) : Fin (k-2*X.pairCount.val) → f.support :=
  fun i => actualSupportedOrdinaryWord X.trees d X.pattern X.nonzero X.noFR X.witness f (X.supported f)
    ⟨i.val,by rw [X.ordinary_length]; exact i.isLt⟩

theorem ordinaryWord_ofFn {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) :
    List.ofFn (fun i => (X.ordinaryWord i).val) = X.run.trees := by
  apply List.ext_getElem
  · simp only [List.length_ofFn]
    exact X.ordinary_length.symm
  · intro i hi hj
    simp only [List.getElem_ofFn,ordinaryWord,actualSupportedOrdinaryWord,List.get_eq_getElem]

noncomputable def ordinaryCost {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) : ℕ := ∑ i, ((X.ordinaryWord i).val).cost

theorem ordinaryCost_eq {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) :
    X.ordinaryCost = (X.run.trees.map DerivationTree.cost).sum := by
  have hh := congrArg (fun L : List DerivationTree => (L.map DerivationTree.cost).sum) X.ordinaryWord_ofFn
  simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_def,ordinaryCost] using hh

theorem ordinaryCost_le {f : DerivationTree →₀ ℝ} {k d δ T : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) (hcost : ∀ t ∈ f.support, t.cost ≤ T) :
    X.ordinaryCost ≤ 28*T*δ := by
  rw [X.ordinaryCost_eq,actualPrefixTreeRun_trees_cost]
  have hh := cleanUnpairedPositions_cost_le_twenty_eight_deficit X.trees d X.pattern X.nonzero
    (fun i => hcost _ (X.1 i).property)
  rw [X.deficit_eq] at hh
  exact_mod_cast hh

theorem primary_le_half_cost {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) : X.run.compact.primary.length ≤ X.ordinaryCost/2 := by
  have hh := actualPrefixTreeRun_primary_cost_le X.trees d X.pattern X.nonzero X.noFR X.witness
  change 2*X.run.compact.primary.length ≤ (X.run.trees.map DerivationTree.cost).sum at hh
  rw [X.ordinaryCost_eq]
  omega

noncomputable def primaryWord {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) : Fin (X.ordinaryCost/2) → Fin 2 :=
  paddedSymbolWord 0 X.run.compact.primary _ X.primary_le_half_cost

theorem secondary_le {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) (hδ : 0 < δ) : X.run.compact.secondary.length ≤ 96*δ := by
  have hh := actualPrefixTreeRun_secondary_deficit X.trees d X.pattern X.nonzero X.noFR X.witness
    (by rw [X.deficit_eq]; exact_mod_cast hδ)
  simpa only [X.deficit_nat] using hh

noncomputable def secondaryWord {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word) (hδ : 0 < δ) : Fin (96*δ) → Fin 3 :=
  paddedSymbolWord 0 X.run.compact.secondary _ (X.secondary_le hδ)

theorem metadata_budgets {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualSharpCoreInput f k d δ word)
    (hk : 0 < k) (hδ : 0 < δ) :
    (exceptionalSquareOccurrences X.pattern).card ≤ 6*δ ∧
      (expandedCircleCuts X.trees X.witness).card ≤ 36*δ ∧
      (prefixSeedRows X.trees (mateVertexCuts X.trees X.witness)).card ≤ 97*δ ∧
      (sourceBadOwnerRows X.trees (mateVertexCuts X.trees X.witness)).card ≤ 96*δ := by
  have hb := terminal_core_metadata_budgets X.trees d hk X.pattern X.nonzero X.noFR
    (by rw [X.deficit_eq]; exact_mod_cast hδ) X.witness
  simpa only [X.deficit_nat] using hb

end ActualSharpCoreInput

abbrev ActualSharpCoreMetadata (k Dv δ : ℕ) :=
  UniversalRawMetadataAlphabet k Dv (6*δ) (36*δ) (97*δ) × (Fin (96*δ) → Fin 3)

noncomputable def actualSharpUniversalMetadata {f : DerivationTree →₀ ℝ} {k d δ Dv : ℕ}
    {word : Fin k → Bool × Bool} (hk : 0 < k) (hδ : 0 < δ)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (X : ActualSharpCoreInput f k d δ word) :
    UniversalRawMetadataAlphabet k Dv (6*δ) (36*δ) (97*δ) :=
  universalRawMetadata X.trees (fun i => hvertex _ (X.1 i).property) X.witness
    (6*δ) (36*δ) (97*δ) (X.metadata_budgets hk hδ).1
      (X.metadata_budgets hk hδ).2.1 (X.metadata_budgets hk hδ).2.2.1

abbrev ActualSharpAllAlphabet (f : DerivationTree →₀ ℝ) (k Dv T δ : ℕ) :=
  Σ p : Fin (k/2+1), SharpCleanAlphabet f p.val (k-2*p.val) (28*T*δ) (ActualSharpCoreMetadata k Dv δ)

noncomputable def encodeActualSharpCore {f : DerivationTree →₀ ℝ} {k d δ Dv T : ℕ}
    {word : Fin k → Bool × Bool} (hk : 0 < k) (hδ : 0 < δ)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T)
    (X : ActualSharpCoreInput f k d δ word) : ActualSharpAllAlphabet f k Dv T δ :=
  ⟨X.pairCount,X.cleanWord,
    ⟨⟨X.ordinaryWord,Finset.mem_filter.mpr ⟨Finset.mem_univ _,X.ordinaryCost_le hcost⟩⟩,
      (actualSharpUniversalMetadata hk hδ hvertex X,X.secondaryWord hδ),X.primaryWord⟩⟩

noncomputable def sharpAllCleanList {f : DerivationTree →₀ ℝ} {k Dv T δ : ℕ}
    (z : ActualSharpAllAlphabet f k Dv T δ) : List NormalizedTreeCleanPacket :=
  List.ofFn (fun i => forgetSupportedCleanPacket (z.2.1 i))

noncomputable def sharpAllOrdinaryList {f : DerivationTree →₀ ℝ} {k Dv T δ : ℕ}
    (z : ActualSharpAllAlphabet f k Dv T δ) : List DerivationTree :=
  List.ofFn (fun i => (z.2.2.1.val i).val)

noncomputable def sharpAllRawMetadata {f : DerivationTree →₀ ℝ} {k Dv T δ : ℕ}
    (z : ActualSharpAllAlphabet f k Dv T δ) : UniversalRawMetadataAlphabet k Dv (6*δ) (36*δ) (97*δ) :=
  z.2.2.2.1.1

noncomputable def sharpAllPrimaryList {f : DerivationTree →₀ ℝ} {k Dv T δ : ℕ}
    (z : ActualSharpAllAlphabet f k Dv T δ) : List (Fin 2) := List.ofFn z.2.2.2.2

noncomputable def sharpAllSecondaryList {f : DerivationTree →₀ ℝ} {k Dv T δ : ℕ}
    (z : ActualSharpAllAlphabet f k Dv T δ) : List (Fin 3) := List.ofFn z.2.2.2.1.2

theorem encodeActualSharpCore_cleanList {f : DerivationTree →₀ ℝ} {k d δ Dv T : ℕ}
    {word : Fin k → Bool × Bool} (hk : 0 < k) (hδ : 0 < δ)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (X : ActualSharpCoreInput f k d δ word) :
    sharpAllCleanList (encodeActualSharpCore hk hδ hvertex hcost X) =
      X.run.compact.clean.map normalizeTreeCleanPacket :=
  actualSupportedCleanWord_ofFn X.trees d X.pattern X.nonzero X.noFR X.witness f (X.supported f)

theorem encodeActualSharpCore_ordinaryList {f : DerivationTree →₀ ℝ} {k d δ Dv T : ℕ}
    {word : Fin k → Bool × Bool} (hk : 0 < k) (hδ : 0 < δ)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (X : ActualSharpCoreInput f k d δ word) :
    sharpAllOrdinaryList (encodeActualSharpCore hk hδ hvertex hcost X) = X.run.trees := X.ordinaryWord_ofFn

theorem encodeActualSharpCore_rawMetadata {f : DerivationTree →₀ ℝ} {k d δ Dv T : ℕ}
    {word : Fin k → Bool × Bool} (hk : 0 < k) (hδ : 0 < δ)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (X : ActualSharpCoreInput f k d δ word) :
    sharpAllRawMetadata (encodeActualSharpCore hk hδ hvertex hcost X) =
      actualSharpUniversalMetadata hk hδ hvertex X := rfl

theorem encodeActualSharpCore_primaryList {f : DerivationTree →₀ ℝ} {k d δ Dv T : ℕ}
    {word : Fin k → Bool × Bool} (hk : 0 < k) (hδ : 0 < δ)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (X : ActualSharpCoreInput f k d δ word) :
    sharpAllPrimaryList (encodeActualSharpCore hk hδ hvertex hcost X) =
      X.run.compact.primary ++ List.replicate (X.ordinaryCost/2-X.run.compact.primary.length) 0 :=
  paddedSymbolWord_ofFn 0 _ _ X.primary_le_half_cost

theorem encodeActualSharpCore_secondaryList {f : DerivationTree →₀ ℝ} {k d δ Dv T : ℕ}
    {word : Fin k → Bool × Bool} (hk : 0 < k) (hδ : 0 < δ)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (X : ActualSharpCoreInput f k d δ word) :
    sharpAllSecondaryList (encodeActualSharpCore hk hδ hvertex hcost X) =
      X.run.compact.secondary ++ List.replicate (96*δ-X.run.compact.secondary.length) 0 :=
  paddedSymbolWord_ofFn 0 _ _ (X.secondary_le hδ)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
