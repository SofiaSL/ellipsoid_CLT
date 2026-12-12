import graph.reference.actual
import graph.reference.joint_degree
import graph.local_middle_support_recovery
import graph.dictionary_exceptional_slot_reader

/-!
# Global weighted mass

This module collects the following parts, each in its own section:

- `arity_budgets`: Actual finite arity ranges and the shared sharp address degree
- `local_middle_metadata`: Actual finite local-middle metadata for the general supported input
- `global_minimal_injection`: A global actual minimal marked encoder without a saved-source word
- `global_weighted_mass`: The actual global marked minimal mass has sharp joint address degree
-/

/-! ## `arity_budgets` -/

section

/-! # Actual finite arity ranges and the shared sharp address degree -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative

namespace ActualReferenceCoreInput

theorem middle_count_le {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualReferenceCoreInput f k d δ word) :
    (middleOccurrences X.pattern.square Sigma.fst).card ≤ 2*δ := by
  have hh := middleSquares_total_le_twice_deficit X.trees d X.pattern X.nonzero
  rw [X.deficit_eq] at hh
  rw [exceptionalExcess_middle_occurrence_card]
  exact_mod_cast hh

theorem reference_count_le {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualReferenceCoreInput f k d δ word) : (criticalReferenceSlots X.pattern).card ≤ 8*δ := by
  have hc := middleStepCircleOccurrences_card_le_four_deficit X.trees d X.pattern X.nonzero
  have hw := middleStepWeight_le_four_deficit X.trees d X.pattern X.nonzero
  have hr := referenceSlots_card_le_middle_surplus X.trees d X.pattern X.nonzero
  rw [X.deficit_eq] at hc hw
  omega

theorem middle_block_count_le {f : DerivationTree →₀ ℝ} {k d δ : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualReferenceCoreInput f k d δ word) : (referenceMiddleBlocks word).card ≤ 2*δ := by
  have hset : referenceMiddleBlocks word = Finset.univ.filter (MiddleBlockStep X.pattern) := by
    ext i
    simp only [X.referenceMiddleBlocks_iff i,Finset.mem_filter,Finset.mem_univ,true_and]
  have hh := middleStepCount_le_twice_deficit X.trees d X.pattern X.nonzero
  rw [X.deficit_eq] at hh
  rw [hset]
  change middleStepCount X.pattern ≤ 2*δ
  exact_mod_cast hh

theorem middle_count_le_pool {f : DerivationTree →₀ ℝ} {k d δ Dv : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv) :
    (middleOccurrences X.pattern.square Sigma.fst).card ≤ k*Dv := by
  have hsq (i : Fin k) : (Shapes X.trees i).squares ≤ Dv :=
    (Nat.le_add_right _ _).trans (hvertex _ (X.1 i).property)
  calc
    _ ≤ Fintype.card (SquareOccurrence (Shapes X.trees)) := Finset.card_le_univ _
    _ = ∑ i : Fin k, (Shapes X.trees i).squares := by
      simp only [SquareOccurrence,Fintype.card_sigma,Fintype.card_fin]
    _ ≤ ∑ _i : Fin k, Dv := Finset.sum_le_sum (fun i _ => hsq i)
    _ = k*Dv := by simp

theorem joint_address_degree_le {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word)
    (q : ℕ) (hS : 2*q ≤ middleStepCount X.pattern) :
    2*(middleOccurrences X.pattern.square Sigma.fst).card+(criticalReferenceSlots X.pattern).card ≤
      4*q+8*(δ-q) := by
  have hh := joint_row_reference_degree_le X.trees d q X.pattern X.nonzero hS
  rw [X.deficit_eq,←exceptionalExcess_middle_occurrence_card] at hh
  have hs := middleStepCount_le_twice_deficit X.trees d X.pattern X.nonzero
  rw [X.deficit_eq] at hs
  have hq : q ≤ δ := by omega
  have hr : ((2*(middleOccurrences X.pattern.square Sigma.fst).card+
      (criticalReferenceSlots X.pattern).card : ℕ) : ℤ) ≤ ((4*q+8*(δ-q) : ℕ) : ℤ) := by omega
  exact_mod_cast hr

end ActualReferenceCoreInput
end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `local_middle_metadata` -/

section

/-! # Actual finite local-middle metadata for the general supported input

The fixed step word supplies S positions. At those positions only the
bounded local middle row/circle tokens are recorded. The total token
capacity is 4δ; no independent global saved-source address list is stored.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative

noncomputable def referenceMiddleEnumeration {k : ℕ} (word : Fin k → Bool × Bool) :
    Fin (referenceMiddleBlocks word).card ≃ referenceMiddleBlocks word :=
  (Finset.equivFinOfCardEq (rfl : (referenceMiddleBlocks word).card = (referenceMiddleBlocks word).card)).symm

namespace ActualReferenceCoreInput

noncomputable def localMiddleMetadata {f : DerivationTree →₀ ℝ} {k d δ Dv : ℕ}
    {word : Fin k → Bool × Bool} (X : ActualReferenceCoreInput f k d δ word)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv) :
    LocalSupport.GroupSupport (LocalMiddleToken Dv) (referenceMiddleBlocks word).card (4*δ) :=
  actualLocalMiddleSupportCode X.trees X.pattern (referenceMiddleBlocks word) (referenceMiddleEnumeration word)
    (X.referenceMiddleBlocks_iff) Dv (4*δ)
    (fun i _ => (Nat.le_add_right _ _).trans (hvertex _ (X.1 i).property))
    (fun i _ => (Nat.le_add_left _ _).trans (hvertex _ (X.1 i).property))
    (local_middle_token_capacity_le_deficit X.trees d δ X.pattern X.nonzero (le_of_eq X.deficit_eq))

theorem localMiddleMetadata_eq_recovers_supports {f : DerivationTree →₀ ℝ} {k d δ Dv : ℕ}
    {word : Fin k → Bool × Bool} (X Y : ActualReferenceCoreInput f k d δ word)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (he : X.localMiddleMetadata hvertex = Y.localMiddleMetadata hvertex) :
    ∀ i ∈ referenceMiddleBlocks word,
      (middleSquares X.pattern i).image Fin.val = (middleSquares Y.pattern i).image Fin.val ∧
        (middleCircles X.pattern i).image Fin.val = (middleCircles Y.pattern i).image Fin.val := by
  exact actualLocalMiddleSupportCode_eq_recovers_supports X.trees Y.trees X.pattern Y.pattern
    (referenceMiddleBlocks word) (referenceMiddleEnumeration word)
    X.referenceMiddleBlocks_iff Y.referenceMiddleBlocks_iff Dv (4*δ) _ _ _ _ _ _ he

theorem rawMiddleSupport_eq_of_localMiddleMetadata {f : DerivationTree →₀ ℝ} {k d δ Dv : ℕ}
    {word : Fin k → Bool × Bool} (X Y : ActualReferenceCoreInput f k d δ word)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (he : X.localMiddleMetadata hvertex = Y.localMiddleMetadata hvertex) :
    (middleOccurrences X.pattern.square Sigma.fst).image rawRow =
      (middleOccurrences Y.pattern.square Sigma.fst).image rawRow :=
  raw_middle_support_eq_of_local_supports X.trees Y.trees X.pattern Y.pattern (referenceMiddleBlocks word)
    X.referenceMiddleBlocks_iff Y.referenceMiddleBlocks_iff
    (fun i hi => (X.localMiddleMetadata_eq_recovers_supports Y hvertex he i hi).1)

end ActualReferenceCoreInput

noncomputable def mapActualReferenceStreamMetadata
    {f : DerivationTree →₀ ℝ} {k T δ : ℕ} {A B : Type*} (g : A → B)
    (z : ActualReferenceStreamAlphabet f k T δ A) : ActualReferenceStreamAlphabet f k T δ B :=
  ⟨z.1,z.2.1,⟨z.2.2.1,(g z.2.2.2.1.1,z.2.2.2.1.2),z.2.2.2.2⟩⟩

@[simp] theorem mapActualReferenceStreamMetadata_encode
    {f : DerivationTree →₀ ℝ} {k d T δ : ℕ} {A B : Type*} {word : Fin k → Bool × Bool}
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (X : ActualReferenceCoreInput f k d δ word)
    (g : A → B) (metadataValue : A) :
    mapActualReferenceStreamMetadata g (encodeActualReferenceStreams hcost X metadataValue) =
      encodeActualReferenceStreams hcost X (g metadataValue) := rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `global_minimal_injection` -/

section

/-! # A global actual minimal marked encoder without a saved-source word

Local middle tokens determine canonical middle numbering. The packet, S tags
and saved targets determine initial tree addresses before sources are known.
Initial ordinary reads then determine S trees, which reconstruct saved source
slots and their canonical numbering. Thus local tokens replace the fixed raw
source fiber without adding any independent global source-address factor.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MinimalMarkedWick JointRowPartition

structure ActualReferenceMinimalArityProperty
    {f : DerivationTree →₀ ℝ} {k d δ M R : ℕ} {word : Fin k → Bool × Bool}
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy)
    (X : ActualReferenceCoreInput f k d δ word) : Prop where
  middleCard : (middleOccurrences X.pattern.square Sigma.fst).card = M
  referenceCard : (criticalReferenceSlots X.pattern).card = R
  minimal : ∃ hM : (marks X.trees).Realized X.pattern,
    X.pattern = MinimalMarkedWick.pattern X.witness (marks X.trees) hM

abbrev ActualReferenceMinimalArityInput
    (f : DerivationTree →₀ ℝ) (k d δ M R : ℕ) (word : Fin k → Bool × Bool)
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy) :=
  {X : ActualReferenceCoreInput f k d δ word // ActualReferenceMinimalArityProperty (M := M) (R := R) marks X}

namespace ActualReferenceMinimalArityInput

noncomputable def middleEnumeration {f : DerivationTree →₀ ℝ} {k d δ M R : ℕ}
    {word : Fin k → Bool × Bool} {C : Type*} {copy : Fin k → C}
    {marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy}
    (X : ActualReferenceMinimalArityInput f k d δ M R word marks) :
    Fin M ≃ middleOccurrences X.val.pattern.square Sigma.fst :=
  canonicalActualSupportEnum (middleOccurrences X.val.pattern.square Sigma.fst) rawRow
    (rawRow_injective X.val.trees) M X.property.middleCard

noncomputable def referenceEnumeration {f : DerivationTree →₀ ℝ} {k d δ M R : ℕ}
    {word : Fin k → Bool × Bool} {C : Type*} {copy : Fin k → C}
    {marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy}
    (X : ActualReferenceMinimalArityInput f k d δ M R word marks) :
    Fin R ≃ criticalReferenceSlots X.val.pattern :=
  canonicalActualSupportEnum (criticalReferenceSlots X.val.pattern) rawSlot
    (rawSlot_injective X.val.trees) R X.property.referenceCard

end ActualReferenceMinimalArityInput

abbrev ActualReferenceGlobalMetadata (k Dv δ M R : ℕ) (word : Fin k → Bool × Bool) :=
  LocalSupport.GroupSupport (LocalMiddleToken Dv) (referenceMiddleBlocks word).card (4*δ) ×
    JointReferenceSparseAlphabet M (referenceRowPoolSize k Dv) R (referenceSlotPoolSize k Dv) (450*δ)

noncomputable instance actualReferenceGlobalMetadataFintype (k Dv δ M R : ℕ) (word : Fin k → Bool × Bool) :
    Fintype (ActualReferenceGlobalMetadata k Dv δ M R word) := Fintype.ofFinite _

noncomputable def encodeActualReferenceGlobalMinimal
    {f : DerivationTree →₀ ℝ} {k d δ Dv T M R : ℕ} {word : Fin k → Bool × Bool}
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {C : Type*} {copy : Fin k → C}
    {marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy}
    (X : ActualReferenceMinimalArityInput f k d δ M R word marks) :
    ActualReferenceStreamAlphabet f k T δ (ActualReferenceGlobalMetadata k Dv δ M R word) :=
  encodeActualReferenceStreams hcost X.val
    (X.val.localMiddleMetadata hvertex,
      X.val.referenceJointMetadata hvertex fallback X.middleEnumeration X.referenceEnumeration)

theorem encodeActualReferenceGlobalMinimal_injective
    {f : DerivationTree →₀ ℝ} {k d δ Dv T M R : ℕ} {word : Fin k → Bool × Bool}
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {C : Type*} {copy : Fin k → C}
    {marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy} :
    Function.Injective (encodeActualReferenceGlobalMinimal (marks := marks) (d := d)
      (δ := δ) (M := M) (R := R) (word := word) hvertex hcost fallback) := by
  intro X Y he
  have hlocal : X.val.localMiddleMetadata hvertex = Y.val.localMiddleMetadata hvertex := by
    simpa only [encodeActualReferenceGlobalMinimal,encodeActualReferenceStreams_metadata] using
      congrArg (fun z : ActualReferenceStreamAlphabet f k T δ (ActualReferenceGlobalMetadata k Dv δ M R word) =>
        (referenceStreamMetadata z).1) he
  have hjoint : encodeActualReferenceStreams hcost X.val
      (X.val.referenceJointMetadata hvertex fallback X.middleEnumeration X.referenceEnumeration) =
    encodeActualReferenceStreams hcost Y.val
      (Y.val.referenceJointMetadata hvertex fallback Y.middleEnumeration Y.referenceEnumeration) := by
    exact congrArg (mapActualReferenceStreamMetadata Prod.snd) he
  have hmeta : X.val.referenceJointMetadata hvertex fallback X.middleEnumeration X.referenceEnumeration =
      Y.val.referenceJointMetadata hvertex fallback Y.middleEnumeration Y.referenceEnumeration :=
    congrArg referenceStreamMetadata hjoint
  have hrawMiddle := X.val.rawMiddleSupport_eq_of_localMiddleMetadata Y.val hvertex hlocal
  have hmiddle : ∀ i, rawRow (X.middleEnumeration i).val = rawRow (Y.middleEnumeration i).val :=
    canonicalActualSupportEnum_raw_eq _ _ rawRow rawRow (rawRow_injective X.val.trees)
      (rawRow_injective Y.val.trees) M X.property.middleCard Y.property.middleCard hrawMiddle
  let hsX := fun i => hvertex _ (X.val.1 i).property
  let hsY := fun i => hvertex _ (Y.val.1 i).property
  let middle := fun i : Fin M => rawRow (X.middleEnumeration i).val
  have hIP := jointRecordSourceFreeInitialBlocks_actual X.val.trees d X.val.pattern X.val.nonzero
    X.middleEnumeration rfl (referenceRowAddress X.val.trees hsX) X.val.witness X.referenceEnumeration
    (referenceSlotAddress X.val.trees hsX) (X.val.referenceDirectionCode fallback)
    middle referenceRowReader (referenceMiddleBlocks word) referenceSlotReader (fun _ => rfl)
    (referenceRowReader_actual X.val.trees hsX) X.val.referenceMiddleBlocks_iff
    (referenceSlotReader_actual X.val.trees hsX)
  have hIQ := jointRecordSourceFreeInitialBlocks_actual Y.val.trees d Y.val.pattern Y.val.nonzero
    Y.middleEnumeration rfl (referenceRowAddress Y.val.trees hsY) Y.val.witness Y.referenceEnumeration
    (referenceSlotAddress Y.val.trees hsY) (Y.val.referenceDirectionCode fallback)
    middle referenceRowReader (referenceMiddleBlocks word) referenceSlotReader hmiddle
    (referenceRowReader_actual Y.val.trees hsY) Y.val.referenceMiddleBlocks_iff
    (referenceSlotReader_actual Y.val.trees hsY)
  have hinit : initialReferenceTreeBlocks X.val.trees X.val.witness =
      initialReferenceTreeBlocks Y.val.trees Y.val.witness := by
    have hh := congrArg (jointRecordSourceFreeInitialBlocks middle referenceRowReader
      (referenceMiddleBlocks word) referenceSlotReader) hmeta
    exact hIP.symm.trans (hh.trans hIQ)
  have hreads : X.val.referenceRun.trees = Y.val.referenceRun.trees := by
    simpa only [encodeActualReferenceStreams_ordinaryList] using congrArg referenceStreamOrdinaryList hjoint
  have hbytes := initialReferenceTreeBytes_eq_of_actual_ordinary_stream X.val.trees Y.val.trees d
    X.val.pattern Y.val.pattern X.val.nonzero Y.val.nonzero X.val.witness Y.val.witness hinit hreads
  have hdict := reference_initial_dictionary_of_bytes X.val.trees Y.val.trees X.val.witness Y.val.witness
    hinit hbytes
  have htrees : ∀ i ∈ referenceMiddleBlocks word, X.val.trees i = Y.val.trees i := by
    intro i hi
    have hiK := X.val.referenceMiddleBlocks_initialized hi
    have hh := congrFun hdict i
    simpa only [knownTrees,ite_eq_left hiK,Option.some.injEq] using hh
  have hlocalSupports := X.val.localMiddleMetadata_eq_recovers_supports Y.val hvertex hlocal
  have hrawSource := raw_reference_support_eq_of_local_supports X.val.trees Y.val.trees X.val.pattern Y.val.pattern
    (referenceMiddleBlocks word) X.val.referenceMiddleBlocks_iff Y.val.referenceMiddleBlocks_iff htrees
    (fun i hi => (hlocalSupports i hi).2)
  have hsource : ∀ r, rawSlot (X.referenceEnumeration r).val = rawSlot (Y.referenceEnumeration r).val :=
    canonicalActualSupportEnum_raw_eq _ _ rawSlot rawSlot (rawSlot_injective X.val.trees)
      (rawSlot_injective Y.val.trees) R X.property.referenceCard Y.property.referenceCard hrawSource
  apply Subtype.ext
  exact encodeActualReferenceJointStreams_minimal_input hvertex hcost fallback marks X.val Y.val
    X.middleEnumeration Y.middleEnumeration X.referenceEnumeration Y.referenceEnumeration
    hmiddle hsource X.property.minimal Y.property.minimal hjoint

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `global_weighted_mass` -/

section

/-! # The actual global marked minimal mass has sharp joint address degree

The true weighted sum over all supported varying words and actual minimal
patterns injects into one local-token/joint-packet/stream alphabet. Saved
source positions are reconstructed after initial reads, and are not counted
as an independent global address vector.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MinimalMarkedWick CostConstrainedWords ProperOrbitCoefficientMass

theorem actualReferenceGlobalMinimal_mass_le_sharpCodeMass
    {f : DerivationTree →₀ ℝ} {k d m δ Dv T M R : ℕ} {word : Fin k → Bool × Bool}
    (hd : 0 < d)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy) :
    (∑ X : ActualReferenceMinimalArityInput f k d δ M R word marks,
      actualReferenceInputWeight m X.val) ≤
        ((d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ) *
          sharpAllCleanCodeMass f γ k (actualSharpCostCap k T δ)
            (ActualReferenceGlobalMetadata k Dv δ M R word × (Fin (56*δ) → Fin 3)) := by
  classical
  let A := ActualReferenceGlobalMetadata k Dv δ M R word
  let : Fintype A := Fintype.ofFinite _
  let : ∀ p : Fin (k/2+1),
      Fintype (SharpCleanAlphabet f p.val (k-2*p.val) (actualSharpCostCap k T δ)
        (A × (Fin (56*δ) → Fin 3))) := fun _ => by
    unfold SharpCleanAlphabet
    infer_instance
  let : Fintype (ActualReferenceStreamAlphabet f k T δ A) := Sigma.instFintype
  let : Fintype (ActualReferenceMinimalArityInput f k d δ M R word marks) := inferInstance
  let enc : ActualReferenceMinimalArityInput f k d δ M R word marks →
      ActualReferenceStreamAlphabet f k T δ A := encodeActualReferenceGlobalMinimal hvertex hcost fallback
  let c : ℝ := (d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  calc
    _ ≤ ∑ X : ActualReferenceMinimalArityInput f k d δ M R word marks,
        c*actualReferenceStreamWeight f γ (enc X) := by
      apply Finset.sum_le_sum
      intro X _
      exact actualReferenceInputWeight_le_reference_stream_code hd hcost hcal hγ hγ1 X.val
        (X.val.localMiddleMetadata hvertex,
          X.val.referenceJointMetadata hvertex fallback X.middleEnumeration X.referenceEnumeration)
    _ = ∑ z ∈ Finset.univ.image enc, c*actualReferenceStreamWeight f γ z := by
      rw [Finset.sum_image]
      exact fun X _ Y _ he => encodeActualReferenceGlobalMinimal_injective hvertex hcost fallback he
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

theorem actualReferenceGlobalMetadata_with_secondary_card_le
    (k Dv δ M R : ℕ) (word : Fin k → Bool × Bool)
    (hMN : M ≤ k*Dv) (hS : (referenceMiddleBlocks word).card ≤ 2*δ) :
    Nat.card (ActualReferenceGlobalMetadata k Dv δ M R word × (Fin (56*δ) → Fin 3)) ≤
      (2*Dv+2)^(6*δ) * 10590^M * (k*Dv)^(2*M) * (2*k*Dv^2)^R *
        2^(450*δ) * 3^(56*δ) := by
  let L := LocalSupport.GroupSupport (LocalMiddleToken Dv) (referenceMiddleBlocks word).card (4*δ)
  have hL : Nat.card L ≤ (2*Dv+2)^(6*δ) := by
    apply (localMiddleSupportAlphabet_card_le Dv (referenceMiddleBlocks word).card (4*δ)).trans
    exact Nat.pow_le_pow_right (by omega : 0 < 2*Dv+2) (by omega)
  have hJ := actualReferenceJointMetadata_with_secondary_card_le k Dv δ M R hMN
  change Nat.card ((L × ActualReferenceJointMetadata k Dv δ M R) × (Fin (56*δ) → Fin 3)) ≤ _
  have hprod : Nat.card ((L × ActualReferenceJointMetadata k Dv δ M R) × (Fin (56*δ) → Fin 3)) =
      Nat.card L * Nat.card (ActualReferenceJointMetadata k Dv δ M R × (Fin (56*δ) → Fin 3)) := by
    simp only [ActualReferenceJointMetadata,Nat.card_prod]
    ring
  rw [hprod]
  exact (Nat.mul_le_mul hL hJ).trans_eq (by ring)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
