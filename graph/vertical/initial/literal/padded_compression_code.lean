import graph.vertical.initial.actual.compression_code
import graph.vertical.initial.completed
import graph.vertical.initial.literal.endpoint_refund
import graph.vertical.initial.endpoint.pruning_alphabet_budget
import graph.vertical.initial.target_tape_count
import graph.vertical.initial.recovered_row_alphabet

/-!
# Padded compression code

This module collects the following parts, each in its own section:

- `compression_code`: The actual compressed record faithfully encodes literal minimal cores
- `compression_tape_budget`: The actual joined tape obeys the sharp original refunded address cap
- `padded_compression_code`: A finite pattern-independent padded code for literal minimal slices
-/

/-! ## `compression_code` -/

section

/-! # The actual compressed record faithfully encodes literal minimal cores

Completion preserves the original generated pattern. Its repetition proof
comes from the ORIGINAL marked sector pairing, and the literal marks remain
explicit code data. No marking claim is made for the completed all0 word.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open RootedRolePacket AlternatingCycle CycleWalk

noncomputable def literalCompressionInput {K : ℕ}
    {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k) :
    ActualRowCompressionInput τ :=
  ⟨C.2.1,allRootsPairing C.2.1 k C.2.2.property.1 C.2.2.val,
    rowFirst_lt_rowLast C.2.1 k C.2.2.val hshape C.2.2.property.1⟩

noncomputable def literalCompressionCode {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k) :
    (∀ b,LiteralMark (τ b)) × ActualCompressionCode τ :=
  ⟨C.1,actualCompressionCode τ (by omega) hshape (literalCompressionInput hshape C)⟩

/-- Literal marks plus the one actual metadata/tape code recover every
minimal pattern and original sector pairing, across all minimal cores. -/
theorem literalCompressionCode_injective {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    Function.Injective (literalCompressionCode τ k hK hshape) := by
  intro A B hcode
  apply completedLiteralMinimalData_injective
  have hz := congrArg Prod.fst hcode
  have hraw := actualCompressionCode_eq_determine_raw τ hK hshape
    (literalCompressionInput hshape A) (literalCompressionInput hshape B)
    (congrArg Prod.snd hcode)
  exact Prod.ext hz hraw

@[simp] theorem literalCompressionCode_support {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k) :
    (literalCompressionCode τ k hK hshape C).2.rows.support=rootedRowRoleSupport C.2.1 := rfl

@[simp] theorem literalCompressionCode_normal {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k) :
    (literalCompressionCode τ k hK hshape C).2.rows.normal=normalRows C.2.1 := rfl

/-- The stored joined stream is paid by J+L for the original minimal
pattern, using repetition from the original marked sector word. -/
theorem literalCompressionCode_tape_length_le {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k) :
    (literalCompressionCode τ k hK hshape C).2.tape.length≤
      (∑ b : Fin K,(middleCircleClasses C.2.1 b).card)+(∑ b : Fin K,circleLoss C.2.1 b) :=
  actualCompressionCode_tape_length_le τ hK hshape (literalCompressionInput hshape C)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `compression_tape_budget` -/

section

/-! # The actual joined tape obeys the sharp original refunded address cap

The original marked sector pairing supplies the deficit gap and singleton
refund count. Its completed code supplies the actual tape, without assuming
the all0 word marked. The remaining tape length is an observable function
of the support cardinal, selected refund count and trace/excess stratum.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open RootedRolePacket AlternatingCycle CycleWalk

noncomputable def literalCompressionRefundMetadata {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k) :
    EndpointRefundMetadata K :=
  endpointRefundMetadata C.2.1 k C.2.2.val hK hshape C.2.2.property.1

@[simp] theorem literalCompressionRefundMetadata_selectedCount {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k) :
    (literalCompressionRefundMetadata τ k hK hshape C).selectedCount=
      (endpointSingletonCopies C.2.1).card :=
  endpointRefundMetadata_selectedCount C.2.1 k C.2.2.val hK hshape C.2.2.property.1

theorem literalCompressionRefundMetadata_selectedCount_le_support {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k) :
    (literalCompressionRefundMetadata τ k hK hshape C).selectedCount≤
      (literalCompressionCode τ k hK hshape C).2.rows.support.card := by
  simpa only [literalCompressionRefundMetadata_selectedCount,literalCompressionCode_support] using
    endpointSingletonCopies_card_le_roles C.2.1 k C.2.2.val hK hshape C.2.2.property.1

/-- The critical 4q-2 address degree and four powers per genuine deficit
excess control the ACTUAL tape plus refunded packet endpoint exponent. -/
theorem literalCompressionCode_sharp_address_budget {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 5) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k) :
    (literalCompressionCode τ k (by omega) hshape C).2.tape.length+
      (2*(literalCompressionCode τ k (by omega) hshape C).2.rows.support.card-
        (literalCompressionRefundMetadata τ k (by omega) hshape C).selectedCount)≤
      4*q+4*(dimensionDeficit C.2.1-(q : ℤ)).toNat-2 := by
  have hK : 1<2*q := by omega
  have htape := literalCompressionCode_tape_length_le τ k hK hshape C
  have heq := endpointSingleton_row_circle_degree_eq C.2.1 k C.2.2.val hK hshape C.2.2.property.1
  have hdegree := endpointSingletonAddressDegree_le_trace_excess C.2.1 k C.2.2.val hq
    hshape C.2.2.property.1
  have hb : (literalCompressionCode τ k hK hshape C).2.tape.length+
      (2*(rootedRowRoleSupport C.2.1).card-(endpointSingletonCopies C.2.1).card)≤
      4*q+4*(dimensionDeficit C.2.1-(q : ℤ)).toNat-2 := by omega
  simpa only [literalCompressionCode_support,literalCompressionRefundMetadata_selectedCount] using hb

/-- An excess-at-most-r stratum has the common total degree D=4q+4r-2. -/
theorem literalCompressionCode_address_budget_of_excess_le {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 5) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k)
    (r : ℕ) (hr : (dimensionDeficit C.2.1-(q : ℤ)).toNat≤ r) :
    (literalCompressionCode τ k (by omega) hshape C).2.tape.length+
      (2*(literalCompressionCode τ k (by omega) hshape C).2.rows.support.card-
        (literalCompressionRefundMetadata τ k (by omega) hshape C).selectedCount)≤4*q+4*r-2 := by
  have hb := literalCompressionCode_sharp_address_budget τ k hq hshape C
  omega

/-- Equivalent exact-deficit specialization without a natural/integer
subtraction ambiguity at the critical stratum. -/
theorem literalCompressionCode_address_budget_of_deficit_eq {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 5) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k)
    (r : ℕ) (hδ : dimensionDeficit C.2.1=(q : ℤ)+(r : ℤ)) :
    (literalCompressionCode τ k (by omega) hshape C).2.tape.length+
      (2*(literalCompressionCode τ k (by omega) hshape C).2.rows.support.card-
        (literalCompressionRefundMetadata τ k (by omega) hshape C).selectedCount)≤4*q+4*r-2 := by
  apply literalCompressionCode_address_budget_of_excess_le τ k hq hshape C r
  have he : dimensionDeficit C.2.1-(q : ℤ)=(r : ℤ) := by omega
  rw [he,Int.toNat_natCast]

/-- The cap L=D+t-2M is computed from the observable support cardinal M
and selected-count t. It bounds the actual tape, while 2M-t≤ D and t≤ M
justify the same refunded packet exponent. -/
theorem literalCompressionCode_observable_tape_cap {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 5) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k)
    (r : ℕ) (hr : (dimensionDeficit C.2.1-(q : ℤ)).toNat≤ r) :
    let M := (literalCompressionCode τ k (by omega) hshape C).2.rows.support.card
    let t := (literalCompressionRefundMetadata τ k (by omega) hshape C).selectedCount
    let D := 4*q+4*r-2
    t≤ M ∧ 2*M-t≤ D ∧ (literalCompressionCode τ k (by omega) hshape C).2.tape.length≤ D+t-2*M := by
  dsimp only
  have ht := literalCompressionRefundMetadata_selectedCount_le_support τ k (by omega) hshape C
  have hb := literalCompressionCode_address_budget_of_excess_le τ k hq hshape C r hr
  omega

/-- A genuine bounded tape inhabits the uniform metadata-dependent cap.
The existing fixed-vector padding encoder may be applied directly. -/
noncomputable def literalCompressionBoundedTape {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 5) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k)
    (r : ℕ) (hr : (dimensionDeficit C.2.1-(q : ℤ)).toNat≤ r) :
    OriginalTargetTape τ ((4*q+4*r-2)+
      (literalCompressionRefundMetadata τ k (by omega) hshape C).selectedCount-
      2*(literalCompressionCode τ k (by omega) hshape C).2.rows.support.card) :=
  ⟨(literalCompressionCode τ k (by omega) hshape C).2.tape,
    (literalCompressionCode_observable_tape_cap τ k hq hshape C r hr).2.2⟩

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `padded_compression_code` -/

section

/-! # A finite pattern-independent padded code for literal minimal slices

Only literal marks, finite refund metadata, the packet-decoded row code,
and a fixed-length padded target vector are stored. The vector cap is an
observable function of the stored support cardinal and selected refund
count. Decoding expands the normal domain and drops padding, without any
extra target-length field or unknown-pattern code index.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open RootedRolePacket AlternatingCycle CycleWalk

abbrev LiteralRecoveredRowCode {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :=
  Σ X : Finset (RowOccurrence τ),RecoveredRowAlphabet τ hshape X

/-- Forgetting the redundant normal domain leaves the literal support
unchanged, including before any graph realization is assumed. -/
theorem recoverableRowCode_support {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : RecoverableRowData τ hshape) :
    (recoverableRowCode τ hshape D).1=D.val.support := by
  rcases D with ⟨⟨X,P,R,f⟩,h⟩
  change R=packetDecodedNormalRows τ hshape X P at h
  subst R
  rfl

noncomputable def literalRecoveredRowCode {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k) :
    LiteralRecoveredRowCode τ hshape :=
  actualRecoveredRowCode τ hshape (by omega) (literalCompressionInput hshape C)

@[simp] theorem literalRecoveredRowCode_support {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k) :
    (literalRecoveredRowCode τ k hK hshape C).1=
      (literalCompressionCode τ k hK hshape C).2.rows.support :=
  recoverableRowCode_support τ hshape
    ⟨actualRowCompressionData τ (by omega) hshape (literalCompressionInput hshape C),
      actualRowCompressionData_normal_recovered τ (by omega) hshape (literalCompressionInput hshape C)⟩

@[simp] theorem expand_literalRecoveredRowCode {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k) :
    expandRecoveredRowCode τ hshape (literalRecoveredRowCode τ k hK hshape C)=
      (literalCompressionCode τ k hK hshape C).2.rows :=
  expand_recoverableRowCode τ hshape
    ⟨actualRowCompressionData τ (by omega) hshape (literalCompressionInput hshape C),
      actualRowCompressionData_normal_recovered τ (by omega) hshape (literalCompressionInput hshape C)⟩

abbrev LiteralCompressionExcessSlice {q : ℕ} (τ : Fin (2*q) → FramedShape)
    (k : Fin (2*q) → Fin 5) (r : ℕ) :=
  {C : LiteralMinimalConfiguration τ k // (dimensionDeficit C.2.1-(q : ℤ)).toNat≤ r}

/-- A finite codomain independent of the unknown rooted pattern. The normal
row selector is absent: it is decoded from the stored packet inside rr. -/
abbrev LiteralPaddedCompressionCode {q : ℕ} (τ : Fin (2*q) → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (r : ℕ) :=
  Σ _z : (∀ b,LiteralMark (τ b)),Σ f : EndpointRefundMetadata (2*q),
    Σ rr : LiteralRecoveredRowCode τ hshape,
      Fin ((4*q+4*r-2)+f.selectedCount-2*rr.1.card) → Option (TraceCircleIndex τ×Bool)

noncomputable instance literalPaddedCompressionCodeFintype {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b)) (r : ℕ) :
    Fintype (LiteralPaddedCompressionCode τ hshape r) := Fintype.ofFinite _

noncomputable def literalPaddedTargetTape {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 5) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (r : ℕ)
    (C : LiteralCompressionExcessSlice τ k r) :
    BoundedTargetTape.Tape (TraceCircleIndex τ×Bool)
      ((4*q+4*r-2)+(literalCompressionRefundMetadata τ k (by omega) hshape C.val).selectedCount-
        2*(literalRecoveredRowCode τ k (by omega) hshape C.val).1.card) := by
  refine ⟨(literalCompressionCode τ k (by omega) hshape C.val).2.tape,?_⟩
  rw [literalRecoveredRowCode_support]
  exact (literalCompressionCode_observable_tape_cap τ k hq hshape C.val r C.property).2.2

noncomputable def literalPaddedCompressionCode {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 5) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (r : ℕ)
    (C : LiteralCompressionExcessSlice τ k r) : LiteralPaddedCompressionCode τ hshape r :=
  ⟨C.val.1,literalCompressionRefundMetadata τ k (by omega) hshape C.val,
    literalRecoveredRowCode τ k (by omega) hshape C.val,
    BoundedTargetTape.encode (literalPaddedTargetTape τ k hq hshape r C)⟩

/-- The finite reader expands packet-decoded normal rows and drops padding;
it does not inspect any pattern or stored stream-length field. -/
noncomputable def decodeLiteralPaddedCompressionCode {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b)) (r : ℕ)
    (code : LiteralPaddedCompressionCode τ hshape r) :
    (∀ b,LiteralMark (τ b)) × ActualCompressionCode τ :=
  ⟨code.1,⟨expandRecoveredRowCode τ hshape code.2.2.1,
    (BoundedTargetTape.decode code.2.2.2).val⟩⟩

/-- Actual finite decoding returns exactly the globally faithful literal
metadata/tape code, not merely a compatible pairing chosen by an oracle. -/
theorem decode_literalPaddedCompressionCode {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 5) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (r : ℕ)
    (C : LiteralCompressionExcessSlice τ k r) :
    decodeLiteralPaddedCompressionCode τ hshape r (literalPaddedCompressionCode τ k hq hshape r C)=
      literalCompressionCode τ k (by omega) hshape C.val := by
  apply Prod.ext
  · rfl
  · apply congrArg₂ (ActualCompressionCode.mk (τ:=τ))
    · exact expand_literalRecoveredRowCode τ k (by omega) hshape C.val
    · exact congrArg Subtype.val
        (BoundedTargetTape.decode_encode (literalPaddedTargetTape τ k hq hshape r C))

/-- Every literal minimal configuration of this original sector word and
excess slice injects into ONE finite, pattern-independent padded code type. -/
theorem literalPaddedCompressionCode_injective {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 5) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (r : ℕ) :
    Function.Injective (literalPaddedCompressionCode τ k hq hshape r) := by
  intro A B h
  apply Subtype.ext
  apply literalCompressionCode_injective τ k (by omega) hshape
  have hd := congrArg (decodeLiteralPaddedCompressionCode τ hshape r) h
  simpa only [decode_literalPaddedCompressionCode] using hd

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
