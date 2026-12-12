import graph.physical.wick_transport
import graph.exceptional.zero
import graph.wick.slot_color_relation_equiv
import graph.wick.matching_edge_chart
import Mathlib.Data.Sigma.Basic

/-!
# Wick

This module collects the following parts, each in its own section:

- `wick_code`: Actual earlier-component compressed Wick code
- `wick_reconstruction`: Reconstruction from actual compressed component codes
-/

/-! ## `wick_code` -/

section

/-!
# Actual earlier-component compressed Wick code

The ambient cut and component code types contain no overlap quotient. An
active component stores only its later target block, one root Fourier slot,
and its two/six-valued local star codes. Inactive and square-free components
store no transport. Explicit exceptional-square mates and restricted vertex
partitions complete the physical record.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open BipartiteShape

abbrev PhysicalCuts {k : ℕ} (ts : Fin k → SquareTree) :=
  ∀ i, Finset (ts i).encode.toShape.Vertex

abbrev PhysicalComponentCode {k : ℕ} (ts : Fin k → SquareTree) (D : PhysicalCuts ts)
    (i : Fin k) (C : PhysicalCut.Component (ts i).encode.toShape (D i)) :=
  Option (Σ j : Fin k, TraceTransport.TargetSlot (ts j).encode.toShape ×
    (∀ a : PhysicalCut.Square (ts i).encode.toShape (D i) C,
      TraceTransport.Transport.Code (physicalGoodOwner ts D i C) a))

noncomputable def encodePhysicalComponent {k : ℕ} (ts : Fin k → SquareTree)
    (D : PhysicalCuts ts) (i j : Fin k)
    (C : PhysicalCut.Component (ts i).encode.toShape (D i))
    (hC : PhysicalCut.HasSquare (ts i).encode.toShape (D i) C)
    (T : PhysicalComponentTransport ts D i j C) :=
  TraceTransport.Transport.encode (PhysicalCut.rootSquare (ts i).encode.toShape (D i) C hC)
    (PhysicalCut.sourceEnter (ts i).encode.toShape (D i) C hC
      (fun a => (ts i).rowPairCoordinates a.val)) T

private theorem compressedCode_columns_le_two (t : SquareTree)
    (c : Fin t.encode.toShape.circles) : (∑ b, t.encode.toShape.index b c) ≤ 2 := by
  have h := encoded_column_sum_le_two t.compress
  rw [SquareTree.encode_compress] at h
  exact h c

/-- The actual source-only encoder is injective on all full component
transports into a prescribed target block. -/
theorem encodePhysicalComponent_injective {k : ℕ} (ts : Fin k → SquareTree)
    (D : PhysicalCuts ts) (i j : Fin k)
    (C : PhysicalCut.Component (ts i).encode.toShape (D i))
    (hC : PhysicalCut.HasSquare (ts i).encode.toShape (D i) C) :
    Function.Injective (encodePhysicalComponent ts D i j C hC) :=
  TraceTransport.Transport.encode_injective _ _
    (PhysicalCut.sourceRank (ts i).encode.toShape (D i) C hC
      (fun a => (ts i).rowPairCoordinates a.val))
    (PhysicalCut.sourcePredecessor (ts i).encode.toShape (D i) C hC
      (fun a => (ts i).rowPairCoordinates a.val))
    (PhysicalCut.circle_covered (ts i).encode.toShape (D i) C hC)
    (compressedCode_columns_le_two (ts j))

noncomputable def encodePhysicalComponentSigma {k : ℕ} (ts : Fin k → SquareTree)
    (D : PhysicalCuts ts) (i : Fin k)
    (C : PhysicalCut.Component (ts i).encode.toShape (D i))
    (hC : PhysicalCut.HasSquare (ts i).encode.toShape (D i) C)
    (P : Σ j : Fin k, PhysicalComponentTransport ts D i j C) :=
  (⟨P.1, encodePhysicalComponent ts D i P.1 C hC P.2⟩ :
    Σ j : Fin k, TraceTransport.TargetSlot (ts j).encode.toShape ×
      (∀ a : PhysicalCut.Square (ts i).encode.toShape (D i) C,
        TraceTransport.Transport.Code (physicalGoodOwner ts D i C) a))

theorem encodePhysicalComponentSigma_injective {k : ℕ} (ts : Fin k → SquareTree)
    (D : PhysicalCuts ts) (i : Fin k)
    (C : PhysicalCut.Component (ts i).encode.toShape (D i))
    (hC : PhysicalCut.HasSquare (ts i).encode.toShape (D i) C) :
    Function.Injective (encodePhysicalComponentSigma ts D i C hC) := by
  rintro ⟨j, T⟩ ⟨l, U⟩ h
  have hjl : j = l := congrArg Sigma.fst h
  subst l
  have hcode : encodePhysicalComponent ts D i j C hC T =
      encodePhysicalComponent ts D i j C hC U := eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (Sigma.mk j) (encodePhysicalComponent_injective ts D i j C hC hcode)

/-- The physical slot image associated to one full component transport. -/
noncomputable def physicalComponentMate {k : ℕ} (ts : Fin k → SquareTree) (D : PhysicalCuts ts)
    (i : Fin k) (C : PhysicalCut.Component (ts i).encode.toShape (D i))
    (P : Σ j : Fin k, PhysicalComponentTransport ts D i j C)
    (a : PhysicalCut.Square (ts i).encode.toShape (D i) C)
    (s : (ts i).encode.toShape.RowSlot a.val) :
    FourierSlotOccurrence (fun i => (ts i).encode.toShape) :=
  rowSlotOccurrence P.1 (P.2.square a) (P.2.slot a s)

section Actual

variable {k : ℕ} (ts : Fin k → SquareTree) (d : ℕ)
variable (p : TraceOverlapPattern (fun i => (ts i).encode.toShape))
variable (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
variable (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
variable (D : PhysicalCuts ts) (hD : ∀ i, regularDeleted p i = D i)

/-- The selected partner and full transport have an actual mate certificate. -/
noncomputable def actualPhysicalComponentData (i : Fin k)
    (C : PhysicalCut.Component (ts i).encode.toShape (D i))
    (hC : PhysicalCut.HasSquare (ts i).encode.toShape (D i) C) :
    Σ j : Fin k, PhysicalComponentTransport ts D i j C :=
  let hex := physicalComponentWickTransport_exists ts d p hindex h W D hD i C hC
  ⟨hex.choose, hex.choose_spec.2.choose⟩

theorem actualPhysicalComponentData_ne (i : Fin k)
    (C : PhysicalCut.Component (ts i).encode.toShape (D i))
    (hC : PhysicalCut.HasSquare (ts i).encode.toShape (D i) C) :
    i ≠ (actualPhysicalComponentData ts d p hindex h W D hD i C hC).1 :=
  (physicalComponentWickTransport_exists ts d p hindex h W D hD i C hC).choose_spec.1

theorem actualPhysicalComponentData_mate (i : Fin k)
    (C : PhysicalCut.Component (ts i).encode.toShape (D i))
    (hC : PhysicalCut.HasSquare (ts i).encode.toShape (D i) C)
    (a : PhysicalCut.Square (ts i).encode.toShape (D i) C)
    (s : (ts i).encode.toShape.RowSlot a.val) :
    W.mate (rowSlotOccurrence i a.val s) = physicalComponentMate ts D i C
      (actualPhysicalComponentData ts d p hindex h W D hD i C hC) a s :=
  (physicalComponentWickTransport_exists ts d p hindex h W D hD i C hC).choose_spec.2.choose_spec a s

/-- A record is active exactly in the increasing-block direction. Later rows
are recovered from the actual Wick involution and are not encoded a second time. -/
noncomputable def actualPhysicalComponentCode (i : Fin k)
    (C : PhysicalCut.Component (ts i).encode.toShape (D i)) : PhysicalComponentCode ts D i C :=
  if hC : PhysicalCut.HasSquare (ts i).encode.toShape (D i) C then
    let P := actualPhysicalComponentData ts d p hindex h W D hD i C hC
    if i < P.1 then some (encodePhysicalComponentSigma ts D i C hC P) else none
  else none

theorem actualPhysicalComponentCode_of_forward (i : Fin k)
    (C : PhysicalCut.Component (ts i).encode.toShape (D i))
    (hC : PhysicalCut.HasSquare (ts i).encode.toShape (D i) C)
    (hforward : i < (actualPhysicalComponentData ts d p hindex h W D hD i C hC).1) :
    actualPhysicalComponentCode ts d p hindex h W D hD i C =
      some (encodePhysicalComponentSigma ts D i C hC
        (actualPhysicalComponentData ts d p hindex h W D hD i C hC)) := by
  rw [actualPhysicalComponentCode, dite_eq_left hC, ite_eq_left hforward]

end Actual

/-- Equal active component codes recover all the actual earlier slot mates
in that physical component, for two different overlap patterns. -/
theorem actualPhysicalComponentCode_eq_forward_mates {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (p q : TraceOverlapPattern (fun i => (ts i).encode.toShape))
    (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (D : PhysicalCuts ts) (hDp : ∀ i, regularDeleted p i = D i) (hDq : ∀ i, regularDeleted q i = D i)
    (i : Fin k) (C : PhysicalCut.Component (ts i).encode.toShape (D i))
    (hC : PhysicalCut.HasSquare (ts i).encode.toShape (D i) C)
    (hcodes : actualPhysicalComponentCode ts d p hindex hp W D hDp i C =
      actualPhysicalComponentCode ts d q hindex hq V D hDq i C)
    (hforward : i < (actualPhysicalComponentData ts d p hindex hp W D hDp i C hC).1) :
    ∀ (a : PhysicalCut.Square (ts i).encode.toShape (D i) C)
      (s : (ts i).encode.toShape.RowSlot a.val), W.mate (rowSlotOccurrence i a.val s) =
        V.mate (rowSlotOccurrence i a.val s) := by
  classical
  let P := actualPhysicalComponentData ts d p hindex hp W D hDp i C hC
  let Q := actualPhysicalComponentData ts d q hindex hq V D hDq i C hC
  have hpcode := actualPhysicalComponentCode_of_forward ts d p hindex hp W D hDp i C hC hforward
  have hqforward : i < Q.1 := by
    by_contra hn
    have hqcode : actualPhysicalComponentCode ts d q hindex hq V D hDq i C = none := by
      rw [actualPhysicalComponentCode, dite_eq_left hC, ite_eq_right hn]
    rw [hpcode, hqcode] at hcodes
    cases hcodes
  have hqcode := actualPhysicalComponentCode_of_forward ts d q hindex hq V D hDq i C hC hqforward
  have hecode : encodePhysicalComponentSigma ts D i C hC P =
      encodePhysicalComponentSigma ts D i C hC Q :=
    Option.some.inj (hpcode.symm.trans (hcodes.trans hqcode))
  have hPQ : P = Q := encodePhysicalComponentSigma_injective ts D i C hC hecode
  intro a s
  exact (actualPhysicalComponentData_mate ts d p hindex hp W D hDp i C hC a s).trans
    ((congrArg (fun A => physicalComponentMate ts D i C A a s) hPQ).trans
      (actualPhysicalComponentData_mate ts d q hindex hq V D hDq i C hC a s).symm)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `wick_reconstruction` -/

section

/-!
# Reconstruction from actual compressed component codes

The outer record consists of the two actual exceptional partitions. These
physical occurrence sets determine all cuts and component codebooks. The
inner record stores explicit mates only on exceptional-square rows, and one
compressed transport on each earlier regular component. There is no hidden
overlap-dependent component index in the ambient code type.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open BipartiteShape

abbrev ExceptionalVertexData {k : ℕ} (ts : Fin k → SquareTree) :=
  ExceptionalPartitionRecord (SquareOccurrence (fun i => (ts i).encode.toShape)) ×
    ExceptionalPartitionRecord (CircleOccurrence (fun i => (ts i).encode.toShape))

/-- The physical cuts are computed solely from the stored exceptional
occurrence subsets; their restricted setoids do not affect these cuts. -/
noncomputable def exceptionalDataCuts {k : ℕ} (ts : Fin k → SquareTree)
    (E : ExceptionalVertexData ts) : PhysicalCuts ts := fun i =>
  Finset.univ.filter (fun x => match x with
    | .inl a => (⟨i, a⟩ : SquareOccurrence (fun i => (ts i).encode.toShape)) ∈ E.1.1
    | .inr c => (⟨i, c⟩ : CircleOccurrence (fun i => (ts i).encode.toShape)) ∈ E.2.1)

noncomputable def actualExceptionalVertexData {k : ℕ} (ts : Fin k → SquareTree)
    (p : TraceOverlapPattern (fun i => (ts i).encode.toShape)) : ExceptionalVertexData ts :=
  (exceptionalPartitionRecord p.square Sigma.fst,
    exceptionalPartitionRecord p.circle Sigma.fst)

/-- For actual exceptional data the physical cut is exactly the previously
constructed regular-vertex deletion set. -/
theorem regularDeleted_eq_exceptionalDataCuts {k : ℕ} (ts : Fin k → SquareTree)
    (p : TraceOverlapPattern (fun i => (ts i).encode.toShape))
    (E : ExceptionalVertexData ts) (hE : actualExceptionalVertexData ts p = E)
    (i : Fin k) : regularDeleted p i = exceptionalDataCuts ts E i := by
  classical
  subst E
  apply Finset.ext
  intro x
  unfold regularDeleted exceptionalDataCuts
  dsimp only [actualExceptionalVertexData, exceptionalPartitionRecord]
  constructor
  · intro hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hh := (Finset.mem_filter.mp hx).2
    cases x with
    | inl a =>
      change (⟨i, a⟩ : SquareOccurrence (fun i => (ts i).encode.toShape)) ∈
        exceptionalOccurrences p.square Sigma.fst
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
    | inr c =>
      change (⟨i, c⟩ : CircleOccurrence (fun i => (ts i).encode.toShape)) ∈
        exceptionalOccurrences p.circle Sigma.fst
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
  · intro hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hh := (Finset.mem_filter.mp hx).2
    cases x with
    | inl a =>
      change (⟨i, a⟩ : SquareOccurrence (fun i => (ts i).encode.toShape)) ∈
        exceptionalOccurrences p.square Sigma.fst at hh
      exact (Finset.mem_filter.mp hh).2
    | inr c =>
      change (⟨i, c⟩ : CircleOccurrence (fun i => (ts i).encode.toShape)) ∈
        exceptionalOccurrences p.circle Sigma.fst at hh
      exact (Finset.mem_filter.mp hh).2

private theorem exceptionalSquare_mem_deleted_iff {k : ℕ}
    (ts : Fin k → SquareTree) (p : TraceOverlapPattern (fun i => (ts i).encode.toShape))
    (i : Fin k) (b : Fin (ts i).encode.toShape.squares) :
    (.inl b : (ts i).encode.toShape.Vertex) ∈ regularDeleted p i ↔
      (⟨i, b⟩ : SquareOccurrence (fun i => (ts i).encode.toShape)) ∈
        exceptionalSquareOccurrences p := by
  classical
  have hclass : (⟨i, b⟩ : SquareOccurrence (fun i => (ts i).encode.toShape)) ∈
      exceptionalSquareOccurrences p ↔ Quotient.mk p.square ⟨i, b⟩ ∈ exceptionalSquares p := by
    constructor
    · intro hb
      exact (Finset.mem_filter.mp hb).2
    · intro hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  exact (not_iff_not.mp (square_not_mem_regularDeleted p i b)).trans hclass.symm

/-- Only exceptional-square slots are stored explicitly. Slots attached to
regular squares are reconstructed from their earlier component transport. -/
abbrev ExceptionalSquareSlots {k : ℕ} (ts : Fin k → SquareTree)
    (E : ExceptionalVertexData ts) :=
  {s : FourierSlotOccurrence (fun i => (ts i).encode.toShape) //
    (.inl s.1.2.1 : (ts s.1.1).encode.toShape.Vertex) ∈ exceptionalDataCuts ts E s.1.1}

structure CompressedMateData {k : ℕ} (ts : Fin k → SquareTree)
    (E : ExceptionalVertexData ts) where
  exceptionalMate : ExceptionalSquareSlots ts E →
    FourierSlotOccurrence (fun i => (ts i).encode.toShape)
  component : ∀ (i : Fin k)
    (C : PhysicalCut.Component (ts i).encode.toShape (exceptionalDataCuts ts E i)),
    PhysicalComponentCode ts (exceptionalDataCuts ts E) i C

abbrev NonzeroEncodedPatternWick {k : ℕ} (ts : Fin k → SquareTree) (d : ℕ) :=
  {P : PatternWickWitness (fun i => (ts i).encode.toShape) // overlapMoment d P.1 ≠ 0}

noncomputable def nonzeroExceptionalVertexData {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (P : NonzeroEncodedPatternWick ts d) : ExceptionalVertexData ts :=
  actualExceptionalVertexData ts P.val.1

abbrev ExceptionalDataFiber {k : ℕ} (ts : Fin k → SquareTree) (d : ℕ)
    (E : ExceptionalVertexData ts) :=
  {P : NonzeroEncodedPatternWick ts d // nonzeroExceptionalVertexData ts d P = E}

noncomputable def encodeExceptionalDataFiber {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (E : ExceptionalVertexData ts) (P : ExceptionalDataFiber ts d E) :
    CompressedMateData ts E where
  exceptionalMate s := P.val.val.2.mate s.val
  component i C := actualPhysicalComponentCode ts d P.val.val.1 hindex P.val.property
    P.val.val.2 (exceptionalDataCuts ts E)
    (regularDeleted_eq_exceptionalDataCuts ts P.val.val.1 E P.property) i C

/-- Equal compressed data in a fixed exceptional-data fiber recovers the
entire mate permutation, including the unstored later rows. -/
theorem encodeExceptionalDataFiber_mate_eq {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (E : ExceptionalVertexData ts) (P Q : ExceptionalDataFiber ts d E)
    (hcode : encodeExceptionalDataFiber ts d hindex E P =
      encodeExceptionalDataFiber ts d hindex E Q) : P.val.val.2.mate = Q.val.val.2.mate := by
  classical
  let p := P.val.val.1
  let q := Q.val.val.1
  let W := P.val.val.2
  let V := Q.val.val.2
  let D := exceptionalDataCuts ts E
  have hDp : ∀ i, regularDeleted p i = D i :=
    regularDeleted_eq_exceptionalDataCuts ts p E P.property
  have hDq : ∀ i, regularDeleted q i = D i :=
    regularDeleted_eq_exceptionalDataCuts ts q E Q.property
  apply W.mate_eq_of_exceptional_and_forward V
  · intro x hx
    have hmem : (.inl x.1.2.1 : (ts x.1.1).encode.toShape.Vertex) ∈ D x.1.1 := by
      rw [← hDp x.1.1]
      exact (exceptionalSquare_mem_deleted_iff ts p x.1.1 x.1.2.1).mpr hx
    exact congrFun (congrArg CompressedMateData.exceptionalMate hcode) ⟨x, hmem⟩
  · intro x hx hlt
    rcases x with ⟨⟨i, b, c⟩, r⟩
    have hret : (.inl b : (ts i).encode.toShape.Vertex) ∉ D i := by
      rw [← hDp i]
      exact fun hh => hx ((exceptionalSquare_mem_deleted_iff ts p i b).mp hh)
    let C : PhysicalCut.Component (ts i).encode.toShape (D i) :=
      Quotient.mk (PhysicalCut.componentSetoid (ts i).encode.toShape (D i)) ⟨.inl b, hret⟩
    let a : PhysicalCut.Square (ts i).encode.toShape (D i) C :=
      ⟨b, (PhysicalCut.not_mem_componentDeleted_iff (ts i).encode.toShape (D i) C (.inl b)).mpr
        ⟨hret, rfl⟩⟩
    have hC : PhysicalCut.HasSquare (ts i).encode.toShape (D i) C := ⟨a⟩
    have hmate := actualPhysicalComponentData_mate ts d p hindex P.val.property W D hDp i C hC
      a ⟨c, r⟩
    have hforward : i < (actualPhysicalComponentData ts d p hindex P.val.property W D hDp i C hC).1 := by
      have hblock := congrArg (fun y => y.1.1) hmate
      change (W.mate (rowSlotOccurrence i b ⟨c, r⟩)).1.1 = _ at hblock
      exact hblock ▸ hlt
    have hcomponents : actualPhysicalComponentCode ts d p hindex P.val.property W D hDp i C =
        actualPhysicalComponentCode ts d q hindex Q.val.property V D hDq i C :=
      congrFun (congrFun (congrArg CompressedMateData.component hcode) i) C
    exact actualPhysicalComponentCode_eq_forward_mates ts d p q hindex P.val.property Q.val.property
      W V D hDp hDq i C hC hcomponents hforward a ⟨c, r⟩

private theorem encoded_rows_nonisolated {k : ℕ} (ts : Fin k → SquareTree)
    (i : Fin k) (b : Fin (ts i).encode.toShape.squares) :
    ∃ c, 0 < (ts i).encode.toShape.index b c := by
  have hh := Cactus.encode_square_not_isolated (ts i).compress
  rw [SquareTree.encode_compress] at hh
  obtain ⟨c, hc⟩ := hh b
  exact ⟨c, Nat.pos_of_ne_zero hc⟩

private theorem encoded_columns_nonisolated {k : ℕ} (ts : Fin k → SquareTree)
    (i : Fin k) (c : Fin (ts i).encode.toShape.circles) :
    ∃ b, 0 < (ts i).encode.toShape.index b c := by
  have hh := Cactus.encode_circle_not_isolated (ts i).compress
  rw [SquareTree.encode_compress] at hh
  obtain ⟨b, hb⟩ := hh c
  exact ⟨b, Nat.pos_of_ne_zero hb⟩

/-- Actual compressed component data determine both the overlap pattern and
all Wick pairings. This is a genuine physical encoding, with no reconstruction
hypothesis supplied by the caller. -/
theorem encodeExceptionalDataFiber_injective {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (E : ExceptionalVertexData ts) :
    Function.Injective (encodeExceptionalDataFiber ts d hindex E) := by
  intro P Q hcode
  have hm := encodeExceptionalDataFiber_mate_eq ts d hindex E P Q hcode
  have hE : actualExceptionalVertexData ts P.val.val.1 =
      actualExceptionalVertexData ts Q.val.val.1 := P.property.trans Q.property.symm
  have hrecord : patternWickRecord P.val.val = patternWickRecord Q.val.val := by
    apply Prod.ext
    · exact congrArg (fun A : ExceptionalVertexData ts => A.1) hE
    · exact Prod.ext (congrArg (fun A : ExceptionalVertexData ts => A.2) hE) hm
  have hPQ := patternWickRecord_injective (encoded_rows_nonisolated ts)
    (encoded_columns_nonisolated ts) hrecord
  exact Subtype.ext (Subtype.ext hPQ)

abbrev CompressedPatternWickCode {k : ℕ} (ts : Fin k → SquareTree) :=
  Σ E : ExceptionalVertexData ts, CompressedMateData ts E

/-- The global code is the dependent sum of the explicitly constructed fiber
codes. Its type does not contain a latent overlap pattern or Wick witness. -/
noncomputable def compressedPatternWickCode {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2) :
    NonzeroEncodedPatternWick ts d → CompressedPatternWickCode ts :=
  Sigma.map id (encodeExceptionalDataFiber ts d hindex) ∘
    (Equiv.sigmaFiberEquiv (nonzeroExceptionalVertexData ts d)).symm

/-- The concrete global compression is injective. The later counting theorem
can restrict its active component rows and exceptional subsets to their
proved physical budgets without changing this reconstruction map. -/
theorem compressedPatternWickCode_injective {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2) :
    Function.Injective (compressedPatternWickCode ts d hindex) :=
  (Function.injective_id.sigma_map (encodeExceptionalDataFiber_injective ts d hindex)).comp
    (Equiv.sigmaFiberEquiv (nonzeroExceptionalVertexData ts d)).symm.injective

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
