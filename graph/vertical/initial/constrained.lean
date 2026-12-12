import graph.vertical.initial.literal.padded_compression_code
import graph.vertical.initial.observable_endpoint_constraints
import graph.vertical.initial.row.flag_transport
import graph.vertical.initial.refinement_mass
import graph.vertical.initial.noise_normalization

/-!
# Constrained

This module collects the following parts, each in its own section:

- `constrained_compression_code`: A common constrained finite alphabet for actual minimal configurations
- `constrained_alphabet_count`: Counting the common observable constrained alphabet
-/

/-! ## `constrained_compression_code` -/

section

/-! # A common constrained finite alphabet for actual minimal configurations

All endpoint maps come from the stored literal marks, refund metadata and
role support. The metadata guards and packet restrictions are proved for
every actual configuration. The normal row domain is packet-decoded; no
unknown rooted pattern or original sector word indexes this code type.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open RootedRolePacket AlternatingCycle CycleWalk
open OriginalEstimatesProof.JointRowPartition

abbrev ObservableCompressionSupport {q : ℕ} (τ : Fin (2*q) → FramedShape)
    (f : EndpointRefundMetadata (2*q)) (M r : ℕ) :=
  {X : Finset (RowOccurrence τ) // X.card=M ∧ EndpointSupportValid τ f X ∧
    f.selectedCount≤ M ∧ 2*M-f.selectedCount≤4*q+4*r-2}

abbrev ObservableCompressionFiber {q : ℕ} (τ : Fin (2*q) → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (z : ∀ b,LiteralMark (τ b))
    (f : EndpointRefundMetadata (2*q)) (M r : ℕ) (X : ObservableCompressionSupport τ f M r) :=
  EndpointRecoveredRowAlphabet τ hshape X.val
      (observableEndpointToken τ f X.val X.property.2.1) (observableEndpointSide f)
      (observableEndpointAnchor τ z f) ×
    BoundedTargetTape.Tape (TraceCircleIndex τ×Bool) ((4*q+4*r-2)+f.selectedCount-2*M)

abbrev ObservableConstrainedCompressionCode {q : ℕ} (τ : Fin (2*q) → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (r : ℕ) :=
  Σ z : (∀ b,LiteralMark (τ b)),Σ f : EndpointRefundMetadata (2*q),
    Σ M : Fin (3*q+r+1),Σ X : ObservableCompressionSupport τ f M.val r,
      ObservableCompressionFiber τ hshape z f M.val r X

noncomputable instance observableCompressionFiberFintype {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (z : ∀ b,LiteralMark (τ b)) (f : EndpointRefundMetadata (2*q)) (M r : ℕ)
    (X : ObservableCompressionSupport τ f M r) :
    Fintype (ObservableCompressionFiber τ hshape z f M r X) := Fintype.ofFinite _

noncomputable instance observableConstrainedCompressionCodeFintype {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b)) (r : ℕ) :
    Fintype (ObservableConstrainedCompressionCode τ hshape r) := Fintype.ofFinite _

/-- The ORIGINAL marked pairing bounds actual role metadata in the whole
excess-at-most-r slice; no completed all0 marking is used. -/
theorem literalRecoveredRowCode_card_le_trace_excess {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 5) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (r : ℕ)
    (C : LiteralCompressionExcessSlice τ k r) :
    (literalRecoveredRowCode τ k (by omega) hshape C.val).1.card≤3*q+r := by
  have hgap := dimensionDeficit_ge_traceOrder C.val.2.1 k C.val.2.2.val hq hshape C.val.2.2.property.1
  have hδ : dimensionDeficit C.val.2.1=(q : ℤ)+
      (((dimensionDeficit C.val.2.1-(q : ℤ)).toNat : ℕ) : ℤ) := by
    have ht := Int.toNat_of_nonneg (sub_nonneg.mpr hgap)
    omega
  have hM := rootedRowRoleSupport_card_add_one_le_three_traceOrder_add_excess
    C.val.2.1 k C.val.2.2.val hq hshape C.val.2.2.property.1 hδ
  have hex := C.property
  have hcap : (rootedRowRoleSupport C.val.2.1).card≤3*q+r := by omega
  simpa only [literalRecoveredRowCode_support,literalCompressionCode_support] using hcap

/-- The recovered packet obeys the same observable endpoint constraints as
the actual metadata. Expanding the recovered row code proves this transport;
no extra compatible packet is selected. -/
theorem literalRecoveredRowCode_endpoint_constraints {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k)
    (hvalid : EndpointSupportValid τ (literalCompressionRefundMetadata τ k hK hshape C)
      (literalRecoveredRowCode τ k hK hshape C).1) :
    ∀ i,classPacketEndpoints (literalRecoveredRowCode τ k hK hshape C).2.1.2
      (markedEndpointPosition
        (observableEndpointToken τ (literalCompressionRefundMetadata τ k hK hshape C)
          (literalRecoveredRowCode τ k hK hshape C).1 hvalid)
        (observableEndpointSide (literalCompressionRefundMetadata τ k hK hshape C))
        (literalRecoveredRowCode τ k hK hshape C).2.1.1 i)=
      observableEndpointAnchor τ C.1 (literalCompressionRefundMetadata τ k hK hshape C) i := by
  let f := literalCompressionRefundMetadata τ k hK hshape C
  let Pred : ActualRowCompressionData τ → Prop := fun D =>
    ∀ hv : EndpointSupportValid τ f D.support,
      ∀ i,classPacketEndpoints D.packet.2
        (markedEndpointPosition (observableEndpointToken τ f D.support hv)
          (observableEndpointSide f) D.packet.1 i)=observableEndpointAnchor τ C.1 f i
  have hactual : Pred (literalCompressionCode τ k hK hshape C).2.rows := by
    intro hv
    exact literalCompressionPacket_endpoint_constraints τ k hK hshape C hv
  have hrec : Pred (expandRecoveredRowCode τ hshape (literalRecoveredRowCode τ k hK hshape C)) := by
    rw [expand_literalRecoveredRowCode]
    exact hactual
  exact hrec hvalid

set_option maxHeartbeats 800000 in
/-- Every actual configuration satisfies all common observable metadata
guards and the endpoint-restricted packet fiber. -/
noncomputable def observableConstrainedCompressionCode {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 5) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (r : ℕ)
    (C : LiteralCompressionExcessSlice τ k r) : ObservableConstrainedCompressionCode τ hshape r := by
  let rr := literalRecoveredRowCode τ k (by omega) hshape C.val
  let f := literalCompressionRefundMetadata τ k (by omega) hshape C.val
  have hM : rr.1.card≤3*q+r := literalRecoveredRowCode_card_le_trace_excess τ k hq hshape r C
  let M : Fin (3*q+r+1) := ⟨rr.1.card,by omega⟩
  have hvalid : EndpointSupportValid τ f rr.1 := by
    simpa only [rr,f,literalRecoveredRowCode_support] using
      literalCompressionEndpointSupportValid τ k (by omega) hshape C.val
  have ht : f.selectedCount≤ rr.1.card := by
    simpa only [rr,f,literalRecoveredRowCode_support] using
      literalCompressionRefundMetadata_selectedCount_le_support τ k (by omega) hshape C.val
  have hd : 2*rr.1.card-f.selectedCount≤4*q+4*r-2 := by
    simpa only [rr,f,literalRecoveredRowCode_support] using
      (literalCompressionCode_observable_tape_cap τ k hq hshape C.val r C.property).2.1
  let X : ObservableCompressionSupport τ f M.val r := ⟨rr.1,rfl,hvalid,ht,hd⟩
  refine ⟨C.val.1,f,M,X,?_,literalPaddedTargetTape τ k hq hshape r C⟩
  refine ⟨⟨rr.2.1,?_⟩,rr.2.2⟩
  exact literalRecoveredRowCode_endpoint_constraints τ k (by omega) hshape C.val X.property.2.1

/-- The finite reader merely forgets the proved guards, expands the
packet-decoded rows and reads the bounded tape's actual symbols. -/
noncomputable def decodeObservableConstrainedCompressionCode {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b)) (r : ℕ)
    (code : ObservableConstrainedCompressionCode τ hshape r) :
    (∀ b,LiteralMark (τ b)) × ActualCompressionCode τ :=
  ⟨code.1,⟨expandRecoveredRowCode τ hshape
      ⟨code.2.2.2.1.val,code.2.2.2.2.1.1.val,code.2.2.2.2.1.2⟩,
    code.2.2.2.2.2.val⟩⟩

set_option maxHeartbeats 800000 in
/-- Actual constrained decoding returns exactly the previously verified
literal compression code, preserving every true packet, cell and tape. -/
theorem decode_observableConstrainedCompressionCode {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 5) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (r : ℕ)
    (C : LiteralCompressionExcessSlice τ k r) :
    decodeObservableConstrainedCompressionCode τ hshape r
        (observableConstrainedCompressionCode τ k hq hshape r C)=
      literalCompressionCode τ k (by omega) hshape C.val := by
  apply Prod.ext
  · rfl
  · apply congrArg₂ (ActualCompressionCode.mk (τ:=τ))
    · exact expand_literalRecoveredRowCode τ k (by omega) hshape C.val
    · rfl

set_option maxHeartbeats 800000 in
/-- The entire actual excess slice injects into one common constrained
finite code type with no pattern or sector-word domain index. -/
theorem observableConstrainedCompressionCode_injective {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 5) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (r : ℕ) :
    Function.Injective (observableConstrainedCompressionCode τ k hq hshape r) := by
  intro A B h
  apply Subtype.ext
  apply literalCompressionCode_injective τ k (by omega) hshape
  have hd := congrArg (decodeObservableConstrainedCompressionCode τ hshape r) h
  simpa only [decode_observableConstrainedCompressionCode] using hd

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `constrained_alphabet_count` -/

section

/-! # Counting the common observable constrained alphabet

The alphabet has only fixed source-family indices: literal marks, three-state
refund metadata, a bounded support-size stratum, a valid literal support,
its endpoint-restricted packet and packet-decoded cells, and one bounded
joined tape. Invalid metadata have empty support fibers. No unknown rooted
pattern, independent token/anchor selector, or stream-length field is counted.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open RootedRolePacket AlternatingCycle CycleWalk
open OriginalEstimatesProof.JointRowPartition

section
variable {q : ℕ} (τ : Fin (2*q) → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))

private abbrev ConstrainedCountFiber (z : ∀ b,LiteralMark (τ b))
    (f : EndpointRefundMetadata (2*q)) (M r : ℕ)
    (X : ObservableCompressionSupport τ f M r) :=
  EndpointRecoveredRowAlphabet τ hshape X.val
    (observableEndpointToken τ f X.val X.property.2.1)
    (observableEndpointSide f) (observableEndpointAnchor τ z f) ×
      BoundedTargetTape.Tape (TraceCircleIndex τ×Bool)
        ((4*q+4*r-2)+f.selectedCount-2*M)

private abbrev ConstrainedSizeAlphabet (z : ∀ b,LiteralMark (τ b))
    (f : EndpointRefundMetadata (2*q)) (M r : ℕ) :=
  Σ X : ObservableCompressionSupport τ f M r,ConstrainedCountFiber τ hshape z f M r X

/-- Restricting fixed-cardinality supports by observable validity cannot
introduce a new choice or an additional address factor. -/
theorem observableCompressionSupport_card_le {B M r : ℕ}
    (f : EndpointRefundMetadata (2*q)) (hB : ∀ b,(τ b).squares+1≤ B) :
    Nat.card (ObservableCompressionSupport τ f M r)≤2^(2*q+M)*B^M := by
  have hi : Function.Injective (fun X : ObservableCompressionSupport τ f M r =>
      (⟨X.val,X.property.1⟩ : {X : Finset (RowOccurrence τ) // X.card=M})) := by
    intro X Y h
    exact Subtype.ext (congrArg
      (fun Z : {X : Finset (RowOccurrence τ) // X.card=M} => Z.val) h)
  exact (Nat.card_le_card_of_injective _ hi).trans (originalRowSupport_card_le τ hB)

private theorem constrainedCountFiber_card_le (z : ∀ b,LiteralMark (τ b))
    (f : EndpointRefundMetadata (2*q)) (M r U : ℕ)
    (hU : 1≤ U) (hA : Nat.card (TraceCircleIndex τ×Bool)≤ U)
    (hH : Fintype.card (RowOccurrence τ)≤ U)
    (X : ObservableCompressionSupport τ f M r) :
    Nat.card (ConstrainedCountFiber τ hshape z f M r X)≤
      (10590^M*17010^(Fintype.card (RowOccurrence τ)-M))*2^(4*q+4*r-2)*
        U^(4*q+4*r-2) := by
  have ht := X.property.2.2.1
  have hd := X.property.2.2.2
  have hc := X.property.1
  have hdegree : 2*X.val.card-f.selectedCount+
      ((4*q+4*r-2)+f.selectedCount-2*M)≤4*q+4*r-2 := by omega
  have hL : (4*q+4*r-2)+f.selectedCount-2*M≤4*q+4*r-2 := by omega
  have hp := endpointRecoveredRowAlphabet_tape_card_le_of_degree τ hshape X.val
    (observableEndpointToken τ f X.val X.property.2.1)
    (observableEndpointSide f) (observableEndpointAnchor τ z f)
    ((4*q+4*r-2)+f.selectedCount-2*M) U (4*q+4*r-2) hU hA hH hdegree
  have htwo : (2 : ℕ)^((4*q+4*r-2)+f.selectedCount-2*M)≤2^(4*q+4*r-2) :=
    Nat.pow_le_pow_right (by decide : 0<2) hL
  simpa only [hc] using hp.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htwo))

private def constrainedSizeFactor (q r H B M : ℕ) : ℕ :=
  if M≤ H then (2^(2*q+M)*B^M)*(10590^M*17010^(H-M))*2^(4*q+4*r-2) else 0

private theorem constrainedSizeAlphabet_card_le {B : ℕ}
    (z : ∀ b,LiteralMark (τ b)) (f : EndpointRefundMetadata (2*q)) (M r U : ℕ)
    (hB : ∀ b,(τ b).squares+1≤ B)
    (hU : 1≤ U) (hA : Nat.card (TraceCircleIndex τ×Bool)≤ U)
    (hH : Fintype.card (RowOccurrence τ)≤ U) :
    Nat.card (ConstrainedSizeAlphabet τ hshape z f M r)≤
      constrainedSizeFactor q r (Fintype.card (RowOccurrence τ)) B M*U^(4*q+4*r-2) := by
  let : Fintype (ObservableCompressionSupport τ f M r) := Fintype.ofFinite _
  by_cases hm : M≤ Fintype.card (RowOccurrence τ)
  · rw [constrainedSizeFactor,ite_eq_left hm,Nat.card_sigma]
    calc
      _≤∑ _X : ObservableCompressionSupport τ f M r,
          (10590^M*17010^(Fintype.card (RowOccurrence τ)-M))*2^(4*q+4*r-2)*
            U^(4*q+4*r-2) := Finset.sum_le_sum (fun X _ =>
        constrainedCountFiber_card_le τ hshape z f M r U hU hA hH X)
      _=Nat.card (ObservableCompressionSupport τ f M r)*
          ((10590^M*17010^(Fintype.card (RowOccurrence τ)-M))*2^(4*q+4*r-2)*
            U^(4*q+4*r-2)) := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
          Nat.card_eq_fintype_card,Nat.cast_id]
      _≤(2^(2*q+M)*B^M)*
          ((10590^M*17010^(Fintype.card (RowOccurrence τ)-M))*2^(4*q+4*r-2)*
            U^(4*q+4*r-2)) :=
        Nat.mul_le_mul_right _ (observableCompressionSupport_card_le τ f hB)
      _=_ := by ring
  · have : IsEmpty (ObservableCompressionSupport τ f M r) := ⟨fun X => by
      have hc := X.property.1
      have hb := Finset.card_le_univ X.val
      omega⟩
    have hz : Nat.card (ConstrainedSizeAlphabet τ hshape z f M r)=0 :=
      Finite.card_eq_zero_iff.mpr inferInstance
    rw [hz]
    exact Nat.zero_le _

/-- The support-size sum is paid by the already proved joint numerical
margin. There is no extra independent global-copy power per role token. -/
private theorem constrainedSizeFactor_sum_le (r V H : ℕ)
    (hH : 3*H≤(2*q)*(V+2)) (hV : 1≤ V) :
    ((2*V+2)^(2*q)*3^(2*q))*
        (∑ M : Fin (3*q+r+1),constrainedSizeFactor q r H (V+2) M.val)≤
      (729*(768*474552))^(2*q)*27^((2*q)*V)*(192*V)^r := by
  let n := 3*q+r+1
  let A := (2*V+2)^(2*q)*3^(2*q)
  let T := (729*(768*474552))^(2*q)*27^((2*q)*V)*(192*V)^r
  have hpoint (M : Fin n) : n*(A*constrainedSizeFactor q r H (V+2) M.val)≤ T := by
    by_cases hm : M.val≤ H
    · have hp := joint_metadata_original_budget_le q r M.val H V (4*q+4*r-2)
        hm (by have hh := M.isLt;dsimp [n] at hh;omega) hH hV (by omega)
      dsimp [constrainedSizeFactor]
      rw [ite_eq_left hm]
      change n*(A*((2^(2*q+M.val)*(V+2)^M.val)*
        (10590^M.val*17010^(H-M.val))*2^(4*q+4*r-2)))≤ T
      convert hp using 1
      dsimp [n,A,T]
      ring
    · simp only [constrainedSizeFactor,ite_eq_right hm,Nat.mul_zero,Nat.zero_le]
  have hs : n*(A*(∑ M : Fin n,constrainedSizeFactor q r H (V+2) M.val))≤ n*T := by
    calc
      _=∑ M : Fin n,n*(A*constrainedSizeFactor q r H (V+2) M.val) := by
        rw [Finset.mul_sum,Finset.mul_sum]
      _≤∑ _M : Fin n,T := Finset.sum_le_sum (fun M _ => hpoint M)
      _=n*T := by simp
  have hn : 0< n := by dsimp [n];omega
  by_contra hh
  have hl : T< A*(∑ M : Fin n,constrainedSizeFactor q r H (V+2) M.val) := by
    change ¬A*(∑ M : Fin n,constrainedSizeFactor q r H (V+2) M.val)≤ T at hh
    omega
  exact (not_lt_of_ge hs) (Nat.mul_lt_mul_of_pos_left hl hn)

/-- The entire common constrained alphabet, including every valid finite
support, has the original source budget and the sharp common address degree.
This is a codomain cardinality theorem; its application to actual minimal
configurations uses the separately constructed constrained-code injection. -/
theorem observableConstrainedCompressionCode_card_le (r V U : ℕ)
    (hsize : ∀ b,(τ b).toShape.vertexCount≤ V) (hV : 1≤ V)
    (hU : 1≤ U) (hA : Nat.card (TraceCircleIndex τ×Bool)≤ U)
    (hrow : Fintype.card (RowOccurrence τ)≤ U) :
    Nat.card (ObservableConstrainedCompressionCode τ hshape r)≤
      (729*(768*474552))^(2*q)*27^((2*q)*V)*(192*V)^r*U^(4*q+4*r-2) := by
  have hlocal : ∀ b,(τ b).squares+1≤ V+2 := by
    intro b
    have hb := hsize b
    change (τ b).squares+((τ b).interior+2)≤ V at hb
    omega
  have hbudget : ∀ b,(τ b).squares+((τ b).interior+2)≤ V := hsize
  have hH : 3*Fintype.card (RowOccurrence τ)≤(2*q)*(V+2) := by
    simpa only [Nat.card_eq_fintype_card] using
      physical_rows_triple_le_source_budget τ hshape hbudget
  let S := ∑ M : Fin (3*q+r+1),
    constrainedSizeFactor q r (Fintype.card (RowOccurrence τ)) (V+2) M.val
  have hfixed (z : ∀ b,LiteralMark (τ b)) (f : EndpointRefundMetadata (2*q)) :
      Nat.card (Σ M : Fin (3*q+r+1),ConstrainedSizeAlphabet τ hshape z f M.val r)≤
        S*U^(4*q+4*r-2) := by
    rw [Nat.card_sigma]
    calc
      _≤∑ M : Fin (3*q+r+1),
          constrainedSizeFactor q r (Fintype.card (RowOccurrence τ)) (V+2) M.val*
            U^(4*q+4*r-2) := Finset.sum_le_sum (fun M _ =>
        constrainedSizeAlphabet_card_le τ hshape z f M.val r U hlocal hU hA hrow)
      _=S*U^(4*q+4*r-2) := by rw [Finset.sum_mul]
  have hz : Nat.card (∀ b,LiteralMark (τ b))≤(2*V+2)^(2*q) :=
    literalMark_packets_card_le τ hsize
  have hf : Nat.card (EndpointRefundMetadata (2*q))=3^(2*q) := endpointRefundMetadata_card _
  change Nat.card (Σ z : (∀ b,LiteralMark (τ b)),Σ f : EndpointRefundMetadata (2*q),
    Σ M : Fin (3*q+r+1),ConstrainedSizeAlphabet τ hshape z f M.val r)≤_
  rw [Nat.card_sigma]
  calc
    _≤∑ _z : (∀ b,LiteralMark (τ b)),
        Nat.card (EndpointRefundMetadata (2*q))*(S*U^(4*q+4*r-2)) := by
      apply Finset.sum_le_sum
      intro z _
      rw [Nat.card_sigma]
      calc
        _≤∑ _f : EndpointRefundMetadata (2*q),S*U^(4*q+4*r-2) :=
          Finset.sum_le_sum (fun f _ => hfixed z f)
        _=_ := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
            Nat.card_eq_fintype_card,Nat.cast_id]
    _=Nat.card (∀ b,LiteralMark (τ b))*
        (Nat.card (EndpointRefundMetadata (2*q))*(S*U^(4*q+4*r-2))) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Nat.card_eq_fintype_card,Nat.cast_id]
    _≤(2*V+2)^(2*q)*(3^(2*q)*(S*U^(4*q+4*r-2))) := by
      rw [hf]
      exact Nat.mul_le_mul_right _ hz
    _=(((2*V+2)^(2*q)*3^(2*q))*S)*U^(4*q+4*r-2) := by ring
    _≤_ := Nat.mul_le_mul_right _ (constrainedSizeFactor_sum_le (q := q) r V
      (Fintype.card (RowOccurrence τ)) hH hV)

end
end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
