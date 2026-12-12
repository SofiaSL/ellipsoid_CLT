import graph.varying.word
import graph.core.prefix_atomic_event
import graph.exceptional.packet_recovery
import graph.core.prefix_raw_state

/-!
# Joint exceptional packet

This module collects the following parts, each in its own section:

- `prefix_entering`: The next nonseed entering image is derived across varying words
- `joint_exceptional_packet`: One joint exceptional packet in a common bounded raw address alphabet
-/

/-! ## `prefix_entering` -/

section

/-!
# The next nonseed entering image is derived across varying words

The prefix-local forest supplies an actual lower-rank predecessor. Least
source rank places that predecessor in the decoded raw state. Its revealed
tree transports the predecessor slot to the other word; intrinsic raw
circle-swap locality identifies its next source slot there. Actual retained
Wick commutation then derives the same next entering mate in both words.
No target address, shared predecessor choice, or decoder is assumed.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem retained_slot_node_varying {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (E : Finset (Vertex us))
    (hcut : ∀ j, prefixRawCuts ts D j = prefixRawCuts us E j)
    (a : FourierSlotOccurrence (Shapes ts)) (b : FourierSlotOccurrence (Shapes us))
    (he : rawSlot a = rawSlot b) (ha : (.inr (slotNode ts a) : Vertex ts) ∉ D) :
    (.inr (slotNode us b) : Vertex us) ∉ E := by
  have hi : a.1.1 = b.1.1 := congrArg Prod.fst he
  have hc : a.1.2.2.val = b.1.2.2.val := congrArg (fun z : RawSlot k => z.2.2.1) he
  have hraw : (.inr a.1.2.2.val : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D a.1.1 :=
    ((mem_prefixRawCuts_iff ts D a.1.1 (.inr a.1.2.2)).not).mpr ha
  have hrawSame : (.inr a.1.2.2.val : ℕ ⊕ ℕ) ∉ prefixRawCuts us E a.1.1 := by
    rw [←hcut a.1.1]
    exact hraw
  have hraw' : (.inr b.1.2.2.val : ℕ ⊕ ℕ) ∉ prefixRawCuts us E b.1.1 := by
    simpa only [hi,hc] using hrawSame
  exact ((mem_prefixRawCuts_iff us E b.1.1 (.inr b.1.2.2)).not).mp hraw'

/-- The raw source address and its actual entering image are BOTH derived
for the next nonseed row. The state hypotheses describe already revealed
trees and decoded raw mates, rather than any future decoder output. -/
theorem nextPrefixRow_nonseed_entering_mates_eq {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (hp : overlapMoment d p ≠ 0) (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (D : Finset (Vertex ts)) (E : Finset (Vertex us))
    (hD : mateVertexCuts ts W = D) (hE : mateVertexCuts us V = E)
    (S : Finset (RawRow k)) (I : Finset (Fin k))
    (hknown : ∀ j ∈ I, ts j = us j)
    (hcut : ∀ j, prefixRawCuts ts D j = prefixRawCuts us E j)
    (hunknown : ∀ j ∉ I, ¬FirstBlockStep p j →
      (.inl 0 : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D j ∧ (j,0) ∉ S)
    (hsourceKnown : ∀ z ∈ S, z.1 ∈ I)
    (htargetKnown : ∀ x : FourierSlotOccurrence (Shapes ts),
      rawRow (slotSquare ts x) ∈ S → (W.mate x).1.1 ∈ I)
    (hmates : ∀ (x : FourierSlotOccurrence (Shapes ts))
      (y : FourierSlotOccurrence (Shapes us)), rawSlot x = rawSlot y →
        rawRow (slotSquare ts x) ∈ S → rawSlot (W.mate x) = rawSlot (V.mate y))
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hn : nextPrefixRow ts D (fun j => ¬FirstBlockStep p j) S = some a)
    (hm : nextPrefixRow us E (fun j => ¬FirstBlockStep p j) S = some b)
    (hseed : a ∉ prefixSeedRows ts D) :
    rawSlot (rowFiberSlot ts a (prefixCanonicalEnter ts D a)) =
      rawSlot (rowFiberSlot us b (prefixCanonicalEnter us E b)) ∧
    rawSlot (W.mate (rowFiberSlot ts a (prefixCanonicalEnter ts D a))) =
      rawSlot (V.mate (rowFiberSlot us b (prefixCanonicalEnter us E b))) := by
  let N : Fin k → Prop := fun j => ¬FirstBlockStep p j
  have hsource := nextPrefixRow_raw_address_eq_varying_word ts us D E N S I
    hknown hcut hunknown a b hn hm
  have ha := (nextUndecodedRow_spec ts (prefixSourceRows ts D N) (prefixRank ts D)
    (prefixDecodedRows ts S) a hn).1
  obtain ⟨haNF,haD,haS⟩ := (prefix_candidate_iff ts D N S a).mp ha
  obtain ⟨v,hvD,hrank,c,hc,hvc,hac⟩ := prefix_canonical_source_geometry ts D a haD hseed
  have hvNF : ¬FirstBlockStep p v.1 := by
    have hactual : (.inr c : Vertex ts) ∉ mateVertexCuts ts W := by simpa only [hD] using hc
    have haAdj : Adjacent ts (.inl a) (.inr c) :=
      ⟨(prefixCanonicalEnter ts D a).1,Nat.ne_of_gt (Fin.pos (prefixCanonicalEnter ts D a).2),hac⟩
    exact fun hf => haNF ((shared_retained_node_first_iff ts d hp hNo W v a c
      hactual hvc haAdj).mp hf)
  have hvA : v ∈ prefixSourceRows ts D N := by
    have hh := (prefix_candidate_iff ts D N ∅ v).mpr
      ⟨hvNF,hvD,by simp⟩
    exact (Finset.mem_sdiff.mp hh).1
  have hvDecoded : v ∈ prefixDecodedRows ts S :=
    lower_rank_mem_decoded_of_next ts (prefixSourceRows ts D N) (prefixRank ts D)
      (prefixDecodedRows ts S) a v hn hvA hrank
  have hvS : rawRow v ∈ S := (Finset.mem_filter.mp hvDecoded).2
  obtain ⟨e,he,hen⟩ := hvc
  let r : RowFiber ts v := ⟨e,⟨0,Nat.pos_of_ne_zero he⟩⟩
  let x := rowFiberSlot ts v r
  have hxnode : slotNode ts x = c := hen
  have hxS : rawRow (slotSquare ts x) ∈ S := by
    change rawRow (slotSquare ts (rowFiberSlot ts v r)) ∈ S
    rw [slotSquare_rowFiberSlot]
    exact hvS
  have hxTree : ts x.1.1 = us x.1.1 := hknown v.1 (hsourceKnown (rawRow v) hvS)
  obtain ⟨y,hxy⟩ := rawSlot_exists_of_local_tree_eq ts us x hxTree
  have hne : x ≠ rowFiberSlot ts a (prefixCanonicalEnter ts D a) := by
    intro hh
    have hva : v = a := congrArg (slotSquare ts) hh
    have heq := congrArg (prefixRank ts D) hva
    omega
  have hswap : circleSlotSwap ts x = rowFiberSlot ts a (prefixCanonicalEnter ts D a) :=
    circleSlotSwap_eq_of_node_eq_of_ne ts _ _ (hxnode.trans hac.symm) hne
  have hswapRaw := raw_circleSlotSwap_eq_of_local_tree_eq ts us x y hxy hxTree
  have hswap' : circleSlotSwap us y = rowFiberSlot us b (prefixCanonicalEnter us E b) := by
    apply rawSlot_injective us
    exact hswapRaw.symm.trans ((congrArg rawSlot hswap).trans hsource)
  have hxD : (.inr (slotNode ts x) : Vertex ts) ∉ D := by simpa only [hxnode] using hc
  have hyE := retained_slot_node_varying ts us D E hcut x y hxy hxD
  have hxRet : slotNode ts x ∉ expandedCircleCuts ts W := by
    apply (circle_not_mem_mateVertexCuts_iff ts W _).mp
    simpa only [hD] using hxD
  have hyRet : slotNode us y ∉ expandedCircleCuts us V := by
    apply (circle_not_mem_mateVertexCuts_iff us V _).mp
    simpa only [hE] using hyE
  have henter := raw_entering_mates_eq_of_previous_mates ts us hNo hNo' W V x y
    hxRet hyRet (hmates x y hxy hxS) (hknown _ (htargetKnown x hxS))
  rw [hswap,hswap'] at henter
  exact ⟨hsource,henter⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `joint_exceptional_packet` -/

section

/-!
# One joint exceptional packet in a common bounded raw address alphabet

Endpoint row addresses use a common finite alphabet with a literal raw-row
reader; an actual writer only needs to roundtrip through that reader. The
middle enumeration is likewise a common raw list. Original four-slot row
readers use just the initially revealed exceptional trees. Consequently one
joint partition/endpoint/Wick packet recovers raw exceptional support and
raw mate lookup across different tree words. Its existing sharp cardinal
bound retains address degree exactly twice the number of middle rows.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

open CorePhysical

noncomputable def exceptionalRawActualPacket {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) → Fin N) (W : OverlapWickWitness p) : ActualPacket M N :=
  ⟨middleRelation p.square e,fun q =>
    (address (firstRow p.square Sigma.fst (middleClassMap p.square e q)),
     address (lastRow p.square Sigma.fst (middleClassMap p.square e q)),
     (unrestrictedRolePairingEquiv (originalClassRoleSlotEquiv ts p e hX q)).symm
       (squareClassMateMatching ts W (middleClassMap p.square e q)))⟩

noncomputable def exceptionalRawPacketCode {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) → Fin N) (W : OverlapWickWitness p) : DecoratedCode M N :=
  encodeActualPacket (exceptionalRawActualPacket ts p e hX address W)

def packetRawRoleRow {k M N : ℕ} (middle : Fin M → RawRow k)
    (readRow : Fin N → RawRow k) (P : ActualPacket M N) (q : Quotient P.1) :
    (MiddleFiber P.1 q ⊕ Fin 2) → RawRow k :=
  Sum.elim (fun i => middle i.val)
    (Fin.cases (readRow (P.2 q).1) (fun _ => readRow (P.2 q).2.1))

def packetRawContainsRow {k M N : ℕ} (middle : Fin M → RawRow k)
    (readRow : Fin N → RawRow k) (P : ActualPacket M N) (b : RawRow k) : Prop :=
  ∃ q, ∃ u, packetRawRoleRow middle readRow P q u = b

def packetRawLiteralSlot {k M N : ℕ} (middle : Fin M → RawRow k)
    (readRow : Fin N → RawRow k) (readSlot : RawRow k → Fin 4 → RawSlot k)
    (P : ActualPacket M N) (q : Quotient P.1) (u : ClassSlots P.1 q) : RawSlot k :=
  readSlot (packetRawRoleRow middle readRow P q u.1) u.2

def packetRawMateGraph {k M N : ℕ} (middle : Fin M → RawRow k)
    (readRow : Fin N → RawRow k) (readSlot : RawRow k → Fin 4 → RawSlot k)
    (P : ActualPacket M N) (a b : RawSlot k) : Prop :=
  ∃ q, ∃ u : ClassSlots P.1 q,
    packetRawLiteralSlot middle readRow readSlot P q u = a ∧
      packetRawLiteralSlot middle readRow readSlot P q ((P.2 q).2.2.val u) = b

theorem packetRawRoleRow_actual {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) → Fin N) (W : OverlapWickWitness p)
    (middle : Fin M → RawRow k) (readRow : Fin N → RawRow k)
    (he : ∀ i, middle i = rawRow (e i).val)
    (ha : ∀ b, readRow (address b) = rawRow b)
    (q : Quotient (middleRelation p.square e))
    (u : MiddleFiber (middleRelation p.square e) q ⊕ Fin 2) :
    packetRawRoleRow middle readRow (exceptionalRawActualPacket ts p e hX address W) q u =
      rawRow (roleRow p.square Sigma.fst e q u) := by
  cases u with
  | inl i => exact he i.val
  | inr i =>
    fin_cases i
    · exact ha _
    · exact ha _

theorem packetRawContainsRow_actual {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) → Fin N) (W : OverlapWickWitness p)
    (middle : Fin M → RawRow k) (readRow : Fin N → RawRow k)
    (he : ∀ i, middle i = rawRow (e i).val)
    (ha : ∀ b, readRow (address b) = rawRow b)
    (b : SquareOccurrence (Shapes ts)) :
    packetRawContainsRow middle readRow (exceptionalRawActualPacket ts p e hX address W) (rawRow b) ↔
      b ∈ exceptionalSquareOccurrences p := by
  rw [exceptional_row_iff_middleClass ts p e hX b]
  constructor
  · rintro ⟨q,u,hu⟩
    have hrow : roleRow p.square Sigma.fst e q u = b := rawRow_injective ts
      ((packetRawRoleRow_actual ts p e hX address W middle readRow he ha q u).symm.trans hu)
    exact ⟨q,(congrArg (Quotient.mk p.square) hrow).symm.trans
      (roleRow_class p.square Sigma.fst e q u)⟩
  · rintro ⟨q,hb⟩
    obtain ⟨u,hu⟩ := roleRow_covers p.square Sigma.fst e hX
      (square_within_block_injective ts p) q b hb
    exact ⟨q,u,(packetRawRoleRow_actual ts p e hX address W middle readRow he ha q u).trans
      (congrArg rawRow hu)⟩

theorem exceptionalRawActualPacket_mate {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) → Fin N) (W : OverlapWickWitness p)
    (q : Quotient (middleRelation p.square e)) (a : ClassSlots (middleRelation p.square e) q) :
    (originalClassRoleSlotEquiv ts p e hX q
      (((exceptionalRawActualPacket ts p e hX address W).2 q).2.2.val a)).val =
        W.mate (originalClassRoleSlotEquiv ts p e hX q a).val := by
  change ((originalClassRoleSlotEquiv ts p e hX q)
    ((originalClassRoleSlotEquiv ts p e hX q).symm
      ((squareClassMateMatching ts W (middleClassMap p.square e q)).val
        (originalClassRoleSlotEquiv ts p e hX q a)))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem packetRawLiteralSlot_actual {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) → Fin N) (W : OverlapWickWitness p)
    (middle : Fin M → RawRow k) (readRow : Fin N → RawRow k)
    (readSlot : RawRow k → Fin 4 → RawSlot k)
    (he : ∀ i, middle i = rawRow (e i).val)
    (ha : ∀ b, readRow (address b) = rawRow b)
    (hs : ∀ b ∈ exceptionalSquareOccurrences p, ∀ n : Fin 4,
      readSlot (rawRow b) n = rawSlot (literalRowSlot ts b n))
    (q : Quotient (middleRelation p.square e)) (u : ClassSlots (middleRelation p.square e) q) :
    packetRawLiteralSlot middle readRow readSlot (exceptionalRawActualPacket ts p e hX address W) q u =
      rawSlot (originalClassRoleSlotEquiv ts p e hX q u).val := by
  unfold packetRawLiteralSlot
  rw [packetRawRoleRow_actual ts p e hX address W middle readRow he ha q u.1]
  have hb : roleRow p.square Sigma.fst e q u.1 ∈ exceptionalSquareOccurrences p :=
    (exceptional_row_iff_middleClass ts p e hX _).mpr
      ⟨q,roleRow_class p.square Sigma.fst e q u.1⟩
  rw [hs _ hb]
  rw [originalClassRoleSlotEquiv_val]

theorem packetRawMateGraph_actual {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) → Fin N) (W : OverlapWickWitness p)
    (middle : Fin M → RawRow k) (readRow : Fin N → RawRow k)
    (readSlot : RawRow k → Fin 4 → RawSlot k)
    (he : ∀ i, middle i = rawRow (e i).val)
    (ha : ∀ b, readRow (address b) = rawRow b)
    (hs : ∀ b ∈ exceptionalSquareOccurrences p, ∀ n : Fin 4,
      readSlot (rawRow b) n = rawSlot (literalRowSlot ts b n))
    (a : FourierSlotOccurrence (Shapes ts)) (z : RawSlot k) :
    packetRawMateGraph middle readRow readSlot (exceptionalRawActualPacket ts p e hX address W)
      (rawSlot a) z ↔ slotSquare ts a ∈ exceptionalSquareOccurrences p ∧ rawSlot (W.mate a) = z := by
  constructor
  · rintro ⟨q,u,hu,hv⟩
    have hsrc : (originalClassRoleSlotEquiv ts p e hX q u).val = a := rawSlot_injective ts
      ((packetRawLiteralSlot_actual ts p e hX address W middle readRow readSlot he ha hs q u).symm.trans hu)
    have hrow : roleRow p.square Sigma.fst e q u.1 = slotSquare ts a := by
      have hh := congrArg (slotSquare ts) hsrc
      change slotSquare ts (literalRowSlot ts (roleRow p.square Sigma.fst e q u.1) u.2) =
        slotSquare ts a at hh
      exact (slotSquare_literalRowSlot ts _ _).symm.trans hh
    have hE : slotSquare ts a ∈ exceptionalSquareOccurrences p :=
      hrow ▸ (exceptional_row_iff_middleClass ts p e hX _).mpr
        ⟨q,roleRow_class p.square Sigma.fst e q u.1⟩
    refine ⟨hE,?_⟩
    have htarget := exceptionalRawActualPacket_mate ts p e hX address W q u
    have hh := packetRawLiteralSlot_actual ts p e hX address W middle readRow readSlot he ha hs q
      (((exceptionalRawActualPacket ts p e hX address W).2 q).2.2.val u)
    rw [htarget,hsrc] at hh
    exact hh.symm.trans hv
  · rintro ⟨haE,hm⟩
    obtain ⟨q,haq⟩ := (exceptional_row_iff_middleClass ts p e hX (slotSquare ts a)).mp haE
    have hmem : slotSquare ts a ∈ squareClassOccurrenceSet p (middleClassMap p.square e q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,haq⟩
    obtain ⟨u,hu⟩ := (originalClassRoleSlotEquiv ts p e hX q).surjective ⟨a,hmem⟩
    have hsrc : (originalClassRoleSlotEquiv ts p e hX q u).val = a := congrArg Subtype.val hu
    refine ⟨q,u,?_,?_⟩
    · rw [packetRawLiteralSlot_actual ts p e hX address W middle readRow readSlot he ha hs,hsrc]
    · exact (packetRawLiteralSlot_actual ts p e hX address W middle readRow readSlot he ha hs q _).trans
        ((congrArg rawSlot (exceptionalRawActualPacket_mate ts p e hX address W q u)).trans
          ((congrArg (fun x => rawSlot (W.mate x)) hsrc).trans hm))

/-- Joint source metadata has the already proved degree2M cardinal bound.
It is not multiplied by an independent partition or Wick count. -/
theorem exceptionalRawPacket_alphabet_card_le (M N : ℕ) (hMN : M ≤ N) :
    Nat.card (ActualPacket M N) ≤ 10590^M * N^(2*M) := by
  apply (card_ActualPacket_le M N hMN).trans_eq
  rw [mul_pow,← pow_mul]

end EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

end
