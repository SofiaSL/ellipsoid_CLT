import graph.middle.row_class_roles
import graph.core.exceptional_encoding

/-!
# Packet recovery

This module collects the following parts, each in its own section:

- `row_wick_packet`: The actual exceptional-row witness in the joint partition alphabet
- `packet_recovery`: Literal recovery of exceptional rows and their original Wick mates
-/

/-! ## `row_wick_packet` -/

section

/-!
# The actual exceptional-row witness in the joint partition alphabet

The literal middle support is fixed explicitly.  Each actual square class
is decomposed into its middle rows and its two first/last endpoint rows.
The original Wick mate is restricted and transported through the four
original slots of each row.  Endpoint addresses, partition and all those
mates therefore inhabit the single joint alphabet already counted above.

This records only the exceptional-row part.  It neither counts the fixed
middle support nor reconstructs circle classes or regular-row mates.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

open CorePhysical

theorem square_within_block_injective {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts)) :
    ∀ a b : SquareOccurrence (Shapes ts), a.1 = b.1 → p.square a b → a = b := by
  rintro ⟨i,a⟩ ⟨j,b⟩ hij hab
  change i = j at hij
  subst j
  have h := p.square_injective i a b hab
  subst b
  rfl

private def classRowSetEquiv {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (s : Quotient p.square) :
    {a : SquareOccurrence (Shapes ts) // Quotient.mk p.square a = s} ≃
      squareClassOccurrenceSet p s :=
  Equiv.subtypeEquivRight (fun a => by
    simp only [squareClassOccurrenceSet, Finset.mem_filter, Finset.mem_univ, true_and])

noncomputable def originalClassRoleSlotEquiv {k M : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (q : Quotient (middleRelation p.square e)) :
    ClassSlots (middleRelation p.square e) q ≃
      ExceptionalSlot ts (squareClassOccurrenceSet p (middleClassMap p.square e q)) := by
  let s := middleClassMap p.square e q
  let E := squareClassOccurrenceSet p s
  let rows : (MiddleFiber (middleRelation p.square e) q ⊕ Fin 2) ≃ E :=
    (roleRowEquiv p.square Sigma.fst e hX (square_within_block_injective ts p) q).trans
      (classRowSetEquiv ts p s)
  exact (Equiv.prodCongr rows (Equiv.refl (Fin 4))).trans
    ((Equiv.sigmaEquivProdOfEquiv (fun b : E => rowFiberNumbering ts b.val)).symm.trans
      (exceptionalSlotRowsEquiv ts E).symm)

private theorem classSlot_mate_mem {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (s : Quotient p.square)
    (a : ExceptionalSlot ts (squareClassOccurrenceSet p s)) :
    slotSquare ts (W.mate a.val) ∈ squareClassOccurrenceSet p s := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  exact (W.mate_square_class a.val).trans (Finset.mem_filter.mp a.property).2

noncomputable def squareClassMateMatching {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (s : Quotient p.square) :
    Wick.Pairing (fun a : ExceptionalSlot ts (squareClassOccurrenceSet p s) => a) := by
  let f : Equiv.Perm (ExceptionalSlot ts (squareClassOccurrenceSet p s)) := {
    toFun := fun a => ⟨W.mate a.val, classSlot_mate_mem ts W s a⟩
    invFun := fun a => ⟨W.mate a.val, classSlot_mate_mem ts W s a⟩
    left_inv := fun a => Subtype.ext (W.mate_involutive a.val)
    right_inv := fun a => Subtype.ext (W.mate_involutive a.val) }
  exact ⟨f, fun a => Subtype.ext (W.mate_involutive a.val),
    fun a h => W.mate_ne a.val (congrArg Subtype.val h)⟩

/-- The actual exceptional classes, their literal endpoint addresses and
their original-slot Wick involutions; no extra source-time labels occur. -/
noncomputable def exceptionalActualPacket {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N) (W : OverlapWickWitness p) :
    ActualPacket M N :=
  ⟨middleRelation p.square e, fun q =>
    (address (firstRow p.square Sigma.fst (middleClassMap p.square e q)),
     address (lastRow p.square Sigma.fst (middleClassMap p.square e q)),
     (unrestrictedRolePairingEquiv (originalClassRoleSlotEquiv ts p e hX q)).symm
       (squareClassMateMatching ts W (middleClassMap p.square e q)))⟩

noncomputable def exceptionalPacketCode {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N) (W : OverlapWickWitness p) :
    DecoratedCode M N := encodeActualPacket (exceptionalActualPacket ts p e hX address W)

/-- The matching field is literally the original global mate after the
proved role/row-slot bijection, including every ordinal slot. -/
theorem exceptionalActualPacket_mate {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N) (W : OverlapWickWitness p)
    (q : Quotient (middleRelation p.square e))
    (a : ClassSlots (middleRelation p.square e) q) :
    (originalClassRoleSlotEquiv ts p e hX q
      (((exceptionalActualPacket ts p e hX address W).2 q).2.2.val a)).val =
        W.mate (originalClassRoleSlotEquiv ts p e hX q a).val := by
  change ((originalClassRoleSlotEquiv ts p e hX q)
    ((originalClassRoleSlotEquiv ts p e hX q).symm
      ((squareClassMateMatching ts W (middleClassMap p.square e q)).val
        (originalClassRoleSlotEquiv ts p e hX q a)))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Equal joint codes recover the whole restricted actual row packet.
This statement deliberately does not assert equality of whole patterns. -/
theorem exceptionalPacketCode_eq_iff {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p q : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hp : middleOccurrences p.square Sigma.fst = X)
    (hq : middleOccurrences q.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) :
    exceptionalPacketCode ts p e hp address W = exceptionalPacketCode ts q e hq address V ↔
      exceptionalActualPacket ts p e hp address W = exceptionalActualPacket ts q e hq address V :=
  (encodeActualPacket_injective M N).eq_iff

end EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

end

/-! ## `packet_recovery` -/

section

/-!
# Literal recovery of exceptional rows and their original Wick mates

The readers below depend only on a joint packet and the fixed middle-row
enumeration/address alphabet.  For an actual packet they recover precisely
its exceptional occurrence set, its restricted square relation, and its
original-slot mate graph.  Thus equal codes give cross-pattern agreement
without assuming any whole-pattern or circle-setoid agreement.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

open CorePhysical

noncomputable def literalRowSlot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (b : SquareOccurrence (Shapes ts)) (n : Fin 4) :
    FourierSlotOccurrence (Shapes ts) :=
  rowFiberSlot ts b ((rowFiberNumbering ts b).symm n)

@[simp] theorem slotSquare_literalRowSlot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (b : SquareOccurrence (Shapes ts)) (n : Fin 4) :
    slotSquare ts (literalRowSlot ts b n) = b := rfl

def packetRoleRow {k M N : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N) (P : ActualPacket M N)
    (q : Quotient P.1) : (MiddleFiber P.1 q ⊕ Fin 2) → SquareOccurrence (Shapes ts) :=
  Sum.elim (fun i => (e i.val).val)
    (Fin.cases (address.symm (P.2 q).1) (fun _ => address.symm (P.2 q).2.1))

noncomputable def packetLiteralSlot {k M N : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N) (P : ActualPacket M N)
    (q : Quotient P.1) (a : ClassSlots P.1 q) : FourierSlotOccurrence (Shapes ts) :=
  literalRowSlot ts (packetRoleRow ts e address P q a.1) a.2

def packetContainsRow {k M N : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N) (P : ActualPacket M N)
    (b : SquareOccurrence (Shapes ts)) : Prop :=
  ∃ q, ∃ u, packetRoleRow ts e address P q u = b

def packetRelatesRows {k M N : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N) (P : ActualPacket M N)
    (b c : SquareOccurrence (Shapes ts)) : Prop :=
  ∃ q, ∃ u v, packetRoleRow ts e address P q u = b ∧ packetRoleRow ts e address P q v = c

def packetMateGraph {k M N : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N) (P : ActualPacket M N)
    (a b : FourierSlotOccurrence (Shapes ts)) : Prop :=
  ∃ q, ∃ u : ClassSlots P.1 q,
    packetLiteralSlot ts e address P q u = a ∧
      packetLiteralSlot ts e address P q ((P.2 q).2.2.val u) = b

theorem packetRoleRow_actual {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N) (W : OverlapWickWitness p)
    (q : Quotient (middleRelation p.square e)) (u : MiddleFiber (middleRelation p.square e) q ⊕ Fin 2) :
    packetRoleRow ts e address (exceptionalActualPacket ts p e hX address W) q u =
      roleRow p.square Sigma.fst e q u := by
  cases u with
  | inl i => rfl
  | inr i =>
      fin_cases i
      · exact address.symm_apply_apply _
      · exact address.symm_apply_apply _

theorem originalClassRoleSlotEquiv_val {k M : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (q : Quotient (middleRelation p.square e)) (a : ClassSlots (middleRelation p.square e) q) :
    (originalClassRoleSlotEquiv ts p e hX q a).val =
      literalRowSlot ts (roleRow p.square Sigma.fst e q a.1) a.2 := rfl

theorem packetLiteralSlot_actual {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N) (W : OverlapWickWitness p)
    (q : Quotient (middleRelation p.square e)) (a : ClassSlots (middleRelation p.square e) q) :
    packetLiteralSlot ts e address (exceptionalActualPacket ts p e hX address W) q a =
      (originalClassRoleSlotEquiv ts p e hX q a).val :=
  (congrArg (fun b => literalRowSlot ts b a.2)
    (packetRoleRow_actual ts p e hX address W q a.1)).trans
      (originalClassRoleSlotEquiv_val ts p e hX q a).symm

private theorem exceptional_of_middle {A : Type*} [Fintype A] {k : ℕ}
    (r : Setoid A) (block : A → Fin k) (a : A)
    (h : MiddleAppearance r block (Quotient.mk r a) (block a)) :
    Quotient.mk r a ∈ exceptionalClasses r block := by
  let : Fintype (Quotient r) := Fintype.ofFinite _
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  apply Finset.two_lt_card_iff.mpr
  exact ⟨firstAppearance r block (Quotient.mk r a), block a,
    lastAppearance r block (Quotient.mk r a),
    Finset.min'_mem _ (appearanceBlocks_nonempty _ _ _),
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨a,rfl,rfl⟩,
    Finset.max'_mem _ (appearanceBlocks_nonempty _ _ _),
    ne_of_lt h.1, ne_of_lt (h.1.trans h.2), ne_of_lt h.2⟩

theorem exceptional_row_iff_middleClass {k M : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X) (b : SquareOccurrence (Shapes ts)) :
    b ∈ exceptionalSquareOccurrences p ↔
      ∃ q : Quotient (middleRelation p.square e),
        Quotient.mk p.square b = middleClassMap p.square e q := by
  constructor
  · intro hb
    have hthree : 3 ≤ (appearanceBlocks p.square Sigma.fst (Quotient.mk p.square b)).card :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hb).2).2
    obtain ⟨a, ha, hab⟩ := exists_middleOccurrence_of_three_appearances p.square Sigma.fst
      (Quotient.mk p.square b) hthree
    have hmem : a ∈ X := by simpa only [hX] using ha
    let i := e.symm ⟨a,hmem⟩
    have hei : (e i).val = a := congrArg Subtype.val (e.apply_symm_apply ⟨a,hmem⟩)
    refine ⟨Quotient.mk (middleRelation p.square e) i, ?_⟩
    exact hab.symm.trans (congrArg (Quotient.mk p.square) hei.symm)
  · rintro ⟨q,hb⟩
    obtain ⟨i,rfl⟩ := Quotient.exists_rep q
    have he := exceptional_of_middle p.square Sigma.fst (e i).val (enum_middle p.square Sigma.fst e hX i)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change Quotient.mk p.square b ∈ exceptionalSquares p
    change Quotient.mk p.square b = Quotient.mk p.square (e i).val at hb
    exact hb.symm ▸ he

theorem packetContainsRow_actual {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N) (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) :
    packetContainsRow ts e address (exceptionalActualPacket ts p e hX address W) b ↔
      b ∈ exceptionalSquareOccurrences p := by
  rw [exceptional_row_iff_middleClass ts p e hX b]
  constructor
  · rintro ⟨q,u,hu⟩
    have hrow : roleRow p.square Sigma.fst e q u = b :=
      (packetRoleRow_actual ts p e hX address W q u).symm.trans hu
    exact ⟨q,(congrArg (Quotient.mk p.square) hrow).symm.trans
      (roleRow_class p.square Sigma.fst e q u)⟩
  · rintro ⟨q,hb⟩
    obtain ⟨u,hu⟩ := roleRow_covers p.square Sigma.fst e hX
      (square_within_block_injective ts p) q b hb
    exact ⟨q,u,(packetRoleRow_actual ts p e hX address W q u).trans hu⟩

theorem packetRelatesRows_actual {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N) (W : OverlapWickWitness p)
    (b c : SquareOccurrence (Shapes ts)) :
    packetRelatesRows ts e address (exceptionalActualPacket ts p e hX address W) b c ↔
      b ∈ exceptionalSquareOccurrences p ∧ Quotient.mk p.square b = Quotient.mk p.square c := by
  constructor
  · rintro ⟨q,u,v,hu,hv⟩
    have hbu : roleRow p.square Sigma.fst e q u = b :=
      (packetRoleRow_actual ts p e hX address W q u).symm.trans hu
    have hcv : roleRow p.square Sigma.fst e q v = c :=
      (packetRoleRow_actual ts p e hX address W q v).symm.trans hv
    refine ⟨(packetContainsRow_actual ts p e hX address W b).mp ⟨q,u,hu⟩, ?_⟩
    exact (congrArg (Quotient.mk p.square) hbu).symm.trans
      ((roleRow_class p.square Sigma.fst e q u).trans
        ((roleRow_class p.square Sigma.fst e q v).symm.trans
          (congrArg (Quotient.mk p.square) hcv)))
  · rintro ⟨hb,hbc⟩
    obtain ⟨q,hbq⟩ := (exceptional_row_iff_middleClass ts p e hX b).mp hb
    obtain ⟨u,hu⟩ := roleRow_covers p.square Sigma.fst e hX
      (square_within_block_injective ts p) q b hbq
    obtain ⟨v,hv⟩ := roleRow_covers p.square Sigma.fst e hX
      (square_within_block_injective ts p) q c (hbc.symm.trans hbq)
    exact ⟨q,u,v,(packetRoleRow_actual ts p e hX address W q u).trans hu,
      (packetRoleRow_actual ts p e hX address W q v).trans hv⟩

theorem packetMateGraph_actual {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N) (W : OverlapWickWitness p)
    (a b : FourierSlotOccurrence (Shapes ts)) :
    packetMateGraph ts e address (exceptionalActualPacket ts p e hX address W) a b ↔
      slotSquare ts a ∈ exceptionalSquareOccurrences p ∧ W.mate a = b := by
  constructor
  · rintro ⟨q,u,hu,hv⟩
    have hsrc : (originalClassRoleSlotEquiv ts p e hX q u).val = a :=
      (packetLiteralSlot_actual ts p e hX address W q u).symm.trans hu
    have hrow : packetRoleRow ts e address (exceptionalActualPacket ts p e hX address W) q u.1 =
        slotSquare ts a := by
      exact (slotSquare_literalRowSlot ts _ _).symm.trans (congrArg (slotSquare ts) hu)
    refine ⟨(packetContainsRow_actual ts p e hX address W _).mp ⟨q,u.1,hrow⟩, ?_⟩
    exact (congrArg W.mate hsrc).symm.trans
      ((exceptionalActualPacket_mate ts p e hX address W q u).symm.trans
        ((packetLiteralSlot_actual ts p e hX address W q
          (((exceptionalActualPacket ts p e hX address W).2 q).2.2.val u)).symm.trans hv))
  · rintro ⟨ha,hab⟩
    obtain ⟨q,haq⟩ := (exceptional_row_iff_middleClass ts p e hX (slotSquare ts a)).mp ha
    have hmem : slotSquare ts a ∈ squareClassOccurrenceSet p (middleClassMap p.square e q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,haq⟩
    obtain ⟨u,hu⟩ := (originalClassRoleSlotEquiv ts p e hX q).surjective ⟨a,hmem⟩
    have hsrc : (originalClassRoleSlotEquiv ts p e hX q u).val = a := congrArg Subtype.val hu
    refine ⟨q,u,(packetLiteralSlot_actual ts p e hX address W q u).trans hsrc, ?_⟩
    exact (packetLiteralSlot_actual ts p e hX address W q _).trans
      ((exceptionalActualPacket_mate ts p e hX address W q u).trans
        ((congrArg W.mate hsrc).trans hab))

theorem exceptionalSquareOccurrences_eq_of_packetCode_eq {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p q : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hp : middleOccurrences p.square Sigma.fst = X) (hq : middleOccurrences q.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N) (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hcode : exceptionalPacketCode ts p e hp address W = exceptionalPacketCode ts q e hq address V) :
    exceptionalSquareOccurrences p = exceptionalSquareOccurrences q := by
  have hP := (exceptionalPacketCode_eq_iff ts p q e hp hq address W V).mp hcode
  ext b
  exact (packetContainsRow_actual ts p e hp address W b).symm.trans
    ((Iff.of_eq (congrArg (fun P => packetContainsRow ts e address P b) hP)).trans
      (packetContainsRow_actual ts q e hq address V b))

theorem square_relation_on_exceptional_of_packetCode_eq {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p q : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hp : middleOccurrences p.square Sigma.fst = X) (hq : middleOccurrences q.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N) (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hcode : exceptionalPacketCode ts p e hp address W = exceptionalPacketCode ts q e hq address V)
    (b c : SquareOccurrence (Shapes ts)) (hb : b ∈ exceptionalSquareOccurrences p) :
    p.square b c ↔ q.square b c := by
  have hP := (exceptionalPacketCode_eq_iff ts p q e hp hq address W V).mp hcode
  have hset := exceptionalSquareOccurrences_eq_of_packetCode_eq ts p q e hp hq address W V hcode
  have hbq : b ∈ exceptionalSquareOccurrences q := hset ▸ hb
  have hr := (packetRelatesRows_actual ts p e hp address W b c).symm.trans
    ((Iff.of_eq (congrArg (fun P => packetRelatesRows ts e address P b c) hP)).trans
      (packetRelatesRows_actual ts q e hq address V b c))
  constructor
  · intro h
    exact Quotient.exact (hr.mp ⟨hb,Quotient.sound h⟩).2
  · intro h
    exact Quotient.exact (hr.mpr ⟨hbq,Quotient.sound h⟩).2

theorem mate_eq_on_exceptional_of_packetCode_eq {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p q : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hp : middleOccurrences p.square Sigma.fst = X) (hq : middleOccurrences q.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N) (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hcode : exceptionalPacketCode ts p e hp address W = exceptionalPacketCode ts q e hq address V)
    (a : FourierSlotOccurrence (Shapes ts)) (ha : slotSquare ts a ∈ exceptionalSquareOccurrences p) :
    W.mate a = V.mate a := by
  have hP := (exceptionalPacketCode_eq_iff ts p q e hp hq address W V).mp hcode
  have hgraph : packetMateGraph ts e address (exceptionalActualPacket ts p e hp address W) a (W.mate a) :=
    (packetMateGraph_actual ts p e hp address W a (W.mate a)).mpr ⟨ha,rfl⟩
  have hgraphq : packetMateGraph ts e address (exceptionalActualPacket ts q e hq address V) a (W.mate a) :=
    (congrArg (fun P => packetMateGraph ts e address P a (W.mate a)) hP) ▸ hgraph
  exact ((packetMateGraph_actual ts q e hq address V a (W.mate a)).mp hgraphq).2.symm

end EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

end
