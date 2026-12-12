import graph.varying.joint_exceptional_packet
import graph.critical.reference
import graph.reference.last_tree_run
import graph.varying.word
import graph.varying.reference_raw_cut
import graph.critical.last_tagged_directions

/-!
# Reference

This module collects the following parts, each in its own section:

- `reference_sparse_record`: The joint exceptional/reference sparse alphabet
- `reference_sparse_recovery`: Actual sparse-record recovery for the varying-word parser
- `reference_parser_data`: Sparse joint record equality supplies initialized blocks and common raw cuts
-/

/-! ## `reference_sparse_record` -/

section

/-!
# The joint exceptional/reference sparse alphabet

A fixed local middle/reference source record supplies the source addresses.
The joint exceptional packet spends two global row addresses per middle
row, and the saved reference lookup spends exactly one target address per
saved slot. Direction bytes are binary. These fields therefore share global
address degree2M+R; no row partition or Wick factor is counted a second time.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

open CorePhysical

abbrev ReferenceTargetCode (R N : ℕ) := Fin R → Fin N

noncomputable def actualReferenceTargetCode {k R N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (e : Fin R ≃ criticalReferenceSlots p)
    (address : FourierSlotOccurrence (Shapes ts) → Fin N) : ReferenceTargetCode R N :=
  fun r => address (W.mate (e r).val)

def referenceRawMateGraph {k R N : ℕ} (source : Fin R → RawSlot k)
    (readTarget : Fin N → RawSlot k) (targets : ReferenceTargetCode R N)
    (a b : RawSlot k) : Prop := ∃ r, source r = a ∧ readTarget (targets r) = b

/-- A reference lookup has one actual finite target per saved source slot. -/
theorem referenceRawMateGraph_actual {k R N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (e : Fin R ≃ criticalReferenceSlots p)
    (address : FourierSlotOccurrence (Shapes ts) → Fin N)
    (source : Fin R → RawSlot k) (readTarget : Fin N → RawSlot k)
    (he : ∀ r, source r = rawSlot (e r).val)
    (ha : ∀ x, readTarget (address x) = rawSlot x)
    (a : FourierSlotOccurrence (Shapes ts)) (b : RawSlot k) :
    referenceRawMateGraph source readTarget (actualReferenceTargetCode ts W e address) (rawSlot a) b ↔
      a ∈ criticalReferenceSlots p ∧ rawSlot (W.mate a) = b := by
  constructor
  · rintro ⟨r,hr,hm⟩
    have hx : (e r).val = a := rawSlot_injective ts ((he r).symm.trans hr)
    refine ⟨hx ▸ (e r).property,?_⟩
    have hh := ha (W.mate (e r).val)
    exact (congrArg (fun x => rawSlot (W.mate x)) hx).symm.trans (hh.symm.trans hm)
  · rintro ⟨haMem,hm⟩
    let r := e.symm ⟨a,haMem⟩
    have hr : (e r).val = a := congrArg Subtype.val (e.apply_symm_apply ⟨a,haMem⟩)
    refine ⟨r,(he r).trans (congrArg rawSlot hr),?_⟩
    change readTarget (address (W.mate (e r).val)) = b
    rw [ha,hr]
    exact hm

abbrev JointReferenceSparseAlphabet (M Nrow R Nslot B : ℕ) :=
  ActualPacket M Nrow × ReferenceTargetCode R Nslot × (Fin B → Bool)

/-- The common source position metadata is conditioned on, rather than
encoded again as an independent arbitrary global source-address function. -/
noncomputable def actualJointReferenceSparseRecord {k M Nrow R Nslot B : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (rowAddress : SquareOccurrence (Shapes ts) → Fin Nrow) (W : OverlapWickWitness p)
    (refs : Fin R ≃ criticalReferenceSlots p)
    (slotAddress : FourierSlotOccurrence (Shapes ts) → Fin Nslot)
    (directions : Fin B → Bool) : JointReferenceSparseAlphabet M Nrow R Nslot B :=
  ⟨exceptionalRawActualPacket ts p e hX rowAddress W,
    actualReferenceTargetCode ts W refs slotAddress,directions⟩

theorem jointReferenceSparseAlphabet_card_le {M Nrow R Nslot B : ℕ} (hMN : M ≤ Nrow) :
    Nat.card (JointReferenceSparseAlphabet M Nrow R Nslot B) ≤
      10590^M * Nrow^(2*M) * Nslot^R * 2^B := by
  have hp := exceptionalRawPacket_alphabet_card_le M Nrow hMN
  have hr : Nat.card (ReferenceTargetCode R Nslot) = Nslot^R := by
    rw [ReferenceTargetCode,Nat.card_fun,Nat.card_fin,Nat.card_fin]
  have hd : Nat.card (Fin B → Bool) = 2^B := by
    rw [Nat.card_fun,Nat.card_fin]
    have hb : Nat.card Bool = 2 := by norm_num [Nat.card_eq_fintype_card]
    rw [hb]
  change Nat.card (ActualPacket M Nrow × (ReferenceTargetCode R Nslot × (Fin B → Bool))) ≤ _
  rw [Nat.card_prod,Nat.card_prod,hr,hd]
  calc
    _ ≤ (10590^M * Nrow^(2*M)) * (Nslot^R * 2^B) := Nat.mul_le_mul_right _ hp
    _ = _ := by ring

/-- The sharp address exponent is shared by the exceptional and circle
fields. Local support and binary-byte entropy do not change this degree. -/
theorem jointReferenceSparseAlphabet_card_le_common {M Nrow R Nslot B N : ℕ}
    (hMN : M ≤ Nrow) (hrow : Nrow ≤ N) (hslot : Nslot ≤ N) :
    Nat.card (JointReferenceSparseAlphabet M Nrow R Nslot B) ≤
      10590^M * N^(2*M+R) * 2^B := by
  apply (jointReferenceSparseAlphabet_card_le (R := R) (Nslot := Nslot) (B := B) hMN).trans
  calc
    _ ≤ 10590^M * N^(2*M) * N^R * 2^B := by
      gcongr
    _ = _ := by rw [pow_add]; ring

noncomputable def packetRawExceptionalRows {k M N : ℕ}
    (middle : Fin M → RawRow k) (readRow : Fin N → RawRow k) (P : ActualPacket M N) :
    Finset (RawRow k) := by
  letI : Fintype (Quotient P.1) := Fintype.ofFinite _
  exact Finset.univ.biUnion (fun q => Finset.univ.image (packetRawRoleRow middle readRow P q))

theorem mem_packetRawExceptionalRows {k M N : ℕ}
    (middle : Fin M → RawRow k) (readRow : Fin N → RawRow k) (P : ActualPacket M N)
    (b : RawRow k) : b ∈ packetRawExceptionalRows middle readRow P ↔
      packetRawContainsRow middle readRow P b := by
  classical
  simp only [packetRawExceptionalRows,Finset.mem_biUnion,Finset.mem_univ,true_and,
    Finset.mem_image,packetRawContainsRow]

noncomputable def jointRecordInitialTreeBlocks {k M Nrow R Nslot B : ℕ}
    (middle : Fin M → RawRow k) (readRow : Fin Nrow → RawRow k)
    (source : Fin R → RawSlot k) (readTarget : Fin Nslot → RawSlot k)
    (P : JointReferenceSparseAlphabet M Nrow R Nslot B) : Finset (Fin k) :=
  (packetRawExceptionalRows middle readRow P.1).image Prod.fst ∪
    Finset.univ.image (fun r => (source r).1) ∪
    Finset.univ.image (fun r => (readTarget (P.2.1 r)).1)

noncomputable def jointRecordCircleNodes {k M Nrow R Nslot B : ℕ}
    (source : Fin R → RawSlot k) (readTarget : Fin Nslot → RawSlot k)
    (P : JointReferenceSparseAlphabet M Nrow R Nslot B) : Finset (RawCircleNode k) :=
  Finset.univ.image (fun r => rawSlotNode (source r)) ∪
    Finset.univ.image (fun r => rawSlotNode (readTarget (P.2.1 r)))

end EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

end

/-! ## `reference_sparse_recovery` -/

section

/-!
# Actual sparse-record recovery for the varying-word parser

The joint row packet recovers all literal exceptional rows. Reference source
and target readers recover exactly the initialized blocks. After those trees
are read, the one common four-slot row reader makes exceptional mate lookup
literal across words. The finite reference vector supplies the other actual
lookup; neither lookup is a parser faithfulness assumption.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

open CorePhysical

theorem packetRawExceptionalRows_actual {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) → Fin N) (W : OverlapWickWitness p)
    (middle : Fin M → RawRow k) (readRow : Fin N → RawRow k)
    (he : ∀ i, middle i = rawRow (e i).val)
    (ha : ∀ b, readRow (address b) = rawRow b) :
    packetRawExceptionalRows middle readRow (exceptionalRawActualPacket ts p e hX address W) =
      (exceptionalSquareOccurrences p).image rawRow := by
  classical
  ext z
  rw [mem_packetRawExceptionalRows]
  constructor
  · rintro ⟨q,u,hu⟩
    let b := roleRow p.square Sigma.fst e q u
    have hb : b ∈ exceptionalSquareOccurrences p :=
      (exceptional_row_iff_middleClass ts p e hX b).mpr
        ⟨q,roleRow_class p.square Sigma.fst e q u⟩
    exact Finset.mem_image.mpr ⟨b,hb,
      (packetRawRoleRow_actual ts p e hX address W middle readRow he ha q u).symm.trans hu⟩
  · intro hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    exact (packetRawContainsRow_actual ts p e hX address W middle readRow he ha b).mpr hb

theorem jointRecordInitialTreeBlocks_actual {k M Nrow R Nslot B : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (rowAddress : SquareOccurrence (Shapes ts) → Fin Nrow) (W : OverlapWickWitness p)
    (refs : Fin R ≃ criticalReferenceSlots p)
    (slotAddress : FourierSlotOccurrence (Shapes ts) → Fin Nslot) (directions : Fin B → Bool)
    (middle : Fin M → RawRow k) (readRow : Fin Nrow → RawRow k)
    (source : Fin R → RawSlot k) (readTarget : Fin Nslot → RawSlot k)
    (he : ∀ i, middle i = rawRow (e i).val)
    (ha : ∀ b, readRow (rowAddress b) = rawRow b)
    (hr : ∀ r, source r = rawSlot (refs r).val)
    (hs : ∀ x, readTarget (slotAddress x) = rawSlot x) :
    jointRecordInitialTreeBlocks middle readRow source readTarget
      (actualJointReferenceSparseRecord ts p e hX rowAddress W refs slotAddress directions) =
        initialReferenceTreeBlocks ts W := by
  classical
  have hE := packetRawExceptionalRows_actual ts p e hX rowAddress W middle readRow he ha
  have hsource : Finset.univ.image (fun r => (source r).1) = referenceSourceTreeBlocks ts p := by
    ext i
    constructor
    · rintro hi
      obtain ⟨r,_,hri⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image.mpr ⟨(refs r).val,(refs r).property,
        (congrArg Prod.fst (hr r)).symm.trans hri⟩
    · rintro hi
      obtain ⟨x,hx,hxi⟩ := Finset.mem_image.mp hi
      obtain ⟨r,hre⟩ := refs.surjective ⟨x,hx⟩
      refine Finset.mem_image.mpr ⟨r,Finset.mem_univ _,?_⟩
      have hrv := congrArg Subtype.val hre
      exact (congrArg Prod.fst (hr r)).trans ((congrArg (fun x => (rawSlot x).1) hrv).trans hxi)
  have htarget : Finset.univ.image (fun r =>
      (readTarget (actualReferenceTargetCode ts W refs slotAddress r)).1) = referenceMateTreeBlocks ts W := by
    ext i
    constructor
    · rintro hi
      obtain ⟨r,_,hri⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image.mpr ⟨(refs r).val,(refs r).property,
        (congrArg Prod.fst (hs (W.mate (refs r).val))).symm.trans hri⟩
    · rintro hi
      obtain ⟨x,hx,hxi⟩ := Finset.mem_image.mp hi
      obtain ⟨r,hre⟩ := refs.surjective ⟨x,hx⟩
      refine Finset.mem_image.mpr ⟨r,Finset.mem_univ _,?_⟩
      change (readTarget (slotAddress (W.mate (refs r).val))).1 = i
      rw [hs,congrArg Subtype.val hre]
      exact hxi
  unfold jointRecordInitialTreeBlocks actualJointReferenceSparseRecord
  rw [hE,hsource,htarget]
  simp only [Finset.image_image,Function.comp_def,rawRow]
  rfl

/-- Equal joint packet fields and the same revealed exceptional row-slot
reader derive raw exceptional mates across genuinely different words. -/
theorem exceptional_raw_mates_eq_of_packet {k M N : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    {X : Finset (SquareOccurrence (Shapes ts))} {Y : Finset (SquareOccurrence (Shapes us))}
    (e : Fin M ≃ X) (f : Fin M ≃ Y)
    (hX : middleOccurrences p.square Sigma.fst = X) (hY : middleOccurrences q.square Sigma.fst = Y)
    (addressP : SquareOccurrence (Shapes ts) → Fin N)
    (addressQ : SquareOccurrence (Shapes us) → Fin N)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (middle : Fin M → RawRow k) (readRow : Fin N → RawRow k)
    (readSlot : RawRow k → Fin 4 → RawSlot k)
    (he : ∀ i, middle i = rawRow (e i).val) (hf : ∀ i, middle i = rawRow (f i).val)
    (haP : ∀ b, readRow (addressP b) = rawRow b) (haQ : ∀ b, readRow (addressQ b) = rawRow b)
    (hsP : ∀ b ∈ exceptionalSquareOccurrences p, ∀ n : Fin 4,
      readSlot (rawRow b) n = rawSlot (literalRowSlot ts b n))
    (hsQ : ∀ b ∈ exceptionalSquareOccurrences q, ∀ n : Fin 4,
      readSlot (rawRow b) n = rawSlot (literalRowSlot us b n))
    (hpacket : exceptionalRawActualPacket ts p e hX addressP W =
      exceptionalRawActualPacket us q f hY addressQ V)
    (a : FourierSlotOccurrence (Shapes ts)) (b : FourierSlotOccurrence (Shapes us))
    (hab : rawSlot a = rawSlot b) (haE : slotSquare ts a ∈ exceptionalSquareOccurrences p) :
    rawSlot (W.mate a) = rawSlot (V.mate b) := by
  have hg := (packetRawMateGraph_actual ts p e hX addressP W middle readRow readSlot
    he haP hsP a (rawSlot (W.mate a))).mpr ⟨haE,rfl⟩
  rw [hpacket,hab] at hg
  have hh := (packetRawMateGraph_actual us q f hY addressQ V middle readRow readSlot
    hf haQ hsQ b (rawSlot (W.mate a))).mp hg
  exact hh.2.symm

/-- The one reference target vector supplies the other actual raw mate
lookup. Source positions are the shared local-support record. -/
theorem reference_raw_mates_eq_of_target_code {k R N : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (e : Fin R ≃ criticalReferenceSlots p) (f : Fin R ≃ criticalReferenceSlots q)
    (addressP : FourierSlotOccurrence (Shapes ts) → Fin N)
    (addressQ : FourierSlotOccurrence (Shapes us) → Fin N)
    (source : Fin R → RawSlot k) (readTarget : Fin N → RawSlot k)
    (he : ∀ r, source r = rawSlot (e r).val) (hf : ∀ r, source r = rawSlot (f r).val)
    (haP : ∀ x, readTarget (addressP x) = rawSlot x)
    (haQ : ∀ y, readTarget (addressQ y) = rawSlot y)
    (hcode : actualReferenceTargetCode ts W e addressP = actualReferenceTargetCode us V f addressQ)
    (a : FourierSlotOccurrence (Shapes ts)) (b : FourierSlotOccurrence (Shapes us))
    (hab : rawSlot a = rawSlot b) (haRef : a ∈ criticalReferenceSlots p) :
    rawSlot (W.mate a) = rawSlot (V.mate b) := by
  have hg := (referenceRawMateGraph_actual ts W e addressP source readTarget he haP a
    (rawSlot (W.mate a))).mpr ⟨haRef,rfl⟩
  rw [hcode,hab] at hg
  have hh := (referenceRawMateGraph_actual us V f addressQ source readTarget hf haQ b
    (rawSlot (W.mate a))).mp hg
  exact hh.2.symm

end EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

end

/-! ## `reference_parser_data` -/

section

/-!
# Sparse joint record equality supplies initialized blocks and common raw cuts

All raw physical circle images come from the literal saved sources and the
one target vector. The actual E support comes from the joint row packet.
These equalities recover the exact global raw cut and every local raw cut,
with no common future tree word required.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

open CorePhysical

private theorem enum_image_eq {A C : Type*} [DecidableEq A] [DecidableEq C]
    {R : ℕ} (X : Finset A) (e : Fin R ≃ X) (f : A → C) :
    Finset.univ.image (fun r => f (e r).val) = X.image f := by
  classical
  ext z
  constructor
  · rintro hz
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨(e r).val,(e r).property,hr⟩
  · rintro hz
    obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp hz
    obtain ⟨r,hr⟩ := e.surjective ⟨x,hx⟩
    exact Finset.mem_image.mpr ⟨r,Finset.mem_univ _,
      (congrArg (fun a : X => f a.val) hr).trans hxz⟩

theorem jointRecordCircleNodes_actual {k M Nrow R Nslot B : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (rowAddress : SquareOccurrence (Shapes ts) → Fin Nrow) (W : OverlapWickWitness p)
    (refs : Fin R ≃ criticalReferenceSlots p)
    (slotAddress : FourierSlotOccurrence (Shapes ts) → Fin Nslot) (directions : Fin B → Bool)
    (source : Fin R → RawSlot k) (readTarget : Fin Nslot → RawSlot k)
    (hr : ∀ r, source r = rawSlot (refs r).val)
    (hs : ∀ x, readTarget (slotAddress x) = rawSlot x) :
    jointRecordCircleNodes source readTarget
      (actualJointReferenceSparseRecord ts p e hX rowAddress W refs slotAddress directions) =
        (referenceCircleNodes ts W).image (rawCircleNode ts) := by
  classical
  unfold jointRecordCircleNodes actualJointReferenceSparseRecord referenceCircleNodes
  rw [Finset.image_union,Finset.image_image,Finset.image_image]
  congr 1
  · calc
      _ = Finset.univ.image (fun r => rawCircleNode ts (slotNode ts (refs r).val)) := by
        apply Finset.image_congr
        intro r _
        exact (congrArg rawSlotNode (hr r)).trans (rawCircleNode_slotNode ts (refs r).val).symm
      _ = _ := enum_image_eq (criticalReferenceSlots p) refs
        (fun x => rawCircleNode ts (slotNode ts x))
  · calc
      _ = Finset.univ.image (fun r => rawCircleNode ts (slotNode ts (W.mate (refs r).val))) := by
        apply Finset.image_congr
        intro r _
        exact (congrArg rawSlotNode (hs (W.mate (refs r).val))).trans
          (rawCircleNode_slotNode ts (W.mate (refs r).val)).symm
      _ = _ := enum_image_eq (criticalReferenceSlots p) refs
        (fun x => rawCircleNode ts (slotNode ts (W.mate x)))

/-- Raw E address equality determines the exact local exceptional row sets,
including existence of every needed actual row in the other input word. -/
theorem rawExceptionalRows_eq_of_raw_support {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (hE : E.image rawRow = F.image rawRow) :
    ∀ i, C0rawExceptionalRows ts E i = C0rawExceptionalRows us F i := by
  intro i
  have hsub (ts us : Fin k → Quantitative.DerivationTree)
      (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
      (hE : E.image rawRow = F.image rawRow) :
      C0rawExceptionalRows ts E i ⊆ C0rawExceptionalRows us F i := by
    intro n hn
    obtain ⟨a,ha,han⟩ := Finset.mem_image.mp hn
    have hraw : (i,a.val) ∈ F.image rawRow := by
      rw [← hE]
      exact Finset.mem_image.mpr ⟨⟨i,a⟩,(mem_directionExceptionalRows ts E i a).mp ha,rfl⟩
    obtain ⟨⟨j,b⟩,hb,hbraw⟩ := Finset.mem_image.mp hraw
    have hji : j = i := congrArg Prod.fst hbraw
    subst j
    exact Finset.mem_image.mpr ⟨b,(mem_directionExceptionalRows us F i b).mpr hb,
      (congrArg Prod.snd hbraw).trans han⟩
  exact Finset.Subset.antisymm (hsub ts us E F hE) (hsub us ts F E hE.symm)

/-- The counted metadata fields supply both rawcut and initial-block
agreement used by the concrete varying-word stream decoder. -/
theorem joint_sparse_record_parser_data {k M Nrow R Nslot B : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    {X : Finset (SquareOccurrence (Shapes ts))} {Y : Finset (SquareOccurrence (Shapes us))}
    (e : Fin M ≃ X) (f : Fin M ≃ Y)
    (hX : middleOccurrences p.square Sigma.fst = X) (hY : middleOccurrences q.square Sigma.fst = Y)
    (rowAddressP : SquareOccurrence (Shapes ts) → Fin Nrow)
    (rowAddressQ : SquareOccurrence (Shapes us) → Fin Nrow)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (refsP : Fin R ≃ criticalReferenceSlots p) (refsQ : Fin R ≃ criticalReferenceSlots q)
    (slotAddressP : FourierSlotOccurrence (Shapes ts) → Fin Nslot)
    (slotAddressQ : FourierSlotOccurrence (Shapes us) → Fin Nslot)
    (directionsP directionsQ : Fin B → Bool)
    (middle : Fin M → RawRow k) (readRow : Fin Nrow → RawRow k)
    (source : Fin R → RawSlot k) (readTarget : Fin Nslot → RawSlot k)
    (he : ∀ i, middle i = rawRow (e i).val) (hf : ∀ i, middle i = rawRow (f i).val)
    (haP : ∀ b, readRow (rowAddressP b) = rawRow b) (haQ : ∀ b, readRow (rowAddressQ b) = rawRow b)
    (hrP : ∀ r, source r = rawSlot (refsP r).val) (hrQ : ∀ r, source r = rawSlot (refsQ r).val)
    (hsP : ∀ x, readTarget (slotAddressP x) = rawSlot x)
    (hsQ : ∀ y, readTarget (slotAddressQ y) = rawSlot y)
    (hrecord : actualJointReferenceSparseRecord ts p e hX rowAddressP W refsP slotAddressP directionsP =
      actualJointReferenceSparseRecord us q f hY rowAddressQ V refsQ slotAddressQ directionsQ) :
    initialReferenceTreeBlocks ts W = initialReferenceTreeBlocks us V ∧
      (∀ i, prefixRawCuts ts (referenceVertexCuts ts W) i = prefixRawCuts us (referenceVertexCuts us V) i) ∧
      (∀ i, C0rawExceptionalRows ts (exceptionalSquareOccurrences p) i =
        C0rawExceptionalRows us (exceptionalSquareOccurrences q) i) := by
  let P := actualJointReferenceSparseRecord ts p e hX rowAddressP W refsP slotAddressP directionsP
  let Q := actualJointReferenceSparseRecord us q f hY rowAddressQ V refsQ slotAddressQ directionsQ
  have hEr := congrArg (fun Z : JointReferenceSparseAlphabet M Nrow R Nslot B =>
    packetRawExceptionalRows middle readRow Z.1) hrecord
  have hEp := packetRawExceptionalRows_actual ts p e hX rowAddressP W middle readRow he haP
  have hEq := packetRawExceptionalRows_actual us q f hY rowAddressQ V middle readRow hf haQ
  have hE : (exceptionalSquareOccurrences p).image rawRow =
      (exceptionalSquareOccurrences q).image rawRow := hEp.symm.trans (hEr.trans hEq)
  have hCr := congrArg (jointRecordCircleNodes source readTarget) hrecord
  have hCp := jointRecordCircleNodes_actual ts p e hX rowAddressP W refsP slotAddressP directionsP source readTarget hrP hsP
  have hCq := jointRecordCircleNodes_actual us q f hY rowAddressQ V refsQ slotAddressQ directionsQ source readTarget hrQ hsQ
  have hC : (referenceCircleNodes ts W).image (rawCircleNode ts) =
      (referenceCircleNodes us V).image (rawCircleNode us) := hCp.symm.trans (hCr.trans hCq)
  refine ⟨?_,reference_prefixRawCuts_eq_of_sparse_raw_data ts us W V hE hC,
    rawExceptionalRows_eq_of_raw_support ts us _ _ hE⟩
  have hIr := congrArg (jointRecordInitialTreeBlocks middle readRow source readTarget) hrecord
  have hIp := jointRecordInitialTreeBlocks_actual ts p e hX rowAddressP W refsP slotAddressP directionsP
    middle readRow source readTarget he haP hrP hsP
  have hIq := jointRecordInitialTreeBlocks_actual us q f hY rowAddressQ V refsQ slotAddressQ directionsQ
    middle readRow source readTarget hf haQ hrQ hsQ
  exact hIp.symm.trans (hIr.trans hIq)

end EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

end
