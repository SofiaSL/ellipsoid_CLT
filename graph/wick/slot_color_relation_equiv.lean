import graph.overlap.wick_witness
import graph.exceptional.zero
import graph.overlap.wick_global_pairing

/-!
# Slot color relation equiv

This module collects the following parts, each in its own section:

- `pattern_reconstruction`: Reconstruction from actual slot mates and exceptional restricted partitions
- `slot_color_relation_equiv`: Raw colored Wick pairings depend only on same-factor equality on actual slots. A slot bijection preserving and reflecting this relation may remove empty factor fibers without choosing any original mat
-/

/-! ## `pattern_reconstruction` -/

section

/-!
# Reconstruction from actual slot mates and exceptional restricted partitions

Nonisolated vertex occurrences have an incident Fourier slot. Its actual Wick
mate belongs to the same vertex class in another block. Outside the stored
exceptional occurrence set, this forces exactly two occurrences, whose entire
relation is therefore determined by that mate. Exceptional relations are kept
as actual restricted setoids, rather than arbitrary assumed decoders.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance wickReconstructionQuotientFintype
    {ι : Type*} [Finite ι] (r : Setoid ι) : Fintype (Quotient r) := Fintype.ofFinite _

/-- A finite exceptional subset together with the restricted actual partition. -/
abbrev ExceptionalPartitionRecord (ι : Type*) := Σ E : Finset ι, Setoid E

noncomputable def exceptionalPartitionRecord {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k) : ExceptionalPartitionRecord ι :=
  ⟨exceptionalOccurrences r block, Setoid.comap Subtype.val r⟩

private def recordRelation {ι : Type*} (R : ExceptionalPartitionRecord ι) (a b : ι) : Prop :=
  ∃ ha : a ∈ R.1, ∃ hb : b ∈ R.1, R.2.r ⟨a, ha⟩ ⟨b, hb⟩

private theorem mem_exceptionalOccurrences_iff {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k) (a : ι) :
    a ∈ exceptionalOccurrences r block ↔
      3 ≤ (appearanceBlocks r block (Quotient.mk r a)).card := by
  simp [exceptionalOccurrences, exceptionalClasses]

private theorem exceptional_mem_congr {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k) {a b : ι} (hab : r.r a b) :
    a ∈ exceptionalOccurrences r block ↔ b ∈ exceptionalOccurrences r block := by
  simp only [mem_exceptionalOccurrences_iff]
  rw [Quotient.sound hab]

private theorem restricted_relation_of_record_eq
    {ι : Type*} [Fintype ι] {k : ℕ} (r s : Setoid ι) (block : ι → Fin k)
    (hrec : exceptionalPartitionRecord r block = exceptionalPartitionRecord s block)
    (a b : ι) (ha : a ∈ exceptionalOccurrences r block)
    (hb : b ∈ exceptionalOccurrences r block) : r.r a b ↔ s.r a b := by
  have hset : exceptionalOccurrences r block = exceptionalOccurrences s block :=
    congrArg Sigma.fst hrec
  have ha' : a ∈ exceptionalOccurrences s block := hset ▸ ha
  have hb' : b ∈ exceptionalOccurrences s block := hset ▸ hb
  have hh := congrArg (fun R : ExceptionalPartitionRecord ι => recordRelation R a b) hrec
  have hhiff : recordRelation (exceptionalPartitionRecord r block) a b ↔
      recordRelation (exceptionalPartitionRecord s block) a b :=
    ⟨fun h => hh ▸ h, fun h => hh.symm ▸ h⟩
  change ((∃ _ : a ∈ exceptionalOccurrences r block,
      ∃ _ : b ∈ exceptionalOccurrences r block, r.r a b) ↔
    (∃ _ : a ∈ exceptionalOccurrences s block,
      ∃ _ : b ∈ exceptionalOccurrences s block, s.r a b)) at hhiff
  simpa [ha, hb, ha', hb'] using hhiff

private theorem two_le_appearances_of_partner {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k) (a b : ι)
    (hba : r.r b a) (hne : block b ≠ block a) :
    2 ≤ (appearanceBlocks r block (Quotient.mk r a)).card := by
  have ha : block a ∈ appearanceBlocks r block (Quotient.mk r a) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨a, rfl, rfl⟩
  have hb : block b ∈ appearanceBlocks r block (Quotient.mk r a) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨b, rfl, Quotient.sound hba⟩
  have hh := Finset.one_lt_card.mpr ⟨block a, ha, block b, hb, hne.symm⟩
  omega

private theorem relation_iff_eq_or_partner
    {ι : Type*} [Fintype ι] {k : ℕ} (r : Setoid ι) (block : ι → Fin k)
    (hinj : ∀ a b, block a = block b → r.r a b → a = b)
    (a b : ι) (hba : r.r b a) (hne : block b ≠ block a)
    (hcard : (appearanceBlocks r block (Quotient.mk r a)).card = 2)
    (c : ι) : r.r a c ↔ c = a ∨ c = b := by
  have hs : ({block a, block b} : Finset (Fin k)) ⊆
      appearanceBlocks r block (Quotient.mk r a) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      exact (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨a, rfl, rfl⟩
    · have hi' : i = block b := Finset.mem_singleton.mp hi
      subst i
      exact (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨b, rfl, Quotient.sound hba⟩
  have hset : ({block a, block b} : Finset (Fin k)) =
      appearanceBlocks r block (Quotient.mk r a) :=
    Finset.eq_of_subset_of_card_le hs (by simp [hne.symm, hcard])
  constructor
  · intro hac
    have hc : block c ∈ appearanceBlocks r block (Quotient.mk r a) :=
      (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨c, rfl, Quotient.sound (r.symm hac)⟩
    rw [← hset] at hc
    rcases Finset.mem_insert.mp hc with hca | hcb
    · exact Or.inl (hinj c a hca (r.symm hac))
    · exact Or.inr (hinj c b (Finset.mem_singleton.mp hcb) (r.trans (r.symm hac) (r.symm hba)))
  · intro hc
    rcases hc with hca | hcb
    · rw [hca]
    · rw [hcb]
      exact r.symm hba

/-- A shared actual partner in another block and the exceptional restricted
partition determine the whole setoid. This is a finite reconstruction theorem,
not a combinatorial counting hypothesis. -/
theorem setoid_eq_of_partner_and_exceptional_record
    {ι : Type*} [Fintype ι] {k : ℕ} (r s : Setoid ι) (block : ι → Fin k)
    (hrinj : ∀ a b, block a = block b → r.r a b → a = b)
    (hsinj : ∀ a b, block a = block b → s.r a b → a = b)
    (partner : ι → ι) (hblock : ∀ a, block (partner a) ≠ block a)
    (hr : ∀ a, r.r (partner a) a) (hs : ∀ a, s.r (partner a) a)
    (hrec : exceptionalPartitionRecord r block = exceptionalPartitionRecord s block) : r = s := by
  have hset : exceptionalOccurrences r block = exceptionalOccurrences s block :=
    congrArg Sigma.fst hrec
  apply Setoid.ext
  intro a b
  by_cases ha : a ∈ exceptionalOccurrences r block
  · constructor
    · intro hab
      have hb := (exceptional_mem_congr r block hab).mp ha
      exact (restricted_relation_of_record_eq r s block hrec a b ha hb).mp hab
    · intro hab
      have ha' : a ∈ exceptionalOccurrences s block := hset ▸ ha
      have hb' := (exceptional_mem_congr s block hab).mp ha'
      have hb : b ∈ exceptionalOccurrences r block := hset.symm ▸ hb'
      exact (restricted_relation_of_record_eq r s block hrec a b ha hb).mpr hab
  · have ha' : a ∉ exceptionalOccurrences s block := by simpa only [hset] using ha
    have hrlo := two_le_appearances_of_partner r block a (partner a) (hr a) (hblock a)
    have hslo := two_le_appearances_of_partner s block a (partner a) (hs a) (hblock a)
    have hrhi : ¬3 ≤ (appearanceBlocks r block (Quotient.mk r a)).card := by
      simpa only [mem_exceptionalOccurrences_iff] using ha
    have hshi : ¬3 ≤ (appearanceBlocks s block (Quotient.mk s a)).card := by
      simpa only [mem_exceptionalOccurrences_iff] using ha'
    have hrcard : (appearanceBlocks r block (Quotient.mk r a)).card = 2 := by omega
    have hscard : (appearanceBlocks s block (Quotient.mk s a)).card = 2 := by omega
    exact (relation_iff_eq_or_partner r block hrinj a (partner a) (hr a) (hblock a) hrcard b).trans
      (relation_iff_eq_or_partner s block hsinj a (partner a) (hs a) (hblock a) hscard b).symm

/-- Actual encoded overlap patterns are determined by the physical slot-mate
permutation and the exceptional restricted square/circle partitions. Nonzero
moments are not needed once actual witnesses are supplied. -/
theorem overlapPattern_eq_of_mate_and_exceptional_records
    {k : ℕ} {τ : Fin k → BipartiteShape}
    (hnonisolatedS : ∀ i b, ∃ c, 0 < (τ i).index b c)
    (hnonisolatedC : ∀ i c, ∃ b, 0 < (τ i).index b c)
    (p q : TraceOverlapPattern τ) (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hmate : W.mate = V.mate)
    (hsquare : exceptionalPartitionRecord p.square Sigma.fst =
      exceptionalPartitionRecord q.square Sigma.fst)
    (hcircle : exceptionalPartitionRecord p.circle Sigma.fst =
      exceptionalPartitionRecord q.circle Sigma.fst) : p = q := by
  have hsInj (r : TraceOverlapPattern τ) (a b : SquareOccurrence τ)
      (hab : a.1 = b.1) (hrel : r.square.r a b) : a = b := by
    rcases a with ⟨i, a⟩
    rcases b with ⟨j, b⟩
    change i = j at hab
    subst j
    have heq := r.square_injective i a b hrel
    subst b
    rfl
  have hcInj (r : TraceOverlapPattern τ) (a b : CircleOccurrence τ)
      (hab : a.1 = b.1) (hrel : r.circle.r a b) : a = b := by
    rcases a with ⟨i, a⟩
    rcases b with ⟨j, b⟩
    change i = j at hab
    subst j
    have heq := r.circle_injective i a b hrel
    subst b
    rfl
  let squareSlot (a : SquareOccurrence τ) : FourierSlotOccurrence τ :=
    ⟨⟨a.1, a.2, (hnonisolatedS a.1 a.2).choose⟩,
      ⟨0, (hnonisolatedS a.1 a.2).choose_spec⟩⟩
  let circleSlot (a : CircleOccurrence τ) : FourierSlotOccurrence τ :=
    ⟨⟨a.1, (hnonisolatedC a.1 a.2).choose, a.2⟩,
      ⟨0, (hnonisolatedC a.1 a.2).choose_spec⟩⟩
  apply traceOverlapPattern_ext
  · let partner (a : SquareOccurrence τ) : SquareOccurrence τ :=
      ⟨(W.mate (squareSlot a)).1.1, (W.mate (squareSlot a)).1.2.1⟩
    apply setoid_eq_of_partner_and_exceptional_record p.square q.square Sigma.fst
      (hsInj p) (hsInj q) partner
    · intro a
      exact W.mate_block_ne (squareSlot a)
    · intro a
      exact Quotient.exact (W.mate_square_class (squareSlot a))
    · intro a
      have hh := V.mate_square_class (squareSlot a)
      rw [← hmate] at hh
      exact Quotient.exact hh
    · exact hsquare
  · let partner (a : CircleOccurrence τ) : CircleOccurrence τ :=
      ⟨(W.mate (circleSlot a)).1.1, (W.mate (circleSlot a)).1.2.2⟩
    apply setoid_eq_of_partner_and_exceptional_record p.circle q.circle Sigma.fst
      (hcInj p) (hcInj q) partner
    · intro a
      exact W.mate_block_ne (circleSlot a)
    · intro a
      exact Quotient.exact (W.mate_circle_class (circleSlot a))
    · intro a
      have hh := V.mate_circle_class (circleSlot a)
      rw [← hmate] at hh
      exact Quotient.exact hh
    · exact hcircle

abbrev PatternWickWitness {k : ℕ} (τ : Fin k → BipartiteShape) :=
  Σ p : TraceOverlapPattern τ, OverlapWickWitness p

/-- Concrete finite reconstruction data, storing exceptional setoids on their
actual occurrence subsets and a single physical slot involution. -/
noncomputable def patternWickRecord {k : ℕ} {τ : Fin k → BipartiteShape}
    (P : PatternWickWitness τ) :
    ExceptionalPartitionRecord (SquareOccurrence τ) ×
      ExceptionalPartitionRecord (CircleOccurrence τ) ×
        Equiv.Perm (FourierSlotOccurrence τ) :=
  (exceptionalPartitionRecord P.1.square Sigma.fst,
    exceptionalPartitionRecord P.1.circle Sigma.fst, P.2.mate)

/-- The concrete record recovers both the actual pattern and every actual Wick
choice. No exceptional relation or slot choice is silently discarded. -/
theorem patternWickRecord_injective {k : ℕ} {τ : Fin k → BipartiteShape}
    (hnonisolatedS : ∀ i b, ∃ c, 0 < (τ i).index b c)
    (hnonisolatedC : ∀ i c, ∃ b, 0 < (τ i).index b c) :
    Function.Injective (patternWickRecord (τ := τ)) := by
  rintro ⟨p, W⟩ ⟨q, V⟩ h
  have hs := congrArg Prod.fst h
  have hc := congrArg (fun x => x.2.1) h
  have hm := congrArg (fun x => x.2.2) h
  have hp := overlapPattern_eq_of_mate_and_exceptional_records hnonisolatedS hnonisolatedC
    p q W V hm hs hc
  cases hp
  have hW : W = V := OverlapWickWitness.mate_injective hm
  exact congrArg (Sigma.mk p) hW

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `slot_color_relation_equiv` -/

section

/-! Raw colored Wick pairings depend only on same-factor equality on
actual slots. A slot bijection preserving and reflecting this relation
may remove empty factor fibers without choosing any original mate. -/
open scoped Classical
namespace EllipsoidFitting.Graph.Wick
variable {A B I J : Type*}

noncomputable def colorRelationPairingEquiv (c : A→ I) (d : A→ J)
    (h : ∀x y,c x=c y↔d x=d y) : Pairing c≃Pairing d:=by
  apply Equiv.subtypeEquivRight
  intro P
  constructor
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    intro z hz
    exact hn z ((h (P z) z).mpr hz)
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    intro z hz
    exact hn z ((h (P z) z).mp hz)

@[simp] theorem colorRelationPairingEquiv_val (c : A→ I) (d : A→ J)
    (h : ∀x y,c x=c y↔d x=d y) (P : Pairing c) :
    (colorRelationPairingEquiv c d h P).val=P.val:=rfl

noncomputable def slotColorRelationPairingEquiv (E : A≃B) (c : A→ I) (d : B→ J)
    (h : ∀x y,c x=c y↔d (E x)=d (E y)) : Pairing c≃Pairing d:=
  (colorRelationPairingEquiv c (fun x=>d (E x)) h).trans (slotPairingEquiv E d)

@[simp] theorem slotColorRelationPairingEquiv_mate (E : A≃B) (c : A→ I) (d : B→ J)
    (h : ∀x y,c x=c y↔d (E x)=d (E y)) (P : Pairing c) (z : A) :
    (slotColorRelationPairingEquiv E c d h P).val (E z)=E (P.val z):=
  slotPairingEquiv_apply E d (colorRelationPairingEquiv c (fun x=>d (E x)) h P) z
end EllipsoidFitting.Graph.Wick

end
