import graph.offdiag.schur.scalar.paired_cover_data
import graph.offdiag.schur.actual.reduced_domain
import graph.finite.exceptional_count

/-!
# Compressed record

This module collects the following parts, each in its own section:

- `compressed_record_fibers`: The SAME original mixed pairing decomposes into its computed charged support, sparse mates and one inactive-root receiver code per copy, then the proved paired-cover completion. No decoder or fiber co
- `compressed_record_count`: Finite counts of the COMPUTED mixed scalar records at their own raw excess. Sparse mates use only actual C slots; each inactive root uses one copy address and a two-port permutation. The exact complet
-/

/-! ## `compressed_record_fibers` -/

section

/-! The SAME original mixed pairing decomposes into its computed charged
support, sparse mates and one inactive-root receiver code per copy, then
the proved paired-cover completion. No decoder or fiber count is assumed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {I : Type} [Fintype I]

def ScalarOccupiedReduced (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (d m : ℕ) (P : RawPairing τ l s) : Prop :=
  Nonempty (GeneratedLabels τ l s P d m) ∧
    Stationary.ActualNoLeadingOn τ l s Finset.univ P ∧
      Stationary.ActualNoLaterSingletonOn τ l s Finset.univ P

abbrev ScalarOccupiedReducedRaw (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (d m : ℕ) := {P : RawPairing τ l s //ScalarOccupiedReduced τ l s d m P}

/-- This is the SAME raw's own excess, not a transported pre-strip value. -/
abbrev ScalarReducedRawLayer (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (q v d m : ℕ) :=
  {P : ScalarOccupiedReducedRaw τ l s d m //
    (mixedRawDimensionDeficit τ l s P.val+(q : ℤ)).toNat=v}

noncomputable local instance scalar86RawFintype (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) : Fintype (RawPairing τ l s) := Fintype.ofFinite _

abbrev ScalarRootRecord (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) :=
  Finset (Row τ l) × ((Slot τ l s → Option (Slot τ l s)) ×
    (I → Option (InactiveRootRecordCode I)))

noncomputable def scalarRootRecord (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    ScalarRootRecord τ l s :=
  (chargedRootSeedRows τ l s hshape P,
    (fun z => if factorRow τ l z.1∈chargedRootSeedRows τ l s hshape P
      then some (P.val z) else none,
      normalInactiveRootCode τ l s hshape P))

theorem scalarRootRecord_rows_eq (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P Q : RawPairing τ l s)
    (h : scalarRootRecord τ l s hshape P=scalarRootRecord τ l s hshape Q) :
    chargedRootSeedRows τ l s hshape P=chargedRootSeedRows τ l s hshape Q :=
  congrArg (fun ρ : ScalarRootRecord τ l s => ρ.1) h

theorem scalarRootRecord_seedRows_eq (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P Q : RawPairing τ l s)
    (h : scalarRootRecord τ l s hshape P=scalarRootRecord τ l s hshape Q) :
    completionRootSeedRows τ l s hshape P=completionRootSeedRows τ l s hshape Q :=
  congrArg (fun C : Finset (Row τ l) => C∪inactiveRootRows τ l s)
    (scalarRootRecord_rows_eq τ l s hshape P Q h)

private theorem scalar86_inactive_ports_eq
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P Q : RawPairing τ l s)
    (h : scalarRootRecord τ l s hshape P=scalarRootRecord τ l s hshape Q)
    (b : I) (hb : s b  ≠  0)
    (hP : (Sum.inr ⟨b,0⟩ : Row τ l)∉exceptionalRows τ l s hshape P)
    (hQ : (Sum.inr ⟨b,0⟩ : Row τ l)∉exceptionalRows τ l s hshape Q) :
    inactiveOutputRootRecord τ l s P b=inactiveOutputRootRecord τ l s Q b := by
  have hc := congrArg (fun ρ : ScalarRootRecord τ l s => ρ.2.2) h
  have hm := congrArg (fun σ : I → Option (InactiveRootRecordCode I) =>
    fun c => (σ c).map (decodeInactiveRootRecord τ l s)) hc
  have hv : normalInactiveRootView τ l s hshape P=normalInactiveRootView τ l s hshape Q :=
    (normalInactiveRootCode_decode τ l s hshape P).symm.trans
      (hm.trans (normalInactiveRootCode_decode τ l s hshape Q))
  have hh := congrFun hv b
  simp only [normalInactiveRootView,dite_eq_left (show s b  ≠  0 ∧
      (Sum.inr ⟨b,0⟩ : Row τ l)∉exceptionalRows τ l s hshape P from ⟨hb,hP⟩),
    dite_eq_left (show s b  ≠  0 ∧
      (Sum.inr ⟨b,0⟩ : Row τ l)∉exceptionalRows τ l s hshape Q from ⟨hb,hQ⟩)] at hh
  exact Option.some.inj hh

/-- Equality of the actual compressed records recovers EVERY B mate.
Outside C both inactive ports come from one original receiver-copy code. -/
theorem scalarRootRecord_bad_mate_eq (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P Q : RawPairing τ l s)
    (h : scalarRootRecord τ l s hshape P=scalarRootRecord τ l s hshape Q)
    (z : Slot τ l s) (hz : factorRow τ l z.1∈completionRootSeedRows τ l s hshape Q) :
    P.val z=Q.val z := by
  classical
  have hC := scalarRootRecord_rows_eq τ l s hshape P Q h
  by_cases hn : factorRow τ l z.1∈chargedRootSeedRows τ l s hshape Q
  · have hnP : factorRow τ l z.1∈chargedRootSeedRows τ l s hshape P := by
      rw [hC]
      exact hn
    have hh := congrFun (congrArg (fun ρ : ScalarRootRecord τ l s => ρ.2.1) h) z
    change (if factorRow τ l z.1∈chargedRootSeedRows τ l s hshape P
        then some (P.val z) else none)=
      (if factorRow τ l z.1∈chargedRootSeedRows τ l s hshape Q
        then some (Q.val z) else none) at hh
    rw [ite_eq_left hnP,ite_eq_left hn] at hh
    exact Option.some.inj hh
  · have hI : factorRow τ l z.1∈inactiveRootRows τ l s :=
      (Finset.mem_union.mp hz).resolve_left hn
    obtain ⟨b,hb,hrb⟩ := (mem_inactiveRootRows τ l s _).mp hI
    have hnP : factorRow τ l z.1∉chargedRootSeedRows τ l s hshape P := by
      rw [hC]
      exact hn
    have hEP : (Sum.inr ⟨b,0⟩ : Row τ l)∉exceptionalRows τ l s hshape P := by
      intro he
      exact hnP (hrb.symm ▸ exceptionalRows_subset_chargedRootSeedRows τ l s hshape P he)
    have hEQ : (Sum.inr ⟨b,0⟩ : Row τ l)∉exceptionalRows τ l s hshape Q := by
      intro he
      exact hn (hrb.symm ▸ exceptionalRows_subset_chargedRootSeedRows τ l s hshape Q he)
    have hports := scalar86_inactive_ports_eq τ l s hshape P Q h b hb hEP hEQ
    obtain ⟨u,hu⟩ := inactiveOutputNeighborSlot_covers τ l s b hb z hrb
    have he := congrFun hports u
    change P.val (mixedOutputNeighborSlot τ l s b u)=Q.val (mixedOutputNeighborSlot τ l s b u) at he
    exact (congrArg P.val hu.symm).trans (he.trans (congrArg Q.val hu))

theorem scalarOccupiedReduced_cover_valid (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ)
    (P : ScalarOccupiedReducedRaw τ l s d m) :
    (scalarPairedCoverData τ l s hshape P.val).Valid (rawSlotMatching τ l s P.val) := by
  obtain ⟨X⟩ := P.property.1
  exact scalarPairedCoverData_actual_valid τ l s hshape P.val X

/-- The other five fields use the SAME geometry and same recovered B.
The proper numeric witness is P's own witness, not Q's witness. -/
theorem scalarOccupiedReduced_cover_valid_of_record_eq
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ)
    (P Q : ScalarOccupiedReducedRaw τ l s d m)
    (h : scalarRootRecord τ l s hshape P.val=scalarRootRecord τ l s hshape Q.val) :
    (scalarPairedCoverData τ l s hshape Q.val).Valid (rawSlotMatching τ l s P.val) := by
  have hB := scalarRootRecord_seedRows_eq τ l s hshape P.val Q.val h
  have V := scalarOccupiedReduced_cover_valid τ l s hshape d m P
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    change P.val.val z=Q.val.val z
    exact scalarRootRecord_bad_mate_eq τ l s hshape P.val Q.val h z hz
  · intro r hr u
    have hrP : r∉completionRootSeedRows τ l s hshape P.val := by rw [hB];exact hr
    exact V.whole_row r hrP u
  · intro r hr
    have hrP : r∉completionRootSeedRows τ l s hshape P.val := by rw [hB];exact hr
    have hh := V.target_good r hrP
    change factorRow τ l (P.val.val
      ((scalarPairedCoverData τ l s hshape P.val).rowChart r hrP (0,0)).val).1∉
      completionRootSeedRows τ l s hshape P.val at hh
    change factorRow τ l (P.val.val
      ((scalarPairedCoverData τ l s hshape Q.val).rowChart r hr (0,0)).val).1∉
      completionRootSeedRows τ l s hshape Q.val
    rw [hB] at hh
    exact hh
  · intro r hr
    have hrP : r∉completionRootSeedRows τ l s hshape P.val := by rw [hB];exact hr
    exact V.target_ne r hrP
  · intro z hz
    have hzP : factorRow τ l z.1∉completionRootSeedRows τ l s hshape P.val := by rw [hB];exact hz
    exact V.angle_commute z hzP
  · intro z hz
    have hzP : factorRow τ l z.1∉completionRootSeedRows τ l s hshape P.val := by rw [hB];exact hz
    exact V.circle_commute z hzP

noncomputable abbrev ScalarRootRecordRange (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ) :=
  Set.range (fun P : ScalarReducedRawLayer τ l s q v d m => scalarRootRecord τ l s hshape P.val.val)

abbrev ScalarRootRecordFiber (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ)
    (ρ : ScalarRootRecordRange τ l s hshape q v d m) :=
  {P : ScalarReducedRawLayer τ l s q v d m //scalarRootRecord τ l s hshape P.val.val=ρ.val}

noncomputable def scalarRootRecordRepresentative (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ)
    (ρ : ScalarRootRecordRange τ l s hshape q v d m) : ScalarReducedRawLayer τ l s q v d m :=
  Classical.choose ρ.property

theorem scalarRootRecordRepresentative_record (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ)
    (ρ : ScalarRootRecordRange τ l s hshape q v d m) :
    scalarRootRecord τ l s hshape
      (scalarRootRecordRepresentative τ l s hshape q v d m ρ).val.val=ρ.val :=
  Classical.choose_spec ρ.property

noncomputable def scalarRootRecordFiberToCompletion
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ)
    (ρ : ScalarRootRecordRange τ l s hshape q v d m) :
    ScalarRootRecordFiber τ l s hshape q v d m ρ →
      (scalarPairedCoverData τ l s hshape
        (scalarRootRecordRepresentative τ l s hshape q v d m ρ).val.val).Pairing := fun P =>
  ⟨rawSlotMatching τ l s P.val.val.val,
    scalarOccupiedReduced_cover_valid_of_record_eq τ l s hshape d m P.val.val
      (scalarRootRecordRepresentative τ l s hshape q v d m ρ).val
      (P.property.trans (scalarRootRecordRepresentative_record τ l s hshape q v d m ρ).symm)⟩

theorem scalarRootRecordFiberToCompletion_injective
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ)
    (ρ : ScalarRootRecordRange τ l s hshape q v d m) :
    Function.Injective (scalarRootRecordFiberToCompletion τ l s hshape q v d m ρ) := by
  intro P Q h
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply Wick.Pairing.ext
  intro z
  exact congrArg (fun Z : (scalarPairedCoverData τ l s hshape
    (scalarRootRecordRepresentative τ l s hshape q v d m ρ).val.val).Pairing => Z.val.val z) h

/-- Preserve the actual B-dependent completion factor at this profile. -/
theorem scalarRootRecordFiber_card_le_actual_completion
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ)
    (ρ : ScalarRootRecordRange τ l s hshape q v d m) :
    Nat.card (ScalarRootRecordFiber τ l s hshape q v d m ρ)  ≤ 
      2^((Fintype.card (Row τ l)-(ρ.val.1∪inactiveRootRows τ l s).card)/2) := by
  have hi := Nat.card_le_card_of_injective
    (scalarRootRecordFiberToCompletion τ l s hshape q v d m ρ)
    (scalarRootRecordFiberToCompletion_injective τ l s hshape q v d m ρ)
  have hc := scalarPairedCover_completions_card_le τ l s hshape
    (scalarRootRecordRepresentative τ l s hshape q v d m ρ).val.val
  have hC : chargedRootSeedRows τ l s hshape
      (scalarRootRecordRepresentative τ l s hshape q v d m ρ).val.val=ρ.val.1 :=
    congrArg (fun r : ScalarRootRecord τ l s => r.1)
      (scalarRootRecordRepresentative_record τ l s hshape q v d m ρ)
  have hB : completionRootSeedRows τ l s hshape
      (scalarRootRecordRepresentative τ l s hshape q v d m ρ).val.val=
        ρ.val.1∪inactiveRootRows τ l s :=
    congrArg (fun C : Finset (Row τ l) => C∪inactiveRootRows τ l s) hC
  exact hi.trans (by simpa only [hB] using hc)

noncomputable local instance scalar86RangeFintype (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ) :
    Fintype (ScalarRootRecordRange τ l s hshape q v d m) := Fintype.ofFinite _

/-- Complete range/fiber inverse. The inverse returns the SAME raw P;
the record is not falsely claimed to determine the completion bits. -/
noncomputable def scalarReducedRawRecordEquiv
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ) :
    ScalarReducedRawLayer τ l s q v d m ≃
      Σρ : ScalarRootRecordRange τ l s hshape q v d m,
        ScalarRootRecordFiber τ l s hshape q v d m ρ where
  toFun P := ⟨⟨scalarRootRecord τ l s hshape P.val.val,⟨P,rfl⟩⟩,⟨P,rfl⟩⟩
  invFun Z := Z.2.val
  left_inv _ := rfl
  right_inv Z := by
    rcases Z with ⟨⟨ρ,hρ⟩,⟨P,hP⟩⟩
    cases hP
    rfl

theorem scalarReducedRaw_card_le_sum_actual_completions
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ) :
    Nat.card (ScalarReducedRawLayer τ l s q v d m)  ≤ 
      ∑ρ : ScalarRootRecordRange τ l s hshape q v d m,
        2^((Fintype.card (Row τ l)-(ρ.val.1∪inactiveRootRows τ l s).card)/2) := by
  rw [Nat.card_congr (scalarReducedRawRecordEquiv τ l s hshape q v d m),Nat.card_sigma]
  exact Finset.sum_le_sum (fun ρ _ =>
    scalarRootRecordFiber_card_le_actual_completion τ l s hshape q v d m ρ)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord

end

/-! ## `compressed_record_count` -/

section

/-! Finite counts of the COMPUTED mixed scalar records at their own raw
excess. Sparse mates use only actual C slots; each inactive root uses one
copy address and a two-port permutation. The exact completion is separate. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges OriginalEstimatesProof
variable {I : Type} [Fintype I]

noncomputable local instance scalar86SupportedMateFinite (τ : I → FramedShape)
    (l : I → ℕ) (s : I → Fin 2) (C : Finset (Row τ l)) :
    Finite (RowSupportedMate τ l s C) :=
  Finite.of_injective (rowSupportedMateRestriction τ l s C)
    (rowSupportedMateRestriction_injective τ l s C)

abbrev ScalarBoundedRootRecordCode (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : ℕ) :=
  ΣC : BoundedExceptionalSubset (Row τ l) b,
    RowSupportedMate τ l s C.val × (I → Option (InactiveRootRecordCode I))

noncomputable local instance scalar86BoundedRootCodeFinite (τ : I → FramedShape)
    (l : I → ℕ) (s : I → Fin 2) (b : ℕ) :
    Finite (ScalarBoundedRootRecordCode τ l s b) := by
  let : ∀C : BoundedExceptionalSubset (Row τ l) b,
      Finite (RowSupportedMate τ l s C.val × (I → Option (InactiveRootRecordCode I))) :=
    fun C => inferInstance
  infer_instance

noncomputable def decodeScalarBoundedRootRecordCode (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : ℕ) (c : ScalarBoundedRootRecordCode τ l s b) :
    ScalarRootRecord τ l s := (c.1.val,(c.2.1.val,c.2.2))

noncomputable def scalarRootRecordPool (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : ℕ) : ℕ :=
  (Nat.card (Row τ l)+1)^b * (Nat.card (Slot τ l s)+1)^(4*b) *
    (2*Nat.card I+1)^(Nat.card I)

theorem scalarInactiveRootOptionChoices_card :
    Nat.card (I → Option (InactiveRootRecordCode I))=(2*Nat.card I+1)^(Nat.card I) := by
  have ho : Nat.card (Option (InactiveRootRecordCode I))=2*Nat.card I+1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_option,←Nat.card_eq_fintype_card,
      inactiveRootRecordCode_card]
  simp only [Nat.card_fun,ho]

theorem scalarBoundedRootRecordCode_card_le (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (b : ℕ) :
    Nat.card (ScalarBoundedRootRecordCode τ l s b)  ≤  scalarRootRecordPool τ l s b := by
  let : Fintype (BoundedExceptionalSubset (Row τ l) b) := Fintype.ofFinite _
  let : ∀C : BoundedExceptionalSubset (Row τ l) b,
      Finite (RowSupportedMate τ l s C.val × (I → Option (InactiveRootRecordCode I))) :=
    fun C => inferInstance
  let K := Nat.card (Slot τ l s)+1
  let J := (2*Nat.card I+1)^(Nat.card I)
  have hK : 0 < K := by dsimp only [K];omega
  have hf (C : BoundedExceptionalSubset (Row τ l) b) :
      Nat.card (RowSupportedMate τ l s C.val)  ≤  K^(4*b) := by
    calc
      _  ≤  (Nat.card (Slot τ l s))^(Nat.card (RowSupportedSlots τ l s C.val)) :=
        rowSupportedMate_card_le τ l s C.val
      _  ≤  K^(Nat.card (RowSupportedSlots τ l s C.val)) :=
        Nat.pow_le_pow_left (by dsimp only [K];omega) _
      _  ≤  K^(4*b) := Nat.pow_le_pow_right hK
        ((rowSupportedSlots_card_le τ l s hshape C.val).trans
          (Nat.mul_le_mul_left 4 C.property))
  have hC : Nat.card (BoundedExceptionalSubset (Row τ l) b)  ≤  (Nat.card (Row τ l)+1)^b := by
    simpa only [Nat.card_eq_fintype_card] using
      (card_boundedExceptionalSubset_le (α:=Row τ l) b)
  calc
    _ = ∑C : BoundedExceptionalSubset (Row τ l) b,Nat.card (RowSupportedMate τ l s C.val)*J := by
      rw [Nat.card_sigma]
      simp only [Nat.card_prod,scalarInactiveRootOptionChoices_card,J]
    _  ≤  ∑_C : BoundedExceptionalSubset (Row τ l) b,K^(4*b)*J :=
      Finset.sum_le_sum (fun C _ => Nat.mul_le_mul_right _ (hf C))
    _ = Nat.card (BoundedExceptionalSubset (Row τ l) b)*(K^(4*b)*J) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,Nat.cast_id]
    _  ≤  (Nat.card (Row τ l)+1)^b*(K^(4*b)*J) := Nat.mul_le_mul_right _ hC
    _ = scalarRootRecordPool τ l s b := by dsimp only [scalarRootRecordPool,K,J];ring

/-- The finite code is built from a representative of the ACTUAL range.
Its size proof uses that representative's own proper labels and selectors. -/
noncomputable def scalarRootRangeFiniteCode
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ)
    (hcopies : Fintype.card I=2*q) (ρ : ScalarRootRecordRange τ l s hshape q v d m) :
    ScalarBoundedRootRecordCode τ l s (1116*v) := by
  let P := scalarRootRecordRepresentative τ l s hshape q v d m ρ
  refine ⟨⟨chargedRootSeedRows τ l s hshape P.val.val,?_⟩,
    ⟨fun z => if factorRow τ l z.1∈chargedRootSeedRows τ l s hshape P.val.val
        then some (P.val.val.val z) else none,?_,?_⟩,
    normalInactiveRootCode τ l s hshape P.val.val⟩
  · have h := chargedRootSeedRows_card_le_scalar_excess_toNat τ l s hshape P.val.val
      (Classical.choice P.val.property.1) P.val.property.2.1 P.val.property.2.2 q hcopies
    simpa only [P.property] using h
  · intro z hz
    simp only [ite_eq_right hz]
  · intro z hz
    exact ⟨P.val.val.val z,by simp only [ite_eq_left hz]⟩

theorem decode_scalarRootRangeFiniteCode
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ)
    (hcopies : Fintype.card I=2*q) (ρ : ScalarRootRecordRange τ l s hshape q v d m) :
    decodeScalarBoundedRootRecordCode τ l s (1116*v)
      (scalarRootRangeFiniteCode τ l s hshape q v d m hcopies ρ)=ρ.val := by
  change scalarRootRecord τ l s hshape
    (scalarRootRecordRepresentative τ l s hshape q v d m ρ).val.val=ρ.val
  exact scalarRootRecordRepresentative_record τ l s hshape q v d m ρ

theorem scalarRootRangeFiniteCode_injective
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ)
    (hcopies : Fintype.card I=2*q) :
    Function.Injective (scalarRootRangeFiniteCode τ l s hshape q v d m hcopies) := by
  intro ρ σ h
  apply Subtype.ext
  exact (decode_scalarRootRangeFiniteCode τ l s hshape q v d m hcopies ρ).symm.trans
    ((congrArg (decodeScalarBoundedRootRecordCode τ l s (1116*v)) h).trans
      (decode_scalarRootRangeFiniteCode τ l s hshape q v d m hcopies σ))

/-- One inactive receiver address per original copy; all actual slot
addresses occur only to powers paid by the SAME raw excess v. -/
theorem scalarRootRecordRange_card_le
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ)
    (hcopies : Fintype.card I=2*q) :
    Nat.card (ScalarRootRecordRange τ l s hshape q v d m)  ≤ 
      scalarRootRecordPool τ l s (1116*v) :=
  (Nat.card_le_card_of_injective _
    (scalarRootRangeFiniteCode_injective τ l s hshape q v d m hcopies)).trans
      (scalarBoundedRootRecordCode_card_le τ l s hshape (1116*v))

noncomputable local instance scalar86CountRangeFintype (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ) :
    Fintype (ScalarRootRecordRange τ l s hshape q v d m) := Fintype.ofFinite _

/-- A coarser RAW count. The sharper public record-sum completion theorem
remains available before any physical/aspect funding or length sum. -/
theorem scalarReducedRaw_card_le
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ)
    (hcopies : Fintype.card I=2*q) :
    Nat.card (ScalarReducedRawLayer τ l s q v d m)  ≤ 
      scalarRootRecordPool τ l s (1116*v)*2^(Nat.card (Row τ l)/2) := by
  have hf (ρ : ScalarRootRecordRange τ l s hshape q v d m) :
      Nat.card (ScalarRootRecordFiber τ l s hshape q v d m ρ)  ≤  2^(Nat.card (Row τ l)/2) := by
    apply (scalarRootRecordFiber_card_le_actual_completion τ l s hshape q v d m ρ).trans
    apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    rw [Nat.card_eq_fintype_card]
    omega
  calc
    _ = ∑ρ : ScalarRootRecordRange τ l s hshape q v d m,
        Nat.card (ScalarRootRecordFiber τ l s hshape q v d m ρ) := by
      rw [Nat.card_congr (scalarReducedRawRecordEquiv τ l s hshape q v d m),Nat.card_sigma]
    _  ≤  ∑_ρ : ScalarRootRecordRange τ l s hshape q v d m,2^(Nat.card (Row τ l)/2) :=
      Finset.sum_le_sum (fun ρ _ => hf ρ)
    _ = Nat.card (ScalarRootRecordRange τ l s hshape q v d m)*2^(Nat.card (Row τ l)/2) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,Nat.cast_id]
    _  ≤  _ := Nat.mul_le_mul_right _ (scalarRootRecordRange_card_le τ l s hshape q v d m hcopies)

theorem scalarSlots_card_le_four_rows (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Nat.card (Slot τ l s)  ≤  4*Nat.card (Row τ l) := by
  classical
  let E : Slot τ l s ≃ RowSupportedSlots τ l s Finset.univ := {
    toFun := fun z => ⟨z,Finset.mem_univ _⟩
    invFun := fun z => z.val
    left_inv := fun _ => rfl
    right_inv := fun z => Subtype.ext rfl }
  calc
    _ = Nat.card (RowSupportedSlots τ l s Finset.univ) := Nat.card_congr E
    _  ≤  4*(Finset.univ : Finset (Row τ l)).card := rowSupportedSlots_card_le τ l s hshape _
    _ = _ := by simp only [Finset.card_univ,Nat.card_eq_fintype_card]

theorem scalarRootRecordPool_le_single_address_base (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (b : ℕ) :
    scalarRootRecordPool τ l s b  ≤ 
      (4*Nat.card (Row τ l)+1)^(5*b)*(2*Nat.card I+1)^(Nat.card I) := by
  have hs := scalarSlots_card_le_four_rows τ l s hshape
  have hR : Nat.card (Row τ l)+1  ≤  4*Nat.card (Row τ l)+1 := by omega
  have hK : Nat.card (Slot τ l s)+1  ≤  4*Nat.card (Row τ l)+1 := by omega
  have hh := Nat.mul_le_mul (Nat.pow_le_pow_left hR b) (Nat.pow_le_pow_left hK (4*b))
  have he : (4*Nat.card (Row τ l)+1)^b*(4*Nat.card (Row τ l)+1)^(4*b)=
      (4*Nat.card (Row τ l)+1)^(5*b) := by
    rw [←pow_add]
    congr 1
    omega
  exact Nat.mul_le_mul_right _ (hh.trans_eq he)

theorem scalarInactiveRootChoices_le_q_baseline (q : ℕ)
    (hcopies : Fintype.card I=2*q) (hq : 0 < q) :
    (2*Nat.card I+1)^(Nat.card I)  ≤  (5*q)^(2*q) := by
  simp only [Nat.card_eq_fintype_card,hcopies]
  exact Nat.pow_le_pow_left (by omega) _

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord

end
