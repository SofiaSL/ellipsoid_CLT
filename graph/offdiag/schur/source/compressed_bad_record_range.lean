import graph.offdiag.schur.actual.reduced_domain
import graph.offdiag.schur.paired
import graph.offdiag.schur.normal.output_root_record_compression

/-!
# Compressed bad record range

This module collects the following parts, each in its own section:

- `reduced_bad_record_fibers`
- `compressed_bad_record_range`
-/

/-! ## `reduced_bad_record_fibers` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceRecord
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
open Stationary
variable {I : Type} [Fintype I]

abbrev OriginalSlot (τ : I → FramedShape) (l : I → ℕ) :=
  GlobalSlots (sectorDegree τ l (fun _=>0))

/-- Exactly the occupied original raw domain in the all-copy residual
mass. No single-root-component exclusion is assumed or needed here. -/
def OccupiedActualReduced (τ : I → FramedShape) (l : I → ℕ) (d m : ℕ)
    (P : RawPairing τ l (fun _=>0)) : Prop :=
  Nonempty (GeneratedLabels τ l (fun _=>0) P d m) ∧
    ActualNoLeadingOn τ l (fun _=>0) Finset.univ P ∧
      ActualNoLaterSingletonOn τ l (fun _=>0) Finset.univ P

abbrev OccupiedActualReducedRaw (τ : I → FramedShape) (l : I → ℕ) (d m : ℕ) :=
  {P : RawPairing τ l (fun _=>0) //OccupiedActualReduced τ l d m P}

noncomputable local instance sourceRecordRawFintype (τ : I → FramedShape) (l : I → ℕ) :
    Fintype (RawPairing τ l (fun _=>0)) := Fintype.ofFinite _

/-- Nondependent option coordinates retain precisely the actual bad-slot
mate restriction. There is no independent mate value at a good slot. -/
abbrev ComputedBadRecord (τ : I → FramedShape) (l : I → ℕ) :=
  Finset (Row τ l) × (OriginalSlot τ l → Option (OriginalSlot τ l))

noncomputable def computedBadRecord (τ : I → FramedShape) (l : I → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0)) :
    ComputedBadRecord τ l :=
  (schurCoverBadRows τ l hshape P,fun z=>
    if factorRow τ l z.1∈schurCoverBadRows τ l hshape P then some (P.val z) else none)

theorem computedBadRecord_rows_eq (τ : I → FramedShape) (l : I → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P Q : RawPairing τ l (fun _=>0))
    (h : computedBadRecord τ l hshape P=computedBadRecord τ l hshape Q) :
    schurCoverBadRows τ l hshape P=schurCoverBadRows τ l hshape Q := congrArg Prod.fst h

theorem computedBadRecord_bad_mate_eq (τ : I → FramedShape) (l : I → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P Q : RawPairing τ l (fun _=>0))
    (h : computedBadRecord τ l hshape P=computedBadRecord τ l hshape Q)
    (z : OriginalSlot τ l) (hz : factorRow τ l z.1∈schurCoverBadRows τ l hshape Q) :
    P.val z=Q.val z := by
  have hB := computedBadRecord_rows_eq τ l hshape P Q h
  have hzP : factorRow τ l z.1∈schurCoverBadRows τ l hshape P := by rw [hB];exact hz
  have hh := congrFun (congrArg Prod.snd h) z
  change (if factorRow τ l z.1∈schurCoverBadRows τ l hshape P then some (P.val z) else none)=
    (if factorRow τ l z.1∈schurCoverBadRows τ l hshape Q then some (Q.val z) else none) at hh
  rw [ite_eq_left hzP,ite_eq_left hz] at hh
  exact Option.some.inj hh

/-- The proper numerical witness is reconstructed from the SAME original
generated labels. The strict actual-validity theorem then supplies all
local paired-cover identities. -/
theorem occupiedActualReduced_cover_valid (τ : I → FramedShape) (l : I → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ)
    (P : OccupiedActualReducedRaw τ l d m) :
    (schurPairedCoverData τ l hshape P.val).Valid (rawSlotMatching τ l (fun _=>0) P.val) := by
  obtain ⟨Y⟩ := P.property.1
  let Z := Y.toNumeric
  exact schurPairedCoverData_actual_valid τ l Z.sourceRows Z.sourceCircles Z.walkRows
    Z.gramCircles Z.rootCircle Z.pairing hshape Z.gram_distinct

/-- Only actual bad-row sets and actual bad mates are compared. The
remaining five local validity fields use the SAME fixed physical row,
circle, angle and four-port charts on both sides. -/
theorem occupiedActualReduced_cover_valid_of_record_eq
    (τ : I → FramedShape) (l : I → ℕ) (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ)
    (P Q : OccupiedActualReducedRaw τ l d m)
    (h : computedBadRecord τ l hshape P.val=computedBadRecord τ l hshape Q.val) :
    (schurPairedCoverData τ l hshape Q.val).Valid (rawSlotMatching τ l (fun _=>0) P.val) := by
  have hB := computedBadRecord_rows_eq τ l hshape P.val Q.val h
  have V := occupiedActualReduced_cover_valid τ l hshape d m P
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    change P.val.val z=Q.val.val z
    exact computedBadRecord_bad_mate_eq τ l hshape P.val Q.val h z hz
  · intro r hr u
    have hrP : r∉schurCoverBadRows τ l hshape P.val := by rw [hB];exact hr
    exact V.whole_row r hrP u
  · intro r hr
    have hrP : r∉schurCoverBadRows τ l hshape P.val := by rw [hB];exact hr
    have hh := V.target_good r hrP
    change factorRow τ l (P.val.val (angularRowSlotsEquiv τ l hshape r (0,0)).val).1∉
      schurCoverBadRows τ l hshape P.val at hh
    change factorRow τ l (P.val.val (angularRowSlotsEquiv τ l hshape r (0,0)).val).1∉
      schurCoverBadRows τ l hshape Q.val
    rw [hB] at hh
    exact hh
  · intro r hr
    have hrP : r∉schurCoverBadRows τ l hshape P.val := by rw [hB];exact hr
    exact V.target_ne r hrP
  · intro z hz
    have hzP : factorRow τ l z.1∉schurCoverBadRows τ l hshape P.val := by rw [hB];exact hz
    exact V.angle_commute z hzP
  · intro z hz
    have hzP : factorRow τ l z.1∉schurCoverBadRows τ l hshape P.val := by rw [hB];exact hz
    exact V.circle_commute z hzP

noncomputable abbrev ComputedBadRecordRange (τ : I → FramedShape) (l : I → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ) :=
  Set.range (fun P : OccupiedActualReducedRaw τ l d m=>computedBadRecord τ l hshape P.val)

abbrev ComputedBadRecordFiber (τ : I → FramedShape) (l : I → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ)
    (ρ : ComputedBadRecordRange τ l hshape d m) :=
  {P : OccupiedActualReducedRaw τ l d m //computedBadRecord τ l hshape P.val=ρ.val}

noncomputable def computedBadRecordRepresentative (τ : I → FramedShape) (l : I → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ)
    (ρ : ComputedBadRecordRange τ l hshape d m) : OccupiedActualReducedRaw τ l d m :=
  Classical.choose ρ.property

theorem computedBadRecordRepresentative_record (τ : I → FramedShape) (l : I → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ)
    (ρ : ComputedBadRecordRange τ l hshape d m) :
    computedBadRecord τ l hshape (computedBadRecordRepresentative τ l hshape d m ρ).val=ρ.val :=
  Classical.choose_spec ρ.property

/-- This map is computed for each realized record; no completion type or
reader is supplied by a caller. Original source colors are forgotten only
in the target id-matching, and the map remains injective. -/
noncomputable def computedBadRecordFiberToCompletion
    (τ : I → FramedShape) (l : I → ℕ) (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ)
    (ρ : ComputedBadRecordRange τ l hshape d m) :
    ComputedBadRecordFiber τ l hshape d m ρ → 
      (schurPairedCoverData τ l hshape
        (computedBadRecordRepresentative τ l hshape d m ρ).val).Pairing := fun P=>
  ⟨rawSlotMatching τ l (fun _=>0) P.val.val,
    occupiedActualReduced_cover_valid_of_record_eq τ l hshape d m P.val
      (computedBadRecordRepresentative τ l hshape d m ρ)
      (P.property.trans (computedBadRecordRepresentative_record τ l hshape d m ρ).symm)⟩

theorem computedBadRecordFiberToCompletion_injective
    (τ : I → FramedShape) (l : I → ℕ) (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ)
    (ρ : ComputedBadRecordRange τ l hshape d m) :
    Function.Injective (computedBadRecordFiberToCompletion τ l hshape d m ρ) := by
  intro P Q h
  apply Subtype.ext
  apply Subtype.ext
  apply Wick.Pairing.ext
  intro z
  exact congrArg (fun Z : (schurPairedCoverData τ l hshape
    (computedBadRecordRepresentative τ l hshape d m ρ).val).Pairing=>Z.val.val z) h

/-- Concrete actual fixed-record count. No numerical nonempty hypothesis
is added: it is part of the precise occupied residual domain, and empty
raw fibers are removed by the exact mass identity below. -/
theorem computedBadRecordFiber_card_le
    (τ : I → FramedShape) (l : I → ℕ) (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ)
    (ρ : ComputedBadRecordRange τ l hshape d m) :
    Nat.card (ComputedBadRecordFiber τ l hshape d m ρ)  ≤ 
      2^((Fintype.card (Row τ l)-ρ.val.1.card)/2) := by
  have hinj := Nat.card_le_card_of_injective
    (computedBadRecordFiberToCompletion τ l hshape d m ρ)
    (computedBadRecordFiberToCompletion_injective τ l hshape d m ρ)
  have hcomp := schurPairedCover_completions_card_le τ l hshape
    (computedBadRecordRepresentative τ l hshape d m ρ).val
  have hB : schurCoverBadRows τ l hshape
      (computedBadRecordRepresentative τ l hshape d m ρ).val=ρ.val.1 :=
    congrArg Prod.fst (computedBadRecordRepresentative_record τ l hshape d m ρ)
  exact hinj.trans (by simpa only [hB] using hcomp)

noncomputable local instance sourceRecordRangeFintype (τ : I → FramedShape) (l : I → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ) :
    Fintype (ComputedBadRecordRange τ l hshape d m) := Fintype.ofFinite _

/-- Complete inverse decomposition of the actual occupied residual raw
family, including every realized record once. -/
noncomputable def occupiedActualReducedRecordEquiv
    (τ : I → FramedShape) (l : I → ℕ) (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ) :
    OccupiedActualReducedRaw τ l d m ≃
      Σρ : ComputedBadRecordRange τ l hshape d m,ComputedBadRecordFiber τ l hshape d m ρ where
  toFun P := ⟨⟨computedBadRecord τ l hshape P.val,⟨P,rfl⟩⟩,⟨P,rfl⟩⟩
  invFun Z := Z.2.val
  left_inv _ := rfl
  right_inv Z := by
    rcases Z with ⟨⟨ρ,hρ⟩,⟨P,hP⟩⟩
    cases hP
    rfl

theorem occupiedActualReducedRaw_card_le_sum_records
    (τ : I → FramedShape) (l : I → ℕ) (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ) :
    Nat.card (OccupiedActualReducedRaw τ l d m)  ≤ 
      ∑ρ : ComputedBadRecordRange τ l hshape d m,
        2^((Fintype.card (Row τ l)-ρ.val.1.card)/2) := by
  rw [Nat.card_congr (occupiedActualReducedRecordEquiv τ l hshape d m),Nat.card_sigma]
  exact Finset.sum_le_sum (fun ρ _=>computedBadRecordFiber_card_le τ l hshape d m ρ)

/-- The occupied raw domain is EXACTLY sufficient for the genuine signed
actualNoLeadingRows mass; omitted branches have zero numerical mass or
zero actual selector. No abs or independent label factorization. -/
theorem actualNoLeadingRowsSignedMass_eq_occupiedReducedRaw
    (τ : I → FramedShape) (l : I → ℕ) (d m : ℕ)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    actualNoLeadingRowsSignedMass (m:=m) τ l (fun _=>0) Finset.univ kind=
      ∑P : OccupiedActualReducedRaw τ l d m,
        actualSignedRootMass (m:=m) τ l (fun _=>0) P.val kind := by
  unfold actualNoLeadingRowsSignedMass
  calc
    _=∑P : RawPairing τ l (fun _=>0),if OccupiedActualReduced τ l d m P then
        actualSignedRootMass (m:=m) τ l (fun _=>0) P kind else 0 := by
      apply Finset.sum_congr rfl
      intro P _
      by_cases hn : Nonempty (GeneratedLabels τ l (fun _=>0) P d m)
      · by_cases hNL : ActualNoLeadingOn τ l (fun _=>0) Finset.univ P
        · by_cases hR : ActualNoLaterSingletonOn τ l (fun _=>0) Finset.univ P
          · have hg : OccupiedActualReduced τ l d m P := ⟨hn,hNL,hR⟩
            simp only [actualNoLeadingIndicator,actualNoLaterSingletonIndicator,
              ite_eq_left hNL,ite_eq_left hR,ite_eq_left hg,one_mul]
          · have hg : ¬OccupiedActualReduced τ l d m P := fun h=>hR h.2.2
            simp only [actualNoLeadingIndicator,actualNoLaterSingletonIndicator,
              ite_eq_left hNL,ite_eq_right hR,ite_eq_right hg,mul_zero,zero_mul]
        · have hg : ¬OccupiedActualReduced τ l d m P := fun h=>hNL h.2.1
          simp only [actualNoLeadingIndicator,ite_eq_right hNL,ite_eq_right hg,zero_mul]
      · have hg : ¬OccupiedActualReduced τ l d m P := fun h=>hn h.1
        let : IsEmpty (GeneratedLabels τ l (fun _=>0) P d m) := not_nonempty_iff.mp hn
        have hz : actualSignedRootMass (m:=m) τ l (fun _=>0) P kind=0 := by
          unfold actualSignedRootMass
          simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_mul]
        rw [ite_eq_right hg,hz,mul_zero]
    _=_ := Stationary.sum_ite_eq_subtype_real _ _

/-- Exact complete signed source family grouped by its COMPUTED records.
The following fiber count may now be applied without replacing the family
or supplying its unknown eventual record-count estimate as a premise. -/
theorem actualNoLeadingRowsSignedMass_eq_computedBadRecordFibers
    (τ : I → FramedShape) (l : I → ℕ) (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    actualNoLeadingRowsSignedMass (m:=m) τ l (fun _=>0) Finset.univ kind=
      ∑ρ : ComputedBadRecordRange τ l hshape d m,
        ∑P : ComputedBadRecordFiber τ l hshape d m ρ,
          actualSignedRootMass (m:=m) τ l (fun _=>0) P.val.val kind := by
  rw [actualNoLeadingRowsSignedMass_eq_occupiedReducedRaw]
  have h := (occupiedActualReducedRecordEquiv τ l hshape d m).sum_comp
    (fun Z=>actualSignedRootMass (m:=m) τ l (fun _=>0) Z.2.val.val kind)
  change (∑P : OccupiedActualReducedRaw τ l d m,
      actualSignedRootMass (m:=m) τ l (fun _=>0) P.val kind)=
    ∑Z : (Σρ : ComputedBadRecordRange τ l hshape d m,ComputedBadRecordFiber τ l hshape d m ρ),
      actualSignedRootMass (m:=m) τ l (fun _=>0) Z.2.val.val kind at h
  rw [Fintype.sum_sigma] at h
  exact h

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceRecord

end

/-! ## `compressed_bad_record_range` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceRecord
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {I : Type} [Fintype I] {d m : ℕ}

/-- Delete ONLY the explicit output-root seed. Every other physical
exception in the actual paired-cover definition is retained. -/
noncomputable def NonrootExceptionalAt (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l (fun _ => 0)) (r : Row τ l) : Prop :=
  generatedRowFiberCard τ l P r ≠ 2 ∨
    (∃z : OriginalSlot τ l,factorRow τ l z.1=r ∧ factorRow τ l (P.val z).1=r) ∨
    ∃z : OriginalSlot τ l,factorRow τ l z.1=r ∧
      (z∈largePairSlots (rawSlotMatching τ l (fun _ => 0) P) (sourceAngularMatching τ l hshape) ∨
        generatedCircleFiberCard τ l P (factorCircle τ l z.1) ≠ 2)

noncomputable def nonrootExceptionalRows (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _ => 0)) :
    Finset (Row τ l) :=
  Finset.univ.filter (fun r => ∃a : Row τ l,
    Quotient.mk (rowSetoid τ l (fun _ => 0) P) a=
      Quotient.mk (rowSetoid τ l (fun _ => 0) P) r ∧ NonrootExceptionalAt τ l hshape P a)

private theorem exceptionalAt_mem (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _ => 0))
    (r : Row τ l) (h : NonrootExceptionalAt τ l hshape P r) :
    r∈nonrootExceptionalRows τ l hshape P :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,rfl,h⟩

theorem nonrootExceptionalRows_same_class (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _ => 0))
    (a b : Row τ l)
    (h : Quotient.mk (rowSetoid τ l (fun _ => 0) P) a=
      Quotient.mk (rowSetoid τ l (fun _ => 0) P) b) :
    a∈nonrootExceptionalRows τ l hshape P  ↔  b∈nonrootExceptionalRows τ l hshape P := by
  constructor
  · intro ha
    obtain ⟨_,c,hc,he⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,hc.trans h,he⟩
  · intro hb
    obtain ⟨_,c,hc,he⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,hc.trans h.symm,he⟩

/-- Literal decomposition of the SAME computed paired-cover bad set. -/
theorem mem_badRows_iff_exceptional_or_root_class (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _ => 0)) (r : Row τ l) :
    r∈schurCoverBadRows τ l hshape P  ↔ 
      r∈nonrootExceptionalRows τ l hshape P ∨
        ∃b : I,Quotient.mk (rowSetoid τ l (fun _ => 0) P) (.inr ⟨b,0⟩)=
          Quotient.mk (rowSetoid τ l (fun _ => 0) P) r := by
  constructor
  · intro hr
    obtain ⟨_,a,ha,hb⟩ := Finset.mem_filter.mp hr
    rcases hb with hR|hroot|hreturn|hslot
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,Or.inl hR⟩)
    · obtain ⟨b,rfl⟩ := hroot
      exact Or.inr ⟨b,ha⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,Or.inr (Or.inl hreturn)⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,Or.inr (Or.inr hslot)⟩)
  · rintro (hr|⟨b,hb⟩)
    · obtain ⟨_,a,ha,hb⟩ := Finset.mem_filter.mp hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,?_⟩
      rcases hb with hR|hreturn|hslot
      · exact Or.inl hR
      · exact Or.inr (Or.inr (Or.inl hreturn))
      · exact Or.inr (Or.inr (Or.inr hslot))
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr ⟨b,0⟩,hb,
        Or.inr (Or.inl ⟨b,rfl⟩)⟩

private theorem outside_exceptional_no_return (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _ => 0))
    (r : Row τ l) (hr : r∉nonrootExceptionalRows τ l hshape P)
    (z : OriginalSlot τ l) (hz : factorRow τ l z.1=r) :
    factorRow τ l (P.val z).1 ≠ r := by
  intro h
  exact hr (exceptionalAt_mem τ l hshape P r (Or.inr (Or.inl ⟨z,hz,h⟩)))

theorem output_normal_of_not_exceptional (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _ => 0))
    (b : I) (hb : (.inr ⟨b,0⟩ : Row τ l)∉nonrootExceptionalRows τ l hshape P) :
    NormalOutputRow τ l hshape P b := by
  refine ⟨?_,outside_exceptional_no_return τ l hshape P _ hb,?_⟩
  · by_contra hR
    exact hb (exceptionalAt_mem τ l hshape P _ (Or.inl hR))
  · intro hz
    exact hb (exceptionalAt_mem τ l hshape P _ (Or.inr (Or.inr
      ⟨outputRowEndpointSlot τ l b 0 0,outputRowEndpointSlot_row τ l b 0 0,Or.inl hz⟩)))

omit [Fintype I] in
/-- The normal row class consists of its root and the actual mate row of
ONE probe. No independent physical receiver address is introduced. -/
private theorem root_class_dichotomy (τ : I  →  FramedShape) (l : I  →  ℕ)
    (P : RawPairing τ l (fun _ => 0)) (r a : Row τ l)
    (hR : generatedRowFiberCard τ l P r=2) (z : OriginalSlot τ l)
    (hz : factorRow τ l z.1=r) (hn : factorRow τ l (P.val z).1 ≠ r)
    (ha : Quotient.mk (rowSetoid τ l (fun _ => 0) P) a=
      Quotient.mk (rowSetoid τ l (fun _ => 0) P) r) :
    a=r ∨ a=factorRow τ l (P.val z).1 := by
  let K := rowSetoid τ l (fun _ => 0) P
  let V := {v : Row τ l //Quotient.mk K v=Quotient.mk K r}
  let v0 : V := ⟨r,rfl⟩
  let v1 : V := ⟨factorRow τ l (P.val z).1,
    (Quotient.sound (rowSetoid_mate τ l (fun _ => 0) P z)).trans (congrArg (Quotient.mk K) hz)⟩
  let va : V := ⟨a,ha⟩
  have h1 : v1 ≠ v0 := fun h => hn (congrArg Subtype.val h)
  change Nat.card V=2 at hR
  obtain ⟨v,hv,hu⟩ := (Nat.card_eq_two_iff' v0).mp hR
  by_cases h0 : va=v0
  · exact Or.inl (congrArg Subtype.val h0)
  · exact Or.inr (congrArg Subtype.val ((hu va h0).trans (hu v1 h1).symm))

omit [Fintype I] in
private theorem mate_row_eq_root (τ : I  →  FramedShape) (l : I  →  ℕ)
    (P : RawPairing τ l (fun _ => 0)) (r a : Row τ l)
    (hR : generatedRowFiberCard τ l P r=2)
    (ha : Quotient.mk (rowSetoid τ l (fun _ => 0) P) a=
      Quotient.mk (rowSetoid τ l (fun _ => 0) P) r) (har : a ≠ r)
    (z : OriginalSlot τ l) (hz : factorRow τ l z.1=a)
    (hn : factorRow τ l (P.val z).1 ≠ a) : factorRow τ l (P.val z).1=r := by
  let K := rowSetoid τ l (fun _ => 0) P
  let V := {v : Row τ l //Quotient.mk K v=Quotient.mk K r}
  let vr : V := ⟨r,rfl⟩
  let va : V := ⟨a,ha⟩
  let vp : V := ⟨factorRow τ l (P.val z).1,
    (Quotient.sound (rowSetoid_mate τ l (fun _ => 0) P z)).trans
      ((congrArg (Quotient.mk K) hz).trans ha)⟩
  have hr : vr ≠ va := fun h => har (congrArg Subtype.val h).symm
  have hp : vp ≠ va := fun h => hn (congrArg Subtype.val h)
  change Nat.card V=2 at hR
  obtain ⟨v,hv,hu⟩ := (Nat.card_eq_two_iff' va).mp hR
  exact congrArg Subtype.val ((hu vp hp).trans (hu vr hr).symm)

omit [Fintype I] in
private theorem root_record_mate_eq (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (P Q : RawPairing τ l (fun _ => 0)) (b : I)
    (h : outputRootRecord τ l hshape P b=outputRootRecord τ l hshape Q b)
    (z : OriginalSlot τ l) (hz : factorRow τ l z.1=.inr ⟨b,0⟩) : P.val z=Q.val z := by
  let e := angularRowSlotsEquiv τ l hshape (.inr ⟨b,0⟩)
  let u := e.symm ⟨z,hz⟩
  have hu : (e u).val=z := congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
  exact (congrArg P.val hu).symm.trans ((congrFun h u).trans (congrArg Q.val hu))

/-- The sparse function carries actual mates ONLY at computed nonroot
exceptional rows, never at normal output rows or their normal receivers. -/
noncomputable def exceptionalMate (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _ => 0)) :
    OriginalSlot τ l  →  Option (OriginalSlot τ l) :=
  fun z => if factorRow τ l z.1∈nonrootExceptionalRows τ l hshape P then some (P.val z) else none

private noncomputable def normalRecordAt (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : OccupiedActualReducedRaw τ l d m)
    (b : I) (hb : (.inr ⟨b,0⟩ : Row τ l)∉nonrootExceptionalRows τ l hshape P.val) :
    RealizedNormalOutputRecord τ l hshape b d m :=
  ⟨outputRootRecord τ l hshape P.val b,⟨P.val,P.property.1,
    output_normal_of_not_exceptional τ l hshape P.val b hb,rfl⟩⟩

noncomputable def optionalNormalRootCode (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : OccupiedActualReducedRaw τ l d m) :
    I  →  Option (NormalRootRecordCode τ) := fun b =>
  if hb : (.inr ⟨b,0⟩ : Row τ l)∉nonrootExceptionalRows τ l hshape P.val then
    some (normalOutputRecordCode τ l hshape b (normalRecordAt τ l hshape P b hb)) else none

abbrev ExceptionalRootRecordCode (τ : I  →  FramedShape) (l : I  →  ℕ) :=
  Finset (Row τ l) × ((OriginalSlot τ l  →  Option (OriginalSlot τ l)) ×
    (I  →  Option (NormalRootRecordCode τ)))

noncomputable def compressedBadRecord (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : OccupiedActualReducedRaw τ l d m) :
    ExceptionalRootRecordCode τ l :=
  (nonrootExceptionalRows τ l hshape P.val,
    (exceptionalMate τ l hshape P.val,optionalNormalRootCode τ l hshape P))

private theorem compressed_root_records_eq (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P Q : OccupiedActualReducedRaw τ l d m)
    (h : compressedBadRecord τ l hshape P=compressedBadRecord τ l hshape Q) (b : I)
    (hb : (.inr ⟨b,0⟩ : Row τ l)∉nonrootExceptionalRows τ l hshape P.val) :
    outputRootRecord τ l hshape P.val b=outputRootRecord τ l hshape Q.val b := by
  have hE : nonrootExceptionalRows τ l hshape P.val=nonrootExceptionalRows τ l hshape Q.val :=
    congrArg Prod.fst h
  have hbQ : (.inr ⟨b,0⟩ : Row τ l)∉nonrootExceptionalRows τ l hshape Q.val := by rw [←hE];exact hb
  have hc := congrFun (congrArg (fun c : ExceptionalRootRecordCode τ l => c.2.2) h) b
  change optionalNormalRootCode τ l hshape P b=optionalNormalRootCode τ l hshape Q b at hc
  simp only [optionalNormalRootCode,dite_eq_left hb,dite_eq_left hbQ] at hc
  have he := Option.some.inj hc
  exact (decode_normalOutputRecordCode τ l hshape b (normalRecordAt τ l hshape P b hb)).symm.trans
    ((congrArg (decodeNormalRootRecord τ l hshape) he).trans
      (decode_normalOutputRecordCode τ l hshape b (normalRecordAt τ l hshape Q b hbQ)))

private theorem bad_rows_subset_of_compressed_eq (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P Q : OccupiedActualReducedRaw τ l d m)
    (h : compressedBadRecord τ l hshape P=compressedBadRecord τ l hshape Q) :
    schurCoverBadRows τ l hshape P.val ⊆ schurCoverBadRows τ l hshape Q.val := by
  have hE : nonrootExceptionalRows τ l hshape P.val=nonrootExceptionalRows τ l hshape Q.val :=
    congrArg Prod.fst h
  intro r hr
  apply (mem_badRows_iff_exceptional_or_root_class τ l hshape Q.val r).mpr
  rcases (mem_badRows_iff_exceptional_or_root_class τ l hshape P.val r).mp hr with he|⟨b,hb⟩
  · exact Or.inl (by rw [←hE];exact he)
  by_cases he : (.inr ⟨b,0⟩ : Row τ l)∈nonrootExceptionalRows τ l hshape P.val
  · exact Or.inl (by rw [←hE];exact
      (nonrootExceptionalRows_same_class τ l hshape P.val _ r hb).mp he)
  · have hn := output_normal_of_not_exceptional τ l hshape P.val b he
    let z := (angularRowSlotsEquiv τ l hshape (.inr ⟨b,0⟩) (0,0)).val
    have hz : factorRow τ l z.1=.inr ⟨b,0⟩ :=
      (angularRowSlotsEquiv τ l hshape (.inr ⟨b,0⟩) (0,0)).property
    have hm := root_record_mate_eq τ l hshape P.val Q.val b
      (compressed_root_records_eq τ l hshape P Q h b he) z hz
    rcases root_class_dichotomy τ l P.val _ r hn.1 z hz (hn.2.1 z hz) hb.symm with hr|hr
    · subst r
      exact Or.inr ⟨b,rfl⟩
    · refine Or.inr ⟨b,?_⟩
      rw [hr,hm]
      exact ((Quotient.sound (rowSetoid_mate τ l (fun _ => 0) Q.val z)).trans
        (congrArg (Quotient.mk (rowSetoid τ l (fun _ => 0) Q.val)) hz)).symm

/-- SAME compressed record reconstructs the actual complete bad-row set. -/
theorem compressedBadRecord_badRows_eq (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P Q : OccupiedActualReducedRaw τ l d m)
    (h : compressedBadRecord τ l hshape P=compressedBadRecord τ l hshape Q) :
    schurCoverBadRows τ l hshape P.val=schurCoverBadRows τ l hshape Q.val :=
  Finset.Subset.antisymm (bad_rows_subset_of_compressed_eq τ l hshape P Q h)
    (bad_rows_subset_of_compressed_eq τ l hshape Q P h.symm)

/-- Both normal root and normal receiver mates are recovered. The latter
are inverted images of the stored root record, never new free addresses. -/
theorem compressedBadRecord_bad_mates_eq (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P Q : OccupiedActualReducedRaw τ l d m)
    (h : compressedBadRecord τ l hshape P=compressedBadRecord τ l hshape Q)
    (z : OriginalSlot τ l) (hz : factorRow τ l z.1∈schurCoverBadRows τ l hshape P.val) :
    P.val.val z=Q.val.val z := by
  have hE : nonrootExceptionalRows τ l hshape P.val=nonrootExceptionalRows τ l hshape Q.val :=
    congrArg Prod.fst h
  by_cases he : factorRow τ l z.1∈nonrootExceptionalRows τ l hshape P.val
  · have heQ : factorRow τ l z.1∈nonrootExceptionalRows τ l hshape Q.val := by rw [←hE];exact he
    have hm := congrFun (congrArg (fun c : ExceptionalRootRecordCode τ l => c.2.1) h) z
    change exceptionalMate τ l hshape P.val z=exceptionalMate τ l hshape Q.val z at hm
    simp only [exceptionalMate,ite_eq_left he,ite_eq_left heQ] at hm
    exact Option.some.inj hm
  · rcases (mem_badRows_iff_exceptional_or_root_class τ l hshape P.val _).mp hz with hex|⟨b,hb⟩
    · exact False.elim (he hex)
    have hbE : (.inr ⟨b,0⟩ : Row τ l)∉nonrootExceptionalRows τ l hshape P.val := by
      intro hbE
      exact he ((nonrootExceptionalRows_same_class τ l hshape P.val _ _ hb).mp hbE)
    have hrecord := compressed_root_records_eq τ l hshape P Q h b hbE
    by_cases hr : factorRow τ l z.1=(.inr ⟨b,0⟩ : Row τ l)
    · exact root_record_mate_eq τ l hshape P.val Q.val b hrecord z hr
    · have hn := output_normal_of_not_exceptional τ l hshape P.val b hbE
      have hmrow := mate_row_eq_root τ l P.val (.inr ⟨b,0⟩) (factorRow τ l z.1)
        hn.1 hb.symm hr z rfl (outside_exceptional_no_return τ l hshape P.val _ he z rfl)
      have hw := root_record_mate_eq τ l hshape P.val Q.val b hrecord (P.val.val z) hmrow
      have hQ : Q.val.val (P.val.val z)=z := hw.symm.trans (P.val.property.1 z)
      exact Q.val.val.injective (hQ.trans (Q.val.property.1 z).symm)

/-- No supplied decoder: the previous actual reconstruction proves this
whole-record equality directly from the computed compressed code. -/
theorem computedBadRecord_eq_of_compressedBadRecord_eq
    (τ : I  →  FramedShape) (l : I  →  ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (P Q : OccupiedActualReducedRaw τ l d m)
    (h : compressedBadRecord τ l hshape P=compressedBadRecord τ l hshape Q) :
    computedBadRecord τ l hshape P.val=computedBadRecord τ l hshape Q.val := by
  have hB := compressedBadRecord_badRows_eq τ l hshape P Q h
  refine Prod.ext hB ?_
  funext z
  change (if factorRow τ l z.1∈schurCoverBadRows τ l hshape P.val then some (P.val.val z) else none)=
    (if factorRow τ l z.1∈schurCoverBadRows τ l hshape Q.val then some (Q.val.val z) else none)
  by_cases hz : factorRow τ l z.1∈schurCoverBadRows τ l hshape P.val
  · have hzQ : factorRow τ l z.1∈schurCoverBadRows τ l hshape Q.val := by rw [←hB];exact hz
    rw [ite_eq_left hz,ite_eq_left hzQ,compressedBadRecord_bad_mates_eq τ l hshape P Q h z hz]
  · have hzQ : factorRow τ l z.1∉schurCoverBadRows τ l hshape Q.val := by rw [←hB];exact hz
    rw [ite_eq_right hz,ite_eq_right hzQ]

noncomputable abbrev RealizedExceptionalRootCode (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ) :=
  Set.range (compressedBadRecord τ l hshape (d:=d) (m:=m))

noncomputable def computedBadRecordRangeToCompressedRange
    (τ : I  →  FramedShape) (l : I  →  ℕ) (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ)
    (ρ : ComputedBadRecordRange τ l hshape d m) : RealizedExceptionalRootCode τ l hshape d m :=
  ⟨compressedBadRecord τ l hshape (computedBadRecordRepresentative τ l hshape d m ρ),
    ⟨computedBadRecordRepresentative τ l hshape d m ρ,rfl⟩⟩

theorem computedBadRecordRangeToCompressedRange_injective
    (τ : I  →  FramedShape) (l : I  →  ℕ) (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ) :
    Function.Injective (computedBadRecordRangeToCompressedRange τ l hshape d m) := by
  intro ρ σ h
  apply Subtype.ext
  have hc := computedBadRecord_eq_of_compressedBadRecord_eq τ l hshape
    (computedBadRecordRepresentative τ l hshape d m ρ)
    (computedBadRecordRepresentative τ l hshape d m σ) (congrArg Subtype.val h)
  exact (computedBadRecordRepresentative_record τ l hshape d m ρ).symm.trans
    (hc.trans (computedBadRecordRepresentative_record τ l hshape d m σ))

theorem computedBadRecordRange_card_le_realizedCompressedRange
    (τ : I  →  FramedShape) (l : I  →  ℕ) (hshape : ∀b,ProperHorizontalShape (τ b)) (d m : ℕ) :
    Nat.card (ComputedBadRecordRange τ l hshape d m)  ≤ 
      Nat.card (RealizedExceptionalRootCode τ l hshape d m) :=
  Nat.card_le_card_of_injective _ (computedBadRecordRangeToCompressedRange_injective τ l hshape d m)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceRecord

end
