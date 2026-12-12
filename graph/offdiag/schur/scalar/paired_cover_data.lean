import graph.offdiag.schur.scalar.inactive_root_record
import graph.offdiag.schur.scalar.exceptional_rows_bound
import graph.finite.quotient.singleton_sector_counts
import graph.offdiag.schur.mixed.scalar_excess_charges
import graph.offdiag.schur.mixed.singleton_h2_receiver
import graph.offdiag.schur.normal.clean
import graph.offdiag.schur.mixed.copy_connectivity
import graph.quartic.row_cycle_splice

/-!
# Paired cover data

This module collects the following parts, each in its own section:

- `root_seed_closure`: The actual closed initial root seeds in every scalar sector. Only exceptional rows and normal ACTIVE root classes enter the charged sparse support. Normal inactive classes contain two inactive output 
- `paired_cover_data`: Literal mixed-sector paired-cover data. Every local validity field and every initial occupied component is derived from the SAME original pairing. The empty inactive circles remain in the original quo
-/

/-! ## `root_seed_closure` -/

section

/-! The actual closed initial root seeds in every scalar sector. Only
exceptional rows and normal ACTIVE root classes enter the charged sparse
support. Normal inactive classes contain two inactive output rows. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {I : Type} [Fintype I]

noncomputable def activeRootRows (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) :
    Finset (Row τ l) :=
  (Finset.univ.filter (fun b => s b=0)).image (fun b => Sum.inr ⟨b,0⟩)

noncomputable def inactiveRootRows (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) :
    Finset (Row τ l) :=
  (Finset.univ.filter (fun b => s b  ≠  0)).image (fun b => Sum.inr ⟨b,0⟩)

theorem mem_activeRootRows (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (r : Row τ l) : r∈activeRootRows τ l s  ↔  ∃b,s b=0 ∧ r=Sum.inr ⟨b,0⟩ := by
  classical
  constructor
  · intro hr
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hr
    exact ⟨b,(Finset.mem_filter.mp hb).2,he.symm⟩
  · rintro ⟨b,hb,rfl⟩
    exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,rfl⟩

theorem mem_inactiveRootRows (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (r : Row τ l) : r∈inactiveRootRows τ l s  ↔  ∃b,s b  ≠  0 ∧ r=Sum.inr ⟨b,0⟩ := by
  classical
  constructor
  · intro hr
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hr
    exact ⟨b,(Finset.mem_filter.mp hb).2,he.symm⟩
  · rintro ⟨b,hb,rfl⟩
    exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,rfl⟩

noncomputable def chargedRootSeedRows (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    Finset (Row τ l) :=
  exceptionalRows τ l s hshape P ∪
    QuotientNormalCut.normalProtectedRows (rowSetoid τ l s P) (activeRootRows τ l s)

noncomputable def completionRootSeedRows (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    Finset (Row τ l) :=
  chargedRootSeedRows τ l s hshape P ∪ inactiveRootRows τ l s

omit [Fintype I] in
private theorem scalar85_rootRow_injective (τ : I → FramedShape) (l : I → ℕ) :
    Function.Injective (fun b : I => (Sum.inr ⟨b,0⟩ : Row τ l)) := by
  intro b c h
  have hh := Sum.inr.inj h
  exact congrArg (fun z : VerticalRootPairGramWick.WalkRows l => z.1) hh

private theorem scalar85_row_card (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (r : Row τ l) :
    rowFiberCard τ l s P r=
      (quotientPhysicalSupport (rowSetoid τ l s P) (Quotient.mk _ r)).card := by
  simp only [rowFiberCard,quotientPhysicalSupport,Nat.card_eq_fintype_card,Fintype.card_subtype]

/-- A normal inactive root's WHOLE generated row class consists of
inactive original output rows. The receiver need not be supplied. -/
theorem inactiveRoot_class_is_inactive (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (b : I) (hb : s b  ≠  0)
    (hr : (Sum.inr ⟨b,0⟩ : Row τ l)∉exceptionalRows τ l s hshape P)
    (r : Row τ l)
    (hrel : Quotient.mk (rowSetoid τ l s P) r=Quotient.mk _ (Sum.inr ⟨b,0⟩)) :
    ∃c,s c  ≠  0 ∧ r=Sum.inr ⟨c,0⟩ := by
  classical
  obtain ⟨c,hc,hcb,π,hπ⟩ := inactive_output_record_covered τ l s hshape P b hb hr
  let K := rowSetoid τ l s P
  let rb : Row τ l := Sum.inr ⟨b,0⟩
  let rc : Row τ l := Sum.inr ⟨c,0⟩
  let z := mixedOutputNeighborSlot τ l s b 0
  have hz : factorRow τ l z.1=rb := outputNeighborFactor_row τ l b 0
  have hp : factorRow τ l (P.val z).1=rc :=
    (congrArg (fun w : Slot τ l s => factorRow τ l w.1) (hπ 0)).trans
      (outputNeighborFactor_row τ l c (π 0))
  have hrc : Quotient.mk K rc=Quotient.mk K rb :=
    (congrArg (Quotient.mk K) hp).symm.trans
      ((Quotient.sound (rowSetoid_mate τ l s P z)).trans (congrArg (Quotient.mk K) hz))
  let V := {a : Row τ l //Quotient.mk K a=Quotient.mk K rb}
  let v0 : V := ⟨rb,rfl⟩
  let v1 : V := ⟨rc,hrc⟩
  let vr : V := ⟨r,hrel⟩
  have hn : v1  ≠  v0 := by
    intro h
    exact hcb (scalar85_rootRow_injective τ l (congrArg Subtype.val h))
  have hcard : Nat.card V=2 := outside_exceptional_row_two τ l s hshape P rb hr
  obtain ⟨w,hw,hu⟩ := (Nat.card_eq_two_iff' v0).mp hcard
  by_cases he : vr=v0
  · exact ⟨b,hb,congrArg Subtype.val he⟩
  · have he' : vr=v1 := (hu vr he).trans (hu v1 hn).symm
    exact ⟨c,hc,congrArg Subtype.val he'⟩

theorem exceptionalRows_subset_chargedRootSeedRows (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    exceptionalRows τ l s hshape P ⊆ chargedRootSeedRows τ l s hshape P := by
  intro r hr
  exact Finset.mem_union_left _ hr

theorem chargedRootSeedRows_same_class (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (r t : Row τ l) (h : Quotient.mk (rowSetoid τ l s P) r=Quotient.mk _ t) :
    r∈chargedRootSeedRows τ l s hshape P  ↔  t∈chargedRootSeedRows τ l s hshape P := by
  classical
  have hN : r∈QuotientNormalCut.normalProtectedRows (rowSetoid τ l s P) (activeRootRows τ l s)  ↔ 
      t∈QuotientNormalCut.normalProtectedRows (rowSetoid τ l s P) (activeRootRows τ l s) := by
    simp only [QuotientNormalCut.normalProtectedRows,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [h]
  simp only [chargedRootSeedRows,Finset.mem_union]
  exact or_congr (exceptionalRows_same_class τ l s hshape P r t h) hN

theorem activeRoot_mem_chargedRootSeedRows (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (b : I) (hb : s b=0) :
    (Sum.inr ⟨b,0⟩ : Row τ l)∈chargedRootSeedRows τ l s hshape P := by
  classical
  by_cases he : (Sum.inr ⟨b,0⟩ : Row τ l)∈exceptionalRows τ l s hshape P
  · exact exceptionalRows_subset_chargedRootSeedRows τ l s hshape P he
  · apply Finset.mem_union_right
    apply (QuotientNormalCut.mem_normalProtectedRows _ _ _).mpr
    refine ⟨?_,Sum.inr ⟨b,0⟩,(mem_activeRootRows τ l s _).mpr ⟨b,hb,rfl⟩,?_⟩
    · exact (scalar85_row_card τ l s P _).symm.trans
        (outside_exceptional_row_two τ l s hshape P _ he)
    · exact (rowSetoid τ l s P).refl _

/-- The sparse support does not acquire normal inactive root classes. -/
theorem inactiveRoot_mem_chargedRootSeedRows_iff (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (b : I) (hb : s b  ≠  0) :
    (Sum.inr ⟨b,0⟩ : Row τ l)∈chargedRootSeedRows τ l s hshape P  ↔ 
      (Sum.inr ⟨b,0⟩ : Row τ l)∈exceptionalRows τ l s hshape P := by
  classical
  constructor
  · intro hC
    by_contra hE
    rcases Finset.mem_union.mp hC with hE'|hN
    · exact hE hE'
    · obtain ⟨_,r,hr,hrel⟩ := (QuotientNormalCut.mem_normalProtectedRows _ _ _).mp hN
      obtain ⟨c,hc,hrc⟩ := (mem_activeRootRows τ l s r).mp hr
      obtain ⟨a,ha,hra⟩ := inactiveRoot_class_is_inactive τ l s hshape P b hb hE r
        (Quotient.sound ((rowSetoid τ l s P).symm hrel))
      have hca : c=a := scalar85_rootRow_injective τ l (hrc.symm.trans hra)
      exact ha (hca ▸ hc)
  · intro he
    exact exceptionalRows_subset_chargedRootSeedRows τ l s hshape P he

theorem outputRoot_mem_completionRootSeedRows (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (b : I) : (Sum.inr ⟨b,0⟩ : Row τ l)∈completionRootSeedRows τ l s hshape P := by
  classical
  by_cases hb : s b=0
  · exact Finset.mem_union_left _ (activeRoot_mem_chargedRootSeedRows τ l s hshape P b hb)
  · exact Finset.mem_union_right _ ((mem_inactiveRootRows τ l s _).mpr ⟨b,hb,rfl⟩)

private theorem scalar85_completion_forward (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (r t : Row τ l) (h : Quotient.mk (rowSetoid τ l s P) r=Quotient.mk _ t)
    (hr : r∈completionRootSeedRows τ l s hshape P) :
    t∈completionRootSeedRows τ l s hshape P := by
  classical
  by_cases hC : r∈chargedRootSeedRows τ l s hshape P
  · exact Finset.mem_union_left _ ((chargedRootSeedRows_same_class τ l s hshape P r t h).mp hC)
  · have hI : r∈inactiveRootRows τ l s := (Finset.mem_union.mp hr).resolve_left hC
    obtain ⟨b,hb,hrb⟩ := (mem_inactiveRootRows τ l s r).mp hI
    have hE : (Sum.inr ⟨b,0⟩ : Row τ l)∉exceptionalRows τ l s hshape P := by
      intro he
      exact hC (hrb.symm ▸ exceptionalRows_subset_chargedRootSeedRows τ l s hshape P he)
    have hrel : Quotient.mk (rowSetoid τ l s P) t=Quotient.mk _ (Sum.inr ⟨b,0⟩) :=
      h.symm.trans (congrArg (Quotient.mk (rowSetoid τ l s P)) hrb)
    obtain ⟨c,hc,htc⟩ := inactiveRoot_class_is_inactive τ l s hshape P b hb hE t hrel
    exact Finset.mem_union_right _ ((mem_inactiveRootRows τ l s t).mpr ⟨c,hc,htc⟩)

theorem completionRootSeedRows_same_class (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (r t : Row τ l) (h : Quotient.mk (rowSetoid τ l s P) r=Quotient.mk _ t) :
    r∈completionRootSeedRows τ l s hshape P  ↔  t∈completionRootSeedRows τ l s hshape P :=
  ⟨scalar85_completion_forward τ l s hshape P r t h,
    scalar85_completion_forward τ l s hshape P t r h.symm⟩

theorem completionRootSeedRows_mateClosed (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (z : Slot τ l s) (hz : factorRow τ l z.1∈completionRootSeedRows τ l s hshape P) :
    factorRow τ l (P.val z).1∈completionRootSeedRows τ l s hshape P :=
  (completionRootSeedRows_same_class τ l s hshape P _ _
    (Quotient.sound (rowSetoid_mate τ l s P z)).symm).mp hz

theorem outside_completionRootSeedRows_not_inactive (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (r : Row τ l) (hr : r∉completionRootSeedRows τ l s hshape P) :
    ∀b,s b  ≠  0 → r  ≠  Sum.inr ⟨b,0⟩ := by
  intro b _ he
  exact hr (he.symm ▸ outputRoot_mem_completionRootSeedRows τ l s hshape P b)

theorem chargedRootSeedRows_card_le (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    (chargedRootSeedRows τ l s hshape P).card  ≤ 
      (exceptionalRows τ l s hshape P).card+2*Nat.card {b : I //s b=0} := by
  classical
  have hA : (activeRootRows τ l s).card  ≤  Nat.card {b : I //s b=0} := by
    calc
      _  ≤  (Finset.univ.filter (fun b : I => s b=0)).card := Finset.card_image_le
      _ = _ := by simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
  calc
    _  ≤  (exceptionalRows τ l s hshape P).card+
        (QuotientNormalCut.normalProtectedRows (rowSetoid τ l s P) (activeRootRows τ l s)).card :=
      Finset.card_union_le _ _
    _  ≤  (exceptionalRows τ l s hshape P).card+2*(activeRootRows τ l s).card :=
      Nat.add_le_add_left (QuotientNormalCut.normalProtectedRows_card_le _ _) _
    _  ≤  _ := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hA) _

/-- Only the SAME proper-label/reduced scalar excess pays the charged
support. The inactive root seeds themselves are never charged as faults. -/
theorem chargedRootSeedRows_card_le_scalar_excess_toNat {d m : ℕ}
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (X : GeneratedLabels τ l s P d m)
    (hNL : Stationary.ActualNoLeadingOn τ l s Finset.univ P)
    (hR : Stationary.ActualNoLaterSingletonOn τ l s Finset.univ P)
    (q : ℕ) (hcopies : Fintype.card I=2*q) :
    (chargedRootSeedRows τ l s hshape P).card  ≤ 
      1116*(mixedRawDimensionDeficit τ l s P+(q : ℤ)).toNat := by
  let Z := X.toNumeric
  have hE := exceptionalRows_card_le_scalar_excess τ l s hshape P X hNL hR q hcopies
  have hC := chargedRootSeedRows_card_le τ l s hshape P
  have hCn : ((chargedRootSeedRows τ l s hshape P).card : ℤ)  ≤ 
      ((exceptionalRows τ l s hshape P).card : ℤ)+2*(Nat.card {b : I //s b=0} : ℤ) := by
    exact_mod_cast hC
  have hslots := mixedLargePairSlots_and_activeCopies_charge τ l Z.sourceRows Z.sourceCircles
    Z.walkRows Z.gramCircles (fun b => (s b,Z.rootCircle b)) Z.pairing hshape Z.gram_distinct q hcopies
  change ((largePairSlots (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape)).card : ℤ)+
    10*(Nat.card {b : I //s b=0} : ℤ)  ≤  60*(mixedRawDimensionDeficit τ l s P+(q : ℤ)) at hslots
  have hL : 0  ≤  ((largePairSlots (rawSlotMatching τ l s P)
      (mixedAngularMatching τ l s hshape)).card : ℤ) := by positivity
  have ha : 0  ≤  (Nat.card {b : I //s b=0} : ℤ) := by positivity
  have hn : 0  ≤  mixedRawDimensionDeficit τ l s P+(q : ℤ) := by linarith
  have hh : ((chargedRootSeedRows τ l s hshape P).card : ℤ)  ≤ 
      1116*(mixedRawDimensionDeficit τ l s P+(q : ℤ)) := by linarith
  have hv : ((mixedRawDimensionDeficit τ l s P+(q : ℤ)).toNat : ℤ)=
      mixedRawDimensionDeficit τ l s P+(q : ℤ) := Int.toNat_of_nonneg hn
  rw [←hv] at hh
  exact_mod_cast hh

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord

end

/-! ## `paired_cover_data` -/

section

/-! Literal mixed-sector paired-cover data. Every local validity field
and every initial occupied component is derived from the SAME original
pairing. The empty inactive circles remain in the original quotient. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber FiniteIncidence
variable {I : Type} [Fintype I]

theorem outside_completionRootSeedRows_outside_exceptional
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (r : Row τ l) (hr : r∉completionRootSeedRows τ l s hshape P) :
    r∉exceptionalRows τ l s hshape P := by
  intro he
  exact hr (Finset.mem_union_left _
    (exceptionalRows_subset_chargedRootSeedRows τ l s hshape P he))

noncomputable def scalarPairedCoverData (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    QuarticPairedCoverData (Slot τ l s) (Row τ l) where
  row z := factorRow τ l z.1
  circle := mixedPhysicalCircleMatching τ l s hshape
  angle := mixedAngularMatching τ l s hshape
  badRows := completionRootSeedRows τ l s hshape P
  rowChart r hr := mixedQuarticRowSlotsEquiv τ l s hshape r
    (outside_completionRootSeedRows_not_inactive τ l s hshape P r hr)
  angle_chart r hr u := mixedQuarticRowSlotsEquiv_flip τ l s hshape r
    (outside_completionRootSeedRows_not_inactive τ l s hshape P r hr) u
  knownBadMate z := P.val z.val

/-- The actual proper numerical witness supplies the angular law. No
Valid, coverage or reader hypothesis is accepted from a caller. -/
theorem scalarPairedCoverData_actual_valid {d m : ℕ}
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (X : GeneratedLabels τ l s P d m) :
    (scalarPairedCoverData τ l s hshape P).Valid (rawSlotMatching τ l s P) := by
  let D := scalarPairedCoverData τ l s hshape P
  have hPT := GeneratedLabels.mixedAngular_no_common τ l s P X hshape
  refine ⟨fun _ _ => rfl,?_,?_,?_,?_,?_⟩
  · intro r hr u
    exact outside_exceptional_whole_row τ l s hshape P r
      (outside_completionRootSeedRows_outside_exceptional τ l s hshape P r hr)
      (D.rowChart r hr u).val (D.rowChart r hr (0,0)).val
      (D.rowChart r hr u).property (D.rowChart r hr (0,0)).property
  · intro r hr
    let z := (D.rowChart r hr (0,0)).val
    have hz : factorRow τ l z.1=r := (D.rowChart r hr (0,0)).property
    have he : Quotient.mk (rowSetoid τ l s P) (factorRow τ l (P.val z).1)=
        Quotient.mk _ r :=
      (Quotient.sound (rowSetoid_mate τ l s P z)).trans
        (congrArg (Quotient.mk (rowSetoid τ l s P)) hz)
    intro hb
    exact hr ((completionRootSeedRows_same_class τ l s hshape P _ r he).mp hb)
  · intro r hr
    exact outside_exceptional_no_return τ l s hshape P r
      (outside_completionRootSeedRows_outside_exceptional τ l s hshape P r hr)
      (D.rowChart r hr (0,0)).val (D.rowChart r hr (0,0)).property
  · intro z hz
    exact pairMatchings_commute_of_not_mem_largePairSlots (rawSlotMatching τ l s P)
      (mixedAngularMatching τ l s hshape) hPT z
      (outside_exceptional_not_large τ l s hshape P _
        (outside_completionRootSeedRows_outside_exceptional τ l s hshape P _ hz) z rfl)
  · intro z hz
    exact mixedGeneratedNormalCircle_matching_commute τ l s hshape P z
      (outside_exceptional_circle_two τ l s hshape P _
        (outside_completionRootSeedRows_outside_exceptional τ l s hshape P _ hz) z rfl)

private theorem scalarCoverRow_has_slot (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (r : Row τ l) :
    ∃z : Slot τ l s,factorRow τ l z.1=r := by
  classical
  by_cases h : ∃b,s b  ≠  0 ∧ r=(Sum.inr ⟨b,0⟩ : Row τ l)
  · obtain ⟨b,hb,rfl⟩ := h
    exact ⟨(inactiveOutputSlotsEquiv τ l s b hb 0).val,
      (inactiveOutputSlotsEquiv τ l s b hb 0).property⟩
  · have hr : ∀b,s b  ≠  0 → r  ≠  Sum.inr ⟨b,0⟩ := by
      intro b hb he
      exact h ⟨b,hb,he⟩
    exact ⟨(mixedQuarticRowSlotsEquiv τ l s hshape r hr (0,0)).val,
      (mixedQuarticRowSlotsEquiv τ l s hshape r hr (0,0)).property⟩

/-- Every actual occupied row/circle component reaches an original root
already contained in the computed initial seed set. -/
theorem scalarPairedCover_initial_components_all (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    visitedRowCircleComponents (mixedPhysicalCircleMatching τ l s hshape)
      (fun z : Slot τ l s => factorRow τ l z.1)
      (completionRootSeedRows τ l s hshape P)=Finset.univ := by
  classical
  let Q := mixedPhysicalCircleMatching τ l s hshape
  let f : Slot τ l s → Row τ l := fun z => factorRow τ l z.1
  let r := imageSetoid Q f
  let K := Setoid.ker (fun z : Slot τ l s => Quotient.mk r (f z))
  have hR : Setoid.ker f  ≤  K := by
    intro z w h
    exact congrArg (Quotient.mk r) h
  have hC : Setoid.ker (fun z : Slot τ l s => factorCircle τ l z.1)  ≤  K := by
    intro z w h
    have hq : (matchingSetoid Q).r z w := by
      change (matchingSetoid (mixedPhysicalCircleMatching τ l s hshape)).r z w
      rw [mixedPhysicalCircleMatching_setoid_eq]
      exact h
    rcases hq with h|h
    · exact congrArg (fun z => Quotient.mk r (f z)) h
    · exact (congrArg (fun z => Quotient.mk r (f z)) h).trans
        (Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge w)))
  apply Finset.eq_univ_of_forall
  intro C
  obtain ⟨a,rfl⟩ := Quotient.exists_rep C
  obtain ⟨z,hz⟩ := scalarCoverRow_has_slot τ l s hshape a
  let b := factorCopy τ l z.1
  have hanchor := mixedOriginalSlot_class_eq_anchor τ l s hshape K hR hC z
  have hlast : Quotient.mk K (copyBoundaryAnchor τ l s b)=
      Quotient.mk K (mixedWalkRowAnchor τ l s b (Fin.last (l b))) :=
    Quotient.sound (hR ((copyBoundaryAnchor_row τ l s b).trans
      (mixedWalkRowAnchor_row τ l s b (Fin.last (l b))).symm))
  have hzero := mixedWalkRowAnchor_class_eq_zero τ l s hshape K hR hC b (Fin.last (l b))
  have he : Quotient.mk r (f z)=Quotient.mk r (f (mixedWalkRowAnchor τ l s b 0)) :=
    Quotient.exact (hanchor.trans (hlast.trans hzero))
  have heRows : Quotient.mk r a=Quotient.mk r (Sum.inr ⟨b,0⟩) :=
    (congrArg (Quotient.mk r) hz).symm.trans
      (he.trans (congrArg (Quotient.mk r) (mixedWalkRowAnchor_row τ l s b 0)))
  exact Finset.mem_image.mpr ⟨Sum.inr ⟨b,0⟩,
    outputRoot_mem_completionRootSeedRows τ l s hshape P b,heRows.symm⟩

theorem scalarPairedCover_initial_components_card (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    (visitedRowCircleComponents (scalarPairedCoverData τ l s hshape P).circle
      (scalarPairedCoverData τ l s hshape P).row
      (scalarPairedCoverData τ l s hshape P).badRows).card=
        Nat.card (Quotient (imageSetoid (scalarPairedCoverData τ l s hshape P).circle
          (scalarPairedCoverData τ l s hshape P).row)) := by
  have h := scalarPairedCover_initial_components_all τ l s hshape P
  change visitedRowCircleComponents (scalarPairedCoverData τ l s hshape P).circle
    (scalarPairedCoverData τ l s hshape P).row
    (scalarPairedCoverData τ l s hshape P).badRows=Finset.univ at h
  rw [h,Finset.card_univ,Nat.card_eq_fintype_card]

/-- Exact profile-dependent completion factor, before physical funding. -/
theorem scalarPairedCover_completions_card_le (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    Nat.card (scalarPairedCoverData τ l s hshape P).Pairing  ≤ 
      2^((Fintype.card (Row τ l)-(completionRootSeedRows τ l s hshape P).card)/2) :=
  (scalarPairedCoverData τ l s hshape P).pairing_card_le_of_initial_components
    (scalarPairedCover_initial_components_card τ l s hshape P)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord

end
