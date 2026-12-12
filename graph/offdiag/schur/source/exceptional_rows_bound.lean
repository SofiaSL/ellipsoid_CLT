import graph.offdiag.schur.source.compressed_bad_record_range
import graph.offdiag.schur.normal.row_return_charge
import graph.offdiag.schur.multi_walk_clean_chart
import graph.finite.quotient.singleton_sector_counts

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceRecord
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I] {d m : ℕ}

noncomputable local instance exceptional79QuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

private theorem exceptional79_fiber_card {A : Type*} [Fintype A]
    (r : Setoid A) (q : Quotient r) :
    Nat.card {a : A //Quotient.mk r a=q}=(quotientPhysicalSupport r q).card := by
  simp only [quotientPhysicalSupport,Nat.card_eq_fintype_card,Fintype.card_subtype]

private theorem exceptional79_row_card (τ : I  →  FramedShape) (l : I  →  ℕ)
    (P : RawPairing τ l (fun _ => 0)) (a : Row τ l) :
    generatedRowFiberCard τ l P a=
      (quotientPhysicalSupport (rowSetoid τ l (fun _ => 0) P)
        (Quotient.mk _ a)).card := exceptional79_fiber_card _ _

private theorem exceptional79_same_fiber_card {A : Type*} (K L : Setoid A)
    (h : K=L) (r : A) :
    Nat.card {a : A //Quotient.mk K a=Quotient.mk K r} =
      Nat.card {a : A //Quotient.mk L a=Quotient.mk L r} := by
  cases h
  rfl

private theorem exceptional79_circle_card (τ : I  →  FramedShape) (l : I  →  ℕ)
    (P : RawPairing τ l (fun _ => 0)) (a : Circle τ l) :
    generatedCircleFiberCard τ l P a=
      (quotientPhysicalSupport (circleSetoid τ l (fun _ => 0) P)
        (Quotient.mk _ a)).card := exceptional79_fiber_card _ _

private theorem exceptional79_row_min (τ : I  →  FramedShape) (l : I  →  ℕ)
    (P : RawPairing τ l (fun _ => 0)) (hrows : NoSingletonPhysicalRows τ l (fun _ => 0) P)
    (r : Row τ l) :
    2 ≤ (quotientPhysicalSupport (rowSetoid τ l (fun _ => 0) P) (Quotient.mk _ r)).card := by
  let K := rowSetoid τ l (fun _ => 0) P
  obtain ⟨a,hne,ha⟩ := hrows r
  have hr : r∈quotientPhysicalSupport K (Quotient.mk K r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have ha' : a∈quotientPhysicalSupport K (Quotient.mk K r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound ha⟩
  have hs : ({a,r} : Finset (Row τ l))⊆quotientPhysicalSupport K (Quotient.mk K r) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ha'
    · exact (Finset.mem_singleton.mp hx) ▸ hr
  have hnot : a ∉ ({r} : Finset (Row τ l)) := by
    simpa only [Finset.mem_singleton] using hne
  have hc : ({a,r} : Finset (Row τ l)).card=2 := by
    rw [Finset.card_insert_of_notMem hnot,Finset.card_singleton]
  exact hc.symm.trans_le (Finset.card_le_card hs)

noncomputable def exceptionalReturnRows (τ : I  →  FramedShape) (l : I  →  ℕ)
    (P : RawPairing τ l (fun _ => 0)) : Finset (Row τ l) :=
  Finset.univ.filter (fun r => Quotient.mk
    (imageSetoid (rawSlotMatching τ l (fun _ => 0) P) (fun z : OriginalSlot τ l => factorRow τ l z.1)) r
      ∈schurNormalRowReturnClasses τ l P)

private theorem exceptionalReturnRows_card_le (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _ => 0)) :
    (exceptionalReturnRows τ l P).card ≤ 2*(schurNormalRowReturnClasses τ l P).card := by
  let K := imageSetoid (rawSlotMatching τ l (fun _ => 0) P)
    (fun z : OriginalSlot τ l => factorRow τ l z.1)
  let Q := schurNormalRowReturnClasses τ l P
  have he : exceptionalReturnRows τ l P=Finset.univ.filter (fun r : Row τ l =>
      Quotient.mk K r∈Q ∧ (quotientPhysicalSupport K (Quotient.mk K r)).card=2) := by
    ext r
    simp only [exceptionalReturnRows,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro hr
      refine ⟨hr,?_⟩
      have hc := ((mem_schurNormalRowReturnClasses_iff τ l hshape P (Quotient.mk K r)).mp hr).1
      exact (exceptional79_fiber_card K _).symm.trans hc
    · exact And.left
  rw [he]
  exact QuotientNormalCut.normal_rows_in_classes_card_le K Q

noncomputable def exceptionalLargeSlotRows (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _ => 0)) : Finset (Row τ l) :=
  QuotientNormalCut.normalProtectedRows (rowSetoid τ l (fun _ => 0) P)
    ((largePairSlots (rawSlotMatching τ l (fun _ => 0) P) (sourceAngularMatching τ l hshape)).image
      (fun z : OriginalSlot τ l => factorRow τ l z.1))

private theorem exceptionalLargeSlotRows_card_le (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _ => 0)) :
    (exceptionalLargeSlotRows τ l hshape P).card ≤ 
      2*(largePairSlots (rawSlotMatching τ l (fun _ => 0) P) (sourceAngularMatching τ l hshape)).card := by
  exact (QuotientNormalCut.normalProtectedRows_card_le _ _).trans
    (Nat.mul_le_mul_left 2 Finset.card_image_le)

noncomputable def exceptionalCircleSlots (τ : I  →  FramedShape) (l : I  →  ℕ)
    (P : RawPairing τ l (fun _ => 0)) : Finset (OriginalSlot τ l) :=
  Finset.univ.filter (fun z => factorCircle τ l z.1∈
    QuotientNormalCut.nonregularRows (circleSetoid τ l (fun _ => 0) P))

private noncomputable def exceptionalCircleSlotEquiv (τ : I  →  FramedShape) (l : I  →  ℕ)
    (P : RawPairing τ l (fun _ => 0)) :
    {z : OriginalSlot τ l //factorCircle τ l z.1∈
      QuotientNormalCut.nonregularRows (circleSetoid τ l (fun _ => 0) P)} ≃
      Σc : {c : Circle τ l //c∈QuotientNormalCut.nonregularRows (circleSetoid τ l (fun _ => 0) P)},
        {z : OriginalSlot τ l //factorCircle τ l z.1=c.val} where
  toFun z := ⟨⟨factorCircle τ l z.val.1,z.property⟩,⟨z.val,rfl⟩⟩
  invFun z := ⟨z.2.val,by rw [z.2.property];exact z.1.property⟩
  left_inv z := rfl
  right_inv z := by
    rcases z with ⟨⟨c,hc⟩,⟨z,hz⟩⟩
    cases hz
    rfl

/-- Every bad physical C contributes EXACTLY its two original slots.
All source/boundary/output circles remain in this actual finite carrier. -/
theorem exceptionalCircleSlots_card (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _ => 0)) :
    (exceptionalCircleSlots τ l P).card=
      2*(QuotientNormalCut.nonregularRows (circleSetoid τ l (fun _ => 0) P)).card := by
  let C := {c : Circle τ l //c∈QuotientNormalCut.nonregularRows (circleSetoid τ l (fun _ => 0) P)}
  let Z := {z : OriginalSlot τ l //factorCircle τ l z.1∈
    QuotientNormalCut.nonregularRows (circleSetoid τ l (fun _ => 0) P)}
  have hZ : Nat.card Z=(exceptionalCircleSlots τ l P).card := by
    let E : Z ≃ ↥(exceptionalCircleSlots τ l P) :=
      { toFun := fun z => ⟨z.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.property⟩⟩
        invFun := fun z => ⟨z.val,(Finset.mem_filter.mp z.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr E).trans (Nat.card_eq_finsetCard _)
  calc
    _=Nat.card Z := hZ.symm
    _=∑c : C,Nat.card {z : OriginalSlot τ l //factorCircle τ l z.1=c.val} := by
      rw [Nat.card_congr (exceptionalCircleSlotEquiv τ l P),Nat.card_sigma]
    _=∑_c : C,(2 : ℕ) := Finset.sum_congr rfl
      (fun c _ => physicalCircleFiber_card_two τ l hshape c.val)
    _=_ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hC : Fintype.card C =
          (QuotientNormalCut.nonregularRows (circleSetoid τ l (fun _ => 0) P)).card :=
        Fintype.card_coe _
      rw [hC,Nat.mul_comm]
      rfl

noncomputable def exceptionalCircleRows (τ : I  →  FramedShape) (l : I  →  ℕ)
    (P : RawPairing τ l (fun _ => 0)) : Finset (Row τ l) :=
  QuotientNormalCut.normalProtectedRows (rowSetoid τ l (fun _ => 0) P)
    ((exceptionalCircleSlots τ l P).image (fun z : OriginalSlot τ l => factorRow τ l z.1))

private theorem exceptionalCircleRows_card_le (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _ => 0)) :
    (exceptionalCircleRows τ l P).card ≤ 
      4*(QuotientNormalCut.nonregularRows (circleSetoid τ l (fun _ => 0) P)).card := by
  have h := (QuotientNormalCut.normalProtectedRows_card_le
    (rowSetoid τ l (fun _ => 0) P) ((exceptionalCircleSlots τ l P).image
      (fun z : OriginalSlot τ l => factorRow τ l z.1))).trans
    (Nat.mul_le_mul_left 2 Finset.card_image_le)
  rw [exceptionalCircleSlots_card τ l hshape P] at h
  simpa only [exceptionalCircleRows,←Nat.mul_assoc] using h

private theorem exceptionalRows_failure_cover (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _ => 0))
    (hrows : NoSingletonPhysicalRows τ l (fun _ => 0) P) :
    nonrootExceptionalRows τ l hshape P ⊆
      (QuotientNormalCut.largeRows (rowSetoid τ l (fun _ => 0) P) ∪ exceptionalReturnRows τ l P) ∪
        (exceptionalLargeSlotRows τ l hshape P ∪ exceptionalCircleRows τ l P) := by
  let K := rowSetoid τ l (fun _ => 0) P
  intro r hr
  by_cases hR : generatedRowFiberCard τ l P r=2
  · obtain ⟨_,a,ha,hAt⟩ := Finset.mem_filter.mp hr
    have hcarda : generatedRowFiberCard τ l P a=2 := by
      have hh : generatedRowFiberCard τ l P a=generatedRowFiberCard τ l P r := by
        unfold generatedRowFiberCard
        rw [ha]
      exact hh.trans hR
    have hnormal : (quotientPhysicalSupport K (Quotient.mk K r)).card=2 :=
      (exceptional79_row_card τ l P r).symm.trans hR
    rcases hAt with hbad|⟨z,hz,hret⟩|⟨z,hz,hlarge|hcircle⟩
    · exact False.elim (hbad hcarda)
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      apply (mem_schurNormalRowReturnClasses_iff τ l hshape P _).mpr
      refine ⟨?_,z,?_,hret.trans hz.symm⟩
      · exact (exceptional79_same_fiber_card _ _
          (rawSlotMatching_row_imageSetoid τ l (fun _ => 0) P) r).trans hR
      · apply Quotient.sound
        change (imageSetoid (rawSlotMatching τ l (fun _ => 0) P)
          (fun z : OriginalSlot τ l => factorRow τ l z.1)).r (factorRow τ l z.1) r
        rw [rawSlotMatching_row_imageSetoid]
        exact Quotient.exact ((congrArg (Quotient.mk K) hz).trans ha)
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      apply (QuotientNormalCut.mem_normalProtectedRows _ _ _).mpr
      exact ⟨hnormal,a,Finset.mem_image.mpr ⟨z,hlarge,hz⟩,Quotient.exact ha.symm⟩
    · apply Finset.mem_union_right
      apply Finset.mem_union_right
      apply (QuotientNormalCut.mem_normalProtectedRows _ _ _).mpr
      have hc : z∈exceptionalCircleSlots τ l P := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
        exact fun he => hcircle ((exceptional79_circle_card τ l P _).trans he)
      exact ⟨hnormal,a,Finset.mem_image.mpr ⟨z,hc,hz⟩,Quotient.exact ha.symm⟩
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply (QuotientNormalCut.mem_largeRows K r).mpr
    have hmin := exceptional79_row_min τ l P hrows r
    have he := exceptional79_row_card τ l P r
    change generatedRowFiberCard τ l P r =
      (quotientPhysicalSupport K (Quotient.mk K r)).card at he
    change 2 ≤ (quotientPhysicalSupport K (Quotient.mk K r)).card at hmin
    rw [←he] at hmin ⊢
    omega

/-- The actual sparse exceptional set, including its genuine row-class
saturation, is bounded before any counting of record addresses. -/
theorem nonrootExceptionalRows_card_le_resources
    (τ : I  →  FramedShape) (l : I  →  ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : OccupiedActualReducedRaw τ l d m) :
    (nonrootExceptionalRows τ l hshape P.val).card ≤ 
      3*quotientContinuationCost (rowSetoid τ l (fun _ => 0) P.val)+
        2*sourceAngularPairSlack τ l hshape P.val+
        2*(largePairSlots (rawSlotMatching τ l (fun _ => 0) P.val) (sourceAngularMatching τ l hshape)).card+
        4*(3*quotientContinuationCost (circleSetoid τ l (fun _ => 0) P.val)+
          (quotientSingletonClasses (circleSetoid τ l (fun _ => 0) P.val)).card) := by
  obtain ⟨Y⟩ := P.property.1
  let Z := Y.toNumeric
  have hrows := Stationary.GeneratedLabels.noSingletonPhysicalRows_of_rows_domain
    τ l (fun _ => 0) P.val Y hshape P.property.2.2
  have hcover := Finset.card_le_card (exceptionalRows_failure_cover τ l hshape P.val hrows)
  have hU := Finset.card_union_le
    (QuotientNormalCut.largeRows (rowSetoid τ l (fun _ => 0) P.val) ∪ exceptionalReturnRows τ l P.val)
    (exceptionalLargeSlotRows τ l hshape P.val ∪ exceptionalCircleRows τ l P.val)
  have hU0 := Finset.card_union_le
    (QuotientNormalCut.largeRows (rowSetoid τ l (fun _ => 0) P.val)) (exceptionalReturnRows τ l P.val)
  have hU1 := Finset.card_union_le
    (exceptionalLargeSlotRows τ l hshape P.val) (exceptionalCircleRows τ l P.val)
  have hR := QuotientNormalCut.largeRows_card_le (rowSetoid τ l (fun _ => 0) P.val)
  have hret := (exceptionalReturnRows_card_le τ l hshape P.val).trans
    (Nat.mul_le_mul_left 2 (schurNormalRowReturnClasses_card_le_pair_slack
      τ l Z.sourceRows Z.sourceCircles Z.walkRows Z.gramCircles Z.rootCircle Z.pairing hshape Z.gram_distinct))
  change (exceptionalReturnRows τ l P.val).card ≤
    2*sourceAngularPairSlack τ l hshape P.val at hret
  have hL := exceptionalLargeSlotRows_card_le τ l hshape P.val
  have hC := (exceptionalCircleRows_card_le τ l hshape P.val).trans
    (Nat.mul_le_mul_left 4 (QuotientNormalCut.nonregularRows_card_le
      (circleSetoid τ l (fun _ => 0) P.val)))
  omega

noncomputable def recordSurplus (τ : I  →  FramedShape) (l : I  →  ℕ)
    (P : RawPairing τ l (fun _ => 0)) (q : ℕ) : ℕ :=
  (generatedComponentDeficit τ l (fun _ => 0) P-(q : ℤ)-1).toNat

theorem recordSurplus_spec (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : OccupiedActualReducedRaw τ l d m)
    (q : ℕ) (hcopies : Fintype.card I=2*q)
    (hP : ¬HasSingleRootConstraintComponent τ l (fun _ => 0) P.val) :
    (recordSurplus τ l P.val q : ℤ)=generatedComponentDeficit τ l (fun _ => 0) P.val-(q : ℤ)-1 := by
  obtain ⟨Y⟩ := P.property.1
  let Z := Y.toNumeric
  have h := schurSource_surviving_component_gap_add_pair_slack τ l Z.sourceRows Z.sourceCircles
    Z.walkRows Z.gramCircles Z.rootCircle Z.pairing hshape Z.gram_distinct q hcopies hP
  change (q : ℤ)+1+(sourceAngularPairSlack τ l hshape P.val : ℤ) ≤ 
    generatedComponentDeficit τ l (fun _ => 0) P.val at h
  have hn : 0 ≤ generatedComponentDeficit τ l (fun _ => 0) P.val-(q : ℤ)-1 := by omega
  exact Int.toNat_of_nonneg hn

/-- OWN actual component surplus pays every nonroot-exceptional row.
No auxiliary cutoff, source length, history, or range bound is assumed. -/
theorem nonrootExceptionalRows_card_le_surplus
    (τ : I  →  FramedShape) (l : I  →  ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : OccupiedActualReducedRaw τ l d m) (q : ℕ) (hcopies : Fintype.card I=2*q)
    (hP : ¬HasSingleRootConstraintComponent τ l (fun _ => 0) P.val) :
    (nonrootExceptionalRows τ l hshape P.val).card ≤ 386*recordSurplus τ l P.val q := by
  obtain ⟨Y⟩ := P.property.1
  let Z := Y.toNumeric
  have hE := nonrootExceptionalRows_card_le_resources τ l hshape P
  have hloop := Stationary.GeneratedLabels.no_gramInternalLoop_of_noLeading
    τ l (fun _ => 0) P.val Y P.property.2.1
  have hC := mixed_singletonCircles_card_le_largePairSlots_add_inactive
    τ l (fun _ => 0) Z.sourceRows Z.sourceCircles Z.walkRows Z.gramCircles Z.rootCircle Z.pairing
      hshape Z.gram_distinct hloop
  have hz : Nat.card {b : I //(fun _ : I => (0 : Fin 2)) b ≠ 0}=0 := by
    apply Nat.card_eq_zero.mpr
    exact Or.inl ⟨fun b => b.property rfl⟩
  rw [hz,Nat.add_zero,mixedAngularMatching_all_active] at hC
  change (quotientSingletonClasses (circleSetoid τ l (fun _ => 0) P.val)).card ≤
    (largePairSlots (rawSlotMatching τ l (fun _ => 0) P.val)
      (sourceAngularMatching τ l hshape)).card at hC
  have hL := mixedLargePairSlots_card_le_ten_slack τ l Z.sourceRows Z.sourceCircles Z.walkRows
    Z.gramCircles (fun b => (0,Z.rootCircle b)) Z.pairing hshape Z.gram_distinct
  change ((largePairSlots (rawSlotMatching τ l (fun _ => 0) P.val)
    (mixedAngularMatching τ l (fun _ => 0) hshape)).card : ℤ) ≤ 
      10*mixedPairSlackTwice τ l (fun _ => 0) hshape P.val at hL
  have htwice := sourceAngularPairSlack_eq_half_mixedTwice τ l Z.sourceRows Z.sourceCircles Z.walkRows
    Z.gramCircles Z.rootCircle Z.pairing hshape Z.gram_distinct
  change mixedPairSlackTwice τ l (fun _ => 0) hshape P.val =
    2*(sourceAngularPairSlack τ l hshape P.val : ℤ) at htwice
  rw [htwice,mixedAngularMatching_all_active] at hL
  have hcont := Stationary.GeneratedLabels.common_tracefree_reduced_continuation_le
    τ l P.val Y hshape P.property.2.1 P.property.2.2 q hcopies hP
  have ht := schurSource_surviving_component_gap_add_pair_slack τ l Z.sourceRows Z.sourceCircles
    Z.walkRows Z.gramCircles Z.rootCircle Z.pairing hshape Z.gram_distinct q hcopies hP
  change (q : ℤ)+1+(sourceAngularPairSlack τ l hshape P.val : ℤ) ≤ 
    generatedComponentDeficit τ l (fun _ => 0) P.val at ht
  have hu := recordSurplus_spec τ l hshape P q hcopies hP
  have hEn : ((nonrootExceptionalRows τ l hshape P.val).card : ℤ) ≤ 
      3*(quotientContinuationCost (rowSetoid τ l (fun _ => 0) P.val) : ℤ)+
      2*(sourceAngularPairSlack τ l hshape P.val : ℤ)+
      2*((largePairSlots (rawSlotMatching τ l (fun _ => 0) P.val)
        (sourceAngularMatching τ l hshape)).card : ℤ)+
      4*(3*(quotientContinuationCost (circleSetoid τ l (fun _ => 0) P.val) : ℤ)+
        ((quotientSingletonClasses (circleSetoid τ l (fun _ => 0) P.val)).card : ℤ)) := by exact_mod_cast hE
  have hRn : 0 ≤ (quotientContinuationCost (rowSetoid τ l (fun _ => 0) P.val) : ℤ) := by
    exact_mod_cast Nat.zero_le _
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceRecord
