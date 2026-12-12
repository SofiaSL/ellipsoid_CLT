import graph.offdiag.schur.scalar.inactive_root_record
import graph.offdiag.schur.normal.clean
import graph.two.matching
import graph.offdiag.schur.mixed.singleton_circle
import graph.offdiag.schur.actual.reduced_domain
import graph.offdiag.schur.mixed.scalar_excess_charges
import graph.finite.quotient.singleton_sector_counts

/-!
# Exceptional rows bound

This module collects the following parts, each in its own section:

- `return_fault`
- `exceptional_rows_bound`
-/

/-! ## `return_fault` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I] {d m : ℕ}

private theorem twoSlotReturnImpossible {V Y : Type*} [Fintype V]
    (P T : Wick.Pairing (id : V  →  V)) (hPT : ∀z,P.val z  ≠  T.val z)
    (f : V  →  Y) (hT : ∀z,f (T.val z)=f z) (x : V)
    (hcard : Nat.card {z : V //f z=f x}=2) : f (P.val x)  ≠  f x := by
  intro hret
  let A := {z : V //f z=f x}
  let a0 : A := ⟨x,rfl⟩
  let aP : A := ⟨P.val x,hret⟩
  let aT : A := ⟨T.val x,hT x⟩
  have hP : aP  ≠  a0 := fun h => P.property.2 x (congrArg Subtype.val h)
  have hQ : aT  ≠  a0 := fun h => T.property.2 x (congrArg Subtype.val h)
  obtain ⟨a,ha,hu⟩ := (Nat.card_eq_two_iff' a0).mp hcard
  exact hPT x (congrArg Subtype.val ((hu aP hP).trans (hu aT hQ).symm))

/-- Only the returning row is quartic. The partner row may be quadratic. -/
private theorem quarticReturnLarge {V Y : Type*} [Fintype V] [Fintype Y]
    (P T : Wick.Pairing (id : V  →  V)) (hPT : ∀z,P.val z  ≠  T.val z)
    (f : V  →  Y) (hT : ∀z,f (T.val z)=f z) (x : V)
    (hR : Nat.card {a : Y //Quotient.mk (imageSetoid P f) a=
      Quotient.mk (imageSetoid P f) (f x)}=2)
    (hdegree : Nat.card {z : V //f z=f x}=4) (hret : f (P.val x)=f x) :
    x ∈ largePairSlots P T := by
  classical
  let C := Quotient.mk (pairSetoid P T) x
  let S : Finset V := {x,P.val x,T.val x,T.val (P.val x)}
  have hp : P.val x  ≠  x := P.property.2 x
  have ht : T.val x  ≠  x := T.property.2 x
  have hpt : P.val x  ≠  T.val x := hPT x
  have hTPx : T.val (P.val x)  ≠  x := by
    intro h
    have hh := congrArg T.val h
    rw [T.property.1] at hh
    exact hpt hh
  have hTPp : T.val (P.val x)  ≠  P.val x := T.property.2 _
  have hTPt : T.val (P.val x)  ≠  T.val x := fun h => hp (T.val.injective h)
  have hS : S.card=4 := by
    simp [S,hpt,Ne.symm hp,Ne.symm ht,
      Ne.symm hTPx,Ne.symm hTPp,Ne.symm hTPt]
  have hP (z : V) : Quotient.mk (pairSetoid P T) (P.val z)=Quotient.mk (pairSetoid P T) z :=
    Quotient.sound ((le_sup_left : matchingSetoid P  ≤  pairSetoid P T) (Or.inr rfl))
  have hA (z : V) : Quotient.mk (pairSetoid P T) (T.val z)=Quotient.mk (pairSetoid P T) z :=
    Quotient.sound ((le_sup_right : matchingSetoid T  ≤  pairSetoid P T) (Or.inr rfl))
  have hsubrow : S ⊆ Finset.univ.filter (fun z => f z=f x) := by
    intro z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hret⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT x⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hT (P.val x)).trans hret⟩
  have hrowcard : (Finset.univ.filter (fun z => f z=f x)).card=4 := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using hdegree
  have heq : S=Finset.univ.filter (fun z => f z=f x) :=
    Finset.eq_of_subset_of_card_le hsubrow (by omega)
  have hrow (z : V) (hz : f z=f x) : Quotient.mk (pairSetoid P T) z=C := by
    have hs : z ∈ S := by rw [heq];exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|rfl
    · rfl
    · exact hP x
    · exact hA x
    · exact (hA (P.val x)).trans (hP x)
  obtain ⟨z,hz,hcross⟩ := exists_row_cross_mate_of_class_card_two P f
    (Quotient.mk (imageSetoid P f) (f x)) hR x rfl
  have hPC : Quotient.mk (pairSetoid P T) (P.val z)=C := (hP z).trans (hrow z hz)
  have hnS : P.val z ∉ S := by
    intro h
    exact hcross (Finset.mem_filter.mp (hsubrow h)).2
  have hsub : insert (P.val z) S ⊆
      Finset.univ.filter (fun y => Quotient.mk (pairSetoid P T) y=C) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hPC⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrow y (Finset.mem_filter.mp (hsubrow hy)).2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnS,hS] at hc
  have hlarge : 4 < matchingPairComponentCard P T (Quotient.mk (pairSetoid P T) x) := by
    change 4 < Nat.card {y : V //Quotient.mk (pairSetoid P T) y=C}
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
    omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlarge⟩⟩

/-- A genuinely labeled mixed quadratic row cannot return internally. -/
theorem twoSlotRow_no_return (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (X : GeneratedLabels τ l s P d m) (z : Slot τ l s)
    (hcard : Nat.card (RowSlots τ l s (factorRow τ l z.1))=2) :
    factorRow τ l (P.val z).1  ≠  factorRow τ l z.1 :=
  twoSlotReturnImpossible (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape)
    (GeneratedLabels.mixedAngular_no_common τ l s P X hshape)
    (fun z => factorRow τ l z.1) (mixedAngularMatching_row τ l s hshape) z hcard

/-- A genuine quartic return in an actual R2 row class is itself a large
PT probe. No quartic assumption is made on the other row. -/
theorem quarticR2_return_mem_largePairSlots
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (X : GeneratedLabels τ l s P d m) (z : Slot τ l s)
    (hR : rowFiberCard τ l s P (factorRow τ l z.1)=2)
    (hcard : Nat.card (RowSlots τ l s (factorRow τ l z.1))=4)
    (hret : factorRow τ l (P.val z).1=factorRow τ l z.1) :
    z ∈ largePairSlots (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape) := by
  let Q := rawSlotMatching τ l s P
  let f : Slot τ l s  →  Row τ l := fun z => factorRow τ l z.1
  have hK : imageSetoid Q f=rowSetoid τ l s P := rawSlotMatching_row_imageSetoid τ l s P
  have hR' : Nat.card {a : Row τ l //Quotient.mk (imageSetoid Q f) a=
      Quotient.mk (imageSetoid Q f) (f z)}=2 := by
    have hR0 : Nat.card {a : Row τ l //Quotient.mk (rowSetoid τ l s P) a=
        Quotient.mk (rowSetoid τ l s P) (f z)}=2 := hR
    exact Eq.mp (congrArg (fun K : Setoid (Row τ l) =>
      Nat.card {a : Row τ l //Quotient.mk K a=Quotient.mk K (f z)}=2) hK).symm hR0
  exact quarticReturnLarge Q (mixedAngularMatching τ l s hshape)
    (GeneratedLabels.mixedAngular_no_common τ l s P X hshape) f
    (mixedAngularMatching_row τ l s hshape) z hR' hcard hret

/-- Every actual mixed R2 return is a large probe: the two-slot case is
impossible, while all remaining actual physical rows are quartic. -/
theorem mixedR2_return_mem_largePairSlots
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (X : GeneratedLabels τ l s P d m) (z : Slot τ l s)
    (hR : rowFiberCard τ l s P (factorRow τ l z.1)=2)
    (hret : factorRow τ l (P.val z).1=factorRow τ l z.1) :
    z ∈ largePairSlots (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape) := by
  classical
  by_cases h : ∃b : I,s b  ≠  0 ∧ factorRow τ l z.1=(.inr ⟨b,0⟩ : Row τ l)
  · obtain ⟨b,hb,hr⟩ := h
    have hc : Nat.card (RowSlots τ l s (factorRow τ l z.1))=2 := by
      rw [hr]
      exact inactiveOutputRowSlots_card τ l s b hb
    exact (twoSlotRow_no_return τ l s hshape P X z hc hret).elim
  · have hn : ∀b,s b  ≠  0  →  factorRow τ l z.1  ≠  (.inr ⟨b,0⟩ : Row τ l) := by
      intro b hb he
      exact h ⟨b,hb,he⟩
    exact quarticR2_return_mem_largePairSlots τ l s hshape P X z hR
      (mixedRowSlots_card_of_not_inactive_output τ l s hshape _ hn) hret

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord

end

/-! ## `exceptional_rows_bound` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I] {d m : ℕ}

noncomputable local instance scalar84QuotientFintype {A : Type*} [Finite A]
    (K : Setoid A) : Fintype (Quotient K) := Fintype.ofFinite _

private theorem scalar84_fiber_card {A : Type*} [Fintype A] (K : Setoid A) (a : A) :
    Nat.card {b : A //Quotient.mk K b=Quotient.mk K a}=
      (quotientPhysicalSupport K (Quotient.mk K a)).card := by
  simp only [quotientPhysicalSupport,Nat.card_eq_fintype_card,Fintype.card_subtype]

private theorem scalar84_row_card (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (P : RawPairing τ l s) (a : Row τ l) :
    rowFiberCard τ l s P a=(quotientPhysicalSupport (rowSetoid τ l s P) (Quotient.mk _ a)).card :=
  scalar84_fiber_card _ _

private theorem scalar84_circle_card (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (P : RawPairing τ l s) (a : Circle τ l) :
    circleFiberCard τ l s P a=(quotientPhysicalSupport (circleSetoid τ l s P) (Quotient.mk _ a)).card :=
  scalar84_fiber_card _ _

/-- Occupancy is an actual original-slot existential. Ghost circles are
not counted as occupied singleton circles. -/
noncomputable def occupiedSingletonCircles (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (P : RawPairing τ l s) : Finset (Circle τ l) :=
  Finset.univ.filter (fun c => circleFiberCard τ l s P c=1 ∧
    ∃z : Slot τ l s,factorCircle τ l z.1=c)

/-- An actual singleton circle decodes from its large-PT witness. No
inactive ghost term is added to this count. -/
theorem occupiedSingletonCircles_card_le_largePairSlots
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (X : GeneratedLabels τ l s P d m)
    (hloop : ∀b (e : Fin (l b)),¬GramInternalLoop τ l s P b e) :
    (occupiedSingletonCircles τ l s P).card  ≤ 
      (largePairSlots (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape)).card := by
  classical
  let Z := X.toNumeric
  let Q := ↥(occupiedSingletonCircles τ l s P)
  let L := ↥(largePairSlots (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape))
  have hcode (c : Q) : ∃z : L,factorCircle τ l z.val.1=c.val := by
    obtain ⟨hc,z,hz⟩ := (Finset.mem_filter.mp c.property).2
    have hsingle : ∀a : Circle τ l,(circleSetoid τ l s P).r a c.val  →  a=c.val :=
      (quotientPhysicalSupport_card_one_iff (circleSetoid τ l s P) c.val).mp
        ((scalar84_circle_card τ l s P c.val).symm.trans hc)
    have hocc : ∀b,s b  ≠  0  →  c.val  ≠  (.inr (.inr b) : Circle τ l) := by
      intro b hb he
      exact inactiveOutputCircle_not_mem_range τ l s b hb ⟨z,hz.trans he⟩
    obtain ⟨w,hw,hl⟩ := mixed_occupied_singleton_circle_has_largePairSlot
      τ l s Z.sourceRows Z.sourceCircles Z.walkRows Z.gramCircles Z.rootCircle Z.pairing
        hshape Z.gram_distinct hloop c.val hsingle hocc
    exact ⟨⟨w,hl⟩,hw⟩
  let enc : Q  →  L := fun c => Classical.choose (hcode c)
  have hi : Function.Injective enc := by
    intro c t h
    apply Subtype.ext
    exact (Classical.choose_spec (hcode c)).symm.trans
      ((congrArg (fun z : L => factorCircle τ l z.val.1) h).trans
        (Classical.choose_spec (hcode t)))
  have hc := Nat.card_le_card_of_injective enc hi
  simpa only [Q,L,Nat.card_eq_fintype_card,Fintype.card_coe] using hc

private theorem scalar84_circle_slot_card_le_two (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (c : Circle τ l) :
    Nat.card {z : Slot τ l s //factorCircle τ l z.1=c}  ≤  2 := by
  classical
  by_cases h : ∃z : Slot τ l s,factorCircle τ l z.1=c
  · obtain ⟨z,hz⟩ := h
    rw [←hz]
    exact (physicalCircleFiber_card_two_mixed_at_slot τ l s hshape z).le
  · have he : IsEmpty {z : Slot τ l s //factorCircle τ l z.1=c} :=
      ⟨fun z => h ⟨z.val,z.property⟩⟩
    have hc : Nat.card {z : Slot τ l s //factorCircle τ l z.1=c}=0 :=
      Nat.card_eq_zero.mpr (Or.inl he)
    omega

private noncomputable def scalar84_circleSlotsOver (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (B : Finset (Circle τ l)) : Finset (Slot τ l s) :=
  Finset.univ.filter (fun z => factorCircle τ l z.1 ∈ B)

private noncomputable def scalar84_circleSlotsOverEquiv
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2) (B : Finset (Circle τ l)) :
    {z : Slot τ l s //factorCircle τ l z.1 ∈ B} ≃
      Σc : B,{z : Slot τ l s //factorCircle τ l z.1=c.val} where
  toFun z := ⟨⟨factorCircle τ l z.val.1,z.property⟩,⟨z.val,rfl⟩⟩
  invFun z := ⟨z.2.val,by rw [z.2.property];exact z.1.property⟩
  left_inv z := rfl
  right_inv z := by
    rcases z with ⟨⟨c,hc⟩,⟨z,hz⟩⟩
    cases hz
    rfl

private theorem scalar84_circleSlotsOver_card_le
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (B : Finset (Circle τ l)) :
    (scalar84_circleSlotsOver τ l s B).card  ≤  2*B.card := by
  let Z := {z : Slot τ l s //factorCircle τ l z.1 ∈ B}
  have hZ : Nat.card Z=(scalar84_circleSlotsOver τ l s B).card := by
    let E : Z ≃ ↥(scalar84_circleSlotsOver τ l s B) := {
      toFun := fun z => ⟨z.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.property⟩⟩
      invFun := fun z => ⟨z.val,(Finset.mem_filter.mp z.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact (Nat.card_congr E).trans (Nat.card_eq_finsetCard _)
  calc
    _ = Nat.card Z := hZ.symm
    _ = ∑c : B,Nat.card {z : Slot τ l s //factorCircle τ l z.1=c.val} := by
      rw [Nat.card_congr (scalar84_circleSlotsOverEquiv τ l s B),Nat.card_sigma]
    _  ≤  ∑_c : B,(2 : ℕ) := Finset.sum_le_sum
      (fun c _ => scalar84_circle_slot_card_le_two τ l s hshape c.val)
    _ = 2*B.card := by simp [Nat.mul_comm]

/-- Actual input slots on nonregular circle classes, including all original
source and walk slots but no fabricated slots on empty ghost circles. -/
noncomputable def occupiedBadCircleSlots (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (P : RawPairing τ l s) : Finset (Slot τ l s) :=
  Finset.univ.filter (fun z => circleFiberCard τ l s P (factorCircle τ l z.1)  ≠  2)

theorem occupiedBadCircleSlots_card_le_resources
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (X : GeneratedLabels τ l s P d m)
    (hloop : ∀b (e : Fin (l b)),¬GramInternalLoop τ l s P b e) :
    (occupiedBadCircleSlots τ l s P).card  ≤ 
      6*quotientContinuationCost (circleSetoid τ l s P)+
        2*(largePairSlots (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape)).card := by
  let C := circleSetoid τ l s P
  let B := QuotientNormalCut.largeRows C
  let Q := occupiedSingletonCircles τ l s P
  have hs : occupiedBadCircleSlots τ l s P ⊆
      scalar84_circleSlotsOver τ l s B ∪ scalar84_circleSlotsOver τ l s Q := by
    intro z hz
    have hn := (Finset.mem_filter.mp hz).2
    let c := factorCircle τ l z.1
    by_cases h1 : circleFiberCard τ l s P c=1
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,z,rfl⟩⟩
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,(QuotientNormalCut.mem_largeRows C c).mpr ?_⟩
      have hp := Finset.card_pos.mpr (quotientPhysicalSupport_nonempty C (Quotient.mk C c))
      have he := scalar84_circle_card τ l s P c
      change circleFiberCard τ l s P c=
        (quotientPhysicalSupport C (Quotient.mk C c)).card at he
      change circleFiberCard τ l s P c  ≠  2 at hn
      omega
  have hB := QuotientNormalCut.largeRows_card_le C
  have hQ := occupiedSingletonCircles_card_le_largePairSlots τ l s hshape P X hloop
  have h1 := scalar84_circleSlotsOver_card_le τ l s hshape B
  have h2 := scalar84_circleSlotsOver_card_le τ l s hshape Q
  have hu := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  change Q.card  ≤  _ at hQ
  dsimp only [B,Q,C] at hB hQ h1 h2 hu
  omega

noncomputable def exceptionalLargeSlotRows (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    Finset (Row τ l) :=
  QuotientNormalCut.normalProtectedRows (rowSetoid τ l s P)
    ((largePairSlots (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape)).image
      (fun z : Slot τ l s => factorRow τ l z.1))

noncomputable def exceptionalOccupiedCircleRows (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (P : RawPairing τ l s) : Finset (Row τ l) :=
  QuotientNormalCut.normalProtectedRows (rowSetoid τ l s P)
    ((occupiedBadCircleSlots τ l s P).image (fun z : Slot τ l s => factorRow τ l z.1))

private theorem scalar84_row_min (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (P : RawPairing τ l s) (hrows : NoSingletonPhysicalRows τ l s P) (r : Row τ l) :
    2  ≤  (quotientPhysicalSupport (rowSetoid τ l s P) (Quotient.mk _ r)).card := by
  let K := rowSetoid τ l s P
  have hp := Finset.card_pos.mpr (quotientPhysicalSupport_nonempty K (Quotient.mk K r))
  have hn : (quotientPhysicalSupport K (Quotient.mk K r)).card  ≠  1 := by
    intro h
    obtain ⟨a,hne,ha⟩ := hrows r
    exact hne ((quotientPhysicalSupport_card_one_iff K r).mp h a ha)
  change 2 ≤ (quotientPhysicalSupport K (Quotient.mk K r)).card
  omega

/-- Every computed exceptional row is actually covered. The original
return witness is charged to large PT before row saturation is counted. -/
theorem exceptionalRows_failure_cover
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (X : GeneratedLabels τ l s P d m) (hrows : NoSingletonPhysicalRows τ l s P) :
    exceptionalRows τ l s hshape P ⊆
      QuotientNormalCut.largeRows (rowSetoid τ l s P) ∪
        (exceptionalLargeSlotRows τ l s hshape P ∪ exceptionalOccupiedCircleRows τ l s P) := by
  let K := rowSetoid τ l s P
  intro r hr
  by_cases hR : rowFiberCard τ l s P r=2
  · obtain ⟨_,a,ha,hAt⟩ := Finset.mem_filter.mp hr
    have hRa : rowFiberCard τ l s P a=2 := by
      have he : rowFiberCard τ l s P a=rowFiberCard τ l s P r := by
        unfold rowFiberCard
        rw [ha]
      exact he.trans hR
    have hnormal : (quotientPhysicalSupport K (Quotient.mk K r)).card=2 :=
      (scalar84_row_card τ l s P r).symm.trans hR
    have hlarge (z : Slot τ l s) (hz : factorRow τ l z.1=a)
        (hl : z ∈ largePairSlots (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape)) :
        r ∈ exceptionalLargeSlotRows τ l s hshape P := by
      apply (QuotientNormalCut.mem_normalProtectedRows K _ r).mpr
      refine ⟨hnormal,a,Finset.mem_image.mpr ⟨z,hl,hz⟩,Quotient.exact ha.symm⟩
    rcases hAt with hbad|⟨z,hz,hret⟩|⟨z,hz,hl|hc⟩
    · exact False.elim (hbad hRa)
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      apply hlarge z hz
      have hRz : rowFiberCard τ l s P (factorRow τ l z.1)=2 := by rw [hz];exact hRa
      exact mixedR2_return_mem_largePairSlots τ l s hshape P X z hRz (hret.trans hz.symm)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hlarge z hz hl))
    · apply Finset.mem_union_right
      apply Finset.mem_union_right
      apply (QuotientNormalCut.mem_normalProtectedRows K _ r).mpr
      refine ⟨hnormal,a,Finset.mem_image.mpr ⟨z,?_,hz⟩,Quotient.exact ha.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
  · apply Finset.mem_union_left
    apply (QuotientNormalCut.mem_largeRows K r).mpr
    have hm := scalar84_row_min τ l s P hrows r
    have he := scalar84_row_card τ l s P r
    change 2 ≤ (quotientPhysicalSupport K (Quotient.mk K r)).card at hm
    change rowFiberCard τ l s P r=
      (quotientPhysicalSupport K (Quotient.mk K r)).card at he
    omega

/-- Complete actual geometric charge, with empty ghost circles costing
zero input slots and return classes paid by the same large-slot support. -/
theorem exceptionalRows_card_le_resources
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (X : GeneratedLabels τ l s P d m)
    (hNL : Stationary.ActualNoLeadingOn τ l s Finset.univ P)
    (hR : Stationary.ActualNoLaterSingletonOn τ l s Finset.univ P) :
    (exceptionalRows τ l s hshape P).card  ≤ 
      3*quotientContinuationCost (rowSetoid τ l s P)+
      12*quotientContinuationCost (circleSetoid τ l s P)+
      6*(largePairSlots (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape)).card := by
  obtain ⟨hrows,hloop⟩ := Stationary.GeneratedLabels.common_reduced_domain τ l s P X hshape hNL hR
  have hs := Finset.card_le_card (exceptionalRows_failure_cover τ l s hshape P X hrows)
  have hu := Finset.card_union_le (QuotientNormalCut.largeRows (rowSetoid τ l s P))
    (exceptionalLargeSlotRows τ l s hshape P ∪ exceptionalOccupiedCircleRows τ l s P)
  have hv := Finset.card_union_le (exceptionalLargeSlotRows τ l s hshape P)
    (exceptionalOccupiedCircleRows τ l s P)
  have hlarge := QuotientNormalCut.largeRows_card_le (rowSetoid τ l s P)
  have hL : (exceptionalLargeSlotRows τ l s hshape P).card  ≤ 
      2*(largePairSlots (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape)).card :=
    (QuotientNormalCut.normalProtectedRows_card_le _ _).trans
      (Nat.mul_le_mul_left 2 Finset.card_image_le)
  have hC : (exceptionalOccupiedCircleRows τ l s P).card  ≤  2*(occupiedBadCircleSlots τ l s P).card :=
    (QuotientNormalCut.normalProtectedRows_card_le _ _).trans
      (Nat.mul_le_mul_left 2 Finset.card_image_le)
  have hslots := occupiedBadCircleSlots_card_le_resources τ l s hshape P X hloop
  omega

/-- The genuine SAME-label scalar excess pays the whole computed mask. -/
theorem exceptionalRows_card_le_scalar_excess
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (X : GeneratedLabels τ l s P d m)
    (hNL : Stationary.ActualNoLeadingOn τ l s Finset.univ P)
    (hR : Stationary.ActualNoLaterSingletonOn τ l s Finset.univ P)
    (q : ℕ) (hcopies : Fintype.card I=2*q) :
    ((exceptionalRows τ l s hshape P).card : ℤ)  ≤ 
      1104*(mixedRawDimensionDeficit τ l s P+(q : ℤ)) := by
  let Z := X.toNumeric
  have hE := exceptionalRows_card_le_resources τ l s hshape P X hNL hR
  have hEn : ((exceptionalRows τ l s hshape P).card : ℤ)  ≤ 
      3*(quotientContinuationCost (rowSetoid τ l s P) : ℤ)+
      12*(quotientContinuationCost (circleSetoid τ l s P) : ℤ)+
      6*((largePairSlots (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape)).card : ℤ) := by
    exact_mod_cast hE
  have hcont := Stationary.GeneratedLabels.common_reduced_continuation_le
    τ l s P X hshape hNL hR q hcopies
  have hslots := mixedLargePairSlots_and_activeCopies_charge τ l Z.sourceRows Z.sourceCircles
    Z.walkRows Z.gramCircles (fun b => (s b,Z.rootCircle b)) Z.pairing hshape Z.gram_distinct q hcopies
  have hk : 0  ≤  (quotientContinuationCost (rowSetoid τ l s P) : ℤ) := by positivity
  have ha : 0  ≤  (Nat.card {b : I //s b=0} : ℤ) := by positivity
  change ((largePairSlots (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape)).card : ℤ)+
    10*(Nat.card {b : I //s b=0} : ℤ)  ≤  60*(mixedRawDimensionDeficit τ l s P+(q : ℤ)) at hslots
  linarith

theorem exceptionalRows_card_le_scalar_excess_toNat
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (X : GeneratedLabels τ l s P d m)
    (hNL : Stationary.ActualNoLeadingOn τ l s Finset.univ P)
    (hR : Stationary.ActualNoLaterSingletonOn τ l s Finset.univ P)
    (q : ℕ) (hcopies : Fintype.card I=2*q) :
    (exceptionalRows τ l s hshape P).card  ≤ 
      1104*(mixedRawDimensionDeficit τ l s P+(q : ℤ)).toNat := by
  have hcont := Stationary.GeneratedLabels.common_reduced_continuation_le
    τ l s P X hshape hNL hR q hcopies
  have hk : 0  ≤  (quotientContinuationCost (rowSetoid τ l s P) : ℤ) := by positivity
  have hc : 0  ≤  (quotientContinuationCost (circleSetoid τ l s P) : ℤ) := by positivity
  have hn : 0  ≤  mixedRawDimensionDeficit τ l s P+(q : ℤ) := by linarith
  have hv : ((mixedRawDimensionDeficit τ l s P+(q : ℤ)).toNat : ℤ)=
      mixedRawDimensionDeficit τ l s P+(q : ℤ) := Int.toNat_of_nonneg hn
  have h := exceptionalRows_card_le_scalar_excess τ l s hshape P X hNL hR q hcopies
  rw [←hv] at h
  exact_mod_cast h

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord

end
