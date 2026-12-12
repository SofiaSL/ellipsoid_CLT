import roadmap.critical_first_shared_copy_peeling
import roadmap.critical_first_shared_interfaces
import roadmap.critical_first_paired_trees

/-! # Confined rows force a fully internal Wick pairing

In a copy with no externally shared row, each row either pairs wholly
within the copy or wholly outside it. A cut between the two types of rows
uses only the two externally shared columns. At least one of those columns
is a boundary in each tree. The cactus separator then makes the row type
constant on each tree.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape CactusSeparatorProof
open private copy_eq_iff copy_trees_ne next_first from roadmap.critical_first_copy_columns
open private two_le_cut from roadmap.critical_first_paired_trees

private abbrev Pos := Fin (2*4*(0+2))
private abbrev Occ (n : Pos → ℕ) := Σ k, Fin (n k)
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
private abbrev Row (k : Pos) := Fin (T w k).squares
private abbrev Col (k : Pos) := Fin (T w k).circles
private abbrev Slot := FourierSlotOccurrence (T w)
private abbrev slot {k : Pos} (r : Row w k) (c : Col w k) (l : Fin ((T w k).index r c)) : Slot w :=
  ⟨⟨k,r,c⟩,l⟩
variable (p : TraceOverlapPattern (T w)) (W : OverlapWickWitness p)
private noncomputable abbrev key (k : Pos) (c : Col w k) := Quotient.mk p.circle ⟨k,c⟩

private theorem external_of_mates {n : Pos → ℕ} (r : Setoid (Occ n)) [Fintype (Quotient r)]
    {a b z : Occ n} {e : Fin 8} (ha : copyOf a.1 = e) (hb : copyOf b.1 = e)
    (hne : b.1 ≠ a.1) (hab : r.r b a) (hz : copyOf z.1 ≠ e) (hza : r.r z a) :
    Quotient.mk r a ∈ firstExternalSharedClasses r e := by
  let x := Quotient.mk r a
  have get (j : Pos) (h : a.1=j ∨ b.1=j) : ∃ s : Fin (n j), Quotient.mk r ⟨j,s⟩=x := by
    have atBlock (u : Occ n) (hu : u.1=j) (hx : Quotient.mk r u=x) : ∃ s : Fin (n j), Quotient.mk r ⟨j,s⟩=x := by
      rcases u with ⟨i,s⟩
      change i=j at hu
      subst i
      exact ⟨s,hx⟩
    exact h.elim (fun he => atBlock _ he rfl) (fun he => atBlock _ he (Quotient.sound hab))
  have split (j : Pos) (hj : j=copyFirstTree e ∨ j=copySecondTree e) : a.1=j ∨ b.1=j := by
    rcases (copy_eq_iff _ _).mp ha with h|h <;> rcases (copy_eq_iff _ _).mp hb with h'|h' <;>
      rcases hj with rfl|rfl <;> solve | tauto | exact (hne (h'.trans h.symm)).elim
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,get _ (split _ (Or.inl rfl)),
    get _ (split _ (Or.inr rfl)),z,Quotient.sound hza,hz⟩

private noncomputable def rowBit (e : Fin 8) (k : Pos) (s : Row w k) : Bool :=
  decide (∃ z : SquareOccurrence (T w), copyOf z.1=e ∧ z.1 ≠ k ∧ p.square.r z ⟨k,s⟩)

private theorem row_bit_mate {e : Fin 8} (hz : (firstExternalSharedClasses p.square e).card = 0)
    {k : Pos} (hk : copyOf k = e) (s : Row w k) (c : Col w k) (l : Fin ((T w k).index s c)) :
    rowBit w p e k s = true ↔ copyOf (W.mate (slot w s c l)).1.1 = e := by
  let a := slot w s c l
  let z := slotSquare (ts w) (W.mate a)
  have hr : p.square.r z ⟨k,s⟩ := Quotient.exact (W.mate_square_class a)
  change _ ↔ copyOf z.1 = e
  simp only [rowBit,decide_eq_true_eq]
  constructor
  · rintro ⟨b,hb,hne,hrel⟩
    by_contra h
    exact Finset.notMem_empty _ (Finset.card_eq_zero.mp hz ▸ external_of_mates p.square hk hb hne hrel h hr)
  · intro h
    exact ⟨z,h,W.mate_block_ne a,hr⟩

include W in
private theorem mixed_external {e : Fin 8} (hz : (firstExternalSharedClasses p.square e).card = 0)
    {k : Pos} (hk : copyOf k=e) (c : Col w k)
    (h : c ∈ firstRowCut (w k).val (rowBit w p e k)) :
    key w p k c ∈ firstExternalSharedClasses p.circle e := by
  obtain ⟨s,t,hs,ht,hne⟩ := (Finset.mem_filter.mp h).2
  have claim (r u : Row w k) (hr : 0 < (T w k).index r c) (hu : 0 < (T w k).index u c)
      (hi : rowBit w p e k r = true) (ho : rowBit w p e k u ≠ true) : key w p k c ∈ firstExternalSharedClasses p.circle e := by
    let a := slot w r c ⟨0,hr⟩
    let b := slot w u c ⟨0,hu⟩
    exact external_of_mates p.circle hk ((row_bit_mate w p W hz hk ..).mp hi) (W.mate_block_ne a)
      (Quotient.exact (W.mate_circle_class a)) (fun he => ho ((row_bit_mate w p W hz hk ..).mpr he))
      (Quotient.exact (W.mate_circle_class b))
  by_cases h : rowBit w p e k s = true
  · exact claim s t hs ht h (fun h' => hne (h.trans h'.symm))
  · exact claim t s ht hs (by cases h' : rowBit w p e k t <;> simp_all) h

private theorem boundary_data {e : Fin 8} {k : Pos} (hk : copyOf k=e) :
    ∃ (c d : Col w k),
      (c=(T w k).left ∨ c=(T w k).right) ∧ (d=(T w k).left ∨ d=(T w k).right) ∧
      (∃ b : CircleOccurrence (T w), copyOf b.1=e ∧ b.1≠k ∧ p.circle.r b ⟨k,c⟩) ∧
      ∃ z : CircleOccurrence (T w), copyOf z.1≠e ∧ p.circle.r z ⟨k,d⟩ := by
  have seam := p.trace_boundary (copyFirstTree e)
  rw [next_first] at seam
  have hv : ∀ e : Fin 8, copyOf (nextIndex (copySecondTree e)) ≠ e := by decide
  have hu : ∀ e : Fin 8, ∃ i : Pos, nextIndex i = copyFirstTree e ∧ copyOf i ≠ e := by decide
  rcases (copy_eq_iff _ _).mp hk with rfl|rfl
  · obtain ⟨j,hj,ho⟩ := hu e
    have ext := p.trace_boundary j
    rw [hj] at ext
    exact ⟨_,_,Or.inr rfl,Or.inl rfl,⟨⟨_,_⟩,(copy_eq_iff _ _).2 (Or.inr rfl),(copy_trees_ne e).symm,p.circle.symm seam⟩,
      ⟨j,(T w j).right⟩,ho,ext⟩
  · exact ⟨_,_,Or.inl rfl,Or.inr rfl,⟨⟨_,_⟩,(copy_eq_iff _ _).2 (Or.inl rfl),copy_trees_ne e,seam⟩,
      ⟨_,_⟩,hv e,p.circle.symm (p.trace_boundary _)⟩

include W in
private theorem boundary_external {e : Fin 8} (hz : (firstExternalSharedClasses p.square e).card=0)
    {k : Pos} (hk : copyOf k=e) :
    ∃ c : Col w k, (c=(T w k).left ∨ c=(T w k).right) ∧ key w p k c ∈ firstExternalSharedClasses p.circle e := by
  obtain ⟨c,d,hc,hd,⟨b,hb,hne,hbc⟩,z,hz',hzd⟩ := boundary_data w p hk
  let r := encodedRootRow (ts w) k
  have slotAt (v : Col w k) (h : v=(T w k).left ∨ v=(T w k).right) : 0 < (T w k).index r v := by
    rw [encoded_boundary_circle_index (ts w) k v h r,ite_eq_left rfl]
    decide
  by_cases bit : rowBit w p e k r = true
  · let a := slot w r d ⟨0,slotAt d hd⟩
    exact ⟨d,hd,external_of_mates p.circle hk ((row_bit_mate w p W hz hk ..).mp bit) (W.mate_block_ne a)
      (Quotient.exact (W.mate_circle_class a)) hz' hzd⟩
  · let a := slot w r c ⟨0,slotAt c hc⟩
    exact ⟨c,hc,external_of_mates p.circle hk hb hne hbc (fun he => bit ((row_bit_mate w p W hz hk ..).mpr he))
      (Quotient.exact (W.mate_circle_class a))⟩

private theorem boundary_free {k : Pos} (B : Row w k → Bool) {c : Col w k}
    (hc : c=(T w k).left ∨ c=(T w k).right) : c ∉ firstRowCut (w k).val B := by
  rintro h
  obtain ⟨s,t,hs,ht,hne⟩ := (Finset.mem_filter.mp h).2
  have eqroot (u : Row w k) (hu : 0 < (T w k).index u c) : u=encodedRootRow (ts w) k := by
    by_contra hbad
    rw [encoded_boundary_circle_index (ts w) k c hc u,ite_eq_right hbad] at hu
    omega
  exact hne (congrArg B ((eqroot _ hs).trans (eqroot _ ht).symm))

/-- Without any externally shared row in the copy, every tree has constant
internal/external row type. The same classification holds for all witnesses. -/
theorem first_confined_tree_constant
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    {e : Fin 8} (hz : (firstExternalSharedClasses p.square e).card = 0)
    {k : Pos} (hk : copyOf k=e) (s t : Row w k) : rowBit w p e k s = rowBit w p e k t := by
  by_contra ne
  let S := firstRowCut (w k).val (rowBit w p e k)
  let J := firstExternalSharedClasses p.circle e
  have count : 2 ≤ S.card := two_le_cut _ _ ⟨s,t,ne⟩
  obtain ⟨W⟩ := (Finset.mem_filter.mp hp).2.2.2.2
  have sub : S.image (key w p k) ⊆ J := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    exact mixed_external w p W hz hk c hc
  have inj : Function.Injective (key w p k) := fun _ _ h => p.circle_injective k _ _ (Quotient.exact h)
  have eq : S.image (key w p k) = J := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_image_of_injective _ inj]
    have wt := first_shared_interface_weight w p hp e
    dsimp only [J]
    omega
  obtain ⟨c,hc,hm⟩ := boundary_external w p W hz hk
  change key w p k c ∈ J at hm
  rw [←eq] at hm
  obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hm
  obtain rfl := inj he
  exact boundary_free w _ hc hd

/-- When two trees share a row and all their shared rows are confined to
their copy, every original Fourier slot pairs to the other tree of the copy. -/
theorem first_confined_rows_all_internal
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    {e : Fin 8} (hz : (firstExternalSharedClasses p.square e).card = 0)
    (shared : (firstCopyRowPairs p e).Nonempty) (W : OverlapWickWitness p) :
    ∀ a : Slot w, copyOf a.1.1=e → copyOf (W.mate a).1.1=e := by
  obtain ⟨⟨r,u⟩,hru⟩ := shared
  have rel := (Finset.mem_filter.mp hru).2
  rintro ⟨⟨k,s,c⟩,l⟩ hk
  apply (row_bit_mate w p W hz hk s c l).mp
  rcases (copy_eq_iff _ _).mp hk with rfl|rfl
  · rw [first_confined_tree_constant w p hp hz hk s r]
    exact decide_eq_true (show ∃ z : SquareOccurrence (T w), _ from ⟨⟨_,u⟩,(copy_eq_iff _ _).2 (Or.inr rfl),(copy_trees_ne e).symm,p.square.symm rel⟩)
  · rw [first_confined_tree_constant w p hp hz hk s u]
    exact decide_eq_true (show ∃ z : SquareOccurrence (T w), _ from ⟨⟨_,r⟩,(copy_eq_iff _ _).2 (Or.inl rfl),copy_trees_ne e,rel⟩)

/-- At the native minimum, two externally shared columns force the two
trees of the copy to have disjoint rows. Every row-sharing copy has
exactly one externally shared row and zero externally shared columns. -/
theorem first_row_sharing_forces_external_row
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) (e : Fin 8)
    (shared : (firstCopyRowPairs p e).Nonempty) :
    (firstExternalSharedClasses p.square e).card=1 ∧ (firstExternalSharedClasses p.circle e).card=0 := by
  rcases first_shared_interface_dichotomy w p hp e with done | ⟨hz,_⟩
  · exact done
  · obtain ⟨W⟩ := (Finset.mem_filter.mp hp).2.2.2.2
    obtain ⟨a,ha,hout⟩ := first_minimum_each_tree_exports w p hp W (copyFirstTree e)
    have hcopy : copyOf (q:=4) a.1.1=e := by rw [ha]; exact (copy_eq_iff _ _).mpr (Or.inl rfl)
    exact (hout ((first_confined_rows_all_internal w p hp hz shared W a hcopy).trans ((copy_eq_iff _ _).mpr (Or.inl rfl)).symm)).elim

end EllipsoidFitting.Roadmap.ShortCollision
