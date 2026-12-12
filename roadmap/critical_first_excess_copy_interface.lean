import roadmap.critical_first_excess_arc_slack
import roadmap.critical_first_external_row

/-! # External interfaces of copies at positive deficit

The weighted number of external classes represented in both trees of a copy
is two plus its singleton arc surplus. The surpluses of any two distinct
copies together cost at most twice the dimension excess. At deficit five
a copy with interface weight four forces weight two at every other copy.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin ProfileEscape
open private one_arc from roadmap.critical_first_regular_ears
open private copy_eq_iff copy_trees_ne count_pair_meet from roadmap.critical_first_copy_columns
open private compare_filter_card from roadmap.critical_first_minimum_structure
open private count_external from roadmap.critical_first_shared_interfaces

private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
variable (p : TraceOverlapPattern (T w))

/-- Weight of the classes shared by both trees of a copy and at least one
outside tree. Rows contribute two and columns one. -/
noncomputable def firstCopyExternalWeight {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts)) (e : Fin 8) :=
  2*(firstExternalSharedClasses p.square e).card + (firstExternalSharedClasses p.circle e).card

private theorem interface_identity (W : OverlapWickWitness p) (e : Fin 8) :
    firstCopyExternalWeight p e + firstArcClassWeight p {e} = 4*firstArcTreeCost (ts w) {e}+2 := by
  have live := overlapMoment_ne_zero_of_witness (ts w) (d:=1) (by decide) p W
  obtain ⟨rs,rc⟩ := encoded_occurrences_repeat (ts w) 1 p live
  have hs := count_external p.square p.square_injective rs e
  have hc := count_external p.circle p.circle_injective rc e
  change (firstExternalSharedClasses p.square e).card + insideSquares p {e} = (firstCopyRowPairs p e).card at hs
  change (firstExternalSharedClasses p.circle e).card + insideCircles p {e} = (firstCopyColumnPairs p e).card at hc
  have rows := count_pair_meet p.square p.square_injective e
  have cols := count_pair_meet p.circle p.circle_injective e
  change meetSquares p {e} + (firstCopyRowPairs p e).card =
    (Cactus.encode (ts w (copyFirstTree e))).toShape.squares+(Cactus.encode (ts w (copySecondTree e))).toShape.squares at rows
  change meetCircles p {e} + (firstCopyColumnPairs p e).card =
    (Cactus.encode (ts w (copyFirstTree e))).toShape.circles+(Cactus.encode (ts w (copySecondTree e))).toShape.circles at cols
  have rows' := rows.trans (congrArg₂ (·+·) (Cactus.encode_squares _) (Cactus.encode_squares _))
  have cols' := cols.trans (congrArg₂ (·+·) (Cactus.encode_circles _) (Cactus.encode_circles _))
  have blocks : Finset.univ.filter (fun k : Pos => copyOf k ∈ ({e}:Finset _)) = {copyFirstTree e,copySecondTree e} := by
    ext k; simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using copy_eq_iff k e
  unfold firstCopyExternalWeight firstArcClassWeight firstArcTreeCost
  rw [blocks,Finset.sum_pair (copy_trees_ne e)]
  omega

/-- Each interface consumes two baseline units, and any extra weight is
contained in every proper arc beginning at the copy. -/
theorem first_native_external_interface_arc
    (sector : recoveredPatternSector (ts w) (fun _ : Fin 8 => false) (alternatingFlip 4) p) (W : OverlapWickWitness p)
    (e : Fin 8) (a : ℕ) (ha : 0< a) (hu : a<8) :
    2 ≤ firstCopyExternalWeight p e ∧
      firstArcClassWeight p (arcCopies (q:=4) e a)+a+firstCopyExternalWeight p e ≤
        4*firstArcTreeCost (ts w) (arcCopies (q:=4) e a)+3 := by
  obtain ⟨δ,_,pref⟩ := first_native_arc_surpluses w p e sector W
  have one := pref 1 (by decide) (by decide)
  rw [one_arc] at one
  have hi := interface_identity w p W e
  have arc := pref a ha hu
  have sub : (Finset.univ.filter fun i : Fin 8 => i.val < 1) ⊆
      (Finset.univ.filter fun i : Fin 8 => i.val < a) := by
    intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have := (Finset.mem_filter.mp hi).2; omega⟩
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=δ) sub (fun i _ _ => Nat.zero_le _)
  change firstArcClassWeight p {e} + 1 + (∑ i : Fin 8 with i.val < 1, δ i) = 4*firstArcTreeCost (ts w) {e}+1 at one
  change firstArcClassWeight p (arcCopies (q:=4) e a) + a + (∑ i : Fin 8 with i.val < a, δ i) =
    4*firstArcTreeCost (ts w) (arcCopies (q:=4) e a)+1 at arc
  omega

private theorem complementary_count {α : Type*} (r : Setoid α) [Fintype (Quotient r)] (copy : α → Fin 8)
    (A : Finset (Fin 8)) :
    (Finset.univ.filter fun x : Quotient r => ∃ a, Quotient.mk r a=x ∧ copy a ∈ A).card +
      (Finset.univ.filter fun x : Quotient r => ∀ a, Quotient.mk r a=x → copy a ∈ Aᶜ).card = Nat.card (Quotient r) := by
  let P := fun x : Quotient r => ∃ a, Quotient.mk r a=x ∧ copy a ∈ A
  have eqn : (Finset.univ.filter fun x : Quotient r => ∀ a, Quotient.mk r a=x → copy a ∈ Aᶜ) =
      Finset.univ.filter (fun x => ¬ P x) := by
    ext x; simp only [P,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl,not_exists,not_and]
  rw [eqn]
  exact (Finset.card_filter_add_card_filter_not ..).trans (Finset.card_univ.trans Nat.card_eq_fintype_card.symm)

private theorem complementary_weight (A : Finset (Fin 8)) :
    firstArcClassWeight p A+firstArcClassWeight p Aᶜ = 2*(2*Nat.card (Quotient p.square)+Nat.card (Quotient p.circle)) := by
  have r (K : Finset (Fin 8)) : meetSquares p K+insideSquares p Kᶜ = Nat.card (Quotient p.square) := by
    unfold meetSquares insideSquares
    convert complementary_count p.square (fun a => copyOf (q:=4) a.1) K using 1
    apply congrArg₂ (·+·) <;> apply compare_filter_card
  have c (K : Finset (Fin 8)) : meetCircles p K+insideCircles p Kᶜ = Nat.card (Quotient p.circle) := by
    unfold meetCircles insideCircles
    convert complementary_count p.circle (fun a => copyOf (q:=4) a.1) K using 1
    apply congrArg₂ (·+·) <;> apply compare_filter_card
  have h₁ := r A; have h₂ := r Aᶜ; have h₃ := c A; have h₄ := c Aᶜ
  rw [compl_compl] at h₂ h₄
  unfold firstArcClassWeight
  omega

private theorem complementary_cost (A : Finset (Fin 8)) :
    firstArcTreeCost (ts w) A + firstArcTreeCost (ts w) Aᶜ = ∑ i, (ts w i).cost := by
  unfold firstArcTreeCost
  simp only [Finset.mem_compl,Finset.sum_filter]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> omega

private theorem separate :
    ∀ e v : Fin 8, e ≠ v → ∃ a b : Fin 8, 0< a.val ∧ 0< b.val ∧ a.val+b.val=8 ∧
      arcCopies (q:=4) v b.val = (arcCopies (q:=4) e a.val)ᶜ := by decide

/-- Any two distinct copies together have at most twice the excess in
external interface weight beyond their four baseline units. -/
theorem first_native_two_external_interfaces
    (sector : recoveredPatternSector (ts w) (fun _ : Fin 8 => false) (alternatingFlip 4) p) (W : OverlapWickWitness p)
    (e v : Fin 8) (ne : e≠v) :
    ((firstCopyExternalWeight p e + firstCopyExternalWeight p v : ℕ) : ℤ) ≤
      4+2*(dimensionDeficit (ts w) p-4) := by
  obtain ⟨a,b,ha,hb,add,comp⟩ := separate e v ne
  have A := (first_native_external_interface_arc w p sector W e a.val ha a.isLt).2
  have B := (first_native_external_interface_arc w p sector W v b.val hb b.isLt).2
  rw [comp] at B
  have count := complementary_weight w p (arcCopies (q:=4) e a.val)
  have cost := complementary_cost w (arcCopies (q:=4) e a.val)
  unfold dimensionDeficit
  rw [←cost]
  omega

/-- At deficit five a weight-four interface forces every other copy to
have the minimum interface weight two. -/
theorem first_deficit_five_full_interface
    (sector : recoveredPatternSector (ts w) (fun _ : Fin 8 => false) (alternatingFlip 4) p) (W : OverlapWickWitness p)
    (hz : dimensionDeficit (ts w) p = 5) {e : Fin 8} (full : firstCopyExternalWeight p e=4) (v : Fin 8) (ne : e≠v) :
    firstCopyExternalWeight p v=2 := by
  have lo := (first_native_external_interface_arc w p sector W v 1 (by decide) (by decide)).1
  have hi := first_native_two_external_interfaces w p sector W e v ne
  omega



open private seam_mates outer_mates from roadmap.critical_first_external_row

/-- When no column is shared across all three pieces, the seam joins the
two roots and the outer boundary certifies that their row occurs outside. -/
theorem first_shared_roots_of_no_external_column (W : OverlapWickWitness p) {e : Fin 8}
    (none : firstExternalSharedClasses p.circle e = ∅) :
    let x := Quotient.mk p.square (⟨copyFirstTree e,encodedRootRow (ts w) (copyFirstTree e)⟩ : SquareOccurrence (T w))
    x ∈ firstExternalSharedClasses p.square e ∧
      Quotient.mk p.square ⟨copySecondTree e,encodedRootRow (ts w) (copySecondTree e)⟩ = x := by
  have hm := seam_mates w p W e none
  have he := (outer_mates w p W e none).1
  let A := copyFirstTree e
  let B := copySecondTree e
  let root (j : Pos) : SquareOccurrence (T w) := ⟨j,encodedRootRow (ts w) j⟩
  let a := criticalRightBoundarySlot (ts w) A
  have hs := W.mate_square_class a
  change W.mate a = criticalLeftBoundarySlot (ts w) B at hm
  rw [hm] at hs
  change Quotient.mk p.square (root B) = Quotient.mk p.square (root A) at hs
  let ext := criticalLeftBoundarySlot (ts w) A
  have own : Quotient.mk p.square (root A) ∈ firstExternalSharedClasses p.square e :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨_,rfl⟩,⟨_,hs⟩,_,W.mate_square_class ext,he⟩
  exact ⟨own,hs⟩

/-- In any copy whose interface weight is two, both representatives of
an externally shared row are the original roots. -/
theorem first_tight_external_roots (W : OverlapWickWitness p) {e : Fin 8}
    (tight : firstCopyExternalWeight p e = 2) {x : Quotient p.square}
    (hx : x ∈ firstExternalSharedClasses p.square e) :
    Quotient.mk p.square ⟨copyFirstTree e,encodedRootRow (ts w) (copyFirstTree e)⟩ = x ∧
      Quotient.mk p.square ⟨copySecondTree e,encodedRootRow (ts w) (copySecondTree e)⟩ = x := by
  have pos : 0 < (firstExternalSharedClasses p.square e).card := Finset.card_pos.mpr ⟨x,hx⟩
  unfold firstCopyExternalWeight at tight
  have none : firstExternalSharedClasses p.circle e = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨own,hs⟩ := first_shared_roots_of_no_external_column w p W none
  have eq := (Finset.card_le_one.mp (show (firstExternalSharedClasses p.square e).card ≤ 1 by omega)) _ own _ hx
  exact ⟨eq,hs.trans eq⟩

end EllipsoidFitting.Roadmap.ShortCollision
