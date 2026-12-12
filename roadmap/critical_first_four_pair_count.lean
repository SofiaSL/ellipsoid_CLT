import roadmap.critical_first_four_pair_columns
import roadmap.critical_first_ear_contraction

/-! # The number of minimum patterns with four reciprocal pairs

Each two-copy restriction can use the smaller of its two directed
reconstruction counts. The trace seams determine their common gluing, so
the four local bounds multiply on the original word. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape
open private inside from roadmap.critical_first_pair_gluing
open private compatible_codes_eq from roadmap.critical_first_ear_contraction

private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev T := Shapes (fun i => (w i).val)
private abbrev Pat := TraceOverlapPattern (T w)

/-- Minimum patterns on the original word with disjoint rows inside each
copy and all Wick mates traveling to the prescribed reciprocal copy. -/
noncomputable def firstFourPairPatterns (layout : FirstFourPairLayout) : Finset (Pat w) :=
  (minimumNativePatterns (q:=4) (n:=0) (fun i => (w i).val)).filter fun p =>
    (∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) ∧
    ∃ W : OverlapWickWitness p, FirstFourPairMatched w p layout W

private theorem pair_side (layout : FirstFourPairLayout) (j : Fin 4) (b : Bool) :
    (fun i => firstFourPairGroup layout i = j) = inside (layout (j,b)) (layout (j,!b)) := by
  funext i
  apply propext
  change (layout.symm (copyOf i)).1 = j ↔ copyOf i = layout (j,b) ∨ copyOf i = layout (j,!b)
  obtain ⟨⟨k,t⟩,he⟩ := layout.surjective (copyOf i)
  rw [←he]
  simp only [Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  cases b <;> cases t <;> simp

private theorem pair_reciprocal {p : Pat w} (layout : FirstFourPairLayout) (hp : p ∈ firstFourPairPatterns w layout)
    (j : Fin 4) (b : Bool) : FirstReciprocalCopies w p (layout (j,b)) (layout (j,!b)) := by
  obtain ⟨hm,disj,W,hW⟩ := Finset.mem_filter.mp hp
  refine ⟨hm,disj,?_,W,?_,?_⟩
  · simp
  · intro a ha
    rw [hW a,ha]
    simp [firstOtherPairedCopy]
  · intro a ha
    rw [hW a,ha]
    simp [firstOtherPairedCopy]

private theorem directed_restriction_bound {A : Type} [Fintype A] (pat : A → Pat w) (e v : Fin 8)
    (props : ∀ a, FirstReciprocalCopies w (pat a) e v)
    (inj : ∀ a b, firstPatternRestriction (pat a) (inside e v) =
      firstPatternRestriction (pat b) (inside e v) → a = b) :
    Fintype.card A ≤ 4*firstDirectedCopyCapacity (firstSourceTrees w e) (firstSourceTrees w v) := by
  apply (first_reciprocal_restrictions_card w pat e v props inj).trans_eq
  rw [compatible_codes_eq]
  let C := (firstCopyCompatibleCodes (firstSourceTrees w e) (firstSourceTrees w v)).card
  let A := firstTreeAutCount (w (copyFirstTree v)).val
  let B := firstTreeAutCount (w (copySecondTree v)).val
  change C*(4*A*B) = 4*(C*(A*B))
  ring

private noncomputable abbrev restrictions (layout : FirstFourPairLayout) (j : Fin 4) :=
  (firstFourPairPatterns w layout).image (fun p => firstPatternRestriction p (fun i => firstFourPairGroup layout i = j))

private theorem restrictions_card (layout : FirstFourPairLayout) (j : Fin 4) :
    (restrictions w layout j).card ≤
      4*firstReciprocalCapacity (firstSourceTrees w (layout (j,false))) (firstSourceTrees w (layout (j,true))) := by
  let F := firstFourPairPatterns w layout
  let res := fun p : Pat w => firstPatternRestriction p (fun i => firstFourPairGroup layout i = j)
  let A := restrictions w layout j
  have exists_pat (a : A) : ∃ p ∈ F, res p = a.val := Finset.mem_image.mp a.property
  let pat (a : A) := (exists_pat a).choose
  have ok (a : A) : pat a ∈ F ∧ res (pat a) = a.val := (exists_pat a).choose_spec
  have bound (b : Bool) : A.card ≤
      4*firstDirectedCopyCapacity (firstSourceTrees w (layout (j,b))) (firstSourceTrees w (layout (j,!b))) := by
    apply (Fintype.card_coe A).symm.le.trans
    apply directed_restriction_bound w pat _ _ (fun a => pair_reciprocal w layout (ok a).1 j b)
    intro x y h
    rw [←pair_side] at h
    exact Subtype.ext ((ok x).2.symm.trans (h.trans (ok y).2))
  unfold firstReciprocalCapacity
  rcases le_total (firstDirectedCopyCapacity (firstSourceTrees w (layout (j,false))) (firstSourceTrees w (layout (j,true))))
    (firstDirectedCopyCapacity (firstSourceTrees w (layout (j,true))) (firstSourceTrees w (layout (j,false)))) with h | h
  · rw [min_eq_left h]
    exact bound false
  · rw [min_eq_right h]
    exact bound true

/-- For a prescribed pairing of the eight original copies, each pair costs
at most four times its joint forward/reverse capacity. The bound concerns
actual patterns and permits arbitrary intersections of their exterior columns. -/
theorem first_four_pair_patterns_card (layout : FirstFourPairLayout) :
    (firstFourPairPatterns w layout).card ≤
      4^4 * ∏ j, firstReciprocalCapacity (firstSourceTrees w (layout (j,false))) (firstSourceTrees w (layout (j,true))) := by
  let F := firstFourPairPatterns w layout
  let sel (p : F) : (j : Fin 4) → restrictions w layout j := fun j =>
    ⟨_,Finset.mem_image_of_mem _ p.property⟩
  have inj : Function.Injective sel := by
    intro x y he
    obtain ⟨hx,dx,Wx,mx⟩ := Finset.mem_filter.mp x.property
    obtain ⟨hy,dy,Wy,my⟩ := Finset.mem_filter.mp y.property
    apply Subtype.ext
    apply first_four_pair_gluing_unique w x.val hx hy dx dy layout Wx Wy mx my
    intro j
    exact congrArg Subtype.val (congrFun he j)
  have h := Fintype.card_le_of_injective sel inj
  simp only [Fintype.card_coe,Fintype.card_pi] at h
  apply h.trans
  calc ∏ j, (restrictions w layout j).card ≤
      ∏ j, (4*firstReciprocalCapacity (firstSourceTrees w (layout (j,false))) (firstSourceTrees w (layout (j,true)))) :=
        Finset.prod_le_prod (fun j _ => restrictions_card w layout j)
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

private theorem layout_of_involution (π : Fin 8 → Fin 8) (inv : Function.Involutive π)
    (free : ∀ e, π e ≠ e) : ∃ l : FirstFourPairLayout, ∀ e, firstOtherPairedCopy l e = π e := by
  let S := {e : Fin 8 // e < π e}
  let pick (u : S × Bool) := if u.2 then π u.1.val else u.1.val
  have right (e : Fin 8) (h : ¬e < π e) : π e < π (π e) := by
    rw [inv]
    exact lt_of_le_of_ne (le_of_not_gt h) (free e)
  let locate (e : Fin 8) : S × Bool :=
    if h : e < π e then (⟨e,h⟩,false) else (⟨π e,right e h⟩,true)
  let E : S × Bool ≃ Fin 8 :=
    { toFun := pick
      invFun := locate
      left_inv := by
        rintro ⟨⟨e,he⟩,b⟩
        cases b
        · simp [pick,locate,he]
        · have hn : ¬π e < π (π e) := by rw [inv]; exact not_lt_of_gt he
          simp [pick,locate,hn]
          exact Subtype.ext (inv e)
      right_inv := by
        intro e
        by_cases h : e < π e <;> simp [pick,locate,h]
        exact inv e }
  have hc := Fintype.card_congr E
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hc
  let number : Fin 4 ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
  let l : FirstFourPairLayout := (number.prodCongr (Equiv.refl Bool)).trans E
  refine ⟨l,?_⟩
  intro e
  obtain ⟨⟨j,b⟩,rfl⟩ := l.surjective e
  simp only [firstOtherPairedCopy,Equiv.symm_apply_apply]
  cases b <;> simp [l,E,pick]
  exact (inv _).symm

private theorem slot_in_copy (e : Fin 8) : ∃ a : FourierSlotOccurrence (T w), copyOf a.1.1 = e := by
  let k := copyFirstTree e
  have hs : 0 < (T w k).squares := by
    change 0 < (Cactus.encode (w k).val).squares
    rw [Cactus.encode_squares]
    exact (w k).val.cost_pos
  let s : Fin (T w k).squares := ⟨0,hs⟩
  obtain ⟨c,hc⟩ := Cactus.encode_square_not_isolated (w k).val s
  exact ⟨⟨⟨k,s,c⟩,⟨0,Nat.pos_of_ne_zero hc⟩⟩,by simp [k,copyFirstTree,copyOf]⟩

private theorem mate_position_eq {p : Pat w} (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (disj : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (W V : OverlapWickWitness p) (a : FourierSlotOccurrence (T w)) :
    (W.mate a).1.1 = (V.mate a).1.1 := by
  let row := slotSquare (fun i => (w i).val)
  have pair (U : OverlapWickWitness p) :
      row (U.mate a) ≠ row a ∧ p.square.r (row a) (row (U.mate a)) :=
    ⟨fun h => U.mate_block_ne a (congrArg (fun z : SquareOccurrence (T w) => z.1) h),
      Quotient.exact (U.mate_square_class a).symm⟩
  exact congrArg (fun z : SquareOccurrence (T w) => z.1)
    ((first_minimum_row_partner w p hp disj (row a)).unique (pair W) (pair V))

/-- A split copy has two slots whose mates belong to different copies. -/
def FirstSplitCopy {p : Pat w} (W : OverlapWickWitness p) : Prop :=
  ∃ a b : FourierSlotOccurrence (T w), copyOf a.1.1 = copyOf b.1.1 ∧
    copyOf (W.mate a).1.1 ≠ copyOf (W.mate b).1.1

/-- Precisely the row-disjoint minima with a split copy remain outside the
four-pair union. Any chosen Wick witness detects the same obstruction. -/
theorem first_outside_four_pair_iff_split {p : Pat w} (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (disj : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (W : OverlapWickWitness p) :
    (¬∃ l, p ∈ firstFourPairPatterns w l) ↔ FirstSplitCopy w W := by
  constructor
  · intro outside
    by_contra noSplit
    apply outside
    let seed (e : Fin 8) := (slot_in_copy w e).choose
    have hseed (e : Fin 8) : copyOf (seed e).1.1 = e := (slot_in_copy w e).choose_spec
    let π (e : Fin 8) := copyOf (W.mate (seed e)).1.1
    have dest (a : FourierSlotOccurrence (T w)) : copyOf (W.mate a).1.1 = π (copyOf a.1.1) := by
      by_contra h
      exact noSplit ⟨a,seed _,(hseed _).symm,h⟩
    have free (e : Fin 8) : π e ≠ e := by
      intro he
      let a := seed e
      have same : copyOf (W.mate a).1.1 = copyOf a.1.1 := he.trans (hseed e).symm
      exact W.mate_block_ne a (disj _ _ (Quotient.exact (W.mate_square_class a)) same)
    have inv (e : Fin 8) : π (π e) = e := by
      have h := dest (W.mate (seed e))
      rw [W.mate_involutive,hseed] at h
      exact h.symm
    obtain ⟨l,hl⟩ := layout_of_involution π inv free
    exact ⟨l,Finset.mem_filter.mpr ⟨hp,disj,W,fun a => (dest a).trans (hl _).symm⟩⟩
  · rintro ⟨a,b,hab,hs⟩ ⟨l,hl⟩
    obtain ⟨_,_,V,hV⟩ := Finset.mem_filter.mp hl
    apply hs
    rw [mate_position_eq w hp disj W V a,mate_position_eq w hp disj W V b,hV a,hV b,hab]

end EllipsoidFitting.Roadmap.ShortCollision
