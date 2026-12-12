import roadmap.critical_first_mixed_pair_columns
import roadmap.critical_first_mixed_pair_rows
import roadmap.critical_first_minimum_pair_layout

/-! # Counting all first minima by their four pair restrictions

For each possible layout the four local restrictions determine the full
overlap. This bounds arbitrary selections by a sum over layouts of products
of the numbers of distinct pair restrictions. Each restriction is counted
only once even when it comes from many words of Wick mates.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin ProfileEscape
private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
private abbrev Pat := TraceOverlapPattern (T w)

/-- The selected minima whose external mates stay within each designated pair. -/
noncomputable def firstMixedPairPatterns (F : Finset (Pat w)) (l : FirstFourPairLayout) := F.filter fun p =>
  ∃ W : OverlapWickWitness p, ∀ a : FourierSlotOccurrence (T w), copyOf (W.mate a).1.1 ≠ copyOf a.1.1 →
    copyOf (W.mate a).1.1 = firstOtherPairedCopy l (copyOf a.1.1)

/-- Distinct restrictions to a single pair among the selected patterns of this layout. -/
noncomputable def firstMixedPairRestrictions (F : Finset (Pat w)) (l : FirstFourPairLayout) (j : Fin 4) :=
  (firstMixedPairPatterns w F l).image fun p => firstPatternRestriction p (fun i => firstFourPairGroup l i=j)

/-- For a fixed layout, agreement on the pair restrictions gives equality of the entire
pattern even if a copy has internal mates. -/
theorem first_mixed_four_pair_gluing_unique (p q : Pat w)
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) (hq : q ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (l : FirstFourPairLayout) (Wp : OverlapWickWitness p) (Wq : OverlapWickWitness q)
    (mp : ∀ a : FourierSlotOccurrence (T w), copyOf (Wp.mate a).1.1 ≠ copyOf a.1.1 →
      copyOf (Wp.mate a).1.1 = firstOtherPairedCopy l (copyOf a.1.1))
    (mq : ∀ a : FourierSlotOccurrence (T w), copyOf (Wq.mate a).1.1 ≠ copyOf a.1.1 →
      copyOf (Wq.mate a).1.1 = firstOtherPairedCopy l (copyOf a.1.1))
    (localEq : ∀ j, firstPatternRestriction p (fun i => firstFourPairGroup l i = j) =
      firstPatternRestriction q (fun i => firstFourPairGroup l i = j)) : p = q := by
  let group := firstFourPairGroup l
  have cols (a b : CircleOccurrence (T w)) (hg : group a.1 = group b.1) : p.circle.r a b ↔ q.circle.r a b :=
    Setoid.ext_iff.mp (congrArg Prod.snd (localEq (group b.1))) ⟨a,hg⟩ ⟨b,rfl⟩
  have rows (a b : SquareOccurrence (T w)) (hg : group a.1 = group b.1) : p.square.r a b ↔ q.square.r a b :=
    Setoid.ext_iff.mp (congrArg Prod.fst (localEq (group b.1))) ⟨a,hg⟩ ⟨b,rfl⟩
  have sq : p.square = q.square := Setoid.ext fun a b =>
    ⟨fun h => (rows a b (first_mixed_four_pair_rows_local w p hp l Wp mp a b h)).mp h,
     fun h => (rows a b (first_mixed_four_pair_rows_local w q hq l Wq mq a b h)).mpr h⟩
  have col : p.circle = q.circle := by
    rw [←first_mixed_four_pair_column_gluing w p hp l Wp mp,←first_mixed_four_pair_column_gluing w q hq l Wq mq]
    unfold firstPairTraceClosure
    congr 1
    funext a b
    exact propext (or_congr (and_congr_right fun hg => cols a b hg) Iff.rfl)
  cases p
  cases q
  congr

/-- Every selected family of first minima fits in the sum over layouts of
four independent restriction counts. No assumption on the row type is needed. -/
theorem first_minimum_le_mixed_pair_restrictions (F : Finset (Pat w))
    (hF : F ⊆ minimumNativePatterns (q:=4) (n:=0) _) :
    F.card ≤ ∑ l : FirstFourPairLayout, ∏ j, (firstMixedPairRestrictions w F l j).card := by
  let B := firstMixedPairPatterns w F
  have cover : F ⊆ Finset.univ.biUnion B := by
    intro p hp
    obtain ⟨W⟩ := (Finset.mem_filter.mp (hF hp)).2.2.2.2
    obtain ⟨l,h,_⟩ := first_minimum_pair_layout w p (hF hp) W
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hp,W,h⟩⟩
  apply ((Finset.card_le_card cover).trans Finset.card_biUnion_le).trans
  apply Finset.sum_le_sum
  intro l _
  let enc (p : B l) : (j : Fin 4) → firstMixedPairRestrictions w F l j := fun j => ⟨_,Finset.mem_image_of_mem _ p.property⟩
  have inj : Function.Injective enc := by
    intro a b he
    obtain ⟨ap,Wa,ha⟩ := Finset.mem_filter.mp a.property
    obtain ⟨bp,Wb,hb⟩ := Finset.mem_filter.mp b.property
    exact Subtype.ext (first_mixed_four_pair_gluing_unique w _ _ (hF ap) (hF bp) l Wa Wb ha hb
      (fun j => congrArg Subtype.val (congrFun he j)))
  simpa only [Fintype.card_coe,Fintype.card_pi] using Fintype.card_le_of_injective enc inj

end EllipsoidFitting.Roadmap.ShortCollision
