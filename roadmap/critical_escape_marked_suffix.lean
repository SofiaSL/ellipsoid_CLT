import roadmap.critical_escape_late_cost

/-! # Exact signed Wick sum for the suffix-localized truncation remainder

In the difference of the full and short-input suffix collisions, each of the
four oriented copies passes its suffix budget and contains a tree of cost
above the cutoff. The trace expansion preserves the native Wick coefficients
on that intersection. -/

open MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical
  HorizontalChainMoments VerticalTailVariance ShortCollision
open private treeSector short_word_sum difference_poly from roadmap.critical_escape_marked_words
open private keptSector keptAmplitude suffix_eq_sum_kept kept_fourth_eq_wick everyKept
  from roadmap.critical_escape_late_cost

private theorem kept_sector_sub_short {n d m : ℕ} (P : (Fin (n+2) → DerivationTree) → Prop)
    (T : ℕ) (f : DerivationTree →₀ ℝ) (b : Bool) (v : Fin m → Fin d → ℝ) :
    keptSector P f b v - keptSector P (shortInput T f) b v =
      keptSector (fun w => P w ∧ HasLongTree T w) f b v := by
  let F (w : Fin (n+2) → DerivationTree) :=
    (if P w then ∏ i, f (w i) else 0) • treeSector w b v
  have hshort : keptSector P (shortInput T f) b v =
      ∑ w : Fin (n+2) → (shortInput T f).support, F (fun i => (w i).val) := by
    unfold keptSector
    apply Finset.sum_congr rfl
    intro w _
    have hcoef (i) : shortInput T f (w i).val = f (w i).val := by
      simp only [shortInput, Finsupp.filter_apply, ite_eq_left (Finset.mem_filter.mp (w i).property).2]
    simp only [F, keptAmplitude, hcoef]
  rw [hshort, short_word_sum, keptSector, keptSector, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : ∀ i, (w i).val.cost ≤ T
  · have hn : ¬ HasLongTree T (fun i => (w i).val) := fun ⟨i,hi⟩ => (h i).not_gt hi
    simp [h, hn, F, keptAmplitude]
  · have hp : HasLongTree T (fun i => (w i).val) := by simpa [HasLongTree] using h
    simp [h, hp, F, keptAmplitude]

theorem suffix_remainder_isPolyFn {d m : ℕ} (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ)
    (n : ℕ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      (suffixCostCollision ε f n v - suffixCostCollision ε (shortInput T f) n v) i j) :=
  difference_poly (suffixCostCollision_isPolyFn ..) (suffixCostCollision_isPolyFn ..)

/-- Each oriented copy in the physical fourth Wick sum passes its suffix
budget and contains a tree of cost strictly above the short-input cutoff. -/
theorem suffix_remainder_fourth_eq_marked_wick {d m : ℕ} (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ)
    (n : ℕ) :
    (∫ v : Fin m → Fin d → ℝ,
      let A := suffixCostCollision ε f n v - suffixCostCollision ε (shortInput T f) n v
      ((A*A.transpose)^2).trace ∂gaussianSample d m) =
    ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*((n+1)+2)),
      if everySuffixFits ε d (alternatingFlip 2) X.trees ∧ EveryCopyLong T (alternatingFlip 2) X.trees
      then collisionFourthTerm d m C X else 0 := by
  let P := copySuffixFits (n:=n) ε d
  have hR (v : Fin m → Fin d → ℝ) :
      suffixCostCollision ε f n v - suffixCostCollision ε (shortInput T f) n v =
        ∑ b : Bool, keptSector (fun w => P w ∧ HasLongTree T w) f b v := by
    rw [suffix_eq_sum_kept, suffix_eq_sum_kept, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => kept_sector_sub_short P T f b v
  apply (kept_fourth_eq_wick _ f _ hR).trans
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro X _
  have he : everyKept (fun w => P w ∧ HasLongTree T w) (alternatingFlip 2) X.trees ↔
      everySuffixFits ε d (alternatingFlip 2) X.trees ∧ EveryCopyLong T (alternatingFlip 2) X.trees :=
    forall_and
  by_cases h : everyKept (fun w => P w ∧ HasLongTree T w) (alternatingFlip 2) X.trees
  · rw [ite_eq_left h, ite_eq_left (he.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]

end EllipsoidFitting.Roadmap.ProfileEscape
