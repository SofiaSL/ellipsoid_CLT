import roadmap.critical_stem_coefficients
import roadmap.critical_stem_normalization
import roadmap.critical_graph_row_moments

/-! # The maximal cost in the signed finite-label correction

On the bare-stem family, normalization of the row count separates the
retained words by cost. At fixed dimension all shorter words have
vanishing coefficients, and every mixed moment of normalized entries
has a finite limit.
-/

open MeasureTheory Filter Topology Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.Backtrack
open Quantitative EllipsoidFitting.Graph Graph.ProperRecursion Graph.OriginalEstimatesProof

noncomputable def bareSampleFamily (d k D m : ℕ) :=
  retained (bareCoefficients (stemScale (2/(d : ℝ)^2) k m)) (k+1) D (k+1)

noncomputable def wordMultiplier {J k : ℕ} (d D : ℕ) (w : Fin J → Fin (k+1)) (m : ℕ) : ℝ :=
  ((stemScale (2/(d : ℝ)^2) k m)^J * (Real.sqrt (m : ℝ))^(bareWordCost w)) *
    (bareWordSign w * (HorizontalJoin.normTailCoefficient (aspect d m)
      (bareSampleFamily d k D m) (bareWordFrame w) d m - 1))

noncomputable def limitMultiplier (d j k : ℕ) : ℝ :=
  (Real.sqrt ((2/(d : ℝ)^2)^(k+1)))⁻¹^(j+1) *
    (bareWordSign (fun _ : Fin (j+1) => Fin.last k) *
      (Graph.finiteExtensionRatio d (2*((k+1)*(j+1))+1) (2*(k+1))-1))

theorem stemScale_pos {a : ℝ} (ha : 0 < a) (k : ℕ) {m : ℕ} (hm : 0 < m) :
    0 < stemScale a k m := by
  unfold stemScale
  exact inv_pos.mpr (mul_pos (pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)) _)
    (Real.sqrt_pos.mpr (stemPolynomial_pos ha k m)))

theorem bareSample_variance {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (k D : ℕ) :
    leadingVariance (aspect d m) (bareSampleFamily d k D m) = 1 := by
  let a := 2/(d : ℝ)^2
  have ha : 0 < a := by dsimp [a]; positivity
  have he : aspect d m = a*(m : ℝ) := by unfold aspect a; ring
  rw [bareSampleFamily,bare_variance (stemScale_pos ha k hm).ne',he]
  exact stem_variance_normalized ha k hm

private theorem actual_tail_limit {d : ℕ} (hd : 0 < d) (k D : ℕ) (ν : FramedShape) :
    Tendsto (fun m : ℕ => HorizontalJoin.normTailCoefficient (aspect d m) (bareSampleFamily d k D m) ν d m)
      atTop (𝓝 (Graph.finiteExtensionRatio d ν.toShape.circles (2*(k+1)))) := by
  let a := 2/(d : ℝ)^2
  have ha : 0 < a := by dsimp [a]; positivity
  apply (stem_extension_limit ha k d ν.toShape.squares ν.toShape.circles).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  symm
  rw [bareSampleFamily,bare_tail_coefficient (stemScale_pos ha k hm).ne']
  rw [show aspect d m = a*(m : ℝ) by unfold aspect a; ring]

theorem wordMultiplier_tendsto {d : ℕ} (hd : 0 < d) (D j k : ℕ) (w : Fin (j+1) → Fin (k+1)) :
    Tendsto (wordMultiplier d D w) atTop
      (𝓝 (if w = (fun _ => Fin.last k) then limitMultiplier d j k else 0)) := by
  let a := 2/(d : ℝ)^2
  have ha : 0 < a := by dsimp [a]; positivity
  have ht := (stem_word_scale_limit ha k (j+1) (bareWordCost w) (bareWordCost_le w)).mul
    (((actual_tail_limit hd k D (bareWordFrame w)).sub_const 1).const_mul (bareWordSign w))
  change Tendsto (wordMultiplier d D w) atTop (𝓝
    ((if bareWordCost w = (k+1)*(j+1) then (Real.sqrt (a^(k+1)))⁻¹^(j+1) else 0) *
    (bareWordSign w * (Graph.finiteExtensionRatio d (bareWordFrame w).toShape.circles (2*(k+1))-1)))) at ht
  by_cases he : w = (fun _ => Fin.last k)
  · have hc := (bareWordCost_eq_iff w).mpr he
    have hcols := (bareWord_geometry (Nat.succ_pos j) w).2.2.2
    rw [if_pos hc,hcols,hc] at ht
    rw [if_pos he,he]
    rw [he] at ht
    exact ht
  · have hc : bareWordCost w ≠ (k+1)*(j+1) := fun h => he ((bareWordCost_eq_iff w).mp h)
    rw [if_neg hc,zero_mul] at ht
    rw [if_neg he]
    exact ht

noncomputable def normalizedWord {J k d m : ℕ} (w : Fin J → Fin (k+1))
    (l r : Fin d) (x : Fin m → Fin d → ℝ) : ℝ :=
  (bareWordFrame w).toShape.matrix x l r / (Real.sqrt (m : ℝ))^(bareWordCost w)

theorem correction_entry_normalized {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (D j k : ℕ)
    (x : Fin m → Fin d → ℝ) (l r : Fin d) :
    HorizontalJoin.backtrackNormCorrection (bareSampleFamily d k D m) (j+2) x l r =
      ∑ w : Fin (j+1) → Fin (k+1), wordMultiplier d D w m * normalizedWord w l r x := by
  let a := 2/(d : ℝ)^2
  have ha : 0 < a := by dsimp [a]; positivity
  have hγ : (m : ℝ)/(d : ℝ)^2 = aspect d m / 2 := by unfold aspect; ring
  rw [bareSampleFamily,bare_correction_expansion (stemScale_pos ha k hm).ne' k D j hd hm hγ]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro w _
  dsimp only [wordMultiplier,normalizedWord,bareSampleFamily]
  field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm : 0 < (m : ℝ))).ne']
  <;> ring

theorem normalized_word_poly {J k d m : ℕ} (w : Fin J → Fin (k+1)) (l r : Fin d) :
    IsPolyFn (fun x : Fin m → Fin d → ℝ => normalizedWord w l r x) := by
  simpa only [normalizedWord,div_eq_inv_mul] using
    ((bareWordFrame w).toShape.matrix_isPolyFn (m:=m) l r).smul ((Real.sqrt (m : ℝ))^(bareWordCost w))⁻¹

theorem fixed_mixed_limit {H : Type*} [Fintype H] {J k d : ℕ} (hJ : 0 < J)
    (w : H → Fin J → Fin (k+1)) (l r : H → Fin d) :
    ∃ C : ℝ, Tendsto (fun m : ℕ => ∫ x : Fin m → Fin d → ℝ,
      ∏ t, normalizedWord (w t) (l t) (r t) x ∂gaussianSample d m) atTop (𝓝 C) := by
  classical
  let τ := fun t => (bareWordFrame (w t)).toShape
  obtain ⟨C,hC⟩ := RowMoments.gaussian_graph_word_moment_limit τ l r
    (fun t => (bareWord_geometry hJ (w t)).1) (fun t => (bareWord_geometry hJ (w t)).2.1)
  refine ⟨C,hC.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  simp only [normalizedWord,Finset.prod_div_distrib, integral_div]
  have hc (t : H) : (τ t).squares = bareWordCost (w t) := (bareWord_geometry hJ (w t)).2.2.1
  simp only [hc]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg m)]
  congr 1
  push_cast
  ring


end EllipsoidFitting.Roadmap.Backtrack
