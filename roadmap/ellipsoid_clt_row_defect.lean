import roadmap.ellipsoid_clt_row_catalan

/-!
# Analytic tails from an exponential moment discrepancy

Separate out the pure semicircle moments before expanding in the tilt.
The trace error starts quadratically after its odd term is removed. For
a direction tested against the inverse precision it starts cubically
after removal of the linear and quadratic terms.
-/

noncomputable section
open Real Finset
namespace EllipsoidFitting.CriticalCLT.Spectral
open Graph.OriginalEstimatesProof

variable {D : ℕ → ℂ} {C y : ℝ}

/-! ## Geometric majorants -/

def DefectBound (D : ℕ → ℂ) (C : ℝ) : Prop :=
  D 0 = 0 ∧ ∀ n : ℕ, ‖D n‖ ≤ C*128^n

theorem DefectBound.nonneg (h : DefectBound D C) : 0 ≤ C := by
  simpa [h.1] using h.2 0

def defectSeries (D : ℕ → ℂ) (y : ℝ) :=
  ∑' n : ℕ, (rescaleTilt y:ℂ)^n * D n

def defectLog (D : ℕ → ℂ) (y : ℝ) :=
  ∑' n : ℕ, (rescaleTilt y:ℂ)^(n+1) * D (n+1) / ((n:ℂ)+1)

private theorem defect_majorant (hy : |y| ≤ 1/256) (h : DefectBound D C) (n k : ℕ) :
    ‖(rescaleTilt y:ℂ)^(n+k) * D (n+k)‖ ≤ C * (128*|y|)^k * (1/2:ℝ)^n := by
  have hc := h.nonneg
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (rescaleTilt_bound y) _)
    (h.2 _) (norm_nonneg _) (by positivity)).trans ?_
  rw [show |y|^(n+k) * (C*128^(n+k)) = C * (128*|y|)^k * (128*|y|)^n by
    rw [← mul_assoc, mul_comm _ C, mul_assoc, ← mul_pow, add_comm n k, pow_add]
    ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

theorem DefectBound.summable (h : DefectBound D C) (hy : |y| ≤ 1/256) :
    Summable fun n : ℕ => (rescaleTilt y:ℂ)^n * D n := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (C*(128*|y|)^0)
  exact hs.of_norm_bounded fun n => defect_majorant hy h n 0

theorem DefectBound.log_summable (h : DefectBound D C) (hy : |y| ≤ 1/256) :
    Summable fun n : ℕ => (rescaleTilt y:ℂ)^(n+1) * D (n+1) / ((n:ℂ)+1) := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (C*(128*|y|)^1)
  refine hs.of_norm_bounded fun n => ?_
  rw [norm_div,← Nat.cast_add_one,Complex.norm_natCast,Nat.cast_add_one]
  exact (div_le_self (norm_nonneg _) (by simp)).trans (defect_majorant hy h n 1)

theorem DefectBound.series_norm (h : DefectBound D C) (hy : |y| ≤ 1/256) :
    ‖defectSeries D y‖ ≤ 2*C := by
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (C*(128*|y|)^0)
  exact ((h.summable hy).hasSum.norm_le_of_bounded hs
    (fun n => defect_majorant hy h n 0)).trans_eq (by ring)

private theorem series_tail (h : DefectBound D C) (hy : |y| ≤ 1/256) :
    ‖defectSeries D y - ((rescaleTilt y:ℂ)*D 1 + (rescaleTilt y:ℂ)^2*D 2)‖ ≤
      2*C*(128*|y|)^3 := by
  let f := fun n : ℕ => (rescaleTilt y:ℂ)^n * D n
  have hf : Summable f := h.summable hy
  have he : defectSeries D y - ((rescaleTilt y:ℂ)*D 1 + (rescaleTilt y:ℂ)^2*D 2) =
      ∑' n, f (n+3) := by
    rw [defectSeries,← hf.sum_add_tsum_nat_add 3]
    simp [sum_range_succ,f,h.1]
  rw [he]
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (C*(128*|y|)^3)
  exact (((summable_nat_add_iff 3).mpr hf).hasSum.norm_le_of_bounded hs
    (fun n => defect_majorant hy h n 3)).trans_eq (by ring)

private theorem log_tail (h : DefectBound D C) (hy : |y| ≤ 1/256) :
    ‖defectLog D y - (rescaleTilt y:ℂ)*D 1‖ ≤ 2*C*(128*|y|)^2 := by
  have he := (h.log_summable hy).tsum_eq_zero_add
  rw [defectLog,he]
  simp only [Nat.cast_zero,zero_add,div_one,pow_one,add_sub_cancel_left]
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (C*(128*|y|)^2)
  refine le_trans (((summable_nat_add_iff 1).mpr (h.log_summable hy)).hasSum.norm_le_of_bounded hs
    (fun n => ?_)) (by ring_nf;exact le_rfl)
  rw [norm_div,← Nat.cast_add_one,Complex.norm_natCast,Nat.cast_add_one]
  exact (div_le_self (norm_nonneg _) (by simp;positivity)).trans (defect_majorant hy h n 2)

/-! ## Replacing the rescaled tilt by the original tilt -/

theorem tilt_difference (y : ℝ) : ‖(rescaleTilt y:ℂ) - y‖ ≤ |y|^3 := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    show rescaleTilt y - y = -(y^3)/(1+y^2) by unfold rescaleTilt;field_simp;ring,
    abs_div,abs_neg,abs_pow,abs_of_pos (by positivity : 0 < 1+y^2)]
  exact div_le_self (by positivity) (by linarith [sq_nonneg y])

private theorem tilt_squared (hy : |y| ≤ 1/256) :
    ‖(rescaleTilt y:ℂ)^2 - (y:ℂ)^2‖ ≤ 2*|y|^3 := by
  rw [sq_sub_sq,norm_mul]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans
    (mul_le_mul ?_ (tilt_difference _) (norm_nonneg _) (by norm_num))
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [rescaleTilt_bound y]

theorem DefectBound.log_linear (h : DefectBound D C) (hy : |y| ≤ 1/256) :
    ‖defectLog D y - (y:ℂ)*D 1‖ ≤ 40000*C*|y|^2 := by
  have hc := h.nonneg
  have hh : |y|^3 ≤ |y|^2 := pow_le_pow_of_le_one (abs_nonneg _) (by linarith) (by decide)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((rescaleTilt y:ℂ)*D 1) _).trans ?_
  rw [← sub_mul,norm_mul]
  exact (add_le_add (log_tail h hy)
    (mul_le_mul ((tilt_difference _).trans hh) (h.2 _) (norm_nonneg _) (by positivity))).trans
      (by linarith only [show 0 ≤ C*|y|^2 by positivity])

theorem DefectBound.series_quadratic (h : DefectBound D C) (hy : |y| ≤ 1/256) :
    ‖defectSeries D y - ((y:ℂ)*D 1 + (y:ℂ)^2*D 2)‖ ≤ 5000000*C*|y|^3 := by
  have hc := h.nonneg
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((rescaleTilt y:ℂ)*D 1 + (rescaleTilt y:ℂ)^2*D 2)
    _).trans ?_
  rw [add_sub_add_comm,← sub_mul,← sub_mul]
  refine (add_le_add (series_tail h hy) ((norm_add_le _ _).trans (b := _) (c := |y|^3*(C*128^1)+2*|y|^3*(C*128^2)) ?_)).trans ?_
  · rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (tilt_difference _) (h.2 _) (norm_nonneg _) (by positivity))
      (mul_le_mul (tilt_squared hy) (h.2 _) (norm_nonneg _) (by positivity))
  linarith only [show 0 ≤ C*|y|^3 by positivity]



theorem DefectBound.resolvent_cubic (h : DefectBound D C) (hy : |y| ≤ 1/256) :
    ‖defectSeries D y / (1+(y:ℂ)^2) - ((y:ℂ)*D 1 + (y:ℂ)^2*D 2 +
      (y:ℂ)^3*(D 3 - 2*D 1))‖ ≤ 10000000*C*|y|^3 := by
  have hc := h.nonneg
  let P := (y:ℂ)*D 1 + (y:ℂ)^2*D 2
  have hn : 1+(y:ℂ)^2 ≠ 0 := by exact_mod_cast (show 1+y^2 ≠ 0 by positivity)
  have hv : ‖(1+(y:ℂ)^2)‖ ≥ 1 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith [sq_nonneg y]
  have hp : ‖(y:ℂ)^2*P‖ ≤ 17000*C*|y|^3 := by
    unfold P
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    have hh : |y|^2 ≤ |y| := by nlinarith [abs_nonneg y]
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (h.2 1) (abs_nonneg _))
      (mul_le_mul hh (h.2 2) (norm_nonneg _) (abs_nonneg _))) (by positivity)).trans ?_
    linarith only [show 0 ≤ C*|y|^3 by positivity]
  have he : defectSeries D y / (1+(y:ℂ)^2) - (P + (y:ℂ)^3*(D 3 - 2*D 1)) =
      ((defectSeries D y-P) - (y:ℂ)^2*P)/(1+(y:ℂ)^2) - (y:ℂ)^3*(D 3 - 2*D 1) := by
    field_simp
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add ((div_le_self (norm_nonneg _) hv).trans ((norm_sub_le _ _).trans
    (add_le_add (h.series_quadratic hy) hp)))
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity))).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (h.2 3)
    (mul_le_mul_of_nonneg_left (h.2 1) (by norm_num : (0:ℝ) ≤ 2))) (by positivity))).trans ?_
  linarith only [show 0 ≤ C*|y|^3 by positivity]

end EllipsoidFitting.CriticalCLT.Spectral
