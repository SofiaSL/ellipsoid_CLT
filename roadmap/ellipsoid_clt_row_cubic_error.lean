import roadmap.ellipsoid_clt_row_refined

/-!
# Sharper determinant and resolvent errors for the drift

For the mean decrement it was enough to bound the determinant tail
quadratically and the directional tail cubically. Keeping one more
term of each convergent discrepancy series gives the extra power of
the tilt required for the accumulated characteristic function.
-/

noncomputable section
open Real Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Spectral
open RowVariation

open private Spectral.defect_majorant Spectral.tilt_squared from roadmap.ellipsoid_clt_row_defect
open private Spectral.pure_defect from roadmap.ellipsoid_clt_row_resolvent

variable {d : ℕ} {D : ℕ → ℂ} {C y : ℝ} {U Y : CMat d}

/-! ## Third-order scalar defect in the logarithm -/

private theorem log_tail_two (h : DefectBound D C) (hy : |y| ≤ 1/256) :
    let t := (rescaleTilt y:ℂ)
    ‖defectLog D y - (t*D 1 + t^2*D 2/2)‖ ≤ 2*C*(128*|y|)^3 := by
  dsimp only
  have he := (h.log_summable hy).sum_add_tsum_nat_add 2
  rw [defectLog,← he]
  norm_num only [sum_range_succ,sum_range_zero,Nat.cast_zero,Nat.cast_one,zero_add,div_one,
    pow_one,add_sub_cancel_left,show (1:ℕ)+1 = 2 by decide,show (1:ℂ)+1 = 2 by norm_num]
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (C*(128*|y|)^3)
  refine le_trans (((summable_nat_add_iff 2).mpr (h.log_summable hy)).hasSum.norm_le_of_bounded hs
    (fun n => ?_)) (by ring_nf;exact le_rfl)
  rw [norm_div,← Nat.cast_add_one,Complex.norm_natCast,Nat.cast_add_one]
  exact (div_le_self (norm_nonneg _) (by simp;positivity)).trans (Spectral.defect_majorant hy h n 3)

theorem DefectBound.log_quadratic (h : DefectBound D C) (hy : |y| ≤ 1/256) :
    ‖defectLog D y - (y:ℂ)*D 1 - (y:ℂ)^2*D 2/2‖ ≤ 5000000*C*|y|^3 := by
  have hc := h.nonneg
  let t := (rescaleTilt y:ℂ)
  rw [sub_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (t*D 1+t^2*D 2/2) _).trans ?_
  rw [add_sub_add_comm,← sub_mul,← sub_div,← sub_mul]
  refine (add_le_add (log_tail_two h hy) (norm_add_le _ _)).trans ?_
  rw [norm_mul,norm_div,norm_mul,Complex.norm_ofNat]
  refine (add_le_add le_rfl (add_le_add
    (mul_le_mul (tilt_difference _) (h.2 1) (norm_nonneg _) (by positivity))
    (div_le_div_of_nonneg_right (mul_le_mul (Spectral.tilt_squared hy) (h.2 2)
      (norm_nonneg _) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)))).trans ?_
  linarith only [show 0 ≤ C*|y|^3 by positivity]

theorem pureTail_cubic (hs : U.IsHermitian) (hu : ‖U‖ ≤ 4)
    (hy : |y| ≤ 1/256) (h : DefectBound (traceDefect U) C) :
    ‖pureTail ((y:ℂ) • U) ((y:ℂ)^2)‖ ≤ 300000000*C*|y|^3 := by
  have hc := h.nonneg
  have hv := pow_le_pow_of_le_one (abs_nonneg y) (show |y| ≤ 1 by linarith) (show 3 ≤ (4:ℕ) by decide)
  rw [Spectral.pure_defect hs hu hy h]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (h.log_quadratic hy) (norm_mul_le _ _))) (norm_mul_le _ _)).trans ?_)
  rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)))
    (mul_le_mul hv (norm_sub_le _ _) (norm_nonneg _) (by positivity))).trans ?_
  simp only [norm_div,Complex.norm_ofNat]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (h.2 1) (div_le_div_of_nonneg_right (h.2 3) (by norm_num : (0:ℝ) ≤ 3))) (by positivity)))
    (mul_le_mul_of_nonneg_left (add_le_add (h.2 2)
      (div_le_div_of_nonneg_right (h.2 4) (by norm_num : (0:ℝ) ≤ 4))) (by positivity))).trans ?_
  linarith only [show 0 ≤ C*|y|^3 by positivity]

/-! ## Fourth-order defect for the directional resolvent -/

private theorem tilt_precise (hy : |y| ≤ 1/256) :
    let t := (rescaleTilt y:ℂ)
    ‖t-(y-(y:ℂ)^3)‖ ≤ |y|^4 ∧ ‖t^2-(y:ℂ)^2‖ ≤ 2*|y|^4 ∧
      ‖t^3-(y:ℂ)^3‖ ≤ 3*|y|^4 := by
  let t := (rescaleTilt y:ℂ)
  have ht : ‖t‖ ≤ |y| := by
    unfold t
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact rescaleTilt_bound _
  have hl : |y| ≤ 1 := by linarith
  have h2 : ‖t^2-(y:ℂ)^2‖ ≤ 2*|y|^4 := by
    rw [sq_sub_sq,norm_mul]
    refine (mul_le_mul ((norm_add_le _ _).trans (add_le_add ht
      (show ‖(y:ℂ)‖ ≤ |y| by simp))) (tilt_difference _) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  refine ⟨?_,h2,?_⟩
  · rw [← Complex.ofReal_pow,← Complex.ofReal_sub,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,show rescaleTilt y - (y-y^3) = y^5/(1+y^2) by
        unfold rescaleTilt; field_simp;ring,abs_div,abs_pow,
      abs_of_pos (by positivity : 0 < 1+y^2)]
    exact (div_le_self (by positivity) (by linarith [sq_nonneg y])).trans
      (pow_le_pow_of_le_one (abs_nonneg _) hl (by decide))
  rw [show t^3-(y:ℂ)^3 = t*(t^2-(y:ℂ)^2)+(t-y)*(y:ℂ)^2 by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real y,Real.norm_eq_abs y]
  refine (add_le_add (mul_le_mul (ht.trans hl) h2 (norm_nonneg _) zero_le_one)
    (mul_le_mul_of_nonneg_right (tilt_difference _) (sq_nonneg _))).trans ?_
  linarith only [pow_le_pow_of_le_one (abs_nonneg _) hl (show 4 ≤ (5:ℕ) by decide)]

private theorem series_tail_three (h : DefectBound D C) (hy : |y| ≤ 1/256) :
    let t := (rescaleTilt y:ℂ)
    ‖defectSeries D y - (t*D 1 + t^2*D 2 + t^3*D 3)‖ ≤ 2*C*(128*|y|)^4 := by
  dsimp only
  let f := fun n : ℕ => (rescaleTilt y:ℂ)^n * D n
  have hf : Summable f := h.summable hy
  rw [defectSeries,← hf.sum_add_tsum_nat_add 4]
  simp only [sum_range_succ,sum_range_zero,zero_add,f,pow_zero,one_mul,h.1,pow_one,add_sub_cancel_left]
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (C*(128*|y|)^4)
  exact (((summable_nat_add_iff 4).mpr hf).hasSum.norm_le_of_bounded hs
    (fun n => Spectral.defect_majorant hy h n 4)).trans_eq (by ring)

theorem DefectBound.series_cubic (h : DefectBound D C) (hy : |y| ≤ 1/256) :
    ‖defectSeries D y - (((y:ℂ)-(y:ℂ)^3)*D 1 + (y:ℂ)^2*D 2 + (y:ℂ)^3*D 3)‖ ≤
      600000000*C*|y|^4 := by
  have hc := h.nonneg
  let t := (rescaleTilt y:ℂ)
  obtain ⟨ha,hb,hd⟩ := tilt_precise hy
  refine (norm_sub_le_norm_sub_add_norm_sub _ (t*D 1+t^2*D 2+t^3*D 3) _).trans ?_
  rw [add_sub_add_comm,add_sub_add_comm,← sub_mul,← sub_mul,← sub_mul]
  refine (add_le_add (series_tail_three h hy) ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl))).trans ?_
  simp only [norm_mul]
  refine (add_le_add le_rfl (add_le_add (add_le_add
    (mul_le_mul ha (h.2 1) (norm_nonneg _) (by positivity))
    (mul_le_mul hb (h.2 2) (norm_nonneg _) (by positivity)))
    (mul_le_mul hd (h.2 3) (norm_nonneg _) (by positivity)))).trans ?_
  linarith only [show 0 ≤ C*|y|^4 by positivity]

theorem DefectBound.resolvent_fourth (h : DefectBound D C) (hy : |y| ≤ 1/256) :
    ‖defectSeries D y / (1+(y:ℂ)^2) - ((y:ℂ)*D 1 + (y:ℂ)^2*D 2 +
      (y:ℂ)^3*(D 3 - 2*D 1))‖ ≤ 700000000*C*|y|^4 := by
  have hc := h.nonneg
  let P := ((y:ℂ)-(y:ℂ)^3)*D 1 + (y:ℂ)^2*D 2 + (y:ℂ)^3*D 3
  have hn : 1+(y:ℂ)^2 ≠ 0 := by exact_mod_cast (show 1+y^2 ≠ 0 by positivity)
  have hv : ‖(1+(y:ℂ)^2)‖ ≥ 1 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith [sq_nonneg y]
  have he : defectSeries D y / (1+(y:ℂ)^2) - ((y:ℂ)*D 1 + (y:ℂ)^2*D 2 +
      (y:ℂ)^3*(D 3 - 2*D 1)) =
      ((defectSeries D y-P) - (y:ℂ)^4*(D 2+y*(D 3-2*D 1)))/(1+(y:ℂ)^2) := by
    unfold P
    field_simp
    ring
  rw [he,norm_div]
  refine (div_le_self (norm_nonneg _) hv).trans ((norm_sub_le _ _).trans
    ((add_le_add (h.series_cubic hy) (norm_mul_le _ _)).trans ?_))
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (h.2 2)
    ((mul_le_of_le_one_left (norm_nonneg _) (show |y| ≤ 1 by linarith)).trans (norm_sub_le _ _)))
    (by positivity))).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  linarith only [mul_le_mul_of_nonneg_left (h.2 1) (show 0 ≤ |y|^4 by positivity),
    mul_le_mul_of_nonneg_left (h.2 3) (show 0 ≤ |y|^4 by positivity),
    show 0 ≤ C*|y|^4 by positivity]

theorem resolventRemainder_fourth (Y : CMat d) (hu : ‖U‖ ≤ 4)
    (hy : |y| ≤ 1/256) (h : DefectBound (testDefect U Y) C) :
    ‖(Y*resolventRemainder ((y:ℂ) • U) ((y:ℂ)^2)).trace‖ ≤ 700000000*C*|y|^4 := by
  apply le_trans _ (h.resolvent_fourth hy)
  apply le_of_eq
  congr 1
  rw [resolventRemainder,← probeShift,Matrix.mul_sub,trace_sub,inverse_defect Y hu hy h,
    testDefect_first,testDefect_second,testDefect_third]
  simp only [Matrix.mul_add,Matrix.mul_sub,smul_pow,Matrix.mul_smul,
    Matrix.mul_one,trace_add,trace_sub,trace_smul,smul_eq_mul]
  ring

end EllipsoidFitting.CriticalCLT.Spectral
