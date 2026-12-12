import roadmap.ellipsoid_clt_row_defect

/-!
# Factoring the radial shift out of a matrix transform

In the unit-variance normalization the shifted precision factors
as (1 + y²) times a linear function of the rescaled tilt. This makes
the moment calculations valid at every finite dimension. The error
series involve only the differences from the semicircle moments.
-/

noncomputable section
open Real Matrix Set
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
namespace EllipsoidFitting.CriticalCLT.Spectral
open Graph.OriginalEstimatesProof RowVariation

variable {d : ℕ} {U : CMat d} {y C : ℝ}

/-! ## Two factorizations for the shifted probe -/

def probeShift (U : CMat d) (y : ℝ) := (y:ℂ) • U - (y:ℂ)^2 • (1:CMat d)

def traceDefect (U : CMat d) (n : ℕ) := (U^n).trace - (d:ℂ)*unitSemicircleMoment n

def testDefect (U Y : CMat d) (n : ℕ) := (Y*U^n).trace - Y.trace*unitSemicircleMoment n

theorem probeShift_factor (U : CMat d) (y : ℝ) :
    1 - probeShift U y = (1+(y:ℂ)^2) • (1 - (rescaleTilt y:ℂ) • U) := by
  have ht : (1+(y:ℂ)^2) * rescaleTilt y = y := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by unfold rescaleTilt;field_simp)
  rw [smul_sub,smul_smul,ht,add_smul,one_smul,probeShift]
  abel

theorem rescaled_bound (hu : ‖U‖ ≤ 4) (hy : |y| ≤ 1/256) :
    ‖(rescaleTilt y:ℂ) • U‖ < 1/2 := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul ((rescaleTilt_bound _).trans hy) hu (norm_nonneg _) (by positivity)).trans_lt
    (by norm_num)

theorem probeShift_norm (hu : ‖U‖ ≤ 4) (hy : |y| ≤ 1/256) : ‖probeShift U y‖ ≤ 5*|y| := by
  have h1 : ‖(1:CMat d)‖ ≤ 1 := by
    rw [show (1:CMat d) = Matrix.diagonal (fun _ => (1:ℂ)) from rfl,Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg zero_le_one]
    simp
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))).trans ?_
  nlinarith [abs_nonneg y]

theorem probeShift_small (hu : ‖U‖ ≤ 4) (hy : |y| ≤ 1/256) : ‖probeShift U y‖ < 1/2 :=
  (probeShift_norm hu hy).trans_lt (by linarith)

theorem inverse_factor (hu : ‖U‖ ≤ 4) (hy : |y| ≤ 1/256) :
    (∑' n : ℕ, (probeShift U y)^n) = (1+(y:ℂ)^2)⁻¹ •
      (∑' n : ℕ, ((rescaleTilt y:ℂ) • U)^n) := by
  have hn : 1+(y:ℂ)^2 ≠ 0 := by exact_mod_cast (show 1+y^2 ≠ 0 by positivity)
  have h := mul_neg_geom_series (probeShift U y)
    ((probeShift_small hu hy).trans (by norm_num))
  rw [probeShift_factor,Matrix.smul_mul] at h
  have hr := geom_series_mul_neg ((rescaleTilt y:ℂ) • U)
    ((rescaled_bound hu hy).trans (by norm_num))
  apply (smul_right_injective _ hn)
  dsimp only
  rw [smul_inv_smul₀ hn]
  calc
    _ = (∑' n : ℕ, ((rescaleTilt y:ℂ) • U)^n) *
        ((1+(y:ℂ)^2) • ((1 - (rescaleTilt y:ℂ) • U) * ∑' n : ℕ, (probeShift U y)^n)) := by
      rw [Matrix.mul_smul,← Matrix.mul_assoc,hr,Matrix.one_mul]
    _ = _ := by rw [h,Matrix.mul_one]

private theorem traceSeries_real (h : U.IsHermitian) : (traceSeries U 1).im = 0 := by
  have hi (n : ℕ) : conj (U^n).trace = (U^n).trace := by
    change star (U^n).trace = _
    rw [← Matrix.trace_conjTranspose,(h.pow n).eq]
  rw [← Complex.conj_eq_iff_im,traceSeries,Complex.conj_tsum]
  simp only [map_div₀,map_mul,map_pow,map_natCast,map_add,map_one,Complex.ofReal_one,hi]

theorem log_factor (hs : U.IsHermitian) (hu : ‖U‖ ≤ 4) (hy : |y| ≤ 1/256) :
    traceSeries (probeShift U y) 1 =
      traceSeries ((rescaleTilt y:ℂ) • U) 1 - (d:ℂ)*Real.log (1+y^2) := by
  let M := probeShift U y
  let N := (rescaleTilt y:ℂ) • U
  have hm : M.IsHermitian := (hs.smul (by simp [IsSelfAdjoint])).sub
    (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hn : N.IsHermitian := hs.smul (by simp [IsSelfAdjoint])
  have ha := traceSeries_exp_det M (probeShift_small hu hy) (by norm_num : (1:ℝ) ∈ Ioo (-2) 2)
  have hb := traceSeries_exp_det N (rescaled_bound hu hy) (by norm_num : (1:ℝ) ∈ Ioo (-2) 2)
  simp only [Complex.ofReal_one,one_smul] at ha hb
  rw [show 1-M = (1+(y:ℂ)^2) • (1-N) from probeShift_factor _ _,Matrix.det_smul,Fintype.card_fin,
    ← mul_assoc] at ha
  have hx : (1-N).det ≠ 0 := right_ne_zero_of_mul_eq_one hb
  have he := mul_right_cancel₀ hx (ha.trans hb.symm)
  apply eq_sub_iff_add_eq.mpr
  have him : (traceSeries M 1 + (d:ℂ)*Real.log (1+y^2)).im = 0 := by
    simp [traceSeries_real hm]
  have hin := traceSeries_real hn
  apply Complex.exp_inj_of_neg_pi_lt_of_le_pi (by rw [him];linarith [Real.pi_pos])
    (by rw [him];exact Real.pi_pos.le) (by rw [hin];linarith [Real.pi_pos])
    (by rw [hin];exact Real.pi_pos.le)
  rw [Complex.exp_add,Complex.exp_nat_mul,← Complex.ofReal_exp,Real.exp_log (by positivity),
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]
  exact he

/-! ## Separating finite-dimensional discrepancies -/

private theorem log_summable {t : ℝ} (ht : |t| ≤ 1/64) :
    Summable fun n : ℕ => t^(n+1) * unitSemicircleMoment (n+1) / ((n:ℝ)+1) := by
  have hs := (summable_nat_add_iff 1).mpr (moment_summable ht)
  refine hs.norm.of_norm_bounded fun n => ?_
  rw [norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  exact div_le_self (by positivity) (by simp)

theorem traceSeries_defect (hs : U.IsHermitian) (hu : ‖U‖ ≤ 4)
    (hy : |y| ≤ 1/256) (h : DefectBound (traceDefect U) C) :
    traceSeries (probeShift U y) 1 = defectLog (traceDefect U) y - (d:ℂ)*(y:ℂ)^2/2 := by
  let t := rescaleTilt y
  have ht : |t| ≤ 1/64 := (rescaleTilt_bound y).trans (by linarith)
  have hm := (Complex.hasSum_ofReal.mpr (log_summable ht).hasSum).mul_left (d:ℂ)
  have he : traceSeries ((t:ℂ) • U) 1 =
      defectLog (traceDefect U) y + (d:ℂ)*momentLog t := by
    refine Eq.trans ?_ ((h.log_summable hy).hasSum.add hm).tsum_eq
    rw [traceSeries]
    refine tsum_congr fun n => ?_
    simp only [traceDefect,Complex.ofReal_one,one_pow,one_mul,smul_pow,trace_smul,smul_eq_mul,
      Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_pow,
      Complex.ofReal_mul,t]
    ring
  rw [log_factor hs hu hy,he,momentLog_rescale (hy.trans_lt (by norm_num)),
    Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_pow]
  ring

theorem inverse_defect (Y : CMat d) (hu : ‖U‖ ≤ 4)
    (hy : |y| ≤ 1/256) (h : DefectBound (testDefect U Y) C) :
    (Y*(∑' n : ℕ, (probeShift U y)^n)).trace =
      Y.trace + defectSeries (testDefect U Y) y / (1+(y:ℂ)^2) := by
  let t := rescaleTilt y
  have ht : |t| ≤ 1/64 := (rescaleTilt_bound y).trans (by linarith)
  have hm := (Complex.hasSum_ofReal.mpr (moment_summable ht).hasSum).mul_left Y.trace
  have hh := ((summable_geometric_of_norm_lt_one
    ((rescaled_bound hu hy).trans (by norm_num))).hasSum.mul_left Y).matrix_trace.tsum_eq
  have he : (Y*(∑' n : ℕ, ((t:ℂ) • U)^n)).trace =
      defectSeries (testDefect U Y) y + Y.trace*momentSeries t := by
    refine hh.symm.trans (Eq.trans ?_ ((h.summable hy).hasSum.add hm).tsum_eq)
    refine tsum_congr fun n => ?_
    simp only [testDefect,smul_pow,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.ofReal_mul,
      Complex.ofReal_pow,t]
    ring
  have hn : 1+(y:ℂ)^2 ≠ 0 := by exact_mod_cast (show 1+y^2 ≠ 0 by positivity)
  rw [inverse_factor hu hy,Matrix.mul_smul,trace_smul,smul_eq_mul,he,
    momentSeries_rescale (hy.trans (by norm_num)),Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_pow]
  field_simp
  ring


/-! ## Uniform matrix remainders for the expansion -/

theorem semicircle_second : unitSemicircleMoment 2 = 1 := by
  simpa [semicircle_zero] using GOE.semicircle_recursion 1

theorem semicircle_third : unitSemicircleMoment 3 = 0 := by
  simpa [Finset.sum_range_succ,semicircle_zero,semicircle_first] using GOE.semicircle_recursion 2

theorem semicircle_fourth : unitSemicircleMoment 4 = 2 := by
  have h := GOE.semicircle_recursion 3
  norm_num [Finset.sum_range_succ,semicircle_zero,semicircle_first,semicircle_second] at h
  exact h

theorem traceDefect_first (U : CMat d) : traceDefect U 1 = U.trace := by
  simp [traceDefect,semicircle_first]

theorem traceDefect_second (U : CMat d) : traceDefect U 2 = (U^2).trace - d := by
  simp [traceDefect,semicircle_second]

theorem traceDefect_third (U : CMat d) : traceDefect U 3 = (U^3).trace := by
  simp [traceDefect,semicircle_third]

theorem traceDefect_fourth (U : CMat d) : traceDefect U 4 = (U^4).trace - 2*d := by
  simp [traceDefect,semicircle_fourth,mul_comm]

theorem testDefect_first (U Y : CMat d) : testDefect U Y 1 = (Y*U).trace := by
  simp [testDefect,semicircle_first]

theorem testDefect_second (U Y : CMat d) :
    testDefect U Y 2 = (Y*U^2).trace - Y.trace := by
  simp [testDefect,semicircle_second]

theorem testDefect_third (U Y : CMat d) : testDefect U Y 3 = (Y*U^3).trace := by
  simp [testDefect,semicircle_third]

private theorem pure_defect (hs : U.IsHermitian) (hu : ‖U‖ ≤ 4)
    (hy : |y| ≤ 1/256) (h : DefectBound (traceDefect U) C) :
    let D := traceDefect U
    pureTail ((y:ℂ) • U) ((y:ℂ)^2) =
      (defectLog D y - (y:ℂ)*D 1) - (y:ℂ)^2*D 2/2 +
        (y:ℂ)^3*(D 1 - D 3/3) + (y:ℂ)^4*(D 2 - D 4/4) := by
  dsimp only
  rw [pureTail,← probeShift,traceSeries_defect hs hu hy h,traceQuartic,traceDefect_first,
    traceDefect_second,traceDefect_third,traceDefect_fourth]
  simp only [smul_pow,trace_smul,smul_eq_mul]
  ring

private theorem norm_div_natCast_le (z : ℂ) (n : ℕ) (hn : 1 ≤ n) : ‖z/n‖ ≤ ‖z‖ := by
  rw [norm_div,Complex.norm_natCast]
  exact div_le_self (norm_nonneg _) (by exact_mod_cast hn)

theorem pureTail_defect_bound (hs : U.IsHermitian) (hu : ‖U‖ ≤ 4)
    (hy : |y| ≤ 1/256) (h : DefectBound (traceDefect U) C) :
    ‖pureTail ((y:ℂ) • U) ((y:ℂ)^2)‖ ≤ 300000000*C*|y|^2 := by
  have hc := h.nonneg
  let D := traceDefect U
  have hb (n m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
      ‖(y:ℂ)^k*(D n - D m/m)‖ ≤ |y|^2*(C*128^n + C*128^m) := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (pow_le_pow_of_le_one (abs_nonneg _) (by linarith) hk)
      ((norm_sub_le _ _).trans (add_le_add (h.2 n) ((norm_div_natCast_le _ _ hm).trans (h.2 m))))
      (norm_nonneg _) (sq_nonneg _)
  have h2 : ‖(y:ℂ)^2 * D 2/2‖ ≤ |y|^2*(C*128^2) := by
    rw [norm_div,Complex.norm_ofNat]
    apply (div_le_self (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.2 2) (sq_nonneg _)
  have h3 := hb 1 3 3 (by decide) (by decide)
  have h4 := hb 2 4 4 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat] at h3 h4
  rw [pure_defect hs hu hy h]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (h.log_linear hy) h2)) h3)) h4).trans
    (by linarith only [show 0 ≤ C*|y|^2 by positivity]))

theorem resolventRemainder_defect_bound (Y : CMat d) (hu : ‖U‖ ≤ 4)
    (hy : |y| ≤ 1/256) (h : DefectBound (testDefect U Y) C) :
    ‖(Y*resolventRemainder ((y:ℂ) • U) ((y:ℂ)^2)).trace‖ ≤ 10000000*C*|y|^3 := by
  apply le_trans _ (h.resolvent_cubic hy)
  apply le_of_eq
  congr 1
  rw [resolventRemainder,← probeShift,Matrix.mul_sub,trace_sub,inverse_defect Y hu hy h,
    testDefect_first,testDefect_second,testDefect_third]
  simp only [Matrix.mul_add,Matrix.mul_sub,smul_pow,Matrix.mul_smul,
    Matrix.mul_one,trace_add,trace_sub,trace_smul,smul_eq_mul]
  ring

theorem inverse_trace_bound (hu : ‖U‖ ≤ 4) (hy : |y| ≤ 1/256)
    (h : DefectBound (traceDefect U) C) :
    ‖(∑' n : ℕ, (probeShift U y)^n).trace - d‖ ≤ 2*C := by
  have he : testDefect U 1 = traceDefect U := by
    ext n
    simp [testDefect,traceDefect]
  have hm := inverse_defect (1:CMat d) hu hy (he.symm ▸ h)
  rw [Matrix.one_mul,trace_one,Fintype.card_fin,he] at hm
  rw [hm,add_sub_cancel_left,norm_div]
  refine (div_le_self (norm_nonneg _) ?_).trans (h.series_norm hy)
  rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  linarith [sq_nonneg y]

end EllipsoidFitting.CriticalCLT.Spectral
