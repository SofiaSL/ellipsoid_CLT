import roadmap.ellipsoid_clt_row_traces

/-!
# Exact semicircle cancellations in the row resolvent and determinant

The Catalan convolution determines the resolvent on a neighborhood
of the origin. Integrating its derivative gives the exact logarithmic
identity. The identities hold for either sign of the tilt.
-/

noncomputable section
open Real Set Finset
namespace EllipsoidFitting.CriticalCLT.Spectral
open Graph.OriginalEstimatesProof

/-! ## The generating function from the convolution recursion -/

def rescaleTilt (y : ℝ) := y/(1+y^2)

def momentSeries (t : ℝ) := ∑' n : ℕ, t^n * unitSemicircleMoment n

def momentLog (t : ℝ) :=
  ∑' n : ℕ, t^(n+1) * unitSemicircleMoment (n+1) / ((n:ℝ)+1)

private def momentDeriv (t : ℝ) := ∑' n : ℕ, t^n * unitSemicircleMoment (n+1)

theorem rescaleTilt_bound (y : ℝ) : |rescaleTilt y| ≤ |y| := by
  rw [rescaleTilt,abs_div,abs_of_pos (by positivity : 0 < 1+y^2)]
  exact div_le_self (by positivity) (by linarith [sq_nonneg y])

theorem semicircle_zero : unitSemicircleMoment 0 = 1 := by
  simpa only [Nat.mul_zero,catalan_zero,Nat.cast_one] using unitSemicircleMoment_even 0

theorem semicircle_first : unitSemicircleMoment 1 = 0 := by
  simpa using GOE.semicircle_recursion 0

private theorem moment_majorant {t : ℝ} (ht : |t| ≤ 1/64) (n k : ℕ) :
    ‖t^n * unitSemicircleMoment (n+k)‖ ≤ 32^k * (1/2:ℝ)^n := by
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht _) (reference_power _)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add,← mul_assoc,← mul_pow]
  norm_num
  ring

private theorem moment_norm_summable {t : ℝ} (ht : |t| ≤ 1/64) (k : ℕ) :
    Summable fun n : ℕ => ‖t^n * unitSemicircleMoment (n+k)‖ :=
  Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => moment_majorant ht n k)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (32^k))

theorem moment_summable {t : ℝ} (ht : |t| ≤ 1/64) :
    Summable fun n : ℕ => t^n * unitSemicircleMoment n :=
  (moment_norm_summable ht 0).of_norm

private theorem moment_bound {t : ℝ} (ht : |t| ≤ 1/64) : |momentSeries t| ≤ 2 := by
  rw [← Real.norm_eq_abs,momentSeries]
  have h := moment_norm_summable ht 0
  refine (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum (fun n => moment_majorant ht n 0)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (32^0))).trans_eq ?_)
  simp only [pow_zero,one_mul,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  norm_num

private theorem moment_shift {t : ℝ} (ht : |t| ≤ 1/64) :
    momentSeries t = 1 + t*momentDeriv t := by
  rw [momentSeries,(moment_summable ht).tsum_eq_zero_add,semicircle_zero,
    pow_zero,one_mul,momentDeriv,← tsum_mul_left]
  simp only [pow_succ',mul_assoc]

private theorem moment_convolution {t : ℝ} (ht : |t| ≤ 1/64) :
    momentDeriv t = t*momentSeries t^2 := by
  have h := moment_norm_summable ht 0
  simp only [Nat.add_zero] at h
  rw [momentDeriv,(moment_norm_summable ht 1).of_norm.tsum_eq_zero_add,zero_add,
    semicircle_first,mul_zero,zero_add,momentSeries,sq,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h h,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [GOE.semicircle_recursion (n+1),Nat.add_sub_cancel]
  simp only [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have he : t^(n+1) = t*t^k*t^(n-k) := by
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le (show k ≤ n by simpa using mem_range.mp hk),pow_succ']
  rw [he]
  ring

/-- The unit-variance semicircle resolvent exactly cancels the scalar
precision shift. -/
theorem momentSeries_rescale {y : ℝ} (hy : |y| ≤ 1/64) :
    momentSeries (rescaleTilt y) = 1+y^2 := by
  let t := rescaleTilt y
  have ht : |t| ≤ 1/64 := (rescaleTilt_bound _).trans hy
  have ha : momentSeries t = 1+t^2*momentSeries t^2 := by
    refine (moment_shift ht).trans ?_
    rw [moment_convolution ht]
    ring
  have hb : 1+y^2 = 1+t^2*(1+y^2)^2 := by
    unfold t rescaleTilt
    field_simp
  have hc : (momentSeries t-(1+y^2))*(1-t^2*(momentSeries t+(1+y^2))) = 0 := by
    linarith only [ha,hb]
  rcases mul_eq_zero.mp hc with h|h
  · exact sub_eq_zero.mp h
  have ht' := pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at ht' hy'
  have hm := (abs_le.mp (moment_bound ht)).2
  nlinarith only [h,ht',mul_le_mul_of_nonneg_left (show momentSeries t+(1+y^2) ≤ 4 by linarith)
    (sq_nonneg t)]

/-! ## Integrating the logarithmic derivative -/

private theorem log_deriv {t : ℝ} (ht : |t| < 1/64) :
    HasDerivAt momentLog (momentDeriv t) t := by
  let f := fun (n : ℕ) (u : ℝ) => u^(n+1) * unitSemicircleMoment (n+1) / ((n:ℝ)+1)
  let g := fun (n : ℕ) (u : ℝ) => u^n * unitSemicircleMoment (n+1)
  have hg (n : ℕ) (y : ℝ) (_ : y ∈ Set.Ioo (-(1/64)) (1/64)) : HasDerivAt (f n) (g n y) y := by
    have h := (((hasDerivAt_id' y).pow (n+1)).mul_const (unitSemicircleMoment (n+1))).div_const ((n:ℝ)+1)
    unfold f g
    convert h using 1
    push_cast
    field_simp
  have hu : Summable (fun n : ℕ => (32:ℝ)^1*(1/2)^n) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have hh := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg
    (fun n _ hy => moment_majorant (abs_lt.mpr hy).le n 1)
    (by norm_num : (0:ℝ) ∈ Set.Ioo (-(1/64)) (1/64)) (by simp [f]) (abs_lt.mp ht)
  exact hh

private theorem log_rescale_deriv {y : ℝ} (hy : |y| < 1/64) :
    HasDerivAt (fun u => momentLog (rescaleTilt u) - Real.log (1+u^2) + u^2/2) 0 y := by
  have ht := (rescaleTilt_bound _).trans_lt hy
  have hn : 1+y^2 ≠ 0 := by positivity
  have hs := ((hasDerivAt_id' y).pow 2).const_add (1:ℝ)
  have hr := (hasDerivAt_id' y).div hs hn
  have hl := (log_deriv ht).comp y hr
  convert (hl.sub (hs.log hn)).add (((hasDerivAt_id' y).pow 2).div_const 2) using 1
  · rfl
  rw [moment_convolution ht.le,momentSeries_rescale hy.le]
  unfold rescaleTilt
  norm_num
  field_simp
  ring

/-- The shifted log determinant of the unit-variance semicircle is
quadratic exactly, so its terms of degree three and higher vanish.
Paper: Successive sections, Section 3, pure-probe part of equation (6). -/
theorem momentLog_rescale {y : ℝ} (hy : |y| < 1/64) :
    momentLog (rescaleTilt y) = Real.log (1+y^2) - y^2/2 := by
  let F := fun u => momentLog (rescaleTilt u) - Real.log (1+u^2) + u^2/2
  have h (u : ℝ) (hu : u ∈ Set.Ioo (-(1/64)) (1/64)) : HasDerivAt F 0 u :=
    log_rescale_deriv (abs_lt.mpr hu)
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (show DifferentiableOn ℝ F (Ioo (-(1/64)) (1/64)) from fun u hu =>
      (h u hu).differentiableAt.differentiableWithinAt) (fun u hu => (h u hu).deriv)
    (abs_lt.mp hy) (by norm_num : (0:ℝ) ∈ Set.Ioo (-(1/64)) (1/64))
  have hz : F 0 = 0 := by simp [F,rescaleTilt,momentLog]
  rw [hz] at he
  unfold F at he
  linarith

end EllipsoidFitting.CriticalCLT.Spectral
