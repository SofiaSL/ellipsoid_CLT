import tighter.chi_square

/-!
# Weighted chi-square tails (Laurent–Massart) (worker A05)

For `g ~ stdGaussianPi k` and weights `a : Fin k → ℝ`, `S_a(g) = ∑ᵢ aᵢ (gᵢ² - 1)`.

* `weightedChiSq_upper_tail`: for any real weights with `∑ aᵢ² ≤ F²`, `|aᵢ| ≤ M`
  (`F, M > 0`): `P(S_a ≥ 2F√x + 2Mx) ≤ exp (-x)`;
* `weightedChiSq_lower_tail`: for `aᵢ ≥ 0`, `∑ aᵢ² ≤ F²`, `F > 0`: `P(S_a ≤ -2F√x) ≤ exp (-x)`;
* `weightedChiSq_two_sided`: `P(|S_a| ≥ 2F√x + 2Mx) ≤ 2 exp (-x)` (signed weights).

With `F = ‖a‖₂`, `M = ‖a‖_∞` these are the Laurent–Massart bounds (Lemma 1 of Laurent–Massart
2000); the signed upper tail uses `log (1 + y) ≥ y - y²/2` for the negative weights.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace EllipsoidFitting.TighterWindow

/-- `S_a(g) = ∑ᵢ aᵢ (gᵢ² - 1)`. -/
noncomputable def weightedChiSq {k : ℕ} (a : Fin k → ℝ) (g : Fin k → ℝ) : ℝ :=
  ∑ i, a i * (g i ^ 2 - 1)

theorem measurable_weightedChiSq {k : ℕ} (a : Fin k → ℝ) : Measurable (weightedChiSq a) := by
  unfold weightedChiSq; fun_prop

theorem weightedChiSq_neg {k : ℕ} (a : Fin k → ℝ) (g : Fin k → ℝ) :
    weightedChiSq (-a) g = -weightedChiSq a g := by
  unfold weightedChiSq; simp [Finset.sum_neg_distrib]

theorem exp_mul_weightedChiSq {k : ℕ} (a : Fin k → ℝ) (t : ℝ) (g : Fin k → ℝ) :
    exp (t * weightedChiSq a g) = ∏ i, (exp (-(t * a i)) * exp (t * a i * g i ^ 2)) := by
  rw [weightedChiSq, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.exp_add]; congr 1; ring

theorem integrable_exp_mul_weightedChiSq {k : ℕ} (a : Fin k → ℝ) {t : ℝ}
    (ht : ∀ i, t * a i < 1 / 2) :
    Integrable (fun g => exp (t * weightedChiSq a g)) (stdGaussianPi k) := by
  simp_rw [exp_mul_weightedChiSq]
  exact Integrable.fintype_prod (f := fun i x => exp (-(t * a i)) * exp (t * a i * x ^ 2))
    (fun i => (integrable_exp_mul_sq_std (ht i)).const_mul _)

theorem mgf_weightedChiSq {k : ℕ} (a : Fin k → ℝ) {t : ℝ} (ht : ∀ i, t * a i < 1 / 2) :
    mgf (weightedChiSq a) (stdGaussianPi k) t =
      ∏ i, (exp (-(t * a i)) * (√(1 - 2 * (t * a i)))⁻¹) := by
  unfold mgf
  simp_rw [exp_mul_weightedChiSq]
  rw [stdGaussianPi, integral_fintype_prod_eq_prod
    (fun i x => exp (-(t * a i)) * exp (t * a i * x ^ 2))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_exp_mul_sq_std (ht i)]

/-- `(√w)⁻¹ = exp (-(log w)/2)` for `w > 0`. -/
theorem inv_sqrt_eq_exp {w : ℝ} (hw : 0 < w) : (√w)⁻¹ = exp (-(Real.log w / 2)) := by
  rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hw]
  congr 2; ring

/-- One coordinate: for `z ≤ m`, `0 ≤ m < 1/2`, `exp (-z) (1-2z)^(-1/2) ≤ exp (z²/(1-2m))`. -/
theorem coord_mgf_bound {z m : ℝ} (hm : 0 ≤ m) (hm2 : 2 * m < 1) (hz : z ≤ m) :
    exp (-z) * (√(1 - 2 * z))⁻¹ ≤ exp (z ^ 2 / (1 - 2 * m)) := by
  have hw : 0 < 1 - 2 * z := by linarith
  have hd : 0 < 1 - 2 * m := by linarith
  rw [inv_sqrt_eq_exp hw, ← Real.exp_add, Real.exp_le_exp]
  rcases le_or_gt 0 z with hz0 | hz0
  · have hlog := neg_log_le_half_inv_sub hw (by linarith)
    have e : ((1 - 2 * z)⁻¹ - (1 - 2 * z)) / 4 = z + z ^ 2 / (1 - 2 * z) := by
      field_simp; ring
    have h2 : z ^ 2 / (1 - 2 * z) ≤ z ^ 2 / (1 - 2 * m) :=
      div_le_div_of_nonneg_left (sq_nonneg z) hd (by linarith)
    linarith
  · have hlog := sub_sq_div_two_le_log_one_add (y := -2 * z) (by linarith)
    have e : 1 + -2 * z = 1 - 2 * z := by ring
    rw [e] at hlog
    have h2 : z ^ 2 ≤ z ^ 2 / (1 - 2 * m) := by
      rw [le_div_iff₀ hd]; nlinarith [sq_nonneg z]
    nlinarith

/-- Product bound: if `t aᵢ ≤ m` for all `i`, then `mgf ≤ exp (t² ∑ aᵢ² / (1-2m))`. -/
theorem mgf_weightedChiSq_le {k : ℕ} (a : Fin k → ℝ) {t m : ℝ} (hm : 0 ≤ m) (hm2 : 2 * m < 1)
    (htm : ∀ i, t * a i ≤ m) :
    mgf (weightedChiSq a) (stdGaussianPi k) t ≤ exp (t ^ 2 * (∑ i, a i ^ 2) / (1 - 2 * m)) := by
  rw [mgf_weightedChiSq a (fun i => by linarith [htm i])]
  have : exp (t ^ 2 * (∑ i, a i ^ 2) / (1 - 2 * m)) = ∏ i, exp ((t * a i) ^ 2 / (1 - 2 * m)) := by
    rw [← Real.exp_sum]; congr 1
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => coord_mgf_bound hm hm2 (htm i))
  have : 0 < 1 - 2 * (t * a i) := by linarith [htm i]
  positivity

/-- **Laurent–Massart upper tail, signed weights.** -/
theorem weightedChiSq_upper_tail {k : ℕ} (a : Fin k → ℝ) {F M x : ℝ} (hF : 0 < F) (hM : 0 < M)
    (haF : ∑ i, a i ^ 2 ≤ F ^ 2) (haM : ∀ i, |a i| ≤ M) (hx : 0 ≤ x) :
    (stdGaussianPi k).real {g | 2 * F * √x + 2 * M * x ≤ weightedChiSq a g} ≤ exp (-x) := by
  rcases hx.eq_or_lt with hx0 | hx0
  · subst hx0; simp
  set s := √x with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hx0
  have hss : s ^ 2 = x := Real.sq_sqrt hx0.le
  set t := s / (F + 2 * M * s) with ht
  have hden : 0 < F + 2 * M * s := by positivity
  have ht0 : 0 ≤ t := by positivity
  set m := t * M with hmdef
  have hm0 : 0 ≤ m := by positivity
  have h1m : 1 - 2 * m = F / (F + 2 * M * s) := by
    rw [hmdef, ht]; field_simp; ring
  have hm2 : 2 * m < 1 := by
    have : 0 < F / (F + 2 * M * s) := by positivity
    linarith
  have htm : ∀ i, t * a i ≤ m := fun i => by
    rw [hmdef]; exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (haM i)) ht0
  have hint : Integrable (fun g => exp (t * weightedChiSq a g)) (stdGaussianPi k) :=
    integrable_exp_mul_weightedChiSq a (fun i => by linarith [htm i])
  refine (measure_ge_le_exp_mul_mgf _ ht0 hint).trans ?_
  refine (mul_le_mul_of_nonneg_left (mgf_weightedChiSq_le a hm0 hm2 htm)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hd : 0 < 1 - 2 * m := by linarith
  have hq : t ^ 2 * (∑ i, a i ^ 2) / (1 - 2 * m) ≤ t ^ 2 * F ^ 2 / (1 - 2 * m) := by
    apply div_le_div_of_nonneg_right _ hd.le
    exact mul_le_mul_of_nonneg_left haF (sq_nonneg t)
  have hfinal : -t * (2 * F * s + 2 * M * x) + t ^ 2 * F ^ 2 / (1 - 2 * m) = -x := by
    rw [h1m, ← hss, ht]
    field_simp
    ring
  linarith

/-- **Laurent–Massart lower tail, nonnegative weights.** -/
theorem weightedChiSq_lower_tail {k : ℕ} (a : Fin k → ℝ) {F x : ℝ} (hF : 0 < F)
    (haF : ∑ i, a i ^ 2 ≤ F ^ 2) (ha0 : ∀ i, 0 ≤ a i) (hx : 0 ≤ x) :
    (stdGaussianPi k).real {g | weightedChiSq a g ≤ -(2 * F * √x)} ≤ exp (-x) := by
  rcases hx.eq_or_lt with hx0 | hx0
  · subst hx0; simp
  set s := √x with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hx0
  have hss : s ^ 2 = x := Real.sq_sqrt hx0.le
  set t := s / F with ht
  have ht0 : 0 < t := by positivity
  have htm : ∀ i, -t * a i ≤ 0 := fun i => by nlinarith [ha0 i]
  have hint : Integrable (fun g => exp (-t * weightedChiSq a g)) (stdGaussianPi k) :=
    integrable_exp_mul_weightedChiSq a (fun i => by linarith [htm i])
  refine (measure_le_le_exp_mul_mgf _ (by linarith) hint).trans ?_
  refine (mul_le_mul_of_nonneg_left (mgf_weightedChiSq_le a le_rfl (by norm_num) htm)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hq : (-t) ^ 2 * (∑ i, a i ^ 2) / (1 - 2 * 0) ≤ t ^ 2 * F ^ 2 := by
    norm_num; exact mul_le_mul_of_nonneg_left haF (sq_nonneg t)
  have hfinal : - -t * -(2 * F * s) + t ^ 2 * F ^ 2 = -x := by
    rw [← hss, ht]; field_simp; ring
  linarith

/-- **Two-sided tail, signed weights.** `P(|S_a| ≥ 2F√x + 2Mx) ≤ 2 exp (-x)`. -/
theorem weightedChiSq_two_sided {k : ℕ} (a : Fin k → ℝ) {F M x : ℝ} (hF : 0 < F) (hM : 0 < M)
    (haF : ∑ i, a i ^ 2 ≤ F ^ 2) (haM : ∀ i, |a i| ≤ M) (hx : 0 ≤ x) :
    (stdGaussianPi k).real {g | 2 * F * √x + 2 * M * x ≤ |weightedChiSq a g|} ≤
      2 * exp (-x) := by
  have h1 := weightedChiSq_upper_tail a hF hM haF haM hx
  have h2 := weightedChiSq_upper_tail (-a) hF hM (by simpa using haF)
    (fun i => by simpa using haM i) hx
  simp only [weightedChiSq_neg] at h2
  have hsub : {g | 2 * F * √x + 2 * M * x ≤ |weightedChiSq a g|} ⊆
      {g | 2 * F * √x + 2 * M * x ≤ weightedChiSq a g} ∪
        {g | 2 * F * √x + 2 * M * x ≤ -weightedChiSq a g} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hg ⊢
    rcases le_abs'.mp hg with h | h
    · right; linarith
    · left; exact h
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith

end EllipsoidFitting.TighterWindow
