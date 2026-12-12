import tighter.quadratic_form_matrix
import tighter.chi_square

/-!
# `ψ₁` bound for Gaussian quadratic forms (proved)

`Psi1Le μ Y ψ` means `‖Y‖_{ψ₁} ≤ ψ` in the Orlicz sense of ALPTJ (arXiv:0904.4723, Sec. 2):
`E exp(|Y|/ψ) ≤ 2`.

* `mgf_wchi_le_exp`: for `∑ λⱼ² ≤ 1` and `|s| ≤ 1/4`,
  `E exp(s ∑ λⱼ (yⱼ² - 1)) ≤ exp(4 s²)`.
* `psi1_quadForm`: for symmetric `A` with `‖A‖_F ≤ 1`, `‖gᵀAg - Tr A‖_{ψ₁} ≤ 8` under
  `g ~ N(0, I_d)`. This is condition H1(1, ψ) of ALPTJ for the KS feature vectors.
-/

open MeasureTheory ProbabilityTheory Real Matrix

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-- `‖Y‖_{ψ₁} ≤ ψ` (Orlicz): `E exp(|Y|/ψ) ≤ 2`. -/
def Psi1Le {α : Type*} [MeasurableSpace α] (μ : Measure α) (Y : α → ℝ) (ψ : ℝ) : Prop :=
  0 < ψ ∧ Integrable (fun x => exp (|Y x| / ψ)) μ ∧ ∫ x, exp (|Y x| / ψ) ∂μ ≤ 2

/-- `log(1 - x) ≥ -x - 2x²` for `|x| ≤ 1/2`. -/
theorem log_one_sub_ge {x : ℝ} (hx : |x| ≤ 1 / 2) : -x - 2 * x ^ 2 ≤ log (1 - x) := by
  have h := abs_log_sub_add_sum_range_le (x := x) (by linarith) 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
    div_one] at h
  have h1 : |x| ^ 2 / (1 - |x|) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith), sq_abs]
    nlinarith [sq_nonneg x, abs_nonneg x]
  have := (abs_le.mp (h.trans h1)).1
  linarith

/-- One-dimensional MGF: `E exp(u (y² - 1)) ≤ exp(4u²)` for `|u| ≤ 1/4`. -/
theorem mgf_chi1_le {u : ℝ} (hu : |u| ≤ 1 / 4) :
    ∫ y, exp (u * (y ^ 2 - 1)) ∂gaussianReal 0 1 ≤ exp (4 * u ^ 2) := by
  have hu2 : u < 1 / 2 := by linarith [le_abs_self u]
  have e : (fun y : ℝ => exp (u * (y ^ 2 - 1))) = fun y => exp (-u) * exp (u * y ^ 2) := by
    funext y; rw [← exp_add]; ring_nf
  rw [e, integral_const_mul, integral_exp_mul_sq_std hu2]
  have hpos : 0 < 1 - 2 * u := by linarith
  have hlog := log_one_sub_ge (x := 2 * u) (by rw [abs_mul]; norm_num; linarith)
  rw [show (√(1 - 2 * u))⁻¹ = exp (-(log (1 - 2 * u)) / 2) by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, Real.rpow_def_of_pos hpos]; ring_nf,
    ← exp_add]
  apply exp_le_exp.mpr
  nlinarith

theorem integrable_exp_chi1 {u : ℝ} (hu : u < 1 / 2) :
    Integrable (fun y : ℝ => exp (u * (y ^ 2 - 1))) (gaussianReal 0 1) := by
  have e : (fun y : ℝ => exp (u * (y ^ 2 - 1))) = fun y => exp (-u) * exp (u * y ^ 2) := by
    funext y; rw [← exp_add]; ring_nf
  rw [e]; exact (integrable_exp_mul_sq_std hu).const_mul _

theorem exp_weightedChiSq_eq {k : ℕ} (a : Fin k → ℝ) (s : ℝ) (y : Fin k → ℝ) :
    exp (s * weightedChiSq a y) = ∏ j, exp (s * a j * (y j ^ 2 - 1)) := by
  rw [weightedChiSq, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ => by ring_nf

theorem integrable_exp_weightedChiSq {k : ℕ} {a : Fin k → ℝ} {s : ℝ}
    (h : ∀ j, s * a j < 1 / 2) :
    Integrable (fun y => exp (s * weightedChiSq a y)) (stdGaussianPi k) := by
  simp_rw [exp_weightedChiSq_eq]
  exact Integrable.fintype_prod (f := fun j y => exp (s * a j * (y ^ 2 - 1)))
    fun j => integrable_exp_chi1 (h j)

/-- **MGF of a weighted chi-square.** -/
theorem mgf_wchi_le_exp {k : ℕ} {a : Fin k → ℝ} (ha : ∑ j, a j ^ 2 ≤ 1) {s : ℝ}
    (hs : |s| ≤ 1 / 4) :
    ∫ y, exp (s * weightedChiSq a y) ∂stdGaussianPi k ≤ exp (4 * s ^ 2) := by
  have haj : ∀ j, |a j| ≤ 1 := fun j => by
    have : a j ^ 2 ≤ 1 := le_trans (Finset.single_le_sum (f := fun j => a j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) ha
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a j + 1)], by nlinarith [sq_nonneg (a j - 1)]⟩
  have hsa : ∀ j, |s * a j| ≤ 1 / 4 := fun j => by
    rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg (a j), haj j]
  simp_rw [exp_weightedChiSq_eq]
  unfold stdGaussianPi
  rw [integral_fintype_prod_eq_prod (f := fun j y => exp (s * a j * (y ^ 2 - 1)))]
  calc ∏ j, ∫ y, exp (s * a j * (y ^ 2 - 1)) ∂gaussianReal 0 1
      ≤ ∏ j, exp (4 * (s * a j) ^ 2) :=
        Finset.prod_le_prod₀ (fun j _ => integral_nonneg (fun _ => (exp_pos _).le))
          (fun j _ => mgf_chi1_le (hsa j))
    _ = exp (4 * s ^ 2 * ∑ j, a j ^ 2) := by
        rw [← Real.exp_sum, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ exp (4 * s ^ 2) := exp_le_exp.mpr (by nlinarith [sq_nonneg s])

/-- The law of `gᵀAg - Tr A` equals that of `∑ λⱼ (yⱼ² - 1)` (as measures). -/
theorem map_quadForm_eq {d : ℕ} {A : Mat d} (hA : A.IsHermitian) :
    (stdGaussianPi d).map (fun g => g ⬝ᵥ (A *ᵥ g) - A.trace) =
      (stdGaussianPi d).map (weightedChiSq hA.eigenvalues) := by
  have hm : Measurable fun g : Fin d → ℝ => g ⬝ᵥ (A *ᵥ g) - A.trace := by
    simp only [dotProduct, mulVec]; fun_prop
  ext S hS
  rw [Measure.map_apply hm hS, Measure.map_apply (measurable_weightedChiSq _) hS]
  exact quadForm_sub_trace_law hA hS

/-- **`ψ₁` bound for Gaussian quadratic forms**: `‖gᵀAg - Tr A‖_{ψ₁} ≤ 8` when `‖A‖_F ≤ 1`. -/
theorem psi1_quadForm {d : ℕ} {A : Mat d} (hA : A.IsSymm) (hF : frobInner A A ≤ 1) :
    Psi1Le (stdGaussianPi d) (fun g => g ⬝ᵥ (A *ᵥ g) - A.trace) 8 := by
  have hH := isHermitian_of_isSymm' hA
  set a := hH.eigenvalues
  have ha : ∑ j, a j ^ 2 ≤ 1 := by rw [← frobInner_self_eq_sum_eigenvalues_sq hH]; exact hF
  have haj : ∀ j, |a j| ≤ 1 := fun j => by
    have : a j ^ 2 ≤ 1 := le_trans (Finset.single_le_sum (f := fun j => a j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) ha
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a j + 1)], by nlinarith [sq_nonneg (a j - 1)]⟩
  have hlt : ∀ s : ℝ, |s| ≤ 1 / 4 → ∀ j, s * a j < 1 / 2 := fun s hs j => by
    have : |s * a j| ≤ 1 / 4 := by
      rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg (a j), haj j]
    linarith [le_abs_self (s * a j)]
  have hm : Measurable fun g : Fin d → ℝ => g ⬝ᵥ (A *ᵥ g) - A.trace := by
    simp only [dotProduct, mulVec]; fun_prop
  -- the dominating function in the `weightedChiSq` picture
  set Φ : ℝ → ℝ := fun w => exp (|w| / 8)
  have hΦc : Continuous Φ := by fun_prop
  have hpt : ∀ w : ℝ, Φ w ≤ (exp (1 / 4 * w) + exp (-(1 / 4) * w)) / 2 + 1 / 2 := by
    intro w
    have h1 : exp (|w| / 8) ≤ exp (|w| / 4) / 2 + 1 / 2 := by
      have hq : exp (|w| / 8) ^ 2 = exp (|w| / 4) := by rw [← exp_nat_mul]; ring_nf
      nlinarith [sq_nonneg (exp (|w| / 8) - 1), exp_pos (|w| / 8)]
    have h2 : exp (|w| / 4) ≤ exp (1 / 4 * w) + exp (-(1 / 4) * w) := by
      rcases le_total 0 w with hw | hw
      · rw [abs_of_nonneg hw]
        have : exp (|w| / 4) = exp (1 / 4 * w) := by rw [abs_of_nonneg hw]; ring_nf
        linarith [exp_pos (-(1 / 4) * w), show exp (w / 4) = exp (1 / 4 * w) by ring_nf]
      · rw [abs_of_nonpos hw]
        linarith [exp_pos (1 / 4 * w), show exp (-w / 4) = exp (-(1 / 4) * w) by ring_nf]
    simp only [Φ]; linarith
  have hiP : Integrable (fun y => exp (1 / 4 * weightedChiSq a y)) (stdGaussianPi d) :=
    integrable_exp_weightedChiSq (hlt _ (by norm_num))
  have hiN : Integrable (fun y => exp (-(1 / 4) * weightedChiSq a y)) (stdGaussianPi d) :=
    integrable_exp_weightedChiSq (hlt _ (by norm_num))
  have hdom : Integrable (fun y => (exp (1 / 4 * weightedChiSq a y) +
      exp (-(1 / 4) * weightedChiSq a y)) / 2 + 1 / 2) (stdGaussianPi d) :=
    ((hiP.add hiN).div_const 2).add (integrable_const _)
  have hΦi : Integrable (fun y => Φ (weightedChiSq a y)) (stdGaussianPi d) :=
    hdom.mono' (hΦc.measurable.comp (measurable_weightedChiSq a)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (exp_pos _).le]; exact hpt _)
  have hΦint : ∫ y, Φ (weightedChiSq a y) ∂stdGaussianPi d ≤ 2 := by
    calc ∫ y, Φ (weightedChiSq a y) ∂stdGaussianPi d
        ≤ ∫ y, ((exp (1 / 4 * weightedChiSq a y) + exp (-(1 / 4) * weightedChiSq a y)) / 2 +
            1 / 2) ∂stdGaussianPi d := integral_mono hΦi hdom fun y => hpt _
      _ = ((∫ y, exp (1 / 4 * weightedChiSq a y) ∂stdGaussianPi d) +
            ∫ y, exp (-(1 / 4) * weightedChiSq a y) ∂stdGaussianPi d) / 2 + 1 / 2 := by
          have h1 : Integrable (fun y => (exp (1 / 4 * weightedChiSq a y) +
              exp (-(1 / 4) * weightedChiSq a y)) / 2) (stdGaussianPi d) := (hiP.add hiN).div_const 2
          have h2 : Integrable (fun y => exp (1 / 4 * weightedChiSq a y) +
              exp (-(1 / 4) * weightedChiSq a y)) (stdGaussianPi d) := hiP.add hiN
          rw [integral_add h1 (integrable_const _), integral_div, integral_add hiP hiN,
            integral_const]
          simp
      _ ≤ (exp (4 * (1 / 4) ^ 2) + exp (4 * (-(1 / 4)) ^ 2)) / 2 + 1 / 2 := by
          gcongr
          · exact mgf_wchi_le_exp ha (by norm_num)
          · exact mgf_wchi_le_exp ha (by norm_num)
      _ ≤ 2 := by
          have : exp (1 / 4 : ℝ) ≤ 3 / 2 := by
            have := Real.exp_bound' (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (n := 2)
              (by norm_num)
            norm_num [Finset.sum_range_succ, Nat.factorial] at this
            linarith
          norm_num; linarith
  -- transfer through the law
  have hmapI : ∀ {F : ℝ → ℝ}, Continuous F →
      ∫ g, F (g ⬝ᵥ (A *ᵥ g) - A.trace) ∂stdGaussianPi d =
        ∫ y, F (weightedChiSq a y) ∂stdGaussianPi d := by
    intro F hF
    rw [← integral_map hm.aemeasurable hF.aestronglyMeasurable, map_quadForm_eq hH,
      integral_map (measurable_weightedChiSq _).aemeasurable hF.aestronglyMeasurable]
  refine ⟨by norm_num, ?_, ?_⟩
  · have h1 : Integrable Φ ((stdGaussianPi d).map (weightedChiSq a)) :=
      (integrable_map_measure hΦc.aestronglyMeasurable
        (measurable_weightedChiSq a).aemeasurable).mpr hΦi
    rw [← map_quadForm_eq hH] at h1
    exact (integrable_map_measure hΦc.aestronglyMeasurable hm.aemeasurable).mp h1
  · rw [hmapI hΦc]; exact hΦint

end EllipsoidFitting.TighterWindow
