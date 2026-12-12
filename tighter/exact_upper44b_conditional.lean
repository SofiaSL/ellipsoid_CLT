import tighter.exact_upper44_conditional

/-!
# KS (44), with the `X_I` bound `C² d log² d`, from `ALPTJ33` (conditional only on ALPTJ Thm 3.3)

`ks44HypLog2_of_alptj : ALPTJ33 → … → KS44HypLog2 m`.
-/

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d : ℕ}

/-- KS (44) good event with the correct `X_I` constant `C² d (log d)²`. -/
def KS44GoodLog2 {m : ℕ} (C C0 : ℝ) (v : Fin m → Fin d → ℝ) : Prop :=
  ∀ I : Finset (Fin m), (I.card : ℝ) ≤ C0 * d * Real.log d →
    GramRIP v I (C * Real.log d * Real.sqrt (Real.log d / d)) ∧
      ColBound v I (C ^ 2 * d * Real.log d ^ 2)

/-- KS Proposition 3.1 (44), with `‖X_I‖_op ≤ C √d log d`. -/
def KS44HypLog2 (m : ℕ → ℕ) : Prop :=
  ∀ C0 : ℝ, 0 < C0 → ∃ C : ℝ, 0 < C ∧
    Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ KS44GoodLog2 C C0 v}) atTop (𝓝 0)

/-! ## `ψ₁` of Gaussian linear forms -/

theorem psi1_gaussLinear (y : Fin d → ℝ) (hy : ∑ k, y k ^ 2 = 1) :
    Psi1Le (stdGaussianPoint d) (fun x => ∑ k, x k * y k) 4 := by
  have hm : ∀ s : ℝ, ∫ x, exp (s * ∑ k, x k * y k) ∂stdGaussianPoint d = exp (s ^ 2 / 2) := by
    intro s
    have e : ∀ x : Fin d → ℝ, exp (s * ∑ k, x k * y k) = ∏ k, exp ((s * y k) * x k) := by
      intro x; rw [Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_congr rfl fun k _ => by ring_nf
    simp_rw [e]
    unfold stdGaussianPoint
    rw [integral_fintype_prod_eq_prod (f := fun k x => exp ((s * y k) * x))]
    have h1 : ∀ k, ∫ x, exp ((s * y k) * x) ∂gaussianReal 0 1 = exp ((s * y k) ^ 2 / 2) := by
      intro k
      have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (s * y k)
      simpa [mgf] using this
    simp_rw [h1, ← Real.exp_sum]
    congr 1
    rw [← Finset.sum_div]; congr 1
    simp only [mul_pow, ← Finset.mul_sum, hy, mul_one]
  have hi : ∀ s : ℝ, Integrable (fun x : Fin d → ℝ => exp (s * ∑ k, x k * y k))
      (stdGaussianPoint d) := by
    intro s
    have e : (fun x : Fin d → ℝ => exp (s * ∑ k, x k * y k)) =
        fun x => ∏ k, exp ((s * y k) * x k) := by
      funext x; rw [Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_congr rfl fun k _ => by ring_nf
    rw [e]
    refine Integrable.fintype_prod (f := fun k x => exp ((s * y k) * x)) fun k => ?_
    -- `exp(a x) ≤ exp(a²) exp(x²/4)`
    refine ((integrable_exp_mul_sq_std (t := 1 / 4) (by norm_num)).const_mul
      (exp ((s * y k) ^ 2))).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_add]
    apply exp_le_exp.mpr
    nlinarith [sq_nonneg (s * y k - x / 2)]
  have hpt : ∀ x : Fin d → ℝ, exp (|∑ k, x k * y k| / 4) ≤
      (exp ((1 / 2) * ∑ k, x k * y k) + exp ((-(1 / 2)) * ∑ k, x k * y k)) / 2 + 1 / 2 := by
    intro x
    set w := ∑ k, x k * y k
    have hq : exp (|w| / 4) ^ 2 = exp (|w| / 2) := by rw [← exp_nat_mul]; ring_nf
    have h1 : exp (|w| / 4) ≤ exp (|w| / 2) / 2 + 1 / 2 := by
      nlinarith [sq_nonneg (exp (|w| / 4) - 1), exp_pos (|w| / 4)]
    have h2 : exp (|w| / 2) ≤ exp ((1 / 2) * w) + exp ((-(1 / 2)) * w) := by
      rcases le_total 0 w with hw | hw
      · rw [abs_of_nonneg hw]
        linarith [exp_pos ((-(1 / 2)) * w), show exp (w / 2) = exp ((1 / 2) * w) by ring_nf]
      · rw [abs_of_nonpos hw]
        linarith [exp_pos ((1 / 2) * w), show exp (-w / 2) = exp ((-(1 / 2)) * w) by ring_nf]
    linarith
  have hdom : Integrable (fun x : Fin d → ℝ => (exp ((1 / 2) * ∑ k, x k * y k) +
      exp ((-(1 / 2)) * ∑ k, x k * y k)) / 2 + 1 / 2) (stdGaussianPoint d) :=
    (((hi _).add (hi _)).div_const 2).add (integrable_const _)
  have hcm : Continuous fun x : Fin d → ℝ => exp (|∑ k, x k * y k| / 4) := by fun_prop
  refine ⟨by norm_num, hdom.mono' hcm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (exp_pos _).le]; exact hpt x), ?_⟩
  calc ∫ x, exp (|∑ k, x k * y k| / 4) ∂stdGaussianPoint d
      ≤ ∫ x, ((exp ((1 / 2) * ∑ k, x k * y k) + exp ((-(1 / 2)) * ∑ k, x k * y k)) / 2 + 1 / 2)
          ∂stdGaussianPoint d :=
        integral_mono (hdom.mono' hcm.aestronglyMeasurable (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (exp_pos _).le]; exact hpt x)) hdom hpt
    _ = (exp ((1 / 2) ^ 2 / 2) + exp ((-(1 / 2)) ^ 2 / 2)) / 2 + 1 / 2 := by
        have h1 : Integrable (fun x : Fin d → ℝ => (exp ((1 / 2) * ∑ k, x k * y k) +
            exp ((-(1 / 2)) * ∑ k, x k * y k)) / 2) (stdGaussianPoint d) :=
          ((hi _).add (hi _)).div_const 2
        have h2 : Integrable (fun x : Fin d → ℝ => exp ((1 / 2) * ∑ k, x k * y k) +
            exp ((-(1 / 2)) * ∑ k, x k * y k)) (stdGaussianPoint d) := (hi _).add (hi _)
        rw [integral_add h1 (integrable_const _), integral_div, integral_add (hi _) (hi _), hm, hm,
          integral_const]
        simp
    _ ≤ 2 := by
        have : exp (1 / 8 : ℝ) ≤ 3 / 2 := by
          have := Real.exp_bound' (x := (1 / 8 : ℝ)) (by norm_num) (by norm_num) (n := 2)
            (by norm_num)
          norm_num [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        norm_num; linarith

/-! ## Fine norm concentration of the features -/

theorem featVec_norm_fine {θ : ℝ} (hd : 10 ≤ d) (hθ1 : θ ≤ 1) (hθd : 4 / (d : ℝ) ≤ θ)
    {g : Fin d → ℝ} (hg : |∑ a, g a ^ 2 - d| < θ * d / 4) :
    |(∑ k, featVec g k ^ 2) / ((d * d : ℕ) : ℝ) - 1| < θ := by
  have hd' : (10 : ℝ) ≤ d := by exact_mod_cast hd
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθd
  rw [sum_sq_featVec]
  set u := ∑ a, g a ^ 2 - d
  have hs : ∑ a, g a ^ 2 = d + u := by simp [u]
  rw [hs]
  push_cast
  have hD : (0 : ℝ) < d * d := by positivity
  have e : ((d + u) ^ 2 - 2 * (d + u) + d) / (d * d) - 1 =
      2 * u / d + (u / d) ^ 2 - 1 / d - 2 * u / (d * d) := by field_simp; ring
  rw [e]
  obtain ⟨hu1, hu2⟩ := abs_lt.mp hg
  have hud : |u / d| < θ / 4 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < d), div_lt_iff₀ (by positivity)]
    linarith [abs_lt.mpr ⟨hu1, hu2⟩]
  have hud' := abs_lt.mp hud
  have h1d : 1 / (d : ℝ) ≤ θ / 4 := by
    rw [div_le_iff₀ (by positivity)] at hθd ⊢; linarith
  have h2 : |2 * u / (d * d)| ≤ θ / 20 := by
    rw [show 2 * u / (d * d) = 2 * (u / d) * (1 / d) by field_simp]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (by positivity :
      (0:ℝ) < 1 / d)]
    have : 1 / (d : ℝ) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith [abs_nonneg (u / d)]
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  obtain ⟨hud1, hud2⟩ := hud'
  have hsq : (u / d) ^ 2 ≤ θ ^ 2 / 16 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hud.le 2
    rw [sq_abs] at this; nlinarith
  have hθθ : θ ^ 2 ≤ θ := by nlinarith
  have h1d0 : 0 ≤ 1 / (d : ℝ) := by positivity
  rw [abs_lt]
  constructor
  · have : 0 ≤ (u / d) ^ 2 := sq_nonneg _
    have : 2 * u / d = 2 * (u / d) := by ring
    nlinarith
  · have : 2 * u / d = 2 * (u / d) := by ring
    nlinarith

theorem prob_chiSq_fine {θ : ℝ} (hd : 1 ≤ d) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    stdGaussianPoint d {g | θ * d / 4 ≤ |∑ a, g a ^ 2 - d|} ≤
      ENNReal.ofReal (2 * Real.exp (-(θ ^ 2 * d / 256))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set x := θ ^ 2 * d / 256
  have hx : 0 ≤ x := by positivity
  have hsx : √((d : ℝ) * x) = θ * d / 16 := by
    rw [show (d : ℝ) * x = (θ * d / 16) ^ 2 by simp only [x]; ring, Real.sqrt_sq (by positivity)]
  have hsub : {g : Fin d → ℝ | θ * d / 4 ≤ |∑ a, g a ^ 2 - d|} ⊆
      {g | (d : ℝ) + 2 * √(d * x) + 2 * x ≤ chiSq d g} ∪
        {g | chiSq d g ≤ (d : ℝ) - 2 * √(d * x)} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hg ⊢
    rw [hsx]
    unfold chiSq
    have hxle : 2 * x ≤ θ * d / 8 := by
      simp only [x]
      have := mul_le_mul_of_nonneg_right hθ1 (by positivity : (0 : ℝ) ≤ θ * d)
      nlinarith
    rcases le_abs'.mp hg with h | h
    · right; nlinarith
    · left; nlinarith
  have hγ : stdGaussianPoint d = stdGaussianPi d := rfl
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hγ, ← ofReal_measureReal, ← ofReal_measureReal,
    ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  have h1 := chiSq_upper_tail d hx
  have h2 := chiSq_lower_tail (k := d) (by omega) hx
  linarith

end EllipsoidFitting.TighterWindow
