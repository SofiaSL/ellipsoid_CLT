import Mathlib
import tighter.small_ball_hybrid_defs

/-!
# Hybrid small ball: laws of seeds and the Gaussian-reference operator norm (worker A10)

* `map_diagSeed`: `(seedLaw d).map diagSeed = stdGaussianPi d`, and the `n`-fold version
  `measurePreserving_diagSeeds`.
* `exists_qfBound_gaussSum`: for `|sⱼ| ≤ 1`, the matrix `∑ⱼ sⱼ gaussMat(xⱼ)` has a measurable
  `QFBound` `r ≥ 0` with `E r ≤ 400 √n` under `(seedLaw d)^{⊗n}`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow.Hybrid.Sym

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Hybrid

/-! ### The diagonal of a seed -/

theorem measurable_diagSeed (d : ℕ) : Measurable (diagSeed (d := d)) := by
  unfold diagSeed; fun_prop

theorem map_diagSeed (d : ℕ) : (seedLaw d).map diagSeed = stdGaussianPi d := by
  classical
  unfold stdGaussianPi
  refine (Measure.pi_eq (μ := fun _ : Fin d => gaussianReal 0 1) fun s hs => ?_).symm
  set t : Fin d × Fin d → Set ℝ := fun q => if q.1 = q.2 then s q.1 else Set.univ
  have ht : ∀ q, MeasurableSet (t q) := fun q => by
    by_cases h : q.1 = q.2 <;> simp [t, h, hs]
  have hpre : diagSeed ⁻¹' (Set.univ.pi s) = Set.univ.pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, diagSeed, t]
    constructor
    · intro h q
      split_ifs with hq
      · have := h q.1; rwa [show (q.1, q.1) = q from Prod.ext rfl hq] at this
      · exact Set.mem_univ _
    · intro h k
      have := h (k, k); simpa using this
  rw [Measure.map_apply (measurable_diagSeed d) (MeasurableSet.univ_pi hs), hpre, seedLaw,
    Measure.pi_pi, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ => ?_
  have : ∀ l, gaussianReal 0 1 (t (k, l)) = if k = l then gaussianReal 0 1 (s k) else 1 := by
    intro l
    by_cases h : k = l
    · subst h; simp [t]
    · simp [t, h]
  simp_rw [this]
  rw [Finset.prod_ite_eq]; simp

/-- The diagonal seeds map: `x ↦ (diagSeed (x j))ⱼ`. -/
def diagSeeds {d n : ℕ} (x : Fin n → Seed d) : Fin n → Fin d → ℝ := fun j => diagSeed (x j)

theorem measurable_diagSeeds (d n : ℕ) : Measurable (diagSeeds (d := d) (n := n)) := by
  unfold diagSeeds diagSeed; fun_prop

theorem measurePreserving_diagSeeds (d n : ℕ) :
    MeasurePreserving (diagSeeds (d := d) (n := n)) (Measure.pi fun _ : Fin n => seedLaw d)
      (Measure.pi fun _ : Fin n => stdGaussianPi d) := by
  refine ⟨measurable_diagSeeds d n, ?_⟩
  have := Measure.pi_map_pi (μ := fun _ : Fin n => seedLaw d) (f := fun _ => diagSeed)
    (fun _ => (measurable_diagSeed d).aemeasurable)
  simp only [map_diagSeed] at this
  exact this

/-! ### The quadratic form of the Gaussian reference row -/

theorem quad_gaussMat {d : ℕ} (X : Seed d) (y : Fin d → ℝ) :
    y ⬝ᵥ (gaussMat d X *ᵥ y) = Real.sqrt (2 / (d : ℝ)) * ∑ q : Fin d × Fin d, y q.1 * y q.2 * X q := by
  have hsw : ∑ k : Fin d, ∑ l : Fin d, y k * y l * X (l, k) =
      ∑ k : Fin d, ∑ l : Fin d, y k * y l * X (k, l) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [Fintype.sum_prod_type]
  simp only [gaussMat, seedMat, dotProduct, mulVec, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  have e : ∀ k : Fin d, y k * ∑ l, Real.sqrt (2 / (d : ℝ)) * (1 / 2 * (X (k, l) + X (l, k))) * y l
      = Real.sqrt (2 / (d : ℝ)) * (1 / 2) *
        (∑ l, y k * y l * X (k, l) + ∑ l, y k * y l * X (l, k)) := by
    intro k
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hsw]
  ring

theorem gaussMat_isSymm {d : ℕ} (X : Seed d) : (gaussMat d X).IsSymm := by
  unfold gaussMat Matrix.IsSymm
  rw [transpose_smul, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- `∑ⱼ sⱼ gaussMat(xⱼ)`. -/
noncomputable def gaussSum {d n : ℕ} (s : Fin n → ℝ) (x : Fin n → Seed d) : Mat d :=
  ∑ j, s j • gaussMat d (x j)

theorem gaussSum_isSymm {d n : ℕ} (s : Fin n → ℝ) (x : Fin n → Seed d) :
    (gaussSum s x).IsSymm := by
  unfold gaussSum Matrix.IsSymm
  rw [Matrix.transpose_sum (s := Finset.univ) (M := fun j => s j • gaussMat d (x j))]
  exact Finset.sum_congr rfl fun j _ => by rw [transpose_smul, (gaussMat_isSymm (x j)).eq]

/-- The coefficients of the linear form `yᵀ (∑ⱼ sⱼ gaussMat(xⱼ)) y`, scaled by `t`. -/
noncomputable def gcoef {d n : ℕ} (t : ℝ) (s : Fin n → ℝ) (y : Fin d → ℝ) (j : Fin n)
    (q : Fin d × Fin d) : ℝ :=
  t * s j * Real.sqrt (2 / (d : ℝ)) * (y q.1 * y q.2)

theorem quad_gaussSum {d n : ℕ} (s : Fin n → ℝ) (x : Fin n → Seed d) (y : Fin d → ℝ) (t : ℝ) :
    t * (y ⬝ᵥ (gaussSum s x *ᵥ y)) = ∑ j, ∑ q, gcoef t s y j q * x j q := by
  unfold gaussSum
  rw [sum_mulVec, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, quad_gaussMat]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold gcoef; ring

theorem measurable_quad_gaussSum {d n : ℕ} (s : Fin n → ℝ) (y : Fin d → ℝ) :
    Measurable fun x : Fin n → Seed d => y ⬝ᵥ (gaussSum s x *ᵥ y) := by
  have h : (fun x : Fin n → Seed d => y ⬝ᵥ (gaussSum s x *ᵥ y)) =
      fun x => ∑ j, ∑ q, gcoef 1 s y j q * x j q := by
    funext x; rw [← quad_gaussSum, one_mul]
  rw [h]; fun_prop

theorem integral_exp_gaussianReal (a : ℝ) :
    ∫ z, Real.exp (a * z) ∂gaussianReal 0 1 = Real.exp (a ^ 2 / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) a
  simp only [mgf, id] at this
  rw [this]; congr 1; push_cast; ring

theorem sum_gcoef_sq {d n : ℕ} (t : ℝ) (s : Fin n → ℝ) (y : Fin d → ℝ) (hy : y ⬝ᵥ y = 1)
    (j : Fin n) : ∑ q, gcoef t s y j q ^ 2 = t ^ 2 * s j ^ 2 * (2 / d) := by
  have h2 : Real.sqrt (2 / (d : ℝ)) ^ 2 = 2 / d := Real.sq_sqrt (by positivity)
  have hyy : ∑ k, y k ^ 2 = 1 := by rw [← hy]; simp [dotProduct, sq]
  have : ∑ q : Fin d × Fin d, gcoef t s y j q ^ 2 =
      t ^ 2 * s j ^ 2 * Real.sqrt (2 / (d : ℝ)) ^ 2 * ((∑ k, y k ^ 2) * (∑ l, y l ^ 2)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold gcoef; ring
  rw [this, h2, hyy]; ring

theorem mgf_quad_gaussSum {d n : ℕ} (s : Fin n → ℝ) (hs : ∀ j, |s j| ≤ 1) (y : Fin d → ℝ)
    (hy : y ⬝ᵥ y = 1) (t : ℝ) :
    Integrable (fun x => Real.exp (t * (y ⬝ᵥ (gaussSum s x *ᵥ y))))
        (Measure.pi fun _ : Fin n => seedLaw d) ∧
      ∫ x, Real.exp (t * (y ⬝ᵥ (gaussSum s x *ᵥ y))) ∂(Measure.pi fun _ : Fin n => seedLaw d) ≤
        Real.exp (t ^ 2 * n / d) := by
  set f : Fin n → Seed d → ℝ := fun j X => ∏ q, Real.exp (gcoef t s y j q * X q) with hfdef
  have e : (fun x : Fin n → Seed d => Real.exp (t * (y ⬝ᵥ (gaussSum s x *ᵥ y)))) =
      fun x => ∏ j, f j (x j) := by
    funext x
    rw [quad_gaussSum, Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ => Real.exp_sum _ _
  have hfi : ∀ j, Integrable (f j) (seedLaw d) := fun j => by
    unfold seedLaw
    exact Integrable.fintype_prod (f := fun q (z : ℝ) => Real.exp (gcoef t s y j q * z))
      (fun q => integrable_exp_mul_gaussianReal _)
  have hfint : ∀ j, ∫ X, f j X ∂seedLaw d = Real.exp (∑ q, gcoef t s y j q ^ 2 / 2) := by
    intro j
    unfold seedLaw
    rw [integral_fintype_prod_eq_prod (fun q (z : ℝ) => Real.exp (gcoef t s y j q * z)),
      Real.exp_sum]
    exact Finset.prod_congr rfl fun q _ => integral_exp_gaussianReal _
  rw [e]
  refine ⟨Integrable.fintype_prod (f := f) hfi, ?_⟩
  rw [integral_fintype_prod_eq_prod f]
  simp_rw [hfint, ← Real.exp_sum, Real.exp_le_exp]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc ∑ j, ∑ q, gcoef t s y j q ^ 2 / 2 = ∑ j, t ^ 2 * s j ^ 2 * (1 / d) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_div, sum_gcoef_sq t s y hy j]; ring
    _ ≤ ∑ _j : Fin n, t ^ 2 * 1 * (1 / d) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have : s j ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (hs j)
        gcongr
    _ = t ^ 2 * n / d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### The net bound -/

theorem gaussSum_bound_aux {d n : ℕ} (hd : 0 < d) (s : Fin n → ℝ) (hs : ∀ j, |s j| ≤ 1)
    {l : ℝ} (hl0 : 0 < l) :
    ∃ r : (Fin n → Seed d) → ℝ, Measurable r ∧ (∀ x, 0 ≤ r x) ∧
      (∀ x, QFBound (gaussSum s x) (r x)) ∧
      Integrable r (Measure.pi fun _ : Fin n => seedLaw d) ∧
      ∫ x, r x ∂(Measure.pi fun _ : Fin n => seedLaw d) ≤
        3 * (10 * d + l ^ 2 * n / d) / l := by
  obtain ⟨N, hcard, hN1, hN⟩ := exists_dot_net hd
  set μ := Measure.pi fun _ : Fin n => seedLaw d
  set Z : (Fin d → ℝ) → (Fin n → Seed d) → ℝ := fun y x => y ⬝ᵥ (gaussSum s x *ᵥ y)
  set Y : (Fin n → Seed d) → ℝ :=
    fun x => ∑ y ∈ N, (Real.exp (l * Z y x) + Real.exp ((-l) * Z y x))
  have hZm : ∀ y, Measurable (Z y) := fun y => measurable_quad_gaussSum s y
  have hYm : Measurable Y := Finset.measurable_sum _ fun y _ =>
    ((measurable_const.mul (hZm y)).exp).add ((measurable_const.mul (hZm y)).exp)
  have hY0 : ∀ x, 0 ≤ Y x := fun x =>
    Finset.sum_nonneg fun y _ => by positivity
  have hYi : Integrable Y μ := integrable_finsetSum _ fun y hy =>
    (mgf_quad_gaussSum s hs y (hN1 y hy) l).1.add (mgf_quad_gaussSum s hs y (hN1 y hy) (-l)).1
  have hYint : ∫ x, Y x ∂μ ≤ N.card * (2 * Real.exp (l ^ 2 * n / d)) := by
    show ∫ x, ∑ y ∈ N, (Real.exp (l * Z y x) + Real.exp ((-l) * Z y x)) ∂μ ≤ _
    rw [integral_finsetSum _ fun y hy =>
      (show Integrable (fun x => Real.exp (l * Z y x) + Real.exp ((-l) * Z y x)) μ from
        (mgf_quad_gaussSum s hs y (hN1 y hy) l).1.add
        (mgf_quad_gaussSum s hs y (hN1 y hy) (-l)).1)]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [integral_add (mgf_quad_gaussSum s hs y (hN1 y hy) l).1
      (mgf_quad_gaussSum s hs y (hN1 y hy) (-l)).1]
    have h1 := (mgf_quad_gaussSum s hs y (hN1 y hy) l).2
    have h2 := (mgf_quad_gaussSum s hs y (hN1 y hy) (-l)).2
    rw [neg_sq] at h2
    linarith
  obtain ⟨hLi, hLle⟩ := integral_log_one_add_le hYm hY0 hYi
  refine ⟨fun x => 3 * (Real.log (1 + Y x) / l), ?_, ?_, ?_, ?_, ?_⟩
  · exact measurable_const.mul ((Real.measurable_log.comp (measurable_const.add hYm)).div_const l)
  · intro x
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Y x by linarith [hY0 x])
    positivity
  · intro x
    refine qfBound_of_net (gaussSum_isSymm s x) hN1 hN
      (div_nonneg (Real.log_nonneg (by linarith [hY0 x])) hl0.le) fun y hy => ?_
    rw [le_div_iff₀ hl0]
    have hexp : Real.exp (|Z y x| * l) ≤ 1 + Y x := by
      have hsingle : Real.exp (l * Z y x) + Real.exp ((-l) * Z y x) ≤ Y x :=
        Finset.single_le_sum (f := fun y => Real.exp (l * Z y x) + Real.exp ((-l) * Z y x))
          (fun y _ => by positivity) hy
      have : Real.exp (|Z y x| * l) ≤ Real.exp (l * Z y x) + Real.exp ((-l) * Z y x) := by
        rcases abs_cases (Z y x) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h, mul_comm]; linarith [Real.exp_pos ((-l) * Z y x)]
        · rw [h]
          have : -Z y x * l = (-l) * Z y x := by ring
          rw [this]; linarith [Real.exp_pos (l * Z y x)]
      linarith
    exact (Real.le_log_iff_exp_le (by linarith [hY0 x])).mpr hexp
  · exact (hLi.div_const l).const_mul 3
  · rw [integral_const_mul, integral_div]
    have hlog : Real.log (1 + ∫ x, Y x ∂μ) ≤ 10 * d + l ^ 2 * n / d := by
      have hE : 1 ≤ (9 : ℝ) ^ d * Real.exp (l ^ 2 * n / d) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (Real.one_le_exp (by positivity))
      have hc : (N.card : ℝ) ≤ 9 ^ d := by exact_mod_cast hcard
      have h1 : 1 + ∫ x, Y x ∂μ ≤ 3 * ((9 : ℝ) ^ d * Real.exp (l ^ 2 * n / d)) := by
        have := mul_le_mul_of_nonneg_right hc
          (by positivity : (0 : ℝ) ≤ 2 * Real.exp (l ^ 2 * n / d))
        nlinarith
      have h0 : 0 < 1 + ∫ x, Y x ∂μ := by
        have := integral_nonneg (μ := μ) (fun x => hY0 x); linarith
      refine (Real.log_le_log h0 h1).trans ?_
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_exp]
      have h3 : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h9 : Real.log 9 ≤ 8 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)]
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have : (d : ℝ) * Real.log 9 ≤ d * 8 := mul_le_mul_of_nonneg_left h9 (by positivity)
      linarith
    have := hLle.trans hlog
    calc 3 * ((∫ x, Real.log (1 + Y x) ∂μ) / l) ≤ 3 * ((10 * d + l ^ 2 * n / d) / l) := by
          gcongr
      _ = 3 * (10 * d + l ^ 2 * n / d) / l := by ring

/-- **Operator-norm bound for the Gaussian reference rows**: `E r ≤ 400 √n`. -/
theorem exists_qfBound_gaussSum {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (s : Fin n → ℝ)
    (hs : ∀ j, |s j| ≤ 1) :
    ∃ r : (Fin n → Seed d) → ℝ, Measurable r ∧ (∀ x, 0 ≤ r x) ∧
      (∀ x, QFBound (∑ j, s j • gaussMat d (x j)) (r x)) ∧
      Integrable r (Measure.pi fun _ : Fin n => seedLaw d) ∧
      ∫ x, r x ∂(Measure.pi fun _ : Fin n => seedLaw d) ≤ 400 * Real.sqrt n := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hnn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  obtain ⟨r, h1, h2, h3, h4, h5⟩ :=
    gaussSum_bound_aux hd s hs (l := d / Real.sqrt n) (by positivity)
  refine ⟨r, h1, h2, h3, h4, h5.trans ?_⟩
  have hsq : (d / Real.sqrt n) ^ 2 * n / d = d := by
    rw [div_pow, Real.sq_sqrt hn0.le]; field_simp
  have : 3 * (10 * (d : ℝ) + (d / Real.sqrt n) ^ 2 * n / d) / (d / Real.sqrt n) =
      33 * Real.sqrt n := by
    rw [hsq]
    field_simp
    ring
  rw [this]
  nlinarith

end EllipsoidFitting.TighterWindow.Hybrid.Sym
