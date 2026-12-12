import tighter.gaussian_width_psd
import tighter.gaussian_concentration_lipschitz
import tighter.gaussian_concentration_poincare

/-!
# Gaussian concentration and variance bounds on `MatE d` (proved)

We transport A07's Euclidean-Lipschitz concentration and Poincaré inequality on
`stdGaussianPi n` (`Fin n → ℝ`) to `stdGaussian (MatE d)` through the isometry
`embedMat : (Fin (d*d) → ℝ) → MatE d`.

* `stdGaussianPi_map_embedMat`: `(stdGaussianPi (d*d)).map embedMat = stdGaussian (MatE d)`.
* `concentration_matE`: for 1-Lipschitz `f : MatE d → ℝ` and `t ≥ 0`,
  `P(|f - E f| ≥ t) ≤ 2 exp(-2t²/π²)`.
* `integral_sq_sub_le_matE`: for 1-Lipschitz `f`, `E (f - E f)² ≤ 5/2` (from the Poincaré inequality
  for a smooth approximation), and `mean_ge_of_sq_mean`: `E f ≥ √(E f² - 5/2)` for `f ≥ 0`.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp Real
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting Concentration

variable {d : ℕ}

/-- The coordinate identification `Fin (d*d) ≃ Fin d × Fin d`. -/
def matIdx (d : ℕ) : Fin (d * d) ≃ Fin d × Fin d := finProdFinEquiv.symm

/-- The isometry `(Fin (d*d) → ℝ) → MatE d`. -/
def embedMat (y : Fin (d * d) → ℝ) : MatE d := toLp 2 fun p => y ((matIdx d).symm p)

theorem embedMat_sub (y y' : Fin (d * d) → ℝ) : embedMat y - embedMat y' = embedMat (y - y') := by
  ext p; simp [embedMat]

theorem norm_embedMat (y : Fin (d * d) → ℝ) : ‖embedMat y‖ = Real.sqrt (∑ k, y k ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [embedMat, Real.norm_eq_abs, sq_abs]
  exact Equiv.sum_comp (matIdx d).symm (fun k => y k ^ 2)

theorem continuous_embedMat : Continuous (embedMat (d := d)) := by
  unfold embedMat
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => continuous_apply _)

theorem measurable_embedMat : Measurable (embedMat (d := d)) := continuous_embedMat.measurable

theorem stdGaussianPi_map_embedMat :
    (stdGaussianPi (d * d)).map embedMat = stdGaussian (MatE d) := by
  set b := (EuclideanSpace.basisFun (Fin d × Fin d) ℝ).reindex (matIdx d).symm
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, stdGaussianPi]
  congr 1
  funext y
  ext p
  simp only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm, EuclideanSpace.basisFun_apply,
    embedMat]
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ((matIdx d).symm p)]
  · simp
  · intro k _ hk
    have : (matIdx d) k ≠ p := fun h => hk (by rw [← h]; simp)
    simp [this]
  · simp

theorem euclidLip_comp_embedMat {f : MatE d → ℝ} (hf : LipschitzWith 1 f) :
    EuclidLip (fun y => f (embedMat y)) 1 := by
  intro x y
  have := hf.dist_le_mul (embedMat x) (embedMat y)
  rw [Real.dist_eq, dist_eq_norm, embedMat_sub, norm_embedMat] at this
  simpa using this

theorem integral_matE_eq {f : MatE d → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(stdGaussian (MatE d)) = ∫ y, f (embedMat y) ∂(stdGaussianPi (d * d)) := by
  rw [← stdGaussianPi_map_embedMat, integral_map measurable_embedMat.aemeasurable
    hf.aestronglyMeasurable]

/-- **Lipschitz concentration on `MatE d`.** -/
theorem concentration_matE {f : MatE d → ℝ} (hf : LipschitzWith 1 f) {t : ℝ} (ht : 0 ≤ t) :
    stdGaussian (MatE d) {x | t ≤ |f x - ∫ y, f y ∂(stdGaussian (MatE d))|} ≤
      ENNReal.ofReal (2 * exp (-(2 * t ^ 2 / (π ^ 2 * 1 ^ 2)))) := by
  have hc := hf.continuous
  have hmeas : MeasurableSet {x : MatE d | t ≤ |f x - ∫ y, f y ∂(stdGaussian (MatE d))|} :=
    measurableSet_le measurable_const ((hc.sub continuous_const).abs.measurable)
  have hm := Measure.map_apply (μ := stdGaussianPi (d * d)) measurable_embedMat hmeas
  rw [stdGaussianPi_map_embedMat] at hm
  rw [hm, integral_matE_eq hc]
  exact gaussian_concentration_lipschitz one_pos (euclidLip_comp_embedMat hf) ht

theorem integrable_sq_of_lipschitz {f : MatE d → ℝ} (hf : LipschitzWith 1 f) :
    Integrable (fun x => f x ^ 2) (stdGaussian (MatE d)) := by
  have hn : Integrable (fun x : MatE d => 2 * f 0 ^ 2 + 2 * ‖x‖ ^ 2) (stdGaussian (MatE d)) :=
    (integrable_const _).add
      (((IsGaussian.memLp_two_id (μ := stdGaussian (MatE d))).integrable_norm_pow
        (by norm_num)).const_mul 2)
  refine hn.mono' (hf.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := hf.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at h1
  simp only [NNReal.coe_one, one_mul] at h1
  have h2 : |f x| ≤ |f 0| + ‖x‖ := by
    have := abs_sub_abs_le_abs_sub (f x) (f 0); linarith
  have h3 : f x ^ 2 ≤ (|f 0| + ‖x‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  nlinarith [sq_nonneg (|f 0| - ‖x‖), sq_abs (f 0)]

theorem integrable_of_lipschitz {f : MatE d → ℝ} (hf : LipschitzWith 1 f) :
    Integrable f (stdGaussian (MatE d)) := by
  have h2 : MemLp f 2 (stdGaussian (MatE d)) :=
    (memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).mpr
      (integrable_sq_of_lipschitz hf)
  exact h2.integrable one_le_two

/-- **Variance bound for 1-Lipschitz functions on `MatE d`**: `E (f - E f)² ≤ 5/2`. -/
theorem integral_sq_sub_le_matE {f : MatE d → ℝ} (hf : LipschitzWith 1 f) :
    ∫ x, (f x - ∫ y, f y ∂(stdGaussian (MatE d))) ^ 2 ∂(stdGaussian (MatE d)) ≤ 5 / 2 := by
  set μ := stdGaussian (MatE d)
  set m := ∫ y, f y ∂μ
  -- smooth approximation of `f ∘ embedMat`
  obtain ⟨F, hF, hFg, hFf⟩ := exists_smooth_approx zero_le_one (euclidLip_comp_embedMat hf)
    (δ := 1 / 100) (by norm_num)
  set γ := stdGaussianPi (d * d)
  set mF := ∫ y, F y ∂γ
  have hP := gaussian_poincare_pi_sq_div_eight hF zero_le_one hFg
  have hG : ∫ u, ∑ i, gradVec F u i ^ 2 ∂γ ≤ 1 := by
    have hint : Integrable (fun u => ∑ i, gradVec F u i ^ 2) γ := by
      refine (integrable_const (1 : ℝ)).mono' (continuous_gradNormSq hF).aestronglyMeasurable
        (ae_of_all _ fun u => ?_)
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simpa using sum_sq_gradVec_le hFg u
    calc ∫ u, ∑ i, gradVec F u i ^ 2 ∂γ ≤ ∫ _u, (1 : ℝ) ∂γ :=
          integral_mono hint (integrable_const _) fun u => by simpa using sum_sq_gradVec_le hFg u
      _ = 1 := by simp
  have hπ : π ^ 2 / 8 ≤ 1241 / 1000 := by
    have := pi_lt_d2; nlinarith [pi_pos]
  have hVF : ∫ y, (F y - mF) ^ 2 ∂γ ≤ 1241 / 1000 :=
    hP.trans (by nlinarith [pi_pos, sq_nonneg π])
  -- `E (f - m)² ≤ E (f - mF)² ≤ 2 E (F - mF)² + 2 δ²`
  have hfi := integrable_of_lipschitz hf
  have hf2 := integrable_sq_of_lipschitz hf
  have hF2 : MemLp F 2 γ := memLp_two_of_gradBound hF zero_le_one hFg
  have hFi : Integrable F γ := hF2.integrable one_le_two
  have hFsq : Integrable (fun y => (F y - mF) ^ 2) γ :=
    (hF2.sub (memLp_const mF)).integrable_sq
  -- transfer `E (f - c)²` to `γ`
  have hT : ∀ c : ℝ, ∫ x, (f x - c) ^ 2 ∂μ = ∫ y, (f (embedMat y) - c) ^ 2 ∂γ := fun c =>
    integral_matE_eq ((hf.continuous.sub continuous_const).pow 2)
  have hfc : ∀ c : ℝ, Integrable (fun x => (f x - c) ^ 2) μ := fun c => by
    have : (fun x => (f x - c) ^ 2) = fun x => f x ^ 2 - 2 * c * f x + c ^ 2 := by
      funext x; ring
    rw [this]; exact (hf2.sub (hfi.const_mul _)).add (integrable_const _)
  have h1 : ∫ x, (f x - m) ^ 2 ∂μ ≤ ∫ x, (f x - mF) ^ 2 ∂μ := by
    -- `E (f - c)² = E (f - m)² + (m - c)²`
    have e : ∀ c : ℝ, ∫ x, (f x - c) ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ - 2 * c * m + c ^ 2 := by
      intro c
      have : (fun x => (f x - c) ^ 2) = fun x => f x ^ 2 - 2 * c * f x + c ^ 2 := by
        funext x; ring
      have hA : Integrable (fun x => f x ^ 2 - 2 * c * f x) μ := hf2.sub (hfi.const_mul _)
      rw [this, integral_add hA (integrable_const _), integral_sub hf2 (hfi.const_mul _),
        integral_const_mul, integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      rfl
    rw [e m, e mF]; nlinarith [sq_nonneg (m - mF)]
  have h2 : ∫ y, (f (embedMat y) - mF) ^ 2 ∂γ ≤ ∫ y, (2 * (F y - mF) ^ 2 + 2 * (1 / 100) ^ 2) ∂γ := by
    refine integral_mono ?_ ((hFsq.const_mul 2).add (integrable_const _)) fun y => ?_
    · have h' : Integrable (fun x => (f x - mF) ^ 2) ((stdGaussianPi (d * d)).map embedMat) := by
        rw [stdGaussianPi_map_embedMat]; exact hfc mF
      exact h'.comp_measurable measurable_embedMat
    · have hy := hFf y
      have : (f (embedMat y) - mF) ^ 2 ≤ 2 * (F y - mF) ^ 2 + 2 * (F y - f (embedMat y)) ^ 2 := by
        nlinarith [sq_nonneg (F y - mF + (F y - f (embedMat y)))]
      have h3 : (F y - f (embedMat y)) ^ 2 ≤ (1 / 100) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      simp only at h3 ⊢
      linarith
  rw [integral_add (hFsq.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const] at h2
  simp only [smul_eq_mul, one_mul, probReal_univ]
    at h2
  calc ∫ x, (f x - m) ^ 2 ∂μ ≤ ∫ x, (f x - mF) ^ 2 ∂μ := h1
    _ = ∫ y, (f (embedMat y) - mF) ^ 2 ∂γ := hT mF
    _ ≤ 2 * ∫ y, (F y - mF) ^ 2 ∂γ + 2 * (1 / 100) ^ 2 := h2
    _ ≤ 5 / 2 := by nlinarith

/-- **Mean from second moment.** For a 1-Lipschitz `f`, `(E f)² ≥ E f² - 5/2`. -/
theorem sq_mean_ge_matE {f : MatE d → ℝ} (hf : LipschitzWith 1 f) :
    ∫ x, f x ^ 2 ∂(stdGaussian (MatE d)) - 5 / 2 ≤ (∫ x, f x ∂(stdGaussian (MatE d))) ^ 2 := by
  set μ := stdGaussian (MatE d)
  set m := ∫ x, f x ∂μ
  have hV := integral_sq_sub_le_matE hf
  have hfi := integrable_of_lipschitz hf
  have hf2 := integrable_sq_of_lipschitz hf
  have : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 - 2 * m * f x + m ^ 2 := by
    funext x; ring
  have hA : Integrable (fun x => f x ^ 2 - 2 * m * f x) μ := hf2.sub (hfi.const_mul _)
  rw [this, integral_add hA (integrable_const _),
    integral_sub hf2 (hfi.const_mul _), integral_const_mul, integral_const] at hV
  simp only [probReal_univ, smul_eq_mul, one_mul] at hV
  nlinarith

end EllipsoidFitting.TighterWindow
