import Mathlib
import tighter.gaussian_concentration

/-!
# Gaussian concentration for Euclidean-Lipschitz functions

`EuclidLip f L`: `|f x − f y| ≤ L ‖x − y‖₂` for all `x, y` (Euclidean norm, written out).

* `exists_smooth_approx`: for `L ≥ 0` and `δ > 0` there is a `C¹` function `F` with
  `GradBound F L` and `|F − f| ≤ δ` everywhere. `F` is the convolution of `f` with a normalized
  smooth bump supported in a small sup-norm ball.
* `gaussian_concentration_lipschitz`: for `L > 0` and `t ≥ 0`,
  `γₙ {t ≤ |f − E f|} ≤ 2 exp(−2 t² / (π² L²))`. This is the same constant as the `C¹` case,
  obtained by letting `δ → 0`.
* Corollaries: the Euclidean norm (`euclidLip_euclidNorm`, `gaussian_concentration_euclidNorm`)
  and finite minima/maxima (`euclidLip_inf'`, `euclidLip_sup'`, `gaussian_concentration_inf'`).
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow.Concentration

open EllipsoidFitting.TighterWindow

variable {n : ℕ}

/-- `f` is `L`-Lipschitz for the Euclidean norm. -/
def EuclidLip (f : (Fin n → ℝ) → ℝ) (L : ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2)

theorem EuclidLip.continuous {f : (Fin n → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : EuclidLip f L) :
    Continuous f := by
  refine (LipschitzWith.of_dist_le' (K := L * Real.sqrt n) fun x y => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  calc |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2) := hf x y
    _ ≤ L * (Real.sqrt n * ‖x - y‖) := by
        gcongr; exact sqrt_sum_sq_le (x - y)
    _ = _ := by ring

/-! ### Smoothing -/

/-- The derivative of a `C¹` Euclidean-Lipschitz function satisfies `GradBound`. -/
theorem gradBound_of_euclidLip {F : (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) {L : ℝ}
    (hL : 0 ≤ L) (hlip : EuclidLip F L) : GradBound F L := by
  intro x v
  have hd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hpath : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h0 : x + (0 : ℝ) • v = x := by simp
  have hg : HasDerivAt (fun s : ℝ => F (x + s • v)) (fderiv ℝ F x v) 0 := by
    have := (hd (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath
    rwa [h0] at this
  have hC : 0 ≤ L * Real.sqrt (∑ i, v i ^ 2) := by positivity
  have := hg.le_of_lip' hC (Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, h0]
    have h1 := hlip (x + s • v) x
    have h2 : ∑ i, ((x + s • v) i - x i) ^ 2 = s ^ 2 * ∑ i, v i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    rw [h2, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs] at h1
    calc |F (x + s • v) - F x| ≤ L * (|s| * Real.sqrt (∑ i, v i ^ 2)) := h1
      _ = L * Real.sqrt (∑ i, v i ^ 2) * |s| := by ring)
  simpa [Real.norm_eq_abs] using this

/-- **Smoothing.** A Euclidean-`L`-Lipschitz function is uniformly `δ`-close to a `C¹` function
with `GradBound F L`. -/
theorem exists_smooth_approx {f : (Fin n → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : EuclidLip f L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 F ∧ GradBound F L ∧ ∀ x, |F x - f x| ≤ δ := by
  have hfc := hf.continuous hL
  set K := L * Real.sqrt n with hKdef
  have hK : 0 ≤ K := by positivity
  set R := δ / (K + 1) with hRdef
  have hR : 0 < R := div_pos hδ (by linarith)
  have hKR : K * R ≤ δ := by
    rw [hRdef, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  let b : ContDiffBump (0 : Fin n → ℝ) :=
    { rIn := R / 2, rOut := R, rIn_pos := half_pos hR, rIn_lt_rOut := half_lt_self hR }
  set φ := b.normed volume with hφ
  set F := MeasureTheory.convolution f φ (ContinuousLinearMap.lsmul ℝ ℝ) volume with hFdef
  have hFeq : ∀ x, F x = ∫ t, f (x - t) * φ t := by
    intro x
    rw [hFdef, convolution_eq_swap]
    simp [smul_eq_mul]
  have hint : ∀ x, Integrable (fun t => f (x - t) * φ t) := by
    intro x
    refine Continuous.integrable_of_hasCompactSupport
      ((hfc.comp (continuous_const.sub continuous_id)).mul b.continuous_normed) ?_
    exact b.hasCompactSupport_normed.mul_left
  have hφint : Integrable φ := b.integrable_normed
  have hφ1 : ∫ t, φ t = 1 := b.integral_normed
  have hsupp : ∀ t, φ t ≠ 0 → ‖t‖ < R := by
    intro t ht
    have : t ∈ Function.support φ := ht
    rw [hφ, b.support_normed_eq] at this
    simpa using this
  have hcd : ContDiff ℝ 1 F := by
    rw [hFdef]
    exact b.hasCompactSupport_normed.contDiff_convolution_right _ hfc.locallyIntegrable
      b.contDiff_normed
  -- Lipschitz
  have hlipF : EuclidLip F L := by
    intro x y
    rw [hFeq, hFeq, ← integral_sub (hint x) (hint y)]
    have hb : Integrable (fun t => L * Real.sqrt (∑ i, (x i - y i) ^ 2) * φ t) :=
      hφint.const_mul _
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hb (Eventually.of_forall fun t => ?_)).trans ?_
    · rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (b.nonneg_normed t)]
      refine mul_le_mul_of_nonneg_right ?_ (b.nonneg_normed t)
      have := hf (x - t) (y - t)
      simpa using this
    · rw [integral_const_mul, hφ1, mul_one]
  refine ⟨F, hcd, gradBound_of_euclidLip hcd hL hlipF, fun x => ?_⟩
  have hfx : f x = ∫ t, f x * φ t := by rw [integral_const_mul, hφ1, mul_one]
  rw [hFeq, hfx, ← integral_sub (hint x) (hφint.const_mul _)]
  have hb : Integrable (fun t => K * R * φ t) := hφint.const_mul _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hb (Eventually.of_forall fun t => ?_)).trans ?_
  · rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (b.nonneg_normed t)]
    by_cases ht : φ t = 0
    · have ht' : b.normed volume t = 0 := ht
      simp [ht', ht]
    refine mul_le_mul_of_nonneg_right ?_ (b.nonneg_normed t)
    have h1 := hf (x - t) x
    have h2 : ∑ i, ((x - t) i - x i) ^ 2 = ∑ i, t i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by simp
    rw [h2] at h1
    calc |f (x - t) - f x| ≤ L * Real.sqrt (∑ i, t i ^ 2) := h1
      _ ≤ L * (Real.sqrt n * ‖t‖) := by gcongr; exact sqrt_sum_sq_le t
      _ = K * ‖t‖ := by rw [hKdef]; ring
      _ ≤ K * R := by gcongr; exact (hsupp t ht).le
  · rw [integral_const_mul, hφ1, mul_one]; exact hKR

/-! ### Concentration -/

theorem integrable_of_euclidLip {f : (Fin n → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : EuclidLip f L) : Integrable f (stdGaussianPi n) := by
  obtain ⟨F, hF, hFg, hFf⟩ := exists_smooth_approx hL hf one_pos
  have hFi := integrable_of_gradBound hF hL hFg
  refine (hFi.norm.add (integrable_const 1)).mono' (hf.continuous hL).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have := hFf x
  show |f x| ≤ |F x| + 1
  have := abs_sub_abs_le_abs_sub (f x) (F x)
  rw [abs_sub_comm] at this
  linarith

/-- **Gaussian concentration for Euclidean-Lipschitz functions** (constant `2/π²`). -/
theorem gaussian_concentration_lipschitz {f : (Fin n → ℝ) → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : EuclidLip f L) {t : ℝ} (ht : 0 ≤ t) :
    stdGaussianPi n {x | t ≤ |f x - ∫ y, f y ∂stdGaussianPi n|} ≤
      ENNReal.ofReal (2 * exp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))) := by
  set m := ∫ y, f y ∂stdGaussianPi n
  rcases ht.eq_or_lt with rfl | htpos
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    simp
  set u : ℝ → ℝ≥0∞ := fun δ => ENNReal.ofReal (2 * exp (-(2 * (t - 2 * δ) ^ 2 / (π ^ 2 * L ^ 2))))
  have hu : Continuous u := by
    refine ENNReal.continuous_ofReal.comp (continuous_const.mul (Continuous.rexp ?_))
    exact ((continuous_const.mul ((continuous_const.sub (continuous_const.mul continuous_id)).pow
      2)).div_const _).neg
  have hlim : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) := (hu.tendsto 0).mono_left nhdsWithin_le_nhds
  have hu0 : u 0 = ENNReal.ofReal (2 * exp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))) := by
    simp [u]
  rw [← hu0]
  have hfi := integrable_of_euclidLip hL.le hf
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t / 2 by linarith)] with δ hδ
  obtain ⟨F, hF, hFg, hFf⟩ := exists_smooth_approx hL.le hf hδ.1
  have hFi := integrable_of_gradBound hF hL.le hFg
  set mF := ∫ y, F y ∂stdGaussianPi n
  have hmm : |mF - m| ≤ δ := by
    have := norm_integral_le_of_norm_le_const (μ := stdGaussianPi n)
      (f := fun x => F x - f x) (C := δ) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hFf x)
    rw [integral_sub hFi hfi, probReal_univ, mul_one, Real.norm_eq_abs] at this
    exact this
  have hsub : {x | t ≤ |f x - m|} ⊆ {x | t - 2 * δ ≤ |F x - mF|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have h1 := hFf x
    have h2 : |f x - m| ≤ |F x - mF| + |F x - f x| + |mF - m| := by
      calc |f x - m| = |(F x - mF) - (F x - f x) + (mF - m)| := by ring_nf
        _ ≤ |(F x - mF) - (F x - f x)| + |mF - m| := abs_add_le _ _
        _ ≤ |F x - mF| + |F x - f x| + |mF - m| := by
            gcongr; exact abs_sub _ _
    linarith
  have hconc := gaussian_concentration hF hL hFg (t := t - 2 * δ) (by linarith [hδ.2])
  exact (measure_mono hsub).trans hconc

/-! ### Corollaries -/

/-- The Euclidean norm `‖g‖₂ = √(∑ gᵢ²)`. -/
noncomputable def euclidNorm (g : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, g i ^ 2)

theorem euclidNorm_eq (g : Fin n → ℝ) :
    euclidNorm g = ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Fin n))‖ := by
  rw [euclidNorm, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem euclidLip_euclidNorm : EuclidLip (euclidNorm (n := n)) 1 := by
  intro x y
  rw [euclidNorm_eq, euclidNorm_eq, one_mul]
  have h := abs_norm_sub_norm_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))
    (WithLp.toLp 2 y)
  have : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) - WithLp.toLp 2 y‖ =
      Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    rw [← WithLp.toLp_sub, EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [this] at h
  exact h

/-- Concentration of the Euclidean norm of a standard Gaussian vector. -/
theorem gaussian_concentration_euclidNorm {t : ℝ} (ht : 0 ≤ t) :
    stdGaussianPi n {g | t ≤ |euclidNorm g - ∫ h, euclidNorm h ∂stdGaussianPi n|} ≤
      ENNReal.ofReal (2 * exp (-(2 * t ^ 2 / π ^ 2))) := by
  have := gaussian_concentration_lipschitz one_pos (euclidLip_euclidNorm (n := n)) ht
  simpa using this

/-- A finite minimum of Euclidean-`L`-Lipschitz functions is Euclidean-`L`-Lipschitz. -/
theorem euclidLip_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → (Fin n → ℝ) → ℝ} {L : ℝ} (hf : ∀ j ∈ s, EuclidLip (f j) L) :
    EuclidLip (fun x => s.inf' hs fun j => f j x) L := by
  have key : ∀ x y : Fin n → ℝ, (s.inf' hs fun j => f j x) - (s.inf' hs fun j => f j y) ≤
      L * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    intro x y
    obtain ⟨j, hj, hjy⟩ := Finset.exists_mem_eq_inf' hs fun j => f j y
    have h1 : (s.inf' hs fun j => f j x) ≤ f j x := Finset.inf'_le _ hj
    have h2 := (abs_le.mp (hf j hj x y)).2
    rw [hjy]; linarith
  intro x y
  rw [abs_le]
  constructor
  · have := key y x
    have hsym : ∑ i, (y i - x i) ^ 2 = ∑ i, (x i - y i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hsym] at this
    linarith
  · exact key x y

/-- A finite maximum of Euclidean-`L`-Lipschitz functions is Euclidean-`L`-Lipschitz. -/
theorem euclidLip_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → (Fin n → ℝ) → ℝ} {L : ℝ} (hf : ∀ j ∈ s, EuclidLip (f j) L) :
    EuclidLip (fun x => s.sup' hs fun j => f j x) L := by
  have key : ∀ x y : Fin n → ℝ, (s.sup' hs fun j => f j x) - (s.sup' hs fun j => f j y) ≤
      L * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    intro x y
    obtain ⟨j, hj, hjx⟩ := Finset.exists_mem_eq_sup' hs fun j => f j x
    have h1 : f j y ≤ (s.sup' hs fun j => f j y) := Finset.le_sup' (fun j => f j y) hj
    have h2 := (abs_le.mp (hf j hj x y)).2
    rw [hjx]; linarith
  intro x y
  rw [abs_le]
  constructor
  · have := key y x
    have hsym : ∑ i, (y i - x i) ^ 2 = ∑ i, (x i - y i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hsym] at this
    linarith
  · exact key x y

/-- Concentration of a finite minimum of Euclidean-`L`-Lipschitz functions. -/
theorem gaussian_concentration_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → (Fin n → ℝ) → ℝ} {L : ℝ} (hL : 0 < L) (hf : ∀ j ∈ s, EuclidLip (f j) L)
    {t : ℝ} (ht : 0 ≤ t) :
    stdGaussianPi n {x | t ≤ |(s.inf' hs fun j => f j x) -
        ∫ y, (s.inf' hs fun j => f j y) ∂stdGaussianPi n|} ≤
      ENNReal.ofReal (2 * exp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))) :=
  gaussian_concentration_lipschitz hL (euclidLip_inf' hs hf) ht

/-- Concentration of a finite maximum of Euclidean-`L`-Lipschitz functions. -/
theorem gaussian_concentration_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → (Fin n → ℝ) → ℝ} {L : ℝ} (hL : 0 < L) (hf : ∀ j ∈ s, EuclidLip (f j) L)
    {t : ℝ} (ht : 0 ≤ t) :
    stdGaussianPi n {x | t ≤ |(s.sup' hs fun j => f j x) -
        ∫ y, (s.sup' hs fun j => f j y) ∂stdGaussianPi n|} ≤
      ENNReal.ofReal (2 * exp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))) :=
  gaussian_concentration_lipschitz hL (euclidLip_sup' hs hf) ht

end EllipsoidFitting.TighterWindow.Concentration
