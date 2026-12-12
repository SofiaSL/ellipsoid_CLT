import tighter.barriers
import tighter.quadratic_form_matrix

/-!
# The log-determinant barrier along lines (worker A05)

For `R ≻ 0` and a symmetric direction `S`, write `R = P Pᵀ` (`P = U diag(√λ)`), `Q = P⁻¹`,
`M = Q S Qᵀ` with eigenvalues `μₖ`. Then

  `R + tS = P (I + tM) Pᵀ`,  `det(R + tS) = det R · ∏ₖ (1 + tμₖ)`,
  `R + tS ≻ 0 ↔ ∀ k, 1 + tμₖ > 0`,

and `φ(t) = -log det(R + tS) = -log det R - ∑ₖ log(1 + tμₖ)` on the feasible set. This gives
KS Definition 2.7 for `B₊ = -log det` along every line:

* `logDet_line_deriv` : derivatives `φ' = -∑ μ/(1+tμ)`, `φ'' = ∑ μ²/(1+tμ)²`,
  `φ''' = -2 ∑ μ³/(1+tμ)³`; convexity and (SC) `|φ'''| ≤ 2 φ''^{3/2}`;
* `logDet_line_blowup` : `φ → ∞` at the first boundary point;
* `logDet_line_second_zero` : `φ''(0) = tr(S R⁻¹ S R⁻¹)`.
-/

open Matrix Real Set Filter Topology

-- Unfolding Mathlib's `eigenvectorUnitary` coercion in defeq checks needs a deeper recursion limit.
set_option maxRecDepth 10000

namespace EllipsoidFitting.TighterWindow.KS214

variable {d : ℕ}

section Factor

variable {R : SqMat d}

/-- `U` of the eigendecomposition of `R`. -/
noncomputable def eigU' (hR : R.PosDef) : SqMat d := (hR.1.eigenvectorUnitary : SqMat d)
/-- `P = U diag(√λ)`. -/
noncomputable def facP (hR : R.PosDef) : SqMat d :=
  eigU' hR * diagonal fun i => √(hR.1.eigenvalues i)
/-- `Q = diag(1/√λ) Uᵀ = P⁻¹`. -/
noncomputable def facQ (hR : R.PosDef) : SqMat d :=
  (diagonal fun i => (√(hR.1.eigenvalues i))⁻¹) * star (eigU' hR)

theorem eigU'_mul_star (hR : R.PosDef) : eigU' hR * star (eigU' hR) = 1 := by
  simp [eigU']

theorem star_mul_eigU' (hR : R.PosDef) : star (eigU' hR) * eigU' hR = 1 := by
  simp [eigU']

variable (hR : R.PosDef)

theorem sqrt_eig_pos (i : Fin d) : 0 < √(hR.1.eigenvalues i) :=
  Real.sqrt_pos.mpr (hR.eigenvalues_pos i)

theorem diag_sqrt_mul_inv :
    (diagonal fun i => √(hR.1.eigenvalues i)) * (diagonal fun i => (√(hR.1.eigenvalues i))⁻¹) =
      1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; exact mul_inv_cancel₀ (sqrt_eig_pos hR i).ne'

theorem diag_inv_mul_sqrt :
    (diagonal fun i => (√(hR.1.eigenvalues i))⁻¹) * (diagonal fun i => √(hR.1.eigenvalues i)) =
      1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; exact inv_mul_cancel₀ (sqrt_eig_pos hR i).ne'

theorem facP_mul_facQ : facP hR * facQ hR = 1 := by
  unfold facP facQ
  rw [show eigU' hR * diagonal (fun i => √(hR.1.eigenvalues i)) *
      (diagonal (fun i => (√(hR.1.eigenvalues i))⁻¹) * star (eigU' hR)) =
      eigU' hR * ((diagonal fun i => √(hR.1.eigenvalues i)) *
        (diagonal fun i => (√(hR.1.eigenvalues i))⁻¹)) * star (eigU' hR) by
    simp only [Matrix.mul_assoc]]
  rw [diag_sqrt_mul_inv hR, Matrix.mul_one, eigU'_mul_star hR]

theorem facQ_mul_facP : facQ hR * facP hR = 1 := by
  unfold facP facQ
  rw [show (diagonal fun i => (√(hR.1.eigenvalues i))⁻¹) * star (eigU' hR) *
      (eigU' hR * diagonal fun i => √(hR.1.eigenvalues i)) =
      (diagonal fun i => (√(hR.1.eigenvalues i))⁻¹) * (star (eigU' hR) * eigU' hR) *
        diagonal fun i => √(hR.1.eigenvalues i) by simp only [Matrix.mul_assoc]]
  rw [star_mul_eigU' hR, Matrix.mul_one, diag_inv_mul_sqrt hR]

omit hR in
theorem star_diag_real (f : Fin d → ℝ) : star (diagonal f) = diagonal f := by
  rw [star_eq_conjTranspose, diagonal_conjTranspose]; simp

theorem facP_mul_star : facP hR * star (facP hR) = R := by
  have hspec := hR.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  unfold facP
  rw [star_mul, star_diag_real]
  rw [show eigU' hR * diagonal (fun i => √(hR.1.eigenvalues i)) *
      (diagonal (fun i => √(hR.1.eigenvalues i)) * star (eigU' hR)) =
      eigU' hR * ((diagonal fun i => √(hR.1.eigenvalues i)) *
        diagonal fun i => √(hR.1.eigenvalues i)) * star (eigU' hR) by
    simp only [Matrix.mul_assoc]]
  rw [diagonal_mul_diagonal]
  have e : (fun i => √(hR.1.eigenvalues i) * √(hR.1.eigenvalues i)) =
      (RCLike.ofReal ∘ hR.1.eigenvalues : Fin d → ℝ) := by
    funext i; simp [Real.mul_self_sqrt (hR.eigenvalues_pos i).le]
  rw [e]
  unfold eigU'
  exact hspec.symm

theorem isUnit_facP : IsUnit (facP hR) := by
  have h : IsUnit (facP hR).det := isUnit_det_of_right_inverse (facP_mul_facQ hR)
  exact (Matrix.isUnit_iff_isUnit_det (facP hR)).mpr h

/-- `Qᵀ Q = R⁻¹`. -/
theorem star_facQ_mul_facQ : star (facQ hR) * facQ hR = R⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  have h := facP_mul_star hR
  calc star (facQ hR) * facQ hR * R = star (facQ hR) * facQ hR * (facP hR * star (facP hR)) := by
        rw [h]
    _
      = star (facQ hR) * (facQ hR * facP hR) * star (facP hR) := by simp only [Matrix.mul_assoc]
    _ = star (facP hR * facQ hR) := by rw [facQ_mul_facP, Matrix.mul_one, star_mul]
    _ = 1 := by rw [facP_mul_facQ, star_one]

end Factor

section Line

variable {R S : SqMat d}

/-- `M = Q S Qᵀ`. -/
noncomputable def lineM (hR : R.PosDef) (S : SqMat d) : SqMat d := facQ hR * S * star (facQ hR)

theorem lineM_isHermitian (hR : R.PosDef) (hS : S.IsHermitian) : (lineM hR S).IsHermitian := by
  unfold lineM
  rw [star_eq_conjTranspose]
  exact isHermitian_mul_mul_conjTranspose _ hS

variable (hR : R.PosDef) (hS : S.IsHermitian)

omit hS in
/-- `R + tS = P (I + tM) Pᵀ`. -/
theorem line_factor (t : ℝ) :
    R + t • S = facP hR * ((1 : ℝ) • (1 : SqMat d) + t • lineM hR S) * star (facP hR) := by
  have hPQ := facP_mul_facQ hR
  have hsQP : star (facQ hR) * star (facP hR) = 1 := by rw [← star_mul, hPQ, star_one]
  rw [one_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, facP_mul_star hR,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  unfold lineM
  calc S = (facP hR * facQ hR) * S * (star (facQ hR) * star (facP hR)) := by
        rw [hPQ, hsQP, Matrix.one_mul, Matrix.mul_one]
    _ = facP hR * (facQ hR * S * star (facQ hR)) * star (facP hR) := by
        simp only [Matrix.mul_assoc]

include hS in
/-- `det(R + tS) = det R · ∏ₖ (1 + t μₖ)`. -/
theorem det_line (t : ℝ) :
    (R + t • S).det = R.det * ∏ k, (1 + t * (lineM_isHermitian hR hS).eigenvalues k) := by
  have h := congrArg Matrix.det (facP_mul_star hR)
  rw [det_mul] at h
  rw [line_factor hR t, det_mul, det_mul,
    det_smul_one_add_smul_eq_prod (lineM_isHermitian hR hS), ← h]
  ring

include hS in
/-- `R + tS ≻ 0 ↔ ∀ k, 1 + t μₖ > 0`. -/
theorem posDef_line_iff (t : ℝ) :
    (R + t • S).PosDef ↔ ∀ k, 0 < 1 + t * (lineM_isHermitian hR hS).eigenvalues k := by
  set hM := lineM_isHermitian hR hS
  rw [line_factor hR t, (isUnit_facP hR).posDef_star_right_conjugate_iff]
  set V := (hM.eigenvectorUnitary : SqMat d)
  have hspec := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hVV : V * star V = 1 := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
  have hrep : (1 : ℝ) • (1 : SqMat d) + t • lineM hR S =
      V * (diagonal fun k => 1 + t * hM.eigenvalues k) * star V := by
    have hdiag : diagonal (fun k => 1 + t * hM.eigenvalues k) =
        (1 : ℝ) • (1 : SqMat d) + t • diagonal (RCLike.ofReal ∘ hM.eigenvalues) := by
      ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
    conv_lhs => rw [hspec]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hVV, Matrix.mul_smul, Matrix.smul_mul]
  have hVu : IsUnit V := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse hVV)
  rw [hrep, hVu.posDef_star_right_conjugate_iff, posDef_diagonal_iff]

end Line

/-! ## The line function and its derivatives -/

section Deriv

variable (μ : Fin d → ℝ)

/-- Feasibility of the factors. -/
def lineFeas (t : ℝ) : Prop := ∀ k, 0 < 1 + t * μ k

theorem isOpen_lineFeas : IsOpen {t : ℝ | lineFeas μ t} := by
  have : {t : ℝ | lineFeas μ t} = ⋂ k, {t : ℝ | 0 < 1 + t * μ k} := by
    ext t; simp [lineFeas]
  rw [this]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop)

noncomputable def ld1 (t : ℝ) : ℝ := -∑ k, μ k / (1 + t * μ k)
noncomputable def ld2 (t : ℝ) : ℝ := ∑ k, μ k ^ 2 / (1 + t * μ k) ^ 2
noncomputable def ld3 (t : ℝ) : ℝ := -(2 * ∑ k, μ k ^ 3 / (1 + t * μ k) ^ 3)

theorem hasDerivAt_log_factor (k : Fin d) {t : ℝ} (ht : 0 < 1 + t * μ k) :
    HasDerivAt (fun s => Real.log (1 + s * μ k)) (μ k / (1 + t * μ k)) t := by
  have h : HasDerivAt (fun s : ℝ => 1 + s * μ k) (μ k) t := by
    simpa using ((hasDerivAt_id t).mul_const (μ k)).const_add 1
  simpa using h.log ht.ne'

theorem hasDerivAt_ld0 (c : ℝ) {t : ℝ} (ht : lineFeas μ t) :
    HasDerivAt (fun s => c - ∑ k, Real.log (1 + s * μ k)) (ld1 μ t) t := by
  have := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hasDerivAt_log_factor μ k (ht k))
  simpa [ld1] using this.const_sub c

theorem hasDerivAt_ld1 {t : ℝ} (ht : lineFeas μ t) : HasDerivAt (ld1 μ) (ld2 μ t) t := by
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin d)), HasDerivAt (fun s => μ k / (1 + s * μ k))
      (-(μ k ^ 2 / (1 + t * μ k) ^ 2)) t := by
    intro k _
    have h : HasDerivAt (fun s : ℝ => 1 + s * μ k) (μ k) t := by
      simpa using ((hasDerivAt_id t).mul_const (μ k)).const_add 1
    have := (hasDerivAt_const t (μ k)).div h (ht k).ne'
    convert this using 1
    field_simp
    ring
  have := (HasDerivAt.fun_sum hk).neg
  unfold ld1 ld2
  convert this using 1
  simp [Finset.sum_neg_distrib]

theorem hasDerivAt_ld2 {t : ℝ} (ht : lineFeas μ t) : HasDerivAt (ld2 μ) (ld3 μ t) t := by
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin d)), HasDerivAt (fun s => μ k ^ 2 / (1 + s * μ k) ^ 2)
      (-(2 * (μ k ^ 3 / (1 + t * μ k) ^ 3))) t := by
    intro k _
    have h : HasDerivAt (fun s : ℝ => (1 + s * μ k) ^ 2) (2 * (1 + t * μ k) * μ k) t := by
      have := (((hasDerivAt_id t).mul_const (μ k)).const_add 1).pow 2
      exact this.congr_deriv (by norm_num)
    have := (hasDerivAt_const t (μ k ^ 2)).div h (pow_ne_zero 2 (ht k).ne')
    convert this using 1
    field_simp
    ring
  have := HasDerivAt.fun_sum hk
  unfold ld2 ld3
  convert this using 1
  rw [Finset.sum_neg_distrib, Finset.mul_sum]

theorem ld2_nonneg (t : ℝ) : 0 ≤ ld2 μ t := by
  unfold ld2; exact Finset.sum_nonneg fun k _ => by positivity

/-- (SC): `|φ'''| ≤ 2 φ'' √φ''`. -/
theorem ld_sc (t : ℝ) : |ld3 μ t| ≤ 2 * (ld2 μ t * √(ld2 μ t)) := by
  set x : Fin d → ℝ := fun k => μ k / (1 + t * μ k)
  have h2 : ld2 μ t = ∑ k, x k ^ 2 := by
    unfold ld2; exact Finset.sum_congr rfl fun k _ => by simp [x, div_pow]
  have h3 : ld3 μ t = -(2 * ∑ k, x k ^ 3) := by
    unfold ld3; congr 2; exact Finset.sum_congr rfl fun k _ => by simp [x, div_pow]
  rw [h3, h2, abs_neg, abs_mul, abs_two]
  set s := ∑ k, x k ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hxk : ∀ k, |x k| ≤ √s := fun k => by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => x k ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k))
  have : |∑ k, x k ^ 3| ≤ s * √s := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [show x k ^ 3 = x k ^ 2 * x k by ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hxk k) (sq_nonneg _)
  linarith

end Deriv

/-! ## Assembly along `t ↦ R + tS` -/

section Assembly

variable {R S : SqMat d} (hR : R.PosDef) (hS : S.IsHermitian)
include hR hS

/-- On the feasible set, `-log det(R + tS) = -log det R - ∑ log(1 + tμₖ)`. -/
theorem logDet_line_eq {t : ℝ} (ht : lineFeas (lineM_isHermitian hR hS).eigenvalues t) :
    logDetBarrier (R + t • S) =
      -Real.log R.det - ∑ k, Real.log (1 + t * (lineM_isHermitian hR hS).eigenvalues k) := by
  unfold logDetBarrier
  rw [det_line hR hS t, Real.log_mul (hR.det_pos).ne'
    (Finset.prod_ne_zero_iff.mpr fun k _ => (ht k).ne'), Real.log_prod]
  · ring
  · intro k _; exact (ht k).ne'

theorem lineFeas_iff (t : ℝ) :
    lineFeas (lineM_isHermitian hR hS).eigenvalues t ↔ (R + t • S).PosDef :=
  (posDef_line_iff hR hS t).symm

/-- Derivatives, convexity and (SC) of `t ↦ -log det(R + tS)` on the feasible set. -/
theorem logDet_line_deriv {t : ℝ} (ht : (R + t • S).PosDef) :
    let μ := (lineM_isHermitian hR hS).eigenvalues
    HasDerivAt (fun s : ℝ => logDetBarrier (R + s • S)) (ld1 μ t) t ∧
      HasDerivAt (ld1 μ) (ld2 μ t) t ∧ HasDerivAt (ld2 μ) (ld3 μ t) t ∧
      0 ≤ ld2 μ t ∧ |ld3 μ t| ≤ 2 * (ld2 μ t * √(ld2 μ t)) := by
  intro μ
  have hf : lineFeas μ t := (lineFeas_iff hR hS t).mpr ht
  refine ⟨?_, hasDerivAt_ld1 μ hf, hasDerivAt_ld2 μ hf, ld2_nonneg μ t, ld_sc μ t⟩
  have hev : (fun s : ℝ => -Real.log R.det - ∑ k, Real.log (1 + s * μ k)) =ᶠ[𝓝 t]
      fun s : ℝ => logDetBarrier (R + s • S) := by
    filter_upwards [(isOpen_lineFeas μ).mem_nhds hf] with s hs
    exact (logDet_line_eq hR hS hs).symm
  exact (hasDerivAt_ld0 μ _ hf).congr_of_eventuallyEq hev.symm

/-- Blow-up at the first infeasible point. -/
theorem logDet_line_blowup {t₀ : ℝ} (ht₀ : 0 < t₀) (hfeas : ∀ t ∈ Ico 0 t₀, (R + t • S).PosDef)
    (hnot : ¬ (R + t₀ • S).PosDef) :
    Tendsto (fun s : ℝ => logDetBarrier (R + s • S)) (𝓝[<] t₀) atTop := by
  set μ := (lineM_isHermitian hR hS).eigenvalues
  have hf : ∀ t ∈ Ico 0 t₀, lineFeas μ t := fun t ht => (lineFeas_iff hR hS t).mpr (hfeas t ht)
  have hnf : ¬ lineFeas μ t₀ := fun h => hnot ((lineFeas_iff hR hS t₀).mp h)
  simp only [lineFeas, not_forall, not_lt] at hnf
  obtain ⟨k, hk⟩ := hnf
  -- `1 + t μ_k > 0` on `[0, t₀)` and `≤ 0` at `t₀`, so `= 0` at `t₀`
  have hk0 : 1 + t₀ * μ k = 0 := by
    apply le_antisymm hk
    by_contra hneg
    push Not at hneg
    have hcont : Continuous (fun t : ℝ => 1 + t * μ k) := by fun_prop
    have hc : Tendsto (fun t => 1 + t * μ k) (𝓝[<] t₀) (𝓝 (1 + t₀ * μ k)) :=
      (hcont.tendsto t₀).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[<] t₀, 0 < 1 + t * μ k := by
      filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht using hf t ⟨ht.1.le, ht.2⟩ k
    have := ge_of_tendsto hc (hev.mono fun t ht => ht.le)
    linarith
  have hmem : ∀ᶠ t in 𝓝[<] t₀, t ∈ Ico 0 t₀ := by
    filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht using ⟨ht.1.le, ht.2⟩
  -- the `k`-th term tends to `+∞`
  have hpos : Tendsto (fun t => 1 + t * μ k) (𝓝[<] t₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ => 1 + t * μ k) := by fun_prop
      have := (hcont.tendsto t₀).mono_left (nhdsWithin_le_nhds (s := Iio t₀))
      simpa [hk0] using this
    · filter_upwards [hmem] with t ht using hf t ht k
  have hterm : Tendsto (fun t => -Real.log (1 + t * μ k)) (𝓝[<] t₀) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hpos)
  -- the other terms are bounded below by `-t₀ |μ_j|`
  set C := -Real.log R.det - ∑ j ∈ Finset.univ.erase k, t₀ * |μ j|
  have hrest : ∀ᶠ t in 𝓝[<] t₀,
      C ≤ -Real.log R.det - ∑ j ∈ Finset.univ.erase k, Real.log (1 + t * μ j) := by
    filter_upwards [hmem] with t ht
    have : ∑ j ∈ Finset.univ.erase k, Real.log (1 + t * μ j) ≤
        ∑ j ∈ Finset.univ.erase k, t₀ * |μ j| := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := Real.log_le_sub_one_of_pos (hf t ht j)
      have h2 : t * μ j ≤ t₀ * |μ j| := by
        calc t * μ j ≤ t * |μ j| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.1
          _ ≤ t₀ * |μ j| := mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg _)
      linarith
    simp only [C]; linarith
  have hsum := Filter.tendsto_atTop_add_left_of_le' (𝓝[<] t₀) C hrest hterm
  refine hsum.congr' ?_
  filter_upwards [hmem] with t ht
  rw [logDet_line_eq hR hS (hf t ht), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  ring

/-- `φ''(0) = ∑ μₖ² = tr(S R⁻¹ S R⁻¹)`. -/
theorem logDet_line_second_zero :
    ld2 (lineM_isHermitian hR hS).eigenvalues 0 = (S * R⁻¹ * S * R⁻¹).trace := by
  have hM := lineM_isHermitian hR hS
  have h1 : ld2 hM.eigenvalues 0 = ∑ k, hM.eigenvalues k ^ 2 := by
    unfold ld2; simp
  rw [h1, ← frobInner_self_eq_sum_eigenvalues_sq hM]
  unfold frobInner
  have hT : (lineM hR S)ᵀ = lineM hR S := by
    have := hM.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [hT, ← star_facQ_mul_facQ hR]
  unfold lineM
  calc (facQ hR * S * star (facQ hR) * (facQ hR * S * star (facQ hR))).trace
      = (facQ hR * (S * (star (facQ hR) * facQ hR) * S * star (facQ hR))).trace := by
        simp only [Matrix.mul_assoc]
    _ = (S * (star (facQ hR) * facQ hR) * S * star (facQ hR) * facQ hR).trace := by
        rw [Matrix.trace_mul_comm]
    _ = (S * (star (facQ hR) * facQ hR) * S * (star (facQ hR) * facQ hR)).trace := by
        simp only [Matrix.mul_assoc]

end Assembly

end EllipsoidFitting.TighterWindow.KS214
