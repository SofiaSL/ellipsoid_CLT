import tighter.quadratic_form
import tighter.model_bridge
import linalg.operators

/-!
# Gaussian quadratic forms (Hanson–Wright via Laurent–Massart) (worker A05)

For a real symmetric `A` with eigenvalues `λ` and `g ~ N(0, I_k)` (`stdGaussianPi k`):

* `quadForm_sub_trace_law`: `gᵀ A g - Tr A` has the law of `∑ⱼ λⱼ (yⱼ² - 1)` with
  `y ~ N(0, I_k)` (orthonormal eigenbasis + basis independence of `stdGaussian`);
* `quadForm_upper_tail`, `quadForm_lower_tail` (PSD), `quadForm_two_sided`;
* `frobInner_self_eq_sum_eigenvalues_sq`: `‖A‖_F² = ∑ λⱼ²`; `abs_eigenvalues_le_of_QFBound`;
* `stdGaussianPoint_quadForm_two_sided` (the form requested by A03):
  `P(2 ‖A‖_F √x + 2 r x < |gᵀ A g - Tr A|) ≤ 2 exp (-x)` for `QFBound A r`, `r ≥ 0`, `x ≥ 0`;
* `measurableSet_quadForm_gt`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology Matrix WithLp
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow

variable {k : ℕ}

theorem isHermitian_of_isSymm' {A : Matrix (Fin k) (Fin k) ℝ} (h : A.IsSymm) : A.IsHermitian := by
  unfold Matrix.IsHermitian; rw [conjTranspose_eq_transpose_of_trivial]; exact h

/-- Orthonormality of the eigenvectors as plain vectors. -/
theorem eigenvectorBasis_dot {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) (i j : Fin k) :
    ⇑(hA.eigenvectorBasis i) ⬝ᵥ ⇑(hA.eigenvectorBasis j) = if i = j then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) j i
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [eq_comm] using h

/-- The vector `∑ⱼ yⱼ bⱼ` in the eigenbasis. -/
noncomputable def eigenCombo {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) (y : Fin k → ℝ) :
    Fin k → ℝ := ∑ j, y j • ⇑(hA.eigenvectorBasis j)

theorem quadForm_eigenCombo {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) (y : Fin k → ℝ) :
    eigenCombo hA y ⬝ᵥ (A *ᵥ eigenCombo hA y) = ∑ j, hA.eigenvalues j * y j ^ 2 := by
  unfold eigenCombo
  simp only [mulVec_sum, mulVec_smul, hA.mulVec_eigenvectorBasis, sum_dotProduct, dotProduct_sum,
    smul_dotProduct, dotProduct_smul, eigenvectorBasis_dot, smul_eq_mul]
  simp [Finset.sum_ite_eq']
  refine Finset.sum_congr rfl fun j _ => by ring

theorem qf_trace_eq_sum_eigenvalues {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) :
    A.trace = ∑ j, hA.eigenvalues j := by
  rw [hA.trace_eq_sum_eigenvalues]; simp

theorem quadForm_eigenCombo_sub_trace {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian)
    (y : Fin k → ℝ) :
    eigenCombo hA y ⬝ᵥ (A *ᵥ eigenCombo hA y) - A.trace = weightedChiSq hA.eigenvalues y := by
  rw [quadForm_eigenCombo, qf_trace_eq_sum_eigenvalues hA, weightedChiSq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Rotation to an orthonormal basis: `stdGaussianPi k U = stdGaussianPi k {y | ∑ yⱼ bⱼ ∈ U}`. -/
theorem stdGaussianPi_eigenCombo {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian)
    {U : Set (Fin k → ℝ)} (hU : MeasurableSet U) :
    stdGaussianPi k U = stdGaussianPi k {y | eigenCombo hA y ∈ U} := by
  set b := hA.eigenvectorBasis
  have h1 := map_pi_eq_stdGaussian (ι := Fin k)
  have h2 := stdGaussian_eq_map_pi_orthonormalBasis b
  have hT : MeasurableSet ((ofLp : EuclideanSpace ℝ (Fin k) → Fin k → ℝ) ⁻¹' U) :=
    (by fun_prop : Measurable (ofLp : EuclideanSpace ℝ (Fin k) → Fin k → ℝ)) hU
  have hφ : Measurable (fun x : Fin k → ℝ => ∑ i, x i • b i) := by fun_prop
  have e1 : stdGaussianPi k U = (stdGaussian (EuclideanSpace ℝ (Fin k))) (ofLp ⁻¹' U) := by
    rw [← h1, Measure.map_apply (measurable_toLp 2 _) hT]; rfl
  have e2 : (stdGaussian (EuclideanSpace ℝ (Fin k))) (ofLp ⁻¹' U) =
      stdGaussianPi k {y | eigenCombo hA y ∈ U} := by
    rw [h2, Measure.map_apply hφ hT]
    congr 1
    ext y
    simp [eigenCombo, b, ofLp_sum, ofLp_smul]
  rw [e1, e2]

/-- `gᵀ A g - Tr A` has the law of `∑ⱼ λⱼ (yⱼ² - 1)`. -/
theorem quadForm_sub_trace_law {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian)
    {S : Set ℝ} (hS : MeasurableSet S) :
    stdGaussianPi k {g | g ⬝ᵥ (A *ᵥ g) - A.trace ∈ S} =
      stdGaussianPi k {y | weightedChiSq hA.eigenvalues y ∈ S} := by
  have hm : Measurable fun g : Fin k → ℝ => g ⬝ᵥ (A *ᵥ g) - A.trace := by
    simp only [dotProduct, mulVec]; fun_prop
  rw [show {g : Fin k → ℝ | g ⬝ᵥ (A *ᵥ g) - A.trace ∈ S} =
    (fun g : Fin k → ℝ => g ⬝ᵥ (A *ᵥ g) - A.trace) ⁻¹' S from rfl,
    stdGaussianPi_eigenCombo hA (hm hS)]
  congr 1; ext y
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, quadForm_eigenCombo_sub_trace]

theorem quadForm_sub_trace_law_real {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (stdGaussianPi k).real {g | g ⬝ᵥ (A *ᵥ g) - A.trace ∈ S} =
      (stdGaussianPi k).real {y | weightedChiSq hA.eigenvalues y ∈ S} := by
  simp only [measureReal_def, quadForm_sub_trace_law hA hS]

/-- **Quadratic-form upper tail** (any symmetric `A`): with `∑ λ² ≤ F²`, `|λⱼ| ≤ M`. -/
theorem quadForm_upper_tail {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) {F M x : ℝ}
    (hF : 0 < F) (hM : 0 < M) (hlF : ∑ j, hA.eigenvalues j ^ 2 ≤ F ^ 2)
    (hlM : ∀ j, |hA.eigenvalues j| ≤ M) (hx : 0 ≤ x) :
    (stdGaussianPi k).real {g | 2 * F * √x + 2 * M * x ≤ g ⬝ᵥ (A *ᵥ g) - A.trace} ≤ exp (-x) := by
  have := quadForm_sub_trace_law_real hA (S := Set.Ici (2 * F * √x + 2 * M * x)) measurableSet_Ici
  simp only [Set.mem_Ici] at this
  rw [this]
  exact weightedChiSq_upper_tail _ hF hM hlF hlM hx

/-- **Quadratic-form lower tail** (PSD `A`). -/
theorem quadForm_lower_tail {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) {F x : ℝ}
    (hF : 0 < F) (hlF : ∑ j, hA.eigenvalues j ^ 2 ≤ F ^ 2) (hpsd : ∀ j, 0 ≤ hA.eigenvalues j)
    (hx : 0 ≤ x) :
    (stdGaussianPi k).real {g | g ⬝ᵥ (A *ᵥ g) - A.trace ≤ -(2 * F * √x)} ≤ exp (-x) := by
  have := quadForm_sub_trace_law_real hA (S := Set.Iic (-(2 * F * √x))) measurableSet_Iic
  simp only [Set.mem_Iic] at this
  rw [this]
  exact weightedChiSq_lower_tail _ hF hlF hpsd hx

/-- **Quadratic-form two-sided tail** (any symmetric `A`). -/
theorem quadForm_two_sided {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) {F M x : ℝ}
    (hF : 0 < F) (hM : 0 < M) (hlF : ∑ j, hA.eigenvalues j ^ 2 ≤ F ^ 2)
    (hlM : ∀ j, |hA.eigenvalues j| ≤ M) (hx : 0 ≤ x) :
    (stdGaussianPi k).real {g | 2 * F * √x + 2 * M * x ≤ |g ⬝ᵥ (A *ᵥ g) - A.trace|} ≤
      2 * exp (-x) := by
  have := quadForm_sub_trace_law_real hA
    (S := {z | 2 * F * √x + 2 * M * x ≤ |z|}) (measurableSet_le measurable_const measurable_abs)
  simp only [Set.mem_ofPred_eq] at this
  rw [this]
  exact weightedChiSq_two_sided _ hF hM hlF hlM hx

/-! ## Frobenius norm and operator bound through the eigenvalues -/

theorem qf_eigenvalue_eq_quad {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) (j : Fin k) :
    hA.eigenvalues j = ⇑(hA.eigenvectorBasis j) ⬝ᵥ (A *ᵥ ⇑(hA.eigenvectorBasis j)) := by
  rw [hA.mulVec_eigenvectorBasis, dotProduct_smul, eigenvectorBasis_dot]; simp

/-- `QFBound A r` bounds every eigenvalue: `|λⱼ| ≤ r`. -/
theorem abs_eigenvalues_le_of_QFBound {A : Mat k} {r : ℝ} (hQ : QFBound A r)
    (hA : A.IsHermitian) (j : Fin k) : |hA.eigenvalues j| ≤ r := by
  have h := hQ.2 ⇑(hA.eigenvectorBasis j)
  rw [eigenvectorBasis_dot, ite_eq_left rfl, mul_one, ← qf_eigenvalue_eq_quad] at h
  exact h

/-- `‖A‖_F² = ∑ λⱼ²` for symmetric `A`. -/
theorem frobInner_self_eq_sum_eigenvalues_sq {A : Mat k} (hA : A.IsHermitian) :
    frobInner A A = ∑ j, hA.eigenvalues j ^ 2 := by
  set U : Matrix (Fin k) (Fin k) ℝ := (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  set D : Matrix (Fin k) (Fin k) ℝ := diagonal hA.eigenvalues
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * D * star U := by
    have := hA.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, U, D] using this
  have hT : Aᵀ = A := by
    have := hA; unfold Matrix.IsHermitian at this
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  unfold frobInner
  rw [hT]
  have : (A * A).trace = (D * D).trace := by
    rw [hspec]
    calc (U * D * star U * (U * D * star U)).trace
        = (U * (D * (star U * U) * D) * star U).trace := by simp only [Matrix.mul_assoc]
      _ = (star U * U * (D * D)).trace := by
          rw [hU, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
      _ = (D * D).trace := by rw [hU, Matrix.one_mul]
  rw [this, diagonal_mul_diagonal]
  simp [trace_diagonal, sq]

/-! ## The form requested by A03 -/

theorem measurableSet_quadForm_gt (A : Mat k) (t : ℝ) :
    MeasurableSet {g : Fin k → ℝ | t < |g ⬝ᵥ (A *ᵥ g) - A.trace|} := by
  have hm : Measurable fun g : Fin k → ℝ => |g ⬝ᵥ (A *ᵥ g) - A.trace| := by
    simp only [dotProduct, mulVec]; fun_prop
  exact measurableSet_lt measurable_const hm

/-- **Two-sided Gaussian quadratic-form tail** for `QFBound A r`:
`P(2 ‖A‖_F √x + 2 r x < |gᵀ A g - Tr A|) ≤ 2 exp (-x)`. -/
theorem stdGaussianPoint_quadForm_two_sided {d : ℕ} (A : Mat d) {r x : ℝ} (hA : QFBound A r)
    (hr : 0 ≤ r) (hx : 0 ≤ x) :
    stdGaussianPoint d {g | 2 * Real.sqrt (frobInner A A) * Real.sqrt x + 2 * r * x <
      |g ⬝ᵥ (A *ᵥ g) - A.trace|} ≤ ENNReal.ofReal (2 * Real.exp (-x)) := by
  have hH := isHermitian_of_isSymm' hA.1
  set F := Real.sqrt (frobInner A A) with hFdef
  have hFF : F ^ 2 = ∑ j, hH.eigenvalues j ^ 2 := by
    rw [hFdef, Real.sq_sqrt (by rw [frobInner_self_eq_sum_eigenvalues_sq hH]; positivity),
      frobInner_self_eq_sum_eigenvalues_sq hH]
  have hmeas := measurableSet_quadForm_gt A (2 * F * √x + 2 * r * x)
  change stdGaussianPi d _ ≤ _
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  have hsub : {g : Fin d → ℝ | 2 * F * √x + 2 * r * x < |g ⬝ᵥ (A *ᵥ g) - A.trace|} ⊆
      {g | 2 * F * √x + 2 * r * x ≤ |g ⬝ᵥ (A *ᵥ g) - A.trace|} := fun g hg => by
    simp only [Set.mem_ofPred_eq] at hg ⊢; exact hg.le
  rcases (Real.sqrt_nonneg (frobInner A A) : 0 ≤ F).eq_or_lt with hF0 | hF0
  · -- all eigenvalues vanish: the event is empty
    have hF00 : F = 0 := hF0.symm
    have hl0 : ∀ j, hH.eigenvalues j = 0 := by
      intro j
      have h0 : ∑ j, hH.eigenvalues j ^ 2 = 0 := by rw [← hFF, hF00]; ring
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (hH.eigenvalues j))).mp h0 j
        (Finset.mem_univ _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have hlaw := quadForm_sub_trace_law_real hH
      (S := {z | 2 * F * √x + 2 * r * x < |z|}) (measurableSet_lt measurable_const measurable_abs)
    simp only [Set.mem_ofPred_eq] at hlaw
    rw [hlaw]
    have hempty : {y : Fin d → ℝ | 2 * F * √x + 2 * r * x < |weightedChiSq hH.eigenvalues y|} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have : weightedChiSq hH.eigenvalues y = 0 := by simp [weightedChiSq, hl0]
      rw [this, abs_zero, hF00]
      have := Real.sqrt_nonneg x
      nlinarith
    rw [hempty]; simp; positivity
  · have hlF : ∑ j, hH.eigenvalues j ^ 2 ≤ F ^ 2 := hFF.ge
    have hlM := abs_eigenvalues_le_of_QFBound hA hH
    -- some eigenvalue is nonzero, hence `r > 0`
    have hr0 : 0 < r := by
      by_contra hcon
      have hr' : r = 0 := le_antisymm (not_lt.mp hcon) hr
      have : ∑ j, hH.eigenvalues j ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have := hlM j; rw [hr'] at this
        have : hH.eigenvalues j = 0 := abs_nonpos_iff.mp this
        simp [this]
      rw [← hFF] at this
      have : F = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
    exact (measureReal_mono hsub).trans (quadForm_two_sided hH hF0 hr0 hlF hlM hx)

end EllipsoidFitting.TighterWindow
