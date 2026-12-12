import tighter.gaussian_linalg

/-!
# Spectral calculus for real symmetric matrices (bridge to eigenvalue vectors)

For a real symmetric `R` with Mathlib's eigenvector unitary `U` and eigenvalues `λ`, define
`specMat hR φ = U diag(φ) Uᵀ`. Then `R = specMat hR λ` (Mathlib's spectral theorem), and

* `trace_specMat`: `Tr (specMat φ) = ∑ φᵢ`;
* `frobInner_specMat`: `⟨specMat φ, specMat ψ⟩_F = ∑ φᵢ ψᵢ`;
* `loewnerLB_specMat`, `loewnerUB_specMat`: eigenvalue bounds give Loewner bounds;
* `eigenvalues_ge_of_loewnerLB`, `eigenvalues_le_of_loewnerUB`: and conversely for `R` itself.

These reduce the FIT_G spectral computations (`Z₊`, `Q_s = Z₊ + s√d I`) to statements about
real vectors.
-/

open Matrix

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d : ℕ}

/-- The real eigenvector matrix `U` of a symmetric `R`. -/
noncomputable def eigU {R : Mat d} (hR : R.IsHermitian) : Mat d := (hR.eigenvectorUnitary : Mat d)

theorem eigU_transpose_mul {R : Mat d} (hR : R.IsHermitian) : (eigU hR)ᵀ * eigU hR = 1 := by
  have := Unitary.coe_star_mul_self hR.eigenvectorUnitary
  simpa [eigU, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

theorem eigU_mul_transpose {R : Mat d} (hR : R.IsHermitian) : eigU hR * (eigU hR)ᵀ = 1 := by
  have := Unitary.coe_mul_star_self hR.eigenvectorUnitary
  simpa [eigU, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

/-- `specMat hR φ = U diag(φ) Uᵀ`. -/
noncomputable def specMat {R : Mat d} (hR : R.IsHermitian) (φ : Fin d → ℝ) : Mat d :=
  eigU hR * diagonal φ * (eigU hR)ᵀ

theorem eq_specMat_eigenvalues {R : Mat d} (hR : R.IsHermitian) :
    R = specMat hR hR.eigenvalues := by
  have h := hR.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [specMat, eigU, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h

theorem trace_specMat {R : Mat d} (hR : R.IsHermitian) (φ : Fin d → ℝ) :
    (specMat hR φ).trace = ∑ i, φ i := by
  rw [specMat, trace_mul_comm, ← Matrix.mul_assoc, eigU_transpose_mul, Matrix.one_mul,
    trace_diagonal]

theorem frobInner_specMat {R : Mat d} (hR : R.IsHermitian) (φ ψ : Fin d → ℝ) :
    frobInner (specMat hR φ) (specMat hR ψ) = ∑ i, φ i * ψ i := by
  unfold frobInner specMat
  set U := eigU hR
  have hU := eigU_transpose_mul hR
  have : (U * diagonal φ * Uᵀ)ᵀ * (U * diagonal ψ * Uᵀ) = U * (diagonal φ * diagonal ψ) * Uᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    calc U * (diagonal φ * Uᵀ) * (U * diagonal ψ * Uᵀ)
        = U * diagonal φ * (Uᵀ * U) * diagonal ψ * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [this, trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, diagonal_mul_diagonal,
    trace_diagonal]

theorem specMat_add_const {R : Mat d} (hR : R.IsHermitian) (φ : Fin d → ℝ) (c : ℝ) :
    specMat hR (fun i => φ i + c) = specMat hR φ + c • (1 : Mat d) := by
  unfold specMat
  have : diagonal (fun i => φ i + c) = diagonal φ + c • (1 : Mat d) := by
    ext i j; by_cases h : i = j <;> simp [diagonal, h]
  rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    eigU_mul_transpose]

theorem specMat_smul {R : Mat d} (hR : R.IsHermitian) (φ : Fin d → ℝ) (c : ℝ) :
    specMat hR (fun i => c * φ i) = c • specMat hR φ := by
  unfold specMat
  have : diagonal (fun i => c * φ i) = c • diagonal φ := by
    ext i j; by_cases h : i = j <;> simp [diagonal, h]
  rw [this, Matrix.mul_smul, Matrix.smul_mul]

theorem specMat_isSymm {R : Mat d} (hR : R.IsHermitian) (φ : Fin d → ℝ) :
    (specMat hR φ).IsSymm := by
  unfold specMat IsSymm
  rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

theorem quadForm_specMat {R : Mat d} (hR : R.IsHermitian) (φ : Fin d → ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ (specMat hR φ *ᵥ x) = ∑ i, φ i * ((eigU hR)ᵀ *ᵥ x) i ^ 2 := by
  set U := eigU hR
  set y := Uᵀ *ᵥ x
  have : x ⬝ᵥ (specMat hR φ *ᵥ x) = y ⬝ᵥ (diagonal φ *ᵥ y) := by
    simp only [specMat, ← mulVec_mulVec, y, U]
    rw [dotProduct_mulVec, ← mulVec_transpose]
  rw [this]
  simp only [dotProduct, mulVec_diagonal]
  apply Finset.sum_congr rfl; intro i _; ring

theorem sum_sq_eigU_mulVec {R : Mat d} (hR : R.IsHermitian) (x : Fin d → ℝ) :
    ∑ i, ((eigU hR)ᵀ *ᵥ x) i ^ 2 = x ⬝ᵥ x := by
  have := quadForm_specMat hR (fun _ => 1) x
  have h1 : specMat hR (fun _ => (1 : ℝ)) = 1 := by
    simp only [specMat]
    rw [show diagonal (fun _ : Fin d => (1 : ℝ)) = 1 from rfl, Matrix.mul_one, eigU_mul_transpose]
  rw [h1, one_mulVec] at this
  simpa using this.symm

theorem loewnerLB_specMat {R : Mat d} (hR : R.IsHermitian) {φ : Fin d → ℝ} {m : ℝ}
    (h : ∀ i, m ≤ φ i) : LoewnerLB (specMat hR φ) m := by
  refine ⟨specMat_isSymm hR φ, fun x => ?_⟩
  rw [quadForm_specMat, ← sum_sq_eigU_mulVec hR x, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem loewnerUB_specMat {R : Mat d} (hR : R.IsHermitian) {φ : Fin d → ℝ} {M : ℝ}
    (h : ∀ i, φ i ≤ M) : LoewnerUB (specMat hR φ) M := by
  refine ⟨specMat_isSymm hR φ, fun x => ?_⟩
  rw [quadForm_specMat, ← sum_sq_eigU_mulVec hR x, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-- The `i`-th eigenvector `vᵢ` as a real vector, with `‖vᵢ‖ = 1` and `R vᵢ = λᵢ vᵢ`. -/
theorem eigenvalue_eq_quad {R : Mat d} (hR : R.IsHermitian) (i : Fin d) :
    hR.eigenvalues i = (⇑(hR.eigenvectorBasis i)) ⬝ᵥ (R *ᵥ ⇑(hR.eigenvectorBasis i)) ∧
      (⇑(hR.eigenvectorBasis i)) ⬝ᵥ (⇑(hR.eigenvectorBasis i)) = 1 := by
  constructor
  · have := hR.eigenvalues_eq i
    simpa using this
  · have h := hR.eigenvectorBasis.orthonormal.1 i
    have : ‖hR.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h]; norm_num
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [dotProduct_comm] using this

theorem eigenvalues_ge_of_loewnerLB {R : Mat d} (hR : R.IsHermitian) {m : ℝ}
    (h : LoewnerLB R m) (i : Fin d) : m ≤ hR.eigenvalues i := by
  obtain ⟨e1, e2⟩ := eigenvalue_eq_quad hR i
  have := h.2 ⇑(hR.eigenvectorBasis i)
  rw [e2, mul_one] at this
  rw [e1]; exact this

theorem eigenvalues_le_of_loewnerUB {R : Mat d} (hR : R.IsHermitian) {M : ℝ}
    (h : LoewnerUB R M) (i : Fin d) : hR.eigenvalues i ≤ M := by
  obtain ⟨e1, e2⟩ := eigenvalue_eq_quad hR i
  have := h.2 ⇑(hR.eigenvectorBasis i)
  rw [e2, mul_one] at this
  rw [e1]; exact this

theorem isHermitian_of_isSymm {R : Mat d} (h : R.IsSymm) : R.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact h

end EllipsoidFitting.TighterWindow
