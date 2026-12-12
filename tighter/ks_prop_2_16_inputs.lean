import tighter.ks_prop_2_16
import tighter.features_regularity

/-!
# Inputs of KS Proposition 2.16 (worker A02)

* `variance_quadForm_std`: for `x ∼ N(0, I_k)` and symmetric `S`, `Var(xᵀ S x) = 2 ‖S‖_F²`
  (from A06's `quadForm_centered_moments`).
* `gaussF2_of_isometry` (KS (18), Gaussian (F2)): for `Y = σ B x`, `x ∼ N(0, I_k)`, `B Bᵀ = I_N`,
  `Var(Yᵀ T Y) = 2 σ⁴ ‖T‖_F²` for symmetric `T` (so `τ = √2 σ²`, `λ = σ²`), and the covariance
  identity `E(u·Y)² = σ² |u|²`.
* `actual_cov_coord`: for an orthonormal family `b : Fin N → Mat d` of symmetric matrices and
  `Yⱼ(g) = ⟨W(g), bⱼ⟩`, `g ∼ N(0, I_d)`: `E(u·Y)² = (2/d) |u|²` (adapter from A06's
  `actual_feature_moments`), and `Yⱼ ∈ L⁴`.
* `prop_2_16_actual`, `prop_2_16_gauss`: KS Proposition 2.16 in final form for the actual features
  (hypothesis: (F2) for `W` in coordinates only) and for the Gaussian features (unconditional).
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal NNReal

namespace EllipsoidFitting.TighterWindow.KS216

open EllipsoidFitting.TighterWindow

variable {k N d : ℕ}

theorem sum_sq_eq_trace (M : Matrix (Fin N) (Fin k) ℝ) :
    ∑ i, ∑ j, M i j ^ 2 = (M * Mᵀ).trace := by
  simp [Matrix.trace, Matrix.mul_apply, sq]

theorem quadY_eq_dotProduct {Ω : Type*} (Y : Ω → Fin N → ℝ) (T : Fin N → Fin N → ℝ) (ω : Ω) :
    quadY Y T ω = Y ω ⬝ᵥ (Matrix.of T *ᵥ Y ω) := by
  simp only [quadY, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro l _; ring

theorem memLp_coord_std (p : ℝ≥0∞) (hp : p ≠ ∞) (i : Fin k) :
    MemLp (fun x : Fin k → ℝ => x i) p (stdGaussianPi k) :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) p hp).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) i)

example : ENNReal.HolderTriple 2 2 1 := inferInstance

/-- `Var(xᵀ S x) = 2 ‖S‖_F²` for `x ∼ N(0, I_k)`, `S` symmetric. -/
theorem variance_quadForm_std {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsHermitian) :
    variance (fun x : Fin k → ℝ => x ⬝ᵥ (S *ᵥ x)) (stdGaussianPi k) =
      2 * ∑ i, ∑ j, S i j ^ 2 := by
  obtain ⟨m1, m2⟩ := quadForm_centered_moments (d := k) hS
  have hmeas : Measurable fun x : Fin k → ℝ => x ⬝ᵥ (S *ᵥ x) := by
    simp only [dotProduct, mulVec]; fun_prop
  have hint : Integrable (fun x : Fin k → ℝ => x ⬝ᵥ (S *ᵥ x)) (stdGaussianPi k) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    have h := ((memLp_coord_std 2 (by simp) j).mul (memLp_coord_std 2 (by simp) i) (r := 1))
    have := (h.integrable le_rfl).const_mul (S i j)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]; ring
  have hmean : ∫ x, x ⬝ᵥ (S *ᵥ x) ∂stdGaussianPi k = S.trace := by
    have := integral_sub hint (integrable_const S.trace)
    rw [m1] at this
    simp at this
    linarith
  rw [variance_eq_integral hmeas.aemeasurable, hmean]
  exact m2


theorem integrable_quadForm_std (S : Matrix (Fin k) (Fin k) ℝ) :
    Integrable (fun x : Fin k → ℝ => x ⬝ᵥ (S *ᵥ x)) (stdGaussianPi k) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have h := ((memLp_coord_std 2 (by simp) j).mul (memLp_coord_std 2 (by simp) i) (r := 1))
  have := (h.integrable le_rfl).const_mul (S i j)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply]; ring

theorem integral_quadForm_std {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsHermitian) :
    ∫ x, x ⬝ᵥ (S *ᵥ x) ∂stdGaussianPi k = S.trace := by
  obtain ⟨m1, -⟩ := quadForm_centered_moments (d := k) hS
  have := integral_sub (integrable_quadForm_std S) (integrable_const S.trace)
  rw [m1] at this
  simp at this
  linarith

/-! ### Gaussian (F2) and covariance: `Y = σ B x` with `B Bᵀ = I` -/

/-- Gaussian coordinates `Y = σ B x`. -/
def gaussY (σ : ℝ) (B : Matrix (Fin N) (Fin k) ℝ) (x : Fin k → ℝ) : Fin N → ℝ := σ • (B *ᵥ x)

theorem dot_B_mulVec (B : Matrix (Fin N) (Fin k) ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin k → ℝ) : (B *ᵥ x) ⬝ᵥ (M *ᵥ (B *ᵥ x)) = x ⬝ᵥ ((Bᵀ * M * B) *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Bᵀ,
    Matrix.vecMul_transpose]

theorem trace_conj_isometry (B : Matrix (Fin N) (Fin k) ℝ) (hB : B * Bᵀ = 1)
    (M : Matrix (Fin N) (Fin N) ℝ) : (Bᵀ * M * B) * (Bᵀ * M * B)ᵀ = Bᵀ * (M * Mᵀ) * B := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  have : Bᵀ * M * B * (Bᵀ * (Mᵀ * B)) = Bᵀ * M * (B * Bᵀ) * Mᵀ * B := by
    simp only [Matrix.mul_assoc]
  rw [this, hB]; simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem sum_sq_conj_isometry (B : Matrix (Fin N) (Fin k) ℝ) (hB : B * Bᵀ = 1)
    (M : Matrix (Fin N) (Fin N) ℝ) :
    ∑ i, ∑ j, (Bᵀ * M * B) i j ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [sum_sq_eq_trace, sum_sq_eq_trace, trace_conj_isometry B hB, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc, hB, Matrix.mul_one]

/-- **KS (18), Gaussian (F2)**: `Var(Yᵀ T Y) = 2 σ⁴ ‖T‖_F²` for `Y = σ B x`, `B Bᵀ = I`. -/
theorem gaussF2 (σ : ℝ) (B : Matrix (Fin N) (Fin k) ℝ) (hB : B * Bᵀ = 1)
    (T : Fin N → Fin N → ℝ) (hT : ∀ j l, T j l = T l j) :
    variance (quadY (gaussY σ B) T) (stdGaussianPi k) = 2 * σ ^ 4 * ∑ j, ∑ l, T j l ^ 2 := by
  set M : Matrix (Fin N) (Fin N) ℝ := Matrix.of T
  have hS : (Bᵀ * M * B).IsHermitian := by
    have hM : Mᵀ = M := by ext j l; simp [M, hT l j]
    unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hM, Matrix.mul_assoc]
  have e : quadY (gaussY σ B) T = fun x => σ ^ 2 * (x ⬝ᵥ ((Bᵀ * M * B) *ᵥ x)) := by
    funext x
    rw [quadY_eq_dotProduct]
    simp only [gaussY, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dot_B_mulVec]; ring
  rw [e, variance_const_mul, variance_quadForm_std hS, sum_sq_conj_isometry B hB]
  simp only [M, Matrix.of_apply]; ring

theorem gaussF2_le (σ : ℝ) (B : Matrix (Fin N) (Fin k) ℝ) (hB : B * Bᵀ = 1) :
    ∀ T : Fin N → Fin N → ℝ, (∀ j l, T j l = T l j) →
      variance (quadY (gaussY σ B) T) (stdGaussianPi k) ≤
        (Real.sqrt 2 * σ ^ 2) ^ 2 * ∑ j, ∑ l, T j l ^ 2 := fun T hT => by
  rw [gaussF2 σ B hB T hT, mul_pow, Real.sq_sqrt (by norm_num)]; ring_nf; rfl

/-- Gaussian covariance: `E(u·Y)² = σ² |u|²`. -/
theorem gauss_cov (σ : ℝ) (B : Matrix (Fin N) (Fin k) ℝ) (hB : B * Bᵀ = 1) (u : Fin N → ℝ) :
    ∫ x, linY (gaussY σ B) u x ^ 2 ∂stdGaussianPi k = σ ^ 2 * ∑ j, u j ^ 2 := by
  set a : Fin k → ℝ := Bᵀ *ᵥ u
  have hS : (vecMulVec a a).IsHermitian := by
    unfold IsHermitian; rw [conjTranspose_eq_transpose_of_trivial]
    ext i j; simp [vecMulVec_apply, mul_comm]
  have e : ∀ x, linY (gaussY σ B) u x ^ 2 = σ ^ 2 * (x ⬝ᵥ ((vecMulVec a a) *ᵥ x)) := by
    intro x
    have h1 : linY (gaussY σ B) u x = σ * (a ⬝ᵥ x) := by
      simp only [linY, gaussY, Pi.smul_apply, smul_eq_mul]
      have : ∑ j, u j * (σ * (B *ᵥ x) j) = σ * (u ⬝ᵥ (B *ᵥ x)) := by
        simp only [dotProduct, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [this, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_comm x a]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_quadForm_std hS, Matrix.trace_vecMulVec]
  congr 1
  simp only [a, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
  simp [dotProduct, sq]

instance holderTriple_eight_eight_four : ENNReal.HolderTriple 8 8 4 := ⟨by
  rw [show (4 : ℝ≥0∞)⁻¹ = 8⁻¹ + 8⁻¹ from ?_]
  rw [← two_mul, show (8 : ℝ≥0∞) = 2 * 4 by norm_num, ENNReal.mul_inv (by simp) (by simp),
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

theorem memLp_gaussY (σ : ℝ) (B : Matrix (Fin N) (Fin k) ℝ) (j : Fin N) :
    MemLp (fun x => gaussY σ B x j) 4 (stdGaussianPi k) := by
  simp only [gaussY, Pi.smul_apply, mulVec, dotProduct, smul_eq_mul]
  refine MemLp.const_mul ?_ σ
  refine memLp_finsetSum _ fun i _ => ?_
  exact (memLp_coord_std 4 (by simp) i).const_mul (B j i)

/-- **KS Proposition 2.16, Gaussian features (unconditional).** -/
theorem prop_2_16_gauss {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hN : 1 ≤ N)
    (B : Matrix (Fin N) (Fin k) ℝ) (hB : B * Bᵀ = 1)
    (Q : Fin N → Fin N → ℝ) (hQ : ∀ j l, Q j l = Q l j) (v : Fin N → ℝ) (c : ℝ)
    (hQF : ∑ j, ∑ l, Q j l ^ 2 ≤ N / (2 * β * σ ^ 2) ^ 2)
    (hv : ∑ j, v j ^ 2 ≤ 1 / (4 * β ^ 2 * σ ^ 2)) :
    variance (ell (gaussY σ B) Q v c) (stdGaussianPi k) ≤
      2 * (β ^ 2)⁻¹ * N * (Real.sqrt 2 + 1) ^ 2 := by
  have h := variance_ell_le_ks (memLp_gaussY σ B) (by positivity : 0 < σ ^ 2) hβ
    (by positivity : 0 ≤ Real.sqrt 2 * σ ^ 2) hN (gaussF2_le σ B hB)
    (fun u => (gauss_cov σ B hB u).le) Q hQ v c hQF hv
  have : Real.sqrt 2 * σ ^ 2 / σ ^ 2 = Real.sqrt 2 := by field_simp
  rwa [this] at h

/-! ### Actual features in orthonormal coordinates -/

/-- Coordinates `Yⱼ(g) = ⟨W(g), bⱼ⟩` of the actual feature. -/
noncomputable def actualY (b : Fin N → Mat d) (g : Fin d → ℝ) : Fin N → ℝ :=
  fun j => TighterWindow.frobPair (quadFeature g) (b j)

theorem sum_sq_orthonormal (b : Fin N → Mat d)
    (hb : ∀ j l, ∑ a, ∑ c, b j a c * b l a c = if j = l then 1 else 0) (u : Fin N → ℝ) :
    ∑ a, ∑ c, (∑ j, u j * b j a c) ^ 2 = ∑ j, u j ^ 2 := by
  have e : ∀ a c, (∑ j, u j * b j a c) ^ 2 = ∑ j, ∑ l, u j * u l * (b j a c * b l a c) := by
    intro a c; rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro l _; ring
  simp_rw [e]
  calc ∑ a, ∑ c, ∑ j, ∑ l, u j * u l * (b j a c * b l a c)
      = ∑ a, ∑ j, ∑ c, ∑ l, u j * u l * (b j a c * b l a c) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ c, ∑ l, u j * u l * (b j a c * b l a c) := Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ l, ∑ c, u j * u l * (b j a c * b l a c) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ a, ∑ c, u j * u l * (b j a c * b l a c) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ l, u j * u l * (if j = l then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [← hb j l, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ j, u j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [sq]

theorem actual_cov (hd : 0 < d) (b : Fin N → Mat d) (hsym : ∀ j, (b j).IsHermitian)
    (hb : ∀ j l, ∑ a, ∑ c, b j a c * b l a c = if j = l then 1 else 0) (u : Fin N → ℝ) :
    ∫ g, linY (actualY b) u g ^ 2 ∂stdGaussianPi d = (2 / d) * ∑ j, u j ^ 2 := by
  set R : Mat d := ∑ j, u j • b j
  have hR : R.IsHermitian := by
    unfold IsHermitian
    simp only [R, conjTranspose_sum, conjTranspose_smul, star_trivial, (hsym _).eq]
  have e : ∀ g, linY (actualY b) u g = TighterWindow.frobPair (quadFeature g) R := by
    intro g
    simp only [linY, actualY, R, map_sum, map_smul, smul_eq_mul]
  simp_rw [e]
  rw [(actual_feature_moments hd hR).2]
  unfold frobRidge
  congr 1
  rw [← sum_sq_orthonormal b hb u]
  simp [R, Matrix.sum_apply]

theorem memLp_quadForm_four (S : Matrix (Fin k) (Fin k) ℝ) :
    MemLp (fun g : Fin k → ℝ => g ⬝ᵥ (S *ᵥ g)) 4 (stdGaussianPi k) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun l _ => ?_
  have h := (memLp_coord_std 8 (by simp) l).mul (memLp_coord_std 8 (by simp) i) (r := 4)
  have := h.const_mul (S i l)
  refine this.ae_eq (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply]; ring

theorem memLp_actualY (b : Fin N → Mat d) (j : Fin N) :
    MemLp (fun g => actualY b g j) 4 (stdGaussianPi d) := by
  simp only [actualY, frobPair_quadFeature]
  exact ((memLp_quadForm_four (b j)).sub (memLp_const _)).const_mul _

/-- **KS Proposition 2.16, actual features**, conditional only on (F2) for `W` in orthonormal
coordinates (KS Prop. 2.6 supplies it with `τ = C d^{-1/2}`); `λ = 2/d`. -/
theorem prop_2_16_actual (hd : 0 < d) {τ β : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) (hN : 1 ≤ N)
    (b : Fin N → Mat d) (hsym : ∀ j, (b j).IsHermitian)
    (hb : ∀ j l, ∑ a, ∑ c, b j a c * b l a c = if j = l then 1 else 0)
    (hF2W : ∀ T : Fin N → Fin N → ℝ, (∀ j l, T j l = T l j) →
      variance (quadY (actualY b) T) (stdGaussianPi d) ≤ τ ^ 2 * ∑ j, ∑ l, T j l ^ 2)
    (Q : Fin N → Fin N → ℝ) (hQ : ∀ j l, Q j l = Q l j) (v : Fin N → ℝ) (c : ℝ)
    (hQF : ∑ j, ∑ l, Q j l ^ 2 ≤ N / (2 * β * (2 / d)) ^ 2)
    (hv : ∑ j, v j ^ 2 ≤ 1 / (4 * β ^ 2 * (2 / d))) :
    variance (ell (actualY b) Q v c) (stdGaussianPi d) ≤
      2 * (β ^ 2)⁻¹ * N * (τ / (2 / d) + 1) ^ 2 :=
  variance_ell_le_ks (memLp_actualY b) (by positivity) hβ hτ hN hF2W
    (fun u => (actual_cov hd b hsym hb u).le) Q hQ v c hQF hv

end EllipsoidFitting.TighterWindow.KS216
