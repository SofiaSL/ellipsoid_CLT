import Mathlib
import tighter.efron_stein
import tighter.ks_prop_2_16_inputs
import tighter.features_regularity
import tighter.features_gaussian

/-!
# (F2) for the actual quadratic features (KS Proposition 2.6, F2 half)

For an orthonormal family of symmetric matrices `b : Fin N → Mat d` and `Y_j = ⟨W, b_j⟩`,
`W = (ggᵀ - I)/√d`, `g ∼ N(0, I_d)`, and every symmetric `T`:

`Var (∑ⱼₖ Tⱼₖ Yⱼ Yₖ) ≤ (20000/d) ∑ⱼₖ Tⱼₖ²`   (`actual_feature_F2`),

i.e. (F2) of KS Definition 2.5 with `τ² = 20000/d` (`τ = C d^{-1/2}`), in the exact form of the
hypothesis `hF2W` of A02's `KS216.prop_2_16_actual` (`actual_feature_F2_for_prop_2_16`).

Proof: Efron–Stein (A05) over the coordinates of `g`, comparing `f(g)` with
`f(g with gₐ = 0)`. For symmetric `T`, `f - f⁰ = (1/√d)(2gₐ (U g⁰)ₐ + gₐ² Uₐₐ)` with
`U = ∑ⱼ vⱼ bⱼ`, `vⱼ = ∑ₖ Tⱼₖ (Yₖ + Yₖ⁰)`, and each entry `Uₐ꜀ = ⟨W, θ + θ⁰⟩ - θₐₐ/√d` for an
explicit `θ = θ(a, c)`, whose fourth moment is controlled by (F1). Cauchy–Schwarz and the
orthonormality `∑ₐ꜀ ‖θ(a,c)‖² = ∑ Tⱼₖ²` finish.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

variable {d : ℕ}

/-! ### Zeroing one coordinate -/

/-- `θ` with row and column `a` set to zero. -/
def zeroRC (a : Fin d) (θ : Mat d) : Mat d := Matrix.of fun i j => if i = a ∨ j = a then 0 else θ i j

theorem quad_update_zero (x : Fin d → ℝ) (a : Fin d) (θ : Mat d) :
    Function.update x a 0 ⬝ᵥ (θ *ᵥ Function.update x a 0) = x ⬝ᵥ (zeroRC a θ *ᵥ x) := by
  simp only [dotProduct, mulVec, mul_sum]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  by_cases hi : i = a <;> by_cases hj : j = a <;>
    simp [zeroRC, Function.update_apply, hi, hj]

theorem trace_eq_zeroRC (a : Fin d) (θ : Mat d) : θ.trace = (zeroRC a θ).trace + θ a a := by
  simp only [Matrix.trace, Matrix.diag, zeroRC, Matrix.of_apply, or_self]
  have : ∀ i, θ i i = (if i = a then 0 else θ i i) + (if i = a then θ a a else 0) := by
    intro i; by_cases h : i = a <;> simp [h]
  rw [sum_congr rfl fun i _ => this i, sum_add_distrib, sum_ite_eq']
  simp

theorem frobPair_quadFeature_update (x : Fin d → ℝ) (a : Fin d) (θ : Mat d) :
    frobPair (quadFeature (Function.update x a 0)) θ =
      frobPair (quadFeature x) (zeroRC a θ) - (Real.sqrt d)⁻¹ * θ a a := by
  rw [frobPair_quadFeature, frobPair_quadFeature, quad_update_zero, trace_eq_zeroRC a θ]
  ring

theorem zeroRC_isHermitian {a : Fin d} {θ : Mat d} (h : θ.IsHermitian) :
    (zeroRC a θ).IsHermitian := by
  ext i j
  have := congrFun (congrFun h j) i
  simp only [conjTranspose_apply, star_trivial] at this
  simp only [conjTranspose_apply, star_trivial, zeroRC, Matrix.of_apply]
  by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj, this]

theorem sum_sq_zeroRC_le (a : Fin d) (θ : Mat d) :
    ∑ i, ∑ j, zeroRC a θ i j ^ 2 ≤ ∑ i, ∑ j, θ i j ^ 2 := by
  apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
  simp only [zeroRC, Matrix.of_apply]
  split_ifs <;> simp [sq_nonneg]

theorem mulVec_single' (S : Mat d) (a : Fin d) (t : ℝ) :
    S *ᵥ Pi.single a t = fun i => S i a * t := by
  funext i
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    if_true]

/-- Difference of quadratic forms after zeroing coordinate `a`, for symmetric `S`. -/
theorem quad_sub_update (x : Fin d → ℝ) (a : Fin d) {S : Mat d} (hS : ∀ i j, S i j = S j i) :
    x ⬝ᵥ (S *ᵥ x) - Function.update x a 0 ⬝ᵥ (S *ᵥ Function.update x a 0) =
      2 * x a * (S *ᵥ Function.update x a 0) a + x a ^ 2 * S a a := by
  set y := Function.update x a 0
  have hx : x = y + Pi.single a (x a) := by
    funext i; by_cases h : i = a
    · subst h; simp [y]
    · simp [y, Function.update_of_ne h, Pi.single_apply, h]
  have hsym : y ⬝ᵥ (S *ᵥ Pi.single a (x a)) = x a * (S *ᵥ y) a := by
    rw [mulVec_single']
    simp only [dotProduct, mulVec, mul_sum]
    apply sum_congr rfl; intro i _; rw [hS i a]; ring
  conv_lhs => rw [hx]
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym, single_dotProduct,
    single_dotProduct, mulVec_single']
  simp only [y]; ring

theorem frobPair_quadFeature_sub_update (x : Fin d → ℝ) (a : Fin d) {S : Mat d}
    (hS : ∀ i j, S i j = S j i) :
    frobPair (quadFeature x) S - frobPair (quadFeature (Function.update x a 0)) S =
      (Real.sqrt d)⁻¹ * (2 * x a * (S *ᵥ Function.update x a 0) a + x a ^ 2 * S a a) := by
  rw [frobPair_quadFeature, frobPair_quadFeature, ← quad_sub_update x a hS]
  ring

/-! ### The Efron–Stein difference for `f = ∑ Tⱼₖ YⱼYₖ` -/

section Difference

variable {N : ℕ} (b : Fin N → Mat d) (T : Fin N → Fin N → ℝ)

/-- The coefficient matrices `θ(a, c) = ∑ₖ (∑ⱼ Tⱼₖ (bⱼ)ₐ꜀) bₖ`. -/
noncomputable def thetaAC (a c : Fin d) : Mat d := ∑ k, (∑ j, T j k * b j a c) • b k

/-- The entries `Uₐ꜀ = ⟨W, θ + θ⁰⟩ - θₐₐ/√d`. -/
noncomputable def Uentry (x : Fin d → ℝ) (a c : Fin d) : ℝ :=
  frobPair (quadFeature x) (thetaAC b T a c + zeroRC a (thetaAC b T a c)) -
    (Real.sqrt d)⁻¹ * thetaAC b T a c a a

theorem quadY_sub_eq (hT : ∀ j k, T j k = T k j) (w u : Fin N → ℝ) :
    (∑ j, ∑ k, T j k * w j * w k) - (∑ j, ∑ k, T j k * u j * u k) =
      ∑ j, (w j - u j) * ∑ k, T j k * (w k + u k) := by
  have hc : ∑ j, ∑ k, T j k * (w j * u k - u j * w k) = 0 := by
    have h1 : ∑ j, ∑ k, T j k * (u j * w k) = ∑ j, ∑ k, T j k * (w j * u k) := by
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro j _; apply sum_congr rfl; intro k _; rw [hT k j]; ring
    simp only [mul_sub, sum_sub_distrib, h1, sub_self]
  have : (∑ j, ∑ k, T j k * w j * w k) - (∑ j, ∑ k, T j k * u j * u k) =
      ∑ j, (w j - u j) * ∑ k, T j k * (w k + u k) - ∑ j, ∑ k, T j k * (w j * u k - u j * w k) := by
    simp only [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro j _; apply sum_congr rfl; intro k _; ring
  rw [this, hc, sub_zero]

theorem frobPair_thetaAC (z : Mat d) (a c : Fin d) :
    frobPair z (thetaAC b T a c) = ∑ k, (∑ j, T j k * b j a c) * frobPair z (b k) := by
  simp only [thetaAC, map_sum, map_smul, smul_eq_mul]

/-- `f(x) - f(x with xₐ = 0) = (1/√d)(2xₐ ∑꜀ Uₐ꜀ y꜀ + xₐ² Uₐₐ)`. -/
theorem quadY_sub_update (hsym : ∀ j, (b j).IsHermitian) (hT : ∀ j k, T j k = T k j)
    (x : Fin d → ℝ) (a : Fin d) :
    KS216.quadY (KS216.actualY b) T x - KS216.quadY (KS216.actualY b) T (Function.update x a 0) =
      (Real.sqrt d)⁻¹ * (2 * x a * ∑ c, Uentry b T x a c * Function.update x a 0 c +
        x a ^ 2 * Uentry b T x a a) := by
  set y := Function.update x a 0
  set w : Fin N → ℝ := fun j => frobPair (quadFeature x) (b j)
  set u : Fin N → ℝ := fun j => frobPair (quadFeature y) (b j)
  have hS : ∀ j i l, b j i l = b j l i := fun j i l => by
    have := congrFun (congrFun (hsym j) l) i
    simpa using this
  have h1 := quadY_sub_eq T hT w u
  simp only [KS216.quadY, KS216.actualY]
  rw [h1]
  set v : Fin N → ℝ := fun j => ∑ k, T j k * (w k + u k)
  -- the entries as linear forms
  have hU : ∀ c, Uentry b T x a c = ∑ j, v j * b j a c := by
    intro c
    have e : Uentry b T x a c = frobPair (quadFeature x) (thetaAC b T a c) +
        frobPair (quadFeature y) (thetaAC b T a c) := by
      unfold Uentry; rw [map_add, frobPair_quadFeature_update]; ring
    rw [e, frobPair_thetaAC, frobPair_thetaAC, ← sum_add_distrib]
    calc ∑ k, ((∑ j, T j k * b j a c) * frobPair (quadFeature x) (b k) +
          (∑ j, T j k * b j a c) * frobPair (quadFeature y) (b k))
        = ∑ k, ∑ j, T j k * b j a c * (w k + u k) := by
          apply sum_congr rfl; intro k _; rw [← sum_mul, ← mul_add]
      _ = ∑ j, ∑ k, T j k * b j a c * (w k + u k) := Finset.sum_comm
      _ = ∑ j, v j * b j a c := by
          apply sum_congr rfl; intro j _; simp only [v, sum_mul]
          apply sum_congr rfl; intro k _; ring
  have hd : ∀ j, w j - u j = (Real.sqrt d)⁻¹ * (2 * x a * (b j *ᵥ y) a + x a ^ 2 * b j a a) :=
    fun j => frobPair_quadFeature_sub_update x a (hS j)
  have hUy : ∑ c, Uentry b T x a c * y c = ∑ j, v j * (b j *ᵥ y) a := by
    simp only [hU, mulVec, dotProduct, sum_mul, mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro j _; apply sum_congr rfl; intro c _; ring
  have hUa : Uentry b T x a a = ∑ j, v j * b j a a := hU a
  show ∑ j, (w j - u j) * v j = _
  rw [hUy, hUa]
  simp only [hd, mul_sum, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl; intro j _; ring

end Difference

/-! ### Moment inputs -/

/-- Cauchy–Schwarz in the form `E[XY] ≤ A B` from `E X² ≤ A²`, `E Y² ≤ B²`. -/
theorem integral_mul_le_of_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX0 : ∀ ω, 0 ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y ω) (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hXA : ∫ ω, X ω ^ 2 ∂μ ≤ A ^ 2)
    (hYB : ∫ ω, Y ω ^ 2 ∂μ ≤ B ^ 2) : ∫ ω, X ω * Y ω ∂μ ≤ A * B := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hX0) (Filter.Eventually.of_forall hY0)
    (by simpa using hX) (by simpa using hY)
  simp only [Real.rpow_two] at h
  have k : ∀ Z : ℝ, ∀ C : ℝ, 0 ≤ Z → 0 ≤ C → Z ≤ C ^ 2 → Z ^ (1 / (2 : ℝ)) ≤ C := by
    intro Z C hZ0 hC hZ
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt Z ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt hZ
      _ = C := Real.sqrt_sq hC
  calc ∫ ω, X ω * Y ω ∂μ ≤ (∫ ω, X ω ^ 2 ∂μ) ^ (1 / (2 : ℝ)) * (∫ ω, Y ω ^ 2 ∂μ) ^ (1 / (2 : ℝ)) := h
    _ ≤ A * B := mul_le_mul (k _ A (integral_nonneg fun ω => sq_nonneg _) hA hXA)
        (k _ B (integral_nonneg fun ω => sq_nonneg _) hB hYB)
        (Real.rpow_nonneg (integral_nonneg fun ω => sq_nonneg _) _) hA

theorem integral_coord_pow_eight (a : Fin d) :
    ∫ x, x a ^ 8 ∂stdGaussianPi d = 105 := by
  have hmp : MeasurePreserving (Function.eval a) (stdGaussianPi d) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) a
  have hf : AEStronglyMeasurable (fun t : ℝ => t ^ 8) (gaussianReal 0 1) := by fun_prop
  have : ∫ x, x a ^ 8 ∂stdGaussianPi d = ∫ t, t ^ 8 ∂gaussianReal 0 1 := by
    rw [← hmp.map_eq] at hf ⊢
    exact (integral_map (Measurable.aemeasurable
      (by exact measurable_pi_apply a : Measurable (Function.eval a : (Fin d → ℝ) → ℝ))) hf).symm
  rw [this, show (fun t : ℝ => t ^ 8) = fun t => (t ^ 2) ^ 4 by funext t; ring,
    integral_sq_pow_gaussian 4]
  simp [prod_range_succ]; norm_num

theorem integrable_coord_pow (a : Fin d) (j : ℕ) :
    Integrable (fun x : Fin d → ℝ => x a ^ j) (stdGaussianPi d) :=
  (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) a).integrable_comp_of_integrable
    (integrable_pow_gaussianReal j)

theorem integral_chiSq_pow_four_le (hd : 0 < d) :
    ∫ x, chiSq d x ^ 4 ∂stdGaussianPi d ≤ 2401 * (d : ℝ) ^ 4 := by
  have h := iteratedDeriv_mgf_zero (zero_mem_interior_integrableExpSet_chiSq d) 4
  rw [(mgf_chiSq_eventuallyEq d).iteratedDeriv_eq,
    iteratedDeriv_one_sub_two_mul_rpow _ _ (by norm_num : (0:ℝ) < 1/2)] at h
  simp only [mul_zero, sub_zero, Real.one_rpow, mul_one] at h
  have e : (fun ω => (chiSq d ^ 4) ω) = fun x => chiSq d x ^ 4 := by funext x; simp
  rw [e] at h
  rw [← h]
  simp only [prod_range_succ, prod_range_zero, one_mul]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  push_cast
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ d) (by linarith : (0:ℝ) ≤ d))
    (mul_nonneg (by linarith : (0:ℝ) ≤ d) (by linarith : (0:ℝ) ≤ d)),
    mul_nonneg (by linarith : (0:ℝ) ≤ d) (by linarith : (0:ℝ) ≤ d),
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hd' 3]

/-- `E (xₐ² ‖x‖²)² ≤ (36 d)²`. -/
theorem integral_coord_sq_chiSq_sq_le (hd : 0 < d) (a : Fin d) :
    ∫ x, (x a ^ 2 * chiSq d x) ^ 2 ∂stdGaussianPi d ≤ (36 * d) ^ 2 ∧
    MemLp (fun x : Fin d → ℝ => x a ^ 2 * chiSq d x) 2 (stdGaussianPi d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpt : ∀ x : Fin d → ℝ, (x a ^ 2 * chiSq d x) ^ 2 ≤
      ((d : ℝ) ^ 2 * x a ^ 8 + chiSq d x ^ 4 / (d : ℝ) ^ 2) / 2 := by
    intro x
    have : 0 ≤ (d * x a ^ 4 - chiSq d x ^ 2 / d) ^ 2 := sq_nonneg _
    have e : ((d : ℝ) ^ 2 * x a ^ 8 + chiSq d x ^ 4 / (d : ℝ) ^ 2) / 2 - (x a ^ 2 * chiSq d x) ^ 2
        = (d * x a ^ 4 - chiSq d x ^ 2 / d) ^ 2 / 2 := by field_simp; ring
    nlinarith
  have hbig : Integrable (fun x : Fin d → ℝ =>
      ((d : ℝ) ^ 2 * x a ^ 8 + chiSq d x ^ 4 / (d : ℝ) ^ 2) / 2) (stdGaussianPi d) :=
    (((integrable_coord_pow a 8).const_mul _).add ((integrable_chiSq_pow d 4).div_const _)).div_const _
  have hmeas : AEStronglyMeasurable (fun x : Fin d → ℝ => x a ^ 2 * chiSq d x) (stdGaussianPi d) :=
    by apply Measurable.aestronglyMeasurable; unfold chiSq; fun_prop
  have hint : Integrable (fun x : Fin d → ℝ => (x a ^ 2 * chiSq d x) ^ 2) (stdGaussianPi d) :=
    hbig.mono' (by apply Measurable.aestronglyMeasurable; unfold chiSq; fun_prop)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt x)
  refine ⟨?_, (memLp_two_iff_integrable_sq hmeas).2 hint⟩
  refine (integral_mono hint hbig hpt).trans ?_
  rw [integral_div, integral_add ((integrable_coord_pow a 8).const_mul _)
    ((integrable_chiSq_pow d 4).div_const _), integral_const_mul, integral_div,
    integral_coord_pow_eight]
  have h4 := integral_chiSq_pow_four_le hd
  have : (∫ x, chiSq d x ^ 4 ∂stdGaussianPi d) / (d : ℝ) ^ 2 ≤ 2401 * (d : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  nlinarith

/-- Fourth moment of an entry `⟨W, θ + θ⁰⟩ - θₐₐ/√d`: `≤ 7688 ‖θ‖⁴/d²`. -/
theorem integral_entry_fourth_le (hd : 0 < d) {θ : Mat d} (hθ : θ.IsHermitian) (a : Fin d) :
    ∫ x, (frobPair (quadFeature x) (θ + zeroRC a θ) - (Real.sqrt d)⁻¹ * θ a a) ^ 4
      ∂stdGaussianPi d ≤ 7688 * (∑ i, ∑ j, θ i j ^ 2) ^ 2 / (d : ℝ) ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hS : (θ + zeroRC a θ).IsHermitian := hθ.add (zeroRC_isHermitian hθ)
  have hF1 := actual_feature_F1 hd (θ + zeroRC a θ)
  have hI4 := integrable_frobPair_quadFeature_pow hS (j := 4) (by norm_num)
  set c := (Real.sqrt d)⁻¹ * θ a a
  have hpt : ∀ x, (frobPair (quadFeature x) (θ + zeroRC a θ) - c) ^ 4 ≤
      8 * (frobPair (quadFeature x) (θ + zeroRC a θ)) ^ 4 + 8 * c ^ 4 := fun x => by
    nlinarith [sq_nonneg (frobPair (quadFeature x) (θ + zeroRC a θ) + c),
      sq_nonneg (frobPair (quadFeature x) (θ + zeroRC a θ) - c),
      sq_nonneg ((frobPair (quadFeature x) (θ + zeroRC a θ)) ^ 2 - c ^ 2)]
  have hbig : Integrable (fun x => 8 * (frobPair (quadFeature x) (θ + zeroRC a θ)) ^ 4 + 8 * c ^ 4)
      (stdGaussianPi d) := (hI4.const_mul 8).add (integrable_const _)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity) hbig
    (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_add (hI4.const_mul 8) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  set F := ∑ i, ∑ j, θ i j ^ 2
  have hF0 : 0 ≤ F := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsum : ∑ i, ∑ j, (θ + zeroRC a θ) i j ^ 2 ≤ 4 * F := by
    have h1 : ∑ i, ∑ j, (θ + zeroRC a θ) i j ^ 2 ≤
        ∑ i, ∑ j, (2 * θ i j ^ 2 + 2 * zeroRC a θ i j ^ 2) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => by
        simp only [Matrix.add_apply]; nlinarith [sq_nonneg (θ i j - zeroRC a θ i j)]
    have h2 := sum_sq_zeroRC_le a θ
    simp only [sum_add_distrib, ← mul_sum] at h1
    linarith
  have hdiag : θ a a ^ 2 ≤ F := by
    have h1 : θ a a ^ 2 ≤ ∑ j, θ a j ^ 2 :=
      single_le_sum (f := fun j => θ a j ^ 2) (fun j _ => sq_nonneg _) (mem_univ a)
    have h2 : ∑ j, θ a j ^ 2 ≤ F :=
      single_le_sum (f := fun i => ∑ j, θ i j ^ 2) (fun i _ => sum_nonneg fun _ _ => sq_nonneg _)
        (mem_univ a)
    linarith
  have hc4 : c ^ 4 ≤ F ^ 2 / (d : ℝ) ^ 2 := by
    have : c ^ 4 = (θ a a ^ 2) ^ 2 / (d : ℝ) ^ 2 := by
      simp only [c, mul_pow, inv_pow]
      rw [show Real.sqrt d ^ 4 = (d : ℝ) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hd'.le]]
      field_simp
    rw [this]
    gcongr
  have hS2 : (∑ i, ∑ j, (θ + zeroRC a θ) i j ^ 2) ^ 2 ≤ 16 * F ^ 2 := by
    have h0 : 0 ≤ ∑ i, ∑ j, (θ + zeroRC a θ) i j ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hF1' : ∫ x, (frobPair (quadFeature x) (θ + zeroRC a θ)) ^ 4 ∂stdGaussianPi d ≤
      60 * (16 * F ^ 2) / (d : ℝ) ^ 2 := by
    calc ∫ x, (frobPair (quadFeature x) (θ + zeroRC a θ)) ^ 4 ∂stdGaussianPi d
        ≤ 15 * ((2 / d) * ∑ i, ∑ j, (θ + zeroRC a θ) i j ^ 2) ^ 2 := hF1
      _ = 60 * (∑ i, ∑ j, (θ + zeroRC a θ) i j ^ 2) ^ 2 / (d : ℝ) ^ 2 := by field_simp; ring
      _ ≤ 60 * (16 * F ^ 2) / (d : ℝ) ^ 2 := by gcongr
  have : 8 * ∫ x, (frobPair (quadFeature x) (θ + zeroRC a θ)) ^ 4 ∂stdGaussianPi d + 8 * c ^ 4 ≤
      8 * (60 * (16 * F ^ 2) / (d : ℝ) ^ 2) + 8 * (F ^ 2 / (d : ℝ) ^ 2) := by linarith
  refine this.trans (le_of_eq ?_)
  field_simp; ring

/-! ### Assembly -/

section Assembly

variable {N : ℕ} (b : Fin N → Mat d) (T : Fin N → Fin N → ℝ)

theorem thetaAC_isHermitian (hsym : ∀ j, (b j).IsHermitian) (a c : Fin d) :
    (thetaAC b T a c).IsHermitian := by
  unfold thetaAC IsHermitian
  simp only [conjTranspose_sum, conjTranspose_smul, star_trivial, (hsym _).eq]

theorem sum_sq_thetaAC (hb : ∀ j l, ∑ a, ∑ c, b j a c * b l a c = if j = l then 1 else 0) :
    ∑ a, ∑ c, ∑ i, ∑ l, thetaAC b T a c i l ^ 2 = ∑ j, ∑ k, T j k ^ 2 := by
  have h1 : ∀ a c, ∑ i, ∑ l, thetaAC b T a c i l ^ 2 = ∑ k, (∑ j, T j k * b j a c) ^ 2 := by
    intro a c
    have := KS216.sum_sq_orthonormal b hb (fun k => ∑ j, T j k * b j a c)
    rw [← this]
    simp [thetaAC, Matrix.sum_apply]
  simp_rw [h1]
  have h2 : ∀ k, ∑ a, ∑ c, (∑ j, T j k * b j a c) ^ 2 = ∑ j, T j k ^ 2 :=
    fun k => KS216.sum_sq_orthonormal b hb (fun j => T j k)
  calc ∑ a, ∑ c, ∑ k, (∑ j, T j k * b j a c) ^ 2
      = ∑ k, ∑ a, ∑ c, (∑ j, T j k * b j a c) ^ 2 := by
        rw [show (∑ a, ∑ c, ∑ k, (∑ j, T j k * b j a c) ^ 2) =
            ∑ a, ∑ k, ∑ c, (∑ j, T j k * b j a c) ^ 2 from
          sum_congr rfl fun a _ => Finset.sum_comm]
        exact Finset.sum_comm
    _ = ∑ k, ∑ j, T j k ^ 2 := by simp_rw [h2]
    _ = ∑ j, ∑ k, T j k ^ 2 := Finset.sum_comm

end Assembly

/-! ### (F2) -/

section F2

variable {N : ℕ} (b : Fin N → Mat d) (T : Fin N → Fin N → ℝ)

theorem continuous_actualY_coord (j : Fin N) :
    Continuous fun x : Fin d → ℝ => KS216.actualY b x j :=
  (continuous_frobPair_left (b j)).comp continuous_quadFeature

theorem continuous_quadY_actual :
    Continuous (KS216.quadY (KS216.actualY b) T) := by
  unfold KS216.quadY
  exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
    (continuous_const.mul (continuous_actualY_coord b j)).mul (continuous_actualY_coord b k)

theorem memLp_frobPair_sub_const (θ : Mat d) (c : ℝ) :
    MemLp (fun x : Fin d → ℝ => frobPair (quadFeature x) θ - c) 4 (stdGaussianPi d) := by
  simp only [frobPair_quadFeature]
  exact (((KS216.memLp_quadForm_four θ).sub (memLp_const _)).const_mul _).sub (memLp_const _)

theorem memLp_actualY_update (a : Fin d) (j : Fin N) :
    MemLp (fun x => KS216.actualY b (Function.update x a 0) j) 4 (stdGaussianPi d) := by
  simp only [KS216.actualY, frobPair_quadFeature_update]
  exact memLp_frobPair_sub_const _ _

theorem memLp_sq_of_memLp_four {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 4 (stdGaussianPi d)) :
    MemLp (fun x => f x ^ 2) 2 (stdGaussianPi d) := by
  have := hf.mul hf (r := 2)
  convert this using 1
  funext x; simp [sq]

/-- Pointwise bound on the Efron–Stein difference. -/
theorem quadY_sub_update_sq_le (hd : 0 < d) (hsym : ∀ j, (b j).IsHermitian)
    (hT : ∀ j k, T j k = T k j) (x : Fin d → ℝ) (a : Fin d) :
    (KS216.quadY (KS216.actualY b) T x -
        KS216.quadY (KS216.actualY b) T (Function.update x a 0)) ^ 2 ≤
      (1 / d) * (8 * ∑ c, (x a ^ 2 * chiSq d x) * Uentry b T x a c ^ 2 +
        2 * (x a ^ 4 * Uentry b T x a a ^ 2)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [quadY_sub_update b T hsym hT x a]
  set y := Function.update x a 0
  set S := ∑ c, Uentry b T x a c * y c
  have hS : S ^ 2 ≤ (∑ c, Uentry b T x a c ^ 2) * chiSq d x := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun c => Uentry b T x a c) y
    have h2 : ∑ c, y c ^ 2 ≤ chiSq d x := by
      unfold chiSq
      apply sum_le_sum; intro c _
      by_cases h : c = a
      · subst h; simp [y, sq_nonneg]
      · simp [y, Function.update_of_ne h]
    have h0 : 0 ≤ ∑ c, Uentry b T x a c ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    calc S ^ 2 ≤ (∑ c, Uentry b T x a c ^ 2) * ∑ c, y c ^ 2 := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 h0
  have hsq : ((Real.sqrt d)⁻¹ * (2 * x a * S + x a ^ 2 * Uentry b T x a a)) ^ 2 =
      (1 / d) * (2 * x a * S + x a ^ 2 * Uentry b T x a a) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hd'.le]; ring
  rw [hsq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h2 : (2 * x a * S + x a ^ 2 * Uentry b T x a a) ^ 2 ≤
      8 * (x a ^ 2 * S ^ 2) + 2 * (x a ^ 4 * Uentry b T x a a ^ 2) := by
    nlinarith [sq_nonneg (2 * x a * S - x a ^ 2 * Uentry b T x a a)]
  have h3 : x a ^ 2 * S ^ 2 ≤ ∑ c, (x a ^ 2 * chiSq d x) * Uentry b T x a c ^ 2 := by
    rw [← mul_sum]
    calc x a ^ 2 * S ^ 2 ≤ x a ^ 2 * ((∑ c, Uentry b T x a c ^ 2) * chiSq d x) :=
          mul_le_mul_of_nonneg_left hS (sq_nonneg _)
      _ = x a ^ 2 * chiSq d x * ∑ c, Uentry b T x a c ^ 2 := by ring
  linarith

/-- Per-coordinate Efron–Stein term. -/
theorem integral_quadY_sub_update_le (hd : 0 < d) (hsym : ∀ j, (b j).IsHermitian)
    (hT : ∀ j k, T j k = T k j) (a : Fin d) :
    ∫ x, (KS216.quadY (KS216.actualY b) T x -
        KS216.quadY (KS216.actualY b) T (Function.update x a 0)) ^ 2 ∂stdGaussianPi d ≤
      (1 / d) * (8 * ∑ c, (36 * d) * (88 * (∑ i, ∑ l, thetaAC b T a c i l ^ 2) / d) +
        2 * (11 * (88 * (∑ i, ∑ l, thetaAC b T a a i l ^ 2) / d))) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set X : (Fin d → ℝ) → ℝ := fun x => x a ^ 2 * chiSq d x
  obtain ⟨hX2, hXm⟩ := integral_coord_sq_chiSq_sq_le hd a
  have hUm : ∀ c, MemLp (fun x => Uentry b T x a c) 4 (stdGaussianPi d) := fun c =>
    memLp_frobPair_sub_const _ _
  have hU2 : ∀ c, MemLp (fun x => Uentry b T x a c ^ 2) 2 (stdGaussianPi d) := fun c =>
    memLp_sq_of_memLp_four (hUm c)
  have hθ : ∀ c, (thetaAC b T a c).IsHermitian := fun c => thetaAC_isHermitian b T hsym a c
  have hFn : ∀ c, 0 ≤ ∑ i, ∑ l, thetaAC b T a c i l ^ 2 := fun c =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hBn : ∀ c, 0 ≤ 88 * (∑ i, ∑ l, thetaAC b T a c i l ^ 2) / d := fun c =>
    div_nonneg (mul_nonneg (by norm_num) (hFn c)) hd'.le
  have hU4 : ∀ c, ∫ x, (Uentry b T x a c ^ 2) ^ 2 ∂stdGaussianPi d ≤
      (88 * (∑ i, ∑ l, thetaAC b T a c i l ^ 2) / d) ^ 2 := by
    intro c
    have h := integral_entry_fourth_le hd (hθ c) a
    have e : (fun x => (Uentry b T x a c ^ 2) ^ 2) = fun x =>
        (frobPair (quadFeature x) (thetaAC b T a c + zeroRC a (thetaAC b T a c)) -
          (Real.sqrt d)⁻¹ * thetaAC b T a c a a) ^ 4 := by
      funext x; unfold Uentry; ring
    rw [e]
    refine h.trans ?_
    have h0 : 0 ≤ ∑ i, ∑ l, thetaAC b T a c i l ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    rw [div_pow, mul_pow]
    gcongr
    norm_num
  have hx4m : MemLp (fun x : Fin d → ℝ => x a ^ 4) 2 (stdGaussianPi d) := by
    rw [memLp_two_iff_integrable_sq (by apply Measurable.aestronglyMeasurable; fun_prop)]
    have : (fun x : Fin d → ℝ => (x a ^ 4) ^ 2) = fun x => x a ^ 8 := by funext x; ring
    rw [this]; exact integrable_coord_pow a 8
  have hx8 : ∫ x, (x a ^ 4) ^ 2 ∂stdGaussianPi d ≤ (11 : ℝ) ^ 2 := by
    have : (fun x : Fin d → ℝ => (x a ^ 4) ^ 2) = fun x => x a ^ 8 := by funext x; ring
    rw [this, integral_coord_pow_eight]; norm_num
  have hX0 : ∀ x, 0 ≤ X x := fun x => mul_nonneg (sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)
  -- integrability of the bound
  have iA : ∀ c, Integrable (fun x => X x * Uentry b T x a c ^ 2) (stdGaussianPi d) := fun c =>
    hXm.integrable_mul (hU2 c)
  have iB : Integrable (fun x => x a ^ 4 * Uentry b T x a a ^ 2) (stdGaussianPi d) :=
    hx4m.integrable_mul (hU2 a)
  have hP : Integrable (fun x => (1 / (d : ℝ)) * (8 * ∑ c, X x * Uentry b T x a c ^ 2 +
      2 * (x a ^ 4 * Uentry b T x a a ^ 2))) (stdGaussianPi d) :=
    (((integrable_finsetSum _ fun c _ => iA c).const_mul 8).add (iB.const_mul 2)).const_mul _
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) hP
    (Filter.Eventually.of_forall fun x => quadY_sub_update_sq_le b T hd hsym hT x a)).trans ?_
  rw [integral_const_mul, integral_add ((integrable_finsetSum _ fun c _ => iA c).const_mul 8)
    (iB.const_mul 2), integral_const_mul, integral_const_mul, integral_finsetSum _ fun c _ => iA c]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hA : ∀ c, ∫ x, X x * Uentry b T x a c ^ 2 ∂stdGaussianPi d ≤
      (36 * d) * (88 * (∑ i, ∑ l, thetaAC b T a c i l ^ 2) / d) := fun c =>
    integral_mul_le_of_sq_le hX0 (fun x => sq_nonneg _) hXm (hU2 c) (by positivity)
      (hBn c) hX2 (hU4 c)
  have hB : ∫ x, x a ^ 4 * Uentry b T x a a ^ 2 ∂stdGaussianPi d ≤
      11 * (88 * (∑ i, ∑ l, thetaAC b T a a i l ^ 2) / d) :=
    integral_mul_le_of_sq_le (fun x => by positivity) (fun x => sq_nonneg _) hx4m (hU2 a)
      (by norm_num) (hBn a) hx8 (hU4 a)
  have := sum_le_sum fun c (_ : c ∈ univ) => hA c
  linarith

/-- **(F2) for the actual features** in orthonormal symmetric coordinates:
`Var (∑ⱼₖ Tⱼₖ YⱼYₖ) ≤ (30000/d) ∑ Tⱼₖ²` for symmetric `T`. -/
theorem actual_feature_F2 (hd : 0 < d) (hsym : ∀ j, (b j).IsHermitian)
    (hb : ∀ j l, ∑ a, ∑ c, b j a c * b l a c = if j = l then 1 else 0)
    (hT : ∀ j k, T j k = T k j) :
    variance (KS216.quadY (KS216.actualY b) T) (stdGaussianPi d) ≤
      (30000 / d) * ∑ j, ∑ k, T j k ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set f := KS216.quadY (KS216.actualY b) T
  have hfm : Measurable f := (continuous_quadY_actual b T).measurable
  have hf2 : Integrable (fun x => f x ^ 2) (stdGaussianPi d) :=
    (KS216.memLp_quadY (KS216.memLp_actualY b) T).integrable_sq
  set g : Fin d → (Fin d → ℝ) → ℝ := fun a x => f (Function.update x a 0)
  have hgm : ∀ a, Measurable (g a) := fun a =>
    ((continuous_quadY_actual b T).comp (continuous_id.update a continuous_const)).measurable
  have hg2 : ∀ a, Integrable (fun x => g a x ^ 2) (stdGaussianPi d) := fun a =>
    (KS216.memLp_quadY (Y := fun x j => KS216.actualY b (Function.update x a 0) j)
      (fun j => memLp_actualY_update b a j) T).integrable_sq
  have hgi : ∀ a x y, g a (Function.update x a y) = g a x := by
    intro a x y; simp only [g, Function.update_idem]
  have hES := efronStein_pi (fun _ : Fin d => gaussianReal 0 1) hfm hf2 g hgm hg2 hgi
  refine hES.trans ?_
  set F : Fin d → Fin d → ℝ := fun a c => ∑ i, ∑ l, thetaAC b T a c i l ^ 2
  have hF0 : ∀ a c, 0 ≤ F a c := fun a c => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hterm : ∀ a, ∫ x, (f x - g a x) ^ 2 ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) ≤
      (27280 / d) * ∑ c, F a c := by
    intro a
    refine (integral_quadY_sub_update_le b T hd hsym hT a).trans ?_
    have hdiag : F a a ≤ ∑ c, F a c := single_le_sum (fun c _ => hF0 a c) (mem_univ a)
    have hs0 : 0 ≤ ∑ c, F a c := sum_nonneg fun c _ => hF0 a c
    have e1 : ∑ c, (36 * (d : ℝ)) * (88 * F a c / d) = 3168 * ∑ c, F a c := by
      rw [mul_sum]; apply sum_congr rfl; intro c _; field_simp; ring
    show (1 / (d : ℝ)) * (8 * ∑ c, (36 * (d : ℝ)) * (88 * F a c / d) +
      2 * (11 * (88 * F a a / d))) ≤ _
    rw [e1]
    have h2 : 2 * (11 * (88 * F a a / d)) ≤ 1936 * ∑ c, F a c := by
      rw [show 2 * (11 * (88 * F a a / d)) = 1936 * (F a a / d) by ring]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [div_le_iff₀ hd']
      nlinarith
    rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hd'.le
    linarith
  calc ∑ a, ∫ x, (f x - g a x) ^ 2 ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1)
      ≤ ∑ a, (27280 / d) * ∑ c, F a c := sum_le_sum fun a _ => hterm a
    _ = (27280 / d) * ∑ j, ∑ k, T j k ^ 2 := by
        rw [← mul_sum, sum_sq_thetaAC b T hb]
    _ ≤ (30000 / d) * ∑ j, ∑ k, T j k ^ 2 := by
        have : 0 ≤ ∑ j, ∑ k, T j k ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
        gcongr; norm_num

/-- The hypothesis `hF2W` of A02's `KS216.prop_2_16_actual`, with `τ = √(30000/d)`. -/
theorem actual_feature_F2_for_prop_2_16 (hd : 0 < d) (hsym : ∀ j, (b j).IsHermitian)
    (hb : ∀ j l, ∑ a, ∑ c, b j a c * b l a c = if j = l then 1 else 0) :
    ∀ T : Fin N → Fin N → ℝ, (∀ j l, T j l = T l j) →
      variance (KS216.quadY (KS216.actualY b) T) (stdGaussianPi d) ≤
        Real.sqrt (30000 / d) ^ 2 * ∑ j, ∑ l, T j l ^ 2 := by
  intro T hT
  rw [Real.sq_sqrt (by positivity)]
  exact actual_feature_F2 b T hd hsym hb hT

end F2

end EllipsoidFitting.TighterWindow
