import tighter.ks_mean_discharge
import tighter.ks_prop_2_16_final

/-!
# Adapter from Prop. 2.16 to the `V` input of `KSRowInput` (worker A02)

* `ellZ`: the leverage `ℓ(z) = yᵀ Q y - 2 v·y + c` of a matrix feature `z` in orthonormal
  coordinates `yⱼ = ⟨z, bⱼ⟩`.
* `integral_ellZ_sub_sq_lawW`: under the actual row law, `∫ (ℓ - Eℓ)² = Var ℓ(actualY b)`.
* `prop_2_16_lawW`: with `(Q, v, c)` the blocks of `H⁻¹` (A05 Lemma 4.1), this is
  `≤ 2β⁻² N (√(30000/d)/(2/d) + 1)²` (`prop_2_16_actual_final`).
* `sqrt_V_le`: for `N ≤ d²`, `√(2β⁻² N (√(30000/d)/(2/d)+1)²) ≤ c_V β⁻¹ d√d`,
  `c_V = √2 (√7500 + 1)`.
-/

open MeasureTheory ProbabilityTheory Finset Matrix

namespace EllipsoidFitting.TighterWindow.KSMeanGen

open EllipsoidFitting EllipsoidFitting.TighterWindow KS216 KS214

variable {d N : ℕ}

/-- Coordinates of a matrix feature. -/
noncomputable def coordZ (b : Fin N → Mat d) (z : SqMat d) : Fin N → ℝ :=
  fun j => TighterWindow.frobPair z (b j)

/-- Leverage of a matrix feature. -/
noncomputable def ellZ (b : Fin N → Mat d) (Q : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (c : ℝ)
    (z : SqMat d) : ℝ :=
  ell (fun z' : SqMat d => coordZ b z') Q v c z

theorem ellZ_quadFeature (b : Fin N → Mat d) (Q : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (c : ℝ)
    (g : Fin d → ℝ) : ellZ b Q v c (quadFeature g) = ell (actualY b) Q v c g := rfl

theorem continuous_ellZ (b : Fin N → Mat d) (Q : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (c : ℝ) :
    Continuous (ellZ b Q v c) := by
  have hc : ∀ j, Continuous fun z : SqMat d => coordZ b z j := fun j =>
    continuous_frobPair_left (b j)
  unfold ellZ ell quadY linY
  refine ((continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
    ((continuous_const.mul (hc j)).mul (hc k))).sub
    (continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_const.mul (hc j)))).add
    continuous_const

theorem integral_ellZ_sub_sq_lawW (b : Fin N → Mat d) (Q : Fin N → Fin N → ℝ) (v : Fin N → ℝ)
    (c : ℝ) :
    ∫ z, (ellZ b Q v c z - ∫ z', ellZ b Q v c z' ∂lawWg (stdGaussianPoint d) quadFeature) ^ 2
        ∂lawWg (stdGaussianPoint d) quadFeature =
      variance (ell (actualY b) Q v c) (stdGaussianPi d) := by
  have hm := (continuous_ellZ b Q v c).measurable
  rw [← variance_eq_integral hm.aemeasurable]
  unfold lawWg
  rw [variance_map hm.aemeasurable continuous_quadFeature.measurable.aemeasurable]
  rfl

theorem prop_2_16_lawW (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (hN : 1 ≤ N)
    (b : Fin N → Mat d) (hsym : ∀ j, (b j).IsHermitian)
    (hb : ∀ j l, ∑ a, ∑ c, b j a c * b l a c = if j = l then 1 else 0)
    (H : Matrix (Fin N ⊕ Unit) (Fin N ⊕ Unit) ℝ) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β (2 / d) x ≤ x ⬝ᵥ (H *ᵥ x)) :
    ∫ z, (ellZ b (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹) z -
        ∫ z', ellZ b (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹) z'
          ∂lawWg (stdGaussianPoint d) quadFeature) ^ 2 ∂lawWg (stdGaussianPoint d) quadFeature ≤
      2 * (β ^ 2)⁻¹ * N * (Real.sqrt (30000 / d) / (2 / d) + 1) ^ 2 := by
  exact (integral_ellZ_sub_sq_lawW b (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹)).le.trans
    (prop_2_16_actual_final hd hβ hN b hsym hb H hHs hH)

theorem sqrt_V_le (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (hNd : (N : ℝ) ≤ (d : ℝ) ^ 2) :
    Real.sqrt (2 * (β ^ 2)⁻¹ * N * (Real.sqrt (30000 / d) / (2 / d) + 1) ^ 2) ≤
      Real.sqrt 2 * (Real.sqrt 7500 + 1) / β * (d * Real.sqrt d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd'
  have hr : Real.sqrt (30000 / d) / (2 / d) = Real.sqrt 7500 * Real.sqrt d := by
    have h1 : Real.sqrt (30000 / d) = Real.sqrt 30000 / Real.sqrt d := Real.sqrt_div' _ hd'.le
    have h2 : Real.sqrt 30000 = 2 * Real.sqrt 7500 := by
      rw [show (30000 : ℝ) = 2 ^ 2 * 7500 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have h3 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd'.le
    rw [h1, h2]; field_simp; nlinarith [h3]
  rw [hr]
  have hb : 0 < β := hβ
  have key : 2 * (β ^ 2)⁻¹ * N * (Real.sqrt 7500 * Real.sqrt d + 1) ^ 2 ≤
      (Real.sqrt 2 * (Real.sqrt 7500 + 1) / β * (d * Real.sqrt d)) ^ 2 := by
    have h1 : Real.sqrt 7500 * Real.sqrt d + 1 ≤ (Real.sqrt 7500 + 1) * Real.sqrt d := by
      have : 1 ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; exact hd1
      nlinarith [Real.sqrt_nonneg 7500]
    have h1' : (Real.sqrt 7500 * Real.sqrt d + 1) ^ 2 ≤ ((Real.sqrt 7500 + 1) * Real.sqrt d) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsd2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd'.le
    have hb2 : 0 < (β ^ 2)⁻¹ := by positivity
    calc 2 * (β ^ 2)⁻¹ * N * (Real.sqrt 7500 * Real.sqrt d + 1) ^ 2
        ≤ 2 * (β ^ 2)⁻¹ * (d : ℝ) ^ 2 * ((Real.sqrt 7500 + 1) * Real.sqrt d) ^ 2 := by
          gcongr
      _ = _ := by
          have e : (Real.sqrt 2 * (Real.sqrt 7500 + 1) / β * (d * Real.sqrt d)) ^ 2 =
              Real.sqrt 2 ^ 2 * (Real.sqrt 7500 + 1) ^ 2 * (d : ℝ) ^ 2 * Real.sqrt d ^ 2 / β ^ 2 := by
            field_simp
          rw [e, mul_pow, hs2, hsd2]
          field_simp
  calc Real.sqrt (2 * (β ^ 2)⁻¹ * N * (Real.sqrt 7500 * Real.sqrt d + 1) ^ 2)
      ≤ Real.sqrt ((Real.sqrt 2 * (Real.sqrt 7500 + 1) / β * (d * Real.sqrt d)) ^ 2) :=
        Real.sqrt_le_sqrt key
    _ = _ := Real.sqrt_sq (by positivity)

end EllipsoidFitting.TighterWindow.KSMeanGen
