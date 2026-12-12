import Ellipsoid.CLT.level_profile

/-! # Finite polynomial model for the limiting signed correction

The coefficient list for the angular drift has already canceled the double
pole. Restore those powers for a direct comparison with the scalar test.
-/

noncomputable section
open Real
namespace EllipsoidFitting.CriticalCLT.Level
open RowVariation

private lemma model_size {b θ D : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hD : 1000000 ≤ D) (hθ : |θ| ≤ D) :
    ((withScale (-1) (signedTerms b θ)).map fun t => ‖t.1‖).sum ≤ D^100 := by
  have hb2 : b^2 ≤ 1 := pow_le_one₀ hb hb'
  have h1 : b^2*|θ| ≤ D := (mul_le_of_le_one_left (abs_nonneg _) hb2).trans hθ
  have h2 : b^2*|θ|^2 ≤ D^2 := (mul_le_of_le_one_left (sq_nonneg _) hb2).trans
    (pow_le_pow_left₀ (abs_nonneg _) hθ 2)
  have h3 : 1000000 * D^2 ≤ D^3 := by
    rw [pow_succ' D 2]
    exact mul_le_mul_of_nonneg_right hD (sq_nonneg D)
  have h4 : D ≤ D^2 := le_self_pow₀ (by linarith) (by decide)
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ D) (by decide : 3 ≤ (100:ℕ)))
  rw [sq_abs] at h2
  rw [scaled_bound,norm_neg,norm_one,one_mul]
  simp only [signedTerms,AngularCoefficient.terms,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Complex.norm_real,Real.norm_eq_abs]
  norm_num [abs_mul,
    abs_pow,abs_of_nonneg hb,abs_of_nonneg (sub_nonneg.mpr hb2)]
  linarith only [h1,h2,h3,h4,hD,hb2,sq_nonneg b]

/-- The negative limiting polynomial is a valid scalar test of bounded
degree and polynomially bounded absolute coefficient sum. -/
theorem limitPoly_list {d : ℕ} {θ : ℝ} (hd : 1000000 ≤ d) (hθ : |θ|+4 ≤ log d) :
    ∃ L : List (ℂ × ℕ × ℕ), (L.map (fun t => ‖t.1‖)).sum ≤ (d:ℝ)^100 ∧
      (∀ t ∈ L, t.2.1 ≤ 6 ∧ t.2.2 ≤ 6) ∧
      ∀ s u : ℝ, testPolynomial L (line u) s = -limitPoly θ s u := by
  let b := 2*√2/(3*π)
  refine ⟨withScale (-1) (signedTerms b θ),?_,?_,?_⟩
  · have hD : 1000000 ≤ (d:ℝ) := by exact_mod_cast hd
    have hb : b ≤ 1 := by
      rw [show b = _ from rfl,div_le_one (by positivity)]
      linarith [Real.pi_gt_three,show √2 ≤ 2 by rw [sqrt_le_iff];norm_num]
    exact model_size (by unfold b; positivity) hb hD
      (by linarith [Real.log_le_sub_one_of_pos (show 0 < (d:ℝ) by linarith)])
  · norm_num [withScale,signedTerms,AngularCoefficient.terms,List.forall_mem_cons]
  · intro s u
    rw [scaled_eval,neg_one_mul,← signedPolynomial_eq]
    rfl

end EllipsoidFitting.CriticalCLT.Level
