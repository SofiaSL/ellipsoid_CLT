import Ellipsoid.CLT.fourier_correction

/-! # Frequency tails of the polynomial scalar test

The Gaussian factor absorbs both powers in each monomial uniformly on the
positive ray. The remaining double pole has normalized integral one.
-/

noncomputable section
open MeasureTheory Real Set
namespace EllipsoidFitting.CriticalCLT.RowVariation

private lemma testPolynomial_bound (L : List (ℂ × ℕ × ℕ))
    (hL : ∀ t ∈ L, t.2.1 ≤ 6 ∧ t.2.2 ≤ 6) {z w : ℂ} {B : ℝ} (hB : 1 ≤ B)
    (hz : ‖z‖ ≤ B) (hw : ‖w‖ ≤ B) :
    ‖testPolynomial L z w‖ ≤ (L.map (fun t => ‖t.1‖)).sum * B^12 := by
  induction L with
  | nil => simp [testPolynomial]
  | cons t L ih =>
    obtain ⟨hj,hk⟩ := hL t (by simp)
    have hp {x : ℂ} {k : ℕ} (hx : ‖x‖ ≤ B) (hk : k ≤ 6) : ‖x‖^k ≤ B^6 :=
      (pow_le_pow_left₀ (norm_nonneg _) hx k).trans (pow_le_pow_right₀ hB hk)
    simp only [testPolynomial,List.map_cons,List.sum_cons,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih fun c hc => hL c (List.mem_cons_of_mem _ hc)))
    rw [norm_mul,norm_mul,norm_pow,norm_pow,mul_assoc,show B^12 = B^6*B^6 by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hp hz hj) (hp hw hk)
      (by positivity) (by positivity)) (norm_nonneg _)

private lemma frequency_envelope {s R u : ℝ} (hs : 0 ≤ s) (hR : 64000 ≤ R) (hu : R ≤ |u|) :
    ∃ B : ℝ, 1 ≤ B ∧ ‖line u‖ ≤ B ∧ ‖(s:ℂ)‖ ≤ B ∧
      ‖leading s u‖ * B^12 ≤ exp (-(R^2)/16) := by
  have hsq : R^2 ≤ u^2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (by linarith) hu 2
  have h0 : 64000^2 ≤ R^2 := pow_le_pow_left₀ (by norm_num) hR 2
  let x := s/12 + u^2/48
  have hx : 100 ≤ x := by unfold x; linarith
  have he : 1+48*x ≤ exp x := by
    have h := Real.pow_div_factorial_le_exp x (by linarith) 2
    norm_num [Nat.factorial] at h
    nlinarith
  refine ⟨exp x,by linarith,?_,?_,?_⟩
  · refine le_trans ?_ he
    apply le_of_sq_le_sq _ (by linarith)
    rw [line_norm_sq]
    unfold x
    nlinarith [sq_nonneg (48*(s/12+u^2/48))]
  · rw [Complex.norm_real,Real.norm_of_nonneg hs]
    exact le_trans (by unfold x; linarith [sq_nonneg u]) he
  · rw [leading_norm,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    unfold x
    norm_num
    linarith

/-- Truncating the vertical Fourier integral costs only a Gaussian frequency
tail times the sum of the absolute coefficients, uniformly for nonnegative s. -/
theorem testPolynomial_frequency (L : List (ℂ × ℕ × ℕ))
    (hL : ∀ t ∈ L, t.2.1 ≤ 6 ∧ t.2.2 ≤ 6) {s R : ℝ} (hs : 0 ≤ s) (hR : 64000 ≤ R) :
    ‖(π:ℝ)⁻¹ • ∫ u in (Set.Icc (-R) R)ᶜ, leading s u * testPolynomial L (line u) s / (line u)^2‖ ≤
      (L.map (fun t => ‖t.1‖)).sum * Real.exp (-(R^2)/16) := by
  let A := (L.map (fun t => ‖t.1‖)).sum
  have hA : 0 ≤ A := List.sum_nonneg (fun _ h => by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    exact norm_nonneg _)
  let C := A * Real.exp (-(R^2)/16)
  let f (u : ℝ) := leading s u * testPolynomial L (line u) s / (line u)^2
  have hb (u : ℝ) : ‖(Icc (-R) R)ᶜ.indicator f u‖ ≤ C * (1+u^2)⁻¹ := by
    by_cases hu : u ∈ Icc (-R) R
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hu),norm_zero]
      unfold C
      positivity
    obtain ⟨B,hB,hz,hw,he⟩ := frequency_envelope hs hR (le_of_not_ge (mt abs_le.mp hu))
    unfold f
    rw [indicator_of_mem (mem_compl hu),norm_div,norm_pow,line_norm_sq,div_eq_mul_inv,norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left (testPolynomial_bound L hL hB hz hw) (norm_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he hA
  have hi := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul C) (.of_forall hb)
  rw [integral_indicator measurableSet_Icc.compl,integral_const_mul,integral_univ_inv_one_add_sq] at hi
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ π⁻¹)).trans_eq (by unfold C A; field_simp)

end EllipsoidFitting.CriticalCLT.RowVariation
