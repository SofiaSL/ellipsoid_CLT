import Mathlib
import tighter.gordon_stein

/-!
# Rotation invariance of a pair of standard Gaussian vectors, and the Gaussian MGF

* `pairRot θ (x, y) = (sin θ • x + cos θ • y, cos θ • x − sin θ • y)`;
  `measurePreserving_pairRot`: it preserves `γₙ ⊗ γₙ`, where `γₙ = stdGaussianPi n`.
  The proof goes through `EuclideanSpace ℝ (Fin n ⊕ Fin n)` and Mathlib's `stdGaussian_map`.
* `lintegral_exp_sum_mul`: `∫⁻ ofReal (exp (∑ aᵢ wᵢ)) dγₙ = ofReal (exp (∑ aᵢ² / 2))`.
-/

open MeasureTheory ProbabilityTheory Real WithLp
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow.Concentration

open EllipsoidFitting.TighterWindow

variable {n : ℕ}

/-! ### The rotation on the doubled index set -/

/-- The concrete map on `Fin n ⊕ Fin n → ℝ`. -/
noncomputable def sumRot (θ : ℝ) (z : Fin n ⊕ Fin n → ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i => sin θ * z (.inl i) + cos θ * z (.inr i))
    (fun i => cos θ * z (.inl i) - sin θ * z (.inr i))

theorem sumRot_sumRot (θ : ℝ) (z : Fin n ⊕ Fin n → ℝ) : sumRot θ (sumRot θ z) = z := by
  funext k
  have h := sin_sq_add_cos_sq θ
  rcases k with i | i
  · simp only [sumRot, Sum.elim_inl, Sum.elim_inr]
    linear_combination (z (.inl i)) * h
  · simp only [sumRot, Sum.elim_inl, Sum.elim_inr]
    linear_combination (z (.inr i)) * h

/-- `sumRot θ` as a linear map. -/
noncomputable def sumRotLin (θ : ℝ) : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) where
  toFun := sumRot θ
  map_add' z w := by
    funext k; rcases k with i | i <;> simp [sumRot] <;> ring
  map_smul' c z := by
    funext k; rcases k with i | i <;> simp [sumRot] <;> ring

theorem sum_sq_sumRot (θ : ℝ) (z : Fin n ⊕ Fin n → ℝ) :
    ∑ k, (sumRot θ z k) ^ 2 = ∑ k, z k ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sumRot, Sum.elim_inl, Sum.elim_inr]
  have h := sin_sq_add_cos_sq θ
  linear_combination (z (.inl i) ^ 2 + z (.inr i) ^ 2) * h

/-- `sumRot θ` as a linear isometry equivalence of `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def sumRotIso (θ : ℝ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) where
  toLinearEquiv :=
    ((WithLp.linearEquiv 2 ℝ (Fin n ⊕ Fin n → ℝ)).trans
      (LinearEquiv.ofInvolutive (sumRotLin θ) (sumRot_sumRot θ))).trans
      (WithLp.linearEquiv 2 ℝ (Fin n ⊕ Fin n → ℝ)).symm
  norm_map' x := by
    change ‖(toLp 2 (sumRot θ x.ofLp) : EuclideanSpace ℝ (Fin n ⊕ Fin n))‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact sum_sq_sumRot θ x.ofLp

theorem measurable_sumRot (θ : ℝ) : Measurable (sumRot (n := n) θ) := by
  refine Measurable.of_eval fun k => ?_
  rcases k with i | i
  · exact ((measurable_pi_apply _).const_mul _).add ((measurable_pi_apply _).const_mul _)
  · exact ((measurable_pi_apply _).const_mul _).sub ((measurable_pi_apply _).const_mul _)

/-- The standard Gaussian on `Fin n ⊕ Fin n → ℝ` is invariant under `sumRot θ`. -/
theorem map_sumRot (θ : ℝ) :
    (Measure.pi fun _ : Fin n ⊕ Fin n => gaussianReal 0 1).map (sumRot θ) =
      Measure.pi fun _ : Fin n ⊕ Fin n => gaussianReal 0 1 := by
  set P := Measure.pi fun _ : Fin n ⊕ Fin n => gaussianReal 0 1
  have hP : P.map (toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    map_pi_eq_stdGaussian
  have hP' : P = (stdGaussian (EuclideanSpace ℝ (Fin n ⊕ Fin n))).map ofLp := by
    rw [← hP, Measure.map_map (by fun_prop) (by fun_prop)]
    have : (ofLp ∘ toLp 2 : (Fin n ⊕ Fin n → ℝ) → (Fin n ⊕ Fin n → ℝ)) = id := rfl
    rw [this, Measure.map_id]
  have hfac : sumRot (n := n) θ = ofLp ∘ (sumRotIso (n := n) θ) ∘ toLp 2 := rfl
  calc P.map (sumRot θ)
      = ((stdGaussian (EuclideanSpace ℝ (Fin n ⊕ Fin n))).map (sumRotIso θ)).map ofLp := by
        have h1 : Measurable (sumRotIso (n := n) θ) := (sumRotIso (n := n) θ).continuous.measurable
        have h2 : Measurable (ofLp : EuclideanSpace ℝ (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n → ℝ)) := by
          fun_prop
        have h3 : Measurable (toLp 2 : (Fin n ⊕ Fin n → ℝ) → EuclideanSpace ℝ (Fin n ⊕ Fin n)) := by
          fun_prop
        rw [hfac, ← hP, Measure.map_map h2 h1, Measure.map_map (h2.comp h1) h3]
        rfl
    _ = P := by rw [stdGaussian_map, ← hP']

/-! ### The rotation of a pair -/

/-- `pairRot θ (x, y) = (sin θ • x + cos θ • y, cos θ • x − sin θ • y)`. -/
noncomputable def pairRot (θ : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (sin θ • p.1 + cos θ • p.2, cos θ • p.1 - sin θ • p.2)

theorem measurable_pairRot (θ : ℝ) : Measurable (pairRot (n := n) θ) := by
  unfold pairRot; fun_prop

theorem pairRot_eq (θ : ℝ) :
    pairRot (n := n) θ = (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin n => ℝ) ∘
      sumRot θ ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin n => ℝ).symm := by
  funext p
  ext i <;> simp [pairRot, sumRot, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

/-- **Rotation invariance.** `pairRot θ` preserves `γₙ ⊗ γₙ`. -/
theorem measurePreserving_pairRot (θ : ℝ) :
    MeasurePreserving (pairRot (n := n) θ) ((stdGaussianPi n).prod (stdGaussianPi n))
      ((stdGaussianPi n).prod (stdGaussianPi n)) := by
  have hS := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin n ⊕ Fin n => ℝ)
    (fun _ => gaussianReal 0 1)
  have hR : MeasurePreserving (sumRot (n := n) θ)
      (Measure.pi fun _ : Fin n ⊕ Fin n => gaussianReal 0 1)
      (Measure.pi fun _ : Fin n ⊕ Fin n => gaussianReal 0 1) :=
    ⟨measurable_sumRot θ, map_sumRot θ⟩
  have hSi := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Fin n ⊕ Fin n => ℝ)
    (fun _ => gaussianReal 0 1)
  rw [pairRot_eq]
  exact hS.comp (hR.comp hSi)

/-! ### Gaussian MGF of a linear form -/

theorem lintegral_exp_mul_gaussianReal (a : ℝ) :
    ∫⁻ w, ENNReal.ofReal (exp (a * w)) ∂gaussianReal 0 1 = ENNReal.ofReal (exp (a ^ 2 / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal a)
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le)]
  have h := mgf_gaussianReal (μ := 0) (v := 1) (X := id) (p := gaussianReal 0 1)
    (HasLaw.id) a
  simp only [mgf, id, zero_mul, NNReal.coe_one, one_mul, zero_add] at h
  rw [h]

/-- `∫⁻ exp(∑ aᵢ wᵢ) dγₙ = exp(∑ aᵢ²/2)`. -/
theorem lintegral_exp_sum_mul (a : Fin n → ℝ) :
    ∫⁻ w, ENNReal.ofReal (exp (∑ i, a i * w i)) ∂stdGaussianPi n =
      ENNReal.ofReal (exp (∑ i, a i ^ 2 / 2)) := by
  have hint : Integrable (fun w : Fin n → ℝ => ∏ i, exp (a i * w i)) (stdGaussianPi n) :=
    Integrable.fintype_prod (f := fun i (w : ℝ) => exp (a i * w))
      fun i => integrable_exp_mul_gaussianReal (a i)
  have heq : (fun w : Fin n → ℝ => exp (∑ i, a i * w i)) = fun w => ∏ i, exp (a i * w i) := by
    funext w; rw [exp_sum]
  rw [← ofReal_integral_eq_lintegral_ofReal (heq ▸ hint)
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le), heq]
  unfold stdGaussianPi
  rw [integral_fintype_prod_eq_prod (fun i (w : ℝ) => exp (a i * w))]
  congr 1
  rw [exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := mgf_gaussianReal (μ := 0) (v := 1) (X := id) (p := gaussianReal 0 1)
    (HasLaw.id) (a i)
  simp only [mgf, id, zero_mul, NNReal.coe_one, one_mul, zero_add] at h
  rw [h]

end EllipsoidFitting.TighterWindow.Concentration
