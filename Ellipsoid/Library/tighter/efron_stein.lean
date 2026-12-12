import Mathlib

/-! # The Efron–Stein inequality for product measures (worker A05) -/

open MeasureTheory ProbabilityTheory

namespace EllipsoidFitting.TighterWindow

namespace EfronStein

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

section TwoFactor

variable {α : Measure A} {β : Measure B} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
  {F : A × B → ℝ}

end TwoFactor

variable {X : Type*} [MeasurableSpace X]

theorem integral_pi_eq_prod {n : ℕ} (μ : Fin (n + 1) → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin (n + 1)) (h : (Fin (n + 1) → X) → ℝ) :
    ∫ x, h x ∂Measure.pi μ = ∫ p, h ((MeasurableEquiv.piFinSuccAbove (fun _ => X) i).symm p)
      ∂((μ i).prod (Measure.pi fun j => μ (i.succAbove j))) := by
  rw [← (measurePreserving_piFinSuccAbove μ i).integral_comp']
  simp

theorem integrable_pi_iff_prod {n : ℕ} (μ : Fin (n + 1) → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin (n + 1)) (h : (Fin (n + 1) → X) → ℝ) :
    Integrable (fun p => h ((MeasurableEquiv.piFinSuccAbove (fun _ => X) i).symm p))
      ((μ i).prod (Measure.pi fun j => μ (i.succAbove j))) ↔ Integrable h (Measure.pi μ) :=
  (measurePreserving_piFinSuccAbove μ i).symm.integrable_comp_emb
    (MeasurableEquiv.piFinSuccAbove (fun _ => X) i).symm.measurableEmbedding

end EfronStein

open EfronStein

variable {X : Type*} [MeasurableSpace X]

/-- **Fubini at one coordinate**: `∫ F dP = ∫ x, ∫ y, F (update x i y) ∂μ i ∂P`. -/
theorem integral_pi_update {n : ℕ} (μ : Fin n → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin n) {F : (Fin n → X) → ℝ} (hF : Integrable F (Measure.pi μ)) :
    ∫ x, F x ∂Measure.pi μ = ∫ x, ∫ y, F (Function.update x i y) ∂μ i ∂Measure.pi μ := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) i
    set ρ := (μ i).prod (Measure.pi fun j => μ (i.succAbove j))
    have hes : ∀ (a : X) (z : Fin n → X), e.symm (a, z) = Fin.insertNth i a z := fun a z => rfl
    have hFe : Integrable (fun p => F (e.symm p)) ρ := (integrable_pi_iff_prod μ i F).mpr hF
    set ψ : (Fin n → X) → ℝ := fun z => ∫ y, F (e.symm (y, z)) ∂μ i
    have hψ : Integrable ψ (Measure.pi fun j => μ (i.succAbove j)) := hFe.integral_prod_right
    have hupd : ∀ x : Fin (n + 1) → X, ∀ y, Function.update x i y = e.symm (y, (e x).2) := by
      intro x y
      rw [hes]
      simp [e, MeasurableEquiv.piFinSuccAbove_apply]
    calc ∫ x, F x ∂Measure.pi μ = ∫ p, F (e.symm p) ∂ρ := integral_pi_eq_prod μ i F
      _ = ∫ z, ψ z ∂(Measure.pi fun j => μ (i.succAbove j)) := integral_prod_symm _ hFe
      _ = ∫ p, ψ p.2 ∂ρ := by
          rw [integral_prod _ (hψ.comp_snd (μ i))]
          simp
      _ = ∫ x, ψ (e x).2 ∂Measure.pi μ := by
          rw [integral_pi_eq_prod μ i (fun x => ψ (e x).2)]
          refine integral_congr_ae (ae_of_all _ fun p => ?_)
          change ψ p.2 = ψ (e (e.symm p)).2
          rw [e.apply_symm_apply]
      _ = ∫ x, ∫ y, F (Function.update x i y) ∂μ i ∂Measure.pi μ := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [ψ, hupd]

end EllipsoidFitting.TighterWindow
