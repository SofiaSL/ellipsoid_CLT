import roadmap.ellipsoid_clt_stein
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Covariance identity along the Gaussian rotation

Differentiate the covariance of a projection energy with a test of the
unrotated energy. Gaussian integration by parts in the independent velocity
replaces the derivative by the overlap of two gradients.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.GaussianPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : E → ℝ} {G : E → E}

def wave (u x : ℝ) : ℂ := Complex.exp (↑(u*x) * Complex.I)

@[simp] theorem wave_norm (u x : ℝ) : ‖wave u x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_deriv {x : ℝ → ℝ} {v s : ℝ} (u : ℝ) (h : HasDerivAt x v s) :
    HasDerivAt (fun t => wave u (x t)) (u * Complex.I * wave u (x s) * v) s := by
  have he := (((h.const_mul u).ofReal_comp).mul_const Complex.I).cexp
  convert he using 1 <;> unfold wave <;> push_cast <;> ring

omit [BorelSpace E] in
theorem Energy.slice (h : Energy F G) (x : E) (t u : ℝ) :
    ∃ B, Phase (fun y => wave u (F (pos (-t) (x,y))))
      (fun y => G (pos (-t) (x,y)))
      (fun y => (-Real.sin t : ℝ) * (u * Complex.I * wave u (F (pos (-t) (x,y))))) B := by
  obtain ⟨b,hb,hg,_⟩ := h.growth
  have hf := h.continuous
  have hc := h.grad
  refine ⟨b*(1+‖x‖)+|u|, by unfold pos wave; fun_prop, by unfold pos; fun_prop,
    by unfold pos wave; fun_prop, by positivity, fun y => (wave_norm _ _).le, ?_, ?_, ?_⟩
  · intro y
    apply (hg _).trans
    have hp : ‖pos (-t) (x,y)‖ ≤ ‖x‖ + ‖y‖ := by
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))
    calc
      _ ≤ b*((1+‖x‖)*(1+‖y‖)) := by
        gcongr
        nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]
      _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_add_of_nonneg_right (abs_nonneg _)
  · intro y
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      wave_norm, mul_one, abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
      (le_add_of_nonneg_left (by positivity))
  · intro γ w s hd
    have hh : HasDerivAt (fun r => pos (-t) (x,γ r)) ((-Real.sin t) • w) s := by
      simp only [pos, Real.sin_neg]
      exact (hd.const_smul _).const_add _
    convert wave_deriv u (h.chain hh) using 1
    rw [real_inner_smul_right]
    push_cast
    ring

def overlap (G : E → E) (t : ℝ) (p : E × E) := ⟪G (pos t p), G p.1⟫

def flux (F : E → ℝ) (G : E → E) (u t : ℝ) (p : E × E) :=
  (overlap G t p : ℂ) * wave u (F p.1)

def transport (F : E → ℝ) (G : E → E) (u t : ℝ) (p : E × E) :=
  (⟪G (pos t p), vel t p⟫ : ℂ) * wave u (F p.1)

omit [BorelSpace E] in
theorem Energy.overlap_bound (h : Energy F G) :
    ∃ B : ℝ, ∀ t (p : E × E), ‖overlap G t p‖ ≤ B * radius p ^ 2 := by
  obtain ⟨b,hb,hg,_⟩ := h.growth
  refine ⟨b^2, fun t p => ?_⟩
  have h0 : 1 + ‖p.1‖ ≤ radius p := by simpa [pos] using (radius_bounds 0 p).1
  unfold overlap
  apply (norm_inner_le_norm _ _).trans
  rw [← mul_pow, sq]
  exact mul_le_mul ((hg _).trans (mul_le_mul_of_nonneg_left (radius_bounds t p).1 hb))
    ((hg _).trans (mul_le_mul_of_nonneg_left h0 hb)) (norm_nonneg _)
    (mul_nonneg hb (by unfold radius; positivity))

theorem Energy.flux_integrable (h : Energy F G) (u t : ℝ) :
    Integrable (flux F G u t) (pairLaw E) := by
  obtain ⟨B,hb⟩ := h.overlap_bound
  have hf := h.continuous
  have hg := h.grad
  refine ((radius_pow 2).const_mul B).mono' (by unfold flux overlap pos wave; fun_prop) ?_
  exact .of_forall fun p => by simpa [flux] using hb t p

def weighted (F : E → ℝ) (u t : ℝ) (p : E × E) := (F (pos t p) : ℂ) * wave u (F p.1)

theorem Energy.derivative (h : Energy F G) (t u : ℝ) :
    Integrable (transport F G u t) (pairLaw E) ∧
    HasDerivAt (fun s => ∫ p, weighted F u s p ∂pairLaw E)
      (∫ p, transport F G u t p ∂pairLaw E) t := by
  obtain ⟨b,hb,hg,hf⟩ := h.growth
  have he := h.continuous
  have hc := h.grad
  have hi : Integrable (weighted F u t) (pairLaw E) := by
    refine ((radius_pow 2).const_mul b).mono' (by unfold weighted pos wave; fun_prop) ?_
    refine .of_forall fun p => ?_
    rw [weighted, norm_mul, wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (hf _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (radius_bounds t p).1 2) hb)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := weighted F u) (F' := transport F G u) (s := Set.univ) univ_mem
    (.of_forall fun _ => by unfold weighted pos wave; fun_prop) hi
    (by unfold transport pos vel wave; fun_prop) ?_ ((radius_pow 2).const_mul b) ?_
  · refine .of_forall fun p s _ => ?_
    rw [transport, norm_mul, wave_norm, mul_one, Complex.norm_real]
    apply (norm_inner_le_norm _ _).trans
    obtain ⟨h1,h2⟩ := radius_bounds s p
    change _ ≤ b * radius p ^ 2
    rw [sq, ← mul_assoc]
    exact mul_le_mul ((hg _).trans (mul_le_mul_of_nonneg_left h1 hb))
      (by linarith) (norm_nonneg _) (by unfold radius; positivity)
  · exact .of_forall fun p s _ => (h.chain (pos_deriv s p)).ofReal_comp.mul_const _

private theorem undo {A H : E × E → ℂ} {t : ℝ} (ha : Continuous A)
    (he : ∀ p, A (spin t p) = H p) (hi : Integrable H (pairLaw E)) :
    (∫ p, H p ∂pairLaw E) = ∫ x, ∫ y, A (x,y) ∂stdGaussian E ∂stdGaussian E := by
  have hp := spin_preserving (E := E) t
  have h : Integrable A (pairLaw E) := by
    rw [← hp.map_eq, integrable_map_measure ha.aestronglyMeasurable hp.measurable.aemeasurable]
    simpa only [Function.comp_def, he] using hi
  rw [← integral_prod _ h, ← integral_spin A ha t]
  simp_rw [he]

theorem Energy.covariance_deriv (h : Energy F G) (u t : ℝ) :
    HasDerivAt (fun s => ∫ p, weighted F u s p ∂pairLaw E)
      (((-Real.sin t : ℝ) : ℂ) * (u * Complex.I) *
        ∫ p, flux F G u t p ∂pairLaw E) t := by
  obtain ⟨hi,hd⟩ := h.derivative t u
  have hf := h.continuous
  have hg := h.grad
  let V := fun p : E × E => wave u (F (pos (-t) p))
  let A := fun p : E × E => V p * (⟪G p.1,p.2⟫ : ℂ)
  let H := fun p : E × E => (⟪G (pos (-t) p),G p.1⟫ : ℂ) * V p
  have ha : ∀ p, A (spin t p) = transport F G u t p := by
    intro p
    unfold A V transport
    rw [unspin, mul_comm]
    rfl
  have hh : ∀ p, H (spin t p) = flux F G u t p := by
    intro p
    unfold H V flux overlap
    rw [unspin, real_inner_comm]
    rfl
  suffices he : (∫ p, transport F G u t p ∂pairLaw E) =
      ((-Real.sin t : ℝ) : ℂ) * (u * Complex.I) *
        ∫ p, flux F G u t p ∂pairLaw E by rwa [← he]
  rw [undo (by unfold A V wave pos; fun_prop) ha hi,
      undo (by unfold H V wave pos; fun_prop) hh (h.flux_integrable u t), ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  obtain ⟨B,hb⟩ := h.slice x t u
  change (∫ y, wave u (F (pos (-t) (x,y))) * (⟪G x,y⟫ : ℂ) ∂stdGaussian E) = _
  dsimp only
  rw [stein hb, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun y => by unfold H V; ring

theorem Energy.continuous_flux (h : Energy F G) (u : ℝ) :
    Continuous (fun t => ∫ p, flux F G u t p ∂pairLaw E) := by
  obtain ⟨B,hb⟩ := h.overlap_bound
  have hf := h.continuous
  have hg := h.grad
  refine continuous_of_dominated (fun _ => by unfold flux overlap pos wave; fun_prop)
    (fun t => .of_forall fun p => ?_) ((radius_pow 2).const_mul B)
    (.of_forall fun p => by unfold flux overlap pos wave; fun_prop)
  simpa [flux] using hb t p

def mixed (F : E → ℝ) (u : ℝ) :=
  ∫ x, (F x : ℂ) * wave u (F x) ∂stdGaussian E

theorem Energy.covariance (h : Energy F G) (u : ℝ) :
    mixed F u = u * Complex.I *
      ∫ t in (0:ℝ)..Real.pi/2, (Real.sin t : ℂ) *
        ∫ p, flux F G u t p ∂pairLaw E := by
  have hc := h.continuous_flux u
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := Real.pi/2) (fun t _ => h.covariance_deriv u t)
    ((((Complex.continuous_ofReal.comp Real.continuous_sin.neg).mul continuous_const).mul hc).intervalIntegrable _ _)
  have hz : (∫ p, weighted F u (Real.pi/2) p ∂pairLaw E) = 0 := by
    simp only [weighted, pos, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul,
      one_smul, zero_add]
    simp_rw [mul_comm _ (wave _ _)]
    rw [integral_prod_mul (fun x => wave u (F x)) (fun x => (F x : ℂ)), integral_complex_ofReal, h.mean, Complex.ofReal_zero, mul_zero]
  have h0 : (∫ p, weighted F u 0 p ∂pairLaw E) = mixed F u := by
    simp only [weighted, pos, Real.cos_zero, Real.sin_zero, zero_smul, one_smul, add_zero]
    simpa only [probReal_univ, one_smul, mixed] using integral_fun_fst (μ := stdGaussian E) (ν := stdGaussian E)
      (f := fun x => (F x : ℂ) * wave u (F x))
  rw [hz, h0, zero_sub] at hi
  rw [← neg_inj, ← hi, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  push_cast
  ring

end EllipsoidFitting.CriticalCLT.GaussianPath
