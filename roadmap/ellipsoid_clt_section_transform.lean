import roadmap.ellipsoid_clt_cone_loss
import roadmap.ellipsoid_clt_gaussian_fiber
import roadmap.ellipsoid_clt_gaussian_ray

/-!
# Laplace transform of a random hyperplane section

A translated Gaussian splits into an independent probe and a scalar normal
in the direction of its projection. Integrating the scalar excess gives a
one-step recursion, including the mass of the zero projection.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.SectionCone
open GaussianPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (K : SectionCone E)

private abbrev timeLaw := (volume : Measure ℝ).restrict (Ioi 0)

private theorem spin_time :
    MeasurePreserving (fun p : (E × E) × ℝ => (raySpin p.2 p.1, p.2))
      ((pairLaw E).prod timeLaw) ((pairLaw E).prod timeLaw) := by
  let f := fun p : (E × E) × ℝ => (raySpin p.2 p.1, p.2)
  have hf : Measurable f := by unfold f raySpin rayScale; fun_prop
  refine ⟨hf, ?_⟩
  ext S hs
  rw [Measure.map_apply hf hs, Measure.prod_apply_symm (hs.preimage hf),
    Measure.prod_apply_symm hs]
  apply lintegral_congr
  intro t
  exact (raySpin_preserving t).measure_preimage
    (hs.preimage (measurable_prodMk_right (y := t))).nullMeasurableSet

private theorem reorder :
    MeasurePreserving (fun p : E × ℝ × E => (raySpin p.2.1 (p.1,p.2.2), p.2.1))
      ((stdGaussian E).prod (timeLaw.prod (stdGaussian E))) ((pairLaw E).prod timeLaw) := by
  have he := measurePreserving_prodAssoc (stdGaussian E) (stdGaussian E) timeLaw
  exact spin_time.comp ((he.symm _).comp
    ((MeasurePreserving.id (stdGaussian E)).prod Measure.measurePreserving_swap))

private theorem rotate_integral {f : (E × E) × ℝ → ℝ}
    (hf : Integrable f ((pairLaw E).prod timeLaw)) :
    (∫ p, ∫ t in Ioi (0:ℝ), f (p,t) ∂volume ∂pairLaw E) =
      ∫ x, ∫ t in Ioi (0:ℝ), ∫ y, f (raySpin t (x,y),t) ∂stdGaussian E ∂volume ∂stdGaussian E := by
  let T := fun p : E × ℝ × E => (raySpin p.2.1 (p.1,p.2.2), p.2.1)
  have hp := reorder (E := E)
  have hi := hp.integrable_comp_of_integrable hf
  have he : (∫ p, f (T p) ∂(stdGaussian E).prod (timeLaw.prod (stdGaussian E))) =
      ∫ p, f p ∂(pairLaw E).prod timeLaw := by
    rw [← integral_map hp.measurable.aemeasurable
      (by rw [hp.map_eq]; exact hf.aestronglyMeasurable), hp.map_eq]
  change Integrable (fun p => f (T p)) _ at hi
  rw [← integral_prod _ hf, ← he, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with x hx
  exact integral_prod _ hx

theorem laplace_fiber (c t : ℝ) (x : E) :
    (∫ y, K.ray c (raySpin t (x,y)).1 (raySpin t (x,y)).2 t ∂stdGaussian E) =
      Real.exp (-c*((1+t^2)*K.energy x)) * Real.sqrt (K.energy x) *
        (∫ z, max (z - t*Real.sqrt (K.energy x)) 0 ∂gaussianReal 0 1) := by
  have hr := (rayScale_pos t).le
  have hi (y : E) :
      K.ray c (raySpin t (x,y)).1 (raySpin t (x,y)).2 t =
      Real.exp (-c*((1+t^2)*K.energy x)) * max (⟪K.proj x,y⟫ - t*‖K.proj x‖^2) 0 := by
    obtain ⟨h1,h2⟩ := raySpin_eq t x y
    rw [ray, h1, energy_smul _ _ hr, rayScale_sq, proj_smul _ _ hr, real_inner_smul_right,
      ← real_inner_smul_left, h2, inner_sub_left, real_inner_smul_left, inner_proj, real_inner_comm y]
  have hs : Real.sqrt (K.energy x) = ‖K.proj x‖ := by
    rw [energy_eq, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hi]
  rw [integral_const_mul, projected_max, hs, mul_assoc]

private theorem fiber_average {s c : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hc : c = (s⁻¹^2-1)/2) (x : E) :
    4*c * (∫ t in Ioi (0:ℝ), ∫ y,
      K.ray c (raySpin t (x,y)).1 (raySpin t (x,y)).2 t ∂stdGaussian E) =
    (s⁻¹-1) * (Real.exp (-c*K.energy x) - {x | K.energy x = 0}.indicator 1 x) := by
  simp_rw [laplace_fiber]
  rcases (K.energy_nonneg x).eq_or_lt with hx|hx
  · simp [← hx]
  · rw [indicator_of_notMem (show x ∉ {x | K.energy x = 0} from hx.ne'), sub_zero]
    exact gaussian_ray_integral hx hs hs' hc

def laplace (c : ℝ) := ∫ x, Real.exp (-c * K.energy x) ∂stdGaussian E

theorem exp_integrable {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x => Real.exp (-c * K.energy x)) (stdGaussian E) := by
  refine Integrable.of_bound (by have := K.continuous_energy; fun_prop) 1 ?_
  exact .of_forall fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                               exact Real.exp_le_one_iff.mpr
                                 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (K.energy_nonneg _))

private def cost (c : ℝ) (p : E × E) := ∫ t in Ioi (0:ℝ), K.ray c p.1 p.2 t

omit [MeasurableSpace E] [BorelSpace E] in
private theorem cost_nonneg (c : ℝ) (p : E × E) : 0 ≤ K.cost c p :=
  integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (le_max_right _ _)

private theorem joint {c : ℝ} (hc : 0 < c) :
    Integrable (fun p : (E × E) × ℝ => K.ray c p.1.1 p.1.2 p.2) ((pairLaw E).prod timeLaw) := by
  have hp := K.continuous_proj
  have he := K.continuous_energy
  have hm : Measurable (fun p : (E × E) × ℝ => K.ray c p.1.1 p.1.2 p.2) := by
    unfold ray; fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨.of_forall fun p => K.ray_integrable c p.1 p.2, ?_⟩
  have hn (p : E × E) (t : ℝ) : ‖K.ray c p.1 p.2 t‖ = K.ray c p.1 p.2 t :=
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))
  simp_rw [hn]
  refine Integrable.of_bound (hm.stronglyMeasurable.integral_prod_right'
    (ν := timeLaw)).aestronglyMeasurable (1 / (2*c)) ?_
  refine .of_forall fun p => ?_
  change ‖K.cost c p‖ ≤ _
  rw [Real.norm_of_nonneg (K.cost_nonneg c p), le_div_iff₀ (by positivity)]
  have h := K.loss_integral c p.1 p.2
  change _ = 2*c*(K.cost c p + K.cost c (p.1,-p.2)) at h
  have h1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hc.le) ((K.cut p.2).energy_nonneg p.1))
  linarith only [h, h1, Real.exp_pos (-c * K.energy p.1),
    mul_nonneg hc.le (K.cost_nonneg c (p.1,-p.2))]

private theorem cost_average {s c : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hc : c = (s⁻¹^2-1)/2) (hp : 0 < c) :
    4*c * (∫ p, K.cost c p ∂pairLaw E) =
      (s⁻¹-1) * (K.laplace c - (stdGaussian E).real {x | K.energy x = 0}) := by
  have hm : MeasurableSet {x | K.energy x = 0} :=
    measurableSet_eq_fun K.continuous_energy.measurable measurable_const
  have hu : Integrable ({x | K.energy x = 0}.indicator (1 : E → ℝ)) (stdGaussian E) := (integrable_const (μ := stdGaussian E) (1:ℝ)).indicator hm
  unfold cost laplace
  rw [rotate_integral (K.joint hp), ← integral_const_mul, ← integral_indicator_one hm]
  simp_rw [K.fiber_average hs hs' hc]
  rw [integral_const_mul, integral_sub (K.exp_integrable hp.le) hu]

private theorem mean_loss {c : ℝ} (hc : 0 < c) :
    (∫ a, (K.cut a).laplace c ∂stdGaussian E) - K.laplace c =
      4*c * ∫ p, K.cost c p ∂pairLaw E := by
  let μ := stdGaussian E
  let H := fun p : E × E => (p.1,-p.2)
  have hm : MeasurePreserving H (pairLaw E) (pairLaw E) := by
    have hn : MeasurePreserving (fun a : E => -a) μ μ :=
      ⟨measurable_neg, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
    exact (MeasurePreserving.id μ).prod hn
  have hi : Integrable (K.cost c) (pairLaw E) := (K.joint hc).integral_prod_left
  have hi' := hm.integrable_comp_of_integrable hi
  have h0 : (∫ p, (K.cost c ∘ H) p ∂pairLaw E) = ∫ p, K.cost c p ∂pairLaw E := by
    simp only [Function.comp_apply]
    rw [← integral_map hm.measurable.aemeasurable
      (by rw [hm.map_eq]; exact hi.aestronglyMeasurable), hm.map_eq]
  let L := fun p : E × E =>
    Real.exp (-c * (K.cut p.2).energy p.1) - Real.exp (-c * K.energy p.1)
  have he : L = fun p => 2*c*(K.cost c p + (K.cost c ∘ H) p) := by
    funext p
    exact K.loss_integral c p.1 p.2
  have hL : Integrable L (pairLaw E) := by
    rw [he]
    exact (hi.add hi').const_mul _
  have hA : (∫ p, L p ∂pairLaw E) = 4*c * ∫ p, K.cost c p ∂pairLaw E := by
    rw [he, integral_const_mul, integral_add hi hi', h0]
    ring
  rw [← hA, integral_prod_symm _ hL]
  have he' (a : E) : (∫ x, L (x,a) ∂μ) = (K.cut a).laplace c - K.laplace c :=
    integral_sub ((K.cut a).exp_integrable hc.le) (K.exp_integrable hc.le)
  have hr : Integrable (fun a => (K.cut a).laplace c - K.laplace c) μ :=
    hL.integral_prod_right.congr (.of_forall he')
  have hl : Integrable (fun a => (K.cut a).laplace c) μ := by
    exact (hr.add (integrable_const (K.laplace c))).congr (.of_forall fun a => sub_add_cancel _ _)
  unfold μ at he'
  simp_rw [he']
  rw [integral_sub hl (integrable_const _), integral_const, probReal_univ, one_smul]

/-- Averaging one Gaussian cut shifts the positive degrees of the energy
transform down by one, preserving its value at one. -/
theorem laplace_step {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    let c := (s⁻¹^2-1)/2
    K.laplace c = (1-s) * (stdGaussian E).real {x | K.energy x = 0} +
      s * ∫ a, (K.cut a).laplace c ∂stdGaussian E := by
  rcases hs'.eq_or_lt with he|he
  · subst s
    simp [laplace]
  · let c := (s⁻¹^2-1)/2
    have hinv : 1 < s⁻¹ := one_lt_inv₀ hs |>.2 he
    have hc : 0 < c := by unfold c; nlinarith
    have h := (K.mean_loss hc).trans (K.cost_average hs hs' rfl hc)
    change K.laplace c = _
    have h' := congrArg (s * ·) h
    rw [← mul_assoc s (s⁻¹-1), mul_sub s s⁻¹ 1, mul_inv_cancel₀ hs.ne'] at h'
    dsimp only [c] at h' ⊢
    linarith

end EllipsoidFitting.CriticalCLT.SectionCone
