import roadmap.ellipsoid_clt_support_probe

/-!
# Corrected Gaussian support of the translated section

A fixed translation has zero mean against a centered invariant ensemble.
The polar atom is charged using the sixth moment of the raw probe.
-/
noncomputable section
open Real Finset MeasureTheory Matrix Filter ProbabilityTheory
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Spectral
open SupportAlignment TighterWindow BlockSampling
variable {d m : ℕ}

open scoped Matrix.Norms.L2Operator in
private theorem orbit_lower {F : Mat d → ℝ} (hc : Continuous F)
    (hv : ConvexOn ℝ Set.univ F) (h0 : F 0 = 0)
    {A : Mat d} (hA : A.IsHermitian) (ht : A.trace = 0) : 0 ≤ orbit F A := by
  let B := 1 + ∑ i, |hA.eigenvalues i|
  have hb : 0 < B := by unfold B; positivity
  have hu (i) : |hA.eigenvalues i| ≤ B :=
    (single_le_sum (f:=fun j => |hA.eigenvalues j|) (fun j _ => abs_nonneg _) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have he : 2*B*0*d ≤ frobInner A A := by rw [← norm_sq_ofMat,mul_zero,zero_mul]; positivity
  have h := bounded_orbit F hc hv isHermitian_zero hA (trace_zero _ _) ht hb hu he (by simp)
  simpa [orbit,conjugate,h0] using h

private def shiftTest (x : MatE d) (A : Mat d) := -⟪ofMat A,x⟫

private theorem shift_mean (x : MatE d) (hx : ‖x‖ = 1) {q p : ℝ}
    (hd : 2 ≤ d) (hq : |q| ≤ 1) (hp : |p| ≤ 1) :
    Integrable (fun g => shiftTest x (correctedGOE q p g)) (stdGaussian (MatE d)) ∧
    0 ≤ ∫ g, shiftTest x (correctedGOE q p g) ∂stdGaussian (MatE d) := by
  have hf : Continuous (shiftTest x) := by unfold shiftTest ofMat; fun_prop
  have hv : ConvexOn ℝ Set.univ (shiftTest x) := by
    refine ⟨convex_univ,fun A _ B _ a b _ _ _ => ?_⟩
    change -⟪a • ofMat A + b • ofMat B,x⟫ ≤ a * -⟪ofMat A,x⟫ + b * -⟪ofMat B,x⟫
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    exact le_of_eq (by ring)
  have hi : Integrable (fun g => shiftTest x (correctedGOE q p g)) (stdGaussian (MatE d)) := by
    apply (corrected_int hd hq hp).mono' (hf.measurable.comp (corrected_meas d q p)).aestronglyMeasurable
    refine ae_of_all _ fun g => ?_
    change ‖-⟪ofMat (correctedGOE q p g),x⟫‖ ≤ _
    rw [norm_neg]
    exact (norm_inner_le_norm _ _).trans (by rw [hx,mul_one])
  refine ⟨hi,?_⟩
  have h := (corrected_invariant d q p).orbit_mean (corrected_meas d q p) hf hi
  unfold correctedGOE
  rw [← h.2]
  exact integral_nonneg (fun g => orbit_lower hf hv (by change -⟪(0:MatE d),x⟫ = 0; simp)
    (corrected_sym q p g) (trace_centerSpectrum (by omega) _))

private theorem translated_point {v : Fin m → Fin d → ℝ} (hd : 0 < d)
    (href : ‖ofMat (reference v)‖ = 1)
    (hT : ∀ u ∈ directions v, ‖u‖ ≤ 1)
    (K : SectionCone (MatE d)) (hk : K = prefixCone v (pilotCount d m))
    (A : Mat d) (g : MatE d) {t : ℝ} (ht : 0 < t) :
    ⟪ofMat A,unitProj K g⟫ + shiftTest (ofMat (reference v)) (centerSpectrum A) ≤
      support (directions v) A + cost A +
        {x | K.energy x = 0}.indicator (fun _ => t) g + ‖ofMat (centerSpectrum A)‖^2 / t := by
  have h2 := div_nonneg (sq_nonneg ‖ofMat (centerSpectrum A)‖) ht.le
  by_cases he : K.energy g = 0
  · rw [unitProj_zero K g he,inner_zero_right,zero_add,
      Set.indicator_of_mem (show g ∈ {x | K.energy x = 0} from he)]
    have hh := abs_real_inner_le_norm (ofMat (centerSpectrum A)) (ofMat (reference v))
    rw [href,mul_one] at hh
    have hh' : ‖ofMat (centerSpectrum A)‖ ≤ t + ‖ofMat (centerSpectrum A)‖^2 / t := by
      rw [← sub_le_iff_le_add',le_div_iff₀ ht]
      nlinarith [sq_nonneg (‖ofMat (centerSpectrum A)‖ - t)]
    unfold shiftTest
    have hcost : 0 ≤ cost A := by unfold cost; positivity
    linarith only [hh',hcost,(support_bounds hT (zero_directions v) A).1,neg_le_abs
      ⟪ofMat (centerSpectrum A),ofMat (reference v)⟫,hh]
  · rw [Set.indicator_of_notMem (show g ∉ {x | K.energy x = 0} from he),add_zero]
    have hm : unitProj K g - ofMat (reference v) ∈ directions v := by
      have hh := unitProj_mem K g
      rw [hk,mem_prefixCone] at hh
      exact Or.inr ⟨toMat (unitProj K g),by rw [hk]; exact hh, by rw [ofMat_toMat,unitProj_norm _ _ he],
        by rw [ofMat_toMat]⟩
    have hh := le_supOnE hT (ofMat A) hm
    rw [inner_sub_right] at hh
    have hc := real_inner_le_norm (ofMat A-ofMat (centerSpectrum A)) (ofMat (reference v))
    rw [inner_sub_left,href,mul_one] at hc
    unfold shiftTest support
    linarith only [h2,hh,hc,cost_norm hd A]

abbrev pilot (v : Fin m → Fin d → ℝ) := prefixCone v (pilotCount d m)

theorem pilot_dim (v : Fin m → Fin d → ℝ) :
    (pilot v).dimension = pilotDimension v :=
  prefixCone_dimension v (pilotCount d m)

theorem pilot_sym (v : Fin m → Fin d → ℝ) : ∀ u ∈ pilot v, (toMat u).IsSymm := by
  intro u hu
  rw [pilot,mem_prefixCone] at hu
  have hh := hu.1.1
  rwa [IsHermitian,conjTranspose_eq_transpose_of_trivial] at hh

private lemma translate_integral {v : Fin m → Fin d → ℝ}
    (hT : ∀ u ∈ directions v, ‖u‖ ≤ 1) (hv : 0 < pilotDimension v) {q p : ℝ}
    (hd : 2 ≤ d) (hq : |q| ≤ 1) (hp : |p| ≤ 1) {t : ℝ} (ht : 0 < t) :
    (∫ g, ⟪ofMat (polyGOE q p g),unitProj (pilot v) g⟫ ∂stdGaussian (MatE d)) ≤
      (∫ g, support (directions v) (polyGOE q p g) ∂stdGaussian (MatE d)) + 140 +
        (pilot v).zeroMass * t + 3200*(d:ℝ)^7/t := by
  have hd' : 0 < d := by omega
  have href : ‖ofMat (reference v)‖ = 1 := by
    rw [← sqrt_sq (norm_nonneg _),norm_sq_ofMat,(reference_cap hv).unit,sqrt_one]
  have hi := pair_int (pilot v) hd hq hp
  obtain ⟨hj,hj'⟩ := shift_mean (ofMat (reference v)) href hd hq hp
  obtain ⟨hc,hc'⟩ := cost_poly hd' hq hp
  obtain ⟨hm,hm'⟩ := corrected_moment hd hq hp
  have hb : Integrable (fun g => support (directions v) (polyGOE q p g)) (stdGaussian (MatE d)) := by
    refine (poly_int hd hq hp).mono'
      (((support_continuous hT (zero_directions v)).measurable.comp (poly_meas q p)).aestronglyMeasurable)
        (ae_of_all _ fun g => ?_)
    have h := support_bounds hT (zero_directions v) (polyGOE q p g)
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  let E := {g | (pilot v).energy g = 0}
  have he : MeasurableSet E := measurableSet_eq_fun (pilot v).continuous_energy.measurable measurable_const
  have ht' : Integrable (E.indicator (fun _ => t)) (stdGaussian (MatE d)) :=
    (integrable_const t).indicator he
  have hh := integral_mono (hi.fun_add hj) (((hb.fun_add hc).fun_add ht').fun_add (hm.div_const t))
    (fun g => translated_point hd' href hT (pilot v) rfl (polyGOE q p g) g ht)
  rw [integral_add hi hj,integral_add ((hb.fun_add hc).fun_add ht') (hm.div_const t),
    integral_add (hb.fun_add hc) ht',integral_add hb hc,integral_indicator he,
    setIntegral_const,smul_eq_mul,integral_div] at hh
  exact (le_add_of_nonneg_right hj').trans (hh.trans (add_le_add
    (add_le_add (add_le_add le_rfl hc') le_rfl) (div_le_div_of_nonneg_right hm' ht.le)))

private lemma polar_bound (K : SectionCone (MatE d)) (hd : 2 ≤ d) (hp : 1 ≤ log d)
    (hk : 128 * log d ≤ K.dimension) : K.zeroMass * (d:ℝ)^8 ≤ 2 := by
  have hd' : 0 < (d:ℝ) := by positivity
  have hh : 8*log d ≤ 2*(K.dimension-5/2)/Real.pi^2 := by
    rw [le_div_iff₀ (by positivity)]
    have hpi : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_pos,Real.pi_lt_four]
    linarith [mul_le_mul_of_nonneg_left hpi (by linarith : 0 ≤ log d)]
  apply (mul_le_mul_of_nonneg_right K.zeroMass_bound (by positivity : 0 ≤ (d:ℝ)^8)).trans
  rw [mul_assoc,← Real.exp_log (pow_pos hd' 8),← Real.exp_add,Real.log_pow]
  push_cast
  apply mul_le_of_le_one_right (by norm_num)
  exact Real.exp_le_one_iff.mpr (by linarith)

theorem corrected_lower {v : Fin m → Fin d → ℝ} (hT : ∀ u ∈ directions v, ‖u‖ ≤ 1)
    (hd : 2 ≤ d) (hl : 1 ≤ log d) (hv : 128*log d ≤ pilotDimension v)
    {q p a : ℝ} (hq : |q| ≤ 1) (hp : |p| ≤ 1) (h : MixedBound (pilot v) a) :
    √(pilotDimension v) * (1-a*(|q|+|p|)) - 3344 ≤
      ∫ g, support (directions v) (polyGOE q p g) ∂stdGaussian (MatE d) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h0 : 0 < pilotDimension v := by linarith
  have he := translate_integral hT h0 hd hq hp (by positivity : 0 < (d:ℝ)^8)
  have hh := poly_pair_mean (pilot v) (pilot_sym v) (q:=q) (p:=p) hd h
  rw [pilot_dim] at hh
  have ht := polar_bound (pilot v) hd hl (by rwa [pilot_dim])
  have hs : 3200*(d:ℝ)^7/(d:ℝ)^8 ≤ 3200 := by field_simp; linarith
  linarith only [he,hh,ht,hs]

end EllipsoidFitting.CriticalCLT.Spectral
