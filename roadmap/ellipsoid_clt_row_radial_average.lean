import roadmap.ellipsoid_clt_row_radial_bound

/-!
# Radial averaging for the local characteristic function

The error from regularizing the inverse projection energy is integrable
even on the exceptional set where the actual inverse could diverge.
-/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open TighterWindow RowVariation Spectral GaussianPath
variable {d : ℕ} {K : SectionCone (MatE d)} {u : ℝ}
namespace Radial

variable {E : Set (MatE d)}

lemma cost_int (hd : 0 < d) (hl : (d:ℝ) ≤ K.dimension)
    (hu : K.dimension ≤ (d:ℝ)^2) (hE : MeasurableSet E)
    (hp : (stdGaussian (MatE d)).real Eᶜ ≤ 1/(d:ℝ)^12) :
    Integrable (cost K E) (stdGaussian (MatE d)) ∧
    (∫ g, cost K E g ∂stdGaussian (MatE d)) ≤ 37/K.dimension := by
  let μ := stdGaussian (MatE d)
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hδ : 0 < K.dimension := by linarith
  obtain ⟨hi,hb⟩ := noise_sq hd
  have he : Integrable (Eᶜ.indicator (fun _ => 5*(d:ℝ)^4)) μ :=
    (integrable_const _).indicator hE.compl
  have hx := hi.const_mul (4/(K.dimension*(d:ℝ)^2))
  refine ⟨((integrable_const _).add hx).add he,?_⟩
  unfold cost
  have hy : Integrable (fun g => 12/K.dimension + (4/(K.dimension*(d:ℝ)^2))*noise g^2) μ :=
    (integrable_const _).add hx
  rw [integral_add hy he,integral_add (integrable_const _) hx,
    integral_const_mul,integral_const,probReal_univ,one_smul,integral_indicator hE.compl,
    setIntegral_const,smul_eq_mul]
  have hn : (4/(K.dimension*(d:ℝ)^2))*(∫ g, noise g ^ 2 ∂stdGaussian (MatE d))
      ≤ 20/K.dimension :=
    (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp;ring)
  have ht : (stdGaussian (MatE d)).real Eᶜ * (5*(d:ℝ)^4) ≤ 5/K.dimension := by
    apply (mul_le_mul_of_nonneg_right hp (by positivity)).trans
    field_simp
    have h := pow_le_pow_right₀ hD (show 2 ≤ 8 by decide)
    linarith
  exact (add_le_add (add_le_add le_rfl hn) ht).trans_eq (by ring)

lemma value_meas (hd : 0 < d) (K : SectionCone (MatE d)) (u : ℝ) :
    Measurable (value K u) := by
  have he := K.continuous_energy
  unfold value
  simp_rw [deviation hd]
  unfold wave noise
  fun_prop

lemma main_int (K : SectionCone (MatE d)) (u : ℝ) :
    Integrable (main K u) (stdGaussian (MatE d)) := by
  have he := K.continuous_energy
  have hw : Integrable (fun g => wave u (K.energy g)) (stdGaussian (MatE d)) :=
    Integrable.of_bound (by unfold wave;fun_prop) 1 (.of_forall fun _ => (wave_norm _ _).le)
  exact hw.const_mul _

lemma total (hd : 0 < d) (hs : ∀ x ∈ K, (toMat x).PosSemidef)
    (hl : (d:ℝ) ≤ K.dimension) (ht : |u| ≤ 1) (hE : MeasurableSet E)
    (hp : (stdGaussian (MatE d)).real Eᶜ ≤ 1/(d:ℝ)^12) (hw : E ⊆ lengthWindow K) :
    IntegrableOn (value K u) E (stdGaussian (MatE d)) ∧
    ‖(∫ g in E, value K u g ∂stdGaussian (MatE d)) -
      2*Complex.I*(u:ℂ)*K.characteristic u‖ ≤ 37/K.dimension := by
  have hu := dim_upper hd hs
  obtain ⟨hi,hb⟩ := cost_int hd hl hu hE hp
  have h1 := left_int hd K u
  have h2 := right_int K u
  have h3 := main_int K u
  have h4 := ((value_meas hd K u).indicator hE).aestronglyMeasurable
    (μ:=stdGaussian (MatE d))
  have he : Integrable (error K u E) (stdGaussian (MatE d)) :=
    hi.mono' ((h4.sub h1.aestronglyMeasurable).add
      (h2.aestronglyMeasurable.sub h3.aestronglyMeasurable))
      (.of_forall (cost_bound hd hl hu hw ht))
  have hv : Integrable (E.indicator (value K u)) (stdGaussian (MatE d)) := by
    have hj := (he.sub (h2.sub h3)).add h1
    have hj' : (error K u E - (right K u - main K u) + left K u) = E.indicator (value K u) := by
      funext g;simp [error]
    rwa [hj'] at hj
  refine ⟨(integrable_indicator_iff hE).mp hv,?_⟩
  have hx := norm_integral_le_of_norm_le hi (.of_forall (cost_bound hd hl hu hw ht))
  unfold error at hx
  have hy : Integrable (fun g => E.indicator (value K u) g - left K u g) (stdGaussian (MatE d)) := hv.sub h1
  have hz : Integrable (fun g => right K u g - main K u g) (stdGaussian (MatE d)) := h2.sub h3
  rw [integral_add hy hz,integral_sub hv h1,integral_sub h2 h3,
    stein_sym hd hs u,sub_add_sub_cancel,integral_indicator hE] at hx
  unfold main at hx
  rw [integral_const_mul] at hx
  exact hx.trans hb

end Radial

theorem radialAverage (hd : 0 < d) (hl : 10 ≤ log d) (hs : ∀ x ∈ K, (toMat x).PosSemidef)
    (hδ : (d:ℝ) ≤ K.dimension) (hu : |u| ≤ d) : RadialAverage K u := by
  have ht : |u/d| ≤ 1 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (d:ℝ)),div_le_one (by positivity)]
    exact hu
  intro E hE hp hw
  obtain ⟨hi,hb⟩ := Radial.total hd hs hδ ht hE hp hw
  refine ⟨hi,?_⟩
  rw [Complex.ofReal_div,Complex.ofReal_natCast,← mul_div_assoc] at hb
  exact hb.trans (div_le_div_of_nonneg_right
    (by linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hl 10])
    ((Nat.cast_nonneg _).trans hδ))

end EllipsoidFitting.CriticalCLT.PilotWidth
