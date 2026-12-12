import roadmap.ellipsoid_clt_section_transform
import roadmap.ellipsoid_clt_row_gaussian
import roadmap.ellipsoid_clt_initial_uncap
import Mathlib.Probability.Moments.ComplexMGF

/-!
# Gaussian reference row in the pilot recursion

The real Laplace recursion for a random cut extends to the imaginary axis
by analytic continuation and bounded convergence. This gives the exact
Gaussian multiplier for every cone, including the atom at projection zero.
We specialize to the capped prefix cone and isolate the remaining comparison
between the rank-one row and the Gaussian reference row.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT

/-! ## Continuation of nonnegative energy transforms -/

namespace SectionCone

section Transform

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

private theorem left_analytic (hm : Measurable X) (hn : ∀ x, 0 ≤ X x) :
    AnalyticOnNhd ℂ (complexMGF X μ) {z | z.re < 0} := by
  have hE : Iio (0 : ℝ) ⊆ integrableExpSet X μ := by
    intro r hr
    exact (integrable_const (μ := μ) (1:ℝ)).mono' (by fun_prop)
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hr) (hn _)))
  exact fun z hz => analyticOnNhd_complexMGF z (mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (Iio_mem_nhds hz) hE))

private theorem mgf_boundary (hm : Measurable X) (hn : ∀ x, 0 ≤ X x)
    {z : ℂ} (hz : z.re = 0) :
    Tendsto (fun r : ℝ => complexMGF X μ (z-r)) (𝓝[>] 0) (𝓝 (complexMGF X μ z)) := by
  have hl : Tendsto (fun r : ℝ => z-r) (𝓝[>] 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).sub
      (Complex.continuous_ofReal.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun _ => by fun_prop) ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine .of_forall fun x => ?_
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.sub_re, hz, Complex.ofReal_re, zero_sub]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (le_of_lt hr)) (hn _))
  · exact .of_forall fun _ => (hl.mul tendsto_const_nhds).cexp

end Transform

/-- Reciprocal of the characteristic transform of one chi-square degree. -/
def gaussianFactor (z : ℂ) := Complex.exp (Complex.log (1-2*z) / 2)

private theorem factor_analytic {z : ℂ} (hz : z.re ≤ 0) :
    AnalyticAt ℂ gaussianFactor z := by
  have h : (1 - 2*z) ∈ Complex.slitPlane := by
    simp only [Complex.mem_slitPlane_iff, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    exact Or.inl (by linarith)
  exact (((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).clog h).div
    analyticAt_const (by norm_num)).cexp

private theorem left_extension {A B : ℂ → ℂ}
    (hA : AnalyticOnNhd ℂ A {z | z.re < 0})
    (hB : AnalyticOnNhd ℂ B {z | z.re < 0})
    (h : ∀ r : ℝ, r < 0 → A r = B r) : EqOn A B {z | z.re < 0} := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hA hB
    (convex_halfSpace_re_lt 0).isPreconnected (z₀ := ((-1 : ℝ) : ℂ)) (by simp) ?_
  have hreal : ∃ᶠ (x : ℝ) in 𝓝[≠] (-1:ℝ), A x = B x := by
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (-1:ℝ) < 0))]
      with x hx using h x hx
  rw [frequently_iff_seq_forall] at hreal ⊢
  obtain ⟨xs, hx, he⟩ := hreal
  refine ⟨fun n => xs n, ?_, he⟩
  rw [tendsto_nhdsWithin_iff] at hx ⊢
  refine ⟨tendsto_ofReal_iff.mpr hx.1, hx.2.mono fun n hn => ?_⟩
  exact fun hh => hn (Complex.ofReal_injective hh)

/-! ## Joint law of a fresh Gaussian equation and the probe -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (K : SectionCone E)

def cutEnergy (p : E × E) : ℝ := (K.cut p.1).energy p.2

theorem measurable_cutEnergy : Measurable K.cutEnergy := by
  suffices UpperSemicontinuous K.cutEnergy from this.measurable
  have he : K.cutEnergy = fun p : E × E => ⨅ t : ℝ, K.energy (p.2+t • p.1) :=
    funext fun p => K.energy_cut p.2 p.1
  rw [he]
  refine upperSemicontinuous_ciInf (f := fun t (p : E × E) => K.energy (p.2+t • p.1))
    (fun p => ?_) (fun t => (K.continuous_energy.comp
      (continuous_snd.add (continuous_const.smul continuous_fst))).upperSemicontinuous)
  refine ⟨0,?_⟩
  rintro _ ⟨_,rfl⟩
  exact K.energy_nonneg _

omit [MeasurableSpace E] [BorelSpace E] in
theorem cutEnergy_nonneg (p : E × E) : 0 ≤ K.cutEnergy p := (K.cut p.1).energy_nonneg _

/-- The polar solid angle, including all of the mass for the zero cone. -/
def zeroMass : ℝ := (stdGaussian E).real {g | K.energy g = 0}

private abbrev jointLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  (stdGaussian E).prod (stdGaussian E)

private theorem cut_laplace (r : ℝ) (hr : r < 0) :
    mgf K.cutEnergy (jointLaw E) r =
      ∫ a, (K.cut a).laplace (-r) ∂stdGaussian E := by
  have hm := K.measurable_cutEnergy
  have hi : Integrable (fun p => Real.exp (r * K.cutEnergy p)) (jointLaw E) := by
    refine Integrable.of_bound (by fun_prop) 1 (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hr.le (K.cutEnergy_nonneg _))
  rw [mgf, integral_prod _ hi]
  simp only [laplace, cutEnergy, neg_neg]

private theorem cut_real (r : ℝ) (hr : r < 0) :
    complexMGF K.cutEnergy (jointLaw E) r =
      gaussianFactor r * complexMGF K.energy (stdGaussian E) r +
        (1 - gaussianFactor r) * K.zeroMass := by
  let t := -Real.log (1-2*r) / 2
  have hpos : 0 < 1-2*r := by linarith
  have ht : t ≤ 0 := by
    have h := Real.log_nonneg (show 1 ≤ 1-2*r by linarith)
    unfold t; linarith
  have hscale : ((Real.exp t)⁻¹^2-1)/2 = -r := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul, show (↑(2:ℕ) : ℝ) * -t = Real.log (1-2*r) by
      unfold t; push_cast; ring, Real.exp_log hpos]
    ring
  have h := K.laplace_step (Real.exp_pos t) (Real.exp_le_one_iff.mpr ht)
  dsimp only at h
  rw [hscale] at h
  have hf : gaussianFactor r = ↑((Real.exp t)⁻¹) := by
    rw [gaussianFactor, ← Real.exp_neg, Complex.ofReal_exp]
    congr 1
    simp only [t, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_log hpos.le]
    push_cast
    ring
  rw [complexMGF_ofReal, complexMGF_ofReal, K.cut_laplace r hr, hf]
  have he : mgf K.energy (stdGaussian E) r = K.laplace (-r) := by
    simp only [mgf, laplace, neg_neg]
  rw [he, h, zeroMass]
  push_cast
  have hh : (↑(Real.exp t) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  field_simp
  ring

private theorem cut_left :
    EqOn (complexMGF K.cutEnergy (jointLaw E))
      (fun z => gaussianFactor z * complexMGF K.energy (stdGaussian E) z +
        (1-gaussianFactor z) * K.zeroMass) {z | z.re < 0} := by
  refine left_extension (left_analytic K.measurable_cutEnergy K.cutEnergy_nonneg)
    (fun z hz => ?_) K.cut_real
  have hf := factor_analytic (le_of_lt hz)
  have hm := left_analytic (μ := stdGaussian E) K.continuous_energy.measurable
    K.energy_nonneg z hz
  exact (hf.mul hm).add ((analyticAt_const.sub hf).mul analyticAt_const)

theorem cut_imaginary {z : ℂ} (hz : z.re = 0) :
    complexMGF K.cutEnergy (jointLaw E) z =
      gaussianFactor z * complexMGF K.energy (stdGaussian E) z +
        (1-gaussianFactor z) * K.zeroMass := by
  have hl : Tendsto (fun r : ℝ => z-r) (𝓝[>] 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).sub
      (Complex.continuous_ofReal.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  have hf := (factor_analytic hz.le).continuousAt.tendsto.comp hl
  have hm := mgf_boundary (μ := stdGaussian E) K.continuous_energy.measurable K.energy_nonneg hz
  have hc := mgf_boundary (μ := jointLaw E) K.measurable_cutEnergy K.cutEnergy_nonneg hz
  refine tendsto_nhds_unique hc (((hf.mul hm).add
    ((tendsto_const_nhds.sub hf).mul tendsto_const_nhds)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (K.cut_left (show (z-r).re < 0 by simpa [hz] using (show 0 < r from hr))).symm

/-- Probe characteristic function for the squared projection energy. -/
def characteristic (t : ℝ) := ∫ g, Complex.exp (↑(t*K.energy g) * Complex.I) ∂stdGaussian E

omit [BorelSpace E] in
theorem characteristic_norm (t : ℝ) : ‖K.characteristic t‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Complex.norm_exp_ofReal_mul_I, integral_const, probReal_univ, one_smul, le_refl]

private theorem imaginary_integrable (t : ℝ) :
    Integrable (fun p => Complex.exp (↑(t*K.cutEnergy p) * Complex.I)) (jointLaw E) := by
  have hm := K.measurable_cutEnergy
  exact Integrable.of_bound (by fun_prop) 1
    (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

theorem characteristic_integrable (t : ℝ) :
    Integrable (fun a => (K.cut a).characteristic t) (stdGaussian E) :=
  (K.imaginary_integrable t).integral_prod_left

/-- Averaging a single Gaussian cut gives the characteristic multiplier
with the polar atom treated separately. The identity holds for arbitrary
closed convex cones, including cones with lineality.
Paper: Successive sections, Section 7, Gaussian recursion. -/
theorem characteristic_step (t : ℝ) :
    (∫ a, (K.cut a).characteristic t ∂stdGaussian E) =
      (1-2*(t:ℂ)*Complex.I)^(1/2:ℂ) * K.characteristic t +
      (1-(1-2*(t:ℂ)*Complex.I)^(1/2:ℂ)) * K.zeroMass := by
  have hz : ((t:ℂ)*Complex.I).re = 0 := by simp
  have he := K.cut_imaginary hz
  have hf : gaussianFactor (t*Complex.I) = (1-2*(t:ℂ)*Complex.I)^(1/2:ℂ) := by
    have hn : 1-2*(t:ℂ)*Complex.I ≠ 0 := by
      intro h
      simpa using congrArg Complex.re h
    rw [gaussianFactor, ← mul_assoc, Complex.cpow_def_of_ne_zero hn]
    congr 1
    ring
  have hw (x : ℝ) : (t:ℂ)*Complex.I*x = ↑(t*x)*Complex.I := by push_cast; ring
  simp_rw [complexMGF, hw, hf] at he
  rw [integral_prod _ (K.imaginary_integrable t)] at he
  exact he

end SectionCone

/-! ## The polar atom is exponentially small at large statistical dimension -/

open TighterWindow

variable {d m : ℕ}

namespace SectionCone

/-- Mean of the squared projection norm for the standard probe. -/
def dimension (K : SectionCone (MatE d)) := ∫ g, K.energy g ∂stdGaussian (MatE d)

/-- Even before averaging over the history, the polar term is negligible
when the statistical dimension grows faster than the logarithm.
Paper: Successive sections, Section 7, zero-degree term. -/
theorem zeroMass_bound (K : SectionCone (MatE d)) :
    K.zeroMass ≤ 2 * Real.exp (-(2 * (K.dimension - 5/2) / Real.pi^2)) := by
  let f := fun x => ‖K.proj x‖
  let m := ∫ g, f g ∂stdGaussian (MatE d)
  have hm : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
  have hl : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y =>
    (dist_norm_norm_le _ _).trans (K.proj_lipschitz.dist_le_mul x y)
  have hv : K.dimension - 5/2 ≤ m^2 := by
    unfold dimension
    simp_rw [K.energy_eq]
    exact sq_mean_ge_matE hl
  have hsmall : {x | K.energy x = 0} ⊆ {x | m ≤ |f x - m|} := by
    intro x hx
    have hx' : f x = 0 := by
      change K.energy x = 0 at hx
      rw [K.energy_eq] at hx
      exact sq_eq_zero_iff.mp hx
    simp [hx', abs_of_nonneg hm]
  have h := (measure_mono hsmall).trans (concentration_matE hl hm)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity), one_pow, mul_one]
  gcongr

end SectionCone

/-! ## The capped pilot prefixes -/

open private RowVariation.cone RowVariation.closed_cone RowVariation.convex_cone
  RowVariation.zero_mem RowVariation.smul_mem RowVariation.next_cone
  from roadmap.ellipsoid_clt_row_variation

/-- Capped prefix, expressed in the ambient Hilbert space of raw Gaussian
coordinates. Its defining matrices are symmetric. -/
def prefixCone (v : Fin m → Fin d → ℝ) (l : ℕ) : SectionCone (MatE d) where
  carrier := RowVariation.cone v l
  zero_mem := RowVariation.zero_mem v l
  closed := RowVariation.closed_cone v l
  convex := RowVariation.convex_cone v l
  smul_mem := fun _ hx _ hr => RowVariation.smul_mem hx hr

theorem mem_prefixCone (v : Fin m → Fin d → ℝ) (l : ℕ) (x : MatE d) :
    x ∈ prefixCone v l ↔ InSectionCone v l (toMat x) := Iff.rfl

theorem prefixCone_energy (v : Fin m → Fin d → ℝ) (l : ℕ) (z : RowNoise d) :
    (prefixCone v l).energy (initialProbe z) = prefixEnergy v l (canonicalGaussian z.2.2) := by
  have h (X : Mat d) (hX : X.PosSemidef) :
      ⟪initialProbe z,ofMat X⟫ = frobInner (canonicalGaussian z.2.2) X := by
    rw [inner_ofMat, ← frobInner_symPart _ (isHermitian_iff_isSymm.mp hX.isHermitian)]
    simp only [canonicalGaussian, symPart, one_div]
    rfl
  unfold SectionCone.energy RowVariation.energy prefixEnergy
  congr 1
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    change x ∈ prefixCone v l at hx
    rw [mem_prefixCone] at hx
    refine ⟨toMat x,hx,?_⟩
    rw [← h _ hx.1, ← norm_sq_ofMat, ofMat_toMat]
  · rintro ⟨X,hX,rfl⟩
    refine ⟨ofMat X, (mem_prefixCone _ _ _).mpr (by rwa [toMat_ofMat]), ?_⟩
    rw [h X hX.1, norm_sq_ofMat]

theorem prefixCone_characteristic (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ) :
    (prefixCone v l).characteristic (u/d) = energyChar u l v := by
  have h := initialProbe_preserving d
  have hc := (prefixCone v l).continuous_energy
  rw [SectionCone.characteristic, ← h.map_eq, integral_map h.measurable.aemeasurable
    (by fun_prop)]
  simp_rw [prefixCone_energy]
  rfl

theorem prefixCone_dimension (v : Fin m → Fin d → ℝ) (l : ℕ) :
    (prefixCone v l).dimension =
      ∫ z : RowNoise d, prefixEnergy v l (canonicalGaussian z.2.2) ∂rowNoiseLaw d := by
  have h := initialProbe_preserving d
  rw [SectionCone.dimension, ← h.map_eq, integral_map h.measurable.aemeasurable
    (prefixCone v l).continuous_energy.aestronglyMeasurable]
  simp_rw [prefixCone_energy]

theorem prefixCone_succ (hd : 0 < d) (v : Fin m → Fin d → ℝ) (i : Fin m) :
    prefixCone v (i.val+1) = (prefixCone v i.val).cut (ofMat (pilotRowDirection (v i))) :=
  SetLike.coe_injective (RowVariation.next_cone v i hd)

theorem prefixCone_update (v : Fin m → Fin d → ℝ) (i : Fin m) (g : Fin d → ℝ) :
    prefixCone (Function.update v i g) i.val = prefixCone v i.val := by
  apply SetLike.ext
  intro x
  rw [mem_prefixCone, mem_prefixCone]
  unfold InSectionCone
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun j => forall_congr' fun hj => ?_
  rw [Function.update_of_ne (show j ≠ i by intro e; subst j; omega)]

namespace RowVariation

/-- Characteristic function after a specified incoming pilot row. -/
def rankOneStep (K : SectionCone (MatE d)) (u : ℝ) (g : Fin d → ℝ) :=
  (K.cut (ofMat (pilotRowDirection g))).characteristic (u/d)

theorem rankOneStep_integrable (K : SectionCone (MatE d)) (u : ℝ) :
    Integrable (rankOneStep K u) (standardPointLaw d) := by
  have h : Measurable (fun g : Fin d → ℝ => ofMat (pilotRowDirection g)) := by
    unfold ofMat pilotRowDirection vecMulVec
    fun_prop
  have he := K.measurable_cutEnergy
  have hm : Measurable (fun p : (Fin d → ℝ) × MatE d =>
      Complex.exp (↑((u/d)*K.cutEnergy (ofMat (pilotRowDirection p.1),p.2)) * Complex.I)) := by
    have hj : Measurable (fun p : (Fin d → ℝ) × MatE d =>
        K.cutEnergy (ofMat (pilotRowDirection p.1), p.2)) :=
      he.comp ((h.comp measurable_fst).prodMk measurable_snd)
    exact ((show Continuous (fun e : ℝ => Complex.exp (↑((u/d)*e) * Complex.I)) by
      fun_prop).measurable.comp hj)
  exact Integrable.of_bound
    (hm.stronglyMeasurable.integral_prod_right' (ν := stdGaussian (MatE d))).aestronglyMeasurable
    1 (.of_forall fun g => ((K.cut _).characteristic_norm _))

theorem rowLoss_eq_rankOneStep (hd : 0 < d) (v : Fin m → Fin d → ℝ)
    (i : Fin m) (u : ℝ) (g : Fin d → ℝ) :
    rowLoss v i.val u g = energyChar u i.val v - rankOneStep (prefixCone v i.val) u g := by
  rw [rowLoss_eq hd v i, ← prefixCone_characteristic (Function.update v i g),
    prefixCone_succ hd, prefixCone_update, Function.update_self]
  rfl

theorem frozenError_eq_step (hd : 0 < d) (v : Fin m → Fin d → ℝ)
    (i : Fin m) (u : ℝ) :
    frozenError v i.val u =
      (∫ g, rankOneStep (prefixCone v i.val) u g ∂standardPointLaw d) -
        rowMultiplier angularDrift u d * energyChar u i.val v := by
  have he (g : Fin d → ℝ) :
      (1 - rowMultiplier angularDrift u d) * energyChar u i.val v - rowLoss v i.val u g =
        rankOneStep (prefixCone v i.val) u g - rowMultiplier angularDrift u d *
          energyChar u i.val v := by
    rw [rowLoss_eq_rankOneStep hd v i]
    ring
  simp_rw [frozenError, he]
  rw [integral_sub (rankOneStep_integrable _ _) (integrable_const _),
    integral_const, probReal_univ, one_smul]

/-! ## Decomposing the fresh-row discrepancy -/

/-- Multiplier of a Gaussian row without the angular correction. -/
def gaussianMultiplier (u : ℝ) (d : ℕ) := (1-2*Complex.I*u/(d:ℂ))^(1/2:ℂ)

/-- Discrepancy after subtracting the Gaussian cut and the signed first
correction. This expression involves no atom or intrinsic volumes.
Paper: Successive sections, Sections 4 and 7, equations (9) and (16). -/
def comparisonError (K : SectionCone (MatE d)) (u : ℝ) : ℂ :=
  (∫ g, rankOneStep K u g ∂standardPointLaw d) -
    (∫ a, (K.cut a).characteristic (u/d) ∂stdGaussian (MatE d)) +
    2 * Complex.I * u * angularDrift / (d : ℂ)^2 * K.characteristic (u/d)

theorem gaussian_reference (K : SectionCone (MatE d)) (u : ℝ) :
    (∫ a, (K.cut a).characteristic (u/d) ∂stdGaussian (MatE d)) =
      gaussianMultiplier u d * K.characteristic (u/d) +
        (1 - gaussianMultiplier u d) * K.zeroMass := by
  have he : (1-2*(↑(u/(d:ℝ)) : ℂ)*Complex.I) = 1-2*Complex.I*u/(d:ℂ) := by
    push_cast
    ring
  rw [K.characteristic_step, he]
  rfl

/-- Exact decomposition, at each prefix and without good-history conditions.
Paper: Successive sections, Section 7, Gaussian recursion and correction. -/
theorem frozenError_decomposition (hd : 0 < d) (v : Fin m → Fin d → ℝ)
    (i : Fin m) (u : ℝ) :
    frozenError v i.val u = comparisonError (prefixCone v i.val) u +
      (1 - gaussianMultiplier u d) * (prefixCone v i.val).zeroMass := by
  rw [frozenError_eq_step hd v i, comparisonError, gaussian_reference,
    prefixCone_characteristic, rowMultiplier, gaussianMultiplier]
  ring

theorem gaussianMultiplier_sq (u : ℝ) (d : ℕ) :
    gaussianMultiplier u d ^ 2 = 1-2*Complex.I*u/(d:ℂ) := by
  let Z := 1-2*Complex.I*u/(d:ℂ)
  have hz : Z ≠ 0 := by
    have he : Z = 1-2*(↑(u/(d:ℝ)) : ℂ)*Complex.I := by
      unfold Z; push_cast; ring
    rw [he]
    intro h
    simpa using congrArg Complex.re h
  change (Z^(1/2:ℂ))^2 = Z
  rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul, show
    (↑(2:ℕ) : ℂ) * (Complex.log Z * (1/2)) = Complex.log Z by push_cast; ring,
    Complex.exp_log hz]

theorem gaussianMultiplier_bound (u : ℝ) (hd : 0 < d) :
    ‖1 - gaussianMultiplier u d‖ ≤ 3 + 2*|u| := by
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h : ‖gaussianMultiplier u d‖^2 ≤ 1+2*|u| := by
    rw [← norm_pow, gaussianMultiplier_sq]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_one, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    exact add_le_add le_rfl (div_le_self (by positivity) hD)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  nlinarith [sq_nonneg (‖gaussianMultiplier u d‖-1)]

/-- Dimension threshold sufficient to discard the polar contribution
uniformly over a quadratic number of pilot steps. -/
def atomThreshold (d : ℕ) : ℝ := 5/2 + 2*Real.pi^2*Real.log d

theorem polar_negligible (K : SectionCone (MatE d)) (hd : 0 < d)
    (hk : atomThreshold d ≤ K.dimension) :
    K.zeroMass ≤ 2 / (d:ℝ)^4 := by
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  have he : -(2 * (K.dimension-5/2) / Real.pi^2) ≤ -(4 * Real.log d) := by
    rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
    unfold atomThreshold at hk
    linarith
  refine K.zeroMass_bound.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  rw [Real.exp_neg, show (4:ℝ) = ↑(4:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hD,
    div_eq_mul_inv]

theorem frozenError_bound (hd : 0 < d) (v : Fin m → Fin d → ℝ)
    (i : Fin m) (u : ℝ) (hk : atomThreshold d ≤ (prefixCone v i.val).dimension) :
    ‖frozenError v i.val u‖ ≤ ‖comparisonError (prefixCone v i.val) u‖ +
      (3 + 2*|u|) * (2/(d:ℝ)^4) := by
  rw [frozenError_decomposition hd v i]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (show 0 ≤ (prefixCone v i.val).zeroMass from measureReal_nonneg)]
  exact mul_le_mul (gaussianMultiplier_bound u hd) (polar_negligible _ hd hk)
    measureReal_nonneg (by positivity)

end RowVariation

open RowVariation in
/-- To obtain the pilot estimate it suffices to compare a fresh row to
an actual Gaussian cut on adapted histories. A logarithmic statistical
dimension lower bound already makes the atom summable.
Paper: Successive sections, Section 7. -/
theorem pilotStepEstimate_of_comparison {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α)
    (h : ∀ u : ℝ, ∃ (τ : ∀ d, (Fin (n d) → Fin d → ℝ) → ℕ) (b : ℕ → ℕ → ℝ),
      (∀ d, Measurable (τ d)) ∧
      Tendsto (fun d => (pilotLawMeasure d (n d)).real
        {v | τ d v < pilotCount d (n d)}) atTop (𝓝 0) ∧
      Tendsto (fun d => ∑ l ∈ Finset.range (pilotCount d (n d)), b d l) atTop (𝓝 0) ∧
      ∀ᶠ d in atTop, ∀ i : Fin (n d), i.val < pilotCount d (n d) →
        (∀ v g, i.val < τ d (Function.update v i g) ↔ i.val < τ d v) ∧
        0 ≤ b d i.val ∧ ∀ v, i.val < τ d v →
          atomThreshold d ≤ (prefixCone v i.val).dimension ∧
          ‖comparisonError (prefixCone v i.val) u‖ ≤ b d i.val) :
    PilotStepEstimate n := by
  apply pilotStepEstimate_of_frozen
  intro u
  obtain ⟨τ,b,hτ,hstop,hsum,hrow⟩ := h u
  refine ⟨τ,fun d l => b d l + (3+2*|u|)*(2/(d:ℝ)^4),hτ,hstop,?_,?_⟩
  · have hzero : Tendsto (fun d : ℕ => ((d:ℝ)^2)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
    have ht := hsum.add ((hn.pilotCount_div_sq.mul hzero).mul_const ((3+2*|u|)*2))
    rw [mul_zero, zero_mul, add_zero] at ht
    apply ht.congr'
    filter_upwards with d
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · filter_upwards [hrow,eventually_gt_atTop (0:ℕ)] with d hr hd
    intro i hi
    obtain ⟨hind,hb,hc⟩ := hr i hi
    refine ⟨hind,add_nonneg hb (by positivity),fun v hv => ?_⟩
    exact (frozenError_bound hd v i u (hc v hv).1).trans (add_le_add (hc v hv).2 le_rfl)

end EllipsoidFitting.CriticalCLT
