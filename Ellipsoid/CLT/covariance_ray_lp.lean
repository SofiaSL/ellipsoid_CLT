import Ellipsoid.CLT.covariance_polynomial
import Ellipsoid.CLT.covariance_ray
import Ellipsoid.CLT.covariance_statistics

/-! # Integrability on the original ray

The two row statistics have sixth moments. On each bounded interval of
ray times the actual speed and old energy change, and their two quadratic
approximations, are square-integrable.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow

variable {d : ℕ} {c : ℝ}

def raySpeed (a : ℝ) (K : SectionCone (MatE d)) (σ : ℝ) (z : Joint d × ℝ) :=
  Level.rise a K z.1.1 σ (z.1.2.1 - (σ*z.2) • Level.rowVector a z.1.1)

def rayChange (c a : ℝ) (M : SectionCone (MatE d)) (σ : ℝ) (z : Joint d × ℝ) :=
  M.energy (mix c z.1.2) - M.energy (mix c z.1.2 - (σ*c*z.2) • Level.rowVector a z.1.1)

def proxySpeed (a : ℝ) (K : SectionCone (MatE d)) (σ : ℝ) (z : Joint d × ℝ) :=
  modelSpeed (radius K) (leftStat a K z.1) σ z.2

def proxyChange (c b : ℝ) (K M : SectionCone (MatE d)) (σ : ℝ) (z : Joint d × ℝ) :=
  modelChange (radius K) (c * radius M / radius K) (rightStat c b M z.1) σ z.2

/-! ## Sixth moments of the statistics on the row and probes -/

open private first_preserving from Ellipsoid.CLT.covariance_cut

private lemma mem_six {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun w => ‖f w‖^6) μ) : MemLp f 6 μ := by
  rw [← integrable_norm_rpow_iff hf (by norm_num : (6:ENNReal) ≠ 0) (by norm_num)]
  simpa using hi

private lemma row_six (a : ℝ) : MemLp (Level.rowVector a) 6 (standardPointLaw d) := by
  have h : MemLp radiusSq 6 (standardPointLaw d) := by
    refine memLp_finsetSum Finset.univ (f := fun i (g : Fin d → ℝ) => g i ^ 2) fun i _ => ?_
    have hq : MemLp (fun x : ℝ => x^2) 6 (gaussianReal 0 1) := by
      apply mem_six (by fun_prop)
      simpa only [id_eq, norm_pow, ← pow_mul, show 2*6 = (12:ℕ) by decide] using
        (IsGaussian.memLp_id (gaussianReal 0 1) 12 (by norm_num)).integrable_norm_pow
          (p := 12) (by norm_num)
    exact hq.comp_measurePreserving (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i)
  have ht : ENNReal.HolderTriple 6 6 3 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have hs : MemLp (fun g => ‖Level.rowVector a g‖^2) 3 (standardPointLaw d) := by
    have hh : MemLp (fun g => radiusSq g ^ 2) 3 (standardPointLaw d) := by
      simp_rw [sq]
      exact h.fun_mul h
    simp only [Level.rowVector, norm_sq_ofMat, Level.row_sq, div_eq_mul_inv]
    exact ((hh.sub ((h.mono_exponent (by norm_num : (3:ENNReal) ≤ 6)).const_mul _)).add
      (memLp_const _)).mul_const _
  refine mem_six (Level.continuous_rowVector a).aestronglyMeasurable ?_
  simpa only [Real.norm_of_nonneg (sq_nonneg _), ← pow_mul, show 2*3 = (6:ℕ) by decide] using
    hs.integrable_norm_pow (p := 3) (by decide)

private lemma statistic_six (a : ℝ) (K : SectionCone (MatE d)) {U : Probe d → MatE d}
    (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) :
    MemLp (statistic a K U) 6 (jointLaw d) := by
  have hx := (row_six (d := d) a).integrable_norm_pow (p := 6) (by decide)
  have hy : Integrable (fun z => ‖U z‖^6) (probes d) :=
    hu.integrable_comp_of_integrable
      ((IsGaussian.memLp_id (stdGaussian (MatE d)) 6 (by norm_num)).integrable_norm_pow
        (p := 6) (by decide))
  apply mem_six (statistic_meas a K hu.measurable).aestronglyMeasurable
  refine ((hx.mul_prod hy).div_const (‖radius K‖^6)).mono_nonneg
    (by exact ((statistic_meas a K hu.measurable).norm.pow_const 6).aestronglyMeasurable)
    (.of_forall fun _ => by positivity) (.of_forall fun p => ?_)
  simp only [statistic, norm_div, div_pow, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (K.proj_norm_le _) (norm_nonneg _))) _) (by positivity)

theorem leftStat_six (a : ℝ) (K : SectionCone (MatE d)) :
    MemLp (leftStat a K) 6 (jointLaw d) := statistic_six a K first_preserving

theorem rightStat_six (hc : c ∈ Icc (0:ℝ) 1) (b : ℝ) (M : SectionCone (MatE d)) :
    MemLp (rightStat c b M) 6 (jointLaw d) := statistic_six b M (mix_preserving hc)

/-! ## Products on a bounded time interval -/

section MomentBounds
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma positive_part_lp {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun x => max (f x) 0) 2 μ := by
  refine hf.mono (hf.aestronglyMeasurable.sup aestronglyMeasurable_const)
    (.of_forall fun x => ?_)
  rcases le_total (f x) 0 with h|h
  · simp [max_eq_right h]
  simp [max_eq_left h]

private lemma energy_four_lp {X : Ω → MatE d} (hX : MemLp X 4 μ)
    (K : SectionCone (MatE d)) :
    MemLp (fun x => K.energy (X x)) 2 μ := by
  have ht : ENNReal.HolderTriple 4 4 2 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  refine (hX.norm.fun_mul hX.norm).mono
    (K.continuous_energy.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (K.energy_nonneg _), Real.norm_of_nonneg (by positivity), ← sq]
  exact K.energy_le _

private lemma inner_proj_lp {X Y : Ω → MatE d} (hX : MemLp X 4 μ)
    (hY : MemLp Y 4 μ) (K : SectionCone (MatE d)) :
    MemLp (fun x => ⟪X x, K.proj (Y x)⟫) 2 μ := by
  have ht : ENNReal.HolderTriple 4 4 2 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  refine (hX.norm.fun_mul hY.norm).mono
    (hX.aestronglyMeasurable.inner
      (K.continuous_proj.comp_aestronglyMeasurable hY.aestronglyMeasurable))
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖X x‖ * ‖Y x‖)]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (K.proj_norm_le _) (norm_nonneg _))

end MomentBounds

private lemma time_lp (R : ℝ) :
    MemLp (fun z : Joint d × ℝ => z.2) ⊤ ((jointLaw d).prod (volume.restrict (Ioc 0 R))) := by
  have h : MemLp (fun t : ℝ => t) ⊤ (volume.restrict (Ioc 0 R)) := by
    refine MemLp.of_bound (by fun_prop) R ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg ht.1.le]
    exact ht.2
  exact h.comp_snd _

/-- Square integrability of both factors and both of their approximations,
for every finite cutoff and both orientations of the ray.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem ray_lp (hc : c ∈ Icc (0:ℝ) 1) (a b : ℝ) (K M : SectionCone (MatE d)) (σ R : ℝ) :
    MemLp (raySpeed a K σ) 2 ((jointLaw d).prod (volume.restrict (Ioc 0 R))) ∧
    MemLp (rayChange c a M σ) 2 ((jointLaw d).prod (volume.restrict (Ioc 0 R))) ∧
    MemLp (proxySpeed a K σ) 2 ((jointLaw d).prod (volume.restrict (Ioc 0 R))) ∧
    MemLp (proxyChange c b K M σ) 2 ((jointLaw d).prod (volume.restrict (Ioc 0 R))) := by
  let ν := volume.restrict (Ioc 0 R)
  let μ := (jointLaw d).prod ν
  have ht := time_lp (d := d) R
  have hq : MemLp (fun z : Joint d × ℝ => Level.rowVector a z.1.1) 4 μ :=
    (((row_six (d := d) a).mono_exponent (by norm_num : (4:ENNReal) ≤ 6)).comp_fst
      (probes d)).comp_fst ν
  have hg {U : Probe d → MatE d} (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) :
      MemLp (fun z : Joint d × ℝ => U z.1.2) 4 μ :=
    (((IsGaussian.memLp_id (stdGaussian (MatE d)) 4 (by norm_num)).comp_measurePreserving hu).comp_snd
      (standardPointLaw d)).comp_fst ν
  have hx := hg (U := Prod.fst) first_preserving
  have hy := hg (mix_preserving hc)
  have hu := ((leftStat_six a K).mono_exponent (by norm_num : (2:ENNReal) ≤ 6)).comp_fst ν
  have hv := ((rightStat_six hc b M).mono_exponent (by norm_num : (2:ENNReal) ≤ 6)).comp_fst ν
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hw : MemLp (fun z : Joint d × ℝ => (σ*z.2) • Level.rowVector a z.1.1) 4 μ :=
      (ht.const_mul σ).smul hq
    exact positive_part_lp ((inner_proj_lp hq (hx.sub hw) K).const_mul σ)
  · have hw : MemLp (fun z : Joint d × ℝ => (σ*c*z.2) • Level.rowVector a z.1.1) 4 μ :=
      (ht.const_mul (σ*c)).smul hq
    exact (energy_four_lp hy M).sub (energy_four_lp (hy.sub hw) M)
  · exact positive_part_lp ((hu.const_mul (σ * radius K)).sub
      ((ht.mono_exponent (by simp : (2:ENNReal) ≤ ⊤)).mul_const (radius K ^ 2)))
  · have hs : MemLp (fun z : Joint d × ℝ => z.2^2) 2 μ := by
      simp_rw [sq]
      exact ht.fun_mul (ht.mono_exponent (by simp : (2:ENNReal) ≤ ⊤))
    let q := c * radius M / radius K
    exact ((((ht.const_mul (2*σ)).mul_const (radius K)).mul_const q).fun_mul hv).sub
      ((hs.mul_const (radius K ^ 2)).mul_const (q ^ 2))

end EllipsoidFitting.CriticalCLT.CovarianceCut
