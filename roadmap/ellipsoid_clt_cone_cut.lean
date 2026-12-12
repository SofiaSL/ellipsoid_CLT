import roadmap.ellipsoid_clt_cone_loss
import roadmap.ellipsoid_clt_radial
import Mathlib.Analysis.Convex.Measure

/-!
# Survival probability of a Gaussian hyperplane cut

For a cone with a strictly positive linear functional, a hyperplane cuts
a nonzero point precisely when its two orientations both admit a positive
test on the cone, up to the boundary of the polar. That boundary is null
for the standard Gaussian. Inclusion-exclusion gives the exact probability,
including the trivial cone.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology RealInnerProductSpace Classical

namespace EllipsoidFitting.CriticalCLT.SectionCone
open private EllipsoidFitting.CriticalCLT.stdGaussian_density from roadmap.ellipsoid_clt_radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : SectionCone E)

private lemma gaussian_ac (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    stdGaussian E ≪ (volume : Measure E) := by
  let n := Module.finrank ℝ E
  let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  have h : stdGaussian (EuclideanSpace ℝ (Fin n)) ≪ (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [EllipsoidFitting.CriticalCLT.stdGaussian_density]
    exact withDensity_absolutelyContinuous _ _
  have he := h.map e.continuous.measurable
  rwa [stdGaussian_map e,e.measurePreserving.map_eq] at he

omit [MeasurableSpace E] [BorelSpace E] in
theorem energy_zero_iff_polar (a : E) : K.energy a = 0 ↔ ∀ x ∈ K, ⟪a,x⟫ ≤ 0 := by
  rw [K.energy_eq,sq_eq_zero_iff,norm_eq_zero,K.proj_eq_zero_iff]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem convex_polar : Convex ℝ {a | K.energy a = 0} := by
  intro a ha b hb c e hc he _
  apply (K.energy_zero_iff_polar _).mpr
  intro x hx
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc ((K.energy_zero_iff_polar _).mp ha x hx))
    (mul_nonpos_of_nonneg_of_nonpos he ((K.energy_zero_iff_polar _).mp hb x hx))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma frontier_of_contact (a x : E) (ha : K.energy a = 0) (hx : x ∈ K)
    (hne : x ≠ 0) (hax : ⟪a,x⟫ = 0) : a ∈ frontier {g | K.energy g = 0} := by
  refine ⟨subset_closure ha,fun h => ?_⟩
  have ht : Tendsto (fun t : ℝ => a + t • x) (𝓝[>] 0) (𝓝 a) := by
    have hf : Continuous (fun t : ℝ => a + t • x) := by fun_prop
    simpa [ContinuousWithinAt] using hf.continuousWithinAt (x := 0) (s := Ioi 0)
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hp,ht'⟩ := (htpos.and
    (ht.eventually (mem_interior_iff_mem_nhds.mp h))).exists
  have hle := (K.energy_zero_iff_polar _).mp ht' x hx
  rw [inner_add_left,hax,zero_add,real_inner_smul_left,real_inner_self_eq_norm_sq] at hle
  exact (mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr hne))).not_ge hle

private theorem cut_energy_ae :
    ∀ᵐ a ∂stdGaussian E, (∃ x ∈ (K.cut a).carrier, x ≠ 0) → K.energy a ≠ 0 := by
  have h := gaussian_ac E (K.convex_polar.addHaar_frontier volume)
  rw [ae_iff]
  refine measure_mono_null (fun a ha => ?_) h
  simp only [mem_ofPred_eq,not_imp,not_not] at ha
  obtain ⟨⟨x,hx,hne⟩,he⟩ := ha
  exact K.frontier_of_contact a x he hx.1 hne hx.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem sum_mem {x y : E} (hx : x ∈ K) (hy : y ∈ K) : x + y ∈ K := by
  have h := K.convex (K.double_mem x hx) (K.double_mem y hy)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [← two_smul ℝ,← two_smul ℝ,smul_smul,smul_smul] at h
  norm_num at h
  exact h

omit [MeasurableSpace E] [BorelSpace E] in
private theorem cut_of_both
    (hpoint : ∃ u : E, ∀ x ∈ K.carrier, x ≠ 0 → 0 < ⟪u,x⟫)
    (a : E) (hp : K.energy a ≠ 0) (hn : K.energy (-a) ≠ 0) :
    ∃ x ∈ (K.cut a).carrier, x ≠ 0 := by
  rw [Ne,K.energy_zero_iff_polar] at hp hn
  push Not at hp hn
  obtain ⟨x,hx,hax⟩ := hp
  obtain ⟨y,hy,hay⟩ := hn
  rw [inner_neg_left] at hay
  obtain ⟨u,hu⟩ := hpoint
  have hu1 := hu x hx (by intro h; rw [h,inner_zero_right] at hax; exact lt_irrefl _ hax)
  have hu2 := hu y hy (by intro h; rw [h,inner_zero_right,neg_zero] at hay; exact lt_irrefl _ hay)
  refine ⟨(-⟪a,y⟫) • x + ⟪a,x⟫ • y,⟨K.sum_mem (K.smul_mem x hx _ hay.le)
    (K.smul_mem y hy _ hax.le),?_⟩,?_⟩
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]; ring
  · intro he
    have h := congrArg (fun v => ⟪u,v⟫) he
    simp only [inner_add_right,real_inner_smul_right,inner_zero_right] at h
    exact (add_pos (mul_pos hay hu1) (mul_pos hax hu2)).ne' h


private lemma reflection (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    MeasurePreserving (fun a : E => -a) (stdGaussian E) (stdGaussian E) :=
  ⟨measurable_neg,stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩

private lemma cut_inter
    (hpoint : ∃ u : E, ∀ x ∈ K.carrier, x ≠ 0 → 0 < ⟪u,x⟫) :
    {a | ∃ x ∈ (K.cut a).carrier, x ≠ 0} =ᵐ[stdGaussian E]
      ({a | K.energy a ≠ 0} ∩ {a | K.energy (-a) ≠ 0}) := by
  filter_upwards [K.cut_energy_ae,(reflection E).quasiMeasurePreserving.ae K.cut_energy_ae]
    with a hp hn
  constructor
  · intro h
    refine ⟨hp h,hn ?_⟩
    obtain ⟨x,hx,hne⟩ := h
    exact ⟨x,⟨hx.1,by rw [inner_neg_left,hx.2,neg_zero]⟩,hne⟩
  · exact fun h => K.cut_of_both hpoint a h.1 h.2

private lemma union_full (h : ∃ x ∈ K.carrier, x ≠ 0) :
    ({a | K.energy a ≠ 0} ∪ {a | K.energy (-a) ≠ 0}) =ᵐ[stdGaussian E] univ := by
  obtain ⟨x,hx,hne⟩ := h
  filter_upwards [K.cut_energy_ae] with a ha
  refine iff_of_true ?_ (mem_univ _)
  by_cases hp : K.energy a = 0
  · right
    intro hn
    have h1 := (K.energy_zero_iff_polar _).mp hp x hx
    have h2 := (K.energy_zero_iff_polar _).mp hn x hx
    rw [inner_neg_left] at h2
    exact ha ⟨x,⟨hx,le_antisymm h1 (neg_nonpos.mp h2)⟩,hne⟩ hp
  · exact Or.inl hp

/-- The probability of surviving one Gaussian hyperplane cut is determined
by the probability that the projection energy is nonzero. -/
theorem cut_probability
    (hpoint : ∃ u : E, ∀ x ∈ K.carrier, x ≠ 0 → 0 < ⟪u,x⟫) :
    (stdGaussian E).real {a | ∃ x ∈ (K.cut a).carrier, x ≠ 0} +
      (if ∃ x ∈ K.carrier, x ≠ 0 then 1 else 0) =
      2 * (stdGaussian E).real {g | K.energy g ≠ 0} := by
  by_cases h : ∃ x ∈ K.carrier, x ≠ 0
  · have hm : MeasurableSet {g | K.energy g ≠ 0} :=
      (isOpen_ne_fun K.continuous_energy continuous_const).measurableSet
    have hn : MeasurableSet {g | K.energy (-g) ≠ 0} := measurable_neg hm
    have he : (stdGaussian E).real {g | K.energy (-g) ≠ 0} =
        (stdGaussian E).real {g | K.energy g ≠ 0} :=
      (reflection E).measureReal_preimage hm.nullMeasurableSet
    rw [measureReal_congr (K.cut_inter hpoint),ite_eq_left h,add_comm,
      ← probReal_univ (μ := stdGaussian E),← measureReal_congr (K.union_full h),
      measureReal_union_add_inter hn,he,two_mul]
  · have he : {g | K.energy g ≠ 0} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro g hg
      apply hg
      apply (K.energy_zero_iff_polar _).mpr
      intro x hx
      rw [show x = 0 from by by_contra hne; exact h ⟨x,hx,hne⟩,inner_zero_right]
    rw [measureReal_congr (K.cut_inter hpoint),ite_eq_right h,he,empty_inter]
    simp

end EllipsoidFitting.CriticalCLT.SectionCone
