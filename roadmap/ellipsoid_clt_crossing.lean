import roadmap.ellipsoid_clt_cone_loss
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Probabilities of nontrivial Gaussian sections

A normalized witness turns the section event into a measurable projection.
Splitting off the first Gaussian row gives an exact recursion for the crossing
probabilities. Every cut reduces the dimension of an ambient subspace almost surely.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology RealInnerProductSpace Classical
namespace EllipsoidFitting.CriticalCLT.SectionCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (K : SectionCone E)

/-- Probability that the kernel of k independent standard Gaussian rows meets the cone
in a nonzero vector. -/
def crossing (k : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin k => stdGaussian E).real
    {v | ∃ x ∈ K.carrier, x ≠ 0 ∧ ∀ i, ⟪v i, x⟫ = 0}

private def crossingEvent (k : ℕ) : Set (Fin k → E) :=
  {v | ∃ x ∈ K.carrier, x ≠ 0 ∧ ∀ i, ⟪v i, x⟫ = 0}

private lemma measurable_crossingEvent (k : ℕ) : MeasurableSet (K.crossingEvent k) := by
  let S : Set ((Fin k → E) × E) := {p | p.2 ∈ K.carrier} ∩ {p | ‖p.2‖ = 1} ∩
    ⋂ i, {p | ⟪p.1 i, p.2⟫ = 0}
  have hc : IsClosed S :=
    ((K.closed.preimage continuous_snd).inter
      (isClosed_eq continuous_snd.norm continuous_const)).inter
      (isClosed_iInter fun i => isClosed_eq
        (((continuous_apply i).comp continuous_fst).inner continuous_snd) continuous_const)
  have he : K.crossingEvent k = Prod.fst '' S := by
    ext v
    constructor
    · rintro ⟨x,hx,hne,h⟩
      refine ⟨(v, ‖x‖⁻¹ • x), ⟨⟨K.smul_mem x hx _ (by positivity), ?_⟩, ?_⟩, rfl⟩
      · change ‖‖x‖⁻¹ • x‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
      · exact mem_iInter.mpr fun i => by simp [real_inner_smul_right, h]
    · rintro ⟨⟨u,x⟩, ⟨⟨hx,hn⟩,h⟩, rfl⟩
      refine ⟨x,hx,?_,fun i => mem_iInter.mp h i⟩
      change ‖x‖ = 1 at hn
      exact norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
  rw [he]
  obtain ⟨C,hC,e⟩ := (isSigmaCompact_univ.of_isClosed_subset hc (subset_univ _)).image continuous_fst
  rw [← e]
  exact MeasurableSet.iUnion fun n => (hC n).measurableSet

omit [BorelSpace E] in
theorem crossing_zero :
    K.crossing 0 = if ∃ x ∈ K.carrier, x ≠ 0 then 1 else 0 := by
  by_cases h : ∃ x ∈ K.carrier, x ≠ 0
  · rw [ite_eq_left h, crossing]
    have he : {v : Fin 0 → E | ∃ x ∈ K.carrier, x ≠ 0 ∧ ∀ i, ⟪v i, x⟫ = 0} = univ := by
      obtain ⟨x,hx,hne⟩ := h
      exact eq_univ_of_forall fun _ => ⟨x,hx,hne,fun i => Fin.elim0 i⟩
    rw [he, probReal_univ]
  · rw [ite_eq_right h, crossing]
    have he : {v : Fin 0 → E | ∃ x ∈ K.carrier, x ≠ 0 ∧ ∀ i, ⟪v i, x⟫ = 0} = ∅ := by
      exact eq_empty_of_forall_notMem fun _ ⟨x,hx,hne,_⟩ => h ⟨x,hx,hne⟩
    rw [he, measureReal_empty]

private def splitEvent (k : ℕ) : Set (E × (Fin k → E)) :=
  {p | p.2 ∈ (K.cut p.1).crossingEvent k}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma splitEvent_eq (k : ℕ) : K.splitEvent k =
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => E) 0).symm ⁻¹' K.crossingEvent (k+1) := by
  ext p
  simp only [splitEvent, mem_ofPred_eq, crossingEvent, mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ, cast_eq]
  constructor
  · rintro ⟨x,⟨hx,ha⟩,hne,h⟩
    exact ⟨x,hx,hne,ha,h⟩
  · rintro ⟨x,hx,hne,ha,h⟩
    exact ⟨x,⟨hx,ha⟩,hne,h⟩

private lemma measurable_splitEvent (k : ℕ) : MeasurableSet (K.splitEvent k) := by
  rw [K.splitEvent_eq]
  exact (K.measurable_crossingEvent _).preimage (MeasurableEquiv.measurable _)

private lemma split_crossing (k : ℕ) :
    K.crossing (k+1) = ∫ a, (K.cut a).crossing k ∂stdGaussian E ∧
      Integrable (fun a => (K.cut a).crossing k) (stdGaussian E) := by
  let μ := Measure.pi fun _ : Fin k => stdGaussian E
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => stdGaussian E) 0).symm _
  have hS := K.measurable_splitEvent k
  have hi : Integrable ((K.splitEvent k).indicator (1 : E × (Fin k → E) → ℝ))
      ((stdGaussian E).prod μ) := (integrable_const 1).indicator hS
  have he : (fun a => (K.cut a).crossing k) = fun a =>
      ∫ v, (K.splitEvent k).indicator (1 : E × (Fin k → E) → ℝ) (a,v) ∂μ := by
    funext a
    exact (integral_indicator_one ((K.cut a).measurable_crossingEvent k)).symm
  refine ⟨?_, he.symm ▸ hi.integral_prod_left⟩
  change (Measure.pi fun _ : Fin (k+1) => stdGaussian E).real (K.crossingEvent (k+1)) = _
  rw [← hp.measureReal_preimage (K.measurable_crossingEvent _).nullMeasurableSet, ← K.splitEvent_eq,
    ← integral_indicator_one hS, integral_prod _ hi]
  exact congrArg (fun f : E → ℝ => ∫ a, f a ∂stdGaussian E) he.symm

theorem crossing_succ (k : ℕ) :
    K.crossing (k+1) = ∫ a, (K.cut a).crossing k ∂stdGaussian E :=
  (K.split_crossing k).1

theorem integrable_crossing_cut (k : ℕ) :
    Integrable (fun a => (K.cut a).crossing k) (stdGaussian E) :=
  (K.split_crossing k).2

theorem measurableSet_crossing (k : ℕ) :
    MeasurableSet {v : Fin k → E | ∃ x ∈ K.carrier, x ≠ 0 ∧ ∀ i, ⟪v i, x⟫ = 0} :=
  K.measurable_crossingEvent k

theorem measurableSet_nontrivial_cut :
    MeasurableSet {a | ∃ x ∈ (K.cut a).carrier, x ≠ 0} := by
  have he : {a | ∃ x ∈ (K.cut a).carrier, x ≠ 0} =
      (fun a => (a, (0 : Fin 0 → E))) ⁻¹' K.splitEvent 0 := by
    ext a
    simp [splitEvent, crossingEvent]
  rw [he]
  exact (K.measurable_splitEvent _).preimage (by fun_prop)

theorem crossing_one :
    K.crossing 1 = (stdGaussian E).real {a | ∃ x ∈ (K.cut a).carrier, x ≠ 0} := by
  rw [K.crossing_succ 0, ← integral_indicator_one K.measurableSet_nontrivial_cut]
  apply integral_congr_ae
  refine .of_forall fun a => ?_
  simp [crossing_zero, indicator]

omit [BorelSpace E] in
theorem crossing_nonneg (k : ℕ) : 0 ≤ K.crossing k := measureReal_nonneg

omit [BorelSpace E] in
theorem crossing_le_one (k : ℕ) : K.crossing k ≤ 1 := measureReal_le_one

theorem crossing_antitone : Antitone K.crossing := by
  apply antitone_nat_of_succ_le
  intro k
  rw [K.crossing_succ]
  refine (integral_mono (K.integrable_crossing_cut k) (integrable_const (K.crossing k))
    (fun a => ?_)).trans_eq ?_
  · exact measureReal_mono (fun v ⟨x,hx,hn,h⟩ => ⟨x,hx.1,hn,h⟩) (measure_ne_top _ _)
  · simp

private lemma ae_inner_ne_zero {x : E} (hx : x ≠ 0) :
    ∀ᵐ a ∂stdGaussian E, ⟪a,x⟫ ≠ 0 := by
  let f : StrongDual ℝ E := innerSL ℝ x
  have hnorm : ‖f‖ = ‖x‖ := by simp [f]
  let v := (‖x‖^2).toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))).ne'
  have hp : MeasurePreserving f (stdGaussian E) (gaussianReal 0 v) := by
    refine ⟨f.continuous.measurable, ?_⟩
    rw [IsGaussian.map_eq_gaussianReal f, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, hnorm]
  let : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  filter_upwards [hp.quasiMeasurePreserving.ae (Measure.ae_ne (gaussianReal 0 v) 0)] with a ha
  rw [real_inner_comm]
  exact ha

/-- Once the number of independent equations reaches the dimension of an ambient
subspace, the probability of a nonzero witness vanishes. -/
theorem crossing_eq_zero {n : ℕ} (h : ∃ L : Submodule ℝ E,
    Module.finrank ℝ L ≤ n ∧ K.carrier ⊆ L) : K.crossing n = 0 := by
  induction n generalizing K with
  | zero =>
    obtain ⟨L,hL,hK⟩ := h
    have he := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hL)
    subst L
    rw [K.crossing_zero, ite_eq_right]
    rintro ⟨x,hx,hn⟩
    exact hn ((Submodule.mem_bot ℝ).mp (hK hx))
  | succ n ih =>
    by_cases hne : ∃ x ∈ K.carrier, x ≠ 0
    · obtain ⟨L,hL,hK⟩ := h
      obtain ⟨x,hx,hne⟩ := hne
      rw [K.crossing_succ]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_inner_ne_zero hne] with a ha
      let M := L ⊓ LinearMap.ker (innerSL ℝ a).toLinearMap
      have hlt : M < L := by
        refine lt_of_le_not_ge inf_le_left ?_
        intro hle
        exact ha (hle (hK hx)).2
      exact ih (K.cut a) ⟨M, by have := Submodule.finrank_lt_finrank_of_lt hlt; omega,
        fun _ hy => ⟨hK hy.1,hy.2⟩⟩
    · have hu := K.crossing_antitone (Nat.zero_le (n+1))
      rw [K.crossing_zero, ite_eq_right hne] at hu
      exact le_antisymm hu (K.crossing_nonneg _)

end EllipsoidFitting.CriticalCLT.SectionCone
