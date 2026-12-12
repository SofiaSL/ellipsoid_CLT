import roadmap.ellipsoid_clt_joint_average
import roadmap.ellipsoid_clt_level_full_loss

/-! # Integrating the coupled rays over time and probes -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed
open PilotWidth (pairLaw ProbePair)
variable {d j m : ℕ} {a b : ℝ}

variable {K M : SectionCone (MatE d)}

def errMean (a : ℝ) (K M : SectionCone (MatE d)) (g : Fin d → ℝ) :=
  ∫ p, errorSum a K M ((g,p.1),p.2) ∂probeTime d (log d^6)

lemma err_est (h : Large d) (ha : a ∈ Icc (3:ℝ) 5) (hK : Sym K) (hM : Sym M)
    (hc : Close K M) :
    let μ := standardPointLaw d
    let ν := probeTime d (log d^6)
    Integrable (errMean a K M) μ ∧ (∫ g, errMean a K M g ∂μ) ≤ 100/(d:ℝ)^7 ∧
      ∀ᵐ g ∂μ, Integrable (fun p => errorSum a K M ((g,p.1),p.2)) ν := by
  intro μ ν
  obtain ⟨hi,hu⟩ := sum_int h ha hK hM hc
  have hp := (measurePreserving_prodAssoc μ (stdGaussian (MatE d))
    (volume.restrict (Ioc (0:ℝ) (log d^6)))).symm _
  have hj := hp.integrable_comp_of_integrable hi
  let F := fun z : (Fin d → ℝ) × MatE d × ℝ => errorSum a K M ((z.1,z.2.1),z.2.2)
  change Integrable F (μ.prod ν) at hj
  refine ⟨hj.integral_prod_left,?_,hj.prod_right_ae⟩
  change (∫ g, ∫ p, F (g,p) ∂ν ∂μ) ≤ _
  rw [← integral_prod _ hj]
  change (∫ p, errorSum a K M (MeasurableEquiv.prodAssoc.symm p) ∂μ.prod ν) ≤ _
  rw [← integral_map hp.measurable.aemeasurable
    (by rw [hp.map_eq];exact hi.aestronglyMeasurable),hp.map_eq]
  exact hu

lemma main_est (h : Large d) :
    let ν := probeTime d (log d^6)
    Integrable (fun p => 2*mainTerm p.1) ν ∧
    (∫ p, 2*mainTerm p.1 ∂ν) = 22/log d^34 := by
  intro ν
  have hi := (integrable_const (μ:=stdGaussian (MatE d)) (10:ℝ)).fun_add
    (integrable_norm_sq_matE.div_const ((d:ℝ)^2))
  refine ⟨((hi.div_const (log d^40)).const_mul 2).comp_fst _,?_⟩
  unfold ν probeTime
  rw [integral_fun_fst (fun x : MatE d => 2*mainTerm x),smul_eq_mul,
    Measure.real,Measure.restrict_apply_univ,← Measure.real_def,volume_real_Ioc,
    sub_zero,max_eq_left (by have := h.pos; positivity)]
  unfold mainTerm
  rw [integral_const_mul,integral_div,integral_add (integrable_const _)
    (integrable_norm_sq_matE.div_const _),integral_const,probReal_univ,one_smul,integral_div,
    integral_norm_sq_matE]
  have := h.pos
  have := h.hd
  field_simp
  ring

lemma loss_gap (h : Large d) (ha : a ∈ Icc (3:ℝ) 5) (hK : Sym K) (hM : Sym M)
    (hc : Close K M) :
    let T := log d^6
    ∀ᵐ g ∂standardPointLaw d, |loss a K T g-loss 4 M T g| ≤ 22/log d^34 + errMean a K M g := by
  intro T
  have hT : 0 ≤ T := by unfold T;positivity
  filter_upwards [(err_est h ha hK hM hc).2.2] with g hg
  obtain ⟨hi,he⟩ := speed_int a K hT g
  obtain ⟨hj,hf⟩ := speed_int 4 M hT g
  obtain ⟨hm,hu⟩ := main_est h
  unfold errMean
  rw [← he,← hf,← hu,← integral_sub hi hj,← integral_add hm hg,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hm.fun_add hg) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp
  rw [Real.norm_eq_abs]
  exact speed_gap h ha hp

end EllipsoidFitting.CriticalCLT.Level.Joint
