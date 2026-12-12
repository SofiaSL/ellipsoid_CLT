import roadmap.ellipsoid_clt_joint_loss

/-! # Passing from the ray comparison to full row increments -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed
open PilotWidth (pairLaw ProbePair)
variable {d j m : ℕ} {a b : ℝ}

open PilotWidth (cutoffTime)
variable {K M : SectionCone (MatE d)}

theorem inc_lp (a : ℝ) (K : SectionCone (MatE d)) :
    MemLp (increment a K) 2 (standardPointLaw d) := by
  have hm := (K.measurable_cutEnergy.stronglyMeasurable.integral_prod_right'
    (ν:=stdGaussian (MatE d))).measurable.comp (continuous_rowVector a).measurable
  refine MemLp.of_bound ((hm.sub measurable_const).add measurable_const).aestronglyMeasurable
    (1+(d:ℝ)^2) (.of_forall fun g => ?_)
  obtain ⟨h0,h1,_,h3⟩ := loss_bounds a K le_rfl g (T:=0)
  change |increment a K g| ≤ _
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (d:ℝ)]

lemma mono_loss (a : ℝ) (K : SectionCone (MatE d)) (g : Fin d → ℝ)
    {T U : ℝ} (ht : 0 ≤ T) (hu : T ≤ U) : loss a K T g ≤ loss a K U g := by
  refine integral_mono (drop_int a K ht g) (drop_int a K (ht.trans hu) g) fun x => ?_
  unfold truncated SectionCone.drop
  refine div_le_div_of_nonneg_right (sub_le_sub_left ?_ _) (by norm_num)
  refine csInf_le_csInf ⟨0,?_⟩ ((nonempty_Icc.mpr (neg_le_self ht)).image _)
    (image_mono (Icc_subset_Icc (neg_le_neg hu) hu))
  rintro _ ⟨t,_,rfl⟩
  exact K.energy_nonneg _

def tail (a : ℝ) (K : SectionCone (MatE d)) := boundaryCost a K (cutoffTime K)

def Tail (a : ℝ) (K : SectionCone (MatE d)) : Prop :=
  (∫ g, tail a K g ∂standardPointLaw d) ≤ 4/(d:ℝ)^6

lemma tail_est (a : ℝ) : ∀ᶠ d : ℕ in atTop, ∀ {n : ℕ} (v : Fin n → Fin d → ℝ) (l : ℕ),
    (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension → Tail a (prefixCone v l) := by
  filter_upwards [large, escape a] with d h he
  intro n v l hw
  have hd := h.hd
  have hp : 0 < (d:ℝ)^10 := by positivity
  refine (mean_boundaryCost_bound a v l _ hp).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (he v l hw) hp.le)).trans ?_)
  field_simp
  ring_nf
  exact le_rfl

lemma trunc (h : Large d) (a : ℝ) (K : SectionCone (MatE d))
    (g : Fin d → ℝ) {T : ℝ} (ht : cutoffTime K ≤ T) :
    1-increment a K g ≤ 2*loss a K T g + tail a K g ∧
    2*loss a K T g ≤ 1-increment a K g ∧ 1-increment a K g ≤ (d:ℝ)^2 ∧
    0 ≤ 1-increment a K g := by
  have hp : 0 ≤ cutoffTime K := by have := h.pos;unfold cutoffTime;positivity
  obtain ⟨h0,h1,_,h3⟩ := loss_bounds a K (hp.trans ht) g
  exact ⟨(loss_bounds a K hp g).2.2.1.trans
    (add_le_add (by gcongr; exact mono_loss _ _ _ hp ht) le_rfl),h1,h3,by linarith⟩

lemma inc_mean (h : Large d) (ht : Tail a K) :
    |(∫ g, increment a K g ∂standardPointLaw d) -
      (1 - 2*∫ g, loss a K (cutoffTime K) g ∂standardPointLaw d)| ≤ 4/(d:ℝ)^6 := by
  have hp : 0 ≤ cutoffTime K := by have := h.pos;unfold cutoffTime;positivity
  have hi := (inc_lp a K).integrable (by norm_num)
  have hj := (loss_integrable a K hp).const_mul 2
  have hk := boundaryCost_integrable a K (cutoffTime K)
  have h1 := integral_mono hj ((integrable_const (1:ℝ)).sub hi)
    (fun g => (loss_bounds a K hp g).2.1)
  have h2 := integral_mono ((integrable_const (1:ℝ)).sub hi) (hj.add hk)
    (fun g => (loss_bounds a K hp g).2.2.1)
  simp only [Pi.sub_apply,Pi.add_apply,integral_sub (integrable_const _) hi,
    integral_add hj hk,integral_const,probReal_univ,one_smul,integral_const_mul] at h1 h2
  unfold Tail tail at ht
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ 4/(d:ℝ)^6 by positivity]

end EllipsoidFitting.CriticalCLT.Level.Joint
