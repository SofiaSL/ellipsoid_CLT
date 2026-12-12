import roadmap.ellipsoid_clt_joint_speed

/-! # Expected cost of exceptional probes on coupled rays -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed
open PilotWidth (pairLaw ProbePair)
variable {d j m : ℕ} {a b : ℝ}

open private Level.pairingSq Level.pairingSq_int from roadmap.ellipsoid_clt_level_exception
variable {t : ℝ} {K M : SectionCone (MatE d)}

def Sym (K : SectionCone (MatE d)) := ∀ x ∈ K, (toMat x).IsHermitian

private lemma arith (h : Large d) (ha : a ∈ Icc (3:ℝ) 5) :
    (1+a^2/(2*(d:ℝ))+(1+4^2/(2*(d:ℝ))))/(d:ℝ)^8+6/(d:ℝ)^18*(2*(d:ℝ)^8) ≤ 50/(d:ℝ)^8 := by
  have h1 : 5 ≤ (d:ℝ) := by exact_mod_cast h.dim
  have hD : 0 < (d:ℝ) := by linarith
  field_simp
  have ha2 : a^2 ≤ 25 := by nlinarith [ha.1,ha.2]
  nlinarith only [mul_le_mul_of_nonneg_right ha2 hD.le, h1,
    mul_le_mul_of_nonneg_right h1 hD.le,sq_nonneg (d:ℝ)]

set_option maxRecDepth 4096
private lemma slice {X : Type} [MeasurableSpace X] (s : ℝ → Set X)
    (hs : MeasurableSet {p : X × ℝ | p.1 ∈ s p.2}) (t : ℝ) : MeasurableSet (s t) :=
  hs.preimage (show Measurable (fun p : X => (p,t)) by fun_prop)

private lemma indicator_meas {X : Type} [MeasurableSpace X] (s : ℝ → Set X)
    (hs : MeasurableSet {p : X × ℝ | p.1 ∈ s p.2}) (c : ℝ) :
    Measurable (fun z : X × ℝ => (s z.2).indicator (fun _ => c) z.1) :=
  (measurable_const (a:=c)).indicator hs

lemma err_int (h : Large d) (ha : a ∈ Icc (3:ℝ) 5) (hK : Sym K) (hM : Sym M)
    (hc : Close K M) (ht : |t| ≤ log d^6) :
    Integrable (err a K M t) (pairLaw d) ∧
    (∫ p, err a K M t p ∂pairLaw d) ≤ 50/(d:ℝ)^8 := by
  obtain ⟨hi,hu⟩ := Level.pairingSq_int a K h.hd hK
  obtain ⟨hj,hv⟩ := Level.pairingSq_int 4 M h.hd hM
  have hm : MeasurableSet (miss K M t) := slice (miss K M) (miss_meas K M) t
  have hb := (integrable_const (μ:=pairLaw d) (2*(d:ℝ)^8)).indicator hm
  refine ⟨(((hi.fun_add hj).div_const ((d:ℝ)^8)).fun_add hb),?_⟩
  unfold err
  rw [integral_add ((hi.fun_add hj).div_const ((d:ℝ)^8)) hb, integral_div,integral_add hi hj,
    integral_indicator_const _ hm,smul_eq_mul]
  refine (add_le_add (div_le_div_of_nonneg_right (add_le_add hu hv) (by positivity))
    (mul_le_mul_of_nonneg_right (miss_tail K M h hc ht) (by positivity))).trans ?_
  exact arith h ha

def errorSum (a : ℝ) (K M : SectionCone (MatE d)) (z : ProbePair d × ℝ) :=
  err a K M z.2 z.1 + err a K M (-z.2) z.1

private lemma hg (b : ℝ) (N : SectionCone (MatE d)) : Continuous (Level.pairingSq b N) := by
  have h1 := continuous_rowVector (d:=d) b
  have h2 := N.continuous_proj
  change Continuous (fun p : ProbePair d => ⟪rowVector b p.1,N.proj p.2⟫^2)
  fun_prop

private lemma meas_aux {X : Type} [MeasurableSpace X] (s : ℝ → Set X)
    (hs : MeasurableSet {p : X × ℝ | p.1 ∈ s p.2}) (f g : X → ℝ) (hf : Measurable f)
    (hg : Measurable g) (D : ℝ) :
    let F := fun (t : ℝ) p => (f p + g p)/D + (s t).indicator (fun _ => 2*D) p
    Measurable (fun z : X × ℝ => F z.2 z.1 + F (-z.2) z.1) := by
  intro F
  have he : Measurable (fun z : X × ℝ => F z.2 z.1) :=
    (((hf.add hg).comp measurable_fst).div_const D).add (indicator_meas s hs _)
  exact he.add (he.comp (show Measurable (fun z : X × ℝ => (z.1,-z.2)) by fun_prop))

lemma sum_meas (a : ℝ) (K M : SectionCone (MatE d)) : Measurable (errorSum a K M) :=
  meas_aux (miss K M) (miss_meas K M) _ _ (hg a K).measurable (hg 4 M).measurable ((d:ℝ)^8)

lemma sum_int (h : Large d) (ha : a ∈ Icc (3:ℝ) 5) (hK : Sym K) (hM : Sym M)
    (hc : Close K M) :
    let ν := volume.restrict (Ioc (0:ℝ) (log d^6))
    Integrable (errorSum a K M) ((pairLaw d).prod ν) ∧
    (∫ z, errorSum a K M z ∂(pairLaw d).prod ν) ≤ 100/(d:ℝ)^7 := by
  intro ν
  have hf := (sum_meas a K M).aestronglyMeasurable (μ:=(pairLaw d).prod ν)
  have hi : ∀ᵐ t ∂ν, Integrable (fun p => errorSum a K M (p,t)) (pairLaw d) ∧
      (∫ p, errorSum a K M (p,t) ∂pairLaw d) ≤ 100/(d:ℝ)^8 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 : |t| ≤ log d^6 := by rw [abs_of_pos ht.1];exact ht.2
    obtain ⟨hx,hx'⟩ := err_int h ha hK hM hc h1
    obtain ⟨hy,hy'⟩ := err_int h ha hK hM hc (by rw [abs_neg];exact h1 : |-t| ≤ log d^6)
    refine ⟨hx.fun_add hy,?_⟩
    unfold errorSum
    rw [integral_add hx hy]
    exact (add_le_add hx' hy').trans_eq (by ring)
  have hn (z : ProbePair d × ℝ) : 0 ≤ errorSum a K M z :=
    add_nonneg (err_nonneg _ _ _ _ _) (err_nonneg _ _ _ _ _)
  have hb := integrable_const (μ:=ν) (100/(d:ℝ)^8)
  have hj := hb.mono_nonneg ((sum_meas a K M).stronglyMeasurable.integral_prod_left' (μ:=pairLaw d)).aestronglyMeasurable
    (.of_forall fun t => integral_nonneg fun p => hn (p,t)) (hi.mono fun _ ht => ht.2)
  have hu : Integrable (errorSum a K M) ((pairLaw d).prod ν) := by
    refine (integrable_prod_iff' hf).mpr ⟨hi.mono fun _ ht => ht.1,?_⟩
    simp_rw [Real.norm_of_nonneg (hn _)]
    exact hj
  refine ⟨hu,?_⟩
  rw [integral_prod_symm _ hu]
  apply (integral_mono_ae hj hb (hi.mono fun _ ht => ht.2)).trans
  unfold ν
  rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left (by have := h.pos;positivity),smul_eq_mul]
  have := h.hd
  field_simp
  exact h.pow (by decide)

end EllipsoidFitting.CriticalCLT.Level.Joint
