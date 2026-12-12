import roadmap.ellipsoid_clt_offset_pilot

/-!
# Bounded differences for optimal empirical losses

The negative exponential moment of a function of independent rows factors
by successively integrating one row and using Hoeffding's lemma. This
applies to the optimum over arbitrary nonempty trial sets, even when
their infimum is not attained.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d j : ℕ}

/-! ## Exponential moments -/

private lemma interval_mgf {f : Ω → ℝ} {a : ℝ} (hf : AEMeasurable f μ)
    (hb : ∀ x, f x ∈ Icc (a-1) (a+1)) (t : ℝ) :
    (∫ x, exp (t * f x) ∂μ) ≤ exp (t * (∫ x, f x ∂μ) + t^2/2) := by
  have h := (hasSubgaussianMGF_of_mem_Icc hf (.of_forall hb)).mgf_le t
  rw [show a+1-(a-1) = 2 by ring] at h
  simp only [NNReal.coe_pow,NNReal.coe_div,coe_nnNorm,Real.norm_eq_abs] at h
  norm_num at h
  rw [Real.exp_add]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  unfold mgf
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [← Real.exp_add]; congr 1; ring)

abbrev iid (μ : Measure Ω) (j : ℕ) := Measure.pi fun _ : Fin j => μ

def unitDifferences (f : (Fin j → Ω) → ℝ) : Prop :=
  ∀ (i : Fin j) (x y : Fin j → Ω), (∀ k, k ≠ i → x k = y k) → f x ≤ f y + 1

private def prepend (p : Ω × (Fin j → Ω)) : Fin (j+1) → Ω :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => Ω) 0).symm p

private lemma prepend_zero (x : Ω) (v : Fin j → Ω) : prepend (x,v) 0 = x :=
  Fin.insertNth_apply_same (α := fun _ => Ω) 0 x v

private lemma prepend_succ (x : Ω) (v : Fin j → Ω) (i : Fin j) :
    prepend (x,v) i.succ = v i := by
  have h : prepend (x,v) (Fin.succAbove 0 i) = v i :=
    Fin.insertNth_apply_succAbove (α := fun _ => Ω) 0 x v i
  rwa [Fin.succAbove_zero] at h

private lemma prepend_m (j : ℕ) : Measurable (prepend (Ω := Ω) (j := j)) :=
  (MeasurableEquiv.piFinSuccAbove _ _).symm.measurable

private lemma integral_prepend {f : (Fin (j+1) → Ω) → ℝ} (hf : Integrable f (iid μ (j+1))) :
    (∫ v, f v ∂iid μ (j+1)) = ∫ x, ∫ v, f (prepend (x,v)) ∂iid μ j ∂μ ∧
      Integrable (fun x => ∫ v, f (prepend (x,v)) ∂iid μ j) μ := by
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (j+1) => μ) 0).symm _
  have hi : Integrable (fun p => f (prepend p)) (μ.prod (iid μ j)) :=
    hp.integrable_comp_of_integrable hf
  exact ⟨(hp.integral_comp' f).symm.trans (integral_prod _ hi),hi.integral_prod_left⟩

private lemma unitDifferences.tail {f : (Fin (j+1) → Ω) → ℝ} (h : unitDifferences f) (x : Ω) :
    unitDifferences (fun v : Fin j → Ω => f (prepend (x,v))) := by
  intro i v w hw
  refine h i.succ _ _ ?_
  intro k hk
  cases k using Fin.cases with
  | zero => rw [prepend_zero,prepend_zero]
  | succ k => rw [prepend_succ,prepend_succ,hw k (by exact fun he => hk (congrArg Fin.succ he))]

private lemma unitDifferences.head {f : (Fin (j+1) → Ω) → ℝ} (h : unitDifferences f)
    (hi : ∀ x, Integrable (fun v : Fin j → Ω => f (prepend (x,v))) (iid μ j)) (x y : Ω) :
    (∫ v, f (prepend (x,v)) ∂iid μ j) ≤ (∫ v, f (prepend (y,v)) ∂iid μ j) + 1 := by
  have hu (v : Fin j → Ω) : f (prepend (x,v)) ≤ f (prepend (y,v)) + 1 := by
    refine h 0 _ _ ?_
    intro k hk
    cases k using Fin.cases with
    | zero => exact (hk rfl).elim
    | succ k => rw [prepend_succ,prepend_succ]
  have hh := integral_mono (hi x) ((hi y).add (integrable_const 1)) hu
  simp only [Pi.add_apply] at hh
  rwa [integral_add (hi y) (integrable_const _),integral_const,probReal_univ,one_smul] at hh

private theorem unitDifferences.mgf_bound [Nonempty Ω] {f : (Fin j → Ω) → ℝ} {A : ℝ}
    (hf : Measurable f) (hb : ∀ v, f v ∈ Icc 0 A) (hd : unitDifferences f)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℝ) :
    (∫ v, exp (t * f v) ∂iid μ j) ≤
      exp (t * (∫ v, f v ∂iid μ j) + j*t^2/2) := by
  obtain ⟨a⟩ := ‹Nonempty Ω›
  induction j with
  | zero =>
    have he : f = fun _ => f (fun _ => a) := by
      funext v
      exact congrArg f (Subsingleton.elim _ _)
    rw [he]
    simp
  | succ j ih =>
    let g (x : Ω) (v : Fin j → Ω) := f (prepend (x,v))
    let u (x : Ω) := ∫ v, g x v ∂iid μ j
    have hg (x : Ω) : Measurable (g x) :=
      hf.comp ((prepend_m _).comp (measurable_const.prodMk measurable_id))
    have hi (x : Ω) : Integrable (g x) (iid μ j) :=
      Integrable.of_mem_Icc 0 A (hg x).aemeasurable (.of_forall fun _ => hb _)
    have hif : Integrable f (iid μ (j+1)) := Integrable.of_mem_Icc 0 A
      hf.aemeasurable (.of_forall hb)
    have hie : Integrable (fun v => exp (t*f v)) (iid μ (j+1)) :=
      integrable_exp_mul_of_mem_Icc hf.aemeasurable (.of_forall hb)
    obtain ⟨hm,hu⟩ := integral_prepend hif
    obtain ⟨he,he'⟩ := integral_prepend hie
    have hbound (x : Ω) : u x ∈ Icc (u a-1) (u a+1) :=
      ⟨sub_le_iff_le_add.mpr (hd.head hi a x),hd.head hi x a⟩
    have hui : Integrable (fun x => exp (t * u x)) μ :=
      integrable_exp_mul_of_mem_Icc hu.aemeasurable (.of_forall hbound)
    rw [hm,he]
    have hpoint (x : Ω) : (∫ v, exp (t*g x v) ∂iid μ j) ≤
        exp (t*u x) * exp (j*t^2/2) := by
      rw [← Real.exp_add]
      exact ih (hg x) (fun v => hb _) (hd.tail x)
    refine (integral_mono he' (hui.mul_const (exp (j*t^2/2))) hpoint).trans ?_
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right (interval_mgf hu.aemeasurable hbound t)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring

/-- Lower tail for any bounded measurable function whose value changes
by at most one when a single row changes. -/
theorem unitDifferences.lower_tail [Nonempty Ω] {f : (Fin j → Ω) → ℝ} {A : ℝ}
    (hd : unitDifferences f) (hf : Measurable f) (hb : ∀ v, f v ∈ Icc 0 A)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    (iid μ j).real {v | f v ≤ (∫ w, f w ∂iid μ j) - j*t} ≤ exp (-j*t^2/2) := by
  have hi : Integrable (fun v => exp (-t*f v)) (iid μ j) :=
    integrable_exp_mul_of_mem_Icc hf.aemeasurable (.of_forall hb)
  refine (measure_le_le_exp_mul_mgf _ (neg_nonpos.mpr ht) hi).trans ?_
  refine (mul_le_mul_of_nonneg_left (hd.mgf_bound hf hb μ (-t)) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-! ## Optimal bounded loss -/

private lemma totalLoss_change (z : Fin j → ℝ) (B : MatE d) :
    unitDifferences (fun Γ => totalLoss z Γ B) := by
  intro i x y h
  unfold totalLoss
  rw [← sub_le_iff_le_add',← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · have hu : loss (⟪x i,B⟫ + z i) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
    linarith only [hu,loss_nonneg (⟪y i,B⟫ + z i)]
  · intro k _ hk
    rw [h k hk,sub_self]
  · simp

theorem bestLoss_change {S : Set (MatE d)} (hS : S.Nonempty) (z : Fin j → ℝ) :
    unitDifferences (bestLoss S z) := by
  intro i x y h
  rw [← sub_le_iff_le_add]
  refine le_csInf (hS.image _) ?_
  rintro _ ⟨B,hB,rfl⟩
  exact sub_le_iff_le_add.mpr ((bestLoss_le hB x).trans (totalLoss_change z B i x y h))

theorem bestLoss_bounds {S : Set (MatE d)} (hS : S.Nonempty) (z : Fin j → ℝ)
    (Γ : Fin j → MatE d) : bestLoss S z Γ ∈ Icc 0 (j:ℝ) := by
  refine ⟨bestLoss_nonneg hS Γ,?_⟩
  obtain ⟨B,hB⟩ := hS
  refine (bestLoss_le hB Γ).trans ?_
  refine le_trans (b := ∑ _ : Fin j, (1:ℝ)) (Finset.sum_le_sum fun i _ => ?_) (by simp)
  exact sub_le_self _ (Real.exp_pos _).le

theorem bestLoss_lower_tail [Nonempty Ω] {S : Set (MatE d)} (hS : S.Nonempty)
    (z : Fin j → ℝ) {Z : Ω → MatE d} (hZ : Measurable Z)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t)
    (hj : 0 < j)
    (hmean : 2*t ≤ ∫ v, bestLoss S z (Z ∘ v) / (j:ℝ) ∂iid μ j) :
    (iid μ j).real {v | ∃ B ∈ S, totalLoss z (Z ∘ v) B ≤ j*t} ≤ exp (-j*t^2/2) := by
  let f (v : Fin j → Ω) := bestLoss S z (Z ∘ v)
  have hf : Measurable f := by
    unfold f
    exact (measurable_bestLoss hS).comp (show Measurable (fun v : Fin j → Ω => Z ∘ v) by fun_prop)
  have hd : unitDifferences f := by
    intro i x y h
    exact bestLoss_change hS z i (Z ∘ x) (Z ∘ y) fun k hk => congrArg Z (h k hk)
  refine (measureReal_mono ?_).trans
    (hd.lower_tail hf (fun v => bestLoss_bounds hS z (Z ∘ v)) μ ht)
  rintro v ⟨B,hB,h⟩
  change f v ≤ (∫ w, f w ∂iid μ j) - j*t
  refine ((bestLoss_le hB (Z ∘ v)).trans h).trans ?_
  rw [integral_div,le_div_iff₀ (by positivity : (0:ℝ) < j)] at hmean
  unfold f
  linarith

/-- A comparison of expected optima implies a uniform high-probability
loss bound for the new rows. The offset is fixed in both ensembles. -/
theorem transfer_loss [Nonempty Ω] {S : Set (MatE d)} (hS : S.Nonempty)
    (z : Fin j → ℝ) {Z : Ω → MatE d} (hZ : Measurable Z)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {η : ℝ}
    (hj : 0 < j)
    (hg : η^6/4 ≤ ∫ Γ, bestLoss S z Γ / (j:ℝ) ∂iid (stdGaussian (MatE d)) j)
    (hcomp : (∫ Γ, bestLoss S z Γ / (j:ℝ) ∂iid (stdGaussian (MatE d)) j) ≤
      (∫ v, bestLoss S z (Z ∘ v) / (j:ℝ) ∂iid μ j) + η^6/8) :
    (iid μ j).real {v | ∃ B ∈ S, totalLoss z (Z ∘ v) B ≤ j*(η^6/16)} ≤
      exp (-(j:ℝ)*η^12/512) := by
  refine (bestLoss_lower_tail hS z hZ μ (by positivity : 0 ≤ η^6/16) hj ?_).trans_eq ?_
  · linarith
  congr 1
  ring

end EllipsoidFitting.CriticalCLT.Offset
