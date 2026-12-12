import roadmap.ellipsoid_clt_offset_concentration
import tighter.efron_stein

/-!
# Reduction to the comparison of one weighted row

Smooth the optimum over any finite trial set by a log-sum-exp. Under
a uniform comparison for one row with arbitrary deterministic weights,
a hybrid argument controls the expected optimum for the whole sample.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow

variable {d j : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-! ## Deterministic smoothing -/

def smooth {I : Type*} [Fintype I] (β : ℝ) (u : I → ℝ) : ℝ :=
  -log (∑ i, exp (-β * u i)) / β

private theorem smooth_le {I : Type*} [Fintype I] {β : ℝ} (hβ : 0 < β)
    (u : I → ℝ) (i : I) : smooth β u ≤ u i := by
  have h := Real.log_le_log (Real.exp_pos (-β * u i)) (Finset.single_le_sum
    (f := fun i => exp (-β * u i)) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i))
  rw [Real.log_exp] at h
  rw [smooth,div_le_iff₀ hβ]
  linarith

private theorem le_smooth {I : Type*} [Fintype I] [Nonempty I] {β a : ℝ}
    (hβ : 0 < β) (u : I → ℝ) (hu : ∀ i, a ≤ u i) :
    a - log (Fintype.card I) / β ≤ smooth β u := by
  have hp : 0 < ∑ i, exp (-β * u i) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hs : ∑ i, exp (-β * u i) ≤ (Fintype.card I:ℝ) * exp (-β*a) := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hu i) (neg_nonpos.mpr hβ.le))).trans_eq ?_
    simp
  have h := Real.log_le_log hp hs
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at h
  rw [smooth,le_div_iff₀ hβ,sub_mul,div_mul_cancel₀ _ hβ.ne']
  linarith

variable {S : Set (MatE d)} [Fintype S] {z : Fin j → ℝ} {β : ℝ}

def smoothLoss (S : Set (MatE d)) [Fintype S] (β : ℝ) (z : Fin j → ℝ)
    (Γ : Fin j → MatE d) := smooth β fun B : S => totalLoss z Γ B

def weightedRow (β r : ℝ) (w : S → ℝ) (G : MatE d) :=
  smooth β fun B : S => w B + loss (⟪G,B.val⟫ + r)

theorem smoothLoss_le (hS : S.Nonempty) (hβ : 0 < β) (Γ : Fin j → MatE d) :
    smoothLoss S β z Γ ≤ bestLoss S z Γ := by
  refine le_csInf (hS.image _) ?_
  rintro _ ⟨B,hB,rfl⟩
  exact smooth_le hβ (fun B : S => totalLoss z Γ B) ⟨B,hB⟩

theorem le_smoothLoss (hS : S.Nonempty) (hβ : 0 < β) (Γ : Fin j → MatE d) :
    bestLoss S z Γ - log (Fintype.card S) / β ≤ smoothLoss S β z Γ := by
  have := hS.to_subtype
  exact le_smooth hβ _ fun B => bestLoss_le B.property Γ

private theorem smoothLoss_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    (hS : S.Nonempty) (hβ : 0 < β) {f : Ω → Fin j → MatE d} (hf : Measurable f) :
    Integrable (fun x => smoothLoss S β z (f x)) μ := by
  refine Integrable.of_mem_Icc (-(log (Fintype.card S) / β)) (j:ℝ) ?_ (.of_forall fun x => ?_)
  · unfold smoothLoss smooth totalLoss loss
    fun_prop
  exact ⟨(neg_le_sub_iff_le_add.mpr (by linarith [bestLoss_nonneg (z := z) hS (f x)])).trans
    (le_smoothLoss hS hβ _), (smoothLoss_le hS hβ _).trans (bestLoss_bounds hS z _).2⟩

/-- The deterministic competing costs `w` stand for all rows other than
the one being replaced. -/
def OneRowComparison (S : Set (MatE d)) [Fintype S] (β e : ℝ)
    (μ : Measure Ω) (Z : Ω → MatE d) : Prop :=
  ∀ r : ℝ, ∀ w : S → ℝ,
    (∫ g, weightedRow β r w g ∂stdGaussian (MatE d)) ≤
      (∫ x, weightedRow β r w (Z x) ∂μ) + e

private def otherRows (S : Set (MatE d)) (i : Fin j) (z : Fin j → ℝ)
    (Γ : Fin j → MatE d) (B : S) :=
  ∑ k ∈ Finset.univ.erase i, loss (⟪Γ k,B.val⟫ + z k)

private lemma smoothLoss_update (i : Fin j) (Γ : Fin j → MatE d) (G : MatE d) :
    smoothLoss S β z (Function.update Γ i G) =
      weightedRow β (z i) (otherRows S i z Γ) G := by
  unfold smoothLoss weightedRow
  refine congrArg (smooth β) ?_
  funext B
  unfold totalLoss otherRows
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),Function.update_self]
  refine congrArg (fun x => x + loss (⟪G,B.val⟫ + z i)) ?_
  exact Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]


/-! ## One-row replacements -/

private abbrev joint (μ : Measure Ω) (d : ℕ) := (stdGaussian (MatE d)).prod μ
private abbrev sample (d j : ℕ) (Ω : Type*) := Fin j → MatE d × Ω

private def blend (Z : Ω → MatE d) (k : ℕ) (x : sample d j Ω) (i : Fin j) :=
  if i.val < k then Z (x i).2 else (x i).1

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → MatE d} {e : ℝ}

private lemma measurable_blend (hZ : Measurable Z) (k : ℕ) :
    Measurable (blend (j := j) Z k) := by
  refine Measurable.of_eval fun i => ?_
  unfold blend
  split <;> fun_prop

omit [MeasurableSpace Ω] in
private lemma update_blend (Z : Ω → MatE d) (i : Fin j) (x : sample d j Ω) (y : MatE d × Ω) :
    blend Z i.val (Function.update x i y) = Function.update (blend Z i.val x) i y.1 ∧
    blend Z (i.val+1) (Function.update x i y) = Function.update (blend Z i.val x) i (Z y.2) := by
  constructor
  · funext k
    by_cases h : k = i
    · simp [blend,h]
    simp [blend,Function.update_of_ne h]
  funext k
  by_cases h : k = i
  · simp [blend,h]
  have hh : k.val < i.val+1 ↔ k.val < i.val := by omega
  simp [blend,Function.update_of_ne h,hh]

private lemma oneRow (hc : OneRowComparison S β e μ Z)
    (z : Fin j → ℝ) (i : Fin j) (x : sample d j Ω) :
    (∫ y, smoothLoss S β z (blend Z i.val (Function.update x i y)) ∂joint μ d) ≤
      (∫ y, smoothLoss S β z (blend Z (i.val+1) (Function.update x i y)) ∂joint μ d) + e := by
  simp_rw [fun y => (update_blend Z i x y).1,fun y => (update_blend Z i x y).2,
    smoothLoss_update]
  let w := otherRows S i z (blend Z i.val x)
  unfold joint
  rw [integral_fun_fst (weightedRow β (z i) w),
    integral_fun_snd (fun y => weightedRow β (z i) w (Z y)),probReal_univ,probReal_univ,
    one_smul,one_smul]
  exact hc (z i) w

private lemma blend_step (hS : S.Nonempty) (hβ : 0 < β) (hZ : Measurable Z)
    (hc : OneRowComparison S β e μ Z) (z : Fin j → ℝ) (i : Fin j) :
    (∫ x, smoothLoss S β z (blend Z i.val x) ∂iid (joint μ d) j) ≤
      (∫ x, smoothLoss S β z (blend Z (i.val+1) x) ∂iid (joint μ d) j) + e := by
  let ν := iid (joint μ d) j
  let f (k : ℕ) (x : sample d j Ω) := smoothLoss S β z (blend Z k x)
  have hi (k : ℕ) : Integrable (f k) ν :=
    smoothLoss_integrable hS hβ (measurable_blend hZ k)
  have hm : Measurable (fun p : sample d j Ω × (MatE d × Ω) => Function.update p.1 i p.2) := by
    refine Measurable.of_eval fun k => ?_
    by_cases h : k = i
    · simp [h]; exact measurable_snd
    simp only [Function.update_of_ne h]
    fun_prop
  have hprod (k : ℕ) :
      Integrable (fun p => f k (Function.update p.1 i p.2)) (ν.prod (joint μ d)) :=
    smoothLoss_integrable hS hβ ((measurable_blend hZ k).comp hm)
  let g (k : ℕ) (x : sample d j Ω) := ∫ y, f k (Function.update x i y) ∂joint μ d
  have hg (k : ℕ) : Integrable (g k) ν := (hprod k).integral_prod_left
  have hh (k : ℕ) : (∫ x, f k x ∂ν) = ∫ x, g k x ∂ν :=
    integral_pi_update (fun _ : Fin j => joint μ d) i (hi k)
  change (∫ x, f i.val x ∂ν) ≤ (∫ x, f (i.val+1) x ∂ν) + e
  rw [hh,hh]
  have hu := integral_mono (hg i.val) ((hg (i.val+1)).add (integrable_const e))
    (oneRow hc z i)
  simp only [Pi.add_apply] at hu
  rwa [integral_add (hg _) (integrable_const _),integral_const,probReal_univ,one_smul] at hu

private lemma blend_bound (hS : S.Nonempty) (hβ : 0 < β) (hZ : Measurable Z)
    (hc : OneRowComparison S β e μ Z) (z : Fin j → ℝ) (k : ℕ) (hk : k ≤ j) :
    (∫ x, smoothLoss S β z (blend Z 0 x) ∂iid (joint μ d) j) ≤
      (∫ x, smoothLoss S β z (blend Z k x) ∂iid (joint μ d) j) + k*e := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := blend_step hS hβ hZ hc z ⟨k,hk⟩
    simp only [Nat.cast_succ,add_mul,one_mul]
    linarith only [h,ih (by omega)]

private lemma smoothLoss_measurable :
    Measurable (smoothLoss S β z) := by
  unfold smoothLoss smooth totalLoss loss
  fun_prop

private lemma preserving_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {ρ : Measure Y} {f : X → Y} {g : Y → ℝ}
    (hp : MeasurePreserving f ν ρ) (hg : AEStronglyMeasurable g ρ) :
    (∫ y, g y ∂ρ) = ∫ x, g (f x) ∂ν := by
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable (by rwa [hp.map_eq])]

/-- The same one-row error suffices for every coordinate. -/
theorem smoothLoss_comparison (hS : S.Nonempty) (hβ : 0 < β) (hZ : Measurable Z)
    (hc : OneRowComparison S β e μ Z) (z : Fin j → ℝ) :
    (∫ Γ, smoothLoss S β z Γ ∂iid (stdGaussian (MatE d)) j) ≤
      (∫ v, smoothLoss S β z (Z ∘ v) ∂iid μ j) + j*e := by
  have hg := measurePreserving_pi (fun _ : Fin j => joint μ d)
    (fun _ => stdGaussian (MatE d)) (f := fun _ => Prod.fst) (fun _ => measurePreserving_fst)
  have hv := measurePreserving_pi (fun _ : Fin j => joint μ d)
    (fun _ => μ) (f := fun _ => Prod.snd) (fun _ => measurePreserving_snd)
  have hm : AEStronglyMeasurable (fun v : Fin j → Ω => smoothLoss S β z (Z ∘ v)) (iid μ j) :=
    (smoothLoss_measurable.comp (show Measurable (fun v : Fin j → Ω => Z ∘ v) by
      fun_prop)).aestronglyMeasurable
  have h0 : blend (j := j) Z 0 = (fun x i => (x i).1) := by
    funext x i
    simp [blend]
  have hj : blend (j := j) Z j = (fun x => Z ∘ fun i => (x i).2) := by
    funext x i
    simp [blend]
  rw [preserving_integral (g := smoothLoss S β z) hg smoothLoss_measurable.aestronglyMeasurable,
    preserving_integral hv hm]
  have h := blend_bound hS hβ hZ hc z j le_rfl
  rw [h0,hj] at h
  exact h


/-! ## Back to the hard optimum -/

theorem bestLoss_comparison (hS : S.Nonempty) (hβ : 0 < β) (hZ : Measurable Z)
    (hc : OneRowComparison S β e μ Z) (z : Fin j → ℝ) (hj : 0 < j) {a : ℝ}
    (ha : log (Fintype.card S) ≤ j * a * β) :
    (∫ Γ, bestLoss S z Γ / (j:ℝ) ∂iid (stdGaussian (MatE d)) j) ≤
      (∫ v, bestLoss S z (Z ∘ v) / (j:ℝ) ∂iid μ j) + e + a := by
  let ν := iid (stdGaussian (MatE d)) j
  have hg : Integrable (bestLoss S z) ν := integrable_bestLoss hS
  have hf : Measurable (fun v : Fin j → Ω => Z ∘ v) := by fun_prop
  have hv : Integrable (fun v => bestLoss S z (Z ∘ v)) (iid μ j) :=
    Integrable.of_mem_Icc 0 (j:ℝ) ((measurable_bestLoss hS).comp hf).aemeasurable
      (.of_forall fun v => bestLoss_bounds hS z _)
  have hg' : Integrable (smoothLoss S β z) ν := smoothLoss_integrable hS hβ measurable_id
  have hv' : Integrable (fun v => smoothLoss S β z (Z ∘ v)) (iid μ j) :=
    smoothLoss_integrable hS hβ hf
  have hu := integral_mono (hg.sub (integrable_const (log (Fintype.card S) / β))) hg'
    (le_smoothLoss hS hβ)
  have hl := integral_mono hv' hv (fun v => smoothLoss_le hS hβ (Z ∘ v))
  simp only [Pi.sub_apply] at hu
  rw [integral_sub hg (integrable_const _),integral_const,probReal_univ,one_smul] at hu
  rw [integral_div,integral_div,div_le_iff₀ (by positivity : (0:ℝ) < j),add_mul,add_mul,
    div_mul_cancel₀ _ (by positivity : (j:ℝ) ≠ 0)]
  unfold ν at hu
  linarith only [hu,hl,(div_le_iff₀ hβ).mpr ha,smoothLoss_comparison hS hβ hZ hc z]

/-- A conditional probability bound for the original independent rows.
The only distributional input is comparison with one weighted row. -/
theorem oneRow_loss_tail [Nonempty Ω] (hS : S.Nonempty) (hβ : 0 < β) (hZ : Measurable Z)
    (hc : OneRowComparison S β e μ Z) (z : Fin j → ℝ) (hj : 0 < j) {η : ℝ}
    (hg : η^6/4 ≤ ∫ Γ, bestLoss S z Γ / (j:ℝ) ∂iid (stdGaussian (MatE d)) j)
    (he : e ≤ η^6/16) (ha : log (Fintype.card S) ≤ j * (η^6/16) * β) :
    (iid μ j).real {v | ∃ B ∈ S, totalLoss z (Z ∘ v) B ≤ j*(η^6/16)} ≤
      exp (-(j:ℝ)*η^12/512) := by
  refine transfer_loss hS z hZ μ hj hg ?_
  linarith only [he,bestLoss_comparison hS hβ hZ hc z hj ha]

end EllipsoidFitting.CriticalCLT.Offset
