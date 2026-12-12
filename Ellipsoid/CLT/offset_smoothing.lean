import Ellipsoid.CLT.offset_concentration
import Ellipsoid.Library.tighter.efron_stein

/-! # Reduction to the simultaneous comparison of smoothed losses -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow

variable {d j : ℕ} {Ω : Type*} [MeasurableSpace Ω]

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

theorem smooth_abs {I : Type*} [Fintype I] [Nonempty I] {β : ℝ} (hβ : 0 < β) {u : I → ℝ} {M : ℝ}
    (h : ∀ i, |u i| ≤ M) :
    |smooth β u| ≤ M + log (Fintype.card I) / β := by
  apply abs_le.mpr
  constructor
  · rw [neg_add]
    exact le_smooth hβ u fun i => (abs_le.mp (h i)).1
  · classical
    let i := Classical.arbitrary I
    exact ((smooth_le hβ u i).trans (abs_le.mp (h i)).2).trans
      (le_add_of_nonneg_right (div_nonneg (log_natCast_nonneg _) hβ.le))

theorem smooth_contDiff {I : Type*} [Fintype I] [Nonempty I] (β : ℝ) : ContDiff ℝ 1 (smooth (I:=I) β) := by
  have h : ContDiff ℝ 1 (fun u : I → ℝ => ∑ i, exp (-β * u i)) := by fun_prop
  exact (h.log (fun _ => ne_of_gt (Finset.sum_pos (fun _ _ => exp_pos _)
    Finset.univ_nonempty))).neg.div_const _

variable {S : Set (MatE d)} [Fintype S] {z : Fin j → ℝ} {β : ℝ}

def smoothLoss (S : Set (MatE d)) [Fintype S] (β : ℝ) (z : Fin j → ℝ)
    (Γ : Fin j → MatE d) := smooth β fun B : S => totalLoss z Γ B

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

/-- Compare all rows simultaneously. The same error per row holds for any
deterministic shift vector, including a shift obtained by conditioning. -/
def RowComparison (S : Set (MatE d)) [Fintype S] (β e : ℝ)
    (μ : Measure Ω) (Z : Ω → MatE d) : Prop :=
  ∀ {j : ℕ} (z : Fin j → ℝ),
    (∫ Γ, smoothLoss S β z Γ ∂iid (stdGaussian (MatE d)) j) ≤
      (∫ v, smoothLoss S β z (Z ∘ v) ∂iid μ j) + j*e

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → MatE d} {e : ℝ}

theorem bestLoss_comparison (hS : S.Nonempty) (hβ : 0 < β) (hZ : Measurable Z)
    (hc : RowComparison S β e μ Z) (z : Fin j → ℝ) (hj : 0 < j) {a : ℝ}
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
  linarith only [hu,hl,(div_le_iff₀ hβ).mpr ha,hc z]

/-- A conditional probability bound for the original independent rows.
The only distributional input is the simultaneous comparison. -/
theorem rows_loss_tail [Nonempty Ω] (hS : S.Nonempty) (hβ : 0 < β) (hZ : Measurable Z)
    (hc : RowComparison S β e μ Z) (z : Fin j → ℝ) (hj : 0 < j) {η : ℝ}
    (hg : η^6/4 ≤ ∫ Γ, bestLoss S z Γ / (j:ℝ) ∂iid (stdGaussian (MatE d)) j)
    (he : e ≤ η^6/16) (ha : log (Fintype.card S) ≤ j * (η^6/16) * β) :
    (iid μ j).real {v | ∃ B ∈ S, totalLoss z (Z ∘ v) B ≤ j*(η^6/16)} ≤
      exp (-(j:ℝ)*η^12/512) := by
  refine transfer_loss hS z hZ μ hj hg ?_
  linarith only [he,bestLoss_comparison hS hβ hZ hc z hj ha]

end EllipsoidFitting.CriticalCLT.Offset
