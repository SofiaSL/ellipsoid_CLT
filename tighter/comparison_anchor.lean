import Mathlib
import tighter.model_bridge
import tighter.chi_square_norm
import tighter.comparison_conditional

/-!
# Discharging `KSAnchorMean` (actual features) and the integrability side conditions

For standard Gaussian points `g ∼ stdGaussianSample d n` and `Wᵢ = (gᵢgᵢᵀ - I)/√d`:

* `frobPair_quadFeature_one`: `⟨W(g), I⟩ = (‖g‖² - d)/√d`;
* `integral_chiSq_sub_sq`: `E(‖g‖² - d)² = 2d` (from A05's `integral_chiSq`, `integral_chiSq_sq`);
* `integral_objF_anchor`: `E F_W(I, 0; β) = 1 + 2β` (the KS anchor value, `n, d ≥ 1`);
* `memLp_objF_anchor`: `F_W(I, 0; β) ∈ L²`;
* `iInf_eq_iInf_dense`: an infimum of a continuous function over a separable space equals the
  infimum over a countable dense subset;
* `measurable_barrierPhi_std`: `g ↦ Φ_W(R_d°, B₊; β, γ)` is measurable (countable infimum of
  continuous functions of `g`);
* `memLp_barrierPhi_std`: `Φ_W(R_d°, B₊; β, γ) ∈ L²` (since `0 ≤ Φ ≤ F_W(I, 0; β)`).

Corollary: `fit_prob_le_decoupled_std`, the decoupled UNSAT assembly on the actual model with the
anchor, integrability and `L²` hypotheses removed. Remaining named hypotheses: `KSMeanBound`,
`KSVarianceW`, `KSRidgeSmallBall`.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

variable {d n : ℕ}

/-! ### The anchor value -/

theorem frobPair_quadFeature_one (g : Fin d → ℝ) :
    frobPair (quadFeature g) (1 : SqMat d) = (Real.sqrt d)⁻¹ * (chiSq d g - d) := by
  rw [frobPair_quadFeature, one_mulVec, trace_one, Fintype.card_fin]
  congr 2
  simp [chiSq, dotProduct, sq]

theorem stdGaussianPoint_eq_pi (d : ℕ) : stdGaussianPoint d = stdGaussianPi d := rfl

theorem integrable_chiSq_sub_pow (d k : ℕ) :
    Integrable (fun g => (chiSq d g - d) ^ k) (stdGaussianPi d) := by
  have : (fun g => (chiSq d g - d) ^ k) =
      fun g => ∑ j ∈ range (k + 1), chiSq d g ^ j * (-(d : ℝ)) ^ (k - j) * (k.choose j) := by
    funext g; rw [sub_eq_add_neg, add_pow]
  rw [this]
  exact integrable_finsetSum _ fun j _ =>
    ((integrable_chiSq_pow d j).mul_const _).mul_const _

/-- `E(‖g‖² - d)² = 2d`. -/
theorem integral_chiSq_sub_sq (d : ℕ) :
    ∫ g, (chiSq d g - d) ^ 2 ∂stdGaussianPi d = 2 * d := by
  have e : (fun g => (chiSq d g - d) ^ 2) =
      fun g => chiSq d g ^ 2 - 2 * d * chiSq d g + (d : ℝ) ^ 2 := by funext g; ring
  have i2 := integrable_chiSq_pow d 2
  have i1 : Integrable (fun g => 2 * (d : ℝ) * chiSq d g) (stdGaussianPi d) :=
    ((integrable_chiSq_pow d 1).const_mul (2 * (d : ℝ))).congr (by simp)
  rw [e, integral_add (f := fun g => chiSq d g ^ 2 - 2 * d * chiSq d g) (g := fun _ => (d : ℝ) ^ 2)
      (i2.sub i1) (integrable_const _),
    integral_sub (f := fun g => chiSq d g ^ 2) (g := fun g => 2 * (d : ℝ) * chiSq d g) i2 i1,
    integral_const_mul, integral_chiSq_sq, integral_chiSq]
  simp; ring

/-- The marginal of a coordinate of the sample. -/
theorem integral_comp_eval_std (i : Fin n) (f : (Fin d → ℝ) → ℝ)
    (hf : AEStronglyMeasurable f (stdGaussianPi d)) :
    ∫ g, f (g i) ∂stdGaussianSample d n = ∫ x, f x ∂stdGaussianPi d := by
  have hmp : MeasurePreserving (Function.eval i) (stdGaussianSample d n) (stdGaussianPi d) :=
    measurePreserving_eval (fun _ : Fin n => stdGaussianPoint d) i
  rw [← hmp.map_eq] at hf ⊢
  exact (integral_map (measurable_pi_apply i).aemeasurable hf).symm

/-- The anchor objective as an explicit function of the sample. -/
theorem objF_anchor_eq (hd : 0 < d) (g : Fin n → Fin d → ℝ) (β : ℝ) :
    objF frobPair frobRidge (fun i => quadFeature (g i)) β 1 0 =
      (1 / (2 * n)) * ∑ i, (chiSq d (g i) - d) ^ 2 / d + 2 * β := by
  unfold objF
  rw [frobRidge_one hd]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  congr 1
  · congr 1; apply sum_congr rfl; intro i _
    rw [frobPair_quadFeature_one, zero_sub, neg_sq, mul_pow, inv_pow,
      Real.sq_sqrt hd'.le]
    field_simp
  · ring

theorem integrable_chiSq_comp (i : Fin n) (k : ℕ) :
    Integrable (fun g : Fin n → Fin d → ℝ => (chiSq d (g i) - d) ^ k) (stdGaussianSample d n) := by
  have hmp : MeasurePreserving (Function.eval i) (stdGaussianSample d n) (stdGaussianPi d) :=
    measurePreserving_eval (fun _ : Fin n => stdGaussianPoint d) i
  exact hmp.integrable_comp_of_integrable (integrable_chiSq_sub_pow d k)

/-- `KSAnchorMean`, actual side: `E F_W(I, 0; β) = 1 + 2β`. -/
theorem integral_objF_anchor (hd : 0 < d) (hn : 0 < n) (β : ℝ) :
    ∫ g, objF frobPair frobRidge (fun i => quadFeature (g i)) β 1 0 ∂stdGaussianSample d n =
      1 + 2 * β := by
  simp_rw [objF_anchor_eq hd]
  have hint : ∀ i : Fin n, Integrable
      (fun g : Fin n → Fin d → ℝ => (chiSq d (g i) - d) ^ 2 / d) (stdGaussianSample d n) :=
    fun i => (integrable_chiSq_comp i 2).div_const _
  rw [integral_add ((integrable_finsetSum _ fun i _ => hint i).const_mul _) (integrable_const _),
    integral_const_mul, integral_finsetSum _ fun i _ => hint i]
  have hmeas : AEStronglyMeasurable (fun x : Fin d → ℝ => (chiSq d x - d) ^ 2 / d)
      (stdGaussianPi d) := ((integrable_chiSq_sub_pow d 2).div_const _).1
  have : ∀ i : Fin n, ∫ g, (chiSq d (g i) - d) ^ 2 / d ∂stdGaussianSample d n = 2 := by
    intro i
    rw [integral_comp_eval_std i (fun x => (chiSq d x - d) ^ 2 / d) hmeas, integral_div,
      integral_chiSq_sub_sq]
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const,
    probReal_univ, one_smul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- `F_W(I, 0; β) ∈ L²`. -/
theorem memLp_objF_anchor (hd : 0 < d) (β : ℝ) :
    MemLp (fun g : Fin n → Fin d → ℝ => objF frobPair frobRidge (fun i => quadFeature (g i)) β 1 0)
      2 (stdGaussianSample d n) := by
  have e : (fun g : Fin n → Fin d → ℝ => objF frobPair frobRidge (fun i => quadFeature (g i)) β 1 0)
      = fun g => (1 / (2 * (n : ℝ))) * ∑ i, (chiSq d (g i) - d) ^ 2 / d + 2 * β :=
    funext fun g => objF_anchor_eq hd g β
  rw [e]
  have hi : ∀ i : Fin n, MemLp (fun g : Fin n → Fin d → ℝ => (chiSq d (g i) - d) ^ 2 / d) 2
      (stdGaussianSample d n) := by
    intro i
    have hm : AEStronglyMeasurable (fun g : Fin n → Fin d → ℝ => (chiSq d (g i) - d) ^ 2 / d)
        (stdGaussianSample d n) := ((integrable_chiSq_comp i 2).div_const _).1
    rw [memLp_two_iff_integrable_sq hm]
    have : (fun g : Fin n → Fin d → ℝ => ((chiSq d (g i) - d) ^ 2 / d) ^ 2) =
        fun g => (chiSq d (g i) - d) ^ 4 / (d : ℝ) ^ 2 := by funext g; ring
    rw [this]
    exact (integrable_chiSq_comp i 4).div_const _
  have hsum : MemLp (fun g : Fin n → Fin d → ℝ => ∑ i, (chiSq d (g i) - d) ^ 2 / d) 2
      (stdGaussianSample d n) := memLp_finsetSum _ fun i _ => hi i
  exact (hsum.const_mul _).add (memLp_const _)

/-! ### Measurability of the barrier objective -/

/-- Infimum over a countable dense subset. -/
theorem iInf_eq_iInf_dense {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    (hb : BddBelow (Set.range f)) {S : Set X} (hS : Dense S) [Nonempty S] :
    ⨅ x, f x = ⨅ s : S, f s := by
  have hbS : BddBelow (Set.range fun s : S => f s) := by
    obtain ⟨m, hm⟩ := hb
    exact ⟨m, by rintro _ ⟨s, rfl⟩; exact hm ⟨s, rfl⟩⟩
  have hX : Nonempty X := ⟨(Classical.arbitrary S).1⟩
  apply le_antisymm
  · exact le_ciInf fun s => ciInf_le hb s.1
  · refine le_ciInf fun x => ?_
    have hC : IsClosed {y | (⨅ s : S, f s) ≤ f y} := isClosed_le continuous_const hf
    have hsub : S ⊆ {y | (⨅ s : S, f s) ≤ f y} := fun s hs => ciInf_le hbS ⟨s, hs⟩
    have := closure_minimal hsub hC
    rw [hS.closure_eq] at this
    exact this (Set.mem_univ x)

theorem continuousOn_logDetBarrier :
    ContinuousOn (logDetBarrier : SqMat d → ℝ) (traceDomain d) := by
  intro R hR
  apply ContinuousAt.continuousWithinAt
  unfold logDetBarrier
  have hdet : Continuous fun R : SqMat d => R.det := continuous_id.matrix_det
  exact ((Real.continuousAt_log (hR.1.det_pos.ne')).comp hdet.continuousAt).neg

theorem continuous_frobPair_left (R : SqMat d) : Continuous fun z : SqMat d => frobPair z R := by
  simp only [frobPair_apply]; fun_prop

theorem continuous_frobPair_right (z : SqMat d) : Continuous fun R : SqMat d => frobPair z R := by
  simp only [frobPair_apply]; fun_prop

theorem continuous_frobRidge : Continuous (frobRidge : SqMat d → ℝ) := by
  unfold frobRidge; fun_prop

theorem continuous_quadFeature : Continuous (quadFeature : (Fin d → ℝ) → SqMat d) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [quadFeature, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul]
  fun_prop

instance secondCountable_sqMat : SecondCountableTopology (SqMat d) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))

/-- The integrand of the barrier objective, as a function of `(g, (R, b))`. -/
noncomputable def anchorIntegrand (β γ : ℝ) (g : Fin n → Fin d → ℝ) (p : traceDomain d × ℝ) : ℝ :=
  objF frobPair frobRidge (fun i => quadFeature (g i)) β p.1 p.2 + γ * logDetBarrier (p.1 : SqMat d)

theorem continuous_anchorIntegrand_param (β γ : ℝ) (g : Fin n → Fin d → ℝ) :
    Continuous (anchorIntegrand β γ g) := by
  have hB : Continuous fun p : traceDomain d × ℝ => logDetBarrier (p.1 : SqMat d) :=
    (continuousOn_iff_continuous_domRestrict.1 continuousOn_logDetBarrier).comp continuous_fst
  have hθ : Continuous fun p : traceDomain d × ℝ => (p.1 : SqMat d) :=
    continuous_subtype_val.comp continuous_fst
  have hs : Continuous fun p : traceDomain d × ℝ =>
      ∑ i, (p.2 - frobPair (quadFeature (g i)) (p.1 : SqMat d)) ^ 2 :=
    continuous_finsetSum _ fun i _ =>
      (continuous_snd.sub ((continuous_frobPair_right _).comp hθ)).pow 2
  have hr : Continuous fun p : traceDomain d × ℝ => frobRidge (p.1 : SqMat d) :=
    continuous_frobRidge.comp hθ
  show Continuous fun p : traceDomain d × ℝ =>
    (1 / (2 * (n : ℝ))) * ∑ i, (p.2 - frobPair (quadFeature (g i)) (p.1 : SqMat d)) ^ 2 +
      β * (frobRidge (p.1 : SqMat d) + p.2 ^ 2) + γ * logDetBarrier (p.1 : SqMat d)
  exact ((continuous_const.mul hs).add (continuous_const.mul (hr.add (continuous_snd.pow 2)))).add
    (continuous_const.mul hB)

theorem continuous_anchorIntegrand_sample (β γ : ℝ) (p : traceDomain d × ℝ) :
    Continuous fun g : Fin n → Fin d → ℝ => anchorIntegrand β γ g p := by
  have hs : Continuous fun g : Fin n → Fin d → ℝ =>
      ∑ i, (p.2 - frobPair (quadFeature (g i)) (p.1 : SqMat d)) ^ 2 :=
    continuous_finsetSum _ fun i _ => (continuous_const.sub ((continuous_frobPair_left _).comp
      (continuous_quadFeature.comp (continuous_apply i)))).pow 2
  show Continuous fun g : Fin n → Fin d → ℝ =>
    (1 / (2 * (n : ℝ))) * ∑ i, (p.2 - frobPair (quadFeature (g i)) (p.1 : SqMat d)) ^ 2 +
      β * (frobRidge (p.1 : SqMat d) + p.2 ^ 2) + γ * logDetBarrier (p.1 : SqMat d)
  exact ((continuous_const.mul hs).add continuous_const).add continuous_const

/-- `g ↦ Φ_W(R_d°, B₊; β, γ)` is measurable. -/
theorem measurable_barrierPhi_std (β γ : ℝ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    Measurable fun g : Fin n → Fin d → ℝ =>
      barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier
        (fun i => quadFeature (g i)) β γ := by
  have hne0 : Nonempty (traceDomain d × ℝ) := ⟨(⟨1, one_mem_traceDomain⟩, 0)⟩
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (traceDomain d × ℝ)
  have : Nonempty S := by
    obtain ⟨s, hs⟩ := hSd.nonempty
    exact ⟨⟨s, hs⟩⟩
  have hcount : Countable S := hSc.to_subtype
  have heq : (fun g : Fin n → Fin d → ℝ => barrierPhi (traceDomain d) frobPair frobRidge
      logDetBarrier (fun i => quadFeature (g i)) β γ) =
      fun g => ⨅ s : S, anchorIntegrand β γ g s := by
    funext g
    exact iInf_eq_iInf_dense (continuous_anchorIntegrand_param β γ g)
      (bddBelow_barrier hβ hγ frobRidge_nonneg (fun R hR => logDetBarrier_nonneg hR)) hSd
  rw [heq]
  exact Measurable.iInf fun s => (continuous_anchorIntegrand_sample β γ s.1).measurable

/-- `Φ_W(R_d°, B₊; β, γ) ∈ L²` (it lies between `0` and `F_W(I, 0; β)`). -/
theorem memLp_barrierPhi_std (hd : 0 < d) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    MemLp (fun g : Fin n → Fin d → ℝ => barrierPhi (traceDomain d) frobPair frobRidge
      logDetBarrier (fun i => quadFeature (g i)) β γ) 2 (stdGaussianSample d n) := by
  refine (memLp_objF_anchor (n := n) hd β).mono
    (measurable_barrierPhi_std β γ hβ hγ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => ?_)
  have h0 : 0 ≤ barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier
      (fun i => quadFeature (g i)) β γ := by
    have : Nonempty (traceDomain d × ℝ) := ⟨(⟨1, one_mem_traceDomain⟩, 0)⟩
    unfold barrierPhi
    exact le_ciInf fun p => add_nonneg (objF_nonneg hβ frobRidge_nonneg _ _)
      (mul_nonneg hγ (logDetBarrier_nonneg p.1.2))
  have h1 := barrierPhi_le (pair := frobPair) (Z := fun i => quadFeature (g i)) hβ hγ
    frobRidge_nonneg (fun R hR => logDetBarrier_nonneg hR) one_mem_traceDomain 0
  rw [logDetBarrier_one, mul_zero, add_zero] at h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
    abs_of_nonneg (objF_nonneg hβ frobRidge_nonneg _ _)]
  exact h1

/-! ### Corollary: the decoupled UNSAT assembly on the actual model -/

/-- `fit_prob_le_decoupled_conditional` for `g ∼ stdGaussianSample d n`, with the anchor mean
(`M = 1 + 2β`), integrability and `L²` hypotheses discharged. Remaining named hypotheses:
`KSMeanBound`, `KSVarianceW`, `KSRidgeSmallBall`. -/
theorem fit_prob_le_decoupled_std (hd : 0 < d) {Ω' : Type*} [MeasurableSpace Ω']
    (ν : Measure Ω') (hn : 0 < n) {β γ ε h h' c T A V : ℝ} {p_sb : ℝ≥0∞}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hε0 : 0 < ε) (hε1 : ε < 1) (hh : 0 < h) (hh' : 0 < h')
    (hc : 0 < c) (hT : 0 < T) (G : Ω' → Fin n → SqMat d)
    (hmean : KSMeanBound (stdGaussianSample d n) ν (traceDomain d) logDetBarrier β γ
      (fun g i => quadFeature (g i)) G A)
    (hvar : KSVarianceW (stdGaussianSample d n) (traceDomain d) logDetBarrier β γ
      (fun g i => quadFeature (g i)) V)
    (hsb : KSRidgeSmallBall (stdGaussianSample d n) (psdTraceSet d)
      (fun g i => quadFeature (g i)) c T p_sb)
    (hgap : A + β * T + h' + γ * (d * Real.log (1 / ε)) + h <
      ∫ ω, barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier (G ω) β γ ∂ν) :
    stdGaussianSample d n {g | HasEllipsoidFit g} ≤
      p_sb + ENNReal.ofReal (ε * (1 + 2 * β) / h') + ENNReal.ofReal (V / h ^ 2) :=
  fit_prob_le_decoupled_conditional ν hn hβ hγ hε0 hε1 hh hh' hc hT id G hmean hvar
    (memLp_barrierPhi_std hd hβ hγ)
    ((memLp_objF_anchor hd β).integrable one_le_two)
    (integral_objF_anchor hd hn β).le hsb hgap

end EllipsoidFitting.TighterWindow
