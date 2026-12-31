import Ellipsoid.CLT.covariance_difference
import Ellipsoid.CLT.covariance_nested

/-! # Second moment of a common-cut covariance increment

The fourth moments of the two losses control both the loss-loss product
and the predictable covariance. In each mixed product one can replace
the loss by a proxy (the square of a normalized linear statistic in the
paper), paying the energy variance times the mean square error. The only
remaining input is the conditional covariance of the proxy with the old
energy, squared and integrated over the row.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace EllipsoidFitting.CriticalCLT.CovarianceCut

open private fiber_lp average_energy first_preserving from Ellipsoid.CLT.covariance_cut

/-! ## Covariance and fourth moment inequalities -/

section Moments

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X Y : B → ℝ} {F G H T : A × B → ℝ}

lemma covariance_sq (hx : MemLp X 2 ν) (hy : MemLp Y 2 ν) :
    covariance X Y ν ^ 2 ≤ Var[X; ν] * Var[Y; ν] := by
  have h : discrim (Var[X; ν]) (2 * covariance X Y ν) (Var[Y; ν]) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have ht := variance_nonneg (t • X + Y) ν
    rw [variance_add (hx.const_smul t) hy, variance_smul, covariance_smul_left] at ht
    linarith only [ht]
  unfold discrim at h
  linarith only [h]

private lemma sq_mean_le (hx : MemLp X 2 ν) :
    (∫ b, X b ∂ν)^2 ≤ ∫ b, X b ^ 2 ∂ν :=
  sub_nonneg.mp ((variance_eq_sub hx) ▸ variance_nonneg X ν)

private lemma sq_second_le (hx : MemLp X 2 ν) (h4 : Integrable (fun b => X b ^ 4) ν) :
    (∫ b, X b ^ 2 ∂ν)^2 ≤ ∫ b, X b ^ 4 ∂ν := by
  have hi : MemLp (fun b => X b ^ 2) 2 ν := by
    refine (memLp_two_iff_integrable_sq (hx.aestronglyMeasurable.pow 2)).mpr ?_
    simpa only [Pi.pow_apply, ← pow_mul, show 2*2 = (4:ℕ) by decide] using h4
  simpa only [← pow_mul, show 2*2 = (4:ℕ) by decide] using sq_mean_le hi

private lemma covariance_fourth {u v : ℝ} (hx : MemLp X 2 ν) (hy : MemLp Y 2 ν)
    (hu : (∫ b, X b ^ 2 ∂ν)^2 ≤ u) (hv : (∫ b, Y b ^ 2 ∂ν)^2 ≤ v) :
    covariance X Y ν ^ 2 ≤ (u+v)/2 := by
  have ht : covariance X Y ν ^ 2 ≤ (∫ b, X b ^ 2 ∂ν) * (∫ b, Y b ^ 2 ∂ν) :=
    (covariance_sq hx hy).trans (mul_le_mul
      (variance_le_expectation_sq hx.aestronglyMeasurable)
      (variance_le_expectation_sq hy.aestronglyMeasurable)
      (variance_nonneg _ _) (integral_nonneg fun _ => sq_nonneg _))
  linarith only [ht, hu, hv, sq_nonneg ((∫ b, X b ^ 2 ∂ν) - ∫ b, Y b ^ 2 ∂ν)]

private lemma average_second (hf : MemLp F 2 (μ.prod ν))
    (h4 : Integrable (fun p => F p ^ 4) (μ.prod ν)) :
    (∫ a, average ν F a ^ 2 ∂μ)^2 ≤ ∫ p, F p ^ 4 ∂μ.prod ν := by
  refine le_trans (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) ?_ 2)
    (sq_second_le hf h4)
  rw [integral_prod _ hf.integrable_sq]
  refine integral_mono_ae (average_lp hf).integrable_sq hf.integrable_sq.integral_prod_left ?_
  filter_upwards [fiber_lp hf] with a ha
  exact sq_mean_le ha

/-- Probe covariance conditional on a fixed row. -/
def rowCov (ν : Measure B) (F G : A × B → ℝ) (a : A) :=
  covariance (fun b => F (a,b)) (fun b => G (a,b)) ν

private lemma rowCov_second (hf : MemLp F 2 (μ.prod ν)) (hg : MemLp G 2 (μ.prod ν))
    (hf4 : Integrable (fun p => F p ^ 4) (μ.prod ν))
    (hg4 : Integrable (fun p => G p ^ 4) (μ.prod ν)) :
    MemLp (rowCov ν F G) 2 μ ∧
      (∫ a, rowCov ν F G a ^ 2 ∂μ) ≤
        ((∫ p, F p ^ 4 ∂μ.prod ν) + ∫ p, G p ^ 4 ∂μ.prod ν)/2 := by
  have he : ∀ᵐ a ∂μ, rowCov ν F G a ^ 2 ≤
      ((∫ b, F (a,b) ^ 4 ∂ν) + ∫ b, G (a,b) ^ 4 ∂ν)/2 := by
    filter_upwards [fiber_lp hf, fiber_lp hg, hf4.prod_right_ae, hg4.prod_right_ae]
      with a ha hb ha4 hb4
    exact covariance_fourth ha hb (sq_second_le ha ha4) (sq_second_le hb hb4)
  have hm := (fiber_covariance hf hg).aestronglyMeasurable
  have hu := (hf4.integral_prod_left.add hg4.integral_prod_left).div_const 2
  have hi := hu.mono_nonneg (hm.pow 2) (.of_forall fun _ => sq_nonneg _) he
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hi, (integral_mono_ae hi hu he).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_div, integral_add hf4.integral_prod_left hg4.integral_prod_left,
    ← integral_prod _ hf4, ← integral_prod _ hg4]

/-- Mixed covariance at a fixed row with an old energy. -/
def pairing (ν : Measure B) (F : A × B → ℝ) (Y : B → ℝ) (a : A) :=
  covariance (fun b => F (a,b)) Y ν

lemma pairing_second (hf : MemLp F 2 (μ.prod ν)) (hy : MemLp Y 2 ν) {v : ℝ}
    (hv : Var[Y; ν] ≤ v) :
    MemLp (pairing ν F Y) 2 μ ∧
      (∫ a, pairing ν F Y a ^ 2 ∂μ) ≤ v * ∫ p, F p ^ 2 ∂μ.prod ν := by
  have he : ∀ᵐ a ∂μ, pairing ν F Y a ^ 2 ≤ v * ∫ b, F (a,b) ^ 2 ∂ν := by
    filter_upwards [fiber_lp hf] with a ha
    rw [mul_comm v]
    exact (covariance_sq ha hy).trans (mul_le_mul
      (variance_le_expectation_sq ha.aestronglyMeasurable) hv
      (variance_nonneg _ _) (integral_nonneg fun _ => sq_nonneg _))
  have hm : AEStronglyMeasurable (pairing ν F Y) μ :=
    (fiber_covariance hf (hy.comp_snd μ)).aestronglyMeasurable
  have hu := hf.integrable_sq.integral_prod_left.const_mul v
  have hi := hu.mono_nonneg (hm.pow 2) (.of_forall fun _ => sq_nonneg _) he
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hi, (integral_mono_ae hi hu he).trans ?_⟩
  rw [integral_const_mul, integral_prod _ hf.integrable_sq]

omit [IsProbabilityMeasure μ] in
private lemma second_sub {f g : A → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ a, (f a - g a)^2 ∂μ) ≤ 2 * ((∫ a, f a ^ 2 ∂μ) + ∫ a, g a ^ 2 ∂μ) := by
  rw [← integral_add hf.integrable_sq hg.integrable_sq, ← integral_const_mul]
  refine integral_mono (hf.sub hg).integrable_sq
    ((hf.integrable_sq.add hg.integrable_sq).const_mul _) (fun a => ?_)
  change (f a - g a)^2 ≤ 2 * (f a ^ 2 + g a ^ 2)
  linarith only [sq_nonneg (f a + g a)]

/-- The error from replacing a loss in a mixed term costs only the old
energy variance times the squared approximation error.
Paper: Companion Proposition 8.3, fluctuations of the conditional covariance. -/
theorem pairing_replacement (hf : MemLp F 2 (μ.prod ν)) (hh : MemLp H 2 (μ.prod ν))
    (hy : MemLp Y 2 ν) {v : ℝ} (hv : Var[Y; ν] ≤ v) :
    (∫ a, pairing ν F Y a ^ 2 ∂μ) ≤ 2 * (v * (∫ p, (F p - H p)^2 ∂μ.prod ν) +
      ∫ a, pairing ν H Y a ^ 2 ∂μ) := by
  have h₁ := pairing_second (hf.sub hh) hy hv
  have h₂ := pairing_second hh hy hv
  have h := second_sub h₁.1 h₂.1.neg
  simp only [Pi.neg_apply, neg_sq] at h
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left h₁.2 _) (by norm_num)))
  refine integral_congr_ae ?_
  filter_upwards [fiber_lp hf, fiber_lp hh] with a ha hb
  simp only [pairing, Pi.sub_apply, covariance_fun_sub_left ha hb hy, sub_neg_eq_add,
    sub_add_cancel]

/-- Contribution of a single loss and its proxy to the second moment. -/
def cost (μ : Measure A) (ν : Measure B) (F H : A × B → ℝ) (Y : B → ℝ) (v : ℝ) :=
  (∫ p, F p ^ 4 ∂μ.prod ν) + 2 * (v * (∫ p, (F p - H p)^2 ∂μ.prod ν) +
    ∫ a, pairing ν H Y a ^ 2 ∂μ)

private lemma second_four {f g h : A → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hh : MemLp h 2 μ) (z : ℝ) :
    (∫ a, (f a - g a - h a + z)^2 ∂μ) ≤
      4 * ((∫ a, f a ^ 2 ∂μ) + (∫ a, g a ^ 2 ∂μ) + (∫ a, h a ^ 2 ∂μ) + z^2) := by
  have hz : MemLp (fun _ => z) 2 μ := memLp_const z
  have hu := second_sub (hf.sub hg) (hh.sub hz)
  have hv := second_sub hh hz
  simp only [Pi.sub_apply, sub_sub_eq_add_sub, integral_const, probReal_univ, one_smul] at hu hv
  simp only [show ∀ a, f a - g a - h a + z = f a - g a + z - h a from
    fun a => by ring]
  linarith only [hu, hv, second_sub hf hg]

/-- Generic second moment bound for a corrected conditional covariance.
Here F and G are the losses, X and Y the old energies, H and T two
approximations to the losses, and u and v energy variance bounds.
Paper: Companion Proposition 8.3, fluctuations of the conditional covariance. -/
theorem corrected_second {I : A → ℝ} {u v : ℝ}
    (hx : MemLp X 2 ν) (hy : MemLp Y 2 ν) (hu : Var[X; ν] ≤ u) (hv : Var[Y; ν] ≤ v)
    (hf : MemLp F 2 (μ.prod ν)) (hg : MemLp G 2 (μ.prod ν))
    (hf4 : Integrable (fun p => F p ^ 4) (μ.prod ν))
    (hg4 : Integrable (fun p => G p ^ 4) (μ.prod ν))
    (hh : MemLp H 2 (μ.prod ν)) (ht : MemLp T 2 (μ.prod ν))
    (he : ∀ᵐ a ∂μ, I a = rowCov ν F G a - pairing ν F Y a - pairing ν G X a +
      covariance (average ν F) (average ν G) μ) :
    MemLp I 2 μ ∧ (∫ a, I a ^ 2 ∂μ) ≤ 4 * (cost μ ν F H Y v + cost μ ν G T X u) := by
  have hr := rowCov_second hf hg hf4 hg4
  have hm := (pairing_second hf hy hv).1
  have hn := (pairing_second hg hx hu).1
  have hp := covariance_fourth (average_lp hf) (average_lp hg)
    (average_second hf hf4) (average_second hg hg4)
  let z := covariance (average ν F) (average ν G) μ
  refine ⟨(((hr.1.sub hm).sub hn).add (memLp_const z)).ae_eq (he.mono fun _ h => h.symm), ?_⟩
  refine le_trans (le_of_eq ?_) ((second_four hr.1 hm hn z).trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [he] with a ha
    rw [ha]
  · unfold cost
    have hr' := hr.2
    dsimp only [z]
    linarith only [hp, hr', pairing_replacement hf hh hy hv, pairing_replacement hg ht hx hu]

end Moments

/-! ## The corrected increment for two cones -/

open TighterWindow

variable {d : ℕ} {c : ℝ} {U : Probe d → MatE d}

/-- The unscaled increment at a single fresh row, before averaging the row.
Paper: Companion Proposition 8.3. -/
def increment (c a b : ℝ) (K M : SectionCone (MatE d)) (g : Fin d → ℝ) :=
  probeCov c (K.cut (Level.rowVector a g)) (M.cut (Level.rowVector b g)) -
    probeCov c K M + covariance (dimensionLoss a K) (dimensionLoss b M) (standardPointLaw d)

theorem integral_increment (hc : c ∈ Icc (0:ℝ) 1) (a b : ℝ) (K M : SectionCone (MatE d)) :
    (∫ g, increment c a b K M g ∂standardPointLaw d) = step c a b K M := by
  have hi := probeCov_cut_integrable hc a b K M
  unfold increment step
  rw [integral_add (hi.sub' (integrable_const _)) (integrable_const _),
    integral_sub hi (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]

private lemma average_loss (K : SectionCone (MatE d)) (a : ℝ)
    (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) :
    average (probes d) (fun p : Joint d => K.energy (U p.2) -
      (K.cut (Level.rowVector a p.1)).energy (U p.2)) = dimensionLoss a K := by
  funext g
  have hi (N : SectionCone (MatE d)) : Integrable (fun z => N.energy (U z)) (probes d) :=
    ((energy_lp N).comp_measurePreserving hu).integrable one_le_two
  dsimp only [average, dimensionLoss]
  rw [integral_sub (hi K) (hi (K.cut (Level.rowVector a g)))]
  simp only [average_energy _ hu]

private lemma change_at {B : Type*} [MeasurableSpace B] {ν : Measure B}
    [IsProbabilityMeasure ν] {X Y P Q : B → ℝ}
    (hx : MemLp X 2 ν) (hy : MemLp Y 2 ν) (hp : MemLp P 2 ν) (hq : MemLp Q 2 ν) :
    covariance P Q ν - covariance X Y ν =
      covariance (X-P) (Y-Q) ν - covariance (X-P) Y ν - covariance (Y-Q) X ν := by
  rw [covariance_comm (Y-Q), covariance_sub_sub hx hp hy hq, covariance_sub_left hx hp hy,
    covariance_sub_right hx hy hq]
  ring

lemma increment_eq (hc : c ∈ Icc (0:ℝ) 1) (a b : ℝ) (K M : SectionCone (MatE d))
    (g : Fin d → ℝ) :
    increment c a b K M g =
      rowCov (probes d) (leftLoss a K) (rightLoss c b M) g -
      pairing (probes d) (leftLoss a K) (fun z => M.energy (mix c z)) g -
      pairing (probes d) (rightLoss c b M) (fun z => K.energy z.1) g +
      covariance (average (probes d) (leftLoss a K))
        (average (probes d) (rightLoss c b M)) (standardPointLaw d) := by
  have hu := mix_preserving (d := d) hc
  have hf := first_preserving (d := d)
  have he := change_at ((energy_lp K).comp_measurePreserving hf)
    ((energy_lp M).comp_measurePreserving hu)
    ((energy_lp (K.cut (Level.rowVector a g))).comp_measurePreserving hf)
    ((energy_lp (M.cut (Level.rowVector b g))).comp_measurePreserving hu)
  unfold increment leftLoss rightLoss
  rw [average_loss K a hf, average_loss M b hu]
  exact congrArg (· + _) he

private lemma probe_variance (K : SectionCone (MatE d))
    (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) :
    Var[fun z => K.energy (U z); probes d] ≤ 4*K.dimension := by
  rw [hu.variance_fun_comp (energy_lp K).aemeasurable]
  exact K.energy_variance_le

private lemma loss_fourth (K : SectionCone (MatE d)) (a : ℝ)
    (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) :
    Integrable (fun p : Joint d =>
      (K.energy (U p.2) - (K.cut (Level.rowVector a p.1)).energy (U p.2)) ^ 4)
      (jointLaw d) := by
  have hm : MeasurePreserving (fun p : Joint d => U p.2) (jointLaw d)
      (stdGaussian (MatE d)) := hu.comp measurePreserving_snd
  have hi := ((IsGaussian.memLp_id (stdGaussian (MatE d)) 8 (by norm_num)).comp_measurePreserving
    hm).integrable_norm_pow (p := 8) (by norm_num)
  have hs := ((energy_lp K).comp_measurePreserving hm).sub (cut_lp K a hu)
  refine hi.mono_nonneg (hs.aestronglyMeasurable.pow 4)
    (.of_forall fun _ => by positivity) (.of_forall fun p => ?_)
  let N := K.cut (Level.rowVector a p.1)
  let z := U p.2
  have h : |K.energy z - N.energy z| ≤ ‖z‖^2 := abs_le.mpr
    ⟨by linarith only [K.energy_nonneg z, N.energy_le z],
     by linarith only [N.energy_nonneg z, K.energy_le z]⟩
  have ht := pow_le_pow_left₀ (abs_nonneg _) h 4
  rw [Even.pow_abs (by decide : Even 4), ← pow_mul] at ht
  exact ht

/-- The two fourth moments, the errors of the two approximations and
the conditional covariances of the proxies control the unscaled increment.
In the paper H and T are the two normalized squared linear statistics.
Paper: Companion Proposition 8.3, fluctuations of the conditional covariance. -/
theorem increment_second (hc : c ∈ Icc (0:ℝ) 1) (a b : ℝ) (K M : SectionCone (MatE d))
    {H T : Joint d → ℝ}
    (hh : MemLp H 2 (jointLaw d)) (ht : MemLp T 2 (jointLaw d)) :
    MemLp (increment c a b K M) 2 (standardPointLaw d) ∧
      (∫ g, increment c a b K M g ^ 2 ∂standardPointLaw d) ≤ 4 * (
        cost (standardPointLaw d) (probes d) (leftLoss a K) H
          (fun z => M.energy (mix c z)) (4*M.dimension) +
        cost (standardPointLaw d) (probes d) (rightLoss c b M) T
          (fun z => K.energy z.1) (4*K.dimension)) := by
  have hu := mix_preserving (d := d) hc
  have hf := first_preserving (d := d)
  have hx := (energy_lp K).comp_measurePreserving hf
  have hy := (energy_lp M).comp_measurePreserving hu
  have h₁ : MemLp (leftLoss a K) 2 (jointLaw d) :=
    (hx.comp_snd (standardPointLaw d)).sub (cut_lp K a hf)
  have h₂ : MemLp (rightLoss c b M) 2 (jointLaw d) :=
    (hy.comp_snd (standardPointLaw d)).sub (cut_lp M b hu)
  exact corrected_second hx hy (probe_variance K hf) (probe_variance M hu)
    h₁ h₂ (loss_fourth K a hf) (loss_fourth M b hu)
    hh ht (.of_forall (increment_eq hc a b K M))

end EllipsoidFitting.CriticalCLT.CovarianceCut
