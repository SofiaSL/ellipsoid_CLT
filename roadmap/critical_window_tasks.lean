import roadmap.critical_window_construction
import roadmap.critical_horizontal_pair
import roadmap.critical_minimum_deficit
import roadmap.critical_remainder_random_rows
import roadmap.critical_mixed_leaf_fresh
import roadmap.critical_vertical_tasks

/-!
# Critical window tasks

This module collects the following parts, each in its own section:

- `critical_window`: Both sides of the critical window
- `critical_gram_calibrated_energy`: A single collision energy test for the upper witness
- `critical_gram_long_energy`: Upper Gram energy from the long random collisions
- `critical_gram_tasks`: Two representative entries for the upper long-collision Gram test
- `critical_window_tasks`: Four sufficient estimates for the critical window
-/

/-! ## `critical_window` -/

section

/-! # Both sides of the critical window

The conditional theorem takes the primal construction and the dual refutation
at their calibrated schedules as explicit inputs. The theorem at the end
supplies them from the experimental roadmap, where estimates remain open. -/

open Filter Topology
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph.ProperRecursion

/-- Both fitting-probability limits for half-width `d^(3/2+ε)` with prefactor one. -/
def CriticalWindow (ε : ℝ) : Prop :=
  ∀ m : ℕ → ℕ,
    ((∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤ (d : ℝ)^2/4 - (d : ℝ)^(3/2 + ε)) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1)) ∧
    ((∀ᶠ d : ℕ in atTop, (d : ℝ)^2/4 + (d : ℝ)^(3/2 + ε) ≤ m d) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0))

/-- The production threshold already proves the unit-prefactor critical-window
statement for every exponent strictly above its certified width exponent. -/
theorem criticalWindow_of_proved_exponent {ε : ℝ}
    (hε : 1/2 - polynomialWindowExponent < ε) : CriticalWindow ε := by
  have hgap : 0 < (3/2 + ε) - (2 - polynomialWindowExponent) := by linarith
  have hb := (tendsto_rpow_atTop hgap).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hw : ∀ᶠ d : ℕ in atTop, polynomialWindowConstant * (d:ℝ)^(2-polynomialWindowExponent) ≤
      (d:ℝ)^(3/2+ε) := by
    filter_upwards [hb.eventually_ge_atTop polynomialWindowConstant, eventually_ge_atTop (1 : ℕ)]
      with d h hd
    have hd0 : (0:ℝ) < d := by exact_mod_cast hd
    change polynomialWindowConstant ≤ (d:ℝ)^((3/2+ε) - (2-polynomialWindowExponent)) at h
    apply (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hd0.le (2-polynomialWindowExponent))).trans_eq
    rw [← Real.rpow_add hd0]
    congr 1
    ring
  intro m
  constructor
  · intro hm
    apply sharpened_threshold_positive
    filter_upwards [hm, hw] with d h hwidth
    exact h.trans (sub_le_sub_left (by simpa [polynomialWindowConstant] using hwidth) _)
  · intro hm
    apply sharpened_threshold_negative
    filter_upwards [hm, hw] with d h hwidth
    exact (add_le_add_right (by simpa [polynomialWindowConstant] using hwidth) _).trans h

/-- One internal schedule with strictly smaller exponent absorbs its width
constant and proves the unit-prefactor window at the requested exponent. -/
theorem criticalWindow_of_fixed_certificates {τ ε : ℝ} (hτ : 0 < τ) (hu : τ < 1/2) (hgap : τ < ε)
    (primal : let P := witness hτ hu
      Nonempty (ConstructionControl 0 P.sampleMinus P.degree P.size P.aspectMinus
        P.primalCoefficients (inverseDegreeCube (degree τ)) (edgeMargin τ)))
    (dual : Tendsto (fun d => fitProb d ((witness hτ hu).samplePlus d)) atTop (𝓝 0)) :
    CriticalWindow ε := by
  intro m
  let P := witness hτ hu
  have hC : 0 ≤ activationWindowConstant := by norm_num [activationWindowConstant]
  have hb := (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hw : ∀ᶠ d : ℕ in atTop, activationWindowConstant * (d : ℝ)^(3/2 + τ) ≤
      (d : ℝ)^(3/2 + ε) := by
    filter_upwards [hb.eventually_ge_atTop activationWindowConstant, eventually_ge_atTop (1 : ℕ)]
      with d h hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    change activationWindowConstant ≤ (d:ℝ)^(ε-τ) at h
    apply (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hd0.le (3/2+τ))).trans_eq
    rw [← Real.rpow_add hd0]
    congr 1
    ring
  constructor
  · intro hm
    obtain ⟨CP⟩ := primal
    apply calibrated_primal_threshold P CP m
    filter_upwards [hw, hm, eventually_ge_atTop (1 : ℕ)] with d hwidth hsample hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hp : (d : ℝ)^(-(1/2 - τ)) * (d : ℝ)^2 = (d : ℝ)^(3/2 + τ) := by
      rw [← Real.rpow_two, ← Real.rpow_add hd0]
      congr 1
      ring
    have hδ := mul_le_mul_of_nonneg_right (slack_bounds hu d hd).1 (sq_nonneg (d : ℝ))
    rw [hp] at hδ
    change (m d : ℝ) ≤ (1 - (witness hτ hu).width * inverseDegreeCube (degree τ) d) * _ / 4
    rw [witness_width hτ hu]
    nlinarith only [mul_le_mul_of_nonneg_left hδ hC, hsample, hwidth]
  · intro hm
    apply negative_of_calibrated (W := fun d => (d : ℝ)^(3/2 + ε)) _
      dual m hm
    filter_upwards [samplePlus_le hτ hu, hw] with d hu hwidth
    exact hu.trans (add_le_add_right hwidth _)

/-- From construction and refutation on the calibrated integer samples to
the unit-prefactor window for every positive ε. Taking τ = min(ε/2,1/4)
keeps the witness inside its admissible range and absorbs the width constant. -/
theorem criticalWindow_of_calibrated_certificates
    (primal : ∀ {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1/2), τ ≤ 1/4 →
      let P := witness hτ hτ'
      Nonempty (ConstructionControl 0 P.sampleMinus P.degree P.size P.aspectMinus
        P.primalCoefficients (inverseDegreeCube (degree τ)) (edgeMargin τ)))
    (dual : ∀ {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1/2), τ ≤ 1/4 →
      Tendsto (fun d => fitProb d ((witness hτ hτ').samplePlus d)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → CriticalWindow ε := by
  intro ε hε
  let τ := min (ε/2) (1/4)
  have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
  have hs : τ ≤ 1/4 := min_le_right _ _
  have hu : τ < 1/2 := by linarith
  have hgap : τ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact criticalWindow_of_fixed_certificates hτ hu hgap (primal hτ hu hs) (dual hτ hu hs)

/-- The roadmap's endpoint. Its remaining dependencies are the estimates used
by the primal construction and the dual refutation. -/
theorem roadmap_criticalWindow : ∀ ε : ℝ, 0 < ε → CriticalWindow ε :=
  criticalWindow_of_calibrated_certificates primal_construction dual_refutation_near_optimal

end EllipsoidFitting.Roadmap

end

/-! ## `critical_gram_calibrated_energy` -/

section

/-! # A single collision energy test for the upper witness -/

open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof Quantitative CriticalGram Quantitative.polynomialWitness

private theorem score_weights_subpower {ε η : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, let W := weightBound (degree ε d)
      3*(1+W+W^2) ≤ (d:ℝ)^η := by
  have hlog : (fun d : ℕ => (Real.log (d:ℝ))^2) =o[atTop] (fun d : ℕ => (d:ℝ)^η) := by
    simpa only [Function.comp_def, Real.rpow_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (2:ℝ) hη).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hb := (hlog.const_mul_left (10^13 : ℝ)).bound zero_lt_one
  filter_upwards [hb, (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1,
    eventually_ge_atTop (26:ℕ)] with d hb hl hd
  have hd1 : 1 ≤ d := by omega
  have hd1' : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hk := (degree_bounds hu hd1).2
  have hx := Real.rpow_le_rpow_of_exponent_le hd1' (show exponent ε ≤ 1 by unfold exponent; linarith)
  rw [Real.rpow_one] at hx
  have hD : (((12 * degree ε d + 2 : ℕ):ℝ)) ≤ (d:ℝ)^2 := by
    push_cast
    have hd26 : (26:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith only [hk,hx,hd26,mul_nonneg (sub_nonneg.mpr hd26) (Nat.cast_nonneg (α:=ℝ) d)]
  have hlogD := Real.log_le_log (by positivity) hD
  rw [Real.log_pow] at hlogD
  let W := weightBound (degree ε d)
  have hl' : 1 ≤ Real.log (d:ℝ) := hl
  have hW0 : 0 ≤ W := by
    dsimp [W,weightBound]
    have h := Real.log_nonneg (show (1:ℝ) ≤ (12 * degree ε d + 2 : ℕ) by exact_mod_cast (by omega : 1 ≤ 12 * degree ε d + 2))
    linarith
  have hW : W ≤ 540024*Real.log d := by
    dsimp [W,weightBound]; push_cast at hlogD ⊢; linarith
  have hsq := pow_le_pow_left₀ hW0 hW 2
  change 3*(1+W+W^2) ≤ _
  calc _ ≤ (10^13:ℝ)*(Real.log d)^2 := by nlinarith only [hW,hsq,hl',sq_nonneg (Real.log d-1)]
       _ ≤ _ := by simpa only [one_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (10^13:ℝ)*(Real.log d)^2),
            Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)] using hb

/-- The squared Frobenius energy of each collision, integrated on one event of
probability tending to one on the upper calibrated sample. -/
def DualCollisionEnergyAt {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (q : ℝ) (firstLevel : ℕ := 1) : Prop :=
  ∃ G : (d : ℕ) → Set (Fin ((witness hε hu).samplePlus d) → Fin d → ℝ),
    (∀ d, MeasurableSet (G d)) ∧ GaussianSampleGood (fun d v => v ∈ G d) ∧
    (∀ᶠ d : ℕ in atTop, ∀ j, firstLevel ≤ j → j ≤ 2*(12*degree ε d+2) →
      let P := witness hε hu
      let E := semicircleCollision (retainedWith ε P.dualCoefficients P.size d) j
      (∫ v in G d, frobInner (E v) (E v) ∂gaussianSample d (P.samplePlus d)) ≤ (d:ℝ)^q)

/-- The original collision-energy budget for the all-exponents roadmap. -/
def DualCollisionEnergyControl {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (firstLevel : ℕ := 1) : Prop :=
  DualCollisionEnergyAt hε hu (ε/2) firstLevel

/-- Any power strictly below the calibrated inverse-cube slack is negligible. -/
theorem neg_power_small {ε b : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hb : 1/2 - ε < b) :
    (fun d : ℕ => (d : ℝ)^(-b)) =o[atTop] inverseDegreeCube (degree ε) := by
  apply IsLittleO.trans_isBigO _ (slack_theta hε hu).symm.isBigO
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd h0
    exact absurd h0 (Real.rpow_pos_of_pos (by exact_mod_cast hd) _).ne'
  · have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    change (d : ℝ)^(-(b-(1/2-ε))) = (d : ℝ)^(-b) / (d : ℝ)^(-(1/2-ε))
    rw [← Real.rpow_sub hd0]
    congr 1
    ring

/-- On the calibrated upper sample, a gated squared Frobenius moment at each
collision level suffices for the empirical energy tests. The gate is common to
all levels, and no union bound over the growing set of levels is required. -/
theorem dual_empirical_energies_of_collision_power {ε q b : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hb : 1/2-ε < b) (hq : q < 1-2*b) (control : DualCollisionEnergyAt hε hu q) :
    DualEmpiricalEnergies hε hu := by
  obtain ⟨G,hGm,hG,hE⟩ := control
  let P := witness hε hu
  let X := dualGramScore hε hu
  let F := fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    |X .linear d v| + |X .mixed d v| + |X .nonlinear d v|
  have hF (d) (v) : 0 ≤ F d v := by dsimp [F]; positivity
  have hI d t : Integrable (fun v => |X t d v|) (gaussianSample d (P.samplePlus d)) :=
    (score_poly _ _ t).integrable.abs
  let a := (1-q)/2
  let η := (a-b)/2
  have hη : 0 < η := by dsimp [η,a]; linarith
  let R := fun d : ℕ => (d:ℝ)^(1-b)
  have hz := (tendsto_rpow_neg_atTop hη).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hcut : GaussianSampleGood (fun d v => (G d).indicator (F d) v ≤ R d) := by
    apply feedback_good_of_rate (r := fun d => ENNReal.ofReal ((d:ℝ)^(-η)))
      (by simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hz)
    filter_upwards [hE,score_weights_subpower hε hu hη,
      P.eventually_dual_coefficients,P.eventually_dual_variance,eventually_ge_atTop (1:ℕ)]
      with d hE hw hc hV hd
    let K := degree ε d
    let r := (d:ℝ)^(-a)
    let f := retainedWith ε P.dualCoefficients P.size d
    let μ := gaussianSample d (P.samplePlus d)
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hr : 0 < r := Real.rpow_pos_of_pos hd' _
    have hR : 0 < R d := Real.rpow_pos_of_pos hd' _
    have hcal : (P.samplePlus d:ℝ)/(d:ℝ)^2 ≤ aspect d (P.samplePlus d)/2 := by unfold aspect; apply le_of_eq; ring
    have hrad : (d:ℝ)*r^2 = (d:ℝ)^q := by
      dsimp [r,a]
      rw [←Real.rpow_natCast ((d:ℝ)^_) 2,←Real.rpow_mul hd'.le]
      nth_rw 1 [←Real.rpow_one (d:ℝ)]
      rw [←Real.rpow_add hd']; congr 1; push_cast; ring
    obtain ⟨hl, hm, hq⟩ := scores_of_collision_energy f (μ := μ.restrict (G d)) Measure.restrict_le_self
      K hr (fun j hj _ => retained_level_energy_le (by omega) (by unfold aspect; positivity)
        hcal (P.dualCoefficients d) K (12*K+2) (P.size d) hc.1 hV.2 j hj)
      (fun j hj hD => (hE j hj hD).trans_eq hrad.symm)
    have hi := ((hI d .linear).add (hI d .mixed)).add (hI d .nonlinear)
    have hIc : Integrable ((G d).indicator (F d)) μ := hi.indicator (hGm d)
    have hsum : (∫ v in G d, F d v ∂μ) ≤ 3*(1+weightBound K+(weightBound K)^2)*(d*r) := by
      dsimp only [F]
      have h₁ : Integrable (fun v => |X .linear d v| + |X .mixed d v|) (μ.restrict (G d)) :=
        (hI d .linear).integrableOn.add (hI d .mixed).integrableOn
      rw [integral_add h₁ (hI d .nonlinear).integrableOn,
        integral_add (hI d .linear).integrableOn (hI d .mixed).integrableOn]
      exact (add_le_add (add_le_add hl hm) hq).trans_eq (by ring)
    have hprob := (hIc.div_const (R d)).measure_le_integral
      (.of_forall fun v => div_nonneg (Set.indicator_nonneg (fun v _ => hF d v) _) hR.le)
      (s := {v | ¬ (G d).indicator (F d) v ≤ R d})
      (fun v h => (one_le_div hR).mpr (lt_of_not_ge h).le)
    apply hprob.trans
    rw [integral_div,integral_indicator (hGm d)]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right (hsum.trans (mul_le_mul_of_nonneg_right hw (by positivity))) hR.le).trans_eq
    dsimp only [R,r]
    nth_rw 2 [←Real.rpow_one (d:ℝ)]
    rw [←Real.rpow_add hd',←Real.rpow_add hd',←Real.rpow_sub hd']
    congr 1
    dsimp [η]
    ring
  apply dual_empirical_energies_of_score_radius hε hu (neg_power_small hε hu hb) ((hG.and hcut).mono ?_)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd v h
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have scale : R d = (d : ℝ)^(-b) * d := by
    dsimp [R]
    nth_rw 3 [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd0]
    congr 1
    ring
  obtain ⟨hg,hc⟩ := h
  rw [Set.indicator_of_mem hg] at hc
  change |X .linear d v|+|X .mixed d v|+|X .nonlinear d v| ≤ R d at hc
  rw [scale] at hc
  exact ⟨by linarith only [hc,abs_nonneg (X .mixed d v),abs_nonneg (X .nonlinear d v)],
    by linarith only [hc,abs_nonneg (X .linear d v),abs_nonneg (X .nonlinear d v)],
    (le_abs_self _).trans (by linarith only [hc,abs_nonneg (X .linear d v),abs_nonneg (X .mixed d v)])⟩

/-- The all-exponents collision budget implies the empirical energy tests. -/
theorem dual_empirical_energies_of_collision_energy {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (control : DualCollisionEnergyControl hε hu) : DualEmpiricalEnergies hε hu :=
  dual_empirical_energies_of_collision_power (b := 1/2-ε/2) hε hu (by linarith) (by linarith) control

/-- The first collision already has the necessary gated Frobenius energy on the
event supplied by its operator bound. Intersecting that event with the gate for
later levels preserves each later integral bound. -/
theorem collision_energy_of_later_levels {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (later : DualCollisionEnergyControl hε hu 2)
    (first : let P := witness hε hu
      GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
        ‖semicircleCollision (retainedWith ε P.dualCoefficients P.size d) 1 v‖ ≤ (d:ℝ)^(-1/2+ε/4))) :
    DualCollisionEnergyControl hε hu := by
  let P := witness hε hu
  let E := fun d => semicircleCollision (retainedWith ε P.dualCoefficients P.size d) (d := d) (m := P.samplePlus d)
  let F := fun d j (v : Fin (P.samplePlus d) → Fin d → ℝ) => frobInner (E d j v) (E d j v)
  let B := fun d : ℕ => (d:ℝ)^(ε/2)
  let A := fun d => {v | F d 1 v ≤ B d}
  have hp d j : IsPolyFn (F d j) := by
    simp only [F,frobInner_eq_sum]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun k _ =>
      (semicircleCollision_isPolyFn _ j i k).mul (semicircleCollision_isPolyFn _ j i k)
  have hA : GaussianSampleGood (fun d v => v ∈ A d) := by
    apply first.mono
    filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v hv
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    apply (CompressedLiftGram.frobInner_self_le_dim_mul_opNorm_sq (E d 1 v)).trans
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hd'.le).trans_eq
    dsimp only [B]
    rw [←Real.rpow_natCast ((d:ℝ)^_) 2,←Real.rpow_mul hd'.le]
    nth_rw 1 [←Real.rpow_one (d:ℝ)]
    rw [←Real.rpow_add hd']; congr 1; push_cast; ring
  obtain ⟨G,hGm,hG,hL⟩ := later
  have hmeas d : MeasurableSet (G d ∩ A d) :=
    (hGm d).inter (measurableSet_le (hp d 1).continuous.measurable measurable_const)
  refine ⟨fun d => G d ∩ A d,hmeas,hG.and hA,?_⟩
  filter_upwards [hL] with d hL j hj hu
  let μ := gaussianSample d (P.samplePlus d)
  by_cases he : j = 1
  · subst j
    have hB : 0 ≤ B d := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc (∫ v in G d ∩ A d, F d 1 v ∂μ) ≤ ∫ _ in G d ∩ A d, B d ∂μ :=
          setIntegral_mono_on (hp d 1).integrable.integrableOn (integrable_const _).integrableOn
            (hmeas d) (fun _ h => h.2)
         _ ≤ ∫ _, B d ∂μ := integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => hB) (integrable_const _)
         _ = B d := by simp [μ]
  · exact (setIntegral_mono_set (hp d j).integrable.integrableOn (.of_forall fun _ => frobInner_self_nonneg _)
      (Filter.Eventually.of_forall fun x (h : x ∈ G d ∩ A d) => h.1)).trans (hL j (by omega) hu)

/-- A simultaneous operator bound through twice the activation degree supplies
the common event and every restricted Frobenius integral for the upper witness. -/
theorem collision_energy_of_uniform_operator {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hop : let P := witness hε hu
      GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
        ∀ j ∈ Finset.Icc 1 (2*(12*degree ε d+2)),
          ‖semicircleCollision (retainedWith ε P.dualCoefficients P.size d) j v‖ ≤
            (d:ℝ)^(-(1/2:ℝ)+ε/4))) :
    DualCollisionEnergyControl hε hu := by
  let P := witness hε hu
  let E d := semicircleCollision (d:=d) (m:=P.samplePlus d) (retainedWith ε P.dualCoefficients P.size d)
  let F d j (v : Fin (P.samplePlus d) → Fin d → ℝ) := frobInner (E d j v) (E d j v)
  let D d := Finset.Icc 1 (2*(12*degree ε d+2))
  let b (d : ℕ) := (d:ℝ)^(ε/2)
  let G d := {v | ∀ j : D d, F d j.val v ≤ b d}
  have hpoly d j : IsPolyFn (F d j) := by
    simp only [F,frobInner_eq_sum]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun k _ =>
      (semicircleCollision_isPolyFn _ j i k).mul (semicircleCollision_isPolyFn _ j i k)
  have hG d : MeasurableSet (G d) := by
    simp only [G,Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hpoly d j.val).continuous.measurable measurable_const
  refine ⟨G,hG,hop.mono ?_,Eventually.of_forall fun d j hj hD => ?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd v hv
    intro j
    have hd' : (0:ℝ)< d := by exact_mod_cast hd
    apply (CompressedLiftGram.frobInner_self_le_dim_mul_opNorm_sq (E d j v)).trans
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv j j.property) 2) hd'.le).trans_eq
    dsimp only [b]
    rw [←Real.rpow_natCast ((d:ℝ)^_) 2,←Real.rpow_mul hd'.le]
    nth_rw 1 [←Real.rpow_one (d:ℝ)]
    rw [←Real.rpow_add hd']; congr 1; push_cast; ring
  · let μ := gaussianSample d (P.samplePlus d)
    have hnon := Real.rpow_nonneg (Nat.cast_nonneg d : (0:ℝ)≤ d) (ε/2)
    calc (∫ v in G d, F d j v ∂μ) ≤ ∫ _ in G d, b d ∂μ :=
           setIntegral_mono_on (hpoly d j).integrable.integrableOn (integrable_const _).integrableOn
             (hG d) (fun _ h => h ⟨j, Finset.mem_Icc.mpr ⟨hj,hD⟩⟩)
         _ ≤ ∫ _, b d ∂μ := integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => hnon)
             (integrable_const _)
         _ = b d := by simp [μ]

/-- The critical window from the shared construction estimates and one upper
collision-energy hypothesis. This route bypasses both clipped Gram moments. -/
theorem criticalWindow_of_collision_energy
    (energy : ∀ {τ : ℝ} (hτ : 0 < τ) (hu : τ < 1/2), τ ≤ 1/4 → DualCollisionEnergyControl hτ hu 2) :
    ∀ ε : ℝ, 0 < ε → CriticalWindow ε := by
  apply criticalWindow_of_calibrated_certificates primal_construction
  intro τ hτ hu hs
  exact dual_refutation_of_control_and_energies hτ hu hs (dual_construction hτ hu hs)
    (dual_empirical_energies_of_collision_energy hτ hu
      (collision_energy_of_later_levels hτ hu (energy hτ hu hs)
        (by simpa only [neg_div] using calibrated_first_collision hτ hu hs (Or.inr ⟨rfl,rfl⟩))))

end EllipsoidFitting.Roadmap

end

/-! ## `critical_gram_long_energy` -/

section

/-! # Upper Gram energy from the long random collisions

The short random collision has subpower squared Frobenius energy on the
full sample. Each finite backtrack has energy tending uniformly to zero
through twice the activation degree. Thus the common upper event needs
to control only the difference between the full and short random sectors.
-/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalJoin
  OriginalEstimatesProof.ActualMixedCollision Quantitative Quantitative.polynomialWitness

/-- The signed difference of the full random sectors and the same sectors
restricted to trees below the level-dependent cost cutoff. -/
noncomputable def longRandomCollision {d m : ℕ} (f : DerivationTree →₀ ℝ) (s : ℕ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  randomCollisionPart f s v -
    randomCollisionPart (ShortCollision.shortInput (ShortCollision.levelCutoff s d) f) s v

/-- At levels two and above, test only the long random collision on the common
upper event. The radius reserves one eighth of the available energy. -/
def DualLongCollisionEnergyControl {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) : Prop :=
  ∃ G : (d : ℕ) → Set (Fin ((witness hε hu).samplePlus d) → Fin d → ℝ),
    (∀ d, MeasurableSet (G d)) ∧ GaussianSampleGood (fun d v => v ∈ G d) ∧
    (∀ᶠ d : ℕ in atTop, ∀ s, 2 ≤ s → s ≤ 2*(12*degree ε d+2) →
      let P := witness hε hu
      let L := longRandomCollision (retainedWith ε P.dualCoefficients P.size d) s
      (∫ v in G d, frobInner (L v) (L v) ∂gaussianSample d (P.samplePlus d)) ≤ (d:ℝ)^(ε/2)/8)

private theorem energy_three {d : ℕ} (A B C : Mat d) :
    frobInner (A+B+C) (A+B+C) ≤ 3*(frobInner A A+frobInner B B+frobInner C C) := by
  simp only [frobInner_eq_sum,Matrix.add_apply,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  nlinarith only [sq_nonneg (A i j-B i j),sq_nonneg (B i j-C i j),sq_nonneg (A i j-C i j)]

theorem random_poly {d m s : ℕ} (f : DerivationTree →₀ ℝ) (hs : 0< s) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => randomCollisionPart f s v i j) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  simpa only [randomCollisionPart,Matrix.add_apply,randomCollisionLevel,Bool.false_eq_true,ite_false,ite_true] using
    (randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=n) f false i j).add
      (randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=n) f true i j)

private theorem energy_integrable {d m : ℕ} {X : (Fin m → Fin d → ℝ) → Mat d}
    (hX : ∀ i j, IsPolyFn (fun v => X v i j)) :
    Integrable (fun v => frobInner (X v) (X v)) (gaussianSample d m) := by
  simp only [frobInner_eq_sum]
  exact (IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => (hX i j).mul (hX i j)).integrable

private theorem backtrack_budget {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (C : ℝ) (hC : 0< C) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℕ, s≤2*(12*degree ε d+2) → C*(s:ℝ)^2/d ≤ 1 := by
  have ht := (pow_div_dimension hu 2 (t:=1) (by unfold exponent; push_cast; linarith)).trans_tendsto
    (quadraticDegree.slack_tendsto (degree_tendsto hu))
  filter_upwards [ht.eventually_le_const (show 0 < (C*28^2)⁻¹ by positivity),
    (degree_tendsto hu).eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d h hk hd s hs
  have hk' : (1:ℝ)≤ degree ε d := by exact_mod_cast hk
  have hD : (s:ℝ) ≤ 28*(degree ε d:ℝ) := by
    have hs' : (s:ℝ) ≤ ((2*(12*degree ε d+2):ℕ):ℝ) := by exact_mod_cast hs
    push_cast at hs'
    linarith
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  change (degree ε d:ℝ)^2/(d:ℝ)^(1:ℝ) ≤ _ at h
  rw [Real.rpow_one] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0≤ C*28^2 by positivity)
  rw [mul_inv_cancel₀ (by positivity)] at hh
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hD 2) hC.le) hd0.le).trans
  exact (by simpa only [mul_pow,mul_assoc,mul_div_assoc] using hh)

/-- Long random energy at one eighth of the target implies the original
upper later-level hypothesis without changing its event or sample. -/
theorem collision_energy_of_long_random {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    (control : DualLongCollisionEnergyControl hε hu) : DualCollisionEnergyControl hε hu 2 := by
  obtain ⟨G,hGm,hG,hL⟩ := control
  refine ⟨G,hGm,hG,?_⟩
  let P := witness hε hu
  let C : ℝ := 2*(1+12*300000000)^2*(1+300000000)
  have hB := calibrated_backtrack_energy hε hu hs (m:=P.samplePlus) (c:=P.dualCoefficients) (Or.inr ⟨rfl,rfl⟩)
  have hshort := ShortCollision.retained_short_energy (show 0<ε/4 by positivity)
  have hlarge := ((tendsto_rpow_atTop (show 0<ε/4 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 16
  filter_upwards [hL,hB,backtrack_budget hε hu C (by dsimp [C]; positivity),hshort,hlarge,
    P.eventually_dual_coefficients,feedback_dimensions P.endpointDualAdmissible,eventually_ge_atTop (1:ℕ)]
    with d hL hB hsmall hS hlarge hb hm hd s h₂ hD
  let f := retainedWith ε P.dualCoefficients P.size d
  let g := ShortCollision.shortInput (ShortCollision.levelCutoff s d) f
  let U := longRandomCollision f s (d:=d) (m:=P.samplePlus d)
  let V := randomCollisionPart g s (d:=d) (m:=P.samplePlus d)
  let B := backtrackNormCorrection f s (d:=d) (m:=P.samplePlus d)
  let E := semicircleCollision f s (d:=d) (m:=P.samplePlus d)
  let μ := gaussianSample d (P.samplePlus d)
  let F := fun (A : (Fin (P.samplePlus d) → Fin d → ℝ) → Mat d) v => frobInner (A v) (A v)
  have hsp : 0< s := by omega
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hcal : (P.samplePlus d:ℝ)/(d:ℝ)^2 = aspect d (P.samplePlus d)/2 := by unfold aspect; ring
  have hm' : (P.samplePlus d:ℝ)/(d:ℝ)^2 ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hd0)).mpr
    exact_mod_cast (show P.samplePlus d≤1*d^2 by simpa using hm.2.1)
  have hIu : Integrable (F U) μ := energy_integrable (fun i j => by
    simpa only [U,longRandomCollision,Matrix.sub_apply,sub_eq_add_neg,neg_one_mul] using
      (random_poly (m:=P.samplePlus d) f hsp i j).add ((random_poly (m:=P.samplePlus d) g hsp i j).smul (-1)))
  have hIv : Integrable (F V) μ := energy_integrable (random_poly g hsp)
  have hIb : Integrable (F B) μ := energy_integrable (backtrackNormCorrection_isPolyFn (by omega) hm.2.2 hcal f hsp)
  have hIe : Integrable (F E) μ := energy_integrable (semicircleCollision_isPolyFn f s)
  have he (v) : E v = U v + V v + B v := by
    have h := semicircleCollision_eq_three_sectors f hsp v
    change E v = randomCollisionPart f s v+B v at h
    simpa only [U,longRandomCollision,V,g,sub_add_cancel] using h
  have hv : (∫ v in G d,F V v ∂μ) ≤ (d:ℝ)^(ε/4) := by
    apply (integral_mono_measure Measure.restrict_le_self (.of_forall (fun _ => frobInner_self_nonneg _)) hIv).trans
    exact hS (P.samplePlus d) s (P.dualCoefficients d) _ _ _ hsp hm' hb.2
  have hb' : (∫ v in G d,F B v ∂μ) ≤ 1 := by
    apply (integral_mono_measure Measure.restrict_le_self (.of_forall (fun _ => frobInner_self_nonneg _)) hIb).trans
    have heq (v) : F B v = ((B v)^2).trace := by
      have hsym := backtrackNormCorrection_isSymm (by omega : 0< d) hm.2.2 hcal f hsp v
      simp only [F,frobInner,B,hsym.eq,pow_two]
    change (∫ v,F B v ∂μ) ≤ 1
    simp_rw [heq]
    exact (hB s hsp).trans (hsmall s hD)
  have hu' := hL s h₂ hD
  change (∫ v in G d,F U v ∂μ) ≤ (d:ℝ)^(ε/2)/8 at hu'
  change 16 ≤ (d:ℝ)^(ε/4) at hlarge
  change (∫ v in G d,F E v ∂μ) ≤ _
  have hpoint (v) : F E v ≤ 3*(F U v + F V v + F B v) := by
    change frobInner (E v) (E v) ≤ _
    rw [he]
    exact energy_three _ _ _
  have hsum : (∫ v in G d,F E v ∂μ) ≤ ∫ v in G d, 3*(F U v+F V v+F B v) ∂μ := integral_mono hIe.integrableOn
    (((hIu.integrableOn.add hIv.integrableOn).add hIb.integrableOn).const_mul 3)
    hpoint
  have hIuv : Integrable (fun v => F U v + F V v) (μ.restrict (G d)) := hIu.integrableOn.add hIv.integrableOn
  rw [integral_const_mul,integral_add hIuv hIb.integrableOn,
    integral_add hIu.integrableOn hIv.integrableOn] at hsum
  have hid : (d:ℝ)^(ε/4)*(d:ℝ)^(ε/4) = (d:ℝ)^(ε/2) := by
    rw [←Real.rpow_add hd0]; congr 1; ring
  have hbudget := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hd0.le (ε/4))
  rw [hid] at hbudget
  linarith only [hsum,hu',hv,hb',hbudget,hlarge]

/-- Conditional critical window using only the signed long random remainder
in the upper later-level Gram energy premise. -/
theorem criticalWindow_of_long_random_energy
    (energy : ∀ {τ : ℝ} (hτ : 0<τ) (hu : τ<1/2), τ≤1/4 → DualLongCollisionEnergyControl hτ hu) :
    ∀ ε : ℝ, 0<ε → CriticalWindow ε := by
  apply criticalWindow_of_collision_energy
  exact fun hτ hu hs => collision_energy_of_long_random hτ hu hs (energy hτ hu hs)

end EllipsoidFitting.Roadmap

end

/-! ## `critical_gram_tasks` -/

section

/-! # Two representative entries for the upper long-collision Gram test

Permutation of the physical columns sends a diagonal entry to any other
diagonal entry, and an ordered off-diagonal entry to any other ordered
off-diagonal entry. On an invariant event the squared Frobenius integral
therefore has exactly two contributions. The two entry estimates below can
use separately chosen events. -/

open Matrix Filter MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap
open EllipsoidFitting.Graph Quantitative Graph.ProperRecursion Graph.OriginalEstimatesProof
  Graph.HorizontalJoin Quantitative.polynomialWitness
open private permute level_permute matrix_permute integral_permute from roadmap.critical_remainder_random_rows
open EllipsoidFitting.Roadmap (random_poly)

private abbrev Sample (d m : ℕ) := Fin m → Fin d → ℝ

/-- An event preserved by relabeling the physical columns. -/
def ColumnInvariant {d m : ℕ} (G : Set (Sample d m)) : Prop :=
  ∀ (π : Equiv.Perm (Fin d)) v, (fun r k => v r (π k)) ∈ G ↔ v ∈ G

/-- A measurable high-probability event, uniform over the levels in a task. -/
structure GramColumnEvent (m : ℕ → ℕ) where
  event : (d : ℕ) → Set (Sample d (m d))
  measurable : ∀ d, MeasurableSet (event d)
  invariant : ∀ d, ColumnInvariant (event d)
  good : GaussianSampleGood (fun d v => v ∈ event d)

private theorem random_permute {d m s : ℕ} (hd : 0< d) (hm : 0 < m) (hs : 2 ≤ s)
    (π : Equiv.Perm (Fin d)) (f : DerivationTree →₀ ℝ) (v : Sample d m) (i k : Fin d) :
    randomCollisionPart f s (permute π v) i k = randomCollisionPart f s v (π i) (π k) := by
  obtain ⟨n,rfl⟩ : ∃ n, s=n+2 := ⟨s-2,by omega⟩
  have he (w : Sample d m) : randomCollisionPart f (n+2) w =
      semicircleCollision f (n+2) w - backtrackNormCorrection f (n+2) w := by
    rw [semicircleCollision_eq_three_sectors f (by omega : 0< n+2)]
    unfold randomCollisionPart
    abel
  have hB : backtrackNormCorrection f (n+2) (permute π v) i k =
      backtrackNormCorrection f (n+2) v (π i) (π k) := by
    have hc : (m:ℝ)/(d:ℝ)^2 = aspect d m / 2 := by unfold aspect; ring
    simp only [backtrackNormCorrection_firstTail hd hm hc,Matrix.sum_apply,Matrix.smul_apply,matrix_permute]
  have hW (w : Sample d m) : evaluate w f = horizontalRecurrenceLevel f 1 w :=
    (horizontalRecurrenceLevel_one f w).symm
  simp only [he,Matrix.sub_apply,hB,semicircleCollision,hW,Matrix.mul_apply,level_permute]
  congr 3
  exact Equiv.sum_comp π (fun a => horizontalRecurrenceLevel f 1 v (π i) a *
    horizontalRecurrenceLevel f (n+2) v a (π k))

/-- Resampling the diagonal representative gives a single quadratic form
in the opened column with the signed full-minus-short coefficient. -/
theorem long_diagonal_refresh {d m s : ℕ} (hd : 0 < d) (hm : 0 < m) (hs : 2 ≤ s)
    (f : DerivationTree →₀ ℝ) (w : Sample d m) (i : Fin d) (x : Fin m → ℝ) :
    let g := ShortCollision.shortInput (ShortCollision.levelCutoff s d) f
    longRandomCollision f s (PhysicalColumnLeverage.restoreColumn w i x) i i =
      x ⬝ᵥ ((ColumnCollision.diagonalCoefficient f s w i -
        ColumnCollision.diagonalCoefficient g s w i) *ᵥ x) := by
  simp only [longRandomCollision,Matrix.sub_apply,ColumnCollision.diagonal_refresh hd hm (by omega : 0< s),
    show s≠1 by omega,ite_false,sub_zero,Matrix.sub_mulVec,dotProduct_sub]

/-- On two fresh off-diagonal columns the entry splits into a bilinear form,
the row-difference remainder, and the explicit finite backtrack correction.
Each term retains its signed full-minus-short difference. -/
theorem long_offDiagonal_refresh {d m s : ℕ} (hs : 2 ≤ s) (f : DerivationTree →₀ ℝ)
    (w : Sample d m) {i k : Fin d} (hik : i≠k) (x y : Fin m → ℝ) :
    let g := ShortCollision.shortInput (ShortCollision.levelCutoff s d) f
    let z := PhysicalColumnLeverage.refreshPhysicalPair w i k x y
    longRandomCollision f s z i k =
      x ⬝ᵥ ((HorizontalPair.collisionKernel f s w i k - HorizontalPair.collisionKernel g s w i k) *ᵥ y) +
      (HorizontalPair.oppositeRemainder f s w i k x y - HorizontalPair.oppositeRemainder g s w i k x y) -
      (backtrackNormCorrection f s z i k - backtrackNormCorrection g s z i k) := by
  intro g z
  have h (a : DerivationTree →₀ ℝ) :
      randomCollisionPart a s z i k = semicircleCollision a s z i k - backtrackNormCorrection a s z i k := by
    rw [semicircleCollision_eq_three_sectors a (by omega : 0< s)]
    simp only [randomCollisionPart,Matrix.add_apply]
    ring
  change randomCollisionPart f s z i k - randomCollisionPart g s z i k = _
  rw [h f,h g]
  dsimp only [z]
  simp only [HorizontalPair.collision_pair _ (by omega : 0< s) _ hik,Matrix.sub_mulVec,dotProduct_sub]
  ring

private theorem long_entry_poly {d m s : ℕ} (f : DerivationTree →₀ ℝ) (hs : 0< s) (i k : Fin d) :
    IsPolyFn (fun v : Sample d m => longRandomCollision f s v i k) := by
  simpa only [longRandomCollision,Matrix.sub_apply,sub_eq_add_neg,neg_one_mul] using
    (random_poly (d:=d) (m:=m) f hs i k).add ((random_poly
      (ShortCollision.shortInput (ShortCollision.levelCutoff s d) f) hs i k).smul (-1))

private theorem map_two {d : ℕ} {u v i k : Fin d} (huv : u ≠ v) (hik : i ≠ k) :
    ∃ π : Equiv.Perm (Fin d), π u=i ∧ π v=k := by
  let σ := Equiv.swap u i
  have hu : σ u=i := Equiv.swap_apply_left _ _
  have hv : i ≠ σ v := fun h => huv (σ.injective (hu.trans h))
  refine ⟨σ.trans (Equiv.swap (σ v) k),?_,?_⟩
  · simp only [Equiv.trans_apply,hu]
    exact Equiv.swap_apply_of_ne_of_ne hv hik
  · exact Equiv.swap_apply_left _ _

/-- Exact orbit counts for the signed long collision on any common invariant
event. The representatives may be any two distinct marked physical columns. -/
theorem long_collision_frob_eq_two_entries {d m s : ℕ} (hd : 0< d) (hm : 0 < m)
    (hs : 2 ≤ s) (f : DerivationTree →₀ ℝ) {G : Set (Sample d m)}
    (hG : MeasurableSet G) (hI : ColumnInvariant G) {u v : Fin d} (huv : u ≠ v) :
    let L := longRandomCollision (d:=d) (m:=m) f s
    (∫ w in G, frobInner (L w) (L w) ∂gaussianSample d m) =
      (d:ℝ)*(∫ w in G, L w u u ^2 ∂gaussianSample d m) +
      (d:ℝ)*(d-1:ℝ)*(∫ w in G, L w u v ^2 ∂gaussianSample d m) := by
  intro L
  let μ := gaussianSample d m
  let E (i k : Fin d) := ∫ w in G,L w i k^2 ∂μ
  have hL (π : Equiv.Perm (Fin d)) (w : Sample d m) (i k : Fin d) :
      L (permute π w) i k = L w (π i) (π k) := by
    simp only [L,longRandomCollision,Matrix.sub_apply,random_permute hd hm hs]
  have hE (π : Equiv.Perm (Fin d)) (i k : Fin d) : E (π i) (π k) = E i k := by
    let F := G.indicator (fun w => L w i k^2)
    have h := integral_permute (m:=m) π F
    have hh (w : Sample d m) : F (permute π w) = G.indicator (fun w => L w (π i) (π k)^2) w := by
      have he : permute π w ∈ G ↔ w∈G := hI π w
      by_cases hw : w∈G <;> simp [F,Set.indicator,he,hw,hL]
    simp_rw [hh] at h
    simpa only [F,integral_indicator hG] using h
  have hdiag (i : Fin d) : E i i = E u u := by simpa using hE (Equiv.swap u i) u u
  have hoff (i k : Fin d) (hik : i ≠ k) : E i k = E u v := by
    obtain ⟨π,hu',hv'⟩ := map_two huv hik
    simpa only [hu',hv'] using hE π u v
  have hrow (i : Fin d) : ∑ k, E i k = E u u+(d-1:ℝ)*E u v := by
    rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i),hdiag]
    congr 1
    calc
      _ = ∑ _ ∈ Finset.univ.erase i, E u v :=
        Finset.sum_congr rfl (fun k hk => hoff i k (Finset.mem_erase.mp hk).1.symm)
      _ = _ := by simp [Nat.cast_sub (by omega : 1 ≤ d)]
  have hi (i k : Fin d) : Integrable (fun w => L w i k ^2) (μ.restrict G) :=
    ((long_entry_poly (m:=m) f (by omega : 0< s) i k).pow 2).integrable.integrableOn
  simp only [frobInner_eq_sum,←sq]
  change (∫ w,∑ i,∑ k,L w i k^2 ∂μ.restrict G) = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hi i k))]
  simp_rw [integral_finsetSum _ (fun k _ => hi _ k)]
  change (∑ i,∑ k,E i k) = (d:ℝ)*E u u+(d:ℝ)*(d-1:ℝ)*E u v
  simp only [hrow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Bound the squared entry at physical coordinates (0,0), uniformly in the
nonlinear level. This task can choose its own invariant event. -/
def DualLongDiagonalTask {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) : Prop :=
  let P := witness hε hu
  ∃ G : GramColumnEvent P.samplePlus, ∀ᶠ d : ℕ in atTop, ∀ hd : 2 ≤ d, ∀ s,
    2 ≤ s → s ≤ 2*(12*degree ε d+2) →
    let i : Fin d := ⟨0,by omega⟩
    let L := longRandomCollision (retainedWith ε P.dualCoefficients P.size d) s
    (∫ w in G.event d, L w i i^2 ∂gaussianSample d (P.samplePlus d)) ≤ (d:ℝ)^(ε/2)/(16*d)

/-- Bound the squared entry at ordered physical coordinates (0,1), uniformly
in the nonlinear level. The number of ordered off-diagonal entries is d(d−1). -/
def DualLongOffDiagonalTask {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) : Prop :=
  let P := witness hε hu
  ∃ G : GramColumnEvent P.samplePlus, ∀ᶠ d : ℕ in atTop, ∀ hd : 2 ≤ d, ∀ s,
    2 ≤ s → s ≤ 2*(12*degree ε d+2) →
    let i : Fin d := ⟨0,by omega⟩
    let k : Fin d := ⟨1,by omega⟩
    let L := longRandomCollision (retainedWith ε P.dualCoefficients P.size d) s
    (∫ w in G.event d, L w i k^2 ∂gaussianSample d (P.samplePlus d)) ≤ (d:ℝ)^(ε/2)/(16*d*(d-1))

/-- Intersecting the two high-probability events preserves the individual
upper bounds and supplies the original simultaneous Frobenius condition. -/
theorem dualLongCollisionEnergy_of_entry_tasks {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hD : DualLongDiagonalTask hε hu) (hO : DualLongOffDiagonalTask hε hu) :
    DualLongCollisionEnergyControl hε hu := by
  let P := witness hε hu
  obtain ⟨D,hD⟩ := hD
  obtain ⟨O,hO⟩ := hO
  let G := fun d => D.event d ∩ O.event d
  have hGm d : MeasurableSet (G d) := (D.measurable d).inter (O.measurable d)
  refine ⟨G,hGm,D.good.and O.good,?_⟩
  filter_upwards [hD,hO,eventually_ge_atTop (2:ℕ),feedback_dimensions P.endpointDualAdmissible]
    with d hD hO hd hm
  intro s h₁ h₂
  let i : Fin d := ⟨0,by omega⟩
  let k : Fin d := ⟨1,by omega⟩
  have hik : i ≠ k := fun h => by have := congrArg Fin.val h; exact Nat.zero_ne_one this
  let f := retainedWith ε P.dualCoefficients P.size d
  let L := longRandomCollision (d:=d) (m:=P.samplePlus d) f s
  have hI : ColumnInvariant (G d) := fun π w =>
    and_congr (D.invariant d π w) (O.invariant d π w)
  change (∫ w in G d, frobInner (L w) (L w) ∂gaussianSample d (P.samplePlus d)) ≤ _
  rw [long_collision_frob_eq_two_entries (by omega : 0< d) hm.2.2 h₁ f (hGm d) hI hik]
  have hsm (a b : Fin d) {B : Set (Sample d (P.samplePlus d))} (hb : G d ⊆ B) :
      (∫ w in G d, L w a b ^2 ∂gaussianSample d (P.samplePlus d)) ≤ 
      ∫ w in B, L w a b ^2 ∂gaussianSample d (P.samplePlus d) :=
    setIntegral_mono_set ((long_entry_poly f (by omega : 0< s) a b).pow 2).integrable.integrableOn
      (.of_forall fun _ => sq_nonneg _) (.of_forall hb)
  have hdiag := (hsm i i Set.inter_subset_left).trans (hD hd s h₁ h₂)
  have hoff := (hsm i k Set.inter_subset_right).trans (hO hd s h₁ h₂)
  have hd' : (1:ℝ)< d := by exact_mod_cast (by omega : 1< d)
  have h1 := (le_div_iff₀ (by positivity : 0 < 16*(d:ℝ))).mp hdiag
  have h2 := (le_div_iff₀ (by have := sub_pos.mpr hd'; positivity : 0 < 16*(d:ℝ)*(d-1))).mp hoff
  linarith only [h1,h2]

/-- Endpoint assembly from the two independent representative-entry tasks,
along the upper Gram energy route. -/
theorem criticalWindow_of_long_entry_tasks
    (diagTask : ∀ {τ : ℝ} (hτ : 0<τ) (hu : τ<1/2), τ ≤ 1/4 → DualLongDiagonalTask hτ hu)
    (offTask : ∀ {τ : ℝ} (hτ : 0<τ) (hu : τ<1/2), τ ≤ 1/4 → DualLongOffDiagonalTask hτ hu) :
    ∀ ε : ℝ, 0<ε → CriticalWindow ε :=
  criticalWindow_of_long_random_energy fun hτ hu hs =>
    dualLongCollisionEnergy_of_entry_tasks hτ hu (diagTask hτ hu hs) (offTask hτ hu hs)

end EllipsoidFitting.Roadmap

end

/-! ## `critical_window_tasks` -/

section

/-! # Four sufficient estimates for the critical window

All four tasks use the original calibrated samples. The low horizontal tail
also controls the three empirical Gram scores on the upper sample. -/

namespace EllipsoidFitting.Roadmap

/-- An estimate for the two witnesses and every internal slack used in the endpoint. -/
def OnCalibratedFamilies (task : ℝ → (ℕ → ℕ) → (ℕ → ℕ → ℝ) → (ℕ → ℕ) → Prop) : Prop :=
  ∀ {τ : ℝ} (hτ : 0 < τ) (hu : τ < 1/2), τ ≤ 1/4 →
    ∀ {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}, IsCalibratedHorizontalFamily hτ hu m c →
      task τ m c (witness hτ hu).size

/-- A simultaneous horizontal bound and the two vertical tasks imply both threshold limits. -/
theorem criticalWindow_of_common_and_vertical_tasks
    (common : OnCalibratedFamilies HorizontalTasks.CommonLevelGood)
    (base : OnCalibratedFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnCalibratedFamilies VerticalPolynomial.ReferencePairingTask) :
    ∀ ε : ℝ, 0 < ε → CriticalWindow ε := by
  apply criticalWindow_of_calibrated_certificates
  · intro τ hτ hu hs
    let P := witness hτ hu
    have fam : IsCalibratedHorizontalFamily hτ hu P.sampleMinus P.primalCoefficients := Or.inl ⟨rfl,rfl⟩
    exact primal_construction_of_controls hτ hu hs
      (HorizontalTasks.witness_control_of_common hτ hu fam (common hτ hu hs fam))
      (VerticalPolynomial.vertical_of_tasks hτ hu hs fam (base hτ hu hs fam) (pairing hτ hu hs fam))
  · intro τ hτ hu hs
    let P := witness hτ hu
    have fam : IsCalibratedHorizontalFamily hτ hu P.samplePlus P.dualCoefficients := Or.inr ⟨rfl,rfl⟩
    have h := common hτ hu hs fam
    exact dual_refutation_of_control_and_energies hτ hu hs
      (dual_construction_of_controls hτ hu hs (HorizontalTasks.witness_control_of_common hτ hu fam h)
        (VerticalPolynomial.vertical_of_tasks hτ hu hs fam (base hτ hu hs fam) (pairing hτ hu hs fam)))
      (dual_empirical_energies_of_collision_energy hτ hu
        (collision_energy_of_uniform_operator hτ hu (HorizontalTasks.low_good_of_common hτ h)))

/-- Proving the two horizontal probability bounds, the vertical base estimate
and the vertical scalar pairing proves both limits for every positive ε. -/
theorem criticalWindow_of_four_tasks
    (low : OnCalibratedFamilies HorizontalTasks.LowLevelTail)
    (escape : OnCalibratedFamilies HorizontalTasks.EscapeLevelTail)
    (base : OnCalibratedFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnCalibratedFamilies VerticalPolynomial.ReferencePairingTask) :
    ∀ ε : ℝ, 0 < ε → CriticalWindow ε := by
  apply criticalWindow_of_common_and_vertical_tasks _ base pairing
  intro τ hτ hu hs m c fam
  exact HorizontalTasks.common_good hτ hu
    (HorizontalTasks.levelTail_of_blocks hτ hu (low hτ hu hs fam) (escape hτ hu hs fam))

end EllipsoidFitting.Roadmap

end
