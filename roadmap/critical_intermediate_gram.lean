import roadmap.critical_quarter_collision_energy
import roadmap.critical_intermediate_horizontal

/-! # Empirical Gram estimates at the thirty-one-sixteenths window

At the slower degree schedule, the unrestricted fourth moment suffices for
the empirical Gram tests. The random collision contributes squared Frobenius
energy of order at most the three-sixteenths power of the dimension.
-/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  HorizontalTasks CriticalGram Quantitative.polynomialWitness

namespace ProfileEscape

open private energy_from_fourth gram_levels_lt from roadmap.critical_quarter_collision_energy
open private energy_integrable energy_three backtrack_budget from roadmap.critical_window_tasks

/-- The full random collision satisfies a squared Frobenius estimate at every
location on the escape horizon when both schedule cutoffs grow below the
one-fortieth power of the dimension. -/
theorem calibrated_random_gram_energy_below_one_fortieth {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε < 1/40) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ d : ℕ in atTop, ∀ s, 1 ≤ s → s < levels ε d →
      (∫ v : Fin (m d) → Fin d → ℝ, let A := randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v
        frobInner A A ∂gaussianSample d (m d)) ≤ K*(d:ℝ)^(3/16:ℝ) := by
  let S := (witness hε hu).size
  let J := levels ε
  let H := fun d => max (S d) (J d+1)
  let f := retainedWith ε c S
  let B := 2*recoveredTiltedConstant 300000000
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (recoveredTiltedConstant_nonneg _)
  have hH : ∀ᶠ d : ℕ in atTop, (H d:ℝ) ≤ (d:ℝ)^(1/40:ℝ) :=
    (calibrated_escape_schedule_bounds hε hu hκ).mono fun _ h => h.1
  have hM := recovered_fourth_on_schedule (S:=S) (J:=J) f (M₀:=300000000)
    (by norm_num) (κ:=1/40) (by norm_num) hH (calibrated_profile_inputs hε hu fam)
  refine ⟨(1+B)/2,by positivity,?_⟩
  filter_upwards [hH,hM,eventually_gt_atTop (0:ℕ)] with d hH hM hd s hs hJ
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let A := randomCollisionPart (d:=d) (m:=m d) (f d) s
  have hfourth : (∫ v, (((A v)*(A v).transpose)^2).trace ∂gaussianSample d (m d)) ≤
      B*(d:ℝ)^(-(5/8:ℝ)) := by
    dsimp only [A]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    rw [collision_fourth_eq_wick_sum]
    apply (Finset.sum_le_sum fun C _ => Finset.sum_le_sum fun W _ => le_abs_self _).trans
    apply (hM n hJ).trans
    calc
      B*(H d:ℝ)^15/d ≤ B*((d:ℝ)^(1/40:ℝ))^15/d := by gcongr
      _ = B*(d:ℝ)^(-(5/8:ℝ)) := by
        rw [mul_div_assoc,← Real.rpow_mul_natCast hd'.le,← Real.rpow_one (d:ℝ)]
        rw [← Real.rpow_mul hd'.le,← Real.rpow_sub hd']
        norm_num
  let r := (d:ℝ)^(-(13/16:ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos hd' _
  have hc := energy_from_fourth A (random_poly (m:=m d) (f d) hs) r hfourth
  have h₁ : r^2*d = (d:ℝ)^(-(5/8:ℝ)) := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast hd'.le,← Real.rpow_one (d:ℝ)]
    rw [← Real.rpow_mul hd'.le,← Real.rpow_add hd']
    norm_num
  have h₂ : r*(d:ℝ)^(3/16:ℝ) = (d:ℝ)^(-(5/8:ℝ)) := by
    dsimp only [r]
    rw [← Real.rpow_add hd']
    norm_num
  rw [h₁,← h₂] at hc
  apply le_of_mul_le_mul_left (a:=2*r) _ (by positivity)
  exact hc.trans_eq (by ring)

/-- The unrestricted collision energy, including the finite backtrack, fits the
one-fifth power budget uniformly through twice the activation horizon. -/
theorem calibrated_collision_energy_below_one_fortieth {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε < 1/40) (hlower : 1 < 616*exponent ε)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ s, 1 ≤ s → s ≤ 2*(12*degree ε d+2) →
      (∫ v : Fin (m d) → Fin d → ℝ, let A := semicircleCollision (retainedWith ε c (witness hε hu).size d) s v
        frobInner A A ∂gaussianSample d (m d)) ≤ (d:ℝ)^(1/5:ℝ) := by
  obtain ⟨K,hK,hR⟩ := calibrated_random_gram_energy_below_one_fortieth hε hu hκ fam
  let C : ℝ := 2*(1+12*300000000)^2*(1+300000000)
  have hlarge := ((tendsto_rpow_atTop (by norm_num : 0 < 1/5-(3/16:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (3*(K+1))
  filter_upwards [hR,gram_levels_lt ε,calibrated_backtrack_energy_of_degree hε hu hlower fam,
    backtrack_budget hε hu C (by dsimp [C]; positivity),calibrated_profile_inputs hε hu fam,
    hlarge,eventually_ge_atTop (1:ℕ)] with d hr hJ he hb ⟨hd,_,hm,_,_,_,_⟩ hlarge hd1 s h₁ hD
  let f := retainedWith ε c (witness hε hu).size d
  let μ := gaussianSample d (m d)
  let A := randomCollisionPart (d:=d) (m:=m d) f s
  let B := backtrackNormCorrection (d:=d) (m:=m d) f s
  let E := semicircleCollision (d:=d) (m:=m d) f s
  let Q := fun (X : (Fin (m d) → Fin d → ℝ) → Mat d) v => frobInner (X v) (X v)
  have hcal : (m d:ℝ)/(d:ℝ)^2 = aspect d (m d)/2 := by unfold aspect; ring
  have hIa : Integrable (Q A) μ := energy_integrable (random_poly f h₁)
  have hIb : Integrable (Q B) μ :=
    energy_integrable (backtrackNormCorrection_isPolyFn hd (hd.trans_le hm) hcal f h₁)
  have hIe : Integrable (Q E) μ := energy_integrable (semicircleCollision_isPolyFn f s)
  have hpoint v : Q E v ≤ 3*(Q A v+Q B v) := by
    have h := semicircleCollision_eq_three_sectors f h₁ v
    change E v = A v+B v at h
    simpa only [Q,h,frobInner_zero_left, zero_add] using energy_three (0:Mat d) (A v) (B v)
  have hsum := integral_mono hIe ((hIa.add hIb).const_mul 3) hpoint
  simp only [Pi.add_apply,integral_const_mul,integral_add hIa hIb] at hsum
  have hB : (∫ v,Q B v ∂μ) ≤ 1 := by
    have heq v : Q B v = ((B v)^2).trace := by
      have hsym := backtrackNormCorrection_isSymm hd (hd.trans_le hm) hcal f h₁ v
      simp only [Q,frobInner,B,hsym.eq,pow_two]
    simp_rw [heq]
    exact (he s h₁).trans (hb s hD)
  have hA : (∫ v,Q A v ∂μ) ≤ K*(d:ℝ)^(3/16:ℝ) := hr s h₁ (hD.trans_lt hJ)
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hd1' : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hdPow := Real.one_le_rpow hd1' (by norm_num : 0 ≤ (3/16:ℝ))
  change 3*(K+1) ≤ (d:ℝ)^(1/5-(3/16:ℝ)) at hlarge
  have ha := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hd0.le (3/16:ℝ))
  rw [← Real.rpow_add hd0,sub_add_cancel] at ha
  change (∫ v,Q E v ∂μ) ≤ _
  linarith only [hsum,hB,hA,hdPow,ha]

end ProfileEscape

/-- All the empirical Gram estimates hold on the upper sample at internal
slack thirteen thirtieths, using the full probability space for the collision
energy test. -/
theorem intermediate_dual_empirical_energies :
    DualEmpiricalEnergies (ε := 13/30) (by norm_num) (by norm_num) := by
  let ε : ℝ := 13/30
  have hε : 0 < ε := by norm_num [ε]
  have hu : ε < 1/2 := by norm_num [ε]
  let P := witness hε hu
  have fam : IsCalibratedHorizontalFamily hε hu P.samplePlus P.dualCoefficients :=
    Or.inr ⟨rfl,rfl⟩
  apply dual_empirical_energies_of_collision_power (q := 1/5) (b := 1/10) hε hu
    (by norm_num [ε]) (by norm_num)
  refine ⟨fun _ => Set.univ,fun _ => MeasurableSet.univ,?_,?_⟩
  · simp [GaussianSampleGood]
  · simpa only [Measure.restrict_univ] using
      ProfileEscape.calibrated_collision_energy_below_one_fortieth hε hu
        (by norm_num [exponent,ε]) (by norm_num [exponent,ε]) fam

end EllipsoidFitting.Roadmap
