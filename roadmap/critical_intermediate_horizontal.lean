import roadmap.critical_recovered_level_rate
import roadmap.critical_quarter_activation
import roadmap.critical_escape_uncentered_edge
import roadmap.critical_window_tasks

/-! # Full horizontal control at intermediate degrees

For degrees between the truncation threshold and the uniform random collision
threshold, the spectral edge and the finite backtrack hold on both calibrated
samples. Summing the random collisions at their inverse fifth-degree radius
and propagating the finite backtrack gives an error below the inverse cube.
-/

open Filter Topology Asymptotics MeasureTheory Matrix Polynomial
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  Quantitative.polynomialWitness OriginalEstimatesProof.ActualMixedCollision
open private activation_length_bound from roadmap.critical_quarter_activation

/-- The calibrated finite-backtrack energy holds whenever truncation controls
the variance to within one inverse dimension. -/
theorem calibrated_backtrack_energy_of_degree {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hlower : 1 < 616*exponent ε) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    let M : ℝ := 300000000
    ∀ᶠ d : ℕ in atTop, ∀ s : ℕ, 0 < s →
      (∫ v : Fin (m d) → Fin d → ℝ, (backtrackNormCorrection (retainedWith ε c S d) s v ^ 2).trace
        ∂gaussianSample d (m d)) ≤ (2*(1+12*M)^2*(1+M))*(s:ℝ)^2/d := by
  intro S M
  filter_upwards [calibrated_profile_inputs hε hu fam,calibrated_variance_of_degree hε hu hlower fam] with
    d ⟨hd,_,hm,_,_,_,hM⟩ ⟨hc,hlo,hhi⟩ s hs
  exact Backtrack.level_energy hd hm (by unfold aspect; positivity) (by unfold aspect; ring)
    (c d) (degree ε d) (12*degree ε d+2) (S d) hc hs hlo hhi hM

private theorem weighted_backtrack_of_degree {ε a : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hlower : 1 < 616*exponent ε) (ha : a+exponent ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 1 (12*degree ε d+2), ‖backtrackNormCorrection (retainedWith ε c S d) s v‖ /
        ((s:ℝ)+1) ≤ (d:ℝ)^(-a)) := by
  intro S
  let C := 2*(1+12*(300000000:ℝ))^2*(1+300000000)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlim := ((tendsto_rpow_neg_atTop (show 0 < 1-2*exponent ε-2*a by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (C*26^2)
  have hlim' := ENNReal.tendsto_ofReal hlim
  simp only [mul_zero, ENNReal.ofReal_zero] at hlim'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim' (.of_forall fun _ => zero_le)
  filter_upwards [calibrated_profile_inputs hε hu fam,calibrated_backtrack_energy_of_degree hε hu hlower fam]
    with d hd he
  have hd' : (0:ℝ) < d := by exact_mod_cast hd.1
  apply (BacktrackEscape.weighted_failure_le hd.1 (hd.1.trans_le hd.2.2.1) _ hC
    (Real.rpow_pos_of_pos hd' (-a)) (fun s h => he s (Finset.mem_Ico.mp h).1)).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ C*(26*(d:ℝ)^exponent ε)^2/d/((d:ℝ)^(-a))^2 := by
      gcongr
      exact activation_length_bound hu hd.1
    _ = (C*26^2)*(d:ℝ)^(-(1-2*exponent ε-2*a)) := by
      rw [mul_pow,←Real.rpow_mul_natCast hd'.le,←Real.rpow_mul_natCast hd'.le]
      conv_rhs => rw [show -(1-2*exponent ε-2*a) = (exponent ε*2-1)-(-a*2) by ring,
        Real.rpow_sub hd',Real.rpow_sub hd',Real.rpow_one]
      push_cast
      ring

/-- The shrinking random-collision radius and the weighted finite-backtrack
bound verify the horizontal certificate on either sample through the full
activation horizon. -/
theorem calibrated_horizontal_of_level_rate {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hlower : 1 < 616*exponent ε) (hupper : exponent ε < 1/36)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    HorizontalWitnessControl ε m (witness hε hu).size c := by
  let κ := exponent ε
  have hk : 0 < κ := exponent_pos hu
  let r := fun d : ℕ => (d:ℝ)^(-(4*κ))
  let S := (witness hε hu).size
  let f := retainedWith ε c S
  have edge := calibrated_retained_edge_of_head_payment hε hu hlower (by linarith : exponent ε < 1/11) fam
  have random := calibrated_random_collision_level_rate hε hu hupper (by norm_num : (0:ℝ)<1) fam
  have finite := weighted_backtrack_of_degree hε hu hlower (a:=4*κ) (by dsimp [κ]; linarith) fam
  have little : r =o[atTop] inverseDegreeCube (degree ε) :=
    neg_power_small hε hu (by dsimp [κ]; unfold exponent; linarith)
  let C := 4*Real.exp 2
  refine ⟨edge,fun d => (C*27)*r d,little.const_mul_left _,((edge.and random).and finite).mono ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v hv
  let K := degree ε d
  let I := Finset.Ico 1 (12*K+2)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have radius : polynomialCollisionRadius (degree ε) d ≤ (d:ℝ)^(-5*κ) := by
    change (K:ℝ)^(-(5:ℝ)) ≤ _
    calc _ ≤ ((d:ℝ)^κ)^(-(5:ℝ)) := Real.rpow_le_rpow_of_nonpos
             (Real.rpow_pos_of_pos hd' _) (degree_bounds hu hd).1 (by norm_num)
         _ = _ := by rw [←Real.rpow_mul hd'.le]; congr 1; ring
  have random_sum : (∑s ∈ I, ‖randomCollisionPart (f d) s v‖ / ((s:ℝ)+1)) ≤ 26*r d := by
    have sub : I ⊆ Finset.Ico 1 (levels ε d) :=
      Finset.Ico_subset_Ico_right (polynomialEscapeLength_ge (degree ε) d)
    have count : (I.card:ℝ) ≤ 26*(d:ℝ)^κ :=
      (show (I.card:ℝ) ≤ (12*K+2:ℕ) by exact_mod_cast (show I.card ≤ 12*K+2 by simp [I])).trans
        (activation_length_bound hu hd)
    calc _ ≤ ∑_s ∈ I, (d:ℝ)^(-5*κ) := by
           apply Finset.sum_le_sum
           intro s hs
           have h := hv.1.2 s (sub hs)
           rw [div_one] at h
           exact (div_le_self (norm_nonneg _) (by linarith only [Nat.cast_nonneg (α:=ℝ) s])).trans
             (h.trans radius)
         _ = (I.card:ℝ)*(d:ℝ)^(-5*κ) := by simp
         _ ≤ (26*(d:ℝ)^κ)*(d:ℝ)^(-5*κ) := mul_le_mul_of_nonneg_right count (by positivity)
         _ = _ := by rw [mul_assoc,←Real.rpow_add hd']; dsimp only [r]; congr 2; ring
  have split : (∑s ∈ I, ‖semicircleCollision (f d) s v‖ / ((s:ℝ)+1)) ≤ 27*r d := by
    have two := add_le_add random_sum hv.2
    apply le_trans _ (two.trans_eq (by change 26*r d+r d=27*r d; ring))
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s hs
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have coll := semicircleCollision_eq_three_sectors (f d) (Finset.mem_Ico.mp hs).1 v
    change semicircleCollision (f d) s v = randomCollisionPart (f d) s v+backtrackNormCorrection (f d) s v at coll
    exact coll ▸ norm_add_le _ _
  change QFBound (horizonErr _ _ (evaluate v (f d)) (evaluateFramed v
    (properHorizontalPolynomial (activationCoefficients K) (12*K+2) (f d)))) _
  apply RemainingScaffold.RadialCoefficientTransfer.qfBound_of_symmetric_operatorNorm
  · rw [positiveLocalizedActivation_eq_variancePolynomial,
      horizonErr_variancePolynomial v _ (activationCoefficients_one K), Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun j _ => ((semicircleError_isSymm (f d) j.val v).smul _).eq
  · rw [activation_eq_propagatedCollision]
    obtain ⟨hl,hu',hscale⟩ := edgeMargin_budget (ε:=ε) d
    exact (propagatedCollision_weighted K _ _ hl hu' hscale hv.1.1).trans
      ((mul_le_mul_of_nonneg_left split (by dsimp [C]; positivity : 0 ≤ C)).trans_eq (mul_assoc ..).symm)

end EllipsoidFitting.Roadmap.ProfileEscape
