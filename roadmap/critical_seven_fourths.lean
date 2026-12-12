import roadmap.critical_activation_localized
import roadmap.critical_activation_fourth
import roadmap.critical_activation_dense_deficit
import roadmap.critical_activation_minimum_words

/-! # The unit-prefactor seven-fourths window

The internal slack is 6/25, so the calibrated width has exponent 87/50
and its constant fits inside the requested exponent 7/4. On this schedule
the spectral edge and all upper-sample Gram estimates hold. A signed
long-tree operator bound and two vertical estimates imply the window.
An alternative tests explicit eighth- and fourth-moment word sums. -/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin RemainingScaffold
  OriginalEstimatesProof OriginalEstimatesProof.ActualMixedCollision Quantitative.polynomialWitness

/-- Operator bounds through the last location used by the activation polynomial. -/
def ActivationCollisionPower (a ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
    ∀ s ∈ Finset.Ico 1 (12*degree ε d+2),
      ‖semicircleCollision (retainedWith ε c S d) s v‖ ≤ (d:ℝ)^(-a))

/-- The edge costs a constant for the first collision and a logarithm for
the later locations. Any positive power margin above the inverse cube suffices. -/
theorem horizontal_control_of_activation_power {ε a : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (ha : 1/2-ε < a) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (edge : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (evaluate v (retainedWith ε c (witness hε hu).size d)) (2+edgeMargin ε d)))
    (low : ActivationCollisionPower a ε m c (witness hε hu).size) :
    HorizontalWitnessControl ε m (witness hε hu).size c := by
  let S := (witness hε hu).size
  let b := (a+(1/2-ε))/2
  have hb : 1/2-ε < b := by dsimp [b]; linarith
  have hab : 0 < a-b := by dsimp [b]; linarith
  let r := fun d : ℕ => (d : ℝ)^(-b)
  have hr := neg_power_small hε hu hb
  refine ⟨edge, fun d => r d + r d, hr.add hr, (edge.and low).mono ?_⟩
  have hc := (tendsto_rpow_atTop hab).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [HorizontalTasks.activation_harmonic_subpower hε hu hab,
    hc.eventually_ge_atTop (Real.exp 2), eventually_ge_atTop (1:ℕ)] with d hh hc hd v hv
  let K := degree ε d
  let f := retainedWith ε c S d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have scale : (d:ℝ)^(a-b)*(d:ℝ)^(-a) = r d := by
    rw [← Real.rpow_add hd0]
    dsimp [r]
    congr 1
    ring
  obtain ⟨ht, ht', hts⟩ := edgeMargin_budget (ε:=ε) d
  have hfirst := hv.2 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  change Real.exp 2 ≤ (d:ℝ)^(a-b) at hc
  have hker : ‖Polynomial.aeval (evaluate v f) (firstCollisionPropagator K)‖ ≤ Real.exp 2 := norm_aeval_le_of_QFBound hv.1 (firstCollisionPropagator K) (Real.exp_pos 2).le
    (fun x hx => firstCollisionPropagator_edge K ht ht' hts (abs_le.mpr hx))
  have hf := (norm_mul_le _ _).trans (mul_le_mul (hker.trans hc) hfirst (norm_nonneg _) (Real.rpow_nonneg hd0.le _))
  have hl := laterCollisionSum_harmonic_bound K f v (Real.rpow_nonneg hd0.le (-a)) ht ht' hts hv.1
    (fun s hs => hv.2 s (Finset.Ico_subset_Ico_left (by decide : 1 ≤ 2) hs))
  have hl' := hl.trans (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hd0.le (-a)))
  rw [scale] at hf hl'
  change QFBound (horizonErr _ _ (evaluate v f) (evaluateFramed v
    (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f))) _
  apply RadialCoefficientTransfer.qfBound_of_symmetric_operatorNorm
  · rw [positiveLocalizedActivation_eq_variancePolynomial,
      horizonErr_variancePolynomial v _ (activationCoefficients_one K), Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun j _ => ((semicircleError_isSymm f j.val v).smul _).eq
  · rw [activation_horizon_signed_split]
    exact (norm_add_le _ _).trans (add_le_add hf hl')

/-- A task on both calibrated families at one fixed internal slack. -/
def OnWindowFamiliesAt {τ : ℝ} (hτ : 0 < τ) (hu : τ < 1/2)
    (T : ℝ → (ℕ → ℕ) → (ℕ → ℕ → ℝ) → (ℕ → ℕ) → Prop) : Prop :=
  ∀ {m c}, IsCalibratedHorizontalFamily hτ hu m c → T τ m c (witness hτ hu).size

/-- A task required on the two calibrated samples at the original seven-fourths schedule. -/
def OnSevenFourthsFamilies
    (T : ℝ → (ℕ → ℕ) → (ℕ → ℕ → ℝ) → (ℕ → ℕ) → Prop) : Prop :=
  OnWindowFamiliesAt (τ := 6/25) (by norm_num) (by norm_num) T

/-- In the escape range below 1/11 all three empirical Gram inequalities hold
on the upper sample. The power 3/11 lies between the inverse-cube exponent
and the 3/10 furnished by the collision energies. -/
theorem dual_empirical_energies_below_one_eleventh {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) (hκ : exponent ε < 1/11) : DualEmpiricalEnergies hε hu := by
  let P := witness hε hu
  have fam : IsCalibratedHorizontalFamily hε hu P.samplePlus P.dualCoefficients := Or.inr ⟨rfl,rfl⟩
  apply dual_empirical_energies_of_collision_power (q := 2/5) (b := 3/11) hε hu
    (by unfold exponent at hκ; linarith) (by norm_num)
  exact ProfileEscape.calibrated_gated_collision_energy hε hu hs hκ fam

/-- Every internal slack between 6/25 inclusive and 1/4 exclusive supplies
the unit-prefactor seven-fourths window from the same three certificate tasks. -/
theorem seven_fourths_of_controls_at {τ : ℝ} (hτ : 0 < τ) (hu : τ < 1/2)
    (hlo : 6/25 ≤ τ) (hhi : τ < 1/4)
    (horizontal : OnWindowFamiliesAt hτ hu (fun ε m c S => HorizontalWitnessControl ε m S c))
    (base : OnWindowFamiliesAt hτ hu VerticalPolynomial.TransverseBaseTask)
    (pairing : OnWindowFamiliesAt hτ hu (VerticalPolynomial.ReferencePairingPower (1/5))) :
    CriticalWindow (1/4) := by
  have hpair : 1/5 < τ := by linarith only [hlo]
  let P := witness hτ hu
  apply criticalWindow_of_fixed_certificates hτ hu hhi
  · have fam : IsCalibratedHorizontalFamily hτ hu P.sampleMinus P.primalCoefficients := Or.inl ⟨rfl,rfl⟩
    exact primal_construction_of_controls hτ hu hhi.le (horizontal fam)
      (VerticalPolynomial.vertical_of_tasks_at_power hτ hu hhi.le (by norm_num) hpair fam (base fam) (pairing fam))
  · have fam : IsCalibratedHorizontalFamily hτ hu P.samplePlus P.dualCoefficients := Or.inr ⟨rfl,rfl⟩
    exact dual_refutation_of_control_and_energies hτ hu hhi.le
      (dual_construction_of_controls hτ hu hhi.le (horizontal fam)
        (VerticalPolynomial.vertical_of_tasks_at_power hτ hu hhi.le (by norm_num) hpair fam (base fam) (pairing fam)))
      (dual_empirical_energies_below_one_eleventh hτ hu hhi.le (by unfold exponent; linarith only [hlo]))

/-- The original schedule at internal slack 6/25. -/
theorem seven_fourths_of_controls
    (horizontal : OnSevenFourthsFamilies (fun ε m c S => HorizontalWitnessControl ε m S c))
    (base : OnSevenFourthsFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnSevenFourthsFamilies (VerticalPolynomial.ReferencePairingPower (1/5))) :
    CriticalWindow (1/4) :=
  seven_fourths_of_controls_at (τ := 6/25) (by norm_num) (by norm_num) le_rfl (by norm_num) horizontal base pairing

/-- A per-location route to the exact seven-fourths half-width. Only the single
activation horizon and the two vertical estimates occur as hypotheses. -/
theorem seven_fourths_of_activation_power {a : ℝ} (ha : 13/50 < a)
    (low : OnSevenFourthsFamilies (ActivationCollisionPower a))
    (base : OnSevenFourthsFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnSevenFourthsFamilies (VerticalPolynomial.ReferencePairingPower (1/5))) :
    CriticalWindow (1/4) := by
  apply seven_fourths_of_controls _ base pairing
  intro m c fam
  apply horizontal_control_of_activation_power (a := a) (by norm_num) (by norm_num)
    (by linarith) _ (low fam)
  exact ProfileEscape.calibrated_retained_edge_of_head_payment (by norm_num) (by norm_num)
    (by norm_num [exponent]) (by norm_num [exponent]) fam

/-- The single signed long-tree matrix, with its propagated signs intact, is
tested only at the activation margin. -/
def LongActivationTask (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ r : ℕ → ℝ, r =o[atTop] inverseDegreeCube (degree ε) ∧
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖longActivationRemainder (degree ε d) (ShortCollision.markedTreeCutoff (1/32) d)
        (retainedWith ε c S d) v‖ ≤ r d)

/-- Two vertical estimates and one signed long-tree estimate on the two fixed
families suffice for the fitting and refutation limits at half-width d^(7/4). -/
theorem seven_fourths_of_long_activation
    (activation : OnSevenFourthsFamilies LongActivationTask)
    (base : OnSevenFourthsFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnSevenFourthsFamilies (VerticalPolynomial.ReferencePairingPower (1/5))) :
    CriticalWindow (1/4) := by
  apply seven_fourths_of_controls _ base pairing
  intro m c fam
  obtain ⟨r,hr,hR⟩ := activation fam
  apply horizontalWitnessControl_of_longActivation (ε:=6/25) (η:=1/32) (a:=3/8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [exponent]) (by norm_num) fam _ hr hR
  exact ProfileEscape.calibrated_retained_edge_of_head_payment (by norm_num) (by norm_num)
    (by norm_num [exponent]) (by norm_num [exponent]) fam

open private gramLocalizedCollision_poly from roadmap.critical_quarter_collision_energy

/-- Explicit marked Wick-word tests after removing the cost-dense terms. The first location uses eight copies.
At later locations one may instead bound the signed minimum-deficit fourth sum. -/
def ActivationMomentWordsAt (b ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ n, n+1 < 12*degree ε d+2 →
    let T := some (ShortCollision.markedTreeCutoff (1/32) d)
    let f := retainedWith ε c S d
    ProfileEscape.sparseActivationWickWords ε d (m d) n 4 4 T f 20 ≤ (d:ℝ)^(-(8*b)) ∨
      (0 < n ∧ ProfileEscape.activationMinimumWords ε d (m d) n T f ≤ (d:ℝ)^(-(4*b)))

/-- Explicit marked Wick-word tests after removing the cost-dense terms. The first location uses eight copies.
At later locations one may instead bound the signed minimum-deficit fourth sum. -/
def ActivationMomentWordsTask (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ n, n+1 < 12*degree ε d+2 →
    let T := some (ShortCollision.markedTreeCutoff (1/32) d)
    let f := retainedWith ε c S d
    ProfileEscape.sparseActivationWickWords ε d (m d) n 4 4 T f 20 ≤ (d:ℝ)^(-(11/5:ℝ)) ∨
      (0 < n ∧ ProfileEscape.activationMinimumWords ε d (m d) n T f ≤ (d:ℝ)^(-(11/10:ℝ)))

/-- The marked activation matrix at a single location, on the original sample. -/
noncomputable def markedActivationLocation {d m : ℕ} (ε : ℝ) (T : ℕ)
    (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Fin m → Fin d → ℝ) :=
  ProfileEscape.gramLocalizedCollision ε f s v -
    ProfileEscape.gramLocalizedCollision ε (ShortCollision.shortInput T f) s v

theorem markedActivationLocation_poly {d m : ℕ} (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ)
    (s : ℕ) (i j : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => markedActivationLocation ε T f s v i j) := by
  simpa only [markedActivationLocation,Matrix.sub_apply,sub_eq_add_neg,Matrix.add_apply,Matrix.neg_apply,neg_one_mul] using
    (gramLocalizedCollision_poly (m := m) ε f s i j).add
      ((gramLocalizedCollision_poly (m := m) ε (ShortCollision.shortInput T f) s i j).smul (-1))

/-- Convert a single word estimate into a matrix moment, uniformly on the
activation horizon for every internal parameter between 6/25 and 1/4.
The choice of moment can depend on the location. -/
theorem calibrated_activation_location_moment_at {τ b : ℝ} (hτ : 0 < τ) (hu : τ < 1/2)
    (hlo : 6/25 ≤ τ) (_hs : τ ≤ 1/4) (hc : b ≤ 11/40)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hτ hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ n, n+1 < 12*degree τ d+2 →
      let f := retainedWith τ c (witness hτ hu).size d
      let T := ShortCollision.markedTreeCutoff (1/32) d
      let A := markedActivationLocation (m:=m d) (d:=d) τ T f (n+1)
      (ProfileEscape.sparseActivationWickWords τ d (m d) n 4 4 (some T) f 20 ≤ (d:ℝ)^(-(8*b)) ∨
        ProfileEscape.activationMinimumWords τ d (m d) n (some T) f ≤ (d:ℝ)^(-(4*b))) →
      ((∫ v, ((A v*(A v).transpose)^4).trace ∂gaussianSample d (m d)) ≤ 2*(d:ℝ)^(-(8*b)) ∨
        (∫ v, ((A v*(A v).transpose)^2).trace ∂gaussianSample d (m d)) ≤ 3*(d:ℝ)^(-(4*b))) := by
  have hκ : exponent τ < 7/80 := by unfold exponent; linarith
  have hκ₈ : 11*exponent τ < 1 := by linarith
  let S := (witness hτ hu).size
  let f := retainedWith τ c S
  let T := ShortCollision.markedTreeCutoff (1/32)
  let A := fun d s => markedActivationLocation (m:=m d) (d:=d) τ (T d) (f d) s
  have hp : 0 < 3-8*b := by linarith
  have hcal := (tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ProfileEscape.calibrated_activation_dense_error_twenty hτ hu hκ₈ (q:=4) (by decide) 4 fam,
    hcal.eventually_ge_atTop 1024, eventually_gt_atTop (0:ℕ), ProfileEscape.calibrated_marked_activation_fourth_sub_words hτ hu fam hκ]
    with d hdense hcal hd hfourth n hD
  dsimp only
  intro hwords
  rcases hwords with h8 | h4
  · left
    rw [show (∫ v, let B := A d (n+1) v; ((B*B.transpose)^4).trace ∂gaussianSample d (m d)) = _
      from ProfileEscape.marked_localized_trace_eq_activationWickWords (d:=d) (m:=m d) τ
        (f d) (T d) n 4 (by decide)]
    have hd0 : (0:ℝ) < d := by exact_mod_cast hd
    change 1024 ≤ (d:ℝ)^(3-8*b) at hcal
    have herr : 1024*(d:ℝ)^(-(3:ℝ)) ≤ (d:ℝ)^(-(8*b)) := by
      apply (mul_le_mul_of_nonneg_right hcal (by positivity : 0 ≤ (d:ℝ)^(-(3:ℝ)))).trans_eq
      rw [← Real.rpow_add hd0]
      congr 1
      ring
    have hexp : (2:ℝ)^(2*(4:ℕ))*(4*(d:ℝ)^(1-((4:ℕ):ℝ))) = 1024*(d:ℝ)^(-(3:ℝ)) := by
      norm_num
      ring
    have he := (abs_le.mp (hdense n hD.le (some (T d)))).2.trans (hexp.le.trans herr)
    change ProfileEscape.sparseActivationWickWords τ d (m d) n 4 4 (some (T d)) (f d) 20 ≤ _ at h8
    change ProfileEscape.activationWickWords τ d (m d) n 4 (some (T d)) (f d) -
      ProfileEscape.sparseActivationWickWords τ d (m d) n 4 4 (some (T d)) (f d) 20 ≤ _ at he
    linarith only [h8,he]
  · right
    have hJ := polynomialEscapeLength_ge (degree τ) d
    change 12*degree τ d+2 ≤ levels τ d at hJ
    have hdiff := (abs_le.mp (hfourth n (T d) (hD.trans_le hJ))).2
    dsimp only at hdiff
    change (∫ v, let B := A d (n+1) v; ((B*B.transpose)^2).trace ∂gaussianSample d (m d)) ≤ _
    change (∫ v, let B := A d (n+1) v; ((B*B.transpose)^2).trace ∂gaussianSample d (m d)) -
      ProfileEscape.activationMinimumWords τ d (m d) n (some (T d)) (f d) ≤ _ at hdiff
    change ProfileEscape.activationMinimumWords τ d (m d) n (some (T d)) (f d) ≤ _ at h4
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hrem := Real.rpow_le_rpow_of_exponent_le hd1 (show -(11/10:ℝ) ≤ -(4*b) by linarith)
    linarith only [hdiff,h4,hrem]

/-- The calibrated location estimate at internal exponent 6/25. -/
theorem calibrated_activation_location_moment {b : ℝ} (hu' : b ≤ 11/40)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (ε:=6/25) (by norm_num) (by norm_num) m c) :
    ∀ᶠ d : ℕ in atTop, ∀ n, n+1 < 12*degree (6/25) d+2 →
      let f := retainedWith (6/25) c (witness (ε:=6/25) (by norm_num) (by norm_num)).size d
      let T := ShortCollision.markedTreeCutoff (1/32) d
      let A := markedActivationLocation (m:=m d) (d:=d) (6/25) T f (n+1)
      (ProfileEscape.sparseActivationWickWords (6/25) d (m d) n 4 4 (some T) f 20 ≤ (d:ℝ)^(-(8*b)) ∨
        ProfileEscape.activationMinimumWords (6/25) d (m d) n (some T) f ≤ (d:ℝ)^(-(4*b))) →
      ((∫ v, ((A v*(A v).transpose)^4).trace ∂gaussianSample d (m d)) ≤ 2*(d:ℝ)^(-(8*b)) ∨
        (∫ v, ((A v*(A v).transpose)^2).trace ∂gaussianSample d (m d)) ≤ 3*(d:ℝ)^(-(4*b))) :=
  calibrated_activation_location_moment_at (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu' fam

/-- On the fixed schedule a one-sided signed word estimate for the marked
matrices suffices for activation. The harmonic bound uses one Markov inequality
on the common sample at any intermediate decay power between 13/50 and b. -/
theorem seven_fourths_of_moment_words_at_power {b : ℝ} (hb : 13/50 < b) (hu' : b ≤ 11/40)
    (words : OnSevenFourthsFamilies (ActivationMomentWordsAt b))
    (base : OnSevenFourthsFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnSevenFourthsFamilies (VerticalPolynomial.ReferencePairingPower (1/5))) :
    CriticalWindow (1/4) := by
  apply seven_fourths_of_controls _ base pairing
  intro m c fam
  have hτ : (0:ℝ) < 6/25 := by norm_num
  have hu : (6/25:ℝ) < 1/2 := by norm_num
  let S := (witness hτ hu).size
  let f := retainedWith (6/25) c S
  let T := ShortCollision.markedTreeCutoff (1/32)
  let A := fun d s => markedActivationLocation (m:=m d) (d:=d) (6/25) (T d) (f d) s
  let a := (13/50+b)/2
  have ha : 13/50 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a]; linarith
  apply horizontal_control_of_weighted_marked_localized (a := a) (η := 1/32) hτ hu (by norm_num)
    (by norm_num [exponent]) (by norm_num) (by norm_num) (by linarith) (by unfold exponent; linarith) fam
  apply ProfileEscape.activation_weighted_of_moment_powers hτ hu hab A
  · exact fun d s i j => markedActivationLocation_poly _ _ _ s i j
  · filter_upwards [calibrated_activation_location_moment hu' fam,words fam] with d hM hW s hs
    obtain ⟨h₁,hD⟩ := Finset.mem_Ico.mp hs
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    exact hM n hD ((hW n hD).imp_right And.right)

/-- On the fixed schedule a one-sided signed word estimate for the marked
matrices suffices for activation. The harmonic bound uses one Markov inequality
on the common sample and leaves the power 4/15 above the required 13/50. -/
theorem seven_fourths_of_moment_words
    (words : OnSevenFourthsFamilies ActivationMomentWordsTask)
    (base : OnSevenFourthsFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnSevenFourthsFamilies (VerticalPolynomial.ReferencePairingPower (1/5))) :
    CriticalWindow (1/4) := by
  apply seven_fourths_of_moment_words_at_power (b:=11/40) (by norm_num) le_rfl _ base pairing
  intro m c fam
  simpa only [ActivationMomentWordsAt, ActivationMomentWordsTask,
    show 8*(11/40:ℝ)=11/5 by norm_num, show 4*(11/40:ℝ)=11/10 by norm_num] using words fam

end EllipsoidFitting.Roadmap
