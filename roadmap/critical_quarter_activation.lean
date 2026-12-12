import roadmap.critical_escape_marked_words

/-! # Signed activation after removing finite backtracks

The inverse-order Chebyshev propagator cancels the linear growth in the
root-mean-square finite-label backtrack. Summation through the full activation
degree therefore costs only one power of the degree in the norm bound.
-/

open Filter Topology Asymptotics MeasureTheory Matrix Polynomial
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  Quantitative.polynomialWitness

/-- Propagate a family of signed collision matrices on the actual retained matrix. -/
noncomputable def propagatedCollision {d : ℕ} (K : ℕ) (W : Mat d) (A : ℕ → Mat d) : Mat d :=
  ∑ s ∈ Finset.Ico 1 (12*K+2), aeval W (collisionPropagator K s) * A s

theorem activation_eq_propagatedCollision {d m : ℕ} (K : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    horizonErr (activationCoefficients K 0) (positiveLocalizedActivation K)
      (evaluate v f) (evaluateFramed v (properHorizontalPolynomial (activationCoefficients K)
        (12*K+2) f)) =
      propagatedCollision K (evaluate v f) (fun s => semicircleCollision f s v) := by
  rw [activation_horizon_signed_split, firstCollisionPropagator_eq_location,
    laterCollisionSum_by_location, propagatedCollision, Finset.sum_eq_add_sum_sdiff_singleton_of_mem
      (show 1 ∈ Finset.Ico 1 (12*K+2) from Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)]
  congr 2

theorem propagatedCollision_weighted {d : ℕ} (K : ℕ) (W : Mat d) (A : ℕ → Mat d)
    {τ : ℝ} (hτ : 0 ≤ τ) (hu : τ ≤ 1) (hscale : ((12*K+2:ℕ):ℝ)^2*τ ≤ 1)
    (hW : QFBound W (2+τ)) :
    ‖propagatedCollision K W A‖ ≤ 4*Real.exp 2 *
      ∑ s ∈ Finset.Ico 1 (12*K+2), ‖A s‖ / ((s:ℝ)+1) := by
  unfold propagatedCollision
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have hp := norm_aeval_le_of_QFBound hW (collisionPropagator K s)
    (show 0 ≤ 4*Real.exp 2 / ((s:ℝ)+1) by positivity)
    (fun _ hx => collisionPropagator_decay_edge K s hτ hu hscale (abs_le.mpr hx))
  apply (norm_mul_le _ _).trans
  rw [←mul_div_assoc,←div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

namespace BacktrackEscape

/-- Expected weighted second moment followed by one Markov inequality for the full sum. -/
theorem weighted_failure_le {d m J : ℕ} (hd : 0 < d) (hm : 0 < m)
    (f : DerivationTree →₀ ℝ) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hE : ∀ s ∈ Finset.Ico 1 J,
      (∫v : Fin m → Fin d → ℝ, ((backtrackNormCorrection f s v)^2).trace ∂gaussianSample d m) ≤
        C*(s:ℝ)^2/d) :
    gaussianSample d m {v | ¬ ∑ s ∈ Finset.Ico 1 J,
      ‖backtrackNormCorrection f s v‖ / ((s:ℝ)+1) ≤ r} ≤
      ENNReal.ofReal (C*(J:ℝ)^2/d/r^2) := by
  classical
  let I := Finset.Ico 1 J
  let A := fun s (v : Fin m → Fin d → ℝ) => backtrackNormCorrection f s v
  let X := fun s v => ((A s v)^2).trace / ((s:ℝ)+1)^2
  let Y := fun v => (J:ℝ) * ∑s ∈ I, X s v
  let μ := gaussianSample d m
  let γ := (2:ℝ)*m/(d:ℝ)^2
  have hg : (m:ℝ)/(d:ℝ)^2=γ/2 := by dsimp [γ]; ring
  have hn (s : ℕ) (hs : s ∈ I) (v) : (‖A s v‖ / ((s:ℝ)+1))^2 ≤ X s v := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (norm_even_le_symmetric_trace
      (backtrackNormCorrection_isSymm hd hm hg f (Finset.mem_Ico.mp hs).1 v) (by decide : 0<1)) (sq_nonneg _)
  have hi (s : ℕ) (hs : s ∈ I) : Integrable (X s) μ :=
    ((IsPolyFn.trace_pow (backtrackNormCorrection_isPolyFn hd hm hg f (Finset.mem_Ico.mp hs).1) 2).integrable).div_const _
  have hc : (I.card:ℝ) ≤ J := by exact_mod_cast (show I.card ≤ J by simp [I])
  have hsq (v) : (∑s ∈ I, ‖A s v‖/((s:ℝ)+1))^2 ≤ Y v := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun s => ‖A s v‖/((s:ℝ)+1))
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    exact hh.trans (mul_le_mul hc (Finset.sum_le_sum fun s hs => hn s hs v)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  have hY : Integrable Y μ := (integrable_finsetSum I hi).const_mul _
  have hsum : (∫v,Y v ∂μ) ≤ C*(J:ℝ)^2/d := by
    simp only [Y,integral_const_mul,integral_finsetSum I hi]
    calc
      _ ≤ (J:ℝ)*∑_s ∈ I, C/d := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)
        intro s hs
        simp only [X,integral_div]
        apply (div_le_div_of_nonneg_right (hE s hs) (sq_nonneg _)).trans
        apply (div_le_iff₀ (by positivity : 0 < ((s:ℝ)+1)^2)).mpr
        rw [mul_div_right_comm]
        gcongr
        linarith
      _ = (J:ℝ)*((I.card:ℝ)*(C/d)) := by simp
      _ ≤ (J:ℝ)*((J:ℝ)*(C/d)) := by gcongr
      _ = _ := by ring
  apply (measure_mono (t:={v | r^2 ≤ Y v}) ?_).trans
  · have hmark := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun v => (sq_nonneg _).trans (hsq v)) hY (r^2)
    rw [←ofReal_measureReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact hmark.trans hsum
  intro v hv
  exact (pow_le_pow_left₀ hr.le (le_of_not_ge hv) 2).trans (hsq v)

end BacktrackEscape

open private calibrated_backtrack_inputs from roadmap.critical_window_construction

private theorem activation_length_bound {ε : ℝ} (hu : ε < 1/2) {d : ℕ} (hd : 1 ≤ d) :
    ((12*degree ε d+2:ℕ):ℝ) ≤ 26*(d:ℝ)^exponent ε := by
  have h1 := Real.one_le_rpow (by exact_mod_cast hd : 1 ≤ (d:ℝ)) (exponent_pos hu).le
  push_cast
  linarith only [(degree_bounds hu hd).2,h1]

/-- The weighted total finite backtrack is at most `d^(-a)` with high probability
whenever `a + κ < 1/2`, including the entire nonlinear activation depth. -/
theorem calibrated_weighted_backtrack {ε a : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    (ha : a+exponent ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 1 (12*degree ε d+2), ‖backtrackNormCorrection (retainedWith ε c S d) s v‖ /
        ((s:ℝ)+1) ≤ (d:ℝ)^(-a)) := by
  intro S
  let C := 2*(1+12*(300000000:ℝ))^2*(1+300000000)
  have hC : 0 ≤ C := by unfold C; positivity
  have hlim := ((tendsto_rpow_neg_atTop (show 0 < 1-2*exponent ε-2*a by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (C*26^2)
  have hlim' := ENNReal.tendsto_ofReal hlim
  simp only [mul_zero, ENNReal.ofReal_zero] at hlim'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim' (.of_forall fun _ => zero_le)
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,
    calibrated_backtrack_energy hε hu hs fam] with d ⟨hd,hm,_,_,_,_⟩ he
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply (BacktrackEscape.weighted_failure_le hd (hd.trans_le hm) _ hC (Real.rpow_pos_of_pos hd' (-a))
    (fun s h => he s (Finset.mem_Ico.mp h).1)).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ C*(26*(d:ℝ)^exponent ε)^2/d/((d:ℝ)^(-a))^2 := by
      gcongr
      exact activation_length_bound hu hd
    _ = (C*26^2)*(d:ℝ)^(-(1-2*exponent ε-2*a)) := by
      rw [mul_pow,←Real.rpow_mul_natCast hd'.le,←Real.rpow_mul_natCast hd'.le]
      conv_rhs => rw [show -(1-2*exponent ε-2*a) = (exponent ε*2-1)-(-a*2) by ring,
        Real.rpow_sub hd',Real.rpow_sub hd',Real.rpow_one]
      push_cast
      ring

/-- On each actual calibrated family the first *untruncated* random collision has
fourth trace at least `1/(16d)`. Use the one-location version of the column floor. -/
theorem calibrated_first_random_fourth_floor {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let f := retainedWith ε c (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, 1/(16*(d:ℝ)) ≤
      ∫ v : Fin (m d) → Fin d → ℝ, let A := randomCollisionPart (f d) 1 v
        ((A*A.transpose)^2).trace ∂gaussianSample d (m d) := by
  intro f
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,calibrated_first_bias_inverse_dimension hε hu hs fam,
    eventually_ge_atTop (4200000002:ℕ)] with d ⟨hd,hm,_,_,_,_⟩ hb hd2
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hcoef := hb (fun _ _ => 0)
  rw [backtrackNormCorrection_one_eq_scalar hd (hd.trans_le hm) (γ:=aspect d (m d)) (by unfold aspect; ring),
    norm_smul,norm_one,mul_one,Real.norm_eq_abs] at hcoef
  have hhalf : (1+7*(300000000:ℝ))/d ≤ 1/2 := by
    apply (div_le_iff₀ hd0).mpr
    have : (4200000002:ℝ) ≤ d := by exact_mod_cast hd2
    linarith only [this]
  have h := ColumnCollision.fourth_moment_floor (by omega : 2 ≤ d) (hd.trans_le hm) (J:=2)
    (by decide) (f d) (by
      have h := (abs_le.mp (hcoef.trans hhalf)).1
      change _ ≤ normTerminalCoefficient _ _ _ _
      linarith)
  simpa only [randomCollisionFourthMoment,show Finset.Ico 1 2 = {1} by decide,Finset.sum_singleton] using h

/-- Every proposed raw fourth-trace bound `C d^(-p)` with `p>1` eventually
fails at location one, for either calibrated family. -/
theorem calibrated_first_random_fourth_gt_power {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) (hp : 1 < p) (C : ℝ) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let f := retainedWith ε c (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, C*(d:ℝ)^(-p) <
      ∫ v : Fin (m d) → Fin d → ℝ, let A := randomCollisionPart (f d) 1 v
        ((A*A.transpose)^2).trace ∂gaussianSample d (m d) := by
  intro f
  have hlim := ((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  simp only [mul_zero] at hlim
  filter_upwards [calibrated_first_random_fourth_floor hε hu hs fam,eventually_ge_atTop (1:ℕ),
    hlim.eventually_lt_const (by norm_num : (0:ℝ)<1/16)] with d hf hd hsmall
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  apply lt_of_lt_of_le _ hf
  rw [show -p = -(p-1)+(-1) by ring, Real.rpow_add hd0, Real.rpow_neg_one, ←mul_assoc]
  exact (mul_lt_mul_of_pos_right hsmall (inv_pos.mpr hd0)).trans_eq (by ring)

/-- Only terms with at least one tree above the logarithmic cost cutoff contribute
to this signed random remainder. The polynomial factors still use the full retained input. -/
noncomputable def longActivationRemainder {d m : ℕ} (K T : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  propagatedCollision K (evaluate v f) (fun s =>
    randomCollisionPart f s v - randomCollisionPart (ShortCollision.shortInput T f) s v)

/-- Explicit signed matrix sum for the one remaining activation estimate. A positive
location `n+1` contains `n+2` trees. Short words cancel exactly in both sectors. -/
theorem longActivationRemainder_eq_words {d m : ℕ} (K T : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    longActivationRemainder K T f v =
      ∑ n ∈ Finset.range (12*K+1), aeval (evaluate v f) (collisionPropagator K (n+1)) *
        ∑ w : Fin (n+2) → f.support,
          (if ProfileEscape.HasLongTree T (fun i => (w i).val) then ∏ i, f (w i).val else 0) •
            (headCollisionSectorMatrix (Cactus.encode (w 0).val)
              (fun j => Cactus.encode (w j.succ).val) false v +
             headCollisionSectorMatrix (Cactus.encode (w 0).val)
              (fun j => Cactus.encode (w j.succ).val) true v) := by
  unfold longActivationRemainder propagatedCollision
  rw [Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Nat.add_comm 1 n]
  congr 1
  have hsector (b : Bool) := ProfileEscape.sector_remainder_eq_long_words (n:=n) T f b v
  have hf := hsector false
  have ht := hsector true
  simp only [ActualMixedCollision.randomCollisionLevel,Bool.false_eq_true,ite_false,ite_true] at hf ht
  unfold randomCollisionPart
  simp_rw [smul_add,Finset.sum_add_distrib]
  rw [←hf,←ht]
  abel

theorem activation_sub_long_eq {d m : ℕ} (K T : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    horizonErr (activationCoefficients K 0) (positiveLocalizedActivation K)
      (evaluate v f) (evaluateFramed v (properHorizontalPolynomial (activationCoefficients K)
        (12*K+2) f)) - longActivationRemainder K T f v =
      propagatedCollision K (evaluate v f) (fun s => backtrackNormCorrection f s v) +
      propagatedCollision K (evaluate v f) (fun s => randomCollisionPart (ShortCollision.shortInput T f) s v) := by
  rw [activation_eq_propagatedCollision]
  unfold longActivationRemainder propagatedCollision
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [←mul_sub,←mul_add]
  congr 1
  have he := semicircleCollision_eq_three_sectors f (Finset.mem_Ico.mp hs).1 v
  change semicircleCollision f s v = randomCollisionPart f s v + backtrackNormCorrection f s v at he
  dsimp only
  rw [he]
  abel

/-- On the calibrated edge event, both the finite-label backtrack and the logarithmic-cost
random field can be discarded simultaneously at radius `O(d^(-a))`. -/
theorem calibrated_activation_sub_long {ε η a : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    (hη : 0 < η) (hηu : η ≤ 1/4) (ha : a+η+exponent ε ≤ 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let K := degree ε d
      let f := retainedWith ε c S d
      QFBound (evaluate v f) (2+edgeMargin ε d) →
        ‖horizonErr (activationCoefficients K 0) (positiveLocalizedActivation K)
          (evaluate v f) (evaluateFramed v (source ε c S d)) -
          longActivationRemainder K (ShortCollision.markedTreeCutoff η d) f v‖ ≤
          (12*Real.exp 2)*(d:ℝ)^(-a)) := by
  intro S
  let f := retainedWith ε c S
  let T := ShortCollision.markedTreeCutoff η
  have hshort : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀ s ∈ Finset.Ico 1 d, ‖randomCollisionPart (ShortCollision.shortInput (T d) (f d)) s v‖ ≤
          (d:ℝ)^(-(1/2:ℝ)+η)/16) := by
    have hl := ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
    simp only [ENNReal.ofReal_zero] at hl
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl (.of_forall fun _ => zero_le)
    filter_upwards [ShortCollision.calibrated_short_collision_all hε hu hs hη hηu 1 fam] with d he
    apply (measure_mono ?_).trans (by simpa using he)
    intro v hv
    change ¬ ∀ s ∈ Finset.Ico 1 d, _ ≤ _ at hv
    push Not at hv
    simpa only [Set.mem_ofPred_eq,Finset.mem_Ico,one_div] using hv
  apply ((calibrated_weighted_backtrack hε hu hs (by linarith : a+exponent ε < 1/2) fam).and hshort).mono
  filter_upwards [HorizontalTasks.low_horizon_lt_dimension hε hu,eventually_ge_atTop (1:ℕ)] with d hD hd
  intro v h
  dsimp only
  intro hW
  obtain ⟨hb,hg⟩ := h
  let K := degree ε d
  let I := Finset.Ico 1 (12*K+2)
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hcard : (I.card:ℝ) ≤ 26*(d:ℝ)^exponent ε :=
    (show (I.card:ℝ) ≤ (12*K+2:ℕ) by exact_mod_cast (show I.card ≤ 12*K+2 by simp [I])).trans
      (activation_length_bound hu hd)
  have hg' : ∑s ∈ I, ‖randomCollisionPart (ShortCollision.shortInput (T d) (f d)) s v‖/((s:ℝ)+1) ≤
      (26/16)*(d:ℝ)^(-a) := by
    calc
      _ ≤ ∑ _s ∈ I, (d:ℝ)^(-(1/2:ℝ)+η)/16 := by
        apply Finset.sum_le_sum
        intro s hs
        have hm := Finset.mem_Ico.mp hs
        apply (div_le_self (norm_nonneg _) (by linarith only [Nat.cast_nonneg (α:=ℝ) s])).trans
        exact hg s (Finset.mem_Ico.mpr ⟨hm.1, by dsimp [I,K] at hm; omega⟩)
      _ = (I.card:ℝ)*((d:ℝ)^(-(1/2:ℝ)+η)/16) := by simp
      _ ≤ (26*(d:ℝ)^exponent ε)*((d:ℝ)^(-(1/2:ℝ)+η)/16) := by gcongr
      _ = (26/16)*(d:ℝ)^(exponent ε+(-(1/2:ℝ)+η)) := by rw [Real.rpow_add hd0 (exponent ε)]; ring
      _ ≤ _ := by gcongr; linarith
  obtain ⟨ht,h1,hscale⟩ := edgeMargin_budget (ε:=ε) d
  rw [show source ε c S d = properHorizontalPolynomial (activationCoefficients K) (12*K+2) (f d) from rfl,
    activation_sub_long_eq]
  apply (norm_add_le _ _).trans
  have hb' := (propagatedCollision_weighted K _ _ ht h1 hscale hW).trans
    (mul_le_mul_of_nonneg_left hb (by positivity : 0≤4*Real.exp 2))
  have hg'' := (propagatedCollision_weighted K _ _ ht h1 hscale hW).trans
    (mul_le_mul_of_nonneg_left hg' (by positivity : 0≤4*Real.exp 2))
  exact (add_le_add hb' hg'').trans (by nlinarith only [mul_nonneg (Real.exp_pos 2).le (Real.rpow_nonneg hd0.le (-a))])

/-- Once the calibrated edge is available, the single signed long-tree sum suffices
for the horizontal witness. The remainder radius may be any little-o of the slack. -/
theorem horizontalWitnessControl_of_longActivation {ε η a : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) (hη : 0 < η) (hηu : η ≤ 1/4) (ha : a+η+exponent ε ≤ 1/2)
    (hgap : 1/2-ε < a) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hedge : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (evaluate v (retainedWith ε c (witness hε hu).size d)) (2+edgeMargin ε d)))
    {r : ℕ → ℝ} (hr : r =o[atTop] inverseDegreeCube (degree ε))
    (hR : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖longActivationRemainder (degree ε d) (ShortCollision.markedTreeCutoff η d)
        (retainedWith ε c (witness hε hu).size d) v‖ ≤ r d)) :
    HorizontalWitnessControl ε m (witness hε hu).size c := by
  have hsmall := neg_power_small hε hu hgap
  refine ⟨hedge, fun d => (12*Real.exp 2)*(d:ℝ)^(-a)+r d, (hsmall.const_mul_left _).add hr, ?_⟩
  apply ((hedge.and (calibrated_activation_sub_long hε hu hs hη hηu ha fam)).and hR).mono
  apply Eventually.of_forall
  intro d v h
  let K := degree ε d
  let f := retainedWith ε c (witness hε hu).size d
  change QFBound (horizonErr _ _ (evaluate v f)
    (evaluateFramed v (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f))) _
  apply RemainingScaffold.RadialCoefficientTransfer.qfBound_of_symmetric_operatorNorm
  · rw [positiveLocalizedActivation_eq_variancePolynomial, horizonErr_variancePolynomial v _
      (activationCoefficients_one K)]
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact ((semicircleError_isSymm f j.val v).smul _).eq
  · exact (norm_le_norm_sub_add _ _).trans (add_le_add (h.1.2 h.1.1) h.2)

end EllipsoidFitting.Roadmap
