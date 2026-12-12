import roadmap.critical_vertical_scalar_energy

/-! Wrapped stems starting at depth ceil(4 log d) have bounded total Frobenius
second moment on either calibrated sample. Their projected-identity pairing is
therefore smaller than any positive dimension power with high probability.
All coefficients use the original long raw cap. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne MPInverse CompressedLiftGram VerticalRawEvaluation
  HorizontalMPEvolution VerticalLongFiniteCoefficients VerticalTailVariance

open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private inverse_gates from roadmap.critical_vertical_polynomial
open private abs_pair_le from roadmap.critical_vertical_scalar_polynomial

variable {d m : ℕ}

/-- The literal deep portion of the native receiver with its original long-cap weights. -/
noncomputable def deepStems (v : Fin m → Fin d → ℝ) (γ : ℝ) (N T : ℕ) (H : FramedCombination) : Mat d :=
  ∑ l ∈ Finset.Ico T (N+1), rawPathCutMultiplier γ N l • verticalLevel v l H

/-- Below the two cutoff corrections the retained coefficients are exactly one. -/
theorem raw_eq_prefix_add_deep (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : γ ≠ 1)
    (H : FramedCombination) {N T : ℕ} (hT : T+2 ≤ N) :
    rawVerticalLeading v γ N H = (∑ l ∈ Finset.range T, verticalLevel v l H) + deepStems v γ N T H := by
  simp only [rawVerticalLeading,LinearMap.sum_apply,LinearMap.smul_apply,deepStems]
  rw [←Finset.sum_range_add_sum_Ico _ (show T ≤ N+1 by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  rw [rawPathCutMultiplier_eq_one γ hγ (by have := Finset.mem_range.mp hl; omega),one_smul]

/-- A bounded deterministic weighting of any interval of native stems has
geometrically decaying squared Frobenius energy in its first depth. -/
theorem weighted_stem_energy_at_ratio (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 3/4)
    {q : ℝ} (hq : 0 ≤ q) (hqle : q ≤ 7/8) (hγq : γ ≤ q^2)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) {K D N T : ℕ} (w : ℕ → ℝ)
    (hw : ∀ l ∈ Finset.Ico T (N+1), |w l| ≤ 32) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hm : orderedMass γ f ≤ 1)
    (hc : (∑ j : Fin (D+1), activationCoefficients K j.val^2) ≤ 4) :
    let H := properHorizontalPolynomial (activationCoefficients K) D f
    let A := fun v : Fin m → Fin d → ℝ => ∑ l ∈ Finset.Ico T (N+1), w l • verticalLevel v l H
    (∫ v, frobInner (A v) (A v) ∂gaussianSample d m)
      ≤ d*(512*q^T)^2 := by
  intro H A
  let b := nonconstantCoefficients (activationCoefficients K)
  let g := ∑ l ∈ Finset.Ico T (N+1), w l • pathLevel b D f l
  have hb1 : b 1 = 0 := by simp [b]
  have hcoeff : (∑ j : Fin (D+1), b j.val^2) ≤ (2:ℝ)^2 :=
    (nonconstant_square_sum_le (activationCoefficients K) D).trans (by norm_num; exact hc)
  have hlevel (l : ℕ) : Real.sqrt (leadingVariance γ (pathLevel b D f l)) ≤ 2*q^l := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,((leadingVariance_le _ (pathLevel_support_proper b hb1 D f hf l) hγ).trans
      (pathLevel_mass_le γ hγ b D f hm l)).trans ?_⟩
    have hpow : γ^(l+1) ≤ (q^l)^2 := calc
      _ ≤ γ^l := pow_le_pow_of_le_one hγ (by linarith) (by omega)
      _ ≤ (q^2)^l := pow_le_pow_left₀ hγ hγq _
      _ = _ := by rw [←pow_mul,Nat.mul_comm,pow_mul]
    rw [mul_pow,mul_comm ((2:ℝ)^2)]
    exact mul_le_mul hpow hcoeff (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hv : Real.sqrt (leadingVariance γ g) ≤ 512*q^T := by
    apply (VarianceSeminorm.leadingVariance_sqrt_weighted_sum_le _ hγ _ _).trans
    calc
      _ ≤ ∑ l ∈ Finset.Ico T (N+1), 64*q^l := by
        apply Finset.sum_le_sum
        intro l hl
        exact (mul_le_mul (hw l hl)
          (hlevel l) (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by ring)
      _ = 64*(∑ l ∈ Finset.Ico T (N+1), q^l) := (Finset.mul_sum ..).symm
      _ ≤ 64*(q^T/(1-q)) := mul_le_mul_of_nonneg_left
        (geom_sum_Ico_le_of_lt_one hq (by linarith)) (by norm_num)
      _ ≤ _ := by
        rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-q)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hqle) (pow_nonneg hq T)]
  have he (v : Fin m → Fin d → ℝ) : evaluate v g = A v := by
    simp only [g,map_sum,map_smul,evaluate_pathLevel v b hb1,b,nonconstantCoefficients_zero,
      zero_smul,zero_add,nonconstant_horizontal,A,H]
  have he' (v : Fin m → Fin d → ℝ) : frobInner (A v) (A v) =
      (evaluate v g ^2).trace := by rw [←he]; simp only [frobInner,(evaluate_isSymm g v).eq,pow_two]
  simp_rw [he']
  apply (evaluate_second_trace_moment_le g d m hd hcal).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  simpa only [Real.sq_sqrt (leadingVariance_nonneg hγ g)] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2

/-- Frobenius second moment of the entire signed sum of deep stems, uniformly in
the raw cap and the source degree. -/
theorem deep_stem_energy_at_ratio (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 3/4)
    {q : ℝ} (hq : 0 ≤ q) (hqle : q ≤ 7/8) (hγq : γ ≤ q^2)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) {K D N T : ℕ} (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hm : orderedMass γ f ≤ 1)
    (hc : (∑ j : Fin (D+1), activationCoefficients K j.val^2) ≤ 4) :
    let H := properHorizontalPolynomial (activationCoefficients K) D f
    (∫ v : Fin m → Fin d → ℝ, frobInner (deepStems v γ N T H) (deepStems v γ N T H) ∂gaussianSample d m)
      ≤ d*(512*q^T)^2 := by
  exact weighted_stem_energy_at_ratio hd hγ hu hq hqle hγq hcal (rawPathCutMultiplier γ N)
    (fun l _ => VeryLongSeedTail.rawPathCutMultiplier_abs_le hγ hu N l) f hf hm hc

/-- Uniform deep-stem estimate on the full admissible aspect interval. -/
theorem deep_stem_energy (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 3/4)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) {K D N T : ℕ} (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hm : orderedMass γ f ≤ 1)
    (hc : (∑ j : Fin (D+1), activationCoefficients K j.val^2) ≤ 4) :
    let H := properHorizontalPolynomial (activationCoefficients K) D f
    (∫ v : Fin m → Fin d → ℝ, frobInner (deepStems v γ N T H) (deepStems v γ N T H) ∂gaussianSample d m)
      ≤ d*(512*(7/8:ℝ)^T)^2 :=
  deep_stem_energy_at_ratio hd hγ hu (by norm_num) (by norm_num) (by linarith : γ ≤ (7/8:ℝ)^2)
    hcal f hf hm hc

private theorem deep_decay {d T : ℕ} (hd : 0 < d) (hT : 4*Real.log (d:ℝ) ≤ T) :
    (d:ℝ)*((7/8:ℝ)^T)^2 ≤ 1 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hpow : (7/8:ℝ)^T ≤ Real.exp (-1/8*(T:ℝ)) := by
    rw [mul_comm,Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    linarith only [Real.add_one_le_exp (-1/8)]
  calc
    _ ≤ (d:ℝ)*(Real.exp (-1/8*(T:ℝ)))^2 := by gcongr
    _ = (d:ℝ)*Real.exp (-1/4*(T:ℝ)) := by rw [sq,←Real.exp_add]; congr 2; ring
    _ ≤ (d:ℝ)*Real.exp (-Real.log (d:ℝ)) := by gcongr; linarith
    _ = 1 := by rw [Real.exp_neg,Real.exp_log hd',mul_inv_cancel₀ hd'.ne']

/-- On both actual samples the deep native matrix has uniformly bounded Frobenius
second moment, even when the raw cap changes arbitrarily with d. -/
theorem calibrated_deep_stem_energy {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (N : ℕ → ℕ) :
    ∀ᶠ d : ℕ in atTop, let T := ⌈4*Real.log (d:ℝ)⌉₊
      let H := source ε c (witness hε hu).size d
      let Z := fun v : Fin (m d) → Fin d → ℝ => deepStems v (aspect d (m d)) (N d) T H
      (∫ v, frobInner (Z v) (Z v) ∂gaussianSample d (m d)) ≤ 512^2 := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,ha.aspect_range,
    (positiveLocalizedActivation_mass_tendsto.comp (degree_tendsto hu)).eventually_le_const
      (by norm_num : (1:ℝ) < 4)] with d h hg hcoef
  let f := retainedWith ε c (witness hε hu).size d
  have hc : ∑ j : Fin (12*degree ε d+2+1), activationCoefficients (degree ε d) j.val^2 ≤ 4 := by
    rw [←show (∑ j : Fin (12*degree ε d+2+1), primalActivationCoefficients (degree ε d) j.val^2) =
      (∑ j : Fin (12*degree ε d+2+1), activationCoefficients (degree ε d) j.val^2) by
        simp only [primalActivationCoefficients,neg_sq],primalActivationCoefficients_mass]
    exact hcoef
  have hm := h.2.2.2.2.1
  unfold retainedWith at hm
  rw [retained_leadingVariance_eq _ _ _ _ h.2.2.1] at hm
  have hbound := deep_stem_energy (K:=degree ε d) (D:=12*degree ε d+2) (N:=N d) (T:=⌈4*Real.log (d:ℝ)⌉₊)
    h.1 (by dsimp [aspect]; positivity) hg.2
    (show (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 from le_of_eq (by unfold aspect; ring))
    f (retained_support_proper _ _ _ _ h.2.2.1) hm hc
  apply hbound.trans
  have ht := deep_decay h.1 (Nat.le_ceil (4*Real.log (d:ℝ)))
  nlinarith only [ht]

private theorem deep_stem_integrable (γ : ℝ) (N T : ℕ) (H : FramedCombination) :
    Integrable (fun v : Fin m → Fin d → ℝ => frobInner (deepStems v γ N T H) (deepStems v γ N T H))
      (gaussianSample d m) := by
  have hp (i j : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => deepStems v γ N T H i j) := by
    simp only [deepStems,verticalLevel,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ fun l _ => (IsPolyFn.sum _ fun τ _ =>
      (((FramedShape.stem l τ.wrap).toShape.matrix_isPolyFn i j).smul _).smul _).smul _
  apply IsPolyFn.integrable
  simp only [frobInner_eq_sum]
  exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => (hp i j).mul (hp i j)

/-- The Frobenius norm of the omitted stems has every positive power bound. -/
theorem deep_stem_frob_good {ε η : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4) (hη : 0 < η)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (N : ℕ → ℕ) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let T := ⌈4*Real.log (d:ℝ)⌉₊
      let H := source ε c (witness hε hu).size d
      let Z := deepStems v (aspect d (m d)) (N d) T H
      frobInner Z Z ≤ ((d:ℝ)^η)^2) := by
  let Z := fun d (v : Fin (m d) → Fin d → ℝ) => deepStems v (aspect d (m d)) (N d)
    ⌈4*Real.log (d:ℝ)⌉₊ (source ε c (witness hε hu).size d)
  have hE : GaussianSampleGood (fun d v => frobInner (Z d v) (Z d v) ≤ ((d:ℝ)^η)^2) := by
    have ht := ((tendsto_rpow_neg_atTop (by positivity : 0 < 2*η)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (512^2:ℝ)
    apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
    filter_upwards [calibrated_deep_stem_energy hε hu hs fam N,eventually_ge_atTop (1:ℕ)] with d h hd
    have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    let E := fun v => frobInner (Z d v) (Z d v)
    have hi : Integrable E (gaussianSample d (m d)) := deep_stem_integrable _ _ _ _
    have hp := GaussianPairCollisionProbability.nonnegative_moment_tail_le (gaussianSample d (m d))
      E (fun _ => frobInner_self_nonneg _) 1 (by simpa using hi) (((d:ℝ)^η)^2) _
      (by positivity) (by simpa only [E,Z,pow_one] using h)
    simp only [not_le]
    apply hp.trans
    apply ENNReal.ofReal_le_ofReal
    rw [pow_one,←Real.rpow_natCast ((d:ℝ)^η) 2,←Real.rpow_mul hd0.le]
    simp only [Nat.cast_ofNat]
    apply le_of_eq
    change 512^2 / (d:ℝ)^(η*2) = 512^2 * (d:ℝ)^(-(2*η))
    rw [Real.rpow_neg hd0.le,div_eq_mul_inv,mul_comm η]
  exact hE

/-- The deep part of the actual projected scalar costs every strictly positive
power, on both calibrated samples and for arbitrary long caps. -/
theorem deep_stem_pairing_good {ε η : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4) (hη : 0 < η)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (N : ℕ → ℕ) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let T := ⌈4*Real.log (d:ℝ)⌉₊
      let H := source ε c (witness hε hu).size d
      |frobInner (projPerp v (1:Mat d)) (deepStems v (aspect d (m d)) (N d) T H)| ≤ 64*(d:ℝ)^η) := by
  let Z := fun d (v : Fin (m d) → Fin d → ℝ) => deepStems v (aspect d (m d)) (N d)
    ⌈4*Real.log (d:ℝ)⌉₊ (source ε c (witness hε hu).size d)
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hE := deep_stem_frob_good hε hu hs hη fam N
  apply (hE.and (inverse_gates ha)).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,eventually_ge_atTop (1:ℕ)]
    with d hg hm hd v h
  have hM := (gramMatrix_inv_eq_rankOne (by omega : d ≠ 0) v (isUnit_det_of_mp_window hg.1 hg.2 h.2.1)).1
  have hy := (WishartProjection.frob_projected_identity_le_wishartStatistic hm.2.2.ne' v hM).trans h.2.2.1
  exact abs_pair_le (by norm_num) (by positivity) (by norm_num;exact hy) h.1

private theorem short_cap_room {d : ℕ} (hd : 1 ≤ Real.log (d:ℝ)) :
    ⌈4*Real.log (d:ℝ)⌉₊ + 2 ≤ ⌈1280*Real.log (d:ℝ)⌉₊ := by
  have hl := Nat.ceil_lt_add_one (by linarith : 0 ≤ 4*Real.log (d:ℝ))
  have hu := Nat.le_ceil (1280*Real.log (d:ℝ))
  exact_mod_cast (show (⌈4*Real.log (d:ℝ)⌉₊:ℝ)+2 ≤ (⌈1280*Real.log (d:ℝ)⌉₊:ℝ) by linarith)

/-- The original signed reference pairing differs by at most O(d^η) from the
unit-coefficient prefix of length ceil(4 log d), with the same-sample source term. -/
theorem reference_short_stem_error_good {ε η : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4) (hη : 0 < η)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let T := ⌈4*Real.log (d:ℝ)⌉₊
      let H := source ε c (witness hε hu).size d
      let Y := projPerp v (1:Mat d)
      |frobInner Y (collisionConvolution v γ H+(1-γ)⁻¹ • evaluateFramed v H) -
        frobInner Y ((∑ l ∈ Finset.range T, verticalLevel v l H) + ((1-γ)⁻¹*γ) • evaluateFramed v H)|
        ≤ (10^11+64)*(d:ℝ)^η) := by
  let N := fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  apply ((native_pair_error_good hε hu hs hη fam).and (deep_stem_pairing_good hε hu hs hη fam N)).mono
  filter_upwards [ha.aspect_range,hlog] with d hg hd v h
  let γ := aspect d (m d)
  let H := source ε c (witness hε hu).size d
  let T := ⌈4*Real.log (d:ℝ)⌉₊
  let Y := projPerp v (1:Mat d)
  have hcap : T+2 ≤ N d := short_cap_room hd
  have he := raw_eq_prefix_add_deep v (by dsimp [γ]; linarith [hg.2] : γ ≠ 1) H hcap
  let native := frobInner Y (nativeReceiver v γ H)
  let orig := frobInner Y (collisionConvolution v γ H+(1-γ)⁻¹ • evaluateFramed v H)
  let short := frobInner Y ((∑ l ∈ Finset.range T, verticalLevel v l H) + ((1-γ)⁻¹*γ) • evaluateFramed v H)
  have hh : native-short = frobInner Y (deepStems v γ (N d) T H) := by
    change frobInner Y (rawVerticalLeading v γ (N d) H + _) - _ = _
    rw [he]
    simp only [short,frobInner_add_right]
    ring
  have h₁ : |native-orig| ≤ 10^11*(d:ℝ)^η := h.1
  have h₂ : |native-short| ≤ 64*(d:ℝ)^η := hh ▸ h.2
  change |orig-short| ≤ _
  calc
    _ ≤ |orig-native| + |native-short| := abs_sub_le ..
    _ ≤ _ := by rw [abs_sub_comm orig native]; linarith

open ProjectedIdentityFeedback ProjectedIdentityRotation AngularProjection
open private near_trial_gates from roadmap.critical_window_construction
open private scale_subtraction from roadmap.critical_vertical_polynomial

/-- The normalized centered inverse path has bounded Frobenius norm with high
probability on any admissible schedule, on the same sample as the receiver. -/
theorem normalized_path_frob_good {m : ℕ → ℕ} (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let P := ((d:ℝ)⁻¹) • centeredPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0)
      frobInner P P ≤ 100000^2) := by
  apply (((identity_transfer_good ha).and (inverse_gates ha)).and (near_trial_gates ha)).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,eventually_ge_atTop (100:ℕ)]
    with d hg hm hd v h
  let γ := aspect d (m d)
  let L := mpLongInverseCap 1280 d 0
  let δ := polynomialScale v γ L
  let Y := verticalTraceFreePart (projPerp v (1:Mat d))
  let P := ((d:ℝ)⁻¹) • centeredPath v γ L
  let E := δ • Y + P
  have hd' : (100:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have hM := (gramMatrix_inv_eq_rankOne (by omega : d ≠ 0) v (isUnit_det_of_mp_window hg.1 hg.2 h.1.2.1)).1
  have hY := (frobInner_remove_trace_le (projPerp v (1:Mat d))).trans
    ((WishartProjection.frob_projected_identity_le_wishartStatistic hm.2.2.ne' v hM).trans h.1.2.2.1)
  have hδ0 : 0 ≤ δ := le_trans (by norm_num) h.1.1.1
  have hdiff : |δ-identityFeedbackScale v/(d:ℝ)| ≤ 32/(d:ℝ)^3 := by
    rw [show δ-identityFeedbackScale v/(d:ℝ) = (mpLiftedInverseError v γ L (traceFreeGram v) 1).trace/(d:ℝ)^2
      from scale_subtraction (by omega) v γ L,abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
    exact (div_le_div_of_nonneg_right
      (MiddleTailSourceVariance.abs_trace_le_of_qfBound h.1.2.2.2) (sq_nonneg _)).trans_eq (by field_simp)
  have hf := identityFeedbackScale_le_of_window_h2 (by omega) hm.2.1 v hg.1 hg.2 h.2.1 h.2.2.1
  have hδ : δ ≤ 633 := by
    have hb : identityFeedbackScale v/(d:ℝ) ≤ 601 := (div_le_iff₀ hd0).mpr hf
    have hp : 32/(d:ℝ)^3 ≤ 32 := div_le_self (by norm_num) (one_le_pow₀ (by linarith))
    linarith only [(abs_le.mp hdiff).2,hb,hp]
  have hE : frobInner E E ≤ 4160^2 := by
    apply (MiddleTailSourceVariance.frob_le_dim_of_qfBound h.1.1.2 (by positivity)).trans
    have hd1 : 1 ≤ (d:ℝ) := by linarith
    have hpow : 1 ≤ (d:ℝ)^5 := one_le_pow₀ hd1
    rw [show (d:ℝ)*(4160/(d:ℝ)^3)^2 = 4160^2/(d:ℝ)^5 by field_simp]
    exact div_le_self (by norm_num) hpow
  have he : P = E+(-δ) • Y := by simp [E]
  have hy : frobInner Y Y ≤ 4096 := hY
  have hy' := mul_le_mul (pow_le_pow_left₀ hδ0 hδ 2) hy (frobInner_self_nonneg _) (by norm_num)
  change frobInner P P ≤ _
  rw [he]
  apply (frob_two_add_le ..).trans
  rw [frob_smul_self,neg_sq]
  linarith only [hE,hy']

/-- The short polynomial uses the long centered inverse path against a single
unit-weight stem prefix and the signed source matrix. -/
noncomputable def shortNativeScalar (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) : ℝ :=
  frobInner (((d:ℝ)⁻¹) • centeredPath v γ (mpLongInverseCap 1280 d 0))
    ((∑ l ∈ Finset.range ⌈4*Real.log (d:ℝ)⌉₊, verticalLevel v l H) + ((1-γ)⁻¹*γ) • evaluateFramed v H)

/-- Removing every stem deeper than the short logarithmic cap changes the
actual inverse-free signed scalar by at most O(d^η) with high probability. -/
theorem native_short_scalar_error_good {ε η : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4) (hη : 0 < η)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let H := source ε c (witness hε hu).size d
      |nativePathScalar v γ H - shortNativeScalar v γ H| ≤ 100000*(d:ℝ)^η) := by
  let N := fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  apply ((normalized_path_frob_good ha).and (deep_stem_frob_good hε hu hs hη fam N)).mono
  filter_upwards [ha.aspect_range,hlog] with d hg hd v h
  let γ := aspect d (m d)
  let H := source ε c (witness hε hu).size d
  let T := ⌈4*Real.log (d:ℝ)⌉₊
  let P := ((d:ℝ)⁻¹) • centeredPath v γ (mpLongInverseCap 1280 d 0)
  have he := raw_eq_prefix_add_deep v (by dsimp [γ]; linarith [hg.2] : γ ≠ 1) H (short_cap_room hd)
  have he' : nativePathScalar v γ H - shortNativeScalar v γ H = frobInner P (deepStems v γ (N d) T H) := by
    unfold nativePathScalar shortNativeScalar nativeReceiver
    rw [he]
    simp only [frobInner_add_right]
    dsimp only [P]
    ring
  change |nativePathScalar v γ H - shortNativeScalar v γ H| ≤ _
  rw [he']
  exact abs_pair_le (by norm_num) (by positivity) h.1 h.2

/-- A power bound for just the shortened polynomial supplies the full native
scalar criterion. -/
theorem native_path_of_short_scalar {ε β : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4) (hβ : 0 < β)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    {M : ℝ} (hM : 0 ≤ M) (hh : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      |shortNativeScalar v (aspect d (m d)) (source ε c (witness hε hu).size d)| ≤ M*(d:ℝ)^β)) :
    NativePathPower β ε m c (witness hε hu).size := by
  refine ⟨100000+M,by positivity,?_⟩
  apply ((native_short_scalar_error_good hε hu hs hβ fam).and hh).mono
  filter_upwards with d v h
  let γ := aspect d (m d)
  let H := source ε c (witness hε hu).size d
  have hp := abs_sub_le (nativePathScalar v γ H) (shortNativeScalar v γ H) 0
  simp only [sub_zero] at hp
  change |nativePathScalar v γ H| ≤ _
  have h₁ : |nativePathScalar v γ H-shortNativeScalar v γ H| ≤ 100000*(d:ℝ)^β := h.1
  have h₂ : |shortNativeScalar v γ H| ≤ M*(d:ℝ)^β := h.2
  linarith only [hp,h₁,h₂]

end EllipsoidFitting.Roadmap.VerticalPolynomial
