import roadmap.critical_vertical_tasks

/-! The signed scalar in the vertical certificate can be tested against the logarithmic
polynomial inverse path. The transverse bound absorbs the error in the projected-identity
direction even when the unprojected collision matrix has unknown Frobenius norm. -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne MPInverse CompressedLiftGram ProjectedIdentityFeedback
  AngularProjection ProjectedIdentityRotation

open private tf_smul from roadmap.critical_vertical_polynomial
open private near_trial_gates source_energy_good_at from roadmap.critical_window_construction
open private inverse_gates from roadmap.critical_vertical_polynomial
open private inverse_trace_le from roadmap.critical_vertical_tasks
open private centeredPath_poly from roadmap.angular

variable {d m : ℕ}

private theorem abs_pair_le {A B : Mat d} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : frobInner A A ≤ a^2) (hB : frobInner B B ≤ b^2) :
    |frobInner A B| ≤ a*b := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ha hb)).mp
  rw [sq_abs, mul_pow]
  exact (frobInner_sq_le_self_mul_self A B).trans
    (mul_le_mul hA hB (frobInner_self_nonneg _) (sq_nonneg _))

private theorem pair_smul_right (A B : Mat d) (s : ℝ) :
    frobInner A (s • B) = s*frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm B A]

/-- Scalar comparison for a traceless base and source. Only the component of the
base transverse to the projected identity needs an absolute norm bound. -/
theorem signed_path_comparison {Y B X P : Mat d} {δ s : ℝ}
    (hd : 1 ≤ (d:ℝ)) (hδ : 1/8192 ≤ δ) (hs : |s| ≤ 4)
    (hB : B.trace = 0) (hX : X.trace = 0)
    (hY : frobInner Y Y ≤ 64^2) (ht : |Y.trace|⁻¹ ≤ 601)
    (hsrc : frobInner X X ≤ (4*(d:ℝ))^2)
    (hT : QFBound (verticalTraceFreePart (B-(frobInner Y B/Y.trace) • Y)) 1)
    (hE : frobInner (δ • verticalTraceFreePart Y+P) (δ • verticalTraceFreePart Y+P) ≤
      (1/(10^12*(d:ℝ)))^2) :
    |frobInner Y (B+s • X)| ≤ 16384*(3+|frobInner P (B+s • X)|) := by
  let E := δ • verticalTraceFreePart Y + P
  let T := verticalTraceFreePart (B-(frobInner Y B/Y.trace) • Y)
  let Z := B+s • X
  let t := frobInner Y Z
  let e : ℝ := 1/(10^12*(d:ℝ))
  have hd0 := zero_lt_one.trans_le hd
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hTY : frobInner (verticalTraceFreePart Y) (verticalTraceFreePart Y) ≤ 64^2 :=
    (frobInner_remove_trace_le Y).trans hY
  have hef := abs_pair_le he (by norm_num : (0:ℝ) ≤ 64) hE hTY
  have hET : |frobInner E T| ≤ e*(d:ℝ) := by
    apply abs_pair_le he hd0.le hE
    apply (MiddleTailSourceVariance.frob_le_dim_of_qfBound hT zero_le_one).trans
    simpa using le_self_pow₀ hd (by decide : 2 ≠ 0)
  have hEX := abs_pair_le he (by positivity : 0 ≤ 4*(d:ℝ)) hE hsrc
  have hYX := abs_pair_le (by norm_num : (0:ℝ) ≤ 64) (by positivity : 0 ≤ 4*(d:ℝ)) hY hsrc
  have hZ : Z.trace = 0 := by simp [Z,Matrix.trace_add,Matrix.trace_smul,hB,hX]
  have hYZ : frobInner (verticalTraceFreePart Y) Z = t := by
    rw [verticalTraceFreePart,frobInner_comm,frobInner_sub_right,pair_smul_right,
      frobInner_one_right,hZ,mul_zero,sub_zero,frobInner_comm]
  have hsplit : T+(frobInner Y B/Y.trace) • verticalTraceFreePart Y = B := by
    rw [show T = _ from verticalTraceFreePart_sub B _,tf_smul,sub_add_cancel]
    simp [verticalTraceFreePart,hB]
  have hobs : δ*t + frobInner P Z = frobInner E T +
      (frobInner Y B/Y.trace)*frobInner E (verticalTraceFreePart Y) + s*frobInner E X := by
    calc
      _ = frobInner E Z := by simp only [E,frobInner_add_left,frobInner_smul_left,hYZ]
      _ = _ := by
        change frobInner E (B+s • X) = _
        nth_rw 1 [← hsplit]
        rw [frobInner_add_right,frobInner_add_right,pair_smul_right,pair_smul_right]
  have hb : |frobInner Y B| ≤ |t| + 1024*(d:ℝ) := by
    have hh : frobInner Y B = t - s*frobInner Y X := by
      simp [t,Z,frobInner_add_right,pair_smul_right]
    rw [hh]
    apply (abs_sub ..).trans
    rw [abs_mul]
    gcongr |t| + ?_
    exact (mul_le_mul hs hYX (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hline : |(frobInner Y B/Y.trace)*frobInner E (verticalTraceFreePart Y)| ≤
      (|t|+1024*(d:ℝ))*(601*(e*64)) := by
    rw [abs_mul,abs_div,div_eq_mul_inv,mul_assoc]
    exact mul_le_mul hb (mul_le_mul ht hef (abs_nonneg _) (by norm_num))
      (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _)) (by positivity)
  have hed : e*(d:ℝ) = 1/10^12 := by dsimp [e]; field_simp
  have he1 : e ≤ 1/10^12 := by
    calc e ≤ e*d := le_mul_of_one_le_right he hd
         _ = _ := hed
  have hsm : |s*frobInner E X| ≤ 16*(e*d) := by
    rw [abs_mul]
    exact (mul_le_mul hs hEX (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hmain : |δ*t| ≤ e*d + (|t|+1024*(d:ℝ))*(601*(e*64)) +
      16*(e*d) + |frobInner P Z| := by
    rw [show δ*t = (frobInner E T +
      (frobInner Y B/Y.trace)*frobInner E (verticalTraceFreePart Y) + s*frobInner E X) -
        frobInner P Z by linarith only [hobs]]
    exact (abs_sub ..).trans (add_le_add_left ((abs_add_le ..).trans
      (add_le_add ((abs_add_le ..).trans (add_le_add hET hline)) hsm)) _)
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ δ)] at hmain
  change |t| ≤ 16384*(3+|frobInner P Z|)
  nlinarith only [hmain,hed,mul_le_mul_of_nonneg_right hδ (abs_nonneg t),
    mul_le_mul_of_nonneg_right he1 (abs_nonneg t),abs_nonneg t]

/-- The signed scalar polynomial obtained by contracting the base and source against the
centered inverse path. -/
noncomputable def signedPathScalar (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) :=
  frobInner (((d:ℝ)⁻¹) • centeredPath v γ (mpLongInverseCap 1280 d 0))
    (baseMatrix v γ H + (1-γ)⁻¹ • evaluateFramed v H)

theorem signedPathScalar_poly (hd : 0 < d) (γ : ℝ) (H : FramedCombination) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => signedPathScalar v γ H) := by
  simp only [signedPathScalar,frobInner_eq_sum,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ =>
    ((centeredPath_poly hd γ _ i j).smul _).mul
      ((baseMatrix_poly γ H i j).add ((evaluateFramed_isPolyFn H i j).smul _))

/-- On every admissible family of variance at most one, the transverse estimate alone
bounds the signed projected-identity scalar by its polynomial observable. -/
theorem signed_path_comparison_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ)
    (hc : ∀ᶠ d in atTop, c d 1 = 0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    (hbase : TransverseBaseTask ε m c S) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let H := source ε c S d
      |frobInner (projPerp v (1:Mat d)) (baseMatrix v γ H+(1-γ)⁻¹ • evaluateFramed v H)| ≤
        16384*(3+|signedPathScalar v γ H|)) := by
  obtain ⟨r,hr,hmat⟩ := hbase
  apply ((((hmat.and (identity_transfer_good ha)).and (near_trial_gates ha)).and
    (inverse_gates ha)).and (source_energy_good_at c S (degree ε) (degree_tendsto hu) hc hv)).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,eventually_ge_atTop (10^16:ℕ),
    hr.bound zero_lt_one,(degree_tendsto hu).eventually_ge_atTop 1] with d hg hm hd hrad hk v h
  obtain ⟨⟨⟨⟨hb,hpath⟩,ht⟩,hi⟩,hsrc⟩ := h
  let γ := aspect d (m d)
  let H := source ε c S d
  let Y := projPerp v (1:Mat d)
  have hd' : (10^16:ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ (d:ℝ) := by linarith
  have hd0 := zero_lt_one.trans_le hd1
  have hs : |(1-γ)⁻¹| ≤ 4 := by
    have hpos : 0 < 1-γ := by dsimp [γ]; linarith only [hg.2]
    rw [abs_of_nonneg (inv_nonneg.mpr hpos.le),←one_div,div_le_iff₀ hpos]
    dsimp [γ]; linarith only [hg.2]
  have hM := (gramMatrix_inv_eq_rankOne (by omega : d ≠ 0) v
    (isUnit_det_of_mp_window hg.1 hg.2 hi.1)).1
  have hY := (WishartProjection.frob_projected_identity_le_wishartStatistic hm.2.2.ne' v hM).trans hi.2.1
  have hk1 : (1:ℝ) ≤ degree ε d := by exact_mod_cast hk
  have hr1 : r d ≤ 1 := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs,one_mul, inverseDegreeCube,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hrad.trans
      (show 1*‖inverseDegreeCube (degree ε) d‖ ≤ 1 by
        rw [one_mul,inverseDegreeCube, Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num))
  have hkR : (degree ε d:ℝ) ≤ 2*(d:ℝ)^(1/4:ℝ) :=
    (degree_bounds hu (by omega : 1 ≤ d)).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd1 (by unfold exponent; linarith)) (by norm_num))
  have hX : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤ (4*(d:ℝ))^2 := calc
    _ ≤ (d:ℝ)*(degree ε d:ℝ)^4 := hsrc
    _ ≤ (d:ℝ)*(2*(d:ℝ)^(1/4:ℝ))^4 := by gcongr
    _ = _ := by rw [mul_pow,←Real.rpow_mul_natCast hd0.le]; norm_num; ring
  have he : (d:ℝ)*(4160/(d:ℝ)^3)^2 ≤ (1/(10^12*(d:ℝ)))^2 := calc
    _ ≤ (d:ℝ)^2*(4160/(d:ℝ)^3)^2 := by gcongr; exact le_self_pow₀ hd1 (by decide)
    _ = ((d:ℝ)*(4160/(d:ℝ)^3))^2 := (mul_pow ..).symm
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      field_simp
      linarith only [hd']
  exact signed_path_comparison hd1 hpath.1 hs (base_trace_zero (by omega) v γ H)
    (VerticalMPCollision.evaluateFramed_trace_eq_zero v H) (by norm_num; exact hY)
    (inverse_trace_le (by omega) hm.2.1 v hg.1 hg.2 ht.1 ht.2.1) hX (hb.mono hr1)
    ((MiddleTailSourceVariance.frob_le_dim_of_qfBound hpath.2 (by positivity)).trans he)

/-- The signed inverse path can also be evaluated entirely in the sample-row space.
Its normalization is a single inverse dimension. -/
theorem signedPathScalar_eq_row_test (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (H : FramedCombination) :
    signedPathScalar v γ H = (d:ℝ)⁻¹ *
      ((aeval (traceFreeGram v) (mpInversePolynomial γ (mpLongInverseCap 1280 d 0)) *ᵥ
        sampleNormVector v) ⬝ᵥ constraintMap v (baseMatrix v γ H + (1-γ)⁻¹ • evaluateFramed v H)) := by
  let Z := baseMatrix v γ H + (1-γ)⁻¹ • evaluateFramed v H
  have ht : Z.trace = 0 := by
    simp [Z,Matrix.trace_add,Matrix.trace_smul,base_trace_zero hd,
      VerticalMPCollision.evaluateFramed_trace_eq_zero]
  rw [signedPathScalar,frobInner_smul_left]
  congr 1
  change frobInner (verticalTraceFreePart (liftMap v _)) Z = _
  rw [verticalTraceFreePart,frobInner_comm,frobInner_sub_right,pair_smul_right,
    frobInner_one_right,ht,mul_zero,sub_zero,frobInner_liftMap_right,dotProduct_comm]

/-- Polynomial high-probability hypothesis tested by the seven-fourths scalar task. -/
def SignedPathPower (β ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
    |signedPathScalar v (aspect d (m d)) (source ε c S d)| ≤ M*(d:ℝ)^β)

/-- A power bound on the explicit polynomial test supplies the reference scalar at
the same power on either calibrated schedule. -/
theorem reference_pairing_of_signed_path {ε β : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    (hβ : 0 < β) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hbase : TransverseBaseTask ε m c (witness hε hu).size)
    (hpoly : SignedPathPower β ε m c (witness hε hu).size) :
    ReferencePairingPower β ε m c (witness hε hu).size := by
  let S := (witness hε hu).size
  have hdata : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧ (∀ᶠ d in atTop, c d 1 = 0) ∧
      (∀ᶠ d in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(witness hε hu).endpointPrimalAdmissible,
        (witness hε hu).eventually_primal_coefficients.mono (fun _ h => h.1),
        (witness_primal_variance hε hu hs).mono (fun _ h => h.2)⟩
    · exact ⟨(witness hε hu).endpointDualAdmissible,
        (witness hε hu).eventually_dual_coefficients.mono (fun _ h => h.1),
        (witness_dual_variance hε hu hs).mono (fun _ h => h.2)⟩
  let k := fun d : ℕ => ⌈(d:ℝ)^(β/3)⌉₊
  have hk : Tendsto k atTop atTop := tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (by positivity : 0<β/3)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  obtain ⟨M,hM,hpoly⟩ := hpoly
  refine ⟨16384*(3+M)+8*10^16,by positivity,?_⟩
  apply (((signed_path_comparison_good hε hu hdata.1 c S hdata.2.1 hdata.2.2 hbase).and hpoly).and
    (schur_pairing_good_at hdata.1 c S hdata.2.1 hdata.2.2 k hk)).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v h
  let γ := aspect d (m d)
  let H := source ε c S d
  let X := (1-γ)⁻¹ • evaluateFramed v H
  let B := baseMatrix v γ H
  let R := collisionConvolution v γ H
  let Y := projPerp v (1:Mat d)
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hw := Real.one_le_rpow hd1 hβ.le
  have hkR : (k d:ℝ) ≤ 2*(d:ℝ)^(β/3) := (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)).le.trans
    (by linarith [Real.one_le_rpow hd1 (show 0 ≤ β/3 by positivity)])
  have hkpow : (k d:ℝ)^3 ≤ 8*(d:ℝ)^β := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hkR 3).trans_eq
    rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg _),show β/3*((3:ℕ):ℝ) = β by ring]
    ring
  change |frobInner Y (R+X)| ≤ _
  rw [show R+X = (B+X)-(B-R) by abel,frobInner_sub_right]
  apply (abs_sub ..).trans
  have h₁ : |frobInner Y (B+X)| ≤ 16384*(3+|signedPathScalar v γ H|) := h.1.1
  have h₂ : |signedPathScalar v γ H| ≤ M*(d:ℝ)^β := h.1.2
  have h₃ : |frobInner Y (B-R)| ≤ 10^16*(k d:ℝ)^3 := h.2
  nlinarith only [h₁,h₂,h₃,hkpow,hw]

end EllipsoidFitting.Roadmap.VerticalPolynomial
