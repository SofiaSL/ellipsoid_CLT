import roadmap.critical_intermediate_mixed_initial
import roadmap.critical_intermediate_creation
import roadmap.critical_intermediate_raw_forcing

/-! Fourth moments of the measured initial collision control the mean of the
direct trial weights. Multiplying this mean by the angular projected identity
pays the scalar-matrix term in the restored-column constraint. -/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  RemainingScaffold Quantitative.polynomialWitness VerticalTailVariance HorizontalMPEvolution
  InitialWrapHermite InitialRootedWick.SourcePins CompressedLiftGram VerticalLongNormalOccupied
  RemainingScaffold.RadialCoefficientTransfer VerticalLongFiniteCoefficients HorizontalSpaceSupport
  FreshBoundaryCovariance MPInsertion.GaussianIBP HorizontalSourceMoments
open private initial_linear from proof.polynomial.vertical.initial_hilbert
open private near_trial_gates near_source_rows from roadmap.critical_window_construction

private theorem activation_initial_hilbert_fourth {d m K : ℕ} (f : DerivationTree →₀ ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hh : ∀ j, 2 ≤ j → j ≤ 12*K+2 →
      (∫v : Fin m → Fin d → ℝ, (horizontalPositiveInitialCollision (properHorizontalChain f j) v^4).trace
        ∂gaussianSample d m) ≤ A) :
    let X := horizontalPositiveInitialCollision (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f)
      (d:=d) (m:=m)
    (∫v, (frobInner (X v) (X v))^2 ∂gaussianSample d m) ≤ 4^4*((d:ℝ)*A) := by
  intro X
  let s := Finset.univ.filter (fun j : Fin (12*K+2+1) => 2 ≤ j.val)
  let b := fun j : Fin (12*K+2+1) => activationCoefficients K j.val
  let C := fun (j : Fin (12*K+2+1)) (v : Fin m → Fin d → ℝ) =>
    horizontalPositiveInitialCollision (properHorizontalChain f j.val) v
  let E := fun j v => frobInner (C j v) (C j v)
  let L := ∑ j∈s, |b j|
  let μ := gaussianSample d m
  have hL : L ≤ 4 := activation_nonlinear_abs_sum K
  have hn : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hI (j) : Integrable (fun v => (E j v)^2) μ :=
    frob_pow_integrable _ (horizontalPositiveInitialCollision_isPolyFn _) 2
  have hb (j) (hj : j∈s) : (∫v,(E j v)^2 ∂μ) ≤ d*A := by
    have ht := (IsPolyFn.trace_pow (d:=d) (m:=m)
      (horizontalPositiveInitialCollision_isPolyFn (properHorizontalChain f j.val)) 4).integrable
    apply (integral_mono (hI j) (ht.const_mul (d:ℝ)) (fun v => ?_)).trans
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hh _ (Finset.mem_filter.mp hj).2 (by omega)) (Nat.cast_nonneg _)
    · simpa only [E,C,Nat.reduceSubDiff,pow_one,Nat.reduceMul] using
        GeometricWord.frobInner_pow_le_trace_pow (horizontalPositiveInitialCollision_isSymm (properHorizontalChain f j.val) v) 2 (by decide)
  have he (Y : Mat d) : ‖frobeniusCoordinates d Y‖^4 = (frobInner Y Y)^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,frobeniusCoordinates_norm_sq]
  have hlin (v : Fin m → Fin d → ℝ) : X v = ∑j∈s, b j • C j v := by
    obtain ⟨F,hF⟩ := initial_linear v
    dsimp only [X,C];simp only [hF,properHorizontalPolynomial,map_sum,map_smul,b,s]
  apply (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_finsetSum s (fun j _ => (hI j).const_mul |b j|)).const_mul (L^3))
    (.of_forall (fun v => ?_))).trans
  · simp only [integral_const_mul,integral_finsetSum _ (fun j _ => (hI j).const_mul _)]
    have h := Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hb j hj) (abs_nonneg (b j)))
    rw [←Finset.sum_mul] at h
    apply (mul_le_mul_of_nonneg_left h (pow_nonneg hn 3)).trans
    calc L^3*(L*((d:ℝ)*A)) = L^4*((d:ℝ)*A) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hL _) (by positivity)
  · rw [←he,hlin,map_sum]
    simpa only [map_smul,he, Nat.reduceSubDiff,L,E] using
      norm_weighted_sum_pow_le s b (fun j => frobeniusCoordinates d (C j v)) 4 (by decide)

/-- All positive initial collisions, including repeated root rows, fit
Frobenius radius d^(17/40) on the full intermediate degree schedule. -/
theorem intermediate_initial_hilbert_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let X := horizontalPositiveInitialCollision (source ε c (witness hε hu).size d) v
      frobInner X X ≤ (d:ℝ)^(17/20:ℝ)) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  let B := (5:ℝ)^4*(12*lowProfileConstant+2)
  have hB : 0 ≤ B := by dsimp only [B,lowProfileConstant];positivity
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/55)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (4^4*B)
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [feedback_dimensions ha,ProfileEscape.calibrated_profile_inputs hε hu fam,
    calibrated_created_profile_dimensions hε hu hκ fam,eventually_ge_atTop (512:ℕ)] with
    d hdim hdata ⟨hNd,hvol,hlarge⟩ hd
  let f := retainedWith ε c (witness hε hu).size d
  let D := 12*degree ε d+2
  let S := (witness hε hu).size d
  let N := 2*(D*S+⌈1280*Real.log (d:ℝ)⌉₊)+1
  let H := source ε c (witness hε hu).size d
  let X := horizontalPositiveInitialCollision H (d:=d) (m:=m d)
  let U := (d:ℝ)^(17/20:ℝ)
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hdata.1
  have hU : 0 < U := Real.rpow_pos_of_pos hd0 _
  obtain ⟨hp,hs,hv,_⟩ := hdata.2.2.2
  have htrace (j) (hj : 2 ≤ j) (hjD : j ≤ D) := mixed_initial_chain_trace_fourth hd (hd.trans hdata.2.2.1)
    hdata.2.1 hdim.2.1 (γ:=aspect d (m d)) (by unfold aspect;positivity) (by unfold aspect;exact le_of_eq (by ring))
    hp hs hv hj (show 2*(j*S)+1 ≤ N by have := Nat.mul_le_mul_right S hjD;dsimp only [N];omega)
    (hNd.trans hdata.2.2.1) hNd hvol hlarge
  have he := activation_initial_hilbert_fourth f (by positivity : 0 ≤ B*(d:ℝ)^(15/22:ℝ)) htrace
  have hi := frob_pow_integrable X (horizontalPositiveInitialCollision_isPolyFn H) 2
  apply ((hi.div_const (U^2)).measure_le_integral (.of_forall fun _ => by positivity)
    (s:={v | ¬ frobInner (X v) (X v) ≤ U}) (fun _ hv => (one_le_div (sq_pos_of_pos hU)).mpr
      (pow_le_pow_left₀ hU.le (le_of_not_ge hv) 2))).trans
  rw [integral_div]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right he (sq_nonneg _)).trans_eq
  dsimp only [U,Function.comp_apply]
  rw [←Real.rpow_mul_natCast hd0.le, show (-(1/55):ℝ)=(1+15/22)-(17/20)*2 by norm_num,
    Real.rpow_sub hd0,Real.rpow_add hd0,Real.rpow_one]
  ring

private theorem direct_mean_of_initial {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hini : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let X := horizontalPositiveInitialCollision (source ε c (witness hε hu).size d) v
      frobInner X X ≤ (d:ℝ)^(17/20:ℝ))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      |sampleAverage (d:=d) (directSourceWeight (source ε c (witness hε hu).size d)
        (verticalDiagonalPolynomial (d:=d) (aspect d (m d))) v)| ≤ 320*(d:ℝ)^(213/500:ℝ)) := by
  let S := (witness hε hu).size
  obtain ⟨ha,hc⟩ : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧
      (∀ᶠ d : ℕ in atTop,c d 1=0) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(witness hε hu).endpointPrimalAdmissible,(witness hε hu).eventually_primal_coefficients.mono (fun _ h => h.1)⟩
    · exact ⟨(witness hε hu).endpointDualAdmissible,(witness hε hu).eventually_dual_coefficients.mono (fun _ h => h.1)⟩
  apply ((((near_trial_gates ha).and (calibrated_measured_stem_gates hε hu fam)).and hini).and
    ((intermediate_used_row_good hε hu hκ fam).and (intermediate_mp_forcing_good hε hu hκ fam))).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,hc,eventually_ge_atTop (1:ℕ),
    near_source_rows hε hu S _ (witness_size_le hε hu) c (ha.aspect_range.mono fun _ h => h.1),
    horizon_fourth_rpow (by norm_num : (0:ℝ)<1/1000)] with d hg hdim hc hd rows hlog v h
  let γ := aspect d (m d)
  let H := source ε c S d
  let J := ⌈1280*Real.log (d:ℝ)⌉₊
  let T := J-2
  let u := (d:ℝ)^(17/40:ℝ)
  let U := 64*u
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hU : 0 ≤ U := by dsimp only [U,u];positivity
  have hu2 : u^2=(d:ℝ)^(17/20:ℝ) := by dsimp only [u];rw [←Real.rpow_mul_natCast hd0.le];norm_num
  have hsm : (d:ℝ)^(5/6:ℝ) ≤ u^2 := by rw [hu2];exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have hK : (degree ε d:ℝ)^6 ≤ U := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_bounds hu hd).2 6).trans
    rw [mul_pow,←Real.rpow_mul_natCast hd0.le]
    change 2^6*(d:ℝ)^(exponent ε*(6:ℝ)) ≤ 64*(d:ℝ)^(17/40:ℝ)
    norm_num only [show (2:ℝ)^6=64 by norm_num]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith only [hκ])) (by norm_num)
  have hrows : ∀τ∈H.support,τ.squares+T ≤ m d :=
    fun τ hτ => (Nat.add_le_add_left (Nat.sub_le J 2) _).trans (rows τ hτ)
  obtain ⟨⟨⟨hgate,hm⟩,hi⟩,hused,hmp⟩ := h
  have hb := inverse_scalar_of_raw_inputs H v γ hd hdim.2.1
    (properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ hc))
    (by unfold γ aspect;ring) hg.1 hg.2 hgate.1 T hrows hU
    (fun j hj => (hm j (hj.trans (Nat.sub_le J 2))).trans hK) (by
      rw [horizontalInitialLiftError_eq_usedRow_sub_positive]
      have hh := frob_scaled_sub_young 1 (usedRowCorrection v H) (horizontalPositiveInitialCollision H v)
      change frobInner (horizontalPositiveInitialCollision H v) (horizontalPositiveInitialCollision H v) ≤ _ at hi
      change frobInner (usedRowCorrection v H) (usedRowCorrection v H) ≤ _ at hused
      rw [←hu2] at hi
      dsimp only [U]
      nlinarith only [hh,hused,hi,hsm,sq_nonneg u]) (fun j hj => by
        apply (hmp j (hj.le.trans (Nat.sub_le J 2))).trans
        dsimp only [U];nlinarith only [hsm,sq_nonneg u])
  apply hb.trans
  have hp : (T+2:ℝ)^4 ≤ (d:ℝ)^(1/1000:ℝ) :=
    (pow_le_pow_left₀ (by positivity) (add_le_add (Nat.cast_le.mpr (Nat.sub_le J 2)) (le_refl (2:ℝ))) _).trans hlog
  calc _ ≤ 5*(d:ℝ)^(1/1000:ℝ)*U := by gcongr
       _ = _ := by dsimp only [U,u];rw [show (213/500:ℝ)=1/1000+17/40 by norm_num,Real.rpow_add hd0];ring

/-- The actual mean of the direct, same-sample trial weights is O(d^(213/500)). -/
theorem intermediate_direct_mean_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      |sampleAverage (d:=d) (directSourceWeight (source ε c (witness hε hu).size d)
        (verticalDiagonalPolynomial (d:=d) (aspect d (m d))) v)| ≤ 320*(d:ℝ)^(213/500:ℝ)) :=
  direct_mean_of_initial hε hu hκ fam (intermediate_initial_hilbert_good hε hu hκ fam)

private theorem scaled_identity_bound {d : ℕ} (hd : 0 < d) (Y : Mat d) {a b : ℝ}
    (ha : |a| ≤ 4) (hb : |b| ≤ 320*(d:ℝ)^(213/500:ℝ))
    (hy : QFBound Y (270336*(d:ℝ)^(-(1/2)+1/1000:ℝ))) :
    QFBound (verticalTraceFreePart ((a*b) • Y)) ((2*4*320*270336)*(d:ℝ)^(-(73/1000:ℝ))) := by
  have hc : |a*b| ≤ 4*(320*(d:ℝ)^(213/500:ℝ)) := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  have hi := mul_le_mul_of_nonneg_right hc (show 0 ≤ 270336*(d:ℝ)^(-(1/2)+1/1000:ℝ) by positivity)
  apply (verticalTraceFreePart_qf hd (hy.smul (a*b))).mono
  calc _ ≤ 2*(4*(320*(d:ℝ)^(213/500:ℝ))*(270336*(d:ℝ)^(-(1/2)+1/1000:ℝ))) :=
        mul_le_mul_of_nonneg_left hi (by norm_num)
       _ = _ := by
          rw [show (-(73/1000):ℝ)=213/500+(-(1/2)+1/1000) by norm_num,Real.rpow_add (Nat.cast_pos.mpr hd) (213/500:ℝ) (-(1/2)+1/1000)]
          ring

/-- The full scalar multiple of the projected identity inside the restored
constraint has quadratic-form radius O(d^(-73/1000)). -/
theorem intermediate_restored_identity_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (verticalTraceFreePart (meanCoefficient v (aspect d (m d)) (source ε c (witness hε hu).size d)
        • projPerp v (1:Mat d))) ((2*4*320*270336)*(d:ℝ)^(-(73/1000:ℝ)))) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  apply ((intermediate_direct_mean_good hε hu hκ fam).and
    (AngularProjection.angular_projection_rate ha (by norm_num : (0:ℝ)<1/1000))).mono
  filter_upwards [eventually_gt_atTop (0:ℕ),ha.aspect_range] with d hd hg v h
  let H := source ε c (witness hε hu).size d
  let γ := aspect d (m d)
  let w := directSourceWeight H (verticalDiagonalPolynomial (d:=d) γ) v
  have hp : 0 < 1-γ := by dsimp only [γ]; linarith only [hg.2]
  have hfac : |(1-γ)⁻¹| ≤ 4 := by
    rw [abs_of_pos (inv_pos.mpr hp),←one_div,div_le_iff₀ hp];dsimp only [γ];linarith only [hg.2]
  exact scaled_identity_bound hd (projPerp v (1:Mat d)) hfac h.1 h.2

end EllipsoidFitting.Roadmap.VerticalPolynomial
