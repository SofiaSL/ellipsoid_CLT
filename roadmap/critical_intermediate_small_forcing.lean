import roadmap.critical_intermediate_scalar_constant
import proof.polynomial.vertical.raw

/-! Finite-label losses, normal coordinates and centered double collisions
have aggregate squared energy O(K^35/d). At degree exponent 1/45 their
joint Frobenius radius is below the inverse-cube activation slack. -/

open Filter Topology Matrix Polynomial MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness HorizontalMPEvolution VerticalLongFiniteCoefficients
  VerticalLongNormalOccupied RemainingScaffold.VerticalLong
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.VerticalLong.DoubleHit
  HorizontalSourceMoments MPInsertion.GaussianIBP VerticalTailVariance CompressedLiftGram
  FreshBoundaryCovariance FreshBoundaryPairContractions VerticalRepeatedRowSplit InitialWrapHermite

/-- Squared input sizes of the finite-label, normal and centered double
components at a single depth. -/
noncomputable def smallInputEnergy {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) (j : Fin (L+1)) : ℝ :=
  let F := finiteCoefficientComponent H v γ L j
  let N := normalComponent H v L j
  let Z := centeredComponent H v L j
  frobInner F F + N ⬝ᵥ N + frobInner Z Z

private theorem small_input_nonneg {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) (j : Fin (L+1)) : 0 ≤ smallInputEnergy H v γ L j :=
  add_nonneg (add_nonneg (frobInner_self_nonneg _) (vector_energy_nonneg _)) (frobInner_self_nonneg _)

private theorem small_input_integrable {d m : ℕ} (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (γ : ℝ) (L : ℕ) (j : Fin (L+1)) :
    Integrable (fun v : Fin m → Fin d → ℝ => smallInputEnergy H v γ L j) (gaussianSample d m) := by
  have hF := frob_pow_integrable _ (finiteCoefficientComponent_isPolyFn (m:=m) (d:=d) H hH γ L j) 1
  have hN := normalComponent_energy_pow_integrable (m:=m) (d:=d) H L j 1
  have hZ := frob_pow_integrable _ (centeredComponent_isPolyFn (m:=m) (d:=d) H L j) 1
  simp only [pow_one] at hF hN hZ
  exact (hF.add hN).add hZ

theorem calibrated_small_input_energy {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop,
      (∫ v, ∑ j, smallInputEnergy (source ε c (witness hε hu).size d) v (aspect d (m d))
        (⌈1280*Real.log (d:ℝ)⌉₊+1) j ∂gaussianSample d (m d)) ≤ A*(degree ε d:ℝ)^35/d := by
  let C₀ := 45*(witnessCutoff+1)+10
  let C := 5*C₀+30
  let a := 512*15^2*5^2*C^2
  let b := C^2*256*C^4*15^2*5^2
  let c₁ := 4*(C^2*2^145*C^14*15^2*5^2)
  have hC₀ : 0< C₀ := by dsimp only [C₀]; linarith only [witnessCutoff_pos]
  have hC : 0< C := by dsimp only [C];positivity
  refine ⟨3*(a+b+c₁),by dsimp [a,b,c₁];positivity,?_⟩
  have hlim := (pow_div_dimension hu 2 (t:=1) (by unfold exponent; push_cast; linarith)).trans_tendsto
    (quadraticDegree.slack_tendsto (degree_tendsto hu))
  simp only [Real.rpow_one] at hlim
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  filter_upwards [ha.aspect_range,ProfileEscape.calibrated_profile_inputs hε hu fam,
    eventually_cap_near_optimal (κ:=1280) hu (by norm_num), (degree_tendsto hu).eventually_ge_atTop 1,
    hlim.eventually_le_const (inv_pos.mpr hC),feedback_dimensions ha]
    with d hg ⟨hd,_,_,hproper,hcost,hmass,_⟩ hcap hk hroom hdims
  let k : ℝ := degree ε d
  let D := 12*degree ε d+2
  let S := (witness hε hu).size d
  let V := 3*(D*S)+1
  let L := ⌈1280*Real.log (d:ℝ)⌉₊+1
  let W := 3*D*S+1+3*(L+2)
  let γ := aspect d (m d)
  let f := retained (c d) (degree ε d) D S
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hk1 : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk1
  have hk2 : 1≤ k^2 := one_le_pow₀ hk1
  have hk12 : k≤ k^2 := by simpa using (pow_le_pow_right₀ hk1 (show 1≤2 by decide))
  obtain ⟨hD,hT,hV,hW⟩ := calibrated_coordinate_dimensions hε hu hk hcap.2.2
  change (D:ℝ)+1≤15*k at hD
  change (⌈1280*Real.log (d:ℝ)⌉₊:ℝ)+1≤2*k at hT
  change (V:ℝ)+1≤ C₀*k^2 at hV
  change (V+⌈1280*Real.log (d:ℝ)⌉₊+2:ℝ)≤ C₀*k^2 at hW
  have hL : (L:ℝ)+1≤3*k := by dsimp only [L]; push_cast;linarith only [hk1,hT]
  have hV' : (V:ℝ)+1≤ C*k^2 := by dsimp only [C];nlinarith only [hV,mul_nonneg hC₀.le (sq_nonneg k)]
  have hW' : (W:ℝ)+1≤ C*k^2 := by
    have he : W=V+3*(L+2) := by dsimp only [W,V];simp only [Nat.mul_assoc]
    rw [he]; push_cast;dsimp only [C]
    nlinarith only [hV,hL,hk12,hk2,mul_nonneg hC₀.le (sq_nonneg k)]
  have hgW : ((4*(V+L+1)+3:ℕ):ℝ)≤ C*k^2 := by
    push_cast;dsimp only [C,L];push_cast
    nlinarith only [hW,hk2,mul_nonneg hC₀.le (sq_nonneg k)]
  have hgZ : ((V+L+3:ℕ):ℝ)≤ C*k^2 := by
    push_cast;dsimp only [L,C];push_cast
    nlinarith only [hW,hk2,mul_nonneg hC₀.le (sq_nonneg k)]
  have hdim : W+1≤ d := by
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd0).mp hroom) hC.le
    rw [←mul_assoc,mul_inv_cancel₀ hC.ne',one_mul] at hh
    exact_mod_cast hW'.trans hh
  have hcal : (m d:ℝ)/(d:ℝ)^2≤γ/2 := by dsimp [γ,aspect];exact le_of_eq (by ring)
  let H := source ε c (witness hε hu).size d
  let μ := gaussianSample d (m d)
  let F (j : Fin (L+1)) (v : Fin (m d) → Fin d → ℝ) := finiteCoefficientComponent H v γ L j
  let N (j : Fin (L+1)) (v : Fin (m d) → Fin d → ℝ) := normalComponent H v L j
  let Z (j : Fin (L+1)) (v : Fin (m d) → Fin d → ℝ) := centeredComponent H v L j
  let E (j : Fin (L+1)) (v : Fin (m d) → Fin d → ℝ) := frobInner (F j v) (F j v) + N j v ⬝ᵥ N j v
  let B (j : Fin (L+1)) (v : Fin (m d) → Fin d → ℝ) := frobInner (Z j v) (Z j v)
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ hproper
  have hFi (j : Fin (L+1)) : Integrable (fun v => frobInner (F j v) (F j v)) μ := by
    simpa only [pow_one] using frob_pow_integrable _ (finiteCoefficientComponent_isPolyFn H hH γ L j) 1
  have hNi (j : Fin (L+1)) : Integrable (fun v => N j v ⬝ᵥ N j v) μ := by
    simpa only [pow_one] using normalComponent_energy_pow_integrable H L j 1
  have hEi (j : Fin (L+1)) : Integrable (E j) μ := (hFi j).add (hNi j)
  have hBi (j : Fin (L+1)) : Integrable (B j) μ := by
    simpa only [pow_one] using frob_pow_integrable _ (centeredComponent_isPolyFn H L j) 1
  have hg0 : 0 ≤ γ := by linarith only [hg.1]
  have hg1 : γ ≤ 1 := by linarith only [hg.2]
  have hWcap : (W:ℝ) ≤ C*k^2 := by linarith only [hW']
  have hFbound (j : Fin (L+1)) : (∫ v, frobInner (F j v) (F j v) ∂μ) ≤ a*k^34/d := by
    apply (finiteCoefficientComponent_energy hg0 hg1 hcal f hproper hcost hmass
      (activationCoefficients (degree ε d)) (activationCoefficients_abs_le _) hdim j).trans
    change 8*(D+1:ℝ)^2*5^2*d*(8*(W:ℝ)/d)^2 ≤ _
    rw [show 8*(D+1:ℝ)^2*5^2*d*(8*(W:ℝ)/d)^2 = 512*(D+1:ℝ)^2*5^2*(W:ℝ)^2/d by field_simp; ring]
    apply div_le_div_of_nonneg_right _ hd0.le
    calc _ ≤ 512*(15*k)^2*5^2*(C*k^2)^2 := by gcongr
         _ = a*k^6 := by dsimp only [a]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by norm_num)) (by dsimp [a];positivity)
  have hNbound (j : Fin (L+1)) : (∫ v, N j v ⬝ᵥ N j v ∂μ) ≤ b*k^34/d := by
    have hh (p : Option ℕ) (hp : sourceDepthCost p ≤ L+1) :=
      normal_source_energy (D:=D) hd hg0 hg1 hcal f hproper hcost hmass
        (activationCoefficients (degree ε d)) (activationCoefficients_abs_le _) p hp
    have hm : (∫ v, N j v ⬝ᵥ N j v ∂μ) ≤ (V+1:ℝ)^2*256*((4*(V+L+1)+3:ℕ):ℝ)^4*(D+1:ℝ)^2*5^2/d := by
      by_cases hj : j.val=0
      · simpa only [N,normalComponent,hj,ite_true,normalSourceLinear_none,H,μ,V,S,D,f,source,retainedWith] using hh none (by simp [sourceDepthCost])
      · simpa only [N,normalComponent,hj,ite_false,normalSourceLinear_some,H,μ,V,S,D,f,source,retainedWith] using hh (some (j.val-1))
          (by dsimp only [sourceDepthCost]; omega)
    apply hm.trans (div_le_div_of_nonneg_right _ hd0.le)
    calc _ ≤ (C*k^2)^2*256*(C*k^2)^4*(15*k)^2*5^2 := by gcongr
         _ = b*k^14 := by dsimp only [b]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by norm_num)) (by dsimp [b];positivity)
  have hBbound : (∫ v, ∑ j, B j v ∂μ) ≤ (L+1:ℝ)*(c₁*k^34/d) := by
    apply (centered_component_total_energy (T:=L) (D:=D) hd hdims.2.1 hg.1 hg.2 hcal f hproper
      hcost hmass (activationCoefficients (degree ε d)) (activationCoefficients_abs_le _)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change 4*((V+1:ℝ)^2*2^145*((V+L+3:ℕ):ℝ)^14*(D+1:ℝ)^2*5^2/d) ≤ _
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hd0.le
    calc _ ≤ 4*((C*k^2)^2*2^145*(C*k^2)^14*(15*k)^2*5^2) := by gcongr
         _ = c₁*k^34 := by dsimp only [c₁];ring
  have hEn (j : Fin (L+1)) : (∫ v, E j v ∂μ) ≤ (a+b)*k^34/d := by
    dsimp only [E]
    rw [integral_add (hFi j) (hNi j)]
    exact (add_le_add (hFbound j) (hNbound j)).trans_eq (by ring)
  have hEn' : (∫ v, ∑ j, E j v ∂μ) ≤ (L+1:ℝ)*((a+b)*k^34/d) := by
    rw [integral_finsetSum _ (fun j _ => hEi j)]
    apply (Finset.sum_le_sum fun j _ => hEn j).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  change (∫ v, ∑ j, (E j v + B j v) ∂μ) ≤ _
  simp_rw [Finset.sum_add_distrib]
  rw [integral_add (integrable_finsetSum _ (fun j _ => hEi j)) (integrable_finsetSum _ (fun j _ => hBi j))]
  apply (add_le_add hEn' hBbound).trans
  rw [←mul_add]
  calc _ ≤ (3*k)*((a+b)*k^34/d+c₁*k^34/d) := mul_le_mul_of_nonneg_right hL (by dsimp [a,b,c₁]; positivity)
       _ = _ := by ring

/-- The joint squared energy of all three sectors across the whole horizon is
at most d^(-1/6) on the original sample with probability tending to one. -/
theorem intermediate_small_input_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ j, smallInputEnergy (source ε c (witness hε hu).size d) v (aspect d (m d))
        (⌈1280*Real.log (d:ℝ)⌉₊+1) j ≤ (d:ℝ)^(-(1/6:ℝ))) := by
  obtain ⟨A,hA,hE⟩ := calibrated_small_input_energy hε hu fam
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/18)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (A*2^35)
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [hE,ProfileEscape.calibrated_profile_inputs hε hu fam] with d he ⟨hd,_,_,hproper,_,_,_⟩
  let N := ⌈1280*Real.log (d:ℝ)⌉₊+1
  let H := source ε c (witness hε hu).size d
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ hproper
  have hi := integrable_finsetSum Finset.univ (fun j _ =>
    small_input_integrable (m:=m d) (d:=d) H hH (aspect d (m d)) N j)
  let r := (d:ℝ)^(-(1/6:ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos hd0 _
  apply ((hi.div_const r).measure_le_integral (.of_forall fun v => div_nonneg
    (Finset.sum_nonneg fun i _ => small_input_nonneg _ _ _ _ i) hr.le)
    (fun v hv => (one_le_div hr).mpr (le_of_not_ge hv))).trans
  rw [integral_div]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right he hr.le).trans
  have hk : (degree ε d:ℝ)^35 ≤ 2^35*(d:ℝ)^(35/45:ℝ) := calc
    _ ≤ (2*(d:ℝ)^exponent ε)^35 := pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_bounds hu hd).2 _
    _ ≤ _ := by
      rw [mul_pow,←Real.rpow_mul_natCast hd0.le]
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by push_cast; linarith only [hκ])) (by positivity)
  apply (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk hA) hd0.le) hr.le).trans_eq
  dsimp only [r]
  rw [←mul_assoc,mul_div_assoc,mul_div_assoc]
  rw [show (d:ℝ)^(35/45:ℝ)/d = (d:ℝ)^((35/45:ℝ)-1) by rw [Real.rpow_sub hd0,Real.rpow_one],
    ←Real.rpow_sub hd0]
  norm_num

/-- The same energy gate at the original inverse cap uses the initial segment
of the cap-plus-one sum. -/
theorem intermediate_small_input_at_cap_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ j, smallInputEnergy (source ε c (witness hε hu).size d) v (aspect d (m d))
        ⌈1280*Real.log (d:ℝ)⌉₊ j ≤ (d:ℝ)^(-(1/6:ℝ))) := by
  apply (intermediate_small_input_good hε hu hκ fam).mono
  exact Eventually.of_forall fun d v h => by
    let N := ⌈1280*Real.log (d:ℝ)⌉₊
    let H := source ε c (witness hε hu).size d
    let f := fun j : Fin ((N+1)+1) => smallInputEnergy H v (aspect d (m d)) (N+1) j
    have hh : ∑ j, f j ≤ (d:ℝ)^(-(1/6:ℝ)) := h
    rw [Fin.sum_univ_castSucc] at hh
    exact (le_add_of_nonneg_right (small_input_nonneg H v _ _ _)).trans hh

end EllipsoidFitting.Roadmap.VerticalPolynomial
