import roadmap.critical_intermediate_root_forcing
import proof.polynomial.vertical.raw

/-! The sum of the actual unpropagated vertical input energies through the long
logarithmic horizon is O(K^37). At degree exponent at most 1/45 this pays a
simultaneous squared Frobenius threshold d^(5/6) for all the inputs. -/

open Filter Topology Matrix Polynomial MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness HorizontalMPEvolution VerticalLongFiniteCoefficients
  VerticalLongNormalOccupied RemainingScaffold.VerticalLong
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.VerticalLong.DoubleHit
  HorizontalSourceMoments MPInsertion.GaussianIBP VerticalTailVariance CompressedLiftGram
  FreshBoundaryCovariance FreshBoundaryPairContractions VerticalRepeatedRowSplit InitialWrapHermite

open private component_le_entry from proof.polynomial.vertical.raw
open private near_trial_gates from roadmap.critical_window_construction

theorem calibrated_raw_input_energy {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop,
      (∫ v, ∑ j, rawInputEntry (source ε c (witness hε hu).size d) v (aspect d (m d))
        (⌈1280*Real.log (d:ℝ)⌉₊+1) j ∂gaussianSample d (m d)) ≤ A*(degree ε d:ℝ)^37 := by
  let C₀ := 45*(witnessCutoff+1)+10
  let C := 5*C₀+30
  let a := 512*15^2*5^2*C^2
  let b := C^2*256*C^4*15^2*5^2
  let c₁ := 4*(C^2*2^145*C^14*15^2*5^2)
  let e := 2*(C^2*((2:ℝ)^146*C^15*15^2*5^2))
  have hC₀ : 0< C₀ := by dsimp only [C₀]; linarith only [witnessCutoff_pos]
  have hC : 0< C := by dsimp only [C];positivity
  refine ⟨3*(a+b+c₁+e),by dsimp [a,b,c₁,e];positivity,?_⟩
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
  have hgP : (V+L+2:ℝ)≤ C*k^2 := by push_cast at hgZ;linarith only [hgZ]
  have hdim : W+1≤ d := by
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd0).mp hroom) hC.le
    rw [←mul_assoc,mul_inv_cancel₀ hC.ne',one_mul] at hh
    exact_mod_cast hW'.trans hh
  have hcal : (m d:ℝ)/(d:ℝ)^2≤γ/2 := by dsimp [γ,aspect];exact le_of_eq (by ring)
  have he := raw_input_total_energy (D:=D) (L:=L) hd hdims.2.1 hg.1 hg.2 hcal
    f hproper hcost hmass (activationCoefficients (degree ε d))
    (activationCoefficients_abs_le _) hdim
  apply he.trans
  have finite_scale : 8*(D+1:ℝ)^2*5^2*d*(8*(W:ℝ)/d)^2 ≤ 512*(D+1:ℝ)^2*5^2*(W:ℝ)^2 := by
    rw [show 8*(D+1:ℝ)^2*5^2*d*(8*(W:ℝ)/d)^2=512*(D+1:ℝ)^2*5^2*(W:ℝ)^2/d by field_simp;ring]
    exact div_le_self (by positivity) hd1
  have Wcap : (W:ℝ)≤ C*k^2 := by linarith only [hW']
  have hF : 512*(D+1:ℝ)^2*5^2*(W:ℝ)^2 ≤ a*k^36 := calc
    _ ≤ 512*(15*k)^2*5^2*(C*k^2)^2 := by gcongr
    _ = a*k^6 := by dsimp only [a];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by norm_num)) (by dsimp only [a]; positivity)
  have hN : (V+1:ℝ)^2*256*((4*(V+L+1)+3:ℕ):ℝ)^4*(D+1:ℝ)^2*5^2/d≤ b*k^36 := calc
    _ ≤ (C*k^2)^2*256*(C*k^2)^4*(15*k)^2*5^2 := (div_le_self (by positivity) hd1).trans (by gcongr)
    _ = b*k^14 := by dsimp only [b];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by norm_num)) (by dsimp only [b]; positivity)
  have hZ : 4*((V+1:ℝ)^2*2^145*((V+L+3:ℕ):ℝ)^14*(D+1:ℝ)^2*5^2/d)≤ c₁*k^36 := calc
    _ ≤ 4*((C*k^2)^2*2^145*(C*k^2)^14*(15*k)^2*5^2) :=
      mul_le_mul_of_nonneg_left ((div_le_self (by positivity) hd1).trans (by gcongr)) (by norm_num)
    _ = c₁*k^34 := by dsimp only [c₁];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by norm_num)) (by dsimp only [c₁]; positivity)
  have hP : 2*((V+1:ℝ)^2*((2:ℝ)^146*(V+L+2:ℝ)^15*(D+1:ℝ)^2*5^2))≤ e*k^36 := calc
    _ ≤ 2*((C*k^2)^2*(2^146*(C*k^2)^15*(15*k)^2*5^2)) := by gcongr
    _ = _ := by dsimp only [e];ring
  apply (mul_le_mul hL (add_le_add (add_le_add (add_le_add (finite_scale.trans hF) hN) hZ) hP)
    (by positivity) (by positivity)).trans_eq
  ring

/-- The probability inequality is simultaneous over every physical forcing depth. -/
theorem intermediate_raw_input_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀ j, rawInputEntry (source ε c (witness hε hu).size d) v (aspect d (m d))
        (⌈1280*Real.log (d:ℝ)⌉₊+1) j ≤ (d:ℝ)^(5/6:ℝ)) := by
  obtain ⟨A,hA,hE⟩ := calibrated_raw_input_energy hε hu fam
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/90)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (A*2^37)
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [hE,ProfileEscape.calibrated_profile_inputs hε hu fam] with d he ⟨hd,_,_,hproper,_,_,_⟩
  let N := ⌈1280*Real.log (d:ℝ)⌉₊+1
  let H := source ε c (witness hε hu).size d
  let R := (d:ℝ)^(5/6:ℝ)
  let f := fun (v : Fin (m d) → Fin d → ℝ) j => rawInputEntry H v (aspect d (m d)) N j
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hpos : 0 < R := Real.rpow_pos_of_pos hd0 _
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ hproper
  have hi := integrable_finsetSum Finset.univ (fun j _ =>
    rawInputEntry_integrable (d:=d) (m:=m d) H hH (aspect d (m d)) N j)
  apply ((hi.div_const R).measure_le_integral (.of_forall fun v => div_nonneg
    (Finset.sum_nonneg fun i _ => rawInputEntry_nonneg _ _ _ _ i) hpos.le) ?_).trans
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right he hpos.le).trans
    have hk : (degree ε d:ℝ)^37 ≤ 2^37*(d:ℝ)^(37/45:ℝ) := calc
      _ ≤ (2*(d:ℝ)^exponent ε)^37 := pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_bounds hu hd).2 _
      _ ≤ _ := by
        rw [mul_pow,←Real.rpow_mul_natCast hd0.le]
        apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by push_cast; linarith only [hκ])) (by positivity)
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk hA) hpos.le).trans_eq
    dsimp only [R]
    rw [←mul_assoc,mul_div_assoc,←Real.rpow_sub hd0]
    norm_num
  · intro v hv'
    change ¬∀j,f v j ≤ R at hv'
    push Not at hv'
    obtain ⟨j,hj⟩ := hv'
    exact (one_le_div hpos).mpr (hj.le.trans (Finset.single_le_sum
      (fun i _ => rawInputEntry_nonneg _ _ _ _ i) (Finset.mem_univ j)))

/-- The position-zero finite component is the used-row correction. -/
theorem intermediate_used_row_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let X := usedRowCorrection v (source ε c (witness hε hu).size d)
      frobInner X X ≤ (d:ℝ)^(5/6:ℝ)) := by
  apply (intermediate_raw_input_good hε hu hκ fam).mono
  exact .of_forall fun d v h => (component_le_entry _ v _ _ 0 (h 0)).1

/-- All actual Jacobi forcing matrices fit squared Frobenius threshold
256 d^(5/6) before the outer propagation and measurement. -/
theorem intermediate_mp_forcing_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀ n ≤ ⌈1280*Real.log (d:ℝ)⌉₊,
        let X := horizontalMPError (source ε c (witness hε hu).size d) v (aspect d (m d)) n
        frobInner X X ≤ 256*(d:ℝ)^(5/6:ℝ)) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  apply (((intermediate_raw_input_good hε hu hκ fam).and
    (intermediate_root_forcing_good hε hu hκ fam)).and (near_trial_gates ha)).mono
  filter_upwards [ha.aspect_range,ProfileEscape.calibrated_profile_inputs hε hu fam]
    with d hg ⟨_,_,_,hproper,_,_,_⟩ v h n hn
  let γ := aspect d (m d)
  let H := source ε c (witness hε hu).size d
  let E := fun X : Mat d => frobInner X X
  let B := (d:ℝ)^(5/6:ℝ)
  let j : Fin (⌈1280*Real.log (d:ℝ)⌉₊+1+1) := ⟨n+1,by omega⟩
  let i : Fin (⌈1280*Real.log (d:ℝ)⌉₊+1+1) := ⟨n,by omega⟩
  obtain ⟨hF,hN,hZ,hP,_⟩ := component_le_entry H v γ _ j (h.1.1 j)
  obtain ⟨_,_,_,hP₀,hD⟩ := component_le_entry H v γ _ i (h.1.1 i)
  simp only [finiteCoefficientComponent,normalComponent,centeredComponent,j,Nat.add_eq_zero_iff,
    Nat.one_ne_zero,and_false,ite_false,Nat.add_sub_cancel] at hF hN hZ
  have hNR : E (normalForcing H v n)≤4*B := by
    rw [normalForcing]
    exact (VerticalLongNormalOccupied.frob_neg_self _).le.trans ((offdiagLift_frob_le_of_mp_window v hg.1 hg.2
      h.2.1 _).trans (mul_le_mul_of_nonneg_left hN (by norm_num)))
  have hR := h.1.2 n hn
  have hH : H∈horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ hproper
  rw [actual_horizontalMPError_eq_finite_add_remainder H hH,collisionForcing_eq_normal_add_other,
    otherForcing_raw_decomposition H hH]
  let P := principalCreatedSource H v (n+1)+principalCreatedSource H v n
  let D := P-centeredDefectSource H v n
  let R := rootSingleCombinedForcing H v n+D
  let Z := R-centeredForcing H v n
  have hsub (X Y : Mat d) : E (X-Y)≤2*(E X+E Y) := by
    simpa only [sub_eq_add_neg,E,VerticalLongNormalOccupied.frob_neg_self] using frob_two_add_le X (-Y)
  have hP' : E P≤4*B := (frob_two_add_le _ _).trans (by linarith only [hP,hP₀])
  have hD' : E D≤10*B := (hsub _ _).trans (by linarith only [hP',hD])
  have hR' : E R≤22*B := (frob_two_add_le _ _).trans (by linarith only [hR,hD'])
  have hZ' : E Z≤46*B := (hsub _ _).trans (by linarith only [hR',hZ])
  have hN' : E (normalForcing H v n+Z)≤100*B := (frob_two_add_le _ _).trans (by linarith only [hNR,hZ'])
  have hB0 : 0≤ B := by dsimp only [B];positivity
  exact (frob_two_add_le _ _).trans (by linarith only [hF,hN',hB0])

end EllipsoidFitting.Roadmap.VerticalPolynomial
