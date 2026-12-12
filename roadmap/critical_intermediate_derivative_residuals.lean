import roadmap.critical_intermediate_mixed_moment

/-! The initial and recurrent Jacobi forcing on the two old boundary roots,
together with both terminal values, have simultaneous Frobenius radius
d^(-3/40) at degree exponent at most 1/45. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness HorizontalMPEvolution VerticalLongFiniteCoefficients
  DerivativeFourier.Secondary InitialRootedWick.SourcePins InitialSourceDerivative CompressedLiftGram

/-- Uniform on the same sample over the initial forcing, every recurrent
forcing, and the two terminal members of the original inverse horizon. -/
theorem calibrated_leading_residuals_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := source ε c (witness hε hu).size d
      let L := ⌈1280*Real.log (d:ℝ)⌉₊
      ∀i : ResidualIndex L, let F := residualTest H (aspect d (m d)) L v i
        frobInner F F≤((d:ℝ)^(-(3/40:ℝ)))^2) := by
  let a : ℝ := (2*(64^2*256*10^4)+4*13^2+4*8^2+1)*10^6
  let A := (30:ℝ)^2*5^2*a*(1+mixedMomentConstant)
  let e : ℝ := 2/45+6/22-21/44
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hM := mixedMomentConstant_nonneg
  have ha1 : 1≤ a := by norm_num [a]
  have ha0 := zero_le_one.trans ha1
  have hA : 0≤ A := by dsimp only [A];positivity
  have hlim := (tendsto_rpow_neg_atTop (by dsimp only [e];norm_num : (0:ℝ)< -(e+1/1000+3/20))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hlim.const_mul (2*A)))
  have hroom := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1-1/22)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [calibrated_mixed_raw_fourth hε hu hκ fam,ProfileEscape.calibrated_profile_inputs hε hu fam,
    calibrated_created_profile_dimensions hε hu hκ fam,ha.aspect_range,feedback_dimensions ha,
    (degree_tendsto hu).eventually_ge_atTop 1,eventually_cap_near_optimal (κ:=1280) hu (by norm_num),
    hroom.eventually_ge_atTop 3000,horizon_fourth_rpow (by norm_num : (0:ℝ)<1/1000)] with
    d hraw ⟨hd,_,_,hf,hs,_,_⟩ ⟨_,hvol,_⟩ hg hdim hk hcap hroom hlog
  let K := degree ε d
  let D := 12*K+2
  let S := (witness hε hu).size d
  let L := ⌈1280*Real.log (d:ℝ)⌉₊
  let V := 2*(D*S+L)+1
  let N := 3*(D*S)+2*L+10
  let H := source ε c (witness hε hu).size d
  let γ := aspect d (m d)
  let μ := gaussianSample d (m d)
  let U := mixedMomentConstant*(d:ℝ)^(-(21/44:ℝ))
  let R := (d:ℝ)^(-(3/40:ℝ))
  let P := a*(d:ℝ)^(6/22:ℝ)/d
  let E (i : ResidualIndex L) (v : Fin (m d) → Fin d → ℝ) :=
    frobInner (residualTest H γ L v i) (residualTest H γ L v i)
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hnR : 0< R := Real.rpow_pos_of_pos hd0 _
  have hγ : 0≤γ := by dsimp only [γ,aspect];positivity
  have hcal : (m d:ℝ) = γ/2*(d:ℝ)^2 := by dsimp only [γ,aspect];field_simp
  have hU : 0≤ U := mul_nonneg hM (by positivity)
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast (by dsimp only [N];omega : 1 ≤ N)
  have hN : (N:ℝ) ≤ 10*(d:ℝ)^(1/22:ℝ) := calc
    _ ≤ 10*(V:ℝ) := by exact_mod_cast (by dsimp only [N,V];omega : N ≤ 10*V)
    _ ≤ _ := mul_le_mul_of_nonneg_left hvol (by norm_num)
  have hlarge : 300*(N:ℝ) ≤ d := calc
    _ ≤ 300*(10*(d:ℝ)^(1/22:ℝ)) := mul_le_mul_of_nonneg_left hN (by norm_num)
    _ = 3000*(d:ℝ)^(1/22:ℝ) := by ring
    _ ≤ (d:ℝ)^(1-1/22:ℝ)*(d:ℝ)^(1/22:ℝ) := mul_le_mul_of_nonneg_right hroom (by positivity)
    _ = _ := by rw [←Real.rpow_add hd0];norm_num
  have hn6 : (N:ℝ)^6 ≤ 10^6*(d:ℝ)^(6/22:ℝ) := (pow_le_pow_left₀ (Nat.cast_nonneg _) hN 6).trans_eq
    (by rw [mul_pow,←Real.rpow_mul_natCast hd0.le];norm_num)
  have haD : (D:ℝ)+1 ≤ 30*(d:ℝ)^(1/45:ℝ) := calc
    _ ≤ 15*(K:ℝ) := (calibrated_coordinate_dimensions (N:=0) hε hu hk (Nat.zero_le _)).1
    _ ≤ 15*(2*(d:ℝ)^(1/45:ℝ)) := mul_le_mul_of_nonneg_left ((degree_bounds hu hd).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 hκ) (by norm_num))) (by norm_num)
    _ = _ := by ring
  have hnd : ((N:ℝ)/d)^2 ≤ (N:ℝ)^6/d := by
    have hq : (N:ℝ)/d≤1 := (div_le_one hd0).mpr (by linarith only [hlarge,Nat.cast_nonneg (α:=ℝ) N])
    exact (pow_le_of_le_one (by positivity) hq (by decide : (2:ℕ)≠0)).trans
      (div_le_div_of_nonneg_right (by simpa using pow_le_pow_right₀ hN1 (by decide : 1≤6)) hd0.le)
  have huP : 1/(d:ℝ)≤ P := div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le ha1
    (Real.one_le_rpow hd1 (by norm_num))) hd0.le
  let a₀ : ℝ := 2*(64^2*256*10^4)+4*13^2+4*8^2+1
  have hprice : 2*(64^2*256*10^4*(N:ℝ)^6/(d:ℝ))+4*(13*(N:ℝ)/d)^2+4*(8*(N:ℝ)/d)^2 ≤ P := by
    calc _ = 2*(64^2*256*10^4)*((N:ℝ)^6/d)+4*13^2*((N:ℝ)/d)^2+4*8^2*((N:ℝ)/d)^2 := by ring
         _ ≤ a₀*((N:ℝ)^6/d) := by dsimp only [a₀];nlinarith only [hnd,(by positivity : 0≤(N:ℝ)^6/d)]
         _ ≤ a₀*((10^6*(d:ℝ)^(6/22:ℝ))/d) := mul_le_mul_of_nonneg_left
           (div_le_div_of_nonneg_right hn6 hd0.le) (by dsimp only [a₀];positivity)
         _ = _ := by dsimp only [P,a₀,a];ring
  have hbase : (D+1:ℝ)^2*5^2*(P*(1+(d:ℝ)*U)) ≤ A*(d:ℝ)^e := by
    have ht : 1≤(d:ℝ)*(d:ℝ)^(-(21/44:ℝ)) := by
      rw [←Real.rpow_one (d:ℝ)];nth_rw 2 [Real.rpow_one];rw [←Real.rpow_add hd0]
      exact Real.one_le_rpow hd1 (by norm_num)
    have hu' : 1+(d:ℝ)*U ≤ (1+mixedMomentConstant)*((d:ℝ)*(d:ℝ)^(-(21/44:ℝ))) := by
      dsimp only [U];nlinarith only [ht]
    calc _ ≤ (30*(d:ℝ)^(1/45:ℝ))^2*5^2*(P*((1+mixedMomentConstant)*((d:ℝ)*(d:ℝ)^(-(21/44:ℝ))))) := by
           have hp : 0≤ P := (by positivity : 0≤1/(d:ℝ)).trans huP
           gcongr
         _ = _ := by
           dsimp only [P,A,e]
           rw [mul_pow,←Real.rpow_mul_natCast hd0.le,Real.rpow_sub hd0,Real.rpow_add hd0,Real.rpow_neg hd0.le]
           norm_num only [Nat.cast_ofNat,show (1/45:ℝ)*2=2/45 by norm_num]
           field_simp
           ring
  have hI (i : ResidualIndex L) : Integrable (E i) μ := by
    rcases i with (_|k)|(_|_)
    · exact residual_integrable H γ
    · exact later_integrable H γ k.val
    · exact stem_integrable H L
    · exact stem_integrable H (L+1)
  have hE (i : ResidualIndex L) : (∫v,E i v ∂μ) ≤ A*(d:ℝ)^e := by
    apply le_trans _ hbase
    rcases i with (_|k)|b
    · have h := polynomial_residual_energy (D:=D) (S:=S) (N:=N) hd hdim.2.1 hg.1 hcal hlarge
        (activationCoefficients K) (activationCoefficients_abs_le _) _ hf hs (by dsimp only [N];omega) hU hraw
      exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith only [hprice,sq_nonneg (13*(N:ℝ)/d),sq_nonneg (8*(N:ℝ)/d)])
        (by positivity : 0≤1+(d:ℝ)*U)) (by positivity))
    · exact (polynomial_later_energy (D:=D) (S:=S) (N:=N) hd hdim.2.1 hg.1 (hg.2.trans (by norm_num))
        hcal hlarge (activationCoefficients K) (activationCoefficients_abs_le _) _ hf hs k.val
        (by have := k.isLt;dsimp only [N];omega) hU hraw).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hprice (by positivity : 0≤1+(d:ℝ)*U)) (by positivity))
    · have tail (n) (hn : L≤ n) :=
        (polynomial_stem_energy (D:=D) hd (rfl : γ=2*(m d:ℝ)/(d:ℝ)^2)
          (activationCoefficients K) (activationCoefficients_abs_le K) _ hf n hU hraw).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((tail_price hd hγ hg.2 hn).trans huP)
              (by positivity : 0≤1+(d:ℝ)*U)) (by positivity))
      cases b
      · exact tail L le_rfl
      · exact tail _ (Nat.le_succ L)
  let Z (v : Fin (m d) → Fin d → ℝ) := ∑i : ResidualIndex L,E i v
  have hIz : Integrable Z μ := integrable_finsetSum _ fun i _ => hI i
  have hcount : ((Fintype.card (ResidualIndex L)):ℝ) ≤ 2*(d:ℝ)^(1/1000:ℝ) := by
    simp only [ResidualIndex,Fintype.card_sum,Fintype.card_option,Fintype.card_bool,Fintype.card_fin,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    have h1 : 1 ≤ (L+2:ℝ) := by linarith only [Nat.cast_nonneg (α:=ℝ) L]
    have hp : (L+2:ℝ) ≤ (L+2:ℝ)^4 := by simpa using pow_le_pow_right₀ h1 (by decide : 1≤4)
    linarith only [hp,show (L+2:ℝ)^4 ≤ (d:ℝ)^(1/1000:ℝ) from hlog,Nat.cast_nonneg (α:=ℝ) L]
  have hsum : (∫v,Z v ∂μ) ≤ (2*(d:ℝ)^(1/1000:ℝ))*(A*(d:ℝ)^e) := by
    rw [show (∫v,Z v ∂μ)=_ from integral_finsetSum _ (fun i _ => hI i)]
    apply (Finset.sum_le_sum (fun i _=>hE i)).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcount (by positivity)
  apply ((hIz.div_const (R^2)).measure_le_integral (.of_forall fun v =>
    div_nonneg (Finset.sum_nonneg fun _ _ => frobInner_self_nonneg _) (sq_nonneg _)) ?_).trans
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right hsum (sq_nonneg _)).trans_eq
    dsimp only [R,Function.comp_apply]
    rw [←Real.rpow_mul_natCast hd0.le,div_eq_mul_inv,←Real.rpow_neg hd0.le]
    calc _ = (2*A)*((d:ℝ)^e*(d:ℝ)^(1/1000:ℝ)*(d:ℝ)^(-(-(3/40:ℝ)*(2:ℕ)))) := by ring
         _ = _ := by rw [←Real.rpow_add hd0,←Real.rpow_add hd0];congr 2;push_cast;ring
  · intro v hv
    apply (one_le_div (sq_pos_of_pos hnR)).mpr (le_of_not_gt ?_)
    intro hz
    change ¬(∀i : ResidualIndex L,E i v≤ R^2) at hv
    apply hv
    intro i
    exact (Finset.single_le_sum (f:=fun i=>E i v) (fun _ _=>frobInner_self_nonneg _) (Finset.mem_univ i)).trans hz.le

end EllipsoidFitting.Roadmap.VerticalPolynomial
