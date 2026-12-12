import roadmap.critical_intermediate_created_jacobi
import roadmap.critical_intermediate_cost_tail
import roadmap.critical_intermediate_creation

/-! Split the actual parent at total cost d^(1/40) before testing its Jacobi
sequence. The small part pays for twelve powers of this cutoff. The squared
parent energy of the remaining part pays for the full support size. -/

open Filter Topology Matrix MeasureTheory Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  Quantitative.polynomialWitness DerivativeFourier DerivativeFourier.Secondary InitialSourceDerivative
  JacobiKernel PatternExpansion HorizontalSpaceSupport CompressedLiftGram MPInverse MPInsertion.GaussianIBP
  FreshBoundaryCovariance HorizontalMPEvolution VerticalLongFiniteCoefficients VerticalLongNormalOccupied
  VerticalTailVariance RemainingScaffold.VerticalLong RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.RadialCoefficientTransfer
open private near_trial_gates from roadmap.critical_window_construction

private def keptSide (d : ℕ) (small : Bool) (τ : FramedShape) : Prop :=
  if small then (τ.squares:ℝ) ≤ (d:ℝ)^(1/40:ℝ) else ¬ (τ.squares:ℝ) ≤ (d:ℝ)^(1/40:ℝ)

private theorem weightedLevel_filter_eq {d m : ℕ} (v : Fin m → Fin d → ℝ) (p : Option ℕ)
    (w : FramedShape → ℝ) (q : FramedShape → Prop) (H : FramedCombination) :
    weightedLevel v p w (H.filter q) = weightedLevel v p (fun τ => if q τ then w τ else 0) H := by
  simp only [weightedLevel,Finsupp.linearCombination_apply,Finsupp.support_filter,
    Finset.sum_filter,Finsupp.sum]
  exact Finset.sum_congr rfl fun τ _ => by by_cases ht : q τ <;> simp [ht]

private theorem filteredTestEnergy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hκ : exponent ε ≤ 1/45)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (small : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop,
      let H := (source ε c (witness hε hu).size d).filter (keptSide d small)
      let L := ⌈1280*Real.log (d:ℝ)⌉₊
      ∀i : FreeJacobiIndex L,
        (∫v : Fin (m d) → Fin d → ℝ, freeJacobiTest (signedCreatedFrame H L)
          (signedCreatedCoefficient H L d (m d)) (aspect d (m d)) L v i ∂gaussianSample d (m d)) ≤
          C*(d:ℝ)^(-(19/100:ℝ)) := by
  classical
  let C := 4*(45*(witnessCutoff+1)+10)+10
  let A := (2:ℝ)^60*9^6*64^2*256*6^4*2^6
  have hC : 10≤ C := by dsimp only [C]; linarith only [witnessCutoff_pos]
  have hA : 0≤ A := by dsimp [A];positivity
  refine ⟨A*C^12*128,by positivity,?_⟩
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have ht := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2000)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2400*C)
  filter_upwards [ProfileEscape.calibrated_profile_inputs hε hu fam, ha.aspect_range,feedback_dimensions ha,
    calibrated_masked_parent_energy hε hu fam,calibrated_cost_tail_parent_energy hε hu hκ fam (by norm_num : (0:ℝ)<1),
    (degree_tendsto hu).eventually_ge_atTop 1,eventually_cap_near_optimal (κ:=1280) hu (by norm_num),
    horizon_fourth_rpow (by norm_num : (0:ℝ)<1/2000),ht] with d hdata hg hdim hbase htail hk hcap hlog hlarge
  intro H L i
  let x := (d:ℝ)^(1/2000:ℝ)
  let F := source ε c (witness hε hu).size d
  let γ := aspect d (m d)
  let k : ℝ := degree ε d
  let D := 12*degree ε d+2
  let S := (witness hε hu).size d
  let V := if small then 3*⌊(d:ℝ)^(1/40:ℝ)⌋₊+1 else 3*(D*S)+1
  let U : ℝ := if small then 128*d else 128
  have hU : 0≤ U := by dsimp [U];split <;> positivity
  have hd := hdata.1
  have hdR : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hx : 2400*C ≤ x := hlarge
  have hx1 : 1≤ x := by linarith only [hx,hC]
  have hx0 : 0< x := zero_lt_one.trans_le hx1
  have px (n : ℕ) : x^n=(d:ℝ)^((1/2000:ℝ)*n) := (Real.rpow_mul_natCast hd0.le ..).symm
  have xd : x^2000=(d:ℝ) := by rw [px];norm_num
  have xs : x^1000=Real.sqrt d := by rw [px,Real.sqrt_eq_rpow]; norm_num
  have xc : x^50=(d:ℝ)^(1/40:ℝ) := by rw [px];norm_num
  have hL : (L:ℝ)+4 ≤ x := by
    apply le_trans _ hlog
    have hj := Nat.cast_nonneg (α:=ℝ) L
    change (L:ℝ)+4 ≤ ((L:ℝ)+2)^4
    nlinarith only [hj,sq_nonneg (L:ℝ),pow_nonneg hj 3,pow_nonneg hj 4]
  have hL1 : (L:ℝ)+1 ≤ x := by linarith only [hL]
  have hF : ∀τ∈F.support,ProperHorizontalShape τ :=
    horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace _ _ _ hdata.2.2.2.1)
  have hsub (τ) (hτ : τ∈H.support) : τ∈ F.support ∧ keptSide d small τ :=
    Finset.mem_filter.mp hτ
  have hH : ∀τ∈H.support,ProperHorizontalShape τ := fun τ hτ => hF τ (hsub τ hτ).1
  have hV (τ) (hτ : τ∈H.support) : τ.toShape.vertexCount ≤ V := by
    cases small with
    | false => exact properHorizontalPolynomial_support_vertexCount _ _ _ _ hdata.2.2.2.2.1 τ (hsub τ hτ).1
    | true =>
      have hcost : (τ.squares:ℝ) ≤ (d:ℝ)^(1/40:ℝ) := (hsub τ hτ).2
      have hf := Nat.le_floor hcost
      have hb := VerticalRootPairGramWick.properHorizontalShape_balanced (hH τ hτ)
      unfold FramedShape.Balanced at hb
      change τ.squares+(τ.interior+2)≤3*⌊(d:ℝ)^(1/40:ℝ)⌋₊+1
      omega
  have hgeom : (V:ℝ)+L+4 ≤ C*x^(if small then 50 else 100) := by
    cases small with
    | true =>
      have hf := (Nat.floor_le (Real.rpow_nonneg hd0.le (1/40:ℝ))).trans_eq xc.symm
      have h1 := pow_le_pow_right₀ hx1 (by decide : 1≤50)
      change ((3*⌊(d:ℝ)^(1/40:ℝ)⌋₊+1:ℕ):ℝ)+L+4 ≤ C*x^50
      push_cast
      nlinarith only [hf,hL,hC,one_le_pow₀ hx1 (n:=50),mul_nonneg (by linarith : 0≤ C-10)
        (pow_nonneg hx0.le 50),show x≤ x^50 by simpa using h1]
    | false =>
      have hdim := (calibrated_coordinate_dimensions hε hu hk hcap.2.2).2.2.1
      change (3*(D*S)+1:ℕ)+1 ≤ (45*(witnessCutoff+1)+10)*k^2 at hdim
      have hk' : k ≤ 2*x^50 := by
        rw [xc]
        exact (degree_bounds hu hd).2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hdR
          (hκ.trans (by norm_num))) (by norm_num))
      have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2)
        (by linarith only [witnessCutoff_pos] : 0≤45*(witnessCutoff+1)+10)
      have hplus : x≤ x^100 := by simpa using pow_le_pow_right₀ hx1 (by decide : 1≤100)
      change ((3*(D*S)+1:ℕ):ℝ)+L+4 ≤ C*x^100
      dsimp only [C]
      nlinarith only [hL,hdim,he,hplus,pow_nonneg hx0.le 100]
  have hfactor : (V:ℝ)+L+4 ≤ C*x^100 := hgeom.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx1 (by split <;> decide)) (by linarith only [hC]))
  have hroom : 300*((8*(V+L+4):ℕ):ℝ) ≤ d := by
    push_cast
    calc
      _ ≤ 2400*(C*x^100) := by linarith only [hfactor]
      _ ≤ x*x^100 := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hx (by positivity)
      _ = x^101 := by ring
      _ ≤ x^2000 := pow_le_pow_right₀ hx1 (by decide)
      _ = _ := xd
  have hpar (j : Fin (L+1)) (w : FramedShape → ℝ) (hw : ∀τ,|w τ|≤2) :
      (∫v : Fin (m d) → Fin d → ℝ, frobInner (weightedLevel v (boundarySourceDepth j.val) w H)
        (weightedLevel v (boundarySourceDepth j.val) w H) ∂gaussianSample d (m d)) ≤ U := by
    let w' := fun τ => if keptSide d small τ then w τ else 0
    have hw' (τ) : |w' τ|≤2 := by dsimp only [w'];split <;> first | exact hw τ | norm_num
    simp_rw [show ∀v : Fin (m d) → Fin d → ℝ, weightedLevel v (boundarySourceDepth j.val) w H =
        weightedLevel v (boundarySourceDepth j.val) w' F from fun _ => weightedLevel_filter_eq ..]
    cases small with
    | true => exact (hbase _ w' 2 (by norm_num) hw').trans_eq (by dsimp only [U];simp;ring)
    | false =>
      have hz (τ) (hτ : (τ.squares:ℝ)≤(d:ℝ)^(1/40:ℝ)) : w' τ=0 := by
        change (if keptSide d false τ then w τ else 0)=0
        exact ite_eq_right (fun hh => hh hτ)
      exact (htail _ w' 2 (by norm_num) hw' hz).trans_eq (by change 32*(d:ℝ)*2^2*(d:ℝ)^(-(1:ℝ))=128;rw [Real.rpow_neg_one];field_simp;norm_num)
  have hb := created_jacobi_test_of_parent_levels hd hdim.2.1 hg.1 (hg.2.trans (by norm_num)) rfl
    hroom (by have := hcap.2.1; change 0<⌈1280*Real.log (d:ℝ)⌉₊;omega) (tail_price hd (by dsimp only [aspect];positivity) hg.2 (le_refl L))
    H hH hV hpar hU i
  apply hb.trans
  change A*((V:ℝ)+L+4)^12*((L:ℝ)+1)^2*U/((d:ℝ)*Real.sqrt d) ≤ _
  have htarget : (d:ℝ)^(-(19/100:ℝ)) = (x^380)⁻¹ := by rw [Real.rpow_neg hd0.le,px];norm_num
  rw [htarget,←xs,←xd]
  apply (div_le_iff₀ (mul_pos (pow_pos hx0 _) (pow_pos hx0 _))).mpr
  have hprice : A*C^12*128*(x^380)⁻¹*(x^2000*x^1000) = (128*A*C^12)*x^2620 := by field_simp
  rw [hprice]
  calc
    _ ≤ A*(C*x^(if small then 50 else 100))^12*x^2*U :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hgeom 12) hA) (pow_le_pow_left₀ (by positivity) hL1 2)
        (by positivity) (by positivity)) hU
    _ ≤ _ := by
      cases small with
      | true =>
        change A*(C*x^50)^12*x^2*(128*(d:ℝ)) ≤ _
        rw [←xd,show A*(C*x^50)^12*x^2*(128*x^2000)=(128*A*C^12)*x^2602 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by decide : 2602≤2620)) (by positivity)
      | false =>
        change A*(C*x^100)^12*x^2*128 ≤ _
        rw [show A*(C*x^100)^12*x^2*128=(128*A*C^12)*x^1202 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by decide : 1202≤2620)) (by positivity)

private theorem filteredTestGood {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hκ : exponent ε ≤ 1/45)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (small : Bool) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) =>
      let H := (source ε c (witness hε hu).size d).filter (keptSide d small)
      let L := ⌈1280*Real.log (d:ℝ)⌉₊
      ∀i : FreeJacobiIndex L, freeJacobiTest (signedCreatedFrame H L)
        (signedCreatedCoefficient H L d (m d)) (aspect d (m d)) L v i ≤ ((d:ℝ)^(-(2/25:ℝ)))^2) := by
  obtain ⟨C,hC,hE⟩ := filteredTestEnergy hε hu hκ fam small
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/50)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (2*C)
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [hE,horizon_fourth_rpow (by norm_num : (0:ℝ)<1/100),
    eventually_cap_near_optimal (κ:=1280) hu (by norm_num),eventually_ge_atTop (1:ℕ)] with d hE hlog hcap hd
  let L := ⌈1280*Real.log (d:ℝ)⌉₊
  let H := (source ε c (witness hε hu).size d).filter (keptSide d small)
  let E : (Fin (m d)→ Fin d→ℝ) → FreeJacobiIndex L → ℝ := freeJacobiTest (signedCreatedFrame H L) (signedCreatedCoefficient H L d (m d)) (aspect d (m d)) L
  let μ := gaussianSample d (m d)
  let r := (d:ℝ)^(-(2/25:ℝ))
  let U := fun v => ∑i,E v i
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hr : 0< r := Real.rpow_pos_of_pos hd0 _
  have hL : 0< L := by have := hcap.2.1;dsimp only [L];omega
  have hi (i) : Integrable (fun v => E v i) μ := freeJacobiTest_integrable _ _ _ _ hL i
  have hint : Integrable U μ := integrable_finsetSum _ (fun i _ => hi i)
  have hp (v) (i) : 0≤ E v i := freeJacobiTest_nonneg _ _ _ _ v i
  have hsum : (∫v,U v ∂μ) ≤ (2*(d:ℝ)^(1/100:ℝ))*(C*(d:ℝ)^(-(19/100:ℝ))) := by
    rw [show (∫v,U v ∂μ)=_ from integral_finsetSum _ (fun i _=>hi i)]
    apply (Finset.sum_le_sum (fun i _ => hE i)).trans
    simp only [Finset.sum_const,Finset.card_univ,FreeJacobiIndex,Fintype.card_sum,Fintype.card_option,
      Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change (L:ℝ)+1+2+L ≤ 2*(d:ℝ)^(1/100:ℝ)
    have hh := Nat.cast_nonneg (α:=ℝ) L
    change ((L:ℝ)+2)^4 ≤ _ at hlog
    nlinarith only [hh,hlog,pow_nonneg hh 2,pow_nonneg hh 3,pow_nonneg hh 4]
  apply ((hint.div_const (r^2)).measure_le_integral (.of_forall fun v =>
    div_nonneg (Finset.sum_nonneg fun i _=>hp v i) (sq_nonneg r)) ?_).trans
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right hsum (sq_nonneg r)).trans_eq
    change _ = 2*C*(d:ℝ)^(-(1/50:ℝ))
    dsimp only [r]
    rw [show (2*(d:ℝ)^(1/100:ℝ))*(C*(d:ℝ)^(-(19/100:ℝ))) =
      (2*C)*((d:ℝ)^(1/100:ℝ)*(d:ℝ)^(-(19/100:ℝ))) by ring,
      ←Real.rpow_add hd0,←Real.rpow_mul_natCast hd0.le,mul_div_assoc,←Real.rpow_sub hd0]
    norm_num
  · intro v hbad
    change ¬∀i,E v i ≤ r^2 at hbad
    apply (one_le_div (sq_pos_of_pos hr)).mpr
    by_contra! hn
    exact hbad (fun i => (Finset.single_le_sum (f:=fun i=>E v i) (fun i _=>hp v i) (Finset.mem_univ i)).trans hn.le)

private theorem signedCreated_addition {d m : ℕ} (v : Fin m→ Fin d→ℝ) (L : ℕ) (A B : FramedCombination) :
    signedCreatedField (A+B) v L = signedCreatedField A v L + signedCreatedField B v L := by
  have he (j : ℕ) : stemSourcePolynomial (d:=d) (m:=m) (A+B) j =
      stemSourcePolynomial A j+stemSourcePolynomial B j :=
    map_add (Finsupp.linearCombination ℝ (fun τ : FramedShape => (FramedShape.stem j τ).toShape.matrixPolynomial d m)) A B
  simp only [signedCreatedField,finiteSignedActualStemPolynomial,he,map_add,
    smul_add,Finset.sum_add_distrib,neg_add,map_neg]

/-- The genuine sample-dependent inverse Gram projection of the entire signed
created field is within the inverse-cubic degree budget. -/
theorem intermediate_projected_created_good {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hκ : exponent ε≤1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) =>
      QFBound (constraintImage v (signedCreatedField (source ε c (witness hε hu).size d) v ⌈1280*Real.log (d:ℝ)⌉₊))
        (20000*(d:ℝ)^(-(3/40:ℝ)))) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  apply (((filteredTestGood hε hu hκ fam true).and (filteredTestGood hε hu hκ fam false)).and
    ((calibrated_signed_created_good hε hu hκ fam).and (near_trial_gates ha))).mono
  filter_upwards [ha.aspect_range,ProfileEscape.calibrated_profile_inputs hε hu fam,
    horizon_fourth_rpow (by norm_num : (0:ℝ)<1/200)] with d hg hdata hlog v hv
  let F := source ε c (witness hε hu).size d
  let L := ⌈1280*Real.log (d:ℝ)⌉₊
  let γ := aspect d (m d)
  let r := (d:ℝ)^(-(2/25:ℝ))
  let s := (d:ℝ)^(-(3/40:ℝ))
  let X := fun H => signedCreatedField H v L
  let U := fun t => F.filter (keptSide d t)
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hdata.1
  have hr : 0≤ r := Real.rpow_nonneg hd0.le _
  have hF : ∀τ∈F.support,ProperHorizontalShape τ :=
    horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace _ _ _ hdata.2.2.2.1)
  have hsub (t τ) (hτ : τ∈(U t).support) : ProperHorizontalShape τ := hF _ (Finset.mem_filter.mp hτ).1
  have hw := hv.2.2.1
  have h1 := projected_created_sub_aspect v hg.1 hg.2 hw hr (U true) (hsub true) hv.1.1
  have h2 := projected_created_sub_aspect v hg.1 hg.2 hw hr (U false) (hsub false) hv.1.2
  have hsplit : U true+U false=F := by
    ext τ
    have htrue : keptSide d true τ ↔ (τ.squares:ℝ)≤(d:ℝ)^(1/40:ℝ) := by simp [keptSide]
    have hfalse : keptSide d false τ ↔ ¬(τ.squares:ℝ)≤(d:ℝ)^(1/40:ℝ) := by simp [keptSide]
    by_cases hc : (τ.squares:ℝ)≤(d:ℝ)^(1/40:ℝ) <;>
      simp only [U,Finsupp.add_apply,Finsupp.filter_apply,htrue,hfalse,hc,not_true_eq_false,
        not_false_eq_true,ite_true,ite_false,add_zero,zero_add]
  have he : X (U true)+X (U false)=X F := by
    change signedCreatedField _ v L + signedCreatedField _ v L = signedCreatedField F v L
    rw [←signedCreated_addition,hsplit]
  have h := (h1.add h2).add (hv.2.1.smul γ)
  change QFBound ((constraintImage v (X (U true)) - γ • X (U true)) +
       (constraintImage v (X (U false)) - γ • X (U false)) + γ • X F) _ at h
  rw [show (constraintImage v (X (U true)) - γ • X (U true)) +
       (constraintImage v (X (U false)) - γ • X (U false)) + γ • X F = constraintImage v (X F) by
         rw [←he,map_add,smul_add];abel] at h
  apply h.mono
  have hcap : ((L:ℝ)+3)^2 ≤ 4*(d:ℝ)^(1/200:ℝ) := by
    change ((L:ℝ)+2)^4 ≤ _ at hlog
    have hj := Nat.cast_nonneg (α:=ℝ) L
    nlinarith only [hj,hlog,pow_nonneg hj 2,pow_nonneg hj 3,pow_nonneg hj 4]
  have hdepth : (L:ℝ) ≤ ((L:ℝ)+3)^2 := by nlinarith only [Nat.cast_nonneg (α:=ℝ) L,sq_nonneg (L:ℝ)]
  have hg0 : 0≤γ := by dsimp only [γ];linarith only [hg.1]
  have hg1 : γ≤1 := by dsimp only [γ];linarith only [hg.2]
  have hpow : (d:ℝ)^(1/200:ℝ)*r = s := by dsimp only [r,s];rw [←Real.rpow_add hd0];norm_num
  have hb : ((L:ℝ)+3)^2*r ≤ 4*s := (mul_le_mul_of_nonneg_right hcap hr).trans_eq (by rw [mul_assoc,hpow])
  change (2100*((L:ℝ)+3)^2*r+L*r)+(2100*((L:ℝ)+3)^2*r+L*r)+|γ| * s ≤ 20000*s
  rw [abs_of_nonneg hg0]
  have hs : 0 ≤ s := Real.rpow_nonneg hd0.le _
  have hd' : (L:ℝ)*r ≤ 4*s := (mul_le_mul_of_nonneg_right hdepth hr).trans hb
  have hγ' : γ*s ≤ s := (mul_le_mul_of_nonneg_right hg1 hs).trans_eq (one_mul _)
  nlinarith only [hb,hd',hγ',hs]

end EllipsoidFitting.Roadmap.VerticalPolynomial
