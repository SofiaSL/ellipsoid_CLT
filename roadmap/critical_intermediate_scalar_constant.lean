import roadmap.critical_intermediate_path
import roadmap.critical_profile_escape_rate
import proof.polynomial.vertical.scalar.transport

/-! The constant inverse mode of the shortened scalar is controlled on the
original Gaussian sample. The measured terminal of every retained stem is
bounded using its polynomial second moment. -/

open Filter Topology Matrix Polynomial MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness VerticalLongNormalOccupied GaussianPolynomialEnergy
  MPInsertion.GaussianIBP RemainingScaffold.VerticalLong.SingleHitDefect FreshBoundaryCovariance
  HorizontalMPEvolution HorizontalSpaceSupport ProjectedIdentityRotation VerticalRawEvaluation

/-- Dimension budgets for a calibrated source of arity 12K+2, retained size
at most (witnessCutoff+1)K and additional stem depth at most K. -/
theorem calibrated_coordinate_dimensions {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {d N : ℕ}
    (hk : 1 ≤ degree ε d) (hcap : N ≤ degree ε d) :
    let k : ℝ := degree ε d
    let D := 12*degree ε d+2
    let S := (witness hε hu).size d
    let V := 3*(D*S)+1
    let C := 45*(witnessCutoff+1)+10
    (D:ℝ)+1 ≤ 15*k ∧ (N:ℝ)+1 ≤ 2*k ∧ (V:ℝ)+1 ≤ C*k^2 ∧ (V:ℝ)+N+2 ≤ C*k^2 := by
  intro k D S V C
  have hk1 : 1 ≤ k := by dsimp only [k]; exact_mod_cast hk
  have hD : (D:ℝ)+1 ≤ 15*k := by dsimp [D,k]; push_cast; linarith
  have hNK : (N:ℝ) ≤ k := by dsimp only [k]; exact_mod_cast hcap
  have hN : (N:ℝ)+1 ≤ 2*k := by linarith
  have hS := witness_size_le hε hu d
  have hWC := witnessCutoff_pos
  have hW : (V:ℝ)+N+2 ≤ C*k^2 := by
    dsimp only [V,C]; push_cast
    have hs : (S:ℝ) ≤ (witnessCutoff+1)*k := hS
    nlinarith only [mul_le_mul (by linarith : (D:ℝ) ≤ 15*k) hs (Nat.cast_nonneg _) (by positivity),
      hk1,hNK,one_le_pow₀ hk1 (n:=2),mul_nonneg (sub_nonneg.mpr hk1) (zero_le_one.trans hk1)]
  have hV : (V:ℝ)+1 ≤ C*k^2 := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  exact ⟨hD,hN,hV,hW⟩

/-- All terminal measurements through the original long stem cap are at most
the sixth power of the degree, jointly with probability tending to one. -/
theorem calibrated_measured_stem_gates {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := source ε c (witness hε hu).size d
      ∀ j ≤ ⌈1280*Real.log (d:ℝ)⌉₊, |sampleAverage (d:=d) (constraintMap v
        (evaluateFramed v (sourceMap H (boundarySourceDepth j))))| ≤ (degree ε d:ℝ)^6) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  let C : ℝ := 45*(witnessCutoff+1)+10
  let A : ℝ := C^2*(2048*(4*C)^2*15^2*5^2)
  have hlim := ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).comp
    (degree_tendsto hu)).const_mul (2*A)
  simp only [Function.comp_def,mul_zero] at hlim
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim)
  filter_upwards [ha.aspect_range,ProfileEscape.calibrated_profile_inputs hε hu fam,
    (degree_tendsto hu).eventually_ge_atTop 1, eventually_cap_near_optimal (κ:=1280) hu (by norm_num)]
    with d hg ⟨hd,_,_,hproper,hcost,hmass,_⟩ hk hcap
  let D := 12*degree ε d+2
  let S := (witness hε hu).size d
  let V := 3*(D*S)+1
  let k : ℝ := degree ε d
  let N := ⌈1280*Real.log (d:ℝ)⌉₊
  let H := source ε c (witness hε hu).size d
  let f := retained (c d) (degree ε d) D S
  let E (j : ℕ) (v : Fin (m d) → Fin d → ℝ) :=
    (MvPolynomial.eval (fun rc => v rc.1 rc.2) (measuredTerminal (sourceMap H (boundarySourceDepth j))))^2
  let μ := gaussianSample d (m d)
  have hcap' : N≤ degree ε d := hcap.2.2
  obtain ⟨hD,hN,hV,hW⟩ := calibrated_coordinate_dimensions hε hu hk hcap'
  have hk0 : 0< k := Nat.cast_pos.mpr hk
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hgu := (div_le_iff₀ (sq_pos_of_pos hd0)).mp hg.2
  have hm : m d≤ d^2 := by exact_mod_cast (show (m d:ℝ)≤(d:ℝ)^2 by linarith only [hgu,sq_nonneg (d:ℝ)])
  have hI (j : ℕ) : Integrable (E j) μ := by
    convert integrable_eval (d:=d) (m:=m d) ((measuredTerminal (sourceMap H (boundarySourceDepth j)))^2) using 1
    funext v;exact (map_pow _ _ _).symm
  have hE (j : Fin (N+1)) : (∫v,E j.val v ∂μ)≤ A*k^10 := by
    have hp : sourceDepthCost (boundarySourceDepth j.val)≤ N+1 := by
      have he : sourceDepthCost (boundarySourceDepth j.val)=j.val := by cases j.val <;> rfl
      rw [he];omega
    have hh := measured_terminal_energy (T:=N) (D:=D) hd hm (γ:=aspect d (m d)) (by linarith only [hg.1])
      (by linarith only [hg.2]) (by unfold aspect;apply le_of_eq;ring) f hproper
      hcost hmass (activationCoefficients (degree ε d)) (activationCoefficients_abs_le _) (boundarySourceDepth j.val) hp
    simp only [expectation, LinearMap.coe_mk, AddHom.coe_mk, map_pow] at hh
    apply hh.trans
    change (V+1:ℝ)^2*(2048*(4*(V+N+2:ℝ))^2*(D+1:ℝ)^2*5^2)≤_
    calc _ ≤ (C*k^2)^2*(2048*(4*(C*k^2))^2*(15*k)^2*5^2) := by gcongr
         _ = _ := by dsimp only [A];ring
  let U := fun v : Fin (m d) → Fin d → ℝ => ∑j : Fin (N+1),E j.val v
  have huI : Integrable U μ := integrable_finsetSum _ (fun j _ => hI j.val)
  have hM : (∫v,U v ∂μ)≤(2*k)*(A*k^10) := by
    rw [show (∫v,U v ∂μ)=_ from integral_finsetSum _ (fun (j : Fin (N+1)) _ => hI j.val)]
    apply (Finset.sum_le_sum (fun j _ => hE j)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right hN (by dsimp only [A];positivity)
  have htail := (huI.div_const (k^12)).measure_le_integral (.of_forall fun v =>
    div_nonneg (Finset.sum_nonneg (fun j _ => sq_nonneg _)) (pow_nonneg hk0.le _))
    (s:={v | k^12< U v}) (fun _ h => (one_le_div (pow_pos hk0 _)).mpr (le_of_lt h))
  apply (measure_mono (t:={v | k^12< U v}) (fun v hv => ?_)).trans (htail.trans ?_)
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right hM (by positivity)).trans_eq
    change _=2*A*k⁻¹
    field_simp

  · exact lt_of_not_ge (fun h => hv fun j hj => by
      change j≤ N at hj
      let z : Fin (N+1) := ⟨j,by omega⟩
      have hh := (Finset.single_le_sum (s:=Finset.univ) (f:=fun j : Fin (N+1) => E j.val v)
        (fun i _ => sq_nonneg _) (Finset.mem_univ z)).trans h
      apply (sq_le_sq₀ (abs_nonneg _) (pow_nonneg hk0.le 6)).mp
      simpa only [sq_abs,←pow_mul,←measuredTerminal_eval] using hh)

open GramRankOne
open private frobInner_sub_left frobInner_smul_right from graph.gram_positive_rank_one_decomposition

/-- The inverse mode given by the constant polynomial one with unit terminals. -/
noncomputable def constantTerminal {d m : ℕ} (v : Fin m → Fin d → ℝ) : Mat d →ₗ[ℝ] ℝ where
  toFun X := frobInner ((d:ℝ)⁻¹ • traceFreeLinearCombination v 1) X
  map_add' _ _ := frobInner_add_right ..
  map_smul' c X := by rw [frobInner_smul_right]; rfl

theorem constantTerminal_framed {d m : ℕ} (v : Fin m → Fin d → ℝ) (H : FramedCombination) :
    constantTerminal v (evaluateFramed v H) =
      sampleAverage (d:=d) (constraintMap v (evaluateFramed v H)) := by
  have he : traceFreeLinearCombination v 1 = liftMap v 1 -
      (∑ i, (v i ⬝ᵥ v i)/(d:ℝ)) • (1:Mat d) := by
    simp only [traceFreeLinearCombination,Pi.one_apply,one_smul,traceFreeRankOne,
      Finset.sum_sub_distrib,Finset.sum_smul,liftMap_apply]
  change frobInner ((d:ℝ)⁻¹ • traceFreeLinearCombination v 1) _ = _
  rw [frobInner_smul_left,he,frobInner_sub_left,frobInner_liftMap_left,
    frobInner_smul_left,frobInner_one_left,VerticalMPCollision.evaluateFramed_trace_eq_zero]
  simp [sampleAverage,div_eq_inv_mul]

/-- A joint bound on the measured proper stems bounds the entire constant
inverse mode of the shortened receiver deterministically. -/
theorem third_log_constant_on_gates {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (H : FramedCombination) {U : ℝ}
    (hγ : 1/4 ≤ γ) (hu : γ ≤ 3/4) (hd : 1 ≤ Real.log (d:ℝ))
    (gate : ∀ j ≤ ⌈1280*Real.log (d:ℝ)⌉₊, |sampleAverage (d:=d) (constraintMap v
      (evaluateFramed v (sourceMap H (boundarySourceDepth j))))| ≤ U) :
    |constantTerminal v (thirdLogReceiver v γ H)| ≤ ((⌈Real.log (d:ℝ)/3⌉₊:ℕ)+4:ℝ)*U := by
  let T := ⌈Real.log (d:ℝ)/3⌉₊
  have hT : T ≤ ⌈1280*Real.log (d:ℝ)⌉₊ := Nat.ceil_le_ceil (by linarith)
  have h0 : |constantTerminal v (evaluateFramed v H)| ≤ U := by
    rw [constantTerminal_framed]
    simpa only [boundarySourceDepth,sourceMap_none] using gate 0 (Nat.zero_le _)
  have hlev (l : ℕ) (hl : l ∈ Finset.range T) : |constantTerminal v (verticalLevel v l H)| ≤ U := by
    have hh := gate (l+1) ((Finset.mem_range.mp hl).trans_le hT)
    change |sampleAverage (d:=d) (constraintMap v (evaluateFramed v (sourceMap H (some l))))| ≤ U at hh
    rw [verticalLevel_eq_signed_horizontalStem,←evaluate_sourceMap_some,map_smul,smul_eq_mul,abs_mul,
      abs_neg_one_pow,one_mul,constantTerminal_framed]
    exact hh
  have hs : |(1-γ)⁻¹*γ| ≤ 4 := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (by linarith)),
      inv_mul_eq_div,div_le_iff₀ (by linarith : 0 < 1-γ)]
    linarith
  unfold thirdLogReceiver
  rw [map_add,map_sum,map_smul,smul_eq_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have hsum := (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum hlev)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  exact (add_le_add hsum (mul_le_mul hs h0 (abs_nonneg _) (by norm_num))).trans_eq (by dsimp [T];ring)

open MPInverse

/-- Remove the zero graph-polynomial mode from each partial sum of signed
orthogonal modes in the inverse. -/
noncomputable def positiveInverseModes (γ : ℝ) (L : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (L+1), ∑ n ∈ Finset.range j, signedGraphMode γ (n+1)

theorem mpInversePolynomial_constant_add_positive (γ : ℝ) (L : ℕ) :
    mpInversePolynomial γ L = (L+1) • (1:ℝ[X]) + positiveInverseModes γ L := by
  have hmode (j : ℕ) : signedOrthogonalMode γ j =
      1 + ∑ n ∈ Finset.range j, signedGraphMode γ (n+1) := by
    rw [←sum_signedGraphMode_eq_signedOrthogonal,Finset.sum_range_succ',signedGraphMode_zero,add_comm]
  simp only [mpInversePolynomial,←signedOrthogonalMode_eq_polynomial_sign,hmode,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,positiveInverseModes]

/-- The multiplicity of the constant graph mode is paid along with all stems.
At degree exponent 1/45 this gives the smaller bound O(d^(8/45)). -/
theorem third_log_weighted_constant_good {ε β : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : 8*exponent ε ≤ β)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let T := ⌈Real.log (d:ℝ)/3⌉₊
      let γ := aspect d (m d)
      let H := source ε c (witness hε hu).size d
      |((T:ℝ)+1)*constantTerminal v (thirdLogReceiver v γ H)| ≤ 2560*(d:ℝ)^β) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  apply (calibrated_measured_stem_gates hε hu fam).mono
  filter_upwards [ha.aspect_range,eventually_cap_near_optimal (κ:=1280) hu (by norm_num),
    (degree_tendsto hu).eventually_ge_atTop 1, eventually_ge_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1]
      with d hg hcap hk hd hlog v gate
  let T := ⌈Real.log (d:ℝ)/3⌉₊
  let k : ℝ := degree ε d
  change 1 ≤ Real.log (d:ℝ) at hlog
  have hT : T ≤ degree ε d := (Nat.ceil_le_ceil (by linarith : Real.log (d:ℝ)/3 ≤ 1280*Real.log d)).trans hcap.2.2
  have hTr : (T:ℝ) ≤ k := by dsimp only [k]; exact_mod_cast hT
  have hk1 : 1 ≤ k := by dsimp only [k]; exact_mod_cast hk
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hscore := third_log_constant_on_gates v _ _ hg.1 hg.2 hlog gate
  have hw : ((T:ℝ)+1)*(((T:ℝ)+4)*k^6) ≤ 10*k^8 := calc
    _ ≤ (2*k)*((5*k)*k^6) := by gcongr <;> linarith
    _ = _ := by ring
  have hk8 : k^8 ≤ 256*(d:ℝ)^β := calc
    _ ≤ (2*(d:ℝ)^exponent ε)^8 := pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_bounds hu hd).2 _
    _ = 256*(d:ℝ)^(8*exponent ε) := by rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg d)]; norm_num; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 hκ) (by norm_num)
  change |((T:ℝ)+1)*_| ≤ _
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (T:ℝ)+1)]
  exact ((mul_le_mul_of_nonneg_left hscore (by positivity : 0 ≤ (T:ℝ)+1)).trans hw).trans (by linarith only [hk8])

/-- The shortened scalar formed using only positive graph-mode indices. -/
noncomputable def positiveModeScalar {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (H : FramedCombination) : ℝ :=
  let L := ⌈Real.log (d:ℝ)/3⌉₊
  frobInner ((d:ℝ)⁻¹ • traceFreeLinearCombination v
    (aeval (traceFreeGram v) (positiveInverseModes γ L) *ᵥ 1)) (thirdLogReceiver v γ H)

theorem thirdLogScalar_eq_constant_add_positive {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) :
    thirdLogScalar v γ H = ((⌈Real.log (d:ℝ)/3⌉₊:ℕ)+1:ℝ)*constantTerminal v (thirdLogReceiver v γ H)
      + positiveModeScalar v γ H := by
  let L := ⌈Real.log (d:ℝ)/3⌉₊
  have hrow : (aeval (traceFreeGram v) (mpInversePolynomial γ L)) *ᵥ (1:Fin m → ℝ) =
      ((L:ℝ)+1) • (1:Fin m → ℝ) + aeval (traceFreeGram v) (positiveInverseModes γ L) *ᵥ 1 := by
    rw [mpInversePolynomial_constant_add_positive,map_add,map_nsmul,map_one,Matrix.add_mulVec,
      ←Nat.cast_smul_eq_nsmul ℝ,Matrix.smul_mulVec,Matrix.one_mulVec,Nat.cast_add_one]
  have hadd (x y : Fin m → ℝ) : traceFreeLinearCombination v (x+y) =
      traceFreeLinearCombination v x + traceFreeLinearCombination v y := by
    simp only [traceFreeLinearCombination,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  have hsmul (a : ℝ) (x : Fin m → ℝ) : traceFreeLinearCombination v (a • x) =
      a • traceFreeLinearCombination v x := by
    simp only [traceFreeLinearCombination,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
  change frobInner ((d:ℝ)⁻¹ • traceFreeLinearCombination v (_ *ᵥ _)) _ = _
  rw [hrow,hadd,hsmul,smul_add,frobInner_add_left,smul_comm (d:ℝ)⁻¹ _,frobInner_smul_left]
  rfl

/-- Only positive inverse graph modes remain in the scalar certificate at
degree exponent 1/45. -/
theorem third_log_scalar_power_of_positive_modes {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : 8*exponent ε ≤ 2/5)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    {A : ℝ} (hA : 0 ≤ A) (hpositive : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      |positiveModeScalar v (aspect d (m d)) (source ε c (witness hε hu).size d)| ≤ A*(d:ℝ)^(2/5:ℝ))) :
    ThirdLogScalarPower ε m c (witness hε hu).size := by
  refine ⟨2560+A,by positivity,((third_log_weighted_constant_good hε hu hκ fam).and hpositive).mono ?_⟩
  exact Eventually.of_forall fun d v h => by
    rw [thirdLogScalar_eq_constant_add_positive]
    exact (abs_add_le ..).trans ((add_le_add h.1 h.2).trans_eq (by ring))

end EllipsoidFitting.Roadmap.VerticalPolynomial
