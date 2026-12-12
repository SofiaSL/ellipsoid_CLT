import roadmap.critical_intermediate_positive_stems

/-! Positive-depth derivative stems on the narrower degree schedule, using the
single-wrap bound with sixth-power vertex loss and cutoff d^(1/47). -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness HorizontalMPEvolution VerticalLongFiniteCoefficients
  DerivativeFourier DerivativeFourier.Secondary InitialRootedWick.SourcePins InitialSourceDerivative
  CompressedLiftGram HorizontalSpaceSupport PatternExpansion

private theorem stem_energy_of_absolute {d m j V : ℕ} (hd : 1≤ d) (hm : m≤ d^2)
    (hγ : 2*(m:ℝ)/(d:ℝ)^2≤1) (H : FramedCombination) (hp : ∀τ∈H.support,ProperHorizontalShape τ)
    (hV : ∀τ∈H.support,τ.toShape.vertexCount≤ V) {U : ℝ}
    (hb : (∫v, frobInner (leadAbsoluteField H v) (leadAbsoluteField H v) ∂gaussianSample d m)
      ≤ Real.sqrt ((d:ℝ)*U)) :
    (∫v, ‖rscLeadSequence H v (j+1)‖^2 ∂gaussianSample d m) ≤
      (Real.sqrt (2^45:ℝ)*32^2)*((V:ℝ)+2*j+4)^6*Real.sqrt U := by
  let N := V+2*j+3
  have hN (i : RscLeadIndex H) : (rscLeadFrame H i).squares+((rscLeadFrame H i).interior+2)≤ V+3 :=
    (rscLeadFrame_metadata H hp i).2.2.2.trans (Nat.add_le_add_right (hV _ i.1.property) 3)
  have hr (i : RscLeadIndex H) : (FramedShape.stem j (rscLeadFrame H i)).squares≤ N := by
    rw [FramedShape.stem_squares];dsimp only [N];have := hN i;omega
  have hc (i : RscLeadIndex H) : (FramedShape.stem j (rscLeadFrame H i)).interior+2≤ N := by
    rw [FramedShape.stem_interior];dsimp only [N];have := hN i;omega
  apply (Canonical.stem_operator_energy hd hm (rscLeadFrame H) (rscLeadCoefficient H d m) j N hr hc).trans
  have hg := pow_le_one₀ (by positivity : 0≤2*(m:ℝ)/(d:ℝ)^2) hγ (n:=j)
  have hh := mul_le_of_le_one_left (integral_nonneg (μ:=gaussianSample d m) (fun v =>
    frobInner_self_nonneg (leadAbsoluteField H v))) hg
  rw [mul_assoc ((32*(N+1:ℝ)^3)^2)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh.trans hb) (sq_nonneg _))
    (Real.sqrt_nonneg _)).trans_eq
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul (Nat.cast_nonneg _)]
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  dsimp only [N];push_cast
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hd0)]
  ring


/-- The bound is uniform in the positive stem depth through the inverse horizon. -/
theorem calibrated_narrow_positive_stem_energy {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 2/95) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃B : ℝ, 0≤ B ∧ ∀ᶠ d : ℕ in atTop, ∀j≤⌈1280*Real.log (d:ℝ)⌉₊+2,
      (∫v : Fin (m d) → Fin d → ℝ, ‖rscLeadSequence (source ε c (witness hε hu).size d) v (j+1)‖^2
        ∂gaussianSample d (m d)) ≤ B*(d:ℝ)^(-(6/47:ℝ)) := by
  let C₀ := mixedMomentConstant
  let C₁ := (5:ℝ)^4*(12*lowProfileConstant+2)
  have hC₀ : 0≤ C₀ := mixedMomentConstant_nonneg
  have hC₁ : 0≤ C₁ := by dsimp [C₁,lowProfileConstant]; positivity
  let G := Real.sqrt (2^45:ℝ)*32^2
  let B := 32*(G*10^6)*(Real.sqrt C₀+Real.sqrt C₁)
  have hG : 0≤ G := by dsimp only [G];positivity
  have hB : 0≤ B := by dsimp only [B];positivity
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  refine ⟨B,hB,?_⟩
  have h₄₅ : exponent ε ≤ 1/45 := by linarith only [hκ]
  have h₄₇ : exponent ε < 1/47 := by linarith only [hκ]
  filter_upwards [calibrated_mixed_raw_fourth_of_power hε hu h₄₅ h₄₇ (by norm_num) (by norm_num) fam,
    calibrated_absolute_high_cost_frob hε hu h₄₅ h₄₇ fam (by norm_num : 0 < (4:ℝ)),
    ProfileEscape.calibrated_profile_inputs hε hu fam, ha.aspect_range, feedback_dimensions ha,
    calibrated_created_profile_dimensions hε hu h₄₅ fam,
    horizon_fourth_rpow (by norm_num : (0:ℝ)<1/10000)] with d hlow hhigh ⟨hd,_,_,hf,hs,_,_⟩ hg hdim
      ⟨_,hvol,_⟩ hlog
  let K := degree ε d
  let D := 12*K+2
  let S := (witness hε hu).size d
  let L := ⌈1280*Real.log (d:ℝ)⌉₊
  let f := retainedWith ε c (witness hε hu).size d
  let H := source ε c (witness hε hu).size d
  let μ := gaussianSample d (m d)
  let x := (d:ℝ)^(1/47:ℝ)
  let y := (d:ℝ)^(1/22:ℝ)
  let p := fun τ : FramedShape => (τ.squares:ℝ)≤ x
  let V₀ := 3*⌊x⌋₊+1
  let V₁ := 3*(D*S)+1
  have hd1 : 1≤(d:ℝ) := Nat.one_le_cast.mpr hd
  have hd0 := zero_lt_one.trans_le hd1
  have hx : 1≤ x := Real.one_le_rpow hd1 (by norm_num)
  have hy : x≤ y := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have ht : 1≤(L+2:ℝ) := by linarith only [Nat.cast_nonneg (α:=ℝ) L]
  have hL : (L+2:ℝ)≤(d:ℝ)^(1/10000:ℝ) :=
    (by simpa using pow_le_pow_right₀ ht (by decide : 1≤4) : (L+2:ℝ)≤(L+2:ℝ)^4).trans hlog
  have hLx : (L+2:ℝ)≤ x := hL.trans (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num))
  have hV₀ : (V₀:ℝ)≤4*x := by dsimp only [V₀];push_cast;linarith only [Nat.floor_le (zero_le_one.trans hx),hx]
  have hV₁ : (V₁:ℝ)≤4*y := by
    change ((2*(D*S+L)+1:ℕ):ℝ)≤ y at hvol
    dsimp only [V₁];push_cast at hvol ⊢
    linarith only [hvol,mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (Nat.cast_nonneg S),Nat.cast_nonneg (α:=ℝ) L]
  have hg₁ : 2*(m d:ℝ)/(d:ℝ)^2≤1 := hg.2.trans (by norm_num)
  have hpow (a : ℝ) (C : ℝ) (hC : 0≤ C) : Real.sqrt (C*(d:ℝ)^a)=Real.sqrt C*(d:ℝ)^(a/2) := by
    rw [Real.sqrt_mul hC,Real.sqrt_eq_rpow ((d:ℝ)^a),←Real.rpow_mul hd0.le];congr 2;ring
  have hscale {u N : ℕ} {t a C : ℝ} (hC : 0≤ C) (hn : (N:ℝ)+2*u+4 ≤ 10*(d:ℝ)^t)
      (hpaid : 6*t+a/2 ≤ -(6/47:ℝ)) :
      G*((N:ℝ)+2*u+4)^6*Real.sqrt (C*(d:ℝ)^a) ≤ (G*10^6*Real.sqrt C)*(d:ℝ)^(-(6/47:ℝ)) := by
    rw [hpow a C hC]
    calc _ ≤ G*(10*(d:ℝ)^t)^6*(Real.sqrt C*(d:ℝ)^(a/2)) := by gcongr
         _ = (G*10^6*Real.sqrt C)*(d:ℝ)^(6*t+a/2) := by
           rw [mul_pow,←Real.rpow_mul_natCast hd0.le,Real.rpow_add hd0]
           push_cast;rw [mul_comm t 6];ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 hpaid) (by positivity)
  have he (j : ℕ) (hj : j≤ L+2) :
      (∫v : Fin (m d) → Fin d → ℝ, ‖rscLeadSequence H v (j+1)‖^2 ∂μ) ≤ B*(d:ℝ)^(-(6/47:ℝ)) := by
    let E₀ := (G*10^6*Real.sqrt C₀)*(d:ℝ)^(-(6/47:ℝ))
    let E₁ := (G*10^6*Real.sqrt C₁)*(d:ℝ)^(-(6/47:ℝ))
    have hjR : (j:ℝ)≤ x := (by exact_mod_cast hj : (j:ℝ)≤ L+2).trans hLx
    apply (activation_stem_energy (K:=K) (f:=f) (B:=2*(E₀+E₁)) (by dsimp only [E₀,E₁];positivity) ?_).trans_eq
    · dsimp only [B,E₀,E₁];ring
    intro u hu hD
    let X := properHorizontalChain f u
    have hproper := horizontalSpace_support (properHorizontalChain_mem_horizontalSpace f u hf hu)
    have h₀ τ (hτ : τ∈(X.filter p).support) : τ∈X.support ∧ p τ := Finset.mem_filter.mp hτ
    have h₁ τ (hτ : τ∈(X.filter (fun τ => ¬p τ)).support) : τ∈X.support ∧ ¬p τ := Finset.mem_filter.mp hτ
    have hVlow τ (hτ : τ∈(X.filter p).support) : τ.toShape.vertexCount≤ V₀ := by
      have hh := h₀ τ hτ
      have ht := Nat.le_floor (show (τ.squares:ℝ)≤ x from hh.2)
      have hb := VerticalRootPairGramWick.properHorizontalShape_balanced (hproper τ hh.1)
      unfold FramedShape.Balanced at hb
      change τ.squares+(τ.interior+2)≤3*⌊x⌋₊+1
      omega
    have hVhi τ (hτ : τ∈(X.filter (fun τ => ¬p τ)).support) : τ.toShape.vertexCount≤ V₁ := by
      have hh := properHorizontalChain_support_vertexCount f S hs u (by omega : 0< u) τ (h₁ τ hτ).1
      have hm := Nat.mul_le_mul_right S hD
      dsimp only [V₁,D];omega
    have hr := absolute_filtered_frob_of_budget p hu hf (hlow u hu hD)
    simp only [show 23*(1/47:ℝ)-1 = -(24/47:ℝ) by norm_num] at hr
    have hl := (stem_energy_of_absolute (j:=j) hd hdim.2.1 hg₁ (X.filter p)
      (fun τ hτ => hproper τ (h₀ τ hτ).1) hVlow hr).trans
      (hscale hC₀ (by change (V₀:ℝ)+2*j+4 ≤ 10*x;linarith only [hV₀,hjR,hx])
        (by norm_num : 6*(1/47:ℝ)+(-(24/47:ℝ))/2 ≤ -(6/47:ℝ)))
    have hh := (stem_energy_of_absolute (j:=j) hd hdim.2.1 hg₁ (X.filter (fun τ => ¬p τ))
      (fun τ hτ => hproper τ (h₁ τ hτ).1) hVhi (hhigh u hu hD)).trans
      (hscale hC₁ (by change (V₁:ℝ)+2*j+4 ≤ 10*y;linarith only [hV₁,hjR,hx,hy])
        (by norm_num : 6*(1/22:ℝ)+(-(4:ℝ))/2 ≤ -(6/47:ℝ)))
    exact filtered_stems_sum_sq X p hl hh
  exact he

end EllipsoidFitting.Roadmap.VerticalPolynomial
