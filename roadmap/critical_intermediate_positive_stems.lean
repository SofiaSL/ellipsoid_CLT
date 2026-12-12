import roadmap.critical_intermediate_absolute_cost_tail
import roadmap.critical_intermediate_derivative_residuals
import roadmap.critical_intermediate_masked_wrap

/-! All positive-depth derivatives at the original inverse horizon have
second moment at most a constant times d^(-61/440) on the calibrated
degree schedule up to d^(1/45). -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness HorizontalMPEvolution VerticalLongFiniteCoefficients
  DerivativeFourier DerivativeFourier.Secondary InitialRootedWick.SourcePins InitialSourceDerivative
  CompressedLiftGram HorizontalSpaceSupport PatternExpansion

private theorem two_column_energy_of_absolute {d m j V : ℕ} (hd : 1≤ d) (hm : m≤ d^2)
    (hγ : 2*(m:ℝ)/(d:ℝ)^2≤1) (H : FramedCombination) (hp : ∀τ∈H.support,ProperHorizontalShape τ)
    (hV : ∀τ∈H.support,τ.toShape.vertexCount≤ V) {U : ℝ}
    (hb : (∫v, frobInner (leadAbsoluteField H v) (leadAbsoluteField H v) ∂gaussianSample d m)
      ≤ Real.sqrt ((d:ℝ)*U)) :
    (∫v, ‖rscLeadSequence H v (j+1)‖^2 ∂gaussianSample d m) ≤
      (Real.sqrt (2^45:ℝ)*32^2)*((V:ℝ)+2*j+4)^4*Real.sqrt U := by
  let N := V+2*j+3
  have hN (i : RscLeadIndex H) : (rscLeadFrame H i).squares+((rscLeadFrame H i).interior+2)≤ V+3 :=
    (rscLeadFrame_metadata H hp i).2.2.2.trans (Nat.add_le_add_right (hV _ i.1.property) 3)
  have hr (i : RscLeadIndex H) : (FramedShape.stem j (rscLeadFrame H i)).squares≤ N := by
    rw [FramedShape.stem_squares];dsimp only [N];have := hN i;omega
  have hc (i : RscLeadIndex H) : (FramedShape.stem j (rscLeadFrame H i)).interior+2≤ N := by
    rw [FramedShape.stem_interior];dsimp only [N];have := hN i;omega
  apply (stem_operator_two_column_energy hd hm (rscLeadFrame H) (rscLeadCoefficient H d m) j N hr hc).trans
  have hg := pow_le_one₀ (by positivity : 0≤2*(m:ℝ)/(d:ℝ)^2) hγ (n:=j)
  have hh := mul_le_of_le_one_left (integral_nonneg (μ:=gaussianSample d m) (fun v =>
    frobInner_self_nonneg (leadAbsoluteField H v))) hg
  rw [mul_assoc (1024*(N+1:ℝ)^4)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh.trans hb) (by positivity : 0 ≤ 1024*(N+1:ℝ)^4))
    (Real.sqrt_nonneg _)).trans_eq
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul (Nat.cast_nonneg _)]
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  dsimp only [N];push_cast
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hd0)]
  ring


/-- The nonlinear activation transfers a uniform arity bound with factor sixteen. -/
theorem activation_stem_energy {d m K j : ℕ} {f : DerivationTree →₀ ℝ}
    {B : ℝ} (hB : 0≤ B) (hchain : ∀ u,2≤ u → u≤12*K+2 →
      (∫v : Fin m → Fin d → ℝ,‖rscLeadSequence (properHorizontalChain f u) v (j+1)‖^2
        ∂gaussianSample d m)≤ B) :
    (∫v : Fin m → Fin d → ℝ,‖rscLeadSequence
      (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f) v (j+1)‖^2 ∂gaussianSample d m) ≤ 16*B := by
  let J := Finset.univ.filter (fun u : Fin (12*K+2+1) => 2≤ u.val)
  let b := fun u : Fin (12*K+2+1) => activationCoefficients K u.val
  let Y := fun (u : Fin (12*K+2+1)) (v : Fin m → Fin d → ℝ) => rscLeadSequence (properHorizontalChain f u.val) v (j+1)
  let h := ∑u∈J,|b u|
  have h₀ : 0≤ h := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hi (u) : Integrable (fun v => ‖Y u v‖^2) (gaussianSample d m) := Canonical.stem_integrable _ _
  have he (u) (hu : u∈J) : (∫v,‖Y u v‖^2 ∂gaussianSample d m)≤ B :=
    hchain u.val (Finset.mem_filter.mp hu).2 (by have := u.isLt;omega)
  have eqn (v : Fin m → Fin d → ℝ) : rscLeadSequence (properHorizontalPolynomial (activationCoefficients K)
      (12*K+2) f) v (j+1)=∑u∈J,b u • Y u v := by
    simp only [Y,stem_linear,properHorizontalPolynomial,map_sum,map_smul,J,b]
  apply (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_finsetSum J (fun u _ => (hi u).const_mul |b u|)).const_mul h) (.of_forall fun v => ?_)).trans
  · simp only [integral_const_mul,integral_finsetSum _ (fun u _ => (hi u).const_mul _)]
    have hh := Finset.sum_le_sum (fun u hu => mul_le_mul_of_nonneg_left (he u hu) (abs_nonneg (b u)))
    rw [←Finset.sum_mul] at hh
    apply (mul_le_mul_of_nonneg_left hh h₀).trans
    calc h*(h*B) = h^2*B := by ring
         _ ≤ (4:ℝ)^2*B := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ (activation_nonlinear_abs_sum K) _) hB
         _ = _ := by norm_num
  · rw [eqn]
    simpa only [Nat.reduceSubDiff,pow_one,h] using norm_weighted_sum_pow_le J b (fun u => Y u v) 2 (by decide)

/-- Recombine the two complementary cost ranges before estimating a stem. -/
theorem filtered_stems_sum_sq {d m j : ℕ} (H : FramedCombination) (p : FramedShape → Prop)
    [DecidablePred p] {B₁ B₂ : ℝ}
    (h₁ : (∫v : Fin m → Fin d → ℝ,‖rscLeadSequence (H.filter p) v (j+1)‖^2 ∂gaussianSample d m)≤ B₁)
    (h₂ : (∫v : Fin m → Fin d → ℝ,‖rscLeadSequence (H.filter (fun τ => ¬p τ)) v (j+1)‖^2 ∂gaussianSample d m)≤ B₂) :
    (∫v : Fin m → Fin d → ℝ,‖rscLeadSequence H v (j+1)‖^2 ∂gaussianSample d m)≤2*(B₁+B₂) := by
  let lo := H.filter p
  let hi := H.filter (fun τ => ¬p τ)
  have he : H=lo+hi := by ext τ;by_cases ht : p τ <;> simp [lo,hi]
  have hlin (v : Fin m → Fin d → ℝ) : rscLeadSequence H v (j+1) = rscLeadSequence lo v (j+1)+rscLeadSequence hi v (j+1) := by
    simp only [stem_linear];rw [he,map_add]
  have il := Canonical.stem_integrable (m:=m) (d:=d) lo (j+1)
  have ih := Canonical.stem_integrable (m:=m) (d:=d) hi (j+1)
  apply (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((il.add ih).const_mul 2)
    (.of_forall fun v => ?_)).trans
  · simp only [integral_const_mul,Pi.add_apply,integral_add il ih]
    exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)
  · rw [hlin]
    have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (rscLeadSequence lo v (j+1)) (rscLeadSequence hi v (j+1))) 2
    have h := sq_nonneg (‖rscLeadSequence lo v (j+1)‖-‖rscLeadSequence hi v (j+1)‖)
    exact hn.trans (by dsimp only [Pi.add_apply];nlinarith only [h])

/-- The bound is uniform in the positive stem depth through the inverse horizon. -/
theorem calibrated_positive_stem_energy {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃B : ℝ, 0≤ B ∧ ∀ᶠ d : ℕ in atTop, ∀j≤⌈1280*Real.log (d:ℝ)⌉₊+2,
      (∫v : Fin (m d) → Fin d → ℝ, ‖rscLeadSequence (source ε c (witness hε hu).size d) v (j+1)‖^2
        ∂gaussianSample d (m d)) ≤ B*(d:ℝ)^(-(61/440:ℝ)) := by
  let C₀ := mixedMomentConstant
  let C₁ := (5:ℝ)^4*(12*lowProfileConstant+2)
  have hC₀ : 0≤ C₀ := mixedMomentConstant_nonneg
  have hC₁ : 0≤ C₁ := by dsimp [C₁,lowProfileConstant]; positivity
  let G := Real.sqrt (2^45:ℝ)*32^2
  let B := 32*(G*10^4)*(Real.sqrt C₀+Real.sqrt C₁)
  have hG : 0≤ G := by dsimp only [G];positivity
  have hB : 0≤ B := by dsimp only [B];positivity
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  refine ⟨B,hB,?_⟩
  filter_upwards [calibrated_absolute_cost_frob hε hu hκ fam (by norm_num : 0 < (4:ℝ)),
    ProfileEscape.calibrated_profile_inputs hε hu fam, ha.aspect_range, feedback_dimensions ha,
    calibrated_created_profile_dimensions hε hu hκ fam,
    horizon_fourth_rpow (by norm_num : (0:ℝ)<1/10000)] with d hraw ⟨hd,_,_,hf,hs,_,_⟩ hg hdim
      ⟨_,hvol,_⟩ hlog
  let K := degree ε d
  let D := 12*K+2
  let S := (witness hε hu).size d
  let L := ⌈1280*Real.log (d:ℝ)⌉₊
  let f := retainedWith ε c (witness hε hu).size d
  let H := source ε c (witness hε hu).size d
  let μ := gaussianSample d (m d)
  let x := (d:ℝ)^(1/40:ℝ)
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
      (hpaid : 4*t+a/2 ≤ -(61/440:ℝ)) :
      G*((N:ℝ)+2*u+4)^4*Real.sqrt (C*(d:ℝ)^a) ≤ (G*10^4*Real.sqrt C)*(d:ℝ)^(-(61/440:ℝ)) := by
    rw [hpow a C hC]
    calc _ ≤ G*(10*(d:ℝ)^t)^4*(Real.sqrt C*(d:ℝ)^(a/2)) := by gcongr
         _ = (G*10^4*Real.sqrt C)*(d:ℝ)^(4*t+a/2) := by
           rw [mul_pow,←Real.rpow_mul_natCast hd0.le,Real.rpow_add hd0]
           push_cast;rw [mul_comm t 4];ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 hpaid) (by positivity)
  have he (j : ℕ) (hj : j≤ L+2) :
      (∫v : Fin (m d) → Fin d → ℝ, ‖rscLeadSequence H v (j+1)‖^2 ∂μ) ≤ B*(d:ℝ)^(-(61/440:ℝ)) := by
    let E₀ := (G*10^4*Real.sqrt C₀)*(d:ℝ)^(-(61/440:ℝ))
    let E₁ := (G*10^4*Real.sqrt C₁)*(d:ℝ)^(-(61/440:ℝ))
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
    have hl := (two_column_energy_of_absolute (j:=j) hd hdim.2.1 hg₁ (X.filter p)
      (fun τ hτ => hproper τ (h₀ τ hτ).1) hVlow (hraw u hu hD).1).trans
      (hscale hC₀ (by change (V₀:ℝ)+2*j+4 ≤ 10*x;linarith only [hV₀,hjR,hx])
        (by norm_num : 4*(1/40:ℝ)+(-(21/44:ℝ))/2 ≤ -(61/440:ℝ)))
    have hh := (two_column_energy_of_absolute (j:=j) hd hdim.2.1 hg₁ (X.filter (fun τ => ¬p τ))
      (fun τ hτ => hproper τ (h₁ τ hτ).1) hVhi (hraw u hu hD).2).trans
      (hscale hC₁ (by change (V₁:ℝ)+2*j+4 ≤ 10*y;linarith only [hV₁,hjR,hx,hy])
        (by norm_num : 4*(1/22:ℝ)+(-(4:ℝ))/2 ≤ -(61/440:ℝ)))
    exact filtered_stems_sum_sq X p hl hh
  exact he

end EllipsoidFitting.Roadmap.VerticalPolynomial
