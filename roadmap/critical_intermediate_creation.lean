import roadmap.critical_intermediate_low_creation_records
import roadmap.critical_intermediate_receiver

/-! The nonlinear activation coefficients have absolute mass at most four,
uniformly in the degree. Summing the four-copy bounds at their actual weights
therefore incurs only the logarithmic cost of summing the vertical depths. -/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  RemainingScaffold Quantitative.polynomialWitness VerticalTailVariance InitialRootedWick.SourcePins
  VerticalLongNormalOccupied HorizontalSpaceSupport FreshBoundaryCovariance
open private reciprocal_mode_budget from roadmap.critical_window_construction

/-- Uniform absolute mass of the nonlinear activation coefficients. -/
theorem activation_nonlinear_abs_sum (K : ℕ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (12*K+2+1) => 2 ≤ j.val),
      |activationCoefficients K j.val|) ≤ 4 := by
  let J := Finset.univ.filter (fun j : Fin (12*K+2+1) => 2 ≤ j.val)
  let x := fun j : Fin (12*K+2+1) => (j.val:ℝ) * |activationCoefficients K j.val|
  let y := fun j : Fin (12*K+2+1) => (j.val:ℝ)⁻¹
  have hx : ∑ j ∈ J, (x j)^2 ≤ 16 := by
    have h := activation_nonlinear_energy K (12*K+1)
    rw [show 2+(12*K+1) = 12*K+2+1 by omega] at h
    simpa only [J,x,mul_pow,sq_abs] using h
  have hy : ∑ j ∈ J, (y j)^2 ≤ 1 := by
    simpa only [J,y,inv_pow] using reciprocal_mode_budget (12*K+2)
  have hxy := (Finset.sum_mul_sq_le_sq_mul_sq J x y).trans
    (mul_le_mul hx hy (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
  have hterm (j) (hj : j∈J) : x j*y j=|activationCoefficients K j.val| := by
    have hj2 := (Finset.mem_filter.mp hj).2
    have hn : (j.val:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [x,y]
    field_simp
  rw [Finset.sum_congr rfl hterm] at hxy
  change (∑ j ∈ J, |activationCoefficients K j.val|) ≤ 4
  nlinarith only [hxy]

/-- The unrestricted signed field has fourth moment bounded at every depth
through the full logarithmic horizon on either calibrated family. -/
theorem calibrated_signed_created_fourth {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop,
      let L := ⌈1280*Real.log (d:ℝ)⌉₊
      (∫ v : Fin (m d) → Fin d → ℝ, ‖signedCreatedField (source ε c (witness hε hu).size d) v L‖^4
        ∂gaussianSample d (m d)) ≤ A*(L+1:ℝ)^4*(d:ℝ)^(-(7/22:ℝ)) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  let B := (5:ℝ)^4*(12*lowProfileConstant)
  have hB : 0 ≤ B := by dsimp only [B,lowProfileConstant];positivity
  refine ⟨4^4*2^4*(B+5^4*2),by positivity,?_⟩
  filter_upwards [ha.aspect_range,feedback_dimensions ha,ProfileEscape.calibrated_profile_inputs hε hu fam,
    calibrated_created_profile_dimensions hε hu hκ fam,eventually_ge_atTop (512:ℕ)] with
    d hg hdim hdata ⟨hNd,hvol,hlarge⟩ hd L
  let f := retainedWith ε c (witness hε hu).size d
  let D := 12*degree ε d+2
  let S := (witness hε hu).size d
  let N := 2*(D*S+L)+1
  let γ := aspect d (m d)
  have hγ : 0 ≤ γ := by unfold γ aspect;positivity
  have hγ1 : γ ≤ 1 := hg.2.trans (by norm_num)
  have hcal : (m d:ℝ)/(d:ℝ)^2 ≤ γ/2 := by unfold γ aspect;exact le_of_eq (by ring)
  have hm := hd.trans hdata.2.2.1
  have low (g : DerivationTree →₀ ℝ) (j U : ℕ) (hj : 0 < j) (hN : 2*(j*U)+1 ≤ N)
      (hp : ∀ t∈g.support, Cactus.Proper t) (hs : ∀ t∈g.support,t.cost ≤ U)
      (hv : orderedMass γ g ≤ 1) := lowFreshRaw_le_low_volume hd hm hdata.2.1 hdim.2.1 hγ hcal hp hs hv hj hN hvol
  obtain ⟨hp,hs,hv,_⟩ := hdata.2.2.2
  have hlow (j : ℕ) (hj : 2 ≤ j) (hjD : j ≤ D) (l : ℕ) (hl : l ≤ L) :
      lowFreshAt f j l d (m d) ≤ B*(d:ℝ)^(-(7/22:ℝ)) := by
    have hmul := Nat.mul_le_mul_right S hjD
    cases l with
    | zero => exact low f j S (by omega) (by dsimp only [N];omega) hp hs hv
    | succ n =>
      exact low _ 1 (j*S+n+1) (by decide) (by dsimp only [N];omega)
        (stemWordInput_proper f hj hp n) (stemWordInput_cost f j n S hs) (stemWordInput_mass_le hγ hγ1 f hv j n)
  have hh := signedCreated_fourth_low_of_abs_sum (D:=D) (S:=S) (L:=L) hdata.1 hγ hγ1 hcal f hp hs hv
    (activationCoefficients (degree ε d)) (activation_nonlinear_abs_sum _) (le_refl N) hdata.2.1
    hdim.2.1 (hNd.trans hdata.2.2.1) hNd hvol hlarge (by positivity) hlow
  apply hh.trans
  have he := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (d:ℝ) by exact_mod_cast hdata.1)
    (show -(2/3:ℝ) ≤ -(7/22:ℝ) by norm_num)
  calc _ ≤ (L+1:ℝ)^4*(4^4*(2^4*(B*(d:ℝ)^(-(7/22:ℝ))+5^4*(2*(d:ℝ)^(-(7/22:ℝ)))))) := by gcongr
       _ = _ := by ring

/-- The complete signed created field has operator radius d^(-3/40) with
probability tending to one. The source includes every calibrated arity and tree. -/
theorem calibrated_signed_created_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (signedCreatedField (source ε c (witness hε hu).size d) v
        ⌈1280*Real.log (d:ℝ)⌉₊) ((d:ℝ)^(-(3/40:ℝ)))) := by
  obtain ⟨A,hA,hm⟩ := calibrated_signed_created_fourth hε hu hκ fam
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/100)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul A
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [hm,horizon_fourth_rpow (by norm_num : (0:ℝ) < 1/1000),
    eventually_ge_atTop (1:ℕ)] with d hm hlog hd
  let H := source ε c (witness hε hu).size d
  let L := ⌈1280*Real.log (d:ℝ)⌉₊
  let X := fun v : Fin (m d) → Fin d → ℝ => signedCreatedField H v L
  let r := (d:ℝ)^(-(3/40:ℝ))
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hr : 0 < r := Real.rpow_pos_of_pos hd0 _
  have hi : Integrable (fun v => ‖X v‖^4) (gaussianSample d (m d)) :=
    integrable_polynomial_matrix_norm_pow _ (fun _ _ => ⟨_, fun _ => rfl⟩) 4
  apply ((hi.div_const (r^4)).measure_le_integral (.of_forall fun _ => by positivity)
    (s:={v | ¬QFBound (X v) r}) (fun v hv => (one_le_div (pow_pos hr 4)).mpr
      (pow_le_pow_left₀ hr.le (le_of_lt (lt_of_not_ge fun hn => hv
        (RadialCoefficientTransfer.qfBound_of_symmetric_operatorNorm (signedCreated_symm H v L) hn))) 4))).trans
  rw [integral_div]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right hm (pow_pos hr 4).le).trans
  have hL : (L+1:ℝ)^4 ≤ (d:ℝ)^(1/1000:ℝ) :=
    (pow_le_pow_left₀ (by positivity) (by linarith : (L+1:ℝ) ≤ L+2) 4).trans hlog
  calc
    _ ≤ A*(d:ℝ)^(1/1000:ℝ)*(d:ℝ)^(-(7/22:ℝ))/r^4 := by gcongr
    _ = A*(d:ℝ)^((1/1000:ℝ)-7/22+3/40*4) := by
      dsimp only [r]
      rw [←Real.rpow_mul_natCast hd0.le,div_eq_mul_inv,←Real.rpow_neg hd0.le]
      simp only [mul_assoc,←Real.rpow_add hd0]
      congr 2; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)) hA

/-- The dependent restored-column constraint tested at any deterministic radius
strictly below the inverse cubic degree. -/
def IntermediateRestoredConstraint (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ r : ℕ → ℝ, r =o[atTop] inverseDegreeCube (degree ε) ∧
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (RestoredColumn.constraintRemainder v (aspect d (m d)) (source ε c S d)
        ((d:ℝ)^(1/2+ε/16))) (r d))

/-- The centered collision and the entire signed creation channel fit in the
vertical error budget. The only additional input is the restored constraint. -/
theorem vertical_of_intermediate_restored_constraint {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hrestore : IntermediateRestoredConstraint ε m c (witness hε hu).size) :
    Nonempty (VerticalEstimate ε m c (witness hε hu).size) := by
  let P := witness hε hu
  obtain ⟨r,hr,hcenter⟩ := intermediate_centered_collision_good hε hu hκ fam
  obtain ⟨s,hs,hrest⟩ := hrestore
  have ⟨ha,hc,hv⟩ : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧
      (∀ᶠ d : ℕ in atTop, c d 1 = 0) ∧
      (∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c P.size d) ≤ 1) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨P.endpointPrimalAdmissible,P.eventually_primal_coefficients.mono (fun _ h => h.1),
        P.eventually_primal_variance.mono (fun _ h => h.2)⟩
    · exact ⟨P.endpointDualAdmissible,P.eventually_dual_coefficients.mono (fun _ h => h.1),
        P.eventually_dual_variance.mono (fun _ h => h.2)⟩
  have hpow := (neg_power_small hε hu (b:=3/40) (by unfold exponent at hκ;linarith)).const_mul_left 8
  apply vertical_near_optimal_of_restored_collision hε hu m ha c hc P.size (witnessCutoff+1)
    (witness_size_le hε hu) hv (r:=fun d => (r d+8*(d:ℝ)^(-(3/40:ℝ)))+s d) ((hr.add hpow).add hs)
  apply ((hcenter.and (calibrated_signed_created_good hε hu hκ fam)).and hrest).mono
  filter_upwards [ha.aspect_range,eventually_gt_atTop (0:ℕ)] with d hg hd v h
  obtain ⟨⟨hc,hf⟩,hr⟩ := h
  rw [restoredCollisionResidual_eq]
  apply (hc.add _).add hr
  apply (verticalTraceFreePart_qf hd (hf.smul (1-aspect d (m d))⁻¹)).mono
  have hp : 0 < 1-aspect d (m d) := by linarith only [hg.2]
  have hfac : |(1-aspect d (m d))⁻¹| ≤ 4 := by
    rw [abs_of_pos (inv_pos.mpr hp),←one_div,div_le_iff₀ hp]
    linarith only [hg.2]
  have h := mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg (Nat.cast_nonneg d) (-(3/40:ℝ)))
  linarith only [h]

end EllipsoidFitting.Roadmap.VerticalPolynomial
