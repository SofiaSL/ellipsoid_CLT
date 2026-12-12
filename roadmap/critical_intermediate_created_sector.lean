import proof.polynomial.vertical.created.witness
import roadmap.critical_filtered_eighth_words
import roadmap.critical_window_tasks

/-! The signed created field is small on the calibrated horizontal words
whose arity and individual tree costs are at most d^(1/250). The activation
coefficients and the full logarithmic vertical stem horizon are retained. The large-word field
and restored-column remainder enter a single coupled test. -/

open Filter Topology MeasureTheory Matrix Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  RemainingScaffold Quantitative.polynomialWitness VerticalTailVariance
open private orderedMass_filter_le from roadmap.critical_filtered_eighth_words

/-- Restrict the source to words of bounded arity all of whose input trees meet
the same cutoff. Subtracting this source from `source ε c S d` leaves exactly
the words exceeding at least one cutoff. -/
noncomputable def lowCostCreatedSource (ε : ℝ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) (d : ℕ) :
    FramedCombination :=
  let J := ⌊(d:ℝ)^(1/250:ℝ)⌋₊
  properHorizontalPolynomial (activationCoefficients (degree ε d)) (min (12*degree ε d+2) J)
    ((retainedWith ε c S d).filter (fun t => t.cost ≤ J))

/-- The actual low-cost part of the signed created field has operator radius
d^(-3/40) on either calibrated sample, through the full vertical horizon. -/
theorem calibrated_low_cost_created_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (signedCreatedField (lowCostCreatedSource ε c (witness hε hu).size d) v
        ⌈1280*Real.log (d:ℝ)⌉₊) ((d:ℝ)^(-(3/40:ℝ)))) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  let C : ℝ := 2^4*10^4*2^4*5^4*2
  have hC := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/75)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hC)
  have diverge {u : ℝ} (hu : 0 < u) :=
    (tendsto_rpow_atTop hu).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have logBound := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).const_mul_left 1280).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ProfileEscape.calibrated_profile_inputs hε hu fam,ha.aspect_range,feedback_dimensions ha,
    (diverge (by norm_num : (0:ℝ)<1/3000)).eventually_ge_atTop 5,
    (diverge (by norm_num : (0:ℝ)<1/420)).eventually_ge_atTop ((2:ℝ)^10000),
    logBound.bound (by norm_num : (0:ℝ)<1/2)] with
    d hdata hg hdim hlarge hbase hlog
  let x := (d:ℝ)^(1/3000:ℝ)
  let J := ⌊(d:ℝ)^(1/250:ℝ)⌋₊
  let D := min (12*degree ε d+2) J
  let L := ⌈1280*Real.log (d:ℝ)⌉₊
  let N := 2*(D*J+L)+1
  let H := lowCostCreatedSource ε c (witness hε hu).size d
  let X := fun v : Fin (m d) → Fin d → ℝ => signedCreatedField H v L
  let f := retainedWith ε c (witness hε hu).size d
  let g := f.filter (fun t => t.cost ≤ J)
  let γ := aspect d (m d)
  let r := (d:ℝ)^(-(3/40:ℝ))
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hdata.1
  have hγ : 0 ≤ γ := by unfold γ aspect; positivity
  have hsup (t) (ht : t ∈ g.support) : t ∈ f.support ∧ t.cost ≤ J := Finset.mem_filter.mp ht
  have hx : 5 ≤ x := hlarge
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have px (n : ℕ) : x^n = (d:ℝ)^((1/3000:ℝ)*n) := (Real.rpow_mul_natCast hd0.le ..).symm
  have px12 : x^12 = (d:ℝ)^(1/250:ℝ) := by rw [px]; norm_num
  have px3 : x^3 = (d:ℝ)^(1/1000:ℝ) := by rw [px]; norm_num
  have hJ : (J:ℝ) ≤ x^12 := px12 ▸ Nat.floor_le (Real.rpow_nonneg hd0.le _)
  have hD : (D:ℝ) ≤ x^12 := (Nat.cast_le.mpr (min_le_right ..)).trans hJ
  have hL : (L:ℝ) ≤ x^3 := by
    change ‖1280*Real.log (d:ℝ)‖ ≤ 1/2*‖(d:ℝ)^(1/1000:ℝ)‖ at hlog
    rw [Real.norm_of_nonneg (by positivity [Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hdata.1)]),
      Real.norm_of_nonneg (by positivity),←px3] at hlog
    have hceil := Nat.ceil_lt_add_one (by positivity [Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hdata.1)] :
      0 ≤ 1280*Real.log (d:ℝ))
    have hthree := (show x ≤ x^3 by simpa only [pow_one] using pow_le_pow_right₀ hx1 (by decide : 1 ≤ 3))
    dsimp only [L]
    linarith only [hceil,hlog,hthree,hx]
  have hvol : (N:ℝ) ≤ (d:ℝ)^(1/100:ℝ) := by
    have hmul := mul_le_mul hD hJ (Nat.cast_nonneg _) (pow_nonneg hx0.le _)
    rw [←pow_add,show 12+12=24 by decide] at hmul
    have h3 := pow_le_pow_right₀ hx1 (by decide : 3≤24)
    have h6 : 5 ≤ x^6 := hx.trans (by simpa using pow_le_pow_right₀ hx1 (by decide : 1≤6))
    calc (N:ℝ) ≤ 5*x^24 := by dsimp [N]; push_cast; linarith only [hmul,hL,h3,one_le_pow₀ hx1 (n:=24)]
         _ ≤ x^6*x^24 := mul_le_mul_of_nonneg_right h6 (pow_nonneg hx0.le _)
         _ = _ := by rw [←pow_add,px];norm_num
  have hNd : 2*N ≤ d := by
    have h₂ : 2 ≤ x^2970 := (show 2 ≤ x by linarith).trans (by simpa using pow_le_pow_right₀ hx1 (by decide : 1≤2970))
    have h30 : x^30 = (d:ℝ)^(1/100:ℝ) := by rw [px];norm_num
    have hd' : 2*(N:ℝ) ≤ d := calc
      _ ≤ x^2970*x^30 := mul_le_mul h₂ (hvol.trans_eq h30.symm) (Nat.cast_nonneg _) (pow_nonneg hx0.le _)
      _ = _ := by rw [←pow_add,px];norm_num
    exact_mod_cast hd'
  have hmass := signedCreated_fourth (D:=D) (L:=L) hdata.1 hγ (hg.2.trans (by norm_num))
    (by unfold γ aspect; exact le_of_eq (by ring)) g (fun t ht => hdata.2.2.2.1 t (hsup t ht).1)
    (fun t ht => (hsup t ht).2) ((orderedMass_filter_le γ hγ f _).trans hdata.2.2.2.2.2.1)
    (activationCoefficients (degree ε d)) (by norm_num : (0:ℝ)≤5) (activationCoefficients_abs_le _)
    (le_refl N) hdata.2.1 hdim.2.1 (hNd.trans hdata.2.2.1) hNd hvol hbase
  have hi : Integrable (fun v => ‖X v‖^4) (gaussianSample d (m d)) :=
    integrable_polynomial_matrix_norm_pow _ (fun i j =>
      ⟨_,fun _ => rfl⟩) 4
  have hr : 0 < r := Real.rpow_pos_of_pos hd0 _
  apply ((hi.div_const (r^4)).measure_le_integral (.of_forall fun _ => by positivity)
    (s:={v | ¬QFBound (X v) r}) (fun v hv => (one_le_div (pow_pos hr 4)).mpr
      (pow_le_pow_left₀ hr.le (le_of_lt (lt_of_not_ge fun hn => hv
        (RadialCoefficientTransfer.qfBound_of_symmetric_operatorNorm (signedCreated_symm H v L) hn))) 4))).trans
  rw [integral_div]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right hmass (pow_pos hr 4).le).trans
  have hD1 := add_le_add hD (one_le_pow₀ hx1 (n:=12))
  have hL1 := add_le_add hL (one_le_pow₀ hx1 (n:=3))
  have hD' : (D:ℝ)+1 ≤ 2*x^12 := by linarith only [hD1]
  have hL' : (L:ℝ)+1 ≤ 2*x^3 := by linarith only [hL1]
  have h1000 : (d:ℝ)^(-(1/3:ℝ)) = (x^1000)⁻¹ := by rw [Real.rpow_neg hd0.le,px];norm_num
  have h225 : r = (x^225)⁻¹ := by dsimp only [r];rw [Real.rpow_neg hd0.le,px];norm_num
  have h40 : (d:ℝ)^(-(1/75:ℝ)) = (x^40)⁻¹ := by rw [Real.rpow_neg hd0.le,px];norm_num
  calc
    _ ≤ (2*x^3)^4*(((2*x^12)*5)^4*(2^4*((5:ℝ)^4*2*(d:ℝ)^(-(1/3:ℝ)))))/r^4 := by gcongr
    _ = C*(d:ℝ)^(-(1/75:ℝ)) := by
      rw [h1000,h225,h40]
      dsimp only [C]
      field_simp
      ring

/-- A same-sample bound for the large-word field together with the full
restored-column constraint. The retained source in the constraint is unrestricted. -/
def RestoredLargeCreationTask (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ r : ℕ → ℝ, r =o[atTop] inverseDegreeCube (degree ε) ∧
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let H := source ε c S d
      let Hlow := lowCostCreatedSource ε c S d
      let L := ⌈1280*Real.log (d:ℝ)⌉₊
      QFBound (verticalTraceFreePart ((1-γ)⁻¹ • (signedCreatedField H v L - signedCreatedField Hlow v L)) +
        RestoredColumn.constraintRemainder v γ H ((d:ℝ)^(1/2+ε/16))) (r d))

/-- Once the centered collision is controlled, the large-word part of the
created field can be tested jointly with the restored constraint. The low-word
part fits inside the inverse cubic degree on the intermediate schedule. -/
theorem vertical_of_centered_and_large_creation {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c)
    (center : ∃ r : ℕ → ℝ, r =o[atTop] inverseDegreeCube (degree ε) ∧
      GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
        QFBound (centeredCollisionResidual v (aspect d (m d)) (source ε c (witness hε hu).size d)) (r d)))
    (large : RestoredLargeCreationTask ε m c (witness hε hu).size) :
    Nonempty (VerticalEstimate ε m c (witness hε hu).size) := by
  let P := witness hε hu
  obtain ⟨r₁,hr₁,hcenter⟩ := center
  obtain ⟨r₂,hr₂,hlarge⟩ := large
  have ⟨ha,hc,hv⟩ : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧
      (∀ᶠ d : ℕ in atTop, c d 1 = 0) ∧
      (∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c P.size d) ≤ 1) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨P.endpointPrimalAdmissible,P.eventually_primal_coefficients.mono (fun _ h => h.1),
        P.eventually_primal_variance.mono (fun _ h => h.2)⟩
    · exact ⟨P.endpointDualAdmissible,P.eventually_dual_coefficients.mono (fun _ h => h.1),
        P.eventually_dual_variance.mono (fun _ h => h.2)⟩
  have hpow := neg_power_small hε hu (b:=3/40) (by unfold exponent at hκ;linarith)
  apply vertical_near_optimal_of_restored_collision hε hu m ha c hc P.size (witnessCutoff+1)
    (witness_size_le hε hu) hv (r:=fun d => (r₁ d + 8*(d:ℝ)^(-(3/40:ℝ))) + r₂ d)
    ((hr₁.add (hpow.const_mul_left 8)).add hr₂)
  apply ((hcenter.and (calibrated_low_cost_created_good hε hu fam)).and hlarge).mono
  filter_upwards [ha.aspect_range,eventually_gt_atTop (0:ℕ)] with d hg hd v h
  let γ := aspect d (m d)
  let L := ⌈1280*Real.log (d:ℝ)⌉₊
  let H := source ε c P.size d
  let Hlow := lowCostCreatedSource ε c P.size d
  let A := signedCreatedField H v L
  let B := signedCreatedField Hlow v L
  let U := (d:ℝ)^(1/2+ε/16)
  let b := (d:ℝ)^(-(3/40:ℝ))
  obtain ⟨⟨h₁,hb⟩,h₂⟩ := h
  have hfac : |(1-γ)⁻¹| ≤ 4 := by
    have hp : 0 < 1-γ := by dsimp only [γ];linarith only [hg.2]
    rw [abs_of_pos (inv_pos.mpr hp),←one_div,div_le_iff₀ hp]
    dsimp only [γ]
    linarith only [hg.2]
  have hlow : QFBound (verticalTraceFreePart ((1-γ)⁻¹ • B)) (8*b) := by
    apply (verticalTraceFreePart_qf hd (hb.smul (1-γ)⁻¹)).mono
    have hh := mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg (Nat.cast_nonneg d) (-(3/40:ℝ)))
    dsimp only [b]
    linarith only [hh]
  change QFBound (verticalTraceFreePart ((1-γ)⁻¹ • (A-B)) + RestoredColumn.constraintRemainder v γ H U) (r₂ d) at h₂
  have he : restoredCollisionResidual v γ H U =
      (centeredCollisionResidual v γ H + verticalTraceFreePart ((1-γ)⁻¹ • B)) +
      (verticalTraceFreePart ((1-γ)⁻¹ • (A-B)) + RestoredColumn.constraintRemainder v γ H U) := by
    rw [restoredCollisionResidual_eq,smul_sub,verticalTraceFreePart_sub]
    change (_ + verticalTraceFreePart ((1-γ)⁻¹ • A)) + _ = _
    abel
  change QFBound (restoredCollisionResidual v γ H U) _
  rw [he]
  exact (h₁.add hlow).add h₂

end EllipsoidFitting.Roadmap.VerticalPolynomial
