import roadmap.critical_intermediate_small_forcing
import roadmap.critical_intermediate_single_response

/-! # The finite-label, occupied-normal and double-collision responses

On the calibrated samples their full propagated Frobenius norms are
O(d^(-3/40)). Propagation through the logarithmic cap costs four powers
of its length in squared norm. This estimate also controls the difference
between the diagonal trial remainder and the shared-coordinate remainder. -/

open Filter Topology Matrix MeasureTheory Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness VerticalLongFiniteCoefficients VerticalLongNormalOccupied
  RemainingScaffold.VerticalLong RemainingScaffold.VerticalLong.DoubleHit CompressedLiftGram

open private near_trial_gates from roadmap.critical_window_construction

private theorem long_cap_cost :
    ∀ᶠ d : ℕ in atTop,
      (⌈1280*Real.log (d:ℝ)⌉₊+1 : ℝ)^4 ≤ 1282^4*(d:ℝ)^(1/60:ℝ) := by
  have little := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/240)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [little.bound zero_lt_one,eventually_ge_atTop (1:ℕ)] with d h hd
  let x := (d:ℝ)^(1/240:ℝ)
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hx : 1 ≤ x := Real.one_le_rpow h1 (by norm_num)
  have hlog := Real.log_nonneg h1
  change ‖Real.log (d:ℝ)‖ ≤ 1*‖x‖ at h
  rw [Real.norm_of_nonneg hlog,Real.norm_of_nonneg (zero_le_one.trans hx),one_mul] at h
  have hT := Nat.ceil_lt_add_one (show 0 ≤ 1280*Real.log (d:ℝ) by positivity)
  have hN : (⌈1280*Real.log (d:ℝ)⌉₊+1 : ℝ) ≤ 1282*x := by linarith
  apply (pow_le_pow_left₀ (by positivity) hN 4).trans_eq
  rw [mul_pow,show x^4 = (d:ℝ)^(1/60:ℝ) by
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg d)];norm_num]

/-- A common squared Frobenius bound for the three full responses on the
same sample, including their initial terms and every depth at the cap. -/
theorem intermediate_propagated_energies {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let N := ⌈1280*Real.log (d:ℝ)⌉₊
      let H := source ε c (witness hε hu).size d
      let γ := aspect d (m d)
      let q := (2*primitiveFrobConstant*1282^2*(d:ℝ)^(-(3/40:ℝ)))^2
      let F := finiteCoefficientRawResponse H v γ N
      let U := normalOccupiedRawResponse H v γ N
      let Z := doubleCounterterm H v γ N
      frobInner F F ≤ q ∧ frobInner U U ≤ q ∧ frobInner Z Z ≤ q) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  apply ((intermediate_small_input_at_cap_good hε hu hκ fam).and (near_trial_gates ha)).mono
  filter_upwards [long_cap_cost,ha.aspect_range,ProfileEscape.calibrated_profile_inputs hε hu fam]
    with d hcap hg ⟨hd,_,_,hproper,_,_,_⟩ v h
  let T := ⌈1280*Real.log (d:ℝ)⌉₊
  let H := source ε c (witness hε hu).size d
  let γ := aspect d (m d)
  let F := fun (j : Fin (T+1)) => finiteCoefficientComponent H v γ T j
  let U := fun (j : Fin (T+1)) => normalComponent H v T j
  let Z := fun (j : Fin (T+1)) => centeredComponent H v T j
  let q := (d:ℝ)^(-(1/6:ℝ))
  let P := primitiveFrobConstant
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have htotal : (∑ j, (frobInner (F j) (F j)+(U j ⬝ᵥ U j)+frobInner (Z j) (Z j))) ≤ q := h.1
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at htotal
  have f0 := Finset.sum_nonneg (s:=Finset.univ) (fun (j : Fin (T+1)) _ => frobInner_self_nonneg (F j))
  have u0 := Finset.sum_nonneg (s:=Finset.univ) (fun (j : Fin (T+1)) _ => vector_energy_nonneg (U j))
  have z0 := Finset.sum_nonneg (s:=Finset.univ) (fun (j : Fin (T+1)) _ => frobInner_self_nonneg (Z j))
  have cap (a E : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 4*P^2) (hE : E ≤ q) (hE0 : 0 ≤ E) :
      a*(T+1:ℝ)^4*E ≤ (2*P*1282^2*(d:ℝ)^(-(3/40:ℝ)))^2 := by
    calc _ ≤ (4*P^2)*(1282^4*(d:ℝ)^(1/60:ℝ))*q := by gcongr
         _ = _ := by
           rw [mul_pow,←Real.rpow_mul_natCast hd0.le,show -(3/40:ℝ)*((2:ℕ):ℝ) = -(3/20:ℝ) by norm_num,
             show (d:ℝ)^(-(3/20:ℝ)) = (d:ℝ)^(1/60:ℝ)*q by
               rw [←Real.rpow_add hd0];norm_num]
           ring
  have hf := finiteCoefficientRawResponse_frob_le_component_sum H
    (properHorizontalPolynomial_mem_horizontalSpace _ _ _ hproper) v hg.1 hg.2 h.2.1 T
  have hu' := normalOccupiedRawResponse_frob_le_component_sum H v hg.1 hg.2 h.2.1 T
  have hz := doubleCounterterm_frob_le_components H v hg.1 hg.2 h.2.1 T
  have hp : P^2 ≤ 4*P^2 := by nlinarith only [sq_nonneg P]
  exact ⟨hf.trans (cap _ _ (sq_nonneg _) hp (by linarith only [htotal,u0,z0]) f0),
    hu'.trans (cap _ _ (by positivity) le_rfl (by linarith only [htotal,f0,z0]) u0),
    hz.trans (cap _ _ (sq_nonneg _) hp (by linarith only [htotal,f0,u0]) z0)⟩

/-- After trace subtraction the signed normal-minus-double response is exactly
the difference between the two-step trial and the shared-coordinate remainder. -/
theorem intermediate_trial_sub_shared {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := source ε c (witness hε hu).size d
      let γ := aspect d (m d)
      QFBound (verticalDiagonalTrialRemainder v γ H - verticalSharedRemainder v γ H)
        ((8*primitiveFrobConstant*1282^2)*(d:ℝ)^(-(3/40:ℝ)))) := by
  apply (intermediate_propagated_energies hε hu hκ fam).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v h
  let H := source ε c (witness hε hu).size d
  let γ := aspect d (m d)
  let T := ⌈1280*Real.log (d:ℝ)⌉₊
  have hr : 0 ≤ 2*primitiveFrobConstant*1282^2*(d:ℝ)^(-(3/40:ℝ)) := by
    unfold primitiveFrobConstant; positivity
  have hU := QFBound_of_frobInner_self_le (normalOccupiedRawResponse_isSymm H v γ T) hr h.2.1
  have hZ := QFBound_of_frobInner_self_le (doubleCounterterm_isSymm H v γ T) hr h.2.2
  change QFBound (verticalDiagonalTrialRemainder v γ H - verticalSharedRemainder v γ H) _
  rw [trial_sub_shared_eq]
  exact (verticalTraceFreePart_qf hd (hU.sub hZ)).mono (by ring_nf; exact le_rfl)

/-- High-probability operator control of the difference between the actual
trace-free vertical remainder and its kernel remainder. All terms use the
original Gaussian sample. -/
theorem intermediate_vertical_sub_kernel {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := source ε c (witness hε hu).size d
      let γ := aspect d (m d)
      QFBound (verticalTraceFreeRemainder v γ H - verticalKernelRemainder v γ H)
        (seedRate ε d + (8*primitiveFrobConstant*1282^2)*(d:ℝ)^(-(3/40:ℝ)) +
          6*(d:ℝ)^(-(3/8:ℝ)))) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hi := calibrated_native_inputs hε hu fam
  have htrial := projected_trial_near_optimal hε hu m ha c (hi.mono fun _ h => h.2.1)
    (witness hε hu).size (witnessCutoff+1) (witness_size_le hε hu) (hi.mono fun _ h => h.2.2.1)
  apply ((htrial.and (intermediate_trial_sub_shared hε hu hκ fam)).and
    (calibrated_shared_sub_kernel_good hε hu hκ fam)).mono
  exact Eventually.of_forall fun d v h => by
    let H := source ε c (witness hε hu).size d
    let γ := aspect d (m d)
    have he : verticalTraceFreeRemainder v γ H - verticalDiagonalTrialRemainder v γ H =
        projectedTrialResidual v γ H := by
      change verticalTraceFreePart (_-_) - verticalTraceFreePart (_-_) = verticalTraceFreePart (_-_)
      rw [←verticalTraceFreePart_sub]
      congr 1
      abel
    have hA : QFBound (projectedTrialResidual v γ H) (seedRate ε d) := h.1.1
    rw [←he] at hA
    simpa only [γ,H,sub_add_sub_cancel] using (hA.add h.1.2).add h.2

/-- At the intermediate degree it suffices to estimate the signed derivative,
root, projected creation and diagonal terms in the kernel remainder. -/
def IntermediateKernelTask (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ r : ℕ → ℝ, r =o[atTop] inverseDegreeCube (degree ε) ∧
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (verticalKernelRemainder v (aspect d (m d)) (source ε c S d)) (r d))

theorem vertical_of_intermediate_kernel {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c)
    (kernel : IntermediateKernelTask ε m c (witness hε hu).size) :
    Nonempty (VerticalEstimate ε m c (witness hε hu).size) := by
  obtain ⟨r,hr,hK⟩ := kernel
  have hbudget : 1/2-ε < 3/40 := by unfold exponent at hκ; linarith
  have hp := (neg_power_small hε hu hbudget).const_mul_left (8*primitiveFrobConstant*1282^2)
  have hq := (neg_power_small hε hu (show 1/2-ε < 3/8 by linarith)).const_mul_left 6
  refine ⟨⟨_,(((seedRate_small hε hu).add hp).add hq).add hr,?_⟩⟩
  apply ((intermediate_vertical_sub_kernel hε hu hκ fam).and hK).mono
  exact Eventually.of_forall fun d v h => by simpa only [sub_add_cancel] using h.1.add h.2

end EllipsoidFitting.Roadmap.VerticalPolynomial
