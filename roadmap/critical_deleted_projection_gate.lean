import roadmap.critical_vertical_frozen_row

/-!
# Simultaneous trace bounds after deleting a Gaussian row

On the full Gram, covariance and Wishart events, every one-row deletion has an
invertible Gram matrix and projected-identity trace at most 4096. Removing a
single rank-one term from the full Wishart approximation gives a candidate in
each deleted span. For the calibrated nonlinear source, the sum of squared
interactions between the projector and source changes is at most `d⁻ᵃ` with
probability tending to one for every `a < 1`.
-/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof RemainingScaffold
  GramRankOne CompressedLiftGram WishartProjection ProperRecursion Quantitative.polynomialWitness RemainingScaffold.FreshQuadraticGate
open private deleted_gram_unit from roadmap.critical_vertical_tasks
open private frob_rankOne_self from graph.wishart.projection
open private near_trial_gates from roadmap.critical_window_construction

variable {d m : ℕ}

/-- All deleted receivers satisfy the hypotheses of the frozen and mixed row
moment estimates on the same sample event. -/
def DeletedProjectionGates {d : ℕ} : {n : ℕ} → (Fin n → Fin d → ℝ) → Prop
  | 0, _ => True
  | _ + 1, v => ∀ r, IsUnit (gramMatrix (deleteRow r v)).det ∧
      (projPerp (deleteRow r v) (1 : Mat d)).trace ≤ 4096

/-- Deletion costs at most the energy of one rank-one term in the least
squares comparison, uniformly in the row removed. -/
theorem deleted_projection_gates_of_wishart (hd : 2 ≤ d) (hm : m+1 ≤ d^2)
    (hcal : (d:ℝ)^2/8 ≤ ((m+1:ℕ):ℝ)) (v : Fin (m+1) → Fin d → ℝ)
    (hG : IsUnit (gramMatrix v).det) (hJ : ‖H2Covariance.h2Gram v‖ ≤ 2)
    (hW : wishartStatistic v ≤ 1024) : DeletedProjectionGates v := by
  simp only [DeletedProjectionGates]
  intro r
  let w := deleteRow r v
  let a : ℝ := (d:ℝ)/((m+1:ℕ):ℝ)
  let A := vecMulVec (v r) (v r)
  let Z := (1 : Mat d) - a • liftMap w 1
  have hw := deleted_gram_unit r v hG
  refine ⟨hw, ?_⟩
  have hsplit : liftMap v 1 = A + liftMap w 1 := by
    simp only [liftMap_apply, Pi.one_apply, one_smul]
    exact Fin.sum_univ_succAbove _ r
  have hZ : Z = wishartError v + a • A := by
    simp only [Z, wishartError, hsplit, smul_add, a]
    abel
  have hp : projPerp w Z = projPerp w (1:Mat d) := by
    rw [show Z = _ from rfl, map_sub, map_smul, projPerp_apply w (liftMap w 1),
      projS_liftMap w hw, sub_self, smul_zero, sub_zero]
  have hbest := frobInner_pythagoras w hw Z
  rw [hp, t11_frob_projPerp_one w hw] at hbest
  have henergy := t3_frob_add_le_two (wishartError v) (a • A)
  rw [←hZ, wishartError_frob_eq (by omega), frobInner_smul_left,
    frobInner_comm A (a • A), frobInner_smul_left, frob_rankOne_self] at henergy
  have hnorm : (v r ⬝ᵥ v r)^2 ≤ 4*(d:ℝ)^2 := by
    have h := sampleNormVector_energy_le_four_dimension_sq_of_h2 hd hm v hJ
    have hr := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i => (sampleNormVector v i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
    have he : sampleNormVector v r = v r ⬝ᵥ v r := by
      rw [sampleNormVector_eq_constraint_one, constraintMap_apply, one_mulVec]
    rw [←he]
    exact hr.trans (by simpa only [pow_two, dotProduct] using h)
  have hn : (0:ℝ) < ((m+1:ℕ):ℝ) := by positivity
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have had : a*(d:ℝ) ≤ 8 := by
    change (d:ℝ)/((m+1:ℕ):ℝ)*d ≤ 8
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    nlinarith only [hcal]
  have hs := pow_le_pow_left₀ (mul_nonneg ha hd0.le) had 2
  have hrank := mul_le_mul_of_nonneg_left hnorm (sq_nonneg a)
  change (projPerp w (1:Mat d)).trace ≤ 4096
  nlinarith only [hbest, frobInner_self_nonneg (projS w Z), henergy, hW, hs, hrank]

private theorem wishart_1024_tail (hd : 0 < d) (hcal : (d:ℝ)^2/8 ≤ m) :
    gaussianSample d m {v | 1024 < wishartStatistic v} ≤ ENNReal.ofReal (1/(d:ℝ)^2) := by
  let b := ((d:ℝ)^2+d)/(m:ℝ)
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hm0 : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hcal
  have hm : m ≠ 0 := by exact_mod_cast hm0.ne'
  have hmean : b ≤ 16 := by
    dsimp only [b]
    rw [←integral_wishartStatistic hd.ne' hm]
    exact integral_wishartStatistic_le_sixteen hd hcal
  have hp : IsPolyFn (fun v : Fin m → Fin d → ℝ => (wishartStatistic v-b)^2) := by
    simpa only [sub_eq_add_neg] using (wishartStatistic_isPolyFn.add (IsPolyFn.const (-b))).pow 2
  have h := (hp.integrable.div_const ((1008:ℝ)^2)).measure_le_integral
    (s:={v | 1024 < wishartStatistic v}) (.of_forall fun v => div_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun v hv => by
      change 1024 < wishartStatistic v at hv
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 1008^2)).mpr
      simpa only [one_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1008)
        (by linarith only [hv,hmean] : 1008 ≤ wishartStatistic v-b) 2)
  apply h.trans
  rw [integral_div]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right (integral_wishartStatistic_centered_sq_le hd hcal) (sq_nonneg _)).trans
  field_simp [hd0.ne']
  norm_num

/-- For any admissible aspect family, the full Gram window and every deleted
trace and invertibility gate hold jointly with probability tending to one. -/
theorem simultaneous_deleted_projection_gates {n : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 n (fun d => aspect d (n d))) :
    GaussianSampleGood (fun d (v : Fin (n d) → Fin d → ℝ) =>
      feedbackWindow (aspect d (n d)) v ∧ DeletedProjectionGates v) := by
  have hW : GaussianSampleGood (fun d (v : Fin (n d) → Fin d → ℝ) => wishartStatistic v ≤ 1024) := by
    apply feedback_good_of_rate (feedback_rate_square 1)
    filter_upwards [eventually_ge_atTop (1:ℕ), feedback_dimensions ha] with d hd hm
    simpa only [one_mul,not_le] using wishart_1024_tail hd hm.1
  apply ((near_trial_gates ha).and hW).mono
  filter_upwards [eventually_ge_atTop (2:ℕ), feedback_dimensions ha, ha.aspect_range] with d hd hm hg v h
  refine ⟨h.1.1, ?_⟩
  have hfull := (gramMatrix_inverse_of_offdiag_window v hg.1 hg.2 h.1.1).1
  have hJ := h.1.2.1
  have hW' := h.2
  generalize hn : n d = N at v hm hfull hJ hW' ⊢
  cases N with
  | zero => simp [DeletedProjectionGates]
  | succ k => exact deleted_projection_gates_of_wishart hd hm.2.1 hm.1 v hfull hJ hW'

open private delta_poly from roadmap.critical_mixed_leaf_covariance

/-- Squared interaction of the changes in projector and source, evaluated at
the original Gaussian sample. -/
noncomputable def mixedRowEnergy (r : Fin (m+1)) (H : FramedCombination)
    (v : Fin (m+1) → Fin d → ℝ) : ℝ :=
  let w := deleteRow r v
  let X := evaluateFramed v H - evaluateFramed w H
  (frobInner (projPerp v 1) X - frobInner (projPerp w 1) X)^2

private noncomputable def mixedRowMajorant (r : Fin (m+1)) (H : FramedCombination)
    (v : Fin (m+1) → Fin d → ℝ) : ℝ :=
  let w := deleteRow r v
  let Y := projPerp w (1:Mat d)
  let X := evaluateFramed v H - evaluateFramed w H
  if IsUnit (gramMatrix w).det ∧ Y.trace ≤ 4096 then
    100*(freshQuadratic (fun t => projPerp t (1:Mat d)) r v)^2*frobInner X X else 0

private theorem mixed_majorant_nonneg (r : Fin (m+1)) (H : FramedCombination)
    (v : Fin (m+1) → Fin d → ℝ) : 0 ≤ mixedRowMajorant r H v := by
  unfold mixedRowMajorant
  dsimp only
  split_ifs
  · exact mul_nonneg (by positivity) (frobInner_self_nonneg _)
  · exact le_rfl

private theorem mixed_majorant_integral (r : Fin (m+1)) (H : FramedCombination) :
    Integrable (mixedRowMajorant r H) (gaussianSample d (m+1)) ∧
    (∫ v, mixedRowMajorant r H v ∂gaussianSample d (m+1)) =
      ∫ w, mixedSourceCost r H w ∂gaussianSample d m := by
  let E := fun (v : Fin (m+1) → Fin d → ℝ) =>
    let X := evaluateFramed v H - evaluateFramed (deleteRow r v) H
    frobInner X X
  let Y := fun w : Fin m → Fin d → ℝ => projPerp w (1:Mat d)
  have hE : IsPolyFn E := by
    simp only [E, frobInner_eq_sum]
    refine IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => ?_
    have hx := delta_poly r (evaluateFramed_isPolyFn H i j) (evaluateFramed_isPolyFn H i j)
    exact hx.mul hx
  have hR : IsPolyFn (fun v : Fin (m+1) → Fin d → ℝ => v r ⬝ᵥ v r) :=
    IsPolyFn.sum _ fun a _ => (IsPolyFn.coord r a).mul (IsPolyFn.coord r a)
  have hY : Measurable Y := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
    ProjectedIdentityRotation.measurable_projectedIdentity_entry i j
  have hQ := measurable_freshQuadratic Y hY r
  have hdet : MeasurableSet {w : Fin m → Fin d → ℝ | IsUnit (gramMatrix w).det} := by
    simp only [isUnit_iff_ne_zero]
    exact (measurableSet_eq_fun (continuous_gramMatrix d m).matrix_det.measurable measurable_const).compl
  have hgate := (hdet.inter (measurableSet_le ProjectedIdentityRotation.measurable_projectedIdentity_trace
    (measurable_const (a:=(4096:ℝ))))).preimage (measurable_deleteRow r)
  have hmeas : Measurable (mixedRowMajorant r H) :=
    Measurable.ite hgate ((measurable_const.mul (hQ.pow_const 2)).mul hE.continuous.measurable) measurable_const
  let b : ℝ := 100*64^2
  have hi : Integrable (mixedRowMajorant r H) (gaussianSample d (m+1)) := by
    apply (((hR.pow 2).mul hE).integrable.const_mul b).mono' hmeas.aestronglyMeasurable
    filter_upwards with v
    rw [Real.norm_of_nonneg (mixed_majorant_nonneg ..)]
    let w := deleteRow r v
    have hEpos : 0 ≤ E v := frobInner_self_nonneg _
    change (if IsUnit (gramMatrix w).det ∧ (Y w).trace ≤ 4096 then
      100*(freshQuadratic Y r v)^2*E v else 0) ≤ b*((v r ⬝ᵥ v r)^2*E v)
    split_ifs with hg
    · have hy : QFBound (Y w) 64 := QFBound_of_frobInner_self_le
        (Matrix.isSymm_one.sub (projS_isSymm ..)) (by norm_num)
        (by rw [t11_frob_projPerp_one w hg.1]; exact hg.2.trans (by norm_num))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hy.2 (v r)) 2
      rw [sq_abs] at hsq
      calc
        _ ≤ 100*(64*(v r ⬝ᵥ v r))^2*E v := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (by norm_num)) hEpos
        _ = _ := by dsimp [b]; ring
    · exact mul_nonneg (by norm_num [b]) (mul_nonneg (sq_nonneg _) hEpos)
  refine ⟨hi, ?_⟩
  let mp := RemainingScaffold.ProductVariance.insertNth_measurePreserving (μ:=gaussianPoint d) r
  change MeasurePreserving _ ((gaussianPoint d).prod (gaussianSample d m)) (gaussianSample d (m+1)) at mp
  have hT := integral_map (μ:=(gaussianPoint d).prod (gaussianSample d m))
    mp.measurable.aemeasurable hmeas.aestronglyMeasurable
  rw [mp.map_eq] at hT
  have hprod := mp.integrable_comp_of_integrable hi
  change Integrable (fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) => mixedRowMajorant r H (r.insertNth p.1 p.2)) _ at hprod
  rw [hT, integral_prod_symm _ hprod]
  apply integral_congr_ae
  filter_upwards with w
  simp only [mixedRowMajorant, mixedSourceCost, deleteRow_insertNth, freshQuadratic_insertNth]
  split_ifs with hg
  · rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring
  · simp

/-- On the simultaneous event the literal summed mixed motion exceeds `t`
with probability at most a constant times the retained cost moment divided by
`d t`. There is no cutoff on the quadratic form of the restored row. -/
theorem summed_mixed_row_tail (hd : 0 < d) {γ t : ℝ} (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4)
    (ht : 0 < t) (hcal : ((m+1:ℕ):ℝ)/(d:ℝ)^2 = γ/2)
    (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1 = 0)
    (hV : leadingVariance γ (retained c L D S) ≤ 1) :
    let f := retained c L D S
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    gaussianSample d (m+1) {v | feedbackWindow γ v ∧ DeletedProjectionGates v ∧
      t < ∑ r, mixedRowEnergy r H v} ≤
      ENNReal.ofReal (259200*(18*4096:ℝ)^2*FiniteForcing.costMoment γ f/(d:ℝ)/t) := by
  intro f H
  let B := fun v : Fin (m+1) → Fin d → ℝ => ∑ r, mixedRowMajorant r H v
  have hi : Integrable B (gaussianSample d (m+1)) :=
    integrable_finsetSum _ fun r _ => (mixed_majorant_integral r H).1
  apply ((hi.div_const t).measure_le_integral (.of_forall fun v =>
    div_nonneg (Finset.sum_nonneg fun _ _ => mixed_majorant_nonneg ..) ht.le) ?_).trans
  · rw [integral_div, show (∫ v, B v ∂gaussianSample d (m+1)) = _ from
      integral_finsetSum _ fun (r : Fin (m+1)) _ => (mixed_majorant_integral r H).1]
    simp_rw [(mixed_majorant_integral _ H).2]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (summed_angular_mixed_cost hd (by linarith) hcal c L D S K hc hV) ht.le)
  · rintro v ⟨hg, hdel, ht'⟩
    apply (le_div_iff₀ ht).mpr
    rw [one_mul]
    apply ht'.le.trans
    apply Finset.sum_le_sum
    intro r _
    have hw := hdel r
    simpa only [mixedRowEnergy, mixedRowMajorant, freshQuadratic, hw, and_self, ite_true] using
      angular_motion_pairing_sq_le hl hu r v hg (evaluateFramed v H - evaluateFramed (deleteRow r v) H)

/-- The aggregate squared mixed motion, allowing an empty sample. -/
noncomputable def totalMixedRowEnergy {d : ℕ} : {n : ℕ} → FramedCombination → (Fin n → Fin d → ℝ) → ℝ
  | 0, _, _ => 0
  | _ + 1, H, v => ∑ r, mixedRowEnergy r H v

open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- On either calibrated schedule the actual sum of squared projector/source
interactions is at most `d⁻ᵃ` with probability tending to one, for every
fixed `a < 1`. Both the deleted trace gate and the full Gram gate have been
removed from the assertion. -/
theorem calibrated_mixed_row_energy {ε a : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) (ha : a < 1) {n : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu n c) :
    GaussianSampleGood (fun d (v : Fin (n d) → Fin d → ℝ) =>
      totalMixedRowEnergy (source ε c (witness hε hu).size d) v ≤ (d:ℝ)^(-a)) := by
  let S := (witness hε hu).size
  let C : ℝ := 259200*(18*4096:ℝ)^2*300000000
  have hadm : AdmissibleFamily 0 1 n (fun d => aspect d (n d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  let G := fun d (v : Fin (n d) → Fin d → ℝ) => feedbackWindow (aspect d (n d)) v ∧ DeletedProjectionGates v
  let E := fun d (v : Fin (n d) → Fin d → ℝ) =>
    totalMixedRowEnergy (source ε c S d) v ≤ (d:ℝ)^(-a)
  have himp : GaussianSampleGood (fun d v => G d v → E d v) := by
    have hrate := ((tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
    rw [mul_zero] at hrate
    have hlim := ENNReal.tendsto_ofReal hrate
    apply feedback_good_of_rate (by simpa only [Function.comp_apply, ENNReal.ofReal_zero] using hlim)
    filter_upwards [calibrated_backtrack_inputs hε hu hs fam, hadm.aspect_range] with d hd hg
    have hd0 : (0:ℝ) < d := by exact_mod_cast hd.1
    let γ := aspect d (n d)
    have hc := hd.2.2.1
    have hv := hd.2.2.2.2.1
    have hcost := hd.2.2.2.2.2
    have hn : 0 < n d := hd.1.trans_le hd.2.1
    have hcal : (n d:ℝ)/(d:ℝ)^2 = γ/2 := by dsimp only [γ,aspect]; ring
    change gaussianSample d (n d) {v | ¬ ((feedbackWindow γ v ∧ DeletedProjectionGates v) →
        totalMixedRowEnergy (source ε c S d) v ≤ (d:ℝ)^(-a))} ≤ _
    generalize hn' : n d = N at hn hcal ⊢
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h := summed_mixed_row_tail hd.1 (γ:=γ) (t:=(d:ℝ)^(-a)) hg.1 hg.2
      (Real.rpow_pos_of_pos hd0 _) hcal (c d) (degree ε d) (12*degree ε d+2) (S d) (degree ε d) hc hv
    have hsub : {v : Fin (m+1) → Fin d → ℝ | ¬ ((feedbackWindow γ v ∧ DeletedProjectionGates v) →
        totalMixedRowEnergy (source ε c S d) v ≤ (d:ℝ)^(-a))} ⊆
        {v | feedbackWindow γ v ∧ DeletedProjectionGates v ∧ (d:ℝ)^(-a) < ∑ r, mixedRowEnergy r (source ε c S d) v} := by
      intro v hb
      have hgates : feedbackWindow γ v ∧ DeletedProjectionGates v := by
        by_contra hg
        exact hb fun h => False.elim (hg h)
      exact show feedbackWindow γ v ∧ DeletedProjectionGates v ∧ _ from
        ⟨hgates.1, hgates.2, lt_of_not_ge (fun h => hb fun _ => h)⟩
    apply ((measure_mono hsub).trans h).trans
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 259200*(18*4096:ℝ)^2)) hd0.le)
        (Real.rpow_nonneg hd0.le _)).trans_eq
    change C/(d:ℝ)/(d:ℝ)^(-a) = C*(d:ℝ)^(-(1-a))
    rw [show -(1-a) = -1+a by ring, Real.rpow_add hd0, Real.rpow_neg hd0.le a, Real.rpow_neg_one]
    simp only [div_eq_mul_inv, inv_inv, mul_assoc]
  exact ((simultaneous_deleted_projection_gates hadm).and himp).mono
    (.of_forall fun _ _ h => h.2 h.1)

end EllipsoidFitting.Roadmap.VerticalPolynomial
