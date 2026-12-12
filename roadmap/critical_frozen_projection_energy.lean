import roadmap.critical_deleted_projection_gate

/-!
# Squared motion of the projected identity against the deleted source

For either calibrated source, the sum over all rows of squared changes in this
pairing is at most `d⁻ᵃ` with probability tending to one for each `a < 1`.
The comparison uses the actual deleted source in each summand. Its fresh-row
second moment integrates back to the existing deleted-source energy bound.
-/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof RemainingScaffold
  GramRankOne CompressedLiftGram ProperRecursion Quantitative.polynomialWitness RemainingScaffold.FreshQuadraticGate
open private deleted_poly from roadmap.critical_mixed_leaf_covariance
open private t9_quad_sq_le from proof.ridge.diagonal_moment

variable {d m : ℕ}

/-- The actual squared projector change with the nonlinear receiver held at
its value on the deleted sample. -/
noncomputable def frozenRowEnergy (r : Fin (m+1)) (H : FramedCombination)
    (v : Fin (m+1) → Fin d → ℝ) : ℝ :=
  let w := deleteRow r v
  let X := evaluateFramed w H
  (frobInner (projPerp v 1) X - frobInner (projPerp w 1) X)^2

private noncomputable def frozenRowMajorant (r : Fin (m+1)) (H : FramedCombination)
    (v : Fin (m+1) → Fin d → ℝ) : ℝ :=
  let w := deleteRow r v
  if IsUnit (gramMatrix w).det ∧ (projPerp w (1:Mat d)).trace ≤ 4096 then
    (frozenPairingMajorant w (evaluateFramed w H) (v r))^2 else 0

private theorem frozen_nonneg (r : Fin (m+1)) (H : FramedCombination)
    (v : Fin (m+1) → Fin d → ℝ) : 0 ≤ frozenRowMajorant r H v := by
  unfold frozenRowMajorant
  dsimp only
  split_ifs <;> positivity

private theorem projected_source_measurable (H : FramedCombination) :
    Measurable (fun w : Fin m → Fin d → ℝ => projPerp w (evaluateFramed w H)) := by
  have hX (i j : Fin d) := (evaluateFramed_isPolyFn (m:=m) H i j).continuous.measurable
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  simp only [projPerp_apply, Matrix.sub_apply, projS_apply]
  apply Measurable.fun_sub (hX i j)
  apply measurable_liftMap_entry
  intro k
  apply measurable_inverse_mulVec_entry
  intro l
  simp only [constraintMap_apply, Matrix.mulVec, dotProduct]
  fun_prop

private theorem frozen_majorant_integral (r : Fin (m+1)) (H : FramedCombination) :
    Integrable (frozenRowMajorant r H) (gaussianSample d (m+1)) ∧
    (∫ v, frozenRowMajorant r H v ∂gaussianSample d (m+1)) =
      ∫ w, frozenSourceCost H w ∂gaussianSample d m := by
  let X := fun w : Fin m → Fin d → ℝ => evaluateFramed w H
  let Y := fun w : Fin m → Fin d → ℝ => projPerp w (1:Mat d)
  let E := fun w => frobInner (X w) (X w)
  have hE : IsPolyFn E := by
    simp only [E,X,frobInner_eq_sum]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ =>
      (evaluateFramed_isPolyFn H i j).mul (evaluateFramed_isPolyFn H i j)
  have hR : IsPolyFn (fun v : Fin (m+1) → Fin d → ℝ => v r ⬝ᵥ v r) :=
    IsPolyFn.sum _ fun a _ => (IsPolyFn.coord r a).mul (IsPolyFn.coord r a)
  have hY : Measurable Y := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
    ProjectedIdentityRotation.measurable_projectedIdentity_entry i j
  have hQ := measurable_freshQuadratic Y hY r
  have hP := measurable_freshQuadratic _ (projected_source_measurable (d:=d) H) r
  have hdet : MeasurableSet {w : Fin m → Fin d → ℝ | IsUnit (gramMatrix w).det} := by
    simp only [isUnit_iff_ne_zero]
    exact (measurableSet_eq_fun (continuous_gramMatrix d m).matrix_det.measurable measurable_const).compl
  have hgate := (hdet.inter (measurableSet_le ProjectedIdentityRotation.measurable_projectedIdentity_trace
    (measurable_const (a:=(4096:ℝ))))).preimage (measurable_deleteRow r)
  have hmeas : Measurable (frozenRowMajorant r H) :=
    Measurable.ite hgate (((measurable_const.mul hQ.abs).mul hP.abs).pow_const 2) measurable_const
  let b : ℝ := 100^2*4096
  have hi : Integrable (frozenRowMajorant r H) (gaussianSample d (m+1)) := by
    apply (((hR.pow 4).mul (deleted_poly r hE)).integrable.const_mul b).mono' hmeas.aestronglyMeasurable
    filter_upwards with v
    rw [Real.norm_of_nonneg (frozen_nonneg ..)]
    let w := deleteRow r v
    let x := v r
    let P := projPerp w (X w)
    change (if IsUnit (gramMatrix w).det ∧ (Y w).trace ≤ 4096 then
      (100*|x ⬝ᵥ (Y w *ᵥ x)| * |x ⬝ᵥ (P *ᵥ x)|)^2 else 0) ≤ b*((x ⬝ᵥ x)^4*E w)
    split_ifs with hg
    · have hYenergy : frobInner (Y w) (Y w) ≤ 4096 := (t11_frob_projPerp_one w hg.1).trans_le hg.2
      have hPenergy : frobInner P P ≤ E w := by
        have he := frobInner_pythagoras w hg.1 (X w)
        change E w = _+frobInner P P at he
        linarith only [he,frobInner_self_nonneg (projS w (X w))]
      have hYx := (t9_quad_sq_le (Y w) x).trans (mul_le_mul_of_nonneg_right hYenergy (sq_nonneg _))
      have hPx := (t9_quad_sq_le P x).trans (mul_le_mul_of_nonneg_right hPenergy (sq_nonneg _))
      rw [mul_pow,mul_pow,sq_abs,sq_abs]
      apply (mul_le_mul (mul_le_mul_of_nonneg_left hYx (sq_nonneg _)) hPx (sq_nonneg _) (by positivity)).trans_eq
      dsimp [b]
      ring
    · exact mul_nonneg (by norm_num [b]) (mul_nonneg (by positivity) (frobInner_self_nonneg _))
  refine ⟨hi, ?_⟩
  let mp := ProductVariance.insertNth_measurePreserving (μ:=gaussianPoint d) r
  change MeasurePreserving _ ((gaussianPoint d).prod (gaussianSample d m)) (gaussianSample d (m+1)) at mp
  have hT := integral_map (μ:=(gaussianPoint d).prod (gaussianSample d m))
    mp.measurable.aemeasurable hmeas.aestronglyMeasurable
  rw [mp.map_eq] at hT
  have hprod := mp.integrable_comp_of_integrable hi
  change Integrable (fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) => frozenRowMajorant r H (r.insertNth p.1 p.2)) _ at hprod
  rw [hT, integral_prod_symm _ hprod]
  apply integral_congr_ae
  filter_upwards with w
  simp only [frozenRowMajorant, frozenSourceCost, deleteRow_insertNth, Fin.insertNth_apply_same]
  split_ifs <;> simp

/-- Sum of squared frozen projector increments over the actual sample. -/
noncomputable def totalFrozenRowEnergy {d : ℕ} : {n : ℕ} → FramedCombination → (Fin n → Fin d → ℝ) → ℝ
  | 0, _, _ => 0
  | _+1, H, v => ∑ r, frozenRowEnergy r H v

private noncomputable def totalMajorant {d : ℕ} : {n : ℕ} → FramedCombination → (Fin n → Fin d → ℝ) → ℝ
  | 0, _, _ => 0
  | _+1, H, v => ∑ r, frozenRowMajorant r H v

private theorem total_le_majorant {n : ℕ} {γ : ℝ} (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4)
    (H : FramedCombination) (v : Fin n → Fin d → ℝ)
    (hw : feedbackWindow γ v) (hg : DeletedProjectionGates v) :
    totalFrozenRowEnergy H v ≤ totalMajorant H v := by
  cases n with
  | zero => rfl
  | succ m =>
    apply Finset.sum_le_sum
    intro r _
    let w := deleteRow r v
    have hr : r.insertNth (v r) w = v := by ext i a; exact congrFun (congrFun (Fin.insertNth_self_removeNth r v) i) a
    have h := frozen_pairing_change_le r w (evaluateFramed w H) hl hu (v r) (by rwa [hr])
    rw [hr] at h
    change _ ≤ (if IsUnit (gramMatrix w).det ∧ (projPerp w (1:Mat d)).trace ≤ 4096 then _ else 0)
    rw [ite_eq_left (hg r)]
    simpa only [frozenRowEnergy,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- On either calibrated family the frozen projector changes have total
squared size at most `d⁻ᵃ` with probability tending to one for every `a < 1`. -/
theorem calibrated_frozen_row_energy {ε a : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) (ha : a < 1) {n : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu n c) :
    GaussianSampleGood (fun d (v : Fin (n d) → Fin d → ℝ) =>
      totalFrozenRowEnergy (source ε c (witness hε hu).size d) v ≤ (d:ℝ)^(-a)) := by
  let H := source ε c (witness hε hu).size
  let C : ℝ := 64*(26214400*(18:ℝ)^2)^2
  have hadm : AdmissibleFamily 0 1 n (fun d => aspect d (n d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hmom : ∀ᶠ d : ℕ in atTop, Integrable (totalMajorant (n:=n d) (H d)) (gaussianSample d (n d)) ∧
      (∫v, totalMajorant (H d) v ∂gaussianSample d (n d)) ≤ C/(d:ℝ) := by
    filter_upwards [calibrated_frozen_source_cost hε hu hs fam,feedback_dimensions hadm] with d hcost hdim
    have hn := hdim.2.2
    generalize he : n d = N at hn ⊢
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hi (r : Fin (m+1)) := (frozen_majorant_integral (d:=d) r (H d)).1
    refine ⟨integrable_finsetSum _ fun r _ => hi r, ?_⟩
    change (∫ v : Fin (m+1) → Fin d → ℝ, ∑ r, frozenRowMajorant r (H d) v ∂gaussianSample d (m+1)) ≤ _
    rw [integral_finsetSum _ fun r _ => hi r]
    simp_rw [(frozen_majorant_integral _ (H d)).2]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hcost m he
  have hgood : GaussianSampleGood (fun d (v : Fin (n d) → Fin d → ℝ) => totalMajorant (H d) v ≤ (d:ℝ)^(-a)) := by
    have hrate := ((tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
    rw [mul_zero] at hrate
    have hlim := ENNReal.tendsto_ofReal hrate
    apply feedback_good_of_rate (by simpa only [Function.comp_apply,ENNReal.ofReal_zero] using hlim)
    filter_upwards [hmom,eventually_gt_atTop (0:ℕ)] with d h hd
    have hd0 : (0:ℝ) < d := by exact_mod_cast hd
    have hr := Real.rpow_pos_of_pos hd0 (-a)
    have hnon (v : Fin (n d) → Fin d → ℝ) : 0 ≤ totalMajorant (H d) v := by
      generalize n d = N at v ⊢
      cases N with
      | zero => rfl
      | succ k => exact Finset.sum_nonneg fun _ _ => frozen_nonneg ..
    apply ((h.1.div_const _).measure_le_integral (.of_forall fun v => div_nonneg (hnon v) hr.le)
      (fun v hv => (one_le_div hr).mpr (lt_of_not_ge hv).le)).trans
    rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right h.2 hr.le).trans_eq
    change C/(d:ℝ)/(d:ℝ)^(-a) = C*(d:ℝ)^(-(1-a))
    rw [show -(1-a) = -1+a by ring, Real.rpow_add hd0, Real.rpow_neg hd0.le a, Real.rpow_neg_one]
    simp only [div_eq_mul_inv,inv_inv,mul_assoc]
  apply ((simultaneous_deleted_projection_gates hadm).and hgood).mono
  filter_upwards [hadm.aspect_range] with d hg v h
  exact (total_le_majorant hg.1 hg.2 (H d) v h.1.1 h.1.2).trans h.2

/-- Total squared error on replacing each full pairing increment by the
source increment tested against the deleted projected identity. -/
noncomputable def pairingDeletionErrorEnergy {d : ℕ} : {n : ℕ} → FramedCombination → (Fin n → Fin d → ℝ) → ℝ
  | 0, _, _ => 0
  | _+1, H, v => ∑ r,
      let w := deleteRow r v
      let X := evaluateFramed v H
      let Z := evaluateFramed w H
      let Y := projPerp w (1:Mat d)
      (frobInner (projPerp v 1) X - frobInner Y Z - frobInner Y (X-Z))^2

private theorem pairing_error_le {n : ℕ} (H : FramedCombination) (v : Fin n → Fin d → ℝ) :
    pairingDeletionErrorEnergy H v ≤ 2*(totalFrozenRowEnergy H v+totalMixedRowEnergy H v) := by
  cases n with
  | zero => norm_num [pairingDeletionErrorEnergy,totalFrozenRowEnergy,totalMixedRowEnergy]
  | succ m =>
    simp only [pairingDeletionErrorEnergy,totalFrozenRowEnergy,totalMixedRowEnergy,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    let w := deleteRow r v
    let Y := projPerp v (1:Mat d)
    let D := projPerp w (1:Mat d)
    let X := evaluateFramed v H
    let Z := evaluateFramed w H
    let a := frobInner Y Z - frobInner D Z
    let b := frobInner Y (X-Z) - frobInner D (X-Z)
    have ha : frobInner Y X - frobInner D Z - frobInner D (X-Z) = a+b := by
      simp only [a,b,frobInner_sub_right]
      ring
    change (frobInner Y X - frobInner D Z - frobInner D (X-Z))^2 ≤ 2*(a^2+b^2)
    rw [ha]
    nlinarith only [sq_nonneg (a-b)]

/-- The full signed pairing increment can be replaced simultaneously, in
sum of squares, by the alignment of each source increment against its
deleted projector, to any fixed power `d⁻ᵃ` with `a < 1`. -/
theorem calibrated_pairing_deletion_error {ε a : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) (ha : a < 1) {n : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu n c) :
    GaussianSampleGood (fun d (v : Fin (n d) → Fin d → ℝ) =>
      pairingDeletionErrorEnergy (source ε c (witness hε hu).size d) v ≤ (d:ℝ)^(-a)) := by
  let b := (1+a)/2
  have hb : b < 1 := by dsimp only [b]; linarith
  have hg : 0 < b-a := by dsimp only [b]; linarith
  have hlarge := ((tendsto_rpow_atTop hg).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 4
  apply ((calibrated_frozen_row_energy hε hu hs hb fam).and (calibrated_mixed_row_energy hε hu hs hb fam)).mono
  filter_upwards [hlarge,eventually_gt_atTop (0:ℕ)] with d hd hd0 v h
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd0
  apply (pairing_error_le _ v).trans ((mul_le_mul_of_nonneg_left (add_le_add h.1 h.2) (by norm_num)).trans ?_)
  calc
    _ = 4*(d:ℝ)^(-b) := by ring
    _ ≤ (d:ℝ)^(b-a)*(d:ℝ)^(-b) := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hdpos.le _)
    _ = _ := by rw [←Real.rpow_add hdpos]; congr 1; ring

end EllipsoidFitting.Roadmap.VerticalPolynomial
