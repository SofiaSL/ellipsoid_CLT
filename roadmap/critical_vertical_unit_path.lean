import roadmap.critical_vertical_cost_leaf_blocks
import roadmap.critical_first_minimum_labels

/-! # A logarithmic inverse path with constant terminal weights

On the two calibrated samples the trace-free Gram polynomial can be cut at
the ceiling of log d and its terminal row-norm vector replaced by ones.
The comparison is made against the original sample on its spectral window.
-/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne MPInverse CompressedLiftGram VerticalRawEvaluation
  HorizontalMPEvolution VerticalLongFiniteCoefficients VerticalTailVariance AngularProjection
  ProjectedIdentityRotation ProjectedIdentityFeedback

open private calibrated_critical_aspect_difference from roadmap.critical_first_minimum_labels
open private near_trial_gates calibrated_backtrack_inputs from roadmap.critical_window_construction
open private inverse_gates from roadmap.critical_vertical_polynomial
open private abs_pair_le from roadmap.critical_vertical_scalar_polynomial

variable {d m : ℕ}

private theorem calibrated_aspect_close {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, aspect d (m d) ≤ 5001/10000 := by
  have ht := (quadraticDegree.slack_tendsto (degree_tendsto hu)).const_mul (witness hε hu).width
  simp only [mul_zero] at ht
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ) < 1/5000),
    calibrated_critical_aspect_difference hε hu fam] with d hd hh
  change (witness hε hu).width * inverseDegreeCube (degree ε) d ≤ _ at hd
  unfold aspect
  rw [mul_div_assoc]
  linarith only [(abs_le.mp hh).2,hd]

private theorem short_mp_error {n : ℕ} (A : Mat n) {γ : ℝ} (hγ : 1/4 ≤ γ)
    (hu : γ ≤ 5001/10000)
    (gate : QFBound (A-(1+γ) • (1 : Mat n)) (2*Real.sqrt γ*(1001/1000:ℝ))) (L : ℕ) :
    ‖aeval A (mpInversePolynomial γ L)-A⁻¹‖ ≤ 200*((L:ℝ)+2)*(37/50:ℝ)^L := by
  have hu' : γ ≤ 3/4 := by linarith
  have hpos : 0 < γ := by linarith
  have hs : Real.sqrt γ ≤ 7072/10000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hc : chebRatio (1001/1000:ℝ) ≤ 1046/1000 := by
    unfold chebRatio
    have h := Real.sqrt_le_iff.mpr (show 0 ≤ (45/1000:ℝ) ∧ (1001/1000:ℝ)^2-1 ≤ (45/1000:ℝ)^2 by norm_num)
    linarith
  have hρ := (mp_window_geometric_ratio hu').1
  have hρ' : Real.sqrt γ*chebRatio (1001/1000:ℝ) ≤ 37/50 := by
    have h := mul_le_mul hs hc (le_trans zero_le_one (one_le_chebRatio (by norm_num : (1:ℝ) ≤ 1001/1000))) (by norm_num)
    linarith only [h]
  apply norm_polynomial_sub_inverse_le (isSymm_of_shifted_qfBound gate) (isUnit_det_of_mp_window hγ hu' gate) _ (by positivity)
  intro x hx
  have habs := spectrum_abs_sub_le_of_shifted_qfBound gate hx
  have hx0 := mp_window_lower_bound hγ hu' habs
  have he := mpInversePolynomial_eval_error_bound hpos (by norm_num) habs (by linarith : x ≠ 0) L
  have hbase : (((L+2:ℕ):ℝ)*(Real.sqrt γ*chebRatio (1001/1000:ℝ))+γ*((L+1:ℕ):ℝ)) ≤ 2*((L:ℝ)+2) := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hρ' (by positivity : 0 ≤ (L:ℝ)+2),
      mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (L:ℝ)+1),Nat.cast_nonneg (α:=ℝ) L]
  apply he.trans
  rw [abs_of_pos (by linarith : 0< x)]
  apply (div_le_iff₀ (by linarith : 0 < x)).mpr
  apply (mul_le_mul hbase (pow_le_pow_left₀ hρ hρ' L) (pow_nonneg hρ _) (by positivity)).trans
  have hp := mul_le_mul_of_nonneg_left hx0 (by positivity : 0 ≤ 200*((L:ℝ)+2)*(37/50:ℝ)^L)
  linarith only [hp]

private theorem fast_ratio : (37/50:ℝ) ≤ Real.exp (-(3001/10000:ℝ)) := by
  let t : ℝ := -(3001/10000)/64
  calc _ ≤ (1+t)^64 := by norm_num [t]
       _ ≤ (Real.exp t)^64 := pow_le_pow_left₀ (by norm_num [t]) (by linarith only [Real.add_one_le_exp t]) _
       _ = _ := by rw [←Real.exp_nat_mul]; congr 1; norm_num [t]

/-- For a cap θ log d, the inverse error has every decay exponent
strictly below 0.3001 θ on either calibrated sample. -/
theorem calibrated_fractional_log_inverse_error {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {θ a : ℝ} (hθ : 0 < θ) (huθ : θ ≤ 1) (hgap : 0 < (3001/10000:ℝ)*θ-a)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let γ := aspect d (m d)
      ∀ (v : Fin (m d) → Fin d → ℝ), spectralGate v γ →
        ‖aeval (traceFreeGram v) (mpInversePolynomial γ ⌈θ*Real.log (d:ℝ)⌉₊) - (traceFreeGram v)⁻¹‖ ≤
          (d:ℝ)^(-a) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have little := ((isLittleO_log_rpow_atTop hgap).const_mul_left 800).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [calibrated_aspect_close hε hu fam,ha.aspect_range,little.bound zero_lt_one,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with d hu' hγ hlog hl hd γ v hg
  let T := ⌈θ*Real.log (d:ℝ)⌉₊
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hl' : 1 ≤ Real.log (d:ℝ) := hl
  have h0 : 0 ≤ Real.log (d:ℝ) := by linarith
  have hL : 200*((T:ℝ)+2) ≤ (d:ℝ)^((3001/10000:ℝ)*θ-a) := by
    change ‖800*Real.log (d:ℝ)‖ ≤ 1*‖(d:ℝ)^((3001/10000:ℝ)*θ-a)‖ at hlog
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul] at hlog
    have hh := Nat.ceil_lt_add_one (mul_nonneg hθ.le h0)
    dsimp [T]
    nlinarith only [hh,hl',hlog,mul_le_mul_of_nonneg_right huθ h0]
  have hpow : (37/50:ℝ)^T ≤ (d:ℝ)^(-((3001/10000:ℝ)*θ)) := by
    apply (pow_le_pow_left₀ (by norm_num) fast_ratio T).trans
    rw [←Real.exp_nat_mul,Real.rpow_def_of_pos hd']
    apply Real.exp_le_exp.mpr
    have hh := Nat.le_ceil (θ*Real.log (d:ℝ))
    dsimp [T]; nlinarith only [hh]
  apply (short_mp_error _ hγ.1 hu' hg T).trans
  exact (mul_le_mul hL hpow (by positivity) (by positivity)).trans_eq (by rw [←Real.rpow_add hd']; congr 1; ring)

/-- At degree ceil(log d), the inverse matrix error is at most d^(-0.30005)
eventually, uniformly on the calibrated spectral windows. -/
theorem calibrated_unit_log_inverse_error {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let γ := aspect d (m d)
      ∀ (v : Fin (m d) → Fin d → ℝ), spectralGate v γ →
        ‖aeval (traceFreeGram v) (mpInversePolynomial γ ⌈Real.log (d:ℝ)⌉₊) - (traceFreeGram v)⁻¹‖ ≤
          (d:ℝ)^(-(6001/20000:ℝ)) :=
  calibrated_fractional_log_inverse_error hε hu (θ := 1) (a := 6001/20000)
    (by norm_num) (by norm_num) (by norm_num) fam |>.mono fun _ h => by simpa using h

/-- The Gram inverse polynomial at an arbitrary degree with unit terminal weights. -/
noncomputable def unitPathAt (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : Mat d :=
  traceFreeLinearCombination v (aeval (traceFreeGram v) (mpInversePolynomial γ L) *ᵥ 1)

/-- The inverse path of degree ceil(log d), with unit weight on every terminal row. -/
noncomputable def unitPath (v : Fin m → Fin d → ℝ) (γ : ℝ) : Mat d :=
  traceFreeLinearCombination v
    (aeval (traceFreeGram v) (mpInversePolynomial γ ⌈Real.log (d:ℝ)⌉₊) *ᵥ 1)

private theorem centered_as_rows (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    centeredPath v γ L = traceFreeLinearCombination v
      (aeval (traceFreeGram v) (mpInversePolynomial γ L) *ᵥ sampleNormVector v) := by
  let w := aeval (traceFreeGram v) (mpInversePolynomial γ L) *ᵥ sampleNormVector v
  change liftMap v w - ((liftMap v w).trace / d) • 1 = traceFreeLinearCombination v w
  rw [trace_liftMap_eq_sampleNorm_dot hd]
  simp only [traceFreeLinearCombination, traceFreeRankOne, smul_sub, Finset.sum_sub_distrib,
    liftMap_apply, smul_smul, ← Finset.sum_smul]
  congr 2
  unfold dotProduct
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [sampleNormVector_eq_constraint_one, constraintMap_apply, Matrix.one_mulVec]
  unfold dotProduct
  ring

private theorem rows_energy (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hu : γ ≤ 3/4) (hg : spectralGate v γ) (A : Mat m) (u : Fin m → ℝ) :
    let X := traceFreeLinearCombination v (A *ᵥ u)
    frobInner X X ≤ 4*(‖A‖^2 * (u ⬝ᵥ u)) := by
  dsimp only
  rw [traceFreeLinearCombination_frob hd]
  exact (gate_quadratic_upper v hu hg _).trans
    (mul_le_mul_of_nonneg_left (dotProduct_mulVec_self_le_l2_opNorm A u) (by norm_num))

/-- High-probability Frobenius error for unit terminal weights at any
inverse cap, from its operator approximation on the same sample. -/
theorem unit_path_error_at_cap {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    {a : ℝ} (ha0 : 0 ≤ a) (hau : a ≤ 1/2) (L : ℕ → ℕ)
    (hL : ∀ᶠ d : ℕ in atTop, let γ := aspect d (m d)
      ∀ (v : Fin (m d) → Fin d → ℝ), spectralGate v γ →
        ‖aeval (traceFreeGram v) (mpInversePolynomial γ (L d)) - (traceFreeGram v)⁻¹‖ ≤ (d:ℝ)^(-a)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let E := (d:ℝ)⁻¹ • (centeredPath v γ (mpLongInverseCap 1280 d 0) - unitPathAt v γ (L d))
      frobInner E E ≤ (1000*(d:ℝ)^(-a))^2) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  apply ((inverse_gates ha).and (near_trial_gates ha)).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,eventually_ge_atTop (2:ℕ),
    hL,eventually_mp_inverse_tail_at_long_cap 1280 (by norm_num)]
    with d hγ hm hd hshort hlong v h
  let γ := aspect d (m d)
  let long := mpLongInverseCap 1280 d 0
  let A := aeval (traceFreeGram v) (mpInversePolynomial γ long)
  let B := aeval (traceFreeGram v) (mpInversePolynomial γ (L d))
  let I := (traceFreeGram v)⁻¹
  let r := (d:ℝ)^(-a)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 := zero_lt_one.trans_le hd'
  have hpos : 0 ≤ r := Real.rpow_nonneg hd0.le _
  have heA : ‖A-I‖ ≤ r := ((mpInversePolynomial_matrix_error hγ.1 hγ.2 h.1.1 long).2.trans
    (hlong 0)).trans (Real.rpow_le_rpow_of_exponent_le hd' (by linarith))
  have heB : ‖B-I‖ ≤ r := hshort v h.1.1
  have hdiff : ‖A-B‖ ≤ 2*r := by
    have hb := norm_add_le (A-I) (I-B)
    rw [sub_add_sub_cancel] at hb
    rw [norm_sub_rev I B] at hb
    linarith
  have hB : ‖B‖ ≤ 101 := by
    have hh := norm_add_le (B-I) I
    rw [sub_add_cancel] at hh
    have heI : ‖I‖ ≤ 100 := norm_inverse_le_of_mp_window hγ.1 hγ.2 h.1.1
    have hr : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd' (by linarith)
    linarith
  let X := traceFreeLinearCombination v ((A-B) *ᵥ sampleNormVector v)
  let Y := traceFreeLinearCombination v (B *ᵥ eta v)
  have he : centeredPath v γ long - unitPathAt v γ (L d) = X+Y := by
    rw [centered_as_rows (by omega)]
    change traceFreeLinearCombination v (A *ᵥ sampleNormVector v) -
        traceFreeLinearCombination v (B *ᵥ 1) = _
    have ha (x y : Fin (m d) → ℝ) : traceFreeLinearCombination v (x+y) =
        traceFreeLinearCombination v x + traceFreeLinearCombination v y := by
      simp [traceFreeLinearCombination,add_smul,Finset.sum_add_distrib]
    have hs (x y : Fin (m d) → ℝ) : traceFreeLinearCombination v (x-y) =
        traceFreeLinearCombination v x - traceFreeLinearCombination v y := by
      simp [traceFreeLinearCombination,sub_smul,Finset.sum_sub_distrib]
    dsimp only [X,Y]
    rw [←hs,←ha]
    congr 1
    simp only [Matrix.sub_mulVec,sampleNormVector,Matrix.mulVec_add]
    abel
  have hX : frobInner X X ≤ 4*((2*r)^2 * (8*(d:ℝ)^2)) := by
    apply (rows_energy (by omega : d ≠ 0) v hγ.2 h.1.1 (A-B) _).trans
    have hm' : (m d:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hm.2.1
    have hv := (gate_norm_energy hd v hγ.2 h.1.1).trans (mul_le_mul_of_nonneg_left hm' (by norm_num))
    have hz : 0 ≤ sampleNormVector v ⬝ᵥ sampleNormVector v := by
      simpa using dotProduct_star_self_nonneg (sampleNormVector v)
    gcongr
  have hY : frobInner Y Y ≤ 4*(101^2*(2*(d:ℝ))) := by
    apply (rows_energy (by omega : d ≠ 0) v hγ.2 h.1.1 B _).trans
    have hz : 0 ≤ eta v ⬝ᵥ eta v := by simpa using dotProduct_star_self_nonneg (eta v)
    have hv := scaffold_eta_energy_le_of_h2 (by omega : d ≠ 0) v h.2.2.1
    gcongr
  have hscale : (d:ℝ) ≤ (d:ℝ)^2*r^2 := by
    calc (d:ℝ) = (d:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
         _ ≤ (d:ℝ)^(2+(-a)*2) := Real.rpow_le_rpow_of_exponent_le hd' (by linarith)
         _ = _ := by rw [Real.rpow_add hd0,Real.rpow_mul hd0.le]; norm_num [r]
  have hraw : frobInner (X+Y) (X+Y) ≤ (1000*r)^2*(d:ℝ)^2 := by
    nlinarith only [frob_two_add_le X Y,hX,hY,hscale,mul_nonneg (sq_nonneg (d:ℝ)) (sq_nonneg r)]
  change frobInner ((d:ℝ)⁻¹ • (centeredPath v γ long - unitPathAt v γ (L d))) _ ≤ _
  rw [he,frob_smul_self]
  calc _ ≤ ((d:ℝ)⁻¹)^2*((1000*r)^2*(d:ℝ)^2) := by gcongr
       _ = _ := by dsimp only [r]; field_simp

/-- Frobenius comparison on the same sample. The inverse-tail error and the
terminal row-norm fluctuation are both absorbed at the inverse-tail power. -/
theorem unit_path_error_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let E := (d:ℝ)⁻¹ • (centeredPath v γ (mpLongInverseCap 1280 d 0) - unitPath v γ)
      frobInner E E ≤ (1000*(d:ℝ)^(-(6001/20000:ℝ)))^2) :=
  unit_path_error_at_cap hε hu fam (a := 6001/20000) (by norm_num) (by norm_num)
    (fun d => ⌈Real.log (d:ℝ)⌉₊) (calibrated_unit_log_inverse_error hε hu fam)

open private short_cap_room from roadmap.critical_vertical_deep_stems
open private frobInner_sub_left from graph.gram_positive_rank_one_decomposition

/-- The signed scalar using the unit terminal path and the short stem receiver. -/
noncomputable def unitPrefixScalar (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) : ℝ :=
  frobInner ((d:ℝ)⁻¹ • unitPath v γ)
    ((∑ l ∈ Finset.range ⌈4*Real.log (d:ℝ)⌉₊, verticalLevel v l H) + ((1-γ)⁻¹*γ) • evaluateFramed v H)

open private traceFreeGram_poly sub_poly from roadmap.angular

theorem unitPathAt_poly (hd : 0 < d) (γ : ℝ) (L : ℕ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => unitPathAt v γ L i j) := by
  let p := mpInversePolynomial γ L
  have hw (r : Fin m) : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      (aeval (traceFreeGram v) p *ᵥ (1 : Fin m → ℝ)) r) := by
    simp only [Matrix.mulVec,dotProduct,Pi.one_apply,mul_one,Polynomial.aeval_eq_sum_range,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ fun s _ => IsPolyFn.sum _ fun l _ =>
      (IsPolyFn.matrix_pow (traceFreeGram_poly hd) l r s).smul _
  have hr (r : Fin m) : IsPolyFn (fun v : Fin m → Fin d → ℝ => traceFreeRankOne v r i j) := by
    simp only [traceFreeRankOne,Matrix.sub_apply,vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,
      dotProduct,div_eq_mul_inv]
    exact sub_poly ((IsPolyFn.coord r i).mul (IsPolyFn.coord r j))
      (((IsPolyFn.sum _ fun a _ => (IsPolyFn.coord r a).mul (IsPolyFn.coord r a)).mul
        (IsPolyFn.const _)).mul (IsPolyFn.const _))
  simp only [unitPathAt,traceFreeLinearCombination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ fun r _ => (hw r).mul (hr r)

theorem unitPath_poly (hd : 0 < d) (γ : ℝ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => unitPath v γ i j) :=
  unitPathAt_poly hd γ _ i j

theorem unitPrefixScalar_poly (hd : 0 < d) (γ : ℝ) (H : FramedCombination) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => unitPrefixScalar v γ H) := by
  simp only [unitPrefixScalar,verticalLevel,Finsupp.linearCombination_apply,Finsupp.sum,
    frobInner_eq_sum,Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  apply IsPolyFn.sum
  intro i _
  apply IsPolyFn.sum
  intro j _
  apply ((unitPath_poly hd γ i j).smul _).mul
  apply IsPolyFn.add _ ((evaluateFramed_isPolyFn H i j).smul _)
  exact IsPolyFn.sum _ fun l _ => IsPolyFn.sum _ fun τ _ =>
    (((FramedShape.stem l τ.wrap).toShape.matrix_isPolyFn i j).smul _).smul _

/-- At the scalar power 1/5 the entire change in inverse degree and terminal
weights is paid on the actual signed short-stem receiver. -/
theorem unit_prefix_error_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let H := source ε c (witness hε hu).size d
      |shortNativeScalar v γ H - unitPrefixScalar v γ H| ≤ 2000*(d:ℝ)^(1/5:ℝ)) := by
  let N := fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊
  let b := (10001/20000:ℝ)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  apply (((unit_path_error_good hε hu fam).and (native_receiver_frob_good hε hu hs
    (by norm_num [b] : 1/2 < b) fam)).and (deep_stem_frob_good hε hu hs (by norm_num [b] : 0 < b) fam N)).mono
  filter_upwards [calibrated_aspect_close hε hu fam,hlog,eventually_gt_atTop (0:ℕ)] with d hu' hl hd v h
  let H := source ε c (witness hε hu).size d
  let γ := aspect d (m d)
  let Z := nativeReceiver v γ H
  let T := ⌈4*Real.log (d:ℝ)⌉₊
  let R := (∑ l ∈ Finset.range T, verticalLevel v l H) + ((1-γ)⁻¹*γ) • evaluateFramed v H
  let D := deepStems v γ (N d) T H
  have he : R = Z+(-1:ℝ) • D := by
    simp only [R,Z,nativeReceiver,neg_one_smul]
    rw [raw_eq_prefix_add_deep v (by dsimp [γ]; linarith : γ ≠ 1) H (short_cap_room hl)]
    dsimp only [D,T,N]
    abel
  have hZ : frobInner Z Z ≤ ((d:ℝ)^b)^2 := h.1.2
  have hD : frobInner D D ≤ ((d:ℝ)^b)^2 := h.2
  have hR : frobInner R R ≤ (2*(d:ℝ)^b)^2 := by
    rw [he]
    apply (frob_two_add_le _ _).trans
    rw [frob_smul_self]
    nlinarith only [hZ,hD]
  let P := centeredPath v γ (mpLongInverseCap 1280 d 0)
  let U := unitPath v γ
  change |frobInner ((d:ℝ)⁻¹ • P) R - frobInner ((d:ℝ)⁻¹ • U) R| ≤ _
  rw [←frobInner_sub_left,←smul_sub]
  apply (abs_pair_le (by positivity) (by positivity) h.1.1 hR).trans_eq
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [mul_mul_mul_comm,←Real.rpow_add hd0]
  norm_num [b]

/-- A power-1/5 bound for this unit-terminal polynomial suffices for the
vertical hypothesis of the seven-fourths reduction. -/
theorem native_path_of_unit_prefix {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) {M : ℝ}
    (hM : 0 ≤ M) (hh : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      |unitPrefixScalar v (aspect d (m d)) (source ε c (witness hε hu).size d)| ≤ M*(d:ℝ)^(1/5:ℝ))) :
    NativePathPower (1/5) ε m c (witness hε hu).size := by
  apply native_path_of_short_scalar hε hu hs (by norm_num) fam (M:=2000+M) (by positivity)
  apply ((unit_prefix_error_good hε hu hs fam).and hh).mono
  filter_upwards with d v h
  let γ := aspect d (m d)
  let H := source ε c (witness hε hu).size d
  have hp := abs_sub_le (shortNativeScalar v γ H) (unitPrefixScalar v γ H) 0
  simp only [sub_zero] at hp
  have he : |shortNativeScalar v γ H-unitPrefixScalar v γ H| ≤ 2000*(d:ℝ)^(1/5:ℝ) := h.1
  have hh' : |unitPrefixScalar v γ H| ≤ M*(d:ℝ)^(1/5:ℝ) := h.2
  change |shortNativeScalar v γ H| ≤ _
  linarith only [hp,he,hh']

end EllipsoidFitting.Roadmap.VerticalPolynomial
