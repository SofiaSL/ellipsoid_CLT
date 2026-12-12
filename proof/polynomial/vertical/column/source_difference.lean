import graph.polynomial.vertical.column
import proof.polynomial.vertical.deleted.measurement
import proof.polynomial.vertical.recurrent.raw
import proof.polynomial.vertical.column.response
import graph.polynomial.vertical.column_bias_opening

/-!
# Source difference

This module collects the following parts, each in its own section:

- `update_probability`: Uniform probability bounds for restoring each inverse Gram column
- `source_restoration`: Source-only restoration in the physical Schur diagonal
- `source_difference`: The physical Schur pin of the horizontal source difference
-/

/-! ## `update_probability` -/

section

/-! # Uniform probability bounds for restoring each inverse Gram column -/

open Matrix Filter Topology MeasureTheory Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram
  PolynomialDiagonal PhysicalColumnLeverage RadialGaussianStein MPInverse

local notation "K" => polynomialDegree

noncomputable def columnUpdateCap (d : ℕ) : ℝ := 202*(Real.sqrt d*(K d:ℝ)^2)
noncomputable def columnCubicCut (d : ℕ) : ℝ := (d:ℝ)^(-(3/8):ℝ)
noncomputable def columnLinearCut (d : ℕ) : ℝ := (d:ℝ)^(1/12:ℝ)*(K d:ℝ)^2
private def updateTailConstant : ℝ := (13824*8^3*(2*40000):ℝ)^8+
  (8*8*(2*40000):ℝ)^8+(2*12*2*202^2:ℝ)^12

private theorem single_update_calibrated {d m : ℕ} (hd : 0< d) (hk : 0< K d) (hm : m≤ d^2)
    (W : (Fin m → Fin d → ℝ) → Fin m → ℝ) (hW : Measurable W) (i : Fin d) :
    gaussianSample d m (columnUpdateFailure W (columnUpdateCap d) (columnCubicCut d) (columnLinearCut d) i) ≤
      ENNReal.ofReal (updateTailConstant/(d:ℝ)^2) := by
  have hx : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hy : (0:ℝ)< K d := Nat.cast_pos.mpr hk
  have hs : 0< columnCubicCut d := Real.rpow_pos_of_pos hx _
  have ht : 0< columnLinearCut d := by dsimp only [columnLinearCut];positivity
  have hc : columnCubicCut d^16=((d:ℝ)^6)⁻¹ := by
    unfold columnCubicCut
    rw [←Real.rpow_mul_natCast hx.le,show (-(3/8):ℝ)*(16:ℕ)= -6 by norm_num,Real.rpow_neg hx.le,Real.rpow_ofNat]
  have hl : columnLinearCut d^24=(d:ℝ)^2*(K d:ℝ)^48 := by
    unfold columnLinearCut
    rw [mul_pow,←Real.rpow_mul_natCast hx.le,show (1/12:ℝ)*(24:ℕ)=2 by norm_num,Real.rpow_two,←pow_mul]
  have hu : columnUpdateCap d^2=202^2*(d:ℝ)*(K d:ℝ)^4 := by
    simp only [columnUpdateCap,mul_pow,Real.sq_sqrt hx.le]
    ring
  have hm' : (m:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm
  have h1 (a : ℝ) (ha : 0≤ a) : (a/(d:ℝ)^3*((m:ℝ)*2*40000))^8/columnCubicCut d^16 ≤
      (a*(2*40000))^8/(d:ℝ)^2 := by
    rw [hc]
    calc
      _ ≤ (a/(d:ℝ)^3*((d:ℝ)^2*2*40000))^8/((d:ℝ)^6)⁻¹ := by gcongr
      _ = _ := by field_simp
  apply (single_update_tail W hW _ hs ht i).trans (ENNReal.ofReal_le_ofReal ?_)
  apply (add_le_add (add_le_add (h1 _ (by positivity)) (h1 _ (by positivity))) le_rfl).trans_eq
  rw [hu,hl]
  unfold updateTailConstant
  field_simp


private theorem uniform_tests {m : ℕ → ℕ} (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (W : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Fin (m d) → ℝ) (hW : ∀d,Measurable (W d)) :
    GaussianSampleGood (fun d v => ∀ i, v∉columnUpdateFailure (W d) (columnUpdateCap d) (columnCubicCut d) (columnLinearCut d) i) := by
  have hl := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul updateTailConstant
  apply feedback_good_of_rate (by simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hl)
  filter_upwards [feedback_dimensions ha,eventually_ge_atTop (1:ℕ),polynomialDegree.tendsto_degree.eventually_ge_atTop 1]
    with d hm hd hk
  let S := columnUpdateFailure (W d) (columnUpdateCap d) (columnCubicCut d) (columnLinearCut d)
  have hsub : {v | ¬∀i,v∉S i} ⊆ ⋃i,S i := by intro v h;push Not at h;exact Set.mem_iUnion.mpr h
  apply (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  apply (Finset.sum_le_sum fun i _ => single_update_calibrated hd hk hm.2.1 _ (hW d) i).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←ENNReal.ofReal_natCast,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  field_simp

private theorem row_energy_of_op {m : ℕ} (A : Mat m) (hb : ‖A‖≤200) : rowEnergiesWithin A 40000 := by
  intro r
  let e : Fin m → ℝ := Pi.single r 1
  have h := rectangular_mulVec_energy_le_l2_opNorm Aᵀ e
  have he : e ⬝ᵥ e=1 := by simp [e,dotProduct,Pi.single_apply]
  have hv : Aᵀ *ᵥ e=A r := by ext j;simp [e]
  rw [hv,he,realMatrix_l2_opNorm_transpose,mul_one] at h
  simp only [dotProduct,←sq] at h
  exact h.trans ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by norm_num))

theorem cubic_cross_good {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hdel : DeletedColumnWindow m) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀i,
      let B := offdiagGram (erasePhysicalPair v i i)
      let h := centeredColumnSquare d (fun r => v r i)
      euclidean ((erasedCross v i)ᵀ *ᵥ (B⁻¹ *ᵥ h))≤2*columnCubicCut d) := by
  let W := fun (d : ℕ) (_ : Fin (m d) → Fin d → ℝ) (_ : Fin (m d)) => (0:ℝ)
  apply ((uniform_tests ha W (fun _ => measurable_const)).and (hdel.and (tight_radius_good ha))).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v hv i
  let Z := erasePhysicalPair v i i
  let B := offdiagGram Z
  have hz : rowEnergiesWithin Z 2 := by
    intro r
    calc
      _ ≤ sqRadius (v r) := by
        apply Finset.sum_le_sum;intro j _
        by_cases hj : j=i <;> simp [Z,erasePhysicalPair,hj,sq_nonneg]
      _ ≤ 2 := by
        have hrad := (abs_le.mp (hv.2.2 r)).2
        have h1 : 1≤(d:ℝ)^(1/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
        linarith only [hrad,inv_le_one_of_one_le₀ h1]
  apply le_of_not_gt
  intro he
  exact hv.1 i ⟨row_energy_of_op B⁻¹ ((hv.2.1 i).2.1),hz,Or.inl he⟩

/-- On the simultaneous deleted windows, the original inverse Gram's response to
restoring each physical column is small against every capped erased source. -/
theorem inverse_column_update_probability {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hdel : DeletedColumnWindow m)
    (W : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Fin (m d) → ℝ) (hW : ∀d,Measurable (W d)) :
    GaussianSampleGood (fun d v => ∀i,
      let Z := erasePhysicalPair v i i
      let G := offdiagGram v
      let B := offdiagGram Z
      let y := erasedColumnWeight (W d) (columnUpdateCap d) v i
      let h := centeredColumnSquare d (fun r => v r i)
      |h ⬝ᵥ (G⁻¹ *ᵥ (B *ᵥ y)-y)| ≤ 4*columnCubicCut d*columnLinearCut d) := by
  have hw : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => feedbackWindow (aspect d (m d)) v) := by
    apply feedback_good_of_rate (feedback_rate_square 4)
    filter_upwards [ha.aspect_range,eventually_offdiagGram_window_failure_le] with d hg hh
    exact hh _ _ (by unfold aspect;ring) hg.1 hg.2
  apply ((uniform_tests ha W hW).and (hw.and (hdel.and (tight_radius_good ha)))).mono
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hg hd v hv i
  let Z := erasePhysicalPair v i i
  let E := erasedCross v i
  let B := offdiagGram Z
  let G := offdiagGram v
  let h := centeredColumnSquare d (fun r => v r i)
  let y := erasedColumnWeight (W d) (columnUpdateCap d) v i
  have hz : rowEnergiesWithin Z 2 := by
    intro r
    calc
      _ ≤ sqRadius (v r) := by
        apply Finset.sum_le_sum;intro j _
        by_cases hj : j=i <;> simp [Z,erasePhysicalPair,hj,sq_nonneg]
      _ ≤ 2 := by
        have hrad := (abs_le.mp (hv.2.2.2 r)).2
        have h1 : 1≤(d:ℝ)^(1/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
        linarith only [hrad,inv_le_one_of_one_le₀ h1]
  have hB := hv.2.2.1 i
  have htest := hv.1 i
  change ¬(rowEnergiesWithin B⁻¹ 40000 ∧ rowEnergiesWithin Z 2 ∧
    (2*columnCubicCut d< euclidean (Eᵀ *ᵥ (B⁻¹ *ᵥ h)) ∨ columnLinearCut d< euclidean (Eᵀ *ᵥ y))) at htest
  have ht := not_or.mp (fun H => htest ⟨row_energy_of_op _ hB.2.1,hz,H⟩)
  apply (cross_inverse_pin_le G B E (isUnit_det_of_mp_window hg.1 hg.2 hv.2.1) hB.1
    (offdiagGram_posSemidef Z) (offdiagGram_isSymm v) (offdiagGram_eq_singleColumn_update v i) h y).trans
  have hh := mul_le_mul (le_of_not_gt ht.1) (le_of_not_gt ht.2) (euclidean_nonneg _) (by dsimp only [columnCubicCut];positivity)
  linarith only [hh]

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `source_restoration` -/

section

/-! # Source-only restoration in the physical Schur diagonal -/

open Matrix Filter Topology MeasureTheory Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram
  PolynomialDiagonal PhysicalColumnLeverage RadialGaussianStein MPInverse
local notation "K" => polynomialDegree
variable {d m : ℕ}

/-- A physical pin applied only to the mismatch of the forcing, with the
erased Gram used to measure its erased sample weight. -/
noncomputable def columnForcingPin (H : FramedCombination) (p : ℝ[X]) (v : Fin m → Fin d → ℝ) (i : Fin d) :=
  let P := aeval (offdiagGram v) p
  let b := constraintMap v (evaluateFramed v H)
  let B := offdiagGram (erasePhysicalPair v i i)
  let y := erasedColumnWeight (directSourceWeight H p) (columnUpdateCap d) v i
  columnPin d (P *ᵥ (b-B *ᵥ y)) (fun r => v r i)

noncomputable def forcingRestoredTrialDiagonal (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) : Mat d :=
  let p := verticalDiagonalPolynomial (d:=d) γ
  diagonal (diagonalFilter v γ p (centerPin (columnForcingPin H p v)))

private noncomputable def gramUpdatePin (H : FramedCombination) (p : ℝ[X]) (v : Fin m → Fin d → ℝ) (i : Fin d) :=
  let B := offdiagGram (erasePhysicalPair v i i)
  let y := erasedColumnWeight (directSourceWeight H p) (columnUpdateCap d) v i
  centeredColumnSquare d (fun r => v r i) ⬝ᵥ (aeval (offdiagGram v) p *ᵥ (B *ᵥ y)-y)

private theorem restored_sub_forcing (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) :
    let p := verticalDiagonalPolynomial (d:=d) γ
    restoredTrialDiagonal v γ H-forcingRestoredTrialDiagonal v γ H =
      diagonal (diagonalFilter v γ p (centerPin (gramUpdatePin H p v))) := by
  intro p
  let W := directSourceWeight (d:=d) (m:=m) H p
  let q := fun i => columnPin d (W v-erasedColumnWeight W (columnUpdateCap d) v i) (fun r => v r i)
  have hs : q-columnForcingPin H p v = gramUpdatePin H p v := by
    ext i
    simp only [q,columnForcingPin,gramUpdatePin,Pi.sub_apply,columnPin_eq,centeredColumnSquare,
      mulVec_sub,←Finset.sum_sub_distrib,←mul_sub,dotProduct,W,directSourceWeight]
    apply Finset.sum_congr rfl
    intro r _
    ring
  change diagonal (diagonalFilter v γ p (centerPin q))-
    diagonal (diagonalFilter v γ p (centerPin (columnForcingPin H p v)))=_
  rw [←hs,centerPin_sub,diagonalFilter_sub,Matrix.diagonal_sub]
  rfl

theorem squareColumn_norm (hd : 1≤ d) (hm : m≤ d^2) (v : Fin m → Fin d → ℝ)
    (hr : ∀r,sqRadius (v r)≤2) (i : Fin d) :
    euclidean (centeredColumnSquare d (fun r => v r i))≤2*(d:ℝ) := by
  have hu : (d:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have hs (r : Fin m) : |v r i^2-(d:ℝ)⁻¹|≤2 := by
    have hz : v r i^2 ≤ sqRadius (v r) := Finset.single_le_sum (fun j _ => sq_nonneg (v r j)) (Finset.mem_univ i)
    exact abs_le.mpr ⟨by linarith only [hu,sq_nonneg (v r i)],by linarith only [hz,hr r,(show 0≤(d:ℝ)⁻¹ by positivity)]⟩
  apply (sq_le_sq₀ (euclidean_nonneg _) (by positivity)).mp
  simp only [euclidean_sq,centeredColumnSquare,dotProduct,←sq]
  apply (Finset.sum_le_sum (g:=fun _ : Fin m => (2:ℝ)^2) fun r _ => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hs r) 2).trans
  have hm' : (m:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm
  simp;linarith

private theorem pin_polynomial_error (G B P : Mat m) (h y : Fin m → ℝ) :
    |h ⬝ᵥ (P *ᵥ (B *ᵥ y)-y)| ≤ |h ⬝ᵥ (G⁻¹ *ᵥ (B *ᵥ y)-y)|+
      euclidean h*(‖P-G⁻¹‖*(‖B‖*euclidean y)) := by
  let z := B *ᵥ y
  have he : P *ᵥ z-y=G⁻¹ *ᵥ z-y+(P-G⁻¹) *ᵥ z := by rw [sub_mulVec];abel
  change |h ⬝ᵥ (P *ᵥ z-y)| ≤ _
  rw [he,dotProduct_add]
  apply (abs_add_le ..).trans (add_le_add le_rfl ?_)
  apply (abs_dot_euclidean h _).trans
  exact mul_le_mul_of_nonneg_left ((euclidean_mulVec _ z).trans (mul_le_mul_of_nonneg_left
    (euclidean_mulVec B y) (norm_nonneg _))) (euclidean_nonneg _)

private theorem gramPin_rate : ∀ᶠ d : ℕ in atTop,
    4*columnCubicCut d*columnLinearCut d+
      (2*d:ℝ)*(((d:ℝ)⁻¹)^2*(8*columnUpdateCap d)) ≤ (d:ℝ)^(-(1/4):ℝ) := by
  have hh := (polynomialDegree.pow_div_dimension 2 (t:=1/24) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  filter_upwards [hh.eventually_le_const (by norm_num : (0:ℝ)<1/3236),eventually_ge_atTop (1:ℕ)] with d h hd
  have h1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hx : (0:ℝ)< d := zero_lt_one.trans_le h1
  have hc : (d:ℝ)^(-(3/8):ℝ)*(d:ℝ)^(1/12:ℝ)*(d:ℝ)^(1/4:ℝ)=((d:ℝ)^(1/24:ℝ))⁻¹ := by
    rw [←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_neg hx.le];norm_num
  have hl : ((d:ℝ)*(d:ℝ)⁻¹^2*Real.sqrt d)*(d:ℝ)^(1/4:ℝ)≤((d:ℝ)^(1/24:ℝ))⁻¹ := by
    rw [show (d:ℝ)*(d:ℝ)⁻¹^2=(d:ℝ)⁻¹ by field_simp,Real.sqrt_eq_rpow,
      ←Real.rpow_neg_one (d:ℝ),←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_neg hx.le]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  rw [Real.rpow_neg hx.le,←one_div ((d:ℝ)^(1/4:ℝ)),le_div_iff₀ (Real.rpow_pos_of_pos hx _)]
  unfold columnCubicCut columnLinearCut columnUpdateCap
  change (K d:ℝ)^2/(d:ℝ)^(1/24:ℝ)≤1/3236 at h
  rw [div_eq_mul_inv] at h
  nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (K d:ℝ)),congrArg (fun a : ℝ => a*(K d:ℝ)^2) hc,h]

/-- The centered pin of the polynomial Gram update for any capped measurable
family of erased weights, uniformly over physical coordinates. -/
theorem polynomial_gram_update_good {M : ℕ → ℕ}
    (W : (d : ℕ) → (Fin (M d) → Fin d → ℝ) → Fin (M d) → ℝ) (hW : ∀d,Measurable (W d))
    (ha : AdmissibleFamily 0 1 M (fun d => aspect d (M d))) (hdel : DeletedColumnWindow M) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
      let p := verticalDiagonalPolynomial (d:=d) (aspect d (M d))
      let y := erasedColumnWeight (W d) (columnUpdateCap d) v i
      let B := offdiagGram (erasePhysicalPair v i i)
      |centeredColumnSquare d (fun r => v r i) ⬝ᵥ (aeval (offdiagGram v) p *ᵥ (B *ᵥ y)-y)|≤(d:ℝ)^(-(1/4):ℝ)) := by
  let p := fun d => verticalDiagonalPolynomial (d:=d) (aspect d (M d))
  have hw : GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => feedbackWindow (aspect d (M d)) v) := by
    apply feedback_good_of_rate (feedback_rate_square 4)
    filter_upwards [ha.aspect_range,eventually_offdiagGram_window_failure_le] with d hg hh
    exact hh _ _ (by unfold aspect;ring) hg.1 hg.2
  have hi := inverse_column_update_probability ha hdel W hW
  apply (hi.and (hw.and (hdel.and (tight_radius_good ha)))).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,eventually_ge_atTop (1:ℕ),gramPin_rate,
    SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num)]
    with d hg hm hd hrate hp v hv
  intro i
  let G := offdiagGram v
  let B := offdiagGram (erasePhysicalPair v i i)
  let P := aeval G (p d)
  let y := erasedColumnWeight (W d) (columnUpdateCap d) v i
  let h := centeredColumnSquare d (fun r => v r i)
  have hP : ‖P-G⁻¹‖≤((d:ℝ)⁻¹)^2 := by
    rw [norm_sub_rev]
    simpa only [p,P,G,verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using hp (M d) 0 _ v hg.1 hg.2 hv.2.1
  have hy : euclidean y≤ columnUpdateCap d := by
    apply (sq_le_sq₀ (euclidean_nonneg _) (by dsimp [columnUpdateCap];positivity)).mp
    rw [euclidean_sq]
    exact erasedWeight_energy _ _ _ _
  have hh : euclidean h≤2*(d:ℝ) := squareColumn_norm hd hm.2.1 v (fun r => by
    have hrad := (abs_le.mp (hv.2.2.2 r)).2
    have h1 : 1≤(d:ℝ)^(1/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
    linarith only [hrad,inv_le_one_of_one_le₀ h1]) i
  have hB := (hv.2.2.1 i).2.2
  apply (pin_polynomial_error G B P h y).trans ((add_le_add (hv.1 i) ?_).trans hrate)
  exact mul_le_mul hh (mul_le_mul hP (mul_le_mul hB hy (euclidean_nonneg _) (by norm_num))
    (mul_nonneg (norm_nonneg _) (euclidean_nonneg _)) (by positivity)) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (euclidean_nonneg _))) (by positivity)

/-- The difference between the actual, restored diagonal and its forcing-only
replacement has vanishing quadratic-form radius even after the Schur filter. -/
theorem gram_update_diagonal_probability {M : ℕ → ℕ} (H : ℕ → FramedCombination)
    (ha : AdmissibleFamily 0 1 M (fun d => aspect d (M d))) (hdel : DeletedColumnWindow M) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) =>
      let γ := aspect d (M d)
      QFBound (restoredTrialDiagonal v γ (H d)-forcingRestoredTrialDiagonal v γ (H d))
        (4*(d:ℝ)^(-(1/12):ℝ))) := by
  let p := fun d => verticalDiagonalPolynomial (d:=d) (aspect d (M d))
  let W := fun d => directSourceWeight (d:=d) (m:=M d) (H d) (p d)
  have hu := polynomial_gram_update_good W (fun d => directWeight_measurable _ _) ha hdel
  apply (hu.and (feedback_centered_kernel_gate ha)).mono
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hg hd v hv
  dsimp only
  rw [restored_sub_forcing]
  exact filter_erased_bound hd v (by linarith only [hg.1]) (by linarith only [hg.2]) _ _ hv.1 hv.2

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `source_difference` -/

section

/-! # The physical Schur pin of the horizontal source difference -/

open Matrix Filter Topology MeasureTheory Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram
  PolynomialDiagonal PhysicalColumnLeverage MPInverse
local notation "K" => polynomialDegree
variable {d m : ℕ}

noncomputable def deletedInverseSourceWeight (H : FramedCombination) (v : Fin m → Fin d → ℝ) :=
  (offdiagGram v)⁻¹ *ᵥ constraintMap v (evaluateFramed v H)

private theorem deletedWeight_measurable (H : FramedCombination) :
    Measurable (deletedInverseSourceWeight (d:=d) (m:=m) H) := by
  apply Measurable.of_eval
  intro r
  simp only [deletedInverseSourceWeight,mulVec,dotProduct]
  apply Finset.measurable_fun_sum
  intro s _
  apply (RadialRowDecoupling.measurable_split_offdiagGram_inv_entry r s).mul
  apply Continuous.measurable
  apply IsPolyFn.continuous
  simp only [constraintMap_apply,dotProduct,mulVec]
  apply IsPolyFn.sum
  intro a _
  apply (IsPolyFn.coord s a).mul
  exact IsPolyFn.sum _ fun b _ => (evaluateFramed_isPolyFn H a b).mul (IsPolyFn.coord s b)

/-- Erase the tested coordinate, evaluate the actual horizontal source there,
and use the same deterministic weight cap as in the independent pin estimate. -/
noncomputable def cappedErasedColumnSource (H : FramedCombination) (v : Fin m → Fin d → ℝ) (i : Fin d) : Mat d :=
  let Z := erasePhysicalPair v i i
  let y := deletedInverseSourceWeight H Z
  if y ⬝ᵥ y ≤ (columnUpdateCap d)^2 then evaluateFramed Z H else 0

/-- The remaining pin is the centered physical coordinate measured against the
change in the input source under the actual, full-sample polynomial receiver. -/
noncomputable def columnSourceDifferencePin (H : FramedCombination) (p : ℝ[X]) (v : Fin m → Fin d → ℝ) (i : Fin d) :=
  let P := aeval (offdiagGram v) p
  let X := evaluateFramed v H-cappedErasedColumnSource H v i
  columnPin d (P *ᵥ constraintMap v X) (fun r => v r i)

noncomputable def columnSourceDifferenceDiagonal (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) : Mat d :=
  let p := verticalDiagonalPolynomial (d:=d) γ
  diagonal (diagonalFilter v γ p (centerPin (columnSourceDifferencePin H p v)))

private theorem capped_source_measure (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m → Fin d → ℝ) (i : Fin d) (hu : IsUnit (offdiagGram (erasePhysicalPair v i i)).det) :
    constraintMap v (cappedErasedColumnSource H v i)=offdiagGram (erasePhysicalPair v i i) *ᵥ
      erasedColumnWeight (deletedInverseSourceWeight H) (columnUpdateCap d) v i := by
  simp only [cappedErasedColumnSource,erasedColumnWeight]
  split_ifs
  · rw [horizontal_constraint_erased_eq H hH v i,deletedInverseSourceWeight,mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec]
  · simp

private theorem pin_eq_dot (y x : Fin m → ℝ) : columnPin d y x=centeredColumnSquare d x ⬝ᵥ y := by
  rw [columnPin_eq];rfl

private noncomputable def filteredPins (v : Fin m → Fin d → ℝ) (γ : ℝ) (p : ℝ[X]) (y : Fin d → ℝ) :=
  diagonal (diagonalFilter v γ p (centerPin y))

private theorem filtered_add (v : Fin m → Fin d → ℝ) (γ : ℝ) (p : ℝ[X]) (x y : Fin d → ℝ) :
    filteredPins v γ p (x+y)=filteredPins v γ p x+filteredPins v γ p y := by
  have he : centerPin (x+y)=centerPin x+centerPin y := by
    ext i
    simp only [centerPin,Pi.add_apply,Finset.sum_add_distrib,add_div]
    ring
  simp only [filteredPins,he,diagonalFilter,Matrix.mulVec_add,smul_add]
  rw [show (1-γ) • centerPin x+(1-γ) • centerPin y-
      ((1-γ)^2 • (centeredPolynomialKernel v γ p *ᵥ centerPin x)+(1-γ)^2 • (centeredPolynomialKernel v γ p *ᵥ centerPin y)) =
      ((1-γ) • centerPin x-(1-γ)^2 • (centeredPolynomialKernel v γ p *ᵥ centerPin x))+
      ((1-γ) • centerPin y-(1-γ)^2 • (centeredPolynomialKernel v γ p *ᵥ centerPin y)) by abel]
  exact (Matrix.diagonal_add _ _).symm

private theorem trial_difference_eq (hd : 0< d) (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (hu : ∀i,IsUnit (offdiagGram (erasePhysicalPair v i i)).det) :
    let p := verticalDiagonalPolynomial (d:=d) γ
    let W := deletedInverseSourceWeight (d:=d) (m:=m) H
    let e := erasedPin W (columnUpdateCap d) v
    let t := fun i =>
      let B := offdiagGram (erasePhysicalPair v i i)
      let y := erasedColumnWeight W (columnUpdateCap d) v i
      centeredColumnSquare d (fun r => v r i) ⬝ᵥ (aeval (offdiagGram v) p *ᵥ (B *ᵥ y)-y)
    diagonal (trialCoordinates v γ p (directSourceWeight H p v))-columnSourceDifferenceDiagonal v γ H =
      filteredPins v γ p e + filteredPins v γ p t := by
  intro p W e t
  let q := fun i => columnPin d (directSourceWeight H p v) (fun r => v r i)
  let z := columnSourceDifferencePin H p v
  have hz : q-z=e+t := by
    ext i
    simp only [q,z,e,t,columnSourceDifferencePin,erasedPin,Pi.sub_apply,Pi.add_apply,pin_eq_dot,
      directSourceWeight,map_sub,mulVec_sub,dotProduct_sub,capped_source_measure H hH v i (hu i),W]
    abel
  change diagonal (diagonalFilter v γ p ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ directSourceWeight H p v))-
    filteredPins v γ p z=_
  rw [actual_coordinates_centered_pins hd]
  change filteredPins v γ p q-filteredPins v γ p z=_
  rw [←filtered_add,←hz]
  simp only [filteredPins,centerPin_sub,diagonalFilter_sub,Matrix.diagonal_sub]
  rfl

theorem trial_column_source_difference_probability {M : ℕ → ℕ} (H : ℕ → FramedCombination)
    (hH : ∀ᶠ d in atTop,H d∈horizontalSpace)
    (ha : AdmissibleFamily 0 1 M (fun d => aspect d (M d))) (hdel : DeletedColumnWindow M) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) =>
      let γ := aspect d (M d)
      let p := verticalDiagonalPolynomial (d:=d) γ
      QFBound (diagonal (trialCoordinates v γ p (directSourceWeight (H d) p v))-columnSourceDifferenceDiagonal v γ (H d))
        (8*(d:ℝ)^(-(1/12):ℝ))) := by
  let W := fun d => deletedInverseSourceWeight (d:=d) (m:=M d) (H d)
  have hW d : Measurable (W d) := deletedWeight_measurable _
  apply ((erased_weight_pin_probability W hW).and ((polynomial_gram_update_good W hW ha hdel).and
    (hdel.and (feedback_centered_kernel_gate ha)))).mono
  filter_upwards [ha.aspect_range,hH,eventually_ge_atTop (1:ℕ)] with d hg hH hd v hv
  dsimp only
  rw [trial_difference_eq hd _ hH v _ (fun i => (hv.2.2.1 i).1)]
  have hf := filter_erased_bound hd v (by linarith only [hg.1]) (by linarith only [hg.2]) _ _ hv.1 hv.2.2.2
  have hf' := filter_erased_bound hd v (by linarith only [hg.1]) (by linarith only [hg.2]) _ _ hv.2.1 hv.2.2.2
  exact (hf.add hf').mono (by ring_nf;exact le_rfl)

theorem restored_column_source_difference_probability {M : ℕ → ℕ} (H : ℕ → FramedCombination)
    (hH : ∀ᶠ d in atTop,H d∈horizontalSpace)
    (ha : AdmissibleFamily 0 1 M (fun d => aspect d (M d))) (hdel : DeletedColumnWindow M) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) =>
      let γ := aspect d (M d)
      QFBound (restoredTrialDiagonal v γ (H d)-columnSourceDifferenceDiagonal v γ (H d))
        (12*(d:ℝ)^(-(1/12):ℝ))) := by
  apply ((trial_diagonal_sub_restored_probability H ha).and
    (trial_column_source_difference_probability H hH ha hdel)).mono
  filter_upwards with d v hv
  dsimp only at hv ⊢
  have h := hv.2.sub hv.1
  convert h using 1
  · abel
  · ring

theorem columnSourceDifferenceRadius_small : (fun d : ℕ => 12*(d:ℝ)^(-(1/12):ℝ))=o[atTop] inverseDegreeCube K := by
  convert (polynomialDegree.pow_div_dimension 0 (t:=1/12) (by norm_num)).const_mul_left (12:ℝ) using 1
  ext d
  simp [Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv]

end EllipsoidFitting.Quantitative.polynomialWitness

end
