import roadmap.critical_intermediate_column_fluctuation

/-! Control of the physical-column pins for the full Gram inverse and
the long polynomial used by the actual diagonal trial. -/
open Filter Topology MeasureTheory Matrix Polynomial
open scoped Classical BigOperators NNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof Quantitative.polynomialWitness
  PhysicalColumnLeverage CompressedLiftGram CompressedLiftGram.PolynomialDiagonal
  VerticalLongFiniteCoefficients MPInverse RadialRowDecoupling RadialGaussianStein
open private pin_calibration from roadmap.critical_intermediate_deleted_pin
open private weight_measurable from graph.polynomial.vertical.column_influence
open private row_energy_of_op from proof.polynomial.vertical.column.source_difference
open private pin_restore_gram from proof.polynomial.vertical.column.centered
open private near_trial_gates source_energy_good_at from roadmap.critical_window_construction

private theorem masked_mean_weight_measurable {d m : ℕ} (H : FramedCombination) (i : Fin d) :
    Measurable (fun v : Fin m→ Fin d→ℝ => (offdiagGram v)⁻¹ *ᵥ singleColumnMean H v i) := by
  have h (x : Fin m→ℝ) : Measurable (fun v : Fin m→ Fin d→ℝ => deletedConditionalWeight H v i x) := by
    let F := fun (p : (Fin m→ Fin d→ℝ)×(Fin m→ℝ)) => deletedConditionalWeight H p.1 i p.2
    let g := fun v : Fin m→ Fin d→ℝ => (v,x)
    have hF : Measurable F := weight_measurable H i
    have hg : Measurable g := measurable_id.prodMk measurable_const
    change Measurable (F ∘ g)
    exact hF.comp hg
  unfold singleColumnMean
  simp only [mulVec_add,mulVec_smul,mulVec_sum,mulVec_sub]
  change Measurable (fun v => deletedConditionalWeight H v i 0 + (d:ℝ)⁻¹ •
    ∑a : Fin m,(deletedConditionalWeight H v i (Pi.single a 1)-deletedConditionalWeight H v i 0))
  have hs : Measurable (fun v : Fin m→ Fin d→ℝ => ∑a : Fin m,
      (deletedConditionalWeight H v i (Pi.single a 1)-deletedConditionalWeight H v i 0)) :=
    Finset.measurable_fun_sum _ (fun a _ => (h (Pi.single a 1)).sub (h 0))
  exact (h 0).add (hs.const_smul ((d:ℝ)⁻¹))

private def columnTestConstant : ℝ := (13824*8^3*(2*40000):ℝ)^8+(8*8*(2*40000):ℝ)^8+48^12

private theorem single_mean_test {d m : ℕ} (hd : 1≤ d) (hm : m≤ d^2) (H : FramedCombination) (i : Fin d) :
    gaussianSample d m (columnUpdateFailure (fun v => (offdiagGram v)⁻¹ *ᵥ singleColumnMean H v i)
      ((d:ℝ)^(3/5:ℝ)) (columnCubicCut d) ((d:ℝ)^(1/4:ℝ)) i) ≤ ENNReal.ofReal (columnTestConstant/(d:ℝ)^2) := by
  have hx : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hc : columnCubicCut d^16=((d:ℝ)^6)⁻¹ := by
    unfold columnCubicCut
    rw [←Real.rpow_mul_natCast hx.le,show (-(3/8):ℝ)*(16:ℕ)= -6 by norm_num,Real.rpow_neg hx.le,Real.rpow_ofNat]
  have hm' : (m:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm
  have h1 (a : ℝ) (ha : 0≤ a) : (a/(d:ℝ)^3*((m:ℝ)*2*40000))^8/columnCubicCut d^16 ≤
      (a*(2*40000))^8/(d:ℝ)^2 := by
    rw [hc]
    calc _ ≤ (a/(d:ℝ)^3*((d:ℝ)^2*2*40000))^8/((d:ℝ)^6)⁻¹ := by gcongr
         _ = _ := by field_simp
  have he : (2*12/(d:ℝ)*(2*((d:ℝ)^(3/5:ℝ))^2))^12/((d:ℝ)^(1/4:ℝ))^24 ≤ 48^12/(d:ℝ)^2 := by
    have h1 : 2*12/(d:ℝ)*(2*((d:ℝ)^(3/5:ℝ))^2)=48*(d:ℝ)^(1/5:ℝ) := by
      rw [←Real.rpow_mul_natCast hx.le]
      rw [show (1/5:ℝ)=3/5*(2:ℕ)-1 by norm_num,Real.rpow_sub hx,Real.rpow_one]
      ring
    rw [h1,mul_pow,←Real.rpow_mul_natCast hx.le,←Real.rpow_mul_natCast hx.le,mul_div_assoc,
      ←Real.rpow_sub hx,show (48:ℝ)^12/(d:ℝ)^2=48^12*(d:ℝ)^(-2:ℝ) by rw [Real.rpow_neg hx.le,Real.rpow_two,div_eq_mul_inv]]
    gcongr
    · exact_mod_cast hd
    · norm_num
  apply (single_update_tail _ (masked_mean_weight_measurable H i) _ (Real.rpow_pos_of_pos hx _)
    (Real.rpow_pos_of_pos hx _) i).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (add_le_add (add_le_add (h1 _ (by positivity)) (h1 _ (by positivity))) he).trans_eq (by dsimp only [columnTestConstant];ring)

private theorem mean_tests_good {M : ℕ→ℕ} (ha : AdmissibleFamily 0 1 M (fun d=>aspect d (M d))) (H : ℕ→ FramedCombination) :
    GaussianSampleGood (fun d (v : Fin (M d)→ Fin d→ℝ) => ∀i,
      v∉columnUpdateFailure (fun Z => (offdiagGram Z)⁻¹ *ᵥ singleColumnMean (H d) Z i)
        ((d:ℝ)^(3/5:ℝ)) (columnCubicCut d) ((d:ℝ)^(1/4:ℝ)) i) := by
  have hl := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul columnTestConstant
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hl)
  filter_upwards [feedback_dimensions ha,eventually_ge_atTop (1:ℕ)] with d hm hd
  let S := fun i : Fin d => columnUpdateFailure (m:=M d) (fun Z => (offdiagGram Z)⁻¹ *ᵥ singleColumnMean (H d) Z i)
    ((d:ℝ)^(3/5:ℝ)) (columnCubicCut d) ((d:ℝ)^(1/4:ℝ)) i
  have hsub : {v | ¬∀i,v∉S i} ⊆ ⋃i,S i := by intro v h;push Not at h;exact Set.mem_iUnion.mpr h
  apply (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  apply (Finset.sum_le_sum fun i _ => single_mean_test hd hm.2.1 (H d) i).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←ENNReal.ofReal_natCast,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  change (d:ℝ)*(columnTestConstant/(d:ℝ)^2) = columnTestConstant*(d:ℝ)⁻¹
  field_simp

private theorem mean_cap_room {ε : ℝ} (hu : ε<1/2) (hκ : exponent ε≤1/45) :
    ∀ᶠ d : ℕ in atTop, 600*(Real.sqrt d*(degree ε d:ℝ)^2) ≤ (d:ℝ)^(3/5:ℝ) := by
  have hl := (tendsto_rpow_atTop (by norm_num : 0 < (1/18:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually_ge_atTop 2400,eventually_ge_atTop (1:ℕ)] with d hh hd
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  change 2400 ≤ (d:ℝ)^(1/18:ℝ) at hh
  have hk : (degree ε d:ℝ)^2≤4*(d:ℝ)^(2/45:ℝ) := calc
    _ ≤ (2*(d:ℝ)^exponent ε)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_bounds hu hd).2 _
    _ ≤ _ := by rw [mul_pow,←Real.rpow_mul_natCast hd0.le];norm_num;gcongr;exact_mod_cast hd;linarith only [hκ]
  rw [Real.sqrt_eq_rpow]
  calc _ ≤ 600*((d:ℝ)^(1/2:ℝ)*(4*(d:ℝ)^(2/45:ℝ))) := by gcongr
       _ = 2400*((d:ℝ)^(1/2:ℝ)*(d:ℝ)^(2/45:ℝ)) := by ring
       _ ≤ (d:ℝ)^(1/18:ℝ)*((d:ℝ)^(1/2:ℝ)*(d:ℝ)^(2/45:ℝ)) := by gcongr
       _ = _ := by rw [←Real.rpow_add hd0,←Real.rpow_add hd0];norm_num


private theorem cross_fluctuation_bound {d m : ℕ} (v : Fin m→ Fin d→ℝ) (i : Fin d) {γ : ℝ}
    (hg : 1/4≤γ) (hu : γ≤3/4) (hW : feedbackWindow γ v) (z : Fin m→ℝ) :
    euclidean ((erasedCross v i)ᵀ *ᵥ ((offdiagGram v)⁻¹ *ᵥ z)) ≤ 200*euclidean z := by
  apply (erasedCross_transpose_euclidean_le _ _ _).trans
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num : (0:ℝ)≤200) (euclidean_nonneg _))).mp
  apply (HorizontalJoin.ShortTrees.opNorm_sq_le_frobInner _).trans
  apply (offdiagLift_mulVec_frob_le_of_mp_window v hg hu hW _ z).trans
  rw [←euclidean_sq,mul_pow]
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_inverse_le_of_mp_window hg hu hW) 2
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ)≤4)) (sq_nonneg _)).trans_eq (by ring)

private theorem calibrated_pin_comparison {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hκ : exponent ε≤1/45) {M : ℕ→ℕ} {c : ℕ→ℕ→ℝ} (fam : IsCalibratedHorizontalFamily hε hu M c) :
    GaussianSampleGood (fun d (v : Fin (M d)→ Fin d→ℝ) => ∀i,
      let H := source ε c (witness hε hu).size d
      let b := constraintMap v (evaluateFramed v H)
      let p := verticalDiagonalPolynomial (d:=d) (aspect d (M d))
      let h := centeredColumnSquare d (fun r => v r i)
      let Z := erasePhysicalPair v i i
      |h ⬝ᵥ (aeval (offdiagGram v) p *ᵥ b)- h ⬝ᵥ deletedConditionalWeight H Z i (fun r=>v r i)|≤1000*(d:ℝ)^(-(5/72):ℝ)) := by
  obtain ⟨ha,hc,hv,hdel⟩ := pin_calibration hε hu fam
  let Hf := source ε c (witness hε hu).size
  apply (((((mean_tests_good ha Hf).and (calibrated_column_measurement_fluctuation hε hu hκ fam)).and
    (hdel.and (tight_radius_good ha))).and ((near_trial_gates ha).and
      (source_energy_good_at c _ (degree ε) (degree_tendsto hu) hc hv)))).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,eventually_ge_atTop (1:ℕ),(degree_tendsto hu).eventually_ge_atTop 1,
    SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num),mean_cap_room hu hκ]
    with d hg hm hd hk hp hcap v ev i
  let H := Hf d
  let Z := erasePhysicalPair v i i
  let X := evaluateFramed v H
  let b := constraintMap v X
  let G := offdiagGram v
  let B := offdiagGram Z
  let E := erasedCross v i
  let a := singleColumnMean H v i
  let h := centeredColumnSquare d (fun r => v r i)
  let P := aeval G (verticalDiagonalPolynomial (d:=d) (aspect d (M d)))
  let T := (d:ℝ)^(11/36:ℝ)
  let U := (d:ℝ)^(3/5:ℝ)
  let R := Real.sqrt d*(degree ε d:ℝ)^2
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hk1 : (1:ℝ)≤ degree ε d := by exact_mod_cast hk
  have hTR : T≤ R := by
    dsimp only [T,R]
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (11/36:ℝ)≤1/2)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk1))
  have hx : offdiagProjection d X=X := by
    apply offdiagProjection_eq_self_of_diag_zero;intro j
    simp only [X,evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,Matrix.smul_apply,
      FramedShape.matrix_diag_eq_zero,smul_zero,Finset.sum_const_zero]
  have hW := ev.2.1.1
  have hb : euclidean b≤2*R := by
    apply (sq_le_sq₀ (euclidean_nonneg _) (by dsimp only [R];positivity)).mp
    rw [euclidean_sq]
    have he := (constraintMap_energy_le_frob_of_mp_window v hg.1 hg.2 hW X hx).trans
      (mul_le_mul_of_nonneg_left ev.2.2 (by norm_num : (0:ℝ)≤4))
    simpa only [R,mul_pow,Real.sq_sqrt (Nat.cast_nonneg d),←pow_mul,Nat.reduceMul,show (2:ℝ)^2=4 by norm_num] using he
  have hfl : euclidean (b-a) ≤ T := ev.1.1.2 i
  have hB := ev.1.2.1 i
  have hrad (r) : sqRadius (v r)≤2 := by
    have hr := (abs_le.mp (ev.1.2.2 r)).2
    have h1 : 1≤(d:ℝ)^(1/3:ℝ) := Real.one_le_rpow hd1 (by norm_num)
    linarith only [hr,inv_le_one_of_one_le₀ h1]
  have hz : rowEnergiesWithin Z 2 := by
    intro r
    apply le_trans _ (hrad r)
    apply Finset.sum_le_sum;intro j _
    by_cases hj : j=i <;> simp [Z,erasePhysicalPair,hj,sq_nonneg]
  have haa : euclidean a ≤ 3*R := by
    have ha' := euclidean_sub b (b-a)
    rw [sub_sub_cancel] at ha'
    linarith only [ha',hfl,hTR,hb]
  have hA : ‖B⁻¹‖≤200 := hB.2.1
  have hweight : euclidean (B⁻¹ *ᵥ a) ≤ U := calc
    _ ≤ ‖B⁻¹‖*euclidean a := euclidean_mulVec _ _
    _ ≤ 200*(3*R) := mul_le_mul hA haa (euclidean_nonneg _) (by norm_num)
    _ ≤ _ := by linarith only [hcap]
  have heq (x : Fin (M d)→ℝ) : restoredMeasurement H Z i x=restoredMeasurement H v i x := by
    have he : restoreColumn Z i x=restoreColumn v i x := by ext r j;by_cases hj : j=i <;> simp [Z,restoreColumn,erasePhysicalPair,hj]
    simp only [restoredMeasurement,he]
  have hmZ : singleColumnMean H Z i=a := by simp only [singleColumnMean,a,heq]
  let W := fun z : Fin (M d)→ Fin d→ℝ => (offdiagGram z)⁻¹ *ᵥ singleColumnMean H z i
  have hw : erasedColumnWeight W U v i=B⁻¹ *ᵥ a := by
    have hi := pow_le_pow_left₀ (euclidean_nonneg _) hweight 2
    rw [euclidean_sq] at hi
    change (if W Z ⬝ᵥ W Z≤ U^2 then W Z else 0)=_
    simp only [W,hmZ,B,ite_eq_left hi]
  have htest := ev.1.1.1 i
  change ¬(rowEnergiesWithin B⁻¹ 40000 ∧ rowEnergiesWithin Z 2 ∧
    (2*columnCubicCut d < euclidean (Eᵀ *ᵥ (B⁻¹ *ᵥ h)) ∨
      (d:ℝ)^(1/4:ℝ)< euclidean (Eᵀ *ᵥ erasedColumnWeight W U v i))) at htest
  obtain ⟨hcu,hli⟩ := not_or.mp (fun he => htest ⟨row_energy_of_op _ hA,hz,he⟩)
  rw [hw] at hli
  have hI := isUnit_det_of_mp_window hg.1 hg.2 hW
  have hrowA : euclidean (Eᵀ *ᵥ (G⁻¹ *ᵥ a))≤ T :=
    (cross_inverse_contract G B E hI hB.1 (offdiagGram_posSemidef Z) (offdiagGram_eq_singleColumn_update v i) a).trans
      ((le_of_not_gt hli).trans (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)))
  have hrowD : euclidean (Eᵀ *ᵥ (G⁻¹ *ᵥ (b-a)))≤200*T :=
    (cross_fluctuation_bound v i hg.1 hg.2 hW _).trans (mul_le_mul_of_nonneg_left hfl (by norm_num))
  have hrow : euclidean (Eᵀ *ᵥ (G⁻¹ *ᵥ b))≤201*T := by
    have he : Eᵀ *ᵥ (G⁻¹ *ᵥ b) = (Eᵀ *ᵥ (G⁻¹ *ᵥ (b-a)))+(Eᵀ *ᵥ (G⁻¹ *ᵥ a)) := by simp only [mulVec_sub,sub_add_cancel]
    rw [he]
    apply (show euclidean _ ≤ euclidean _+euclidean _ from norm_add_le
      (WithLp.toLp 2 (Eᵀ *ᵥ (G⁻¹ *ᵥ (b-a)))) (WithLp.toLp 2 (Eᵀ *ᵥ (G⁻¹ *ᵥ a)))).trans
    linarith only [hrowA,hrowD]
  have hsw : |h ⬝ᵥ (G⁻¹ *ᵥ b)-h ⬝ᵥ (B⁻¹ *ᵥ b)|≤804*(d:ℝ)^(-(5/72):ℝ) := by
    apply (pin_restore_gram G B E hI hB.1 (offdiagGram_isSymm Z) (offdiagGram_eq_singleColumn_update v i) h b).trans
    calc
      _ ≤ 2*(2*columnCubicCut d)*(201*T) := mul_le_mul (mul_le_mul_of_nonneg_left (le_of_not_gt hcu) (by norm_num))
        hrow (euclidean_nonneg _) (by dsimp only [columnCubicCut];positivity)
      _ = 804*((d:ℝ)^(-(3/8):ℝ)*(d:ℝ)^(11/36:ℝ)) := by dsimp only [columnCubicCut,T];ring
      _ = _ := by rw [←Real.rpow_add hd0];norm_num
  have hP : ‖P-G⁻¹‖≤((d:ℝ)⁻¹)^2 := by
    rw [norm_sub_rev]
    simpa only [P,G,verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using hp (M d) 0 _ v hg.1 hg.2 hW
  have hpb : euclidean b≤ U := by
    have hr : 0≤ R := by dsimp only [R];positivity
    linarith only [hb,hcap,hr]
  have hpoly : |h ⬝ᵥ (P *ᵥ b)-h ⬝ᵥ (G⁻¹ *ᵥ b)|≤2*(d:ℝ)^(-(5/72):ℝ) := by
    rw [←dotProduct_sub,←sub_mulVec]
    apply (abs_dot_euclidean h _).trans ((mul_le_mul_of_nonneg_left (euclidean_mulVec _ b) (euclidean_nonneg h)).trans ?_)
    have hh : euclidean h ≤ 2*(d:ℝ) := squareColumn_norm hd hm.2.1 v hrad i
    calc
      _ ≤ (2*(d:ℝ))*(((d:ℝ)⁻¹)^2*U) := mul_le_mul hh (mul_le_mul hP hpb (euclidean_nonneg _) (by positivity)) (by positivity [euclidean_nonneg b]) (by positivity)
      _ = 2*((d:ℝ)^(-1:ℝ)*(d:ℝ)^(3/5:ℝ)) := by rw [Real.rpow_neg_one];dsimp only [U];field_simp
      _ ≤ _ := by rw [←Real.rpow_add hd0];gcongr;norm_num
  have hZ : deletedConditionalWeight H Z i (fun r=>v r i)=B⁻¹ *ᵥ b := by
    unfold deletedConditionalWeight
    rw [heq]
    simp only [restoredMeasurement,restoreColumn_actual,b,X,B]
  change |h ⬝ᵥ (P *ᵥ b)-h ⬝ᵥ deletedConditionalWeight H Z i (fun r=>v r i)|≤_
  rw [hZ]
  have hn : 0≤(d:ℝ)^(-(5/72):ℝ) := by positivity
  linarith only [abs_sub_le (h ⬝ᵥ (P *ᵥ b)) (h ⬝ᵥ (G⁻¹ *ᵥ b)) (h ⬝ᵥ (B⁻¹ *ᵥ b)),hpoly,hsw,hn]


/-- The pin of the actual long polynomial diagonal trial on both samples
is uniformly O(d^(-5/72)), strictly smaller than the slack d^(-1/15). -/
theorem calibrated_direct_trial_pin {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hκ : exponent ε≤1/45) {M : ℕ→ℕ} {c : ℕ→ℕ→ℝ} (fam : IsCalibratedHorizontalFamily hε hu M c) :
    GaussianSampleGood (fun d (v : Fin (M d)→ Fin d→ℝ) => ∀i,
      |directTrialPin (source ε c (witness hε hu).size d) (aspect d (M d)) v i| ≤
        308000000*(d:ℝ)^(-(5/72):ℝ)) := by
  apply ((calibrated_pin_comparison hε hu hκ fam).and (calibrated_restored_source_deleted_pin hε hu fam hκ)).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v ev i
  let H := source ε c (witness hε hu).size d
  let p := verticalDiagonalPolynomial (d:=d) (aspect d (M d))
  let z := fun j => columnPin d (directSourceWeight H p v) (fun r => v r j)
  let q := fun j => centeredColumnSquare d (fun r => v r j) ⬝ᵥ
    deletedConditionalWeight H (erasePhysicalPair v j j) j (fun r => v r j)
  let R := (d:ℝ)^(-(5/72):ℝ)
  have hq (j) : |(z-q) j|≤1000*R := by
    simpa only [z,q,directSourceWeight,columnPin_eq,centeredColumnSquare,Pi.sub_apply,dotProduct,H,p,R] using ev.1 j
  have hh := center_pin_bound hd (z-q) _ hq i
  rw [centerPin_sub,Pi.sub_apply] at hh
  have hpow : (d:ℝ)^(-(1/12):ℝ)≤ R := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)
  have hb : |centerPin q i| ≤ 307456200*R := (ev.2 i).trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  simp only [directTrialPin,actual_coordinates_centered_pins hd]
  change |centerPin z i| ≤ 308000000*R
  have hn : 0≤ R := by dsimp only [R];positivity
  have h := abs_add_le (centerPin z i-centerPin q i) (centerPin q i)
  rw [sub_add_cancel] at h
  linarith only [h,hh,hb,hn]

end EllipsoidFitting.Roadmap.VerticalPolynomial
