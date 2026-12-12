import roadmap.critical_intermediate_scalar_constant
import roadmap.critical_intermediate_raw_forcing
import roadmap.critical_intermediate_stem_boundary

/-! # The inverse Gram scalar of the short native receiver

The scalar Jacobi recurrence has roots `-1` and `-γ`. The explicit source
coefficient in the receiver cancels the initial value exactly. The forcing
and measured terminals are summed backwards from two small boundary stems.
-/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness CompressedLiftGram CompressedLiftGram.PolynomialDiagonal
  HorizontalMPEvolution VerticalRawEvaluation VerticalLongFiniteCoefficients MPInverse
  MPForcedRecurrence WrapTelescope FreshBoundaryCovariance VerticalLongNormalOccupied JacobiKernel

private theorem signed_mode_bound (w : ℕ → ℝ) {γ E D : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 3/4) (T : ℕ)
    (hE : 0 ≤ E) (ht : |w T| ≤ D) (ht' : |w (T+1)| ≤ D)
    (hf : ∀ j < T, |w (j+2)+(1+γ)*w (j+1)+γ*w j| ≤ E) :
    |(∑ l ∈ Finset.range T, (-1:ℝ)^l*w (l+1)) + ((1-γ)⁻¹*γ)*w 0| ≤
      4*((T:ℝ)*((T:ℝ)*E+2*D)+D) := by
  let b := fun j => w (j+1)+γ*w j
  have hstep (j : ℕ) (hj : j < T) : |b (j+1)+b j| ≤ E := by
    rw [show b (j+1)+b j = w (j+2)+(1+γ)*w (j+1)+γ*w j by dsimp [b];ring]
    exact hf j hj
  have hwalk (j n : ℕ) (hn : j+n ≤ T) : |b j| ≤ (n:ℝ)*E+|b (j+n)| := by
    induction n generalizing j with
    | zero => simp
    | succ n ih =>
      have hb := abs_sub (b (j+1)+b j) (b (j+1))
      rw [add_sub_cancel_left] at hb
      have hi := ih (j+1) (by omega)
      rw [show j+1+n=j+(n+1) by omega] at hi
      push_cast
      linarith only [hb,hi,hstep j (by omega)]
  have hlast : |b T| ≤ 2*D := by
    dsimp [b]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg hγ]
    linarith only [ht',mul_le_mul (by linarith : γ ≤ 1) ht (abs_nonneg _) zero_le_one]
  have hb (j : ℕ) (hj : j ≤ T) : |b j| ≤ (T:ℝ)*E+2*D := by
    have hw := hwalk j (T-j) (by omega)
    rw [show j+(T-j)=T by omega] at hw
    have hn : ((T-j:ℕ):ℝ) ≤ T := by exact_mod_cast Nat.sub_le T j
    exact hw.trans (add_le_add (mul_le_mul_of_nonneg_right hn hE) hlast)
  have hid (n : ℕ) : (1-γ)*((∑ l ∈ Finset.range n,(-1:ℝ)^l*w (l+1))+((1-γ)⁻¹*γ)*w 0) =
      (∑ l ∈ Finset.range n,(-1:ℝ)^l*b l) + (-1:ℝ)^n*γ*w n := by
    induction n with
    | zero => simp; field_simp [show 1-γ≠0 by linarith]
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,pow_succ]
      dsimp only [b]
      dsimp only [b] at ih
      linarith only [ih]
  have hsum : |∑ l ∈ Finset.range T, (-1:ℝ)^l*b l| ≤ (T:ℝ)*((T:ℝ)*E+2*D) := (Finset.abs_sum_le_sum_abs (fun l => (-1:ℝ)^l*b l) (Finset.range T)).trans
    ((Finset.sum_le_sum (g:=fun _ => (T:ℝ)*E+2*D) (fun l hl => by
      rw [abs_mul,abs_neg_one_pow,one_mul];exact hb l (Finset.mem_range.mp hl).le)).trans_eq (by simp;ring))
  have he := congrArg abs (hid T)
  rw [abs_mul,abs_of_pos (by linarith : 0 < 1-γ)] at he
  have hlast' : |(-1:ℝ)^T*γ*w T| ≤ D := by
    rw [abs_mul,abs_mul,abs_neg_one_pow,one_mul,abs_of_nonneg hγ]
    exact (mul_le_mul (by linarith : γ≤1) ht (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hbound := he.le.trans ((abs_add_le ..).trans (add_le_add hsum hlast'))
  nlinarith only [hbound,mul_le_mul_of_nonneg_right hu (abs_nonneg ((∑ l ∈ Finset.range T,(-1:ℝ)^l*w (l+1))+((1-γ)⁻¹*γ)*w 0))]

private noncomputable def offMean {d m : ℕ} (v : Fin m → Fin d → ℝ) (P : Mat m) : Mat d →ₗ[ℝ] ℝ where
  toFun X := sampleAverage (d:=d) (P *ᵥ constraintMap v X)
  map_add' X Y := by simp only [map_add,Matrix.mulVec_add,sampleAverage,dotProduct_add,add_div]
  map_smul' a X := by simp only [map_smul,Matrix.mulVec_smul,sampleAverage,dotProduct_smul,smul_eq_mul,mul_div_assoc,RingHom.id_apply]

private theorem off_mean_bound {d m : ℕ} (hd : 0 < d) (hm : m ≤ d^2) (v : Fin m → Fin d → ℝ) (P : Mat m)
    {X : Mat d} {U : ℝ} (hU : 0 ≤ U) (hX : frobInner X X ≤ U^2) (ho : offdiagProjection d X = X)
    {γ : ℝ} (hγ : 1/4 ≤ γ) (hu : γ ≤ 3/4) (gate : feedbackWindow γ v) :
    |offMean v P X| ≤ ‖P‖*(2*U) := by
  apply (mean_abs_le_energy hd hm _).trans ((euclidean_mulVec _ _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (sq_le_sq₀ (euclidean_nonneg _) (by positivity)).mp
  rw [euclidean_sq]
  exact (constraintMap_energy_le_frob_of_mp_window v hγ hu gate _ ho).trans
    ((mul_le_mul_of_nonneg_left hX (by norm_num : (0:ℝ)≤4)).trans_eq (by ring))


open private error_offdiag from proof.polynomial.vertical.scalar.transport

/-- For the true offdiagonal inverse, backwards summation bounds the entire
short receiver by its unweighted measurements, subsequent MP forcings and
the two stems at the cutoff. -/
theorem short_inverse_on_jacobi_gates {d m : ℕ} (hd : 0 < d) (hm : m ≤ d^2)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4)
    (gate : feedbackWindow γ v) {U B : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B)
    (rows : ∀τ∈H.support,τ.squares+⌈Real.log (d:ℝ)/3⌉₊ ≤ m)
    (meas : ∀ j ≤ ⌈Real.log (d:ℝ)/3⌉₊, |sampleAverage (d:=d) (constraintMap v (measuredHorizontalStem H v j))| ≤ U)
    (force : ∀ j < ⌈Real.log (d:ℝ)/3⌉₊,
      frobInner (horizontalMPError H v γ j) (horizontalMPError H v γ j) ≤ U^2)
    (tail : ∀ j ∈ Finset.Icc ⌈Real.log (d:ℝ)/3⌉₊ (⌈Real.log (d:ℝ)/3⌉₊+1),
      frobInner (measuredHorizontalStem H v j) (measuredHorizontalStem H v j) ≤ B^2) :
    let T := ⌈Real.log (d:ℝ)/3⌉₊
    |sampleAverage (d:=d) ((offdiagGram v)⁻¹ *ᵥ constraintMap v (thirdLogReceiver v γ H))| ≤
      4*((T:ℝ)*((T:ℝ)*(201*U)+2*(200*B))+(200*B)) := by
  intro T
  let F := offMean v (offdiagGram v)⁻¹
  let Y := measuredHorizontalStem H v
  let w := fun j => F (Y j)
  have hI := isUnit_det_of_mp_window hl hu gate
  have hn : ‖(offdiagGram v)⁻¹‖ ≤ 100 := norm_inverse_le_of_mp_window hl hu gate
  have hL (X : Mat d) : F (offdiagLiftConstraint v X) = sampleAverage (d:=d) (constraintMap v X) := by
    change sampleAverage (d:=d) ((offdiagGram v)⁻¹ *ᵥ constraintMap v (offdiagLiftConstraint v X)) = _
    rw [offdiagLiftConstraint_eq_comp,LinearMap.comp_apply,constraintMap_offdiagLift,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hI,Matrix.one_mulVec]
  obtain ⟨_,heo⟩ := error_offdiag H v γ hH hcal T rows
  have herr {X : Mat d} (hX : frobInner X X ≤ U^2) (hO : offdiagProjection d X=X) :
      |F X| ≤ 200*U := (off_mean_bound hd hm v _ hU hX hO hl hu gate).trans
        ((mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2*U)).trans_eq (by ring))
  have hf (j : ℕ) (hj : j < T) : |w (j+2)+(1+γ)*w (j+1)+γ*w j| ≤ 201*U := by
    have he := congrArg F (measuredHorizontalStem_mpForcing H hH v γ hcal j T rows hj)
    change F (offdiagLiftConstraint v (Y (j+1))-Y (j+2)-(1+γ) • Y (j+1)-γ • Y j) =
      F (-horizontalMPError H v γ j) at he
    simp only [map_sub,map_smul,map_neg,smul_eq_mul,hL] at he
    rw [show w (j+2)+(1+γ)*w (j+1)+γ*w j = sampleAverage (d:=d) (constraintMap v (Y (j+1)))+
      F (horizontalMPError H v γ j) by dsimp only [w];linarith only [he]]
    exact (abs_add_le ..).trans ((add_le_add (meas _ hj) (herr (force j hj) (heo j hj))).trans_eq (by ring))
  have htail (j : ℕ) (hj : j ∈ Finset.Icc T (T+1)) : |w j| ≤ 200*B :=
    (off_mean_bound hd hm v _ hB (tail j hj) (measuredHorizontalStem_offdiag H v j) hl hu gate).trans
      ((mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2*B)).trans_eq (by ring))
  have heq : F (thirdLogReceiver v γ H) = (∑ l ∈ Finset.range T,(-1:ℝ)^l*w (l+1))+((1-γ)⁻¹*γ)*w 0 := by
    unfold thirdLogReceiver
    simp only [map_add,map_sum,map_smul,smul_eq_mul,verticalLevel_eq_signed_horizontalStem,
      w,Y,measuredHorizontalStem_zero,measuredHorizontalStem_succ,T]
  change |F (thirdLogReceiver v γ H)| ≤ _
  rw [heq]
  exact signed_mode_bound w (by linarith : 0≤γ) hu T (by positivity)
    (htail _ (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)) (htail _ (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)) hf


open private near_trial_gates near_source_rows from roadmap.critical_window_construction

private theorem log_cutoff_budget :
    ∀ᶠ d : ℕ in atTop, let T := ⌈Real.log (d:ℝ)/3⌉₊
      4*((T:ℝ)*(T*(201*(64*(d:ℝ)^(5/12:ℝ)))+2*(200*(d:ℝ)^(2/5:ℝ)))+200*(d:ℝ)^(2/5:ℝ)) ≤
        210000*(d:ℝ)^(17/40:ℝ) := by
  have little := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/240)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [little.bound zero_lt_one,eventually_ge_atTop (1:ℕ)] with d h hd T
  let x := (d:ℝ)^(1/240:ℝ)
  let y := (d:ℝ)^(5/12:ℝ)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hx : 1 ≤ x := Real.one_le_rpow hd1 (by norm_num)
  have hy : 0 ≤ y := Real.rpow_nonneg hd0.le _
  have hlog := Real.log_nonneg hd1
  have hT : (T:ℝ) ≤ 2*x := by
    change ‖Real.log (d:ℝ)‖ ≤ 1*‖x‖ at h
    rw [Real.norm_of_nonneg hlog,Real.norm_of_nonneg (by linarith)] at h
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ Real.log (d:ℝ)/3 by positivity)
    dsimp only [T]
    linarith only [h,hceil,hx,hlog]
  have p : (d:ℝ)^(2/5:ℝ) ≤ y := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have hp : x^2*y = (d:ℝ)^(17/40:ℝ) := by
    dsimp only [x,y]
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0];norm_num
  rw [←hp]
  change 4*((T:ℝ)*(T*(201*(64*y))+2*(200*(d:ℝ)^(2/5:ℝ)))+200*(d:ℝ)^(2/5:ℝ)) ≤ _
  calc _ ≤ 4*((2*x)*(2*x*(201*(64*y))+2*(200*y))+200*y) := by gcongr
       _ ≤ _ := by
         have hxy := mul_le_mul_of_nonneg_right hx hy
         have hxy2 := mul_le_mul_of_nonneg_right hx (mul_nonneg (by linarith : 0≤ x) hy)
         nlinarith only [hxy,hxy2,hy]

/-- The true offdiagonal inverse of the shortened receiver has scalar power
`17/40` on both calibrated samples through degree exponent `1/45`. -/
theorem calibrated_short_offdiag_inverse {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      |sampleAverage (d:=d) ((offdiagGram v)⁻¹ *ᵥ constraintMap v (thirdLogReceiver v (aspect d (m d))
        (source ε c (witness hε hu).size d)))| ≤ 210000*(d:ℝ)^(17/40:ℝ)) := by
  let S := (witness hε hu).size
  obtain ⟨ha,hc⟩ : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧
      (∀ᶠ d : ℕ in atTop,c d 1 = 0) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(witness hε hu).endpointPrimalAdmissible,(witness hε hu).eventually_primal_coefficients.mono (fun _ h => h.1)⟩
    · exact ⟨(witness hε hu).endpointDualAdmissible,(witness hε hu).eventually_dual_coefficients.mono (fun _ h => h.1)⟩
  apply ((((near_trial_gates ha).and (calibrated_measured_stem_gates hε hu fam)).and
    (intermediate_mp_forcing_good hε hu hκ fam)).and (intermediate_stem_boundary_good hε hu fam)).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,hc,eventually_ge_atTop (1:ℕ),log_cutoff_budget,
    near_source_rows hε hu S _ (witness_size_le hε hu) c (ha.aspect_range.mono fun _ h => h.1)]
    with d hg hm hc hd hcost hrows v h
  let T := ⌈Real.log (d:ℝ)/3⌉₊
  let J := ⌈1280*Real.log (d:ℝ)⌉₊
  let γ := aspect d (m d)
  let H := source ε c S d
  let U := 64*(d:ℝ)^(5/12:ℝ)
  let B := (d:ℝ)^(2/5:ℝ)
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hTJ : T ≤ J := Nat.ceil_le_ceil (by linarith only [Real.log_nonneg hd1] : Real.log (d:ℝ)/3 ≤ 1280*Real.log d)
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ hc)
  have hK : (degree ε d:ℝ)^6 ≤ U := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_bounds hu hd).2 6).trans
    rw [mul_pow,←Real.rpow_mul_natCast hd0.le]
    norm_num only [Nat.cast_ofNat,show (2:ℝ)^6 = 64 by norm_num,U]
    gcongr
    linarith
  have hU : 256*(d:ℝ)^(5/6:ℝ) ≤ U^2 := by
    dsimp only [U]
    rw [mul_pow,←Real.rpow_mul_natCast hd0.le,show (5/12:ℝ)*((2:ℕ):ℝ)=5/6 by norm_num]
    gcongr;norm_num
  have hB : (d:ℝ)^(4/5:ℝ)=B^2 := by dsimp [B];rw [←Real.rpow_mul_natCast hd0.le];norm_num
  apply (short_inverse_on_jacobi_gates hd hm.2.1 v γ H hH (by unfold γ aspect;ring) hg.1 hg.2 h.1.1.1.1
    (U:=U) (B:=B) (by dsimp [U];positivity) (by dsimp [B];positivity)
    (fun τ hτ => (Nat.add_le_add_left hTJ _).trans (hrows τ hτ))
    (fun j hj => (h.1.1.2 j (hj.trans hTJ)).trans hK)
    (fun j hj => (h.1.2 j (hj.le.trans hTJ)).trans hU) ?_).trans hcost
  intro j hj
  have hr := Finset.mem_Icc.mp hj
  change T ≤ j ∧ j ≤ T+1 at hr
  obtain rfl | rfl : j=T ∨ j=T+1 := by omega
  · exact h.2.1.trans_eq hB
  · exact h.2.2.trans_eq hB

end EllipsoidFitting.Roadmap.VerticalPolynomial
