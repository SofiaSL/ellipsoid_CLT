import proof.polynomial.vertical.vector_transport
import quantitative.polynomial
import proof.polynomial.vertical.scalar.endpoint
import proof.polynomial.vertical.column.pin_modes
import proof.polynomial.vertical.occupied_pin_samples

/-!
# Kernel step

This module collects the following parts, each in its own section:

- `vector`: Euclidean norm of the original Schur source and its centered-kernel correction
- `kernel_step`: Error of discarding the centered Schur kernel in both physical matrices
-/

/-! ## `vector` -/

section

/-! # Euclidean norm of the original Schur source and its centered-kernel correction -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
  HorizontalMPEvolution CompressedLiftGram PolynomialDiagonal MPInverse MPForcedRecurrence
  WrapTelescope VerticalLongFiniteCoefficients FreshBoundaryCovariance HorizontalSourceMoments
  RemainingScaffold.VerticalLong.SingleHitDefect ProjectedIdentityRotation
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

noncomputable def directTrialPin {d m : ℕ} (H : FramedCombination) (γ : ℝ) (v : Fin m → Fin d → ℝ) : Fin d → ℝ :=
  (traceFreeDiagonalCoordinates v)ᵀ *ᵥ directSourceWeight H (verticalDiagonalPolynomial (d:=d) γ) v

private theorem centerPin_energy {d : ℕ} (hd : 0< d) (x : Fin d → ℝ) :
    (∑i,centerPin x i^2) ≤ ∑i,x i^2 := by
  let a := (∑i,x i)/(d:ℝ)
  have hz : (∑i,x i)=(d:ℝ)*a := by dsimp only [a];field_simp
  change (∑i,(x i-a)^2)≤_
  simp_rw [show ∀i,(x i-a)^2=x i^2-x i*(2*a)+a^2 by intro i;ring]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,hz]
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg a)]

private theorem measured_pin_energy {d m : ℕ} (hd : 0< d) (v : Fin m → Fin d → ℝ) (Y : Mat d) :
    euclidean ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ constraintMap v Y)^2≤∑i,(measuredColumnPin v i Y)^2 := by
  rw [euclidean_sq,actual_coordinates_centered_pins hd]
  simpa only [dotProduct,←sq,measuredColumnPin,LinearMap.coe_mk,AddHom.coe_mk] using centerPin_energy hd (fun i => measuredColumnPin v i Y)

theorem direct_trial_pin_of_stem_energy {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (hpins : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀j≤ T d, (∑i,(measuredColumnPin v i (evaluateFramed v (sourceMap (horizontalSource c d) (boundarySourceDepth j))))^2)≤
        (d:ℝ)^(11/30:ℝ))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      euclidean (directTrialPin (horizontalSource c d) (aspect d (m d)) v)≤10*(K d:ℝ)*(d:ℝ)^(11/60:ℝ)) := by
  let u : ℝ := 11/60 + polynomialExponent - 1/1000
  have hlarge := (tendsto_rpow_atTop (by norm_num [u] : 0 < u-1/6-4*polynomialExponent)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply ((((raw_forcing_frob_good c ha hc hv).and (used_row_raw_good c ha hc hv)).and
    ((initial_hilbert_probability c ha hc hv).and hpins)).and (feedback_source_gates c ha hc hv)).mono
  filter_upwards [ha.aspect_range,hc,horizon_fourth_rpow (by norm_num : (0:ℝ) < 1/1000),scalar_source_room c ha,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ),
    hlarge.eventually_ge_atTop (16*2048^4)] with d hg h1 hT hrow hk hd hlarge v h
  let k : ℝ := K d
  let U := (d:ℝ)^u
  let L := T d-2
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hk1 : 1≤ k := by dsimp [k];exact_mod_cast hk
  have hu : 0≤ U := Real.rpow_nonneg hd0.le _
  have hU : 16*(d:ℝ)^(1/6:ℝ)*k^4 ≤ U := by
    have hpow : k^4≤2048^4*(d:ℝ)^(4*polynomialExponent) := by
      simpa only [Nat.cast_ofNat] using
        polynomialDegree.pow_le_rpow hd 4
    calc
      _ ≤ 16*(d:ℝ)^(1/6:ℝ)*(2048^4*(d:ℝ)^(4*polynomialExponent)) := by gcongr
      _ = (16*2048^4)*((d:ℝ)^(1/6:ℝ)*(d:ℝ)^(4*polynomialExponent)) := by ring
      _ ≤ (d:ℝ)^(u-1/6-4*polynomialExponent)*((d:ℝ)^(1/6:ℝ)*(d:ℝ)^(4*polynomialExponent)) :=
        mul_le_mul_of_nonneg_right hlarge (by positivity)
      _ = U := by rw [←Real.rpow_add hd0,←Real.rpow_add hd0]; dsimp only [U]; congr 1; ring
  have hU2 : 256*((d:ℝ)^(1/3:ℝ)*k^8)≤ U^2 := by
    have hz := pow_le_pow_left₀ (by positivity : 0≤16*(d:ℝ)^(1/6:ℝ)*k^4) hU 2
    rwa [show (16*(d:ℝ)^(1/6:ℝ)*k^4)^2=256*((d:ℝ)^(1/3:ℝ)*k^8) by
      rw [mul_pow,mul_pow,←Real.rpow_mul_natCast hd0.le,show (1/6:ℝ)*((2:ℕ):ℝ)=1/3 by norm_num];ring] at hz
  have hCT : ‖(traceFreeDiagonalCoordinates v)ᵀ‖≤2 := by
    have hh := traceFreeDiagonalCoordinates_transpose_norm_sq_le_two_of_h2 (by omega : d≠0) v h.2.2.1
    nlinarith only [hh]
  have hL : L≤ T d := Nat.sub_le ..
  have hs (j : ℕ) (hj : j≤ L) : euclidean ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ constraintMap v
      (evaluateFramed v (sourceMap (horizontalSource c d) (boundarySourceDepth j))))≤ U := by
    apply (sq_le_sq₀ (euclidean_nonneg _) hu).mp
    apply (measured_pin_energy hd v _).trans
    apply (h.1.2.2 j (hj.trans hL)).trans
    dsimp only [U]
    rw [← Real.rpow_mul_natCast hd0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num [u])
  have hi := frob_scaled_sub_young 1 (usedRowCorrection v (horizontalSource c d)) (horizontalPositiveInitialCollision (horizontalSource c d) v)
  have hX := inverse_vector_of_raw_inputs (horizontalSource c d) v _ _ hCT
    (properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)) (by unfold aspect;ring)
    hg.1 hg.2 h.2.1 L (fun τ hτ => (Nat.add_le_add_left hL τ.squares).trans (hrow τ hτ)) hu hs (by
      rw [horizontalInitialLiftError_eq_usedRow_sub_positive]
      have hk8 := one_le_pow₀ hk1 (n:=8)
      have hpos := Real.rpow_nonneg hd0.le (1/3:ℝ)
      apply le_trans _ hU2
      nlinarith only [hi,h.1.1.2,h.1.2.1,mul_le_mul_of_nonneg_left hk8 hpos,hpos]) (fun j hj => (h.1.1.1 j (hj.le.trans hL)).trans hU2)
  apply hX.trans
  have hp : (L+2:ℝ)^4 ≤ (d:ℝ)^(1/1000:ℝ) := (pow_le_pow_left₀ (by positivity)
    (show (L:ℝ)+2 ≤ (T d:ℝ)+2 by exact_mod_cast Nat.add_le_add_right hL 2) 4).trans hT
  calc
    _ ≤ 10*(d:ℝ)^(1/1000:ℝ)*U := by gcongr
    _ = 10*(d:ℝ)^polynomialExponent*(d:ℝ)^(11/60:ℝ) := by
      dsimp only [U]
      rw [mul_assoc, ← Real.rpow_add hd0, mul_assoc, ← Real.rpow_add hd0]
      dsimp only [u]
      congr 2
      ring
    _ ≤ _ := by gcongr; exact (polynomialDegree.bounds hd).1

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `kernel_step` -/

section

/-! # Error of discarding the centered Schur kernel in both physical matrices -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram
  PolynomialDiagonal GramRankOne MPInverse
local notation "K" => polynomialDegree

noncomputable def schurKernelStepRadius (d : ℕ) : ℝ := 4050*((K d:ℝ)/(d:ℝ)^(3/20:ℝ))

theorem schurKernelStepRadius_small : schurKernelStepRadius =o[atTop] inverseDegreeCube K := by
  unfold schurKernelStepRadius
  simpa only [pow_one] using (polynomialDegree.pow_div_dimension 1 (t:=3/20) (by norm_num)).const_mul_left (4050:ℝ)

noncomputable def trialSchurResponse {d m : ℕ} (v : Fin m → Fin d → ℝ) (p : ℝ[X]) (x : Fin d → ℝ) : Mat d :=
  offdiagLift v (aeval (offdiagGram v) p *ᵥ (traceFreeDiagonalCoordinates v *ᵥ x))-diagonal x

theorem trialSchurResponse_sub {d m : ℕ} (v : Fin m → Fin d → ℝ) (p : ℝ[X]) (x y : Fin d → ℝ) :
    trialSchurResponse v p (x-y)=trialSchurResponse v p x-trialSchurResponse v p y := by
  unfold trialSchurResponse
  rw [show diagonal (x-y)=diagonal x-diagonal y from (Matrix.diagonal_sub x y).symm]
  simp only [Matrix.mulVec_sub,map_sub];abel

theorem trialSchurResponse_smul {d m : ℕ} (v : Fin m → Fin d → ℝ) (p : ℝ[X]) (b : ℝ) (x : Fin d → ℝ) :
    trialSchurResponse v p (b • x)=b • trialSchurResponse v p x := by
  unfold trialSchurResponse
  rw [show diagonal (b • x)=b • diagonal x from Matrix.diagonal_smul b x]
  simp only [Matrix.mulVec_smul,map_smul,smul_sub]

private theorem schur_response_bound {d m : ℕ} (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4≤γ) (hu : γ≤3/4)
    (hw : feedbackWindow γ v) (p : ℝ[X]) (hP : ‖aeval (offdiagGram v) p‖≤101)
    (hB : ‖traceFreeDiagonalCoordinates v‖≤2) (x : Fin d → ℝ) :
    QFBound (trialSchurResponse v p x) (405*euclidean x) := by
  let P := aeval (offdiagGram v) p
  let y := traceFreeDiagonalCoordinates v *ᵥ x
  have hy : euclidean y≤2*euclidean x := (euclidean_mulVec _ _).trans (mul_le_mul_of_nonneg_right hB (euclidean_nonneg _))
  have hA : QFBound (offdiagLift v (P *ᵥ y)) (404*euclidean x) := by
    apply QFBound_of_frobInner_self_le (offdiagLift_isSymm _ _) (mul_nonneg (by norm_num) (euclidean_nonneg _))
    apply (offdiagLift_mulVec_frob_le_of_mp_window v hγ hu hw P y).trans
    rw [←euclidean_sq]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hP 2) (by norm_num))
      (pow_le_pow_left₀ (euclidean_nonneg _) hy 2) (sq_nonneg _) (by norm_num)).trans_eq (by ring)
  have hD := diagonal_qf_of_coords x (abs_coord_le_euclidean x)
  exact (hA.sub hD).mono (by ring_nf;rfl)

theorem schur_kernel_step_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let p := verticalDiagonalPolynomial (d:=d) γ
      let H := horizontalSource c d
      let w := directSourceWeight H p v
      let u := directTrialPin H γ v
      QFBound (trialSchurResponse v p (trialCoordinates v γ p w) -
        (1-γ) • trialSchurResponse v p u) (schurKernelStepRadius d)) := by
  have hpin := direct_trial_pin_of_stem_energy c ha hc hv (measured_stem_pins_probability c ha hc hv)
  apply (((feedback_source_gates c ha hc hv).and (feedback_centered_kernel_gate ha)).and hpin).mono
  filter_upwards [ha.aspect_range,SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num),
    eventually_ge_atTop (1:ℕ)] with d hg hp hd v h
  let γ := aspect d (m d)
  let p := verticalDiagonalPolynomial (d:=d) γ
  let u := directTrialPin (horizontalSource c d) γ v
  let M := centeredPolynomialKernel v γ p
  let P := aeval (offdiagGram v) p
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hG : feedbackWindow γ v := h.1.1.1
  have hP : ‖P‖≤101 := by
    have he : ‖(offdiagGram v)⁻¹-P‖≤((d:ℝ)⁻¹)^2 := by
      simpa only [P,p,γ,verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using hp (m d) 0 _ v hg.1 hg.2 hG
    calc _=‖(P-(offdiagGram v)⁻¹)+(offdiagGram v)⁻¹‖ := by rw [sub_add_cancel]
         _ ≤ ‖P-(offdiagGram v)⁻¹‖+‖(offdiagGram v)⁻¹‖ := norm_add_le _ _
         _ ≤ 1+100 := add_le_add (by rw [norm_sub_rev];exact he.trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hd1))) (norm_inverse_le_of_mp_window hg.1 hg.2 hG)
         _ = _ := by norm_num
  have hCT := traceFreeDiagonalCoordinates_transpose_norm_sq_le_two_of_h2 (by omega : d≠0) v h.1.1.2.1
  have hB : ‖traceFreeDiagonalCoordinates v‖≤2 := by rw [realMatrix_l2_opNorm_transpose] at hCT;nlinarith only [hCT]
  have hu0 : 0≤1-γ := by dsimp only [γ];linarith only [hg.2]
  have hu1 : 1-γ≤1 := by dsimp only [γ];linarith only [hg.1]
  have he : euclidean (M *ᵥ u)≤10*((K d:ℝ)/(d:ℝ)^(3/20:ℝ)) := by
    apply (euclidean_mulVec M u).trans ((mul_le_mul h.1.2 h.2 (euclidean_nonneg _) (Real.rpow_nonneg hd0.le _)).trans_eq ?_)
    rw [show (d:ℝ)^(-1/3:ℝ)*(10*(K d:ℝ)*(d:ℝ)^(11/60:ℝ))=
      10*(K d:ℝ)*((d:ℝ)^(-1/3:ℝ)*(d:ℝ)^(11/60:ℝ)) by ring,
      ←Real.rpow_add hd0,show (-1/3+11/60:ℝ)= -(3/20) by norm_num,Real.rpow_neg hd0.le]
    ring
  have hh : euclidean (-((1-γ)^2 • (M *ᵥ u)))≤ euclidean (M *ᵥ u) := by
    rw [show -((1-γ)^2 • (M *ᵥ u))= -((1-γ)^2) • (M *ᵥ u) by rw [neg_smul],
      euclidean_smul,abs_neg,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (euclidean_nonneg _) (pow_le_one₀ hu0 hu1)
  dsimp only
  rw [←trialSchurResponse_smul,←trialSchurResponse_sub]
  change QFBound (trialSchurResponse v p (((1-γ) • u-(1-γ)^2 • (M *ᵥ u))-(1-γ) • u)) _
  rw [sub_sub_cancel_left]
  apply (schur_response_bound v hg.1 hg.2 hG p hP hB _).mono
  exact (mul_le_mul_of_nonneg_left (hh.trans he) (by norm_num : (0:ℝ)≤405)).trans_eq (by unfold schurKernelStepRadius;ring)

end EllipsoidFitting.Quantitative.polynomialWitness

end
