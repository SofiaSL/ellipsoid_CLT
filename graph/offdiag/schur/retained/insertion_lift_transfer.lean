import graph.offdiag.tracefree.diagonal
import graph.vertical.diagonal_mixed_root_wick
import graph.mp.marked_scalar_absorption
import graph.vertical.offdiag.witness
import graph.offdiag.schur.polynomial.source_diagonal_scalar_probability

/-!
# Insertion lift transfer

This module collects the following parts, each in its own section:

- `lift_dense_kernel`: The actual dense sample-index middle kernel of the retained lift. Both trace-free coordinate projectors are combined EXACTLY, before any absolute value, into one signed projector between distinct H2 c
- `insertion_lift_transfer`: The actual retained lift is kept literally and added to the actual insertion lift. Matrix-error amplification uses the SAME source QF gate; no symmetry of the sample-space error or source-energy oracl
-/

/-! ## `lift_dense_kernel` -/

section

/-! The actual dense sample-index middle kernel of the retained lift.
Both trace-free coordinate projectors are combined EXACTLY, before any
absolute value, into one signed projector between distinct H2 colors. -/
open Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift
open GramRankOne
variable {d m : ℕ}

/-- This is Ctf*Ctf^T itself, with the complete scalar centering intact. -/
theorem traceFree_middle_kernel_eq_centered_projector (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) :
    traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ=
      centeredSquareCoordinates v*diagonalCoordinateProjector d*(centeredSquareCoordinates v)ᵀ := by
  rw [traceFreeDiagonalCoordinates_eq_centered_mul_projector hd,
    Matrix.transpose_mul,(diagonalCoordinateProjector_isSymm d).eq]
  calc
    _=(centeredSquareCoordinates v*
        (diagonalCoordinateProjector d*diagonalCoordinateProjector d))*(centeredSquareCoordinates v)ᵀ := by
      simp only [Matrix.mul_assoc]
    _=_ := by rw [diagonalCoordinateProjector_sq hd]

theorem centeredSquareCoordinate_eq_hermite_two
    (v : Fin m → Fin d → ℝ) (a : Fin m) (c : Fin d) :
    centeredSquareCoordinate v (a,c)=(sampleHermite d 2).eval (v a c) := by
  simp only [centeredSquareCoordinate,sampleHermite_two,Polynomial.eval_sub,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]

/-- The two H2 factors remain DIFFERENT colors even if a=b or c=c'.
No sample inequality, coordinate inequality or fresh-label gate occurs. -/
theorem traceFree_middle_kernel_entry_eq_signed_hermites (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) (a b : Fin m) :
    (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ) a b=
      ∑c : Fin d,∑c' : Fin d,traceFreeDiagonalWeight c c'*
        (sampleHermite d 2).eval (v a c)*(sampleHermite d 2).eval (v b c') := by
  rw [traceFree_middle_kernel_eq_centered_projector hd]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,diagonalCoordinateProjector,
    centeredSquareCoordinates,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro c' _
  have hs : traceFreeDiagonalWeight c' c=traceFreeDiagonalWeight c c' := by
    simp only [traceFreeDiagonalWeight,eq_comm]
  rw [hs,centeredSquareCoordinate_eq_hermite_two,centeredSquareCoordinate_eq_hermite_two]
  ring

/-- The negative scalar term is a literal part of the same kernel,
not a separate error or an absolute one-over-d palette estimate. -/
theorem traceFree_middle_kernel_entry_eq_equal_sub_mean (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) (a b : Fin m) :
    (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ) a b=
      (∑c : Fin d,(sampleHermite d 2).eval (v a c)*(sampleHermite d 2).eval (v b c))-
        (d : ℝ)⁻¹*((∑c : Fin d,(sampleHermite d 2).eval (v a c))*
          (∑c' : Fin d,(sampleHermite d 2).eval (v b c'))) := by
  rw [traceFree_middle_kernel_entry_eq_signed_hermites hd]
  simp only [traceFreeDiagonalWeight,sub_mul,Finset.sum_sub_distrib]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [Finset.mul_sum,Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  simp only [mul_assoc]

end EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift

end

/-! ## `insertion_lift_transfer` -/

section

/-! The actual retained lift is kept literally and added to the actual
insertion lift. Matrix-error amplification uses the SAME source QF gate;
no symmetry of the sample-space error or source-energy oracle is assumed.
Canonical-source funding keeps the ORIGINAL coefficient/vertex budgets. -/
open Matrix Polynomial Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInsertion
open CompressedLiftGram SourceSchurBudget MPInverse VerticalInverse GramRankOne
open ProperRecursion OriginalEstimatesProof NonrootSourceSurrogate
open SourceEnergy.Combination VerticalRootPairGramWick.FreeInterval
variable {d m : ℕ}

noncomputable def actualFeatureInsertionLift (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) (H : Mat d) : Mat d :=
  offdiagLift v ((matrixInsertion (offdiagGram v) (mpInversePolynomial γ L)
    (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ))*ᵥconstraintMap v H)

/-- The source response is definitionally Ctfᵀ*P*constraint H.
No new source family, polynomial cutoff or coefficient decomposition occurs. -/
theorem polynomialSourceRetainedLift_eq_sample_sandwich
    (H : FramedCombination) (p : ℝ[X]) (v : Fin m → Fin d → ℝ) :
    polynomialSourceRetainedLift H p v=
      offdiagLift v ((aeval (offdiagGram v) p*
        (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)*
          aeval (offdiagGram v) p)*ᵥconstraintMap v (evaluateFramed v H)) := by
  simp only [polynomialSourceRetainedLift,combinationVector,sourceCoordinates_apply,
    Matrix.mulVec_mulVec,Matrix.mul_assoc]

/-- This is an exact equality of the TWO actual lifted matrices. -/
theorem retainedLift_add_actualFeatureInsertionLift_eq_error_lift
    (H : FramedCombination) (γ : ℝ) (L : ℕ) (v : Fin m → Fin d → ℝ) :
    polynomialSourceRetainedLift H (mpInversePolynomial γ L) v+
      actualFeatureInsertionLift v γ L (evaluateFramed v H)=
        offdiagLift v (actualFeatureRetainedInsertionError v γ L*ᵥ
          constraintMap v (evaluateFramed v H)) := by
  rw [polynomialSourceRetainedLift_eq_sample_sandwich]
  simp only [actualFeatureInsertionLift,actualFeatureRetainedInsertionError,
    Matrix.add_mulVec,map_add]

/-- Generic input H is genuinely tested by its QF bound. Only actual MP,
H2 and calibration gates provide the sample matrix and sample-energy bounds. -/
theorem eventually_actualFeatureRetainedInsertionLift_qfBound
    (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N : ℕ) (γ R : ℝ) (v : Fin m → Fin d → ℝ) (H : Mat d),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4 ≤ γ → γ ≤ 3/4 →
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖H2Covariance.h2Gram v‖ ≤ 2 → 0 ≤ R → QFBound H R →
      QFBound (offdiagLift v (actualFeatureRetainedInsertionError v γ
        (mpLongInverseCap κ d N-2)*ᵥconstraintMap v H)) (6440*R/(d : ℝ)^6) := by
  filter_upwards [eventually_actualFeatureRetainedInsertionError_sub_two_le κ hκ,
    eventually_ge_atTop (2 : ℕ)] with d herror hd m N γ R v H hcal hγ hγ1 hG hH2 hR hH
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have hm : m ≤ d^2 := by
    have hr : (m : ℝ)/(d : ℝ)^2 ≤ 1 := by linarith only [hcal,hγ1]
    have hh := (div_le_iff₀ (sq_pos_of_ne_zero hd0)).mp hr
    have hmr : (m : ℝ) ≤ (d : ℝ)^2 := by simpa only [one_mul] using hh
    exact_mod_cast hmr
  let L := mpLongInverseCap κ d N-2
  let E := actualFeatureRetainedInsertionError v γ L
  let η : ℝ := 805/(d : ℝ)^10
  have hη : 0 ≤ η := by positivity
  have hE : ‖E‖ ≤ η := herror m N γ v hγ hγ1 hG
    (show ‖(centeredSquareCoordinates v)ᵀ*centeredSquareCoordinates v‖ ≤ 2 from hH2)
  have hb := lifted_matrix_error_qfBound v hH hR hη E
    (fun i j=>(abs_entry_le_l2_opNorm E i j).trans hE)
  have ho := qfBound_seedOffDiag hb
  have he := HorizontalMPEvolution.sampleSquaredNormSum_le_two_dimension_sq_of_h2 hd hm v hH2
  have hs := pow_le_pow_left₀ (sampleSquaredNormSum_nonneg v) he 2
  rw [offdiagLift_apply]
  apply ho.mono
  calc
    _ ≤ 2*(η*R*(2*(d : ℝ)^2)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (mul_nonneg hη hR))
        (by norm_num : (0 : ℝ) ≤ 2)
    _=6440*R/(d : ℝ)^6 := by
      dsimp only [η]
      field_simp [hd0]
      <;> ring

/-- Canonical source radius is used only as an ACTUAL input QF event.
The two lifted terms and their literal true T-2 cutoff remain on the LEFT. -/
theorem eventually_retainedLift_add_actualFeatureInsertionLift_canonical_bound
    (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      0 ≤ A → ∀ (m : ℕ) (γ : ℝ) (v : Fin m → Fin d → ℝ),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4 ≤ γ → γ ≤ 3/4 →
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖H2Covariance.h2Gram v‖ ≤ 2 → QFBound (evaluateFramed v H) (4*A*(4 : ℝ)^Dv) →
      QFBound (polynomialSourceRetainedLift H
          (mpInversePolynomial γ (mpLongInverseCap κ d N-2)) v+
        actualFeatureInsertionLift v γ (mpLongInverseCap κ d N-2) (evaluateFramed v H))
          (25760*A*(4 : ℝ)^Dv/(d : ℝ)^6) := by
  filter_upwards [eventually_actualFeatureRetainedInsertionLift_qfBound κ hκ]
    with d htransfer H N Dv A hA m γ v hcal hγ hγ1 hG hH2 hSource
  rw [retainedLift_add_actualFeatureInsertionLift_eq_error_lift]
  convert htransfer m N γ (4*A*(4 : ℝ)^Dv) v (evaluateFramed v H)
    hcal hγ hγ1 hG hH2 (by positivity) hSource using 1 <;> ring

/-- No Dv>0 premise is used: rawVertexBudget>=7 and rawCoefficientBudget>=1
fund even the zero-vertex/empty-source case without dividing by A or Dv. -/
theorem canonicalSourceBase_le_originalCoefficient (N Dv q : ℕ)
    {A : ℝ} (hq : 0 < q) (hA : 0 ≤ A) :
    A*(4 : ℝ)^Dv ≤ coefficientMomentFactor (rawCoefficientBudget N A)
      (q : ℝ) (rawVertexBudget N Dv) := by
  let B := rawCoefficientBudget N A
  let V := rawVertexBudget N Dv
  have hB : (1 : ℝ) ≤ B := by
    have hb0 : (0 : ℝ) ≤ 144*(N+1 : ℝ)*A := by positivity
    dsimp only [B,rawCoefficientBudget]
    linarith only [hb0]
  have hAB : A ≤ B := by
    dsimp only [B,rawCoefficientBudget]
    nlinarith [Nat.cast_nonneg (α:=ℝ) N,mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hA]
  have h3 : (3 : ℝ) ≤ 3*B := by linarith
  have hAB3 : A ≤ 3*B := by linarith
  have hfour : (4 : ℝ) ≤ (3*B)^3 :=
    (by norm_num : (4 : ℝ) ≤ 3^3).trans (pow_le_pow_left₀ (by norm_num) h3 3)
  have hdegree : 3*Dv+1 ≤ 3*V := by dsimp only [V,rawVertexBudget];omega
  have hsource : A*(4 : ℝ)^Dv ≤ (3*B)^(3*V) := by
    calc
      _ ≤ (3*B)*((3*B)^3)^Dv :=
        mul_le_mul hAB3 (pow_le_pow_left₀ (by norm_num) hfour Dv) (by positivity) (by positivity)
      _=(3*B)^(3*Dv+1) := by rw [←pow_mul,pow_succ];ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 3*B) hdegree
  have hV : (1 : ℝ) ≤ V := by exact_mod_cast (by dsimp only [V,rawVertexBudget];omega : 1 ≤ V)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hqV : (1 : ℝ) ≤ (q : ℝ)*(V : ℝ) := by
    have hh := mul_le_mul hqR hV (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ q)
    simpa only [one_mul] using hh
  calc
    _ ≤ (3*B)^(3*V) := hsource
    _=(3*B)^(3*V)*1 := (mul_one _).symm
    _ ≤ (3*B)^(3*V)*((q : ℝ)*(V : ℝ))^2 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ hqV) (by positivity)
    _=_ := rfl

theorem canonicalSource_sixth_inverse_le_original_noise
    (d q N Dv : ℕ) (hd : 1 ≤ d) (hq : 0 < q) {A : ℝ} (hA : 0 ≤ A) :
    A*(4 : ℝ)^Dv/(d : ℝ)^6 ≤ rawRootPairOriginalNoise d q N Dv A := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdim : 1/(d : ℝ)^6 ≤ (d : ℝ)^(-1/2 : ℝ) := by
    calc
      _=(d : ℝ)^(-6 : ℝ) := by
        rw [show (-6 : ℝ)=-(6 : ℝ) by norm_num,Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_ofNat]
        <;> simp only [one_div]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hdR (by norm_num : (-6 : ℝ) ≤ -1/2)
  have hb := canonicalSourceBase_le_originalCoefficient N Dv q hq hA
  have hfactor : 0 ≤ coefficientMomentFactor (rawCoefficientBudget N A) (q : ℝ) (rawVertexBudget N Dv) :=
    coefficientMomentFactor_nonneg (by unfold rawCoefficientBudget;positivity) _
  unfold rawRootPairOriginalNoise
  calc
    _=(A*(4 : ℝ)^Dv)*(1/(d : ℝ)^6) := by ring
    _ ≤ coefficientMomentFactor (rawCoefficientBudget N A) (q : ℝ) (rawVertexBudget N Dv)*
        (d : ℝ)^(-1/2 : ℝ) := mul_le_mul hb hdim (by positivity) hfactor
    _=_ := mul_comm _ _

/-- Directly consumable by the SAME original-source event. There are NO
horizontal-space, graph-size, moment, count or family premises in this
purely analytic transfer; the source is tested by its literal canonical QF gate. -/
theorem eventually_retainedLift_add_actualFeatureInsertionLift_original_noise
    (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (q N Dv : ℕ) (A : ℝ),
      0 ≤ A → 0 < q → ∀ (m : ℕ) (γ : ℝ) (v : Fin m → Fin d → ℝ),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4 ≤ γ → γ ≤ 3/4 →
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖H2Covariance.h2Gram v‖ ≤ 2 → QFBound (evaluateFramed v H) (4*A*(4 : ℝ)^Dv) →
      QFBound (polynomialSourceRetainedLift H
          (mpInversePolynomial γ (mpLongInverseCap κ d N-2)) v+
        actualFeatureInsertionLift v γ (mpLongInverseCap κ d N-2) (evaluateFramed v H))
          (25760*rawRootPairOriginalNoise d q N Dv A) := by
  filter_upwards [eventually_retainedLift_add_actualFeatureInsertionLift_canonical_bound κ hκ,
    eventually_ge_atTop (1 : ℕ)] with d hcanonical hd H q N Dv A hA hq m γ v hcal hγ hγ1 hG hH2 hSource
  apply (hcanonical H N Dv A hA m γ v hcal hγ hγ1 hG hH2 hSource).mono
  calc
    _=25760*(A*(4 : ℝ)^Dv/(d : ℝ)^6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (canonicalSource_sixth_inverse_le_original_noise
      d q N Dv hd hq hA) (by norm_num : (0 : ℝ) ≤ 25760)

end EllipsoidFitting.Graph.MPInsertion

end
