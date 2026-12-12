import graph.h1
import proof.vertical.long_single_initial_covariance_algebra
import graph.vertical.fresh.boundary_unrestricted_response
import graph.vertical.fresh.boundary_eventual
import graph.vertical.tail_variance
import proof.vertical.long_single_image_probability
import graph.offdiag.inverse_projection_energy
import proof.vertical.long_single
import proof.common
import proof.vertical.long_single_defect_moment
import graph.vertical.fresh.coordinate

/-!
# Long single ward

This module collects the following parts, each in its own section:

- `long_single_initial_covariance_probability`
- `long_single_initial_inverse_source_bound`
- `long_single_initial_number_reduction`
- `long_single_kernel_collapse`
- `long_single_kernel_endpoint`
- `long_single_kernel_assembly`
- `long_single_ward`
-/

/-! ## `long_single_initial_covariance_probability` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  HorizontalMPEvolution VerticalLongNormalOccupied VerticalLongFiniteCoefficients FreshBoundaryCovariance
  FreshBoundaryMetadata VerticalCoarseEnvelope MPInverse H1Covariance
variable {d m Dv T : ℕ}

/-- A source norm event with sufficient slack to multiply the ordinary
covariance event, keeping the same literal source and the same sample. -/
theorem originalSource_norm_gate_failure_le (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d ≤ 1/2) :
    gaussianSample d m {v | (4*(A*4^Dv))*(d : ℝ)^(1/16 : ℝ) < ‖evaluateFramed v H‖} ≤
      ENNReal.ofReal (1/(d : ℝ)^7) := by
  by_cases hAz : A = 0
  · have hHz : H = 0 := eq_zero_of_finiteCoefficientL1_le_zero H (by simpa only [hAz] using hL1)
    simp [hHz, hAz]
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let F : ℝ := 4*(A*4^Dv)
  let R : ℝ := F*(d : ℝ)^(1/16 : ℝ)
  have hF : 0 < F := by dsimp [F]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hint := (integrable_polynomial_matrix_norm_pow
    (fun v : Fin m → Fin d → ℝ => evaluateFramed v H) (evaluateFramed_isPolyFn H) 128).div_const (R^128)
  have hmeasure := hint.measure_le_integral (s := {v | R < ‖evaluateFramed v H‖})
    (Filter.Eventually.of_forall (fun _ => by positivity))
    (fun v (hv : R < ‖evaluateFramed v H‖) => by
      apply (le_div_iff₀ (pow_pos hR _)).mpr
      simpa only [one_mul] using pow_le_pow_left₀ hR.le hv.le 128)
  apply hmeasure.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div]
  have hm := integral_sourceMap_norm128_le hd H hH hsize hA hL1 hγ hγ1 hcal hsmall
    none (by simp)
  rw [sourceMap_none] at hm
  apply (div_le_div_of_nonneg_right hm (pow_nonneg hR.le 128)).trans_eq
  have hpow : ((d : ℝ)^(1/16 : ℝ))^128 = (d : ℝ)^8 := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hdR.le]
    norm_num
  have hR128 : R^128 = F^128*(d : ℝ)^8 := by
    dsimp only [R]
    rw [mul_pow, hpow]
  change (d : ℝ)*F^128/R^128 = 1/(d : ℝ)^7
  rw [hR128]
  field_simp [hF.ne', hdR.ne']

/-- The actual full covariance branch is centered at 2γ times the
original source. Its same-sample anticommutator fits the original graph
noise and tail budget, with any prescribed inverse-square failure share.
No source-value, spectral, or independence hypothesis is added. -/
theorem eventually_fullOuterCovarianceInitial_centered_failure_le
    (b : ℕ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → 1 ≤ q →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀m : ℕ, (m : ℝ)/(d : ℝ)^2 = γ/2 → 0 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | ¬QFBound
        (fullOuterCovarianceInitial H v - (2*γ) • evaluateFramed v H)
        (32*(rawGraphNoise d q N Dv A + tailEnvelope (1/16 : ℝ) N))} ≤
        ENNReal.ofReal (1/((b : ℝ)*(d : ℝ)^2)) := by
  filter_upwards [eventually_freshBoundary_metadata 0 (by norm_num),
    eventually_centeredSampleCovariance_norm_failure_le_fraction (2*b) (by omega),
    eventually_ge_atTop (max 1 (2*b))]
    with d hmeta hcov hd H N Dv q A γ hH hA hq hbudget m hcal hγ hγ1
  obtain ⟨hdpos, -, hsmall, -, -⟩ := hmeta N Dv hbudget
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hmR : (m : ℝ) ≤ (d : ℝ)^2 := by
    have hr : (m : ℝ)/(d : ℝ)^2 ≤ 1 := by linarith only [hcal, hγ1]
    simpa only [one_mul] using (div_le_iff₀ (sq_pos_of_pos hdR)).mp hr
  have hm : m ≤ d^2 := by exact_mod_cast hmR
  let R : ℝ := (4*(A*4^Dv))*(d : ℝ)^(1/16 : ℝ)
  let C : Set (Fin m → Fin d → ℝ) := {v | (d : ℝ)^(-7/16 : ℝ) < ‖centeredSampleCovariance v‖}
  let S : Set (Fin m → Fin d → ℝ) := {v | R < ‖evaluateFramed v H‖}
  have hrad : 8*(d : ℝ)^(-7/16 : ℝ)*R ≤
      32*(rawGraphNoise d q N Dv A + tailEnvelope (1/16 : ℝ) N) := by
    have he : (d : ℝ)^(-7/16 : ℝ)*(d : ℝ)^(1/16 : ℝ) = (d : ℝ)^(-3/8 : ℝ) := by
      rw [←Real.rpow_add hdR]
      norm_num
    have hr : A*4^Dv*(d : ℝ)^(-3/8 : ℝ) ≤
        rawGraphNoise d q N Dv A + tailEnvelope (1/16 : ℝ) N := by
      apply le_trans _ (coarse_radius_le_original_noise_add_tail hA hq)
      gcongr
      norm_num
    calc
      _ = 32*(A*4^Dv*((d : ℝ)^(-7/16 : ℝ)*(d : ℝ)^(1/16 : ℝ))) := by dsimp [R]; ring
      _ = 32*(A*4^Dv*(d : ℝ)^(-3/8 : ℝ)) := by rw [he]
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by norm_num)
  have hsub : {v : Fin m → Fin d → ℝ | ¬QFBound
        (fullOuterCovarianceInitial H v - (2*γ) • evaluateFramed v H)
        (32*(rawGraphNoise d q N Dv A + tailEnvelope (1/16 : ℝ) N))} ⊆ C ∪ S := by
    intro v hv
    by_contra hn
    have hc : ‖centeredSampleCovariance v‖ ≤ (d : ℝ)^(-7/16 : ℝ) :=
      le_of_not_gt (fun hh => hn (Or.inl hh))
    have hs : ‖evaluateFramed v H‖ ≤ R := le_of_not_gt (fun hh => hn (Or.inr hh))
    exact hv ((fullOuterCovarianceInitial_centered_qfBound H hH.1 v hcal hc hs).mono hrad)
  have hS := originalSource_norm_gate_failure_le (T := mpLongInverseCap 0 d N)
    hdpos H hH.1 hH.2.1 hA hH.2.2 hγ hγ1 hcal hsmall
  have hSbound : gaussianSample d m S ≤ ENNReal.ofReal (1/((2*b : ℕ)*(d : ℝ)^2)) := by
    apply hS.trans
    apply ENNReal.ofReal_le_ofReal
    have hbd : (2*b : ℝ) ≤ d := by exact_mod_cast (show 2*b ≤ d by omega)
    have hpow : (d : ℝ) ≤ (d : ℝ)^5 := by
      simpa only [pow_one] using pow_le_pow_right₀ hd1 (by norm_num : 1 ≤ 5)
    apply (div_le_div_iff₀ (pow_pos hdR 7) (by positivity : 0 < (2*b : ℕ)*(d : ℝ)^2)).mpr
    have hh := mul_le_mul_of_nonneg_right (hbd.trans hpow) (sq_nonneg (d : ℝ))
    push_cast
    nlinarith only [hh]
  have htotal := (measure_mono hsub).trans ((measure_union_le C S).trans
    (add_le_add (hcov m hm) hSbound))
  have hsum : ENNReal.ofReal (1/((2*b : ℕ)*(d : ℝ)^2)) +
      ENNReal.ofReal (1/((2*b : ℕ)*(d : ℝ)^2)) = ENNReal.ofReal (1/((b : ℝ)*(d : ℝ)^2)) := by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    push_cast
    field_simp [hdR.ne', hbR.ne']
    <;> ring
  simpa only [hsum] using htotal

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_initial_inverse_source_bound` -/

section

open Matrix MeasureTheory Polynomial Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  CompressedLiftGram VerticalLongFiniteCoefficients VerticalCoarseEnvelope
  FreshBoundaryMetadata MPInverse
variable {d m : ℕ}

/-- The actual lower-order inverse receiver term; its size is obtained in
Frobenius energy, with no claim that the projection contracts operator norm. -/
noncomputable def scaledInverseSource (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  (2/(d : ℝ)) • constraintImage v (evaluateFramed v H)

theorem scaledInverseSource_qfBound (hd : 0 < d)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) {F : ℝ}
    (hG : IsUnit (offdiagGram v).det) (hF : 0 ≤ F)
    (hsource : ‖evaluateFramed v H‖ ≤ 4*F*(d : ℝ)^(1/16 : ℝ)) :
    QFBound (scaledInverseSource H v) (8*F*(d : ℝ)^(-7/16 : ℝ)) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdiag (i : Fin d) : evaluateFramed v H i i = 0 := by
    simp only [evaluateFramed, Finsupp.linearCombination_apply, Finsupp.sum,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, FramedShape.matrix_diag_eq_zero,
      mul_zero, Finset.sum_const_zero]
  have hOff := offdiagProjection_eq_self_of_diag_zero _ hdiag
  have himage : frobInner (constraintImage v (evaluateFramed v H))
      (constraintImage v (evaluateFramed v H)) ≤ frobInner (evaluateFramed v H)
        (evaluateFramed v H) :=
    offdiagInverseProjection_frob_le v hG _ hOff
  have hsourceEnergy : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤
      (d : ℝ)*(4*F*(d : ℝ)^(1/16 : ℝ))^2 :=
    (frobInner_self_le_dim_mul_opNorm_sq _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsource 2) hdR.le)
  have hpow (a : ℝ) : ((d : ℝ)^a)^2 = (d : ℝ)^(a*2) := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hdR.le]
    norm_num
  have hexp : (d : ℝ)^(-(7/8) : ℝ) = (d : ℝ)^(1/8 : ℝ)/(d : ℝ) := by
    rw [show (-(7/8) : ℝ) = 1/8-1 by norm_num, Real.rpow_sub hdR, Real.rpow_one]
  have hscalar : (2/(d : ℝ))^2*((d : ℝ)*(4*F*(d : ℝ)^(1/16 : ℝ))^2) =
      (8*F*(d : ℝ)^(-7/16 : ℝ))^2 := by
    simp only [mul_pow, hpow]
    norm_num
    rw [hexp]
    field_simp
    <;> ring
  have hsym : (scaledInverseSource H v).IsSymm := (offdiagLift_isSymm v _).smul _
  apply QFBound_of_frobInner_self_le hsym (by positivity)
  change frobInner ((2/(d : ℝ)) • constraintImage v (evaluateFramed v H))
    ((2/(d : ℝ)) • constraintImage v (evaluateFramed v H)) ≤ _
  rw [frob_smul_self]
  apply (mul_le_mul_of_nonneg_left himage (sq_nonneg _)).trans
  calc
    _ ≤ (2/(d : ℝ))^2*((d : ℝ)*(4*F*(d : ℝ)^(1/16 : ℝ))^2) := by
      nlinarith only [mul_le_mul_of_nonneg_left hsourceEnergy
        (show 0 ≤ (2/(d : ℝ))^2 by positivity)]
    _ = _ := hscalar

/-- The lower-order inverse source term fits the original radius with any
prescribed inverse-square failure share, on the original MP event. -/
theorem eventually_scaledInverseSource_failure_le (b : ℕ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → 1 ≤ q →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀m : ℕ, (m : ℝ)/(d : ℝ)^2 = γ/2 → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (scaledInverseSource H v)
          (8*(rawGraphNoise d q N Dv A + tailEnvelope (1/16 : ℝ) N))} ≤
        ENNReal.ofReal (1/((b : ℝ)*(d : ℝ)^2)) := by
  filter_upwards [eventually_freshBoundary_metadata 0 (by norm_num),
    eventually_ge_atTop (max 1 b)]
    with d hmeta hd H N Dv q A γ hH hA hq hbudget m hcal hγ hγ1
  obtain ⟨hdpos, -, hsmall, -, -⟩ := hmeta N Dv hbudget
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hrad : 8*(A*4^Dv)*(d : ℝ)^(-7/16 : ℝ) ≤
      8*(rawGraphNoise d q N Dv A + tailEnvelope (1/16 : ℝ) N) := by
    have hr : A*4^Dv*(d : ℝ)^(-7/16 : ℝ) ≤
        rawGraphNoise d q N Dv A + tailEnvelope (1/16 : ℝ) N := by
      apply le_trans _ (coarse_radius_le_original_noise_add_tail hA hq)
      have hp : (4 : ℝ)^Dv ≤ 8^Dv := by gcongr; norm_num
      have he : (d : ℝ)^(-7/16 : ℝ) ≤ (d : ℝ)^(-3/8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp hA) he (by positivity) (by positivity)
    nlinarith only [hr]
  have hS := originalSource_norm_gate_failure_le (T := mpLongInverseCap 0 d N)
    hdpos H hH.1 hH.2.1 hA hH.2.2 (by linarith only [hγ]) hγ1 hcal hsmall
  apply (measure_mono (μ := gaussianSample d m) ?_).trans
    (hS.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro v hv
    by_contra hn
    have hs : ‖evaluateFramed v H‖ ≤ 4*(A*4^Dv)*(d : ℝ)^(1/16 : ℝ) :=
      le_of_not_gt hn
    exact hv.2 ((scaledInverseSource_qfBound hdpos H v
      (isUnit_det_of_mp_window hγ hγ1 hv.1)
      (by positivity) hs).mono hrad)
  · have hbd : (b : ℝ) ≤ d := by exact_mod_cast (show b ≤ d by omega)
    have hpow : (d : ℝ) ≤ (d : ℝ)^5 := by
      simpa only [pow_one] using pow_le_pow_right₀ hd1 (by norm_num : 1 ≤ 5)
    apply (div_le_div_iff₀ (pow_pos hdR 7) (by positivity : 0 < (b : ℝ)*(d : ℝ)^2)).mpr
    have hh := mul_le_mul_of_nonneg_right (hbd.trans hpow) (sq_nonneg (d : ℝ))
    nlinarith only [hh]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_initial_number_reduction` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
variable {d m : ℕ}

noncomputable def boundaryNumberDefect :
    PolyMat (Fin m×Fin d) d→ₗ[ℝ]PolyMat (Fin m×Fin d) d :=
  boundaryNumberOperator-(2 : ℝ) • LinearMap.id

noncomputable def freshBoundaryNumberClosed (K : PolyMat (Fin m×Fin d) d) :
    PolyMat (Fin m×Fin d) d := fun i j=>if i=j then 0 else
      ∑r : Fin m, MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
        (columnNumberOperator i (freshClosedRow r K)+columnNumberOperator j (freshClosedRow r K))

/-- Both ordinary output-coordinate derivatives survive the exact number
rule. The variance factor is already included in freshOuterDerivative. -/
theorem boundaryNumberDefect_freshUnrestricted (K : PolyMat (Fin m×Fin d) d) :
    boundaryNumberDefect (freshUnrestrictedPolynomial K)=
      freshBoundaryNumberClosed K-(2 : ℝ) • freshOuterDerivativePolynomial K := by
  apply Matrix.ext
  intro i j
  change columnNumberOperator i (if i=j then 0 else ∑r : Fin m,
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*freshClosedRow r K)+
    columnNumberOperator j (if i=j then 0 else ∑r : Fin m,
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*freshClosedRow r K)-
    (2 : ℝ) • (if i=j then 0 else ∑r : Fin m,
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*freshClosedRow r K)=
    (if i=j then 0 else ∑r : Fin m, MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
      (columnNumberOperator i (freshClosedRow r K)+columnNumberOperator j (freshClosedRow r K)))-
    (2 : ℝ) • (if i=j then 0 else (d : ℝ)⁻¹ • ∑r : Fin m,
      (MvPolynomial.X (r,j)*MvPolynomial.pderiv (r,i) (freshClosedRow r K)+
        MvPolynomial.X (r,i)*MvPolynomial.pderiv (r,j) (freshClosedRow r K)))
  by_cases hij : i=j
  · simp only [ite_eq_left hij]
    change columnNumberLinear i 0+columnNumberLinear j 0-(2 : ℝ) • 0=0-(2 : ℝ) • 0
    simp only [map_zero, smul_zero, add_zero, sub_zero]
  · simp only [ite_eq_right hij, columnNumberOperator_sum]
    rw [←Finset.sum_add_distrib]
    simp_rw [boundaryNumber_outer_product _ i j hij]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ←Finset.smul_sum]
    module

theorem freshClosedRow_framed_eq_stem_zero (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (r : Fin m) :
    freshClosedRow r (framedPolynomial d m H)=freshConstraintStemPolynomial H 0 r := by
  change sourceConstraintRow r (freshSourceLinear r (framedPolynomial d m H))=_
  simp only [framedPolynomial, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    freshConstraintStemPolynomial, FramedShape.stem]
  apply Finset.sum_congr rfl
  intro τ hτ
  congr 1
  exact freshClosedRow_source τ (hrow τ hτ) r

theorem selectedRootRow_framed_eq_half_freshNumber (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (hcol : ∀τ∈H.support, τ.RegularColumns)
    (r : Fin m) (i j k : Fin d) :
    selectedRootRow r i j k (framedPolynomial d m H)=
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
        ((1/2 : ℝ) • columnNumberOperator k (freshClosedRow r (framedPolynomial d m H))) := by
  have hs := selectedRootRow_stem_eq_half_columnNumber H hrow hcol 0 r i j k
  rw [stemSourcePolynomial_zero, ←freshClosedRow_framed_eq_stem_zero H hrow r] at hs
  exact hs

theorem selectedPair_framed_eq_half_freshBoundaryNumber (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (hcol : ∀τ∈H.support, τ.RegularColumns) :
    selectedCollisionPolynomial Prod.fst (framedPolynomial d m H)+
      selectedCollisionPolynomial Prod.snd (framedPolynomial d m H)=
      (1/2 : ℝ) • freshBoundaryNumberClosed (framedPolynomial d m H) := by
  apply Matrix.ext
  intro i j
  change (if i=j then 0 else ∑r : Fin m, selectedRootRow r i j i (framedPolynomial d m H))+
    (if i=j then 0 else ∑r : Fin m, selectedRootRow r i j j (framedPolynomial d m H))=
    (1/2 : ℝ) • (if i=j then 0 else ∑r : Fin m,
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
        (columnNumberOperator i (freshClosedRow r (framedPolynomial d m H))+
          columnNumberOperator j (freshClosedRow r (framedPolynomial d m H))))
  by_cases hij : i=j
  · simp only [ite_eq_left hij, add_zero, smul_zero]
  · simp only [ite_eq_right hij, selectedRootRow_framed_eq_half_freshNumber H hrow hcol,
      Finset.smul_sum, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    simp only [mul_add, mul_smul_comm, smul_add]

/-- The checked occupied correction enters a literal number-operator
identity for the actual sourceDerivativeInitial polynomial. The radial
source and both selected contact branches remain explicit. -/
theorem initialDerivative_number_eq_selected_covariance_occupied (H : FramedCombination)
    (hH : H∈horizontalSpace) :
    boundaryNumberDefect (initialDerivativeMatrixPolynomial H)=
      (2 : ℝ) • freshBoundaryNumberClosed (framedPolynomial d m H)-
      (3 : ℝ) • boundaryNumberDefect (offdiagConstraintPoly (framedPolynomial d m H))+
      (1/2 : ℝ) • boundaryNumberDefect (radialConstraintLiftPolynomial (framedPolynomial d m H))-
      (4 : ℝ) • fullOuterCovariancePolynomial (framedPolynomial d m H)+
      (4 : ℝ) • occupiedOuterDerivativePolynomial H := by
  have hn := boundaryNumberDefect_freshUnrestricted (framedPolynomial d m H)
  rw [freshUnrestrictedPolynomial_framed_eq_initial_and_radial H hH, map_add, map_sub,
    map_smul, map_smul, map_smul,
    freshOuterDerivative_horizontal_eq_covariance_sub_occupied H hH] at hn
  linear_combination (norm:=module) (2 : ℝ) • hn

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_kernel_collapse` -/

section

open Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion GaussianPolynomialEnergy MPInsertion.GaussianIBP CompressedLiftGram
  HorizontalMPEvolution MPInverse
variable {d m : ℕ}

/-- The literal signed actual stems, including both j=0 and j=T. -/
noncomputable def finiteSignedActualStemPolynomial (H : FramedCombination) (T : ℕ) :
    PolyMat (Fin m×Fin d) d :=
  ∑j∈Finset.range (T+1),(-1 : ℝ)^j • stemSourcePolynomial H j

/-- On the constraint kernel every nonterminal raw primitive has one
constant coefficient. The exceptional final coefficient is kept exactly. -/
theorem rawPrimitive_kernel_sum_collapse {V : Type*} [AddCommGroup V] [Module ℝ V]
    (γ : ℝ) (hγ : γ≠1) (T : ℕ) (f : ℕ→ V) :
    (∑j∈Finset.range (T+1),(-1 : ℝ)^j •
      ((rawMPPrimitivePolynomial γ (T-j)).coeff 0 •f j))=
      (1/(1-γ)) • (∑j∈Finset.range (T+1),(-1 : ℝ)^j •f j)+
      (γ/(1-γ)^2) • ((-1 : ℝ)^T •f T) := by
  have hzero : (rawMPPrimitivePolynomial γ 0).coeff 0=1/(1-γ)^2 := by
    rw [rawMPPrimitivePolynomial_zero_formula,signedOrthogonalMode_zero]
    simp only [Polynomial.coeff_smul,coeff_one,ite_true,smul_eq_mul,mul_one]
  have hmain : (∑j∈Finset.range T,(-1 : ℝ)^j •
      ((rawMPPrimitivePolynomial γ (T-j)).coeff 0 •f j))=
      (1/(1-γ)) • (∑j∈Finset.range T,(-1 : ℝ)^j •f j) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjT : j< T := Finset.mem_range.mp hj
    have hpos : T-j=(T-j-1)+1 := by omega
    rw [hpos,rawMPPrimitivePolynomial_succ_coeff_zero γ hγ]
    simp only [smul_smul,mul_comm]
  have hden : 1-γ≠0 := sub_ne_zero.mpr (Ne.symm hγ)
  have hc : 1/(1-γ)^2=1/(1-γ)+γ/(1-γ)^2 := by
    field_simp
    ring
  simp only [Finset.sum_range_succ,Nat.sub_self,hzero,smul_add]
  rw [hmain,hc,add_smul,smul_add]
  simp only [smul_smul]
  module

/-- The signed created sources are the same linear creation operator on
the finite actual signed stem sum; no MP replacement of the stems occurs. -/
theorem sum_principalCreatedSource_eq_jointCreated_finite_signed_stem
    (H : FramedCombination) (v : Fin m→ Fin d→ℝ) (T : ℕ) :
    (∑j∈Finset.range (T+1),(-1 : ℝ)^j •principalCreatedSource H v j)=
      evalPolyMatrix (fun rc=>v rc.1 rc.2)
        (jointCreatedOperator (-finiteSignedActualStemPolynomial H T)) := by
  simp only [finiteSignedActualStemPolynomial,map_neg,map_sum,map_smul,
    principalCreatedSource,smul_neg,Finset.sum_neg_distrib]

/-- The complete zero-mode response is one creation operator applied to
the finite signed actual stem sum, plus the literal final endpoint. This
identity also holds for T=0, so no artificial endpoint exception is needed. -/
theorem principalKernelResponse_eq_collapsed_signed_stem
    (H : FramedCombination) (v : Fin m→ Fin d→ℝ) (γ : ℝ) (hγ : γ≠1) (T : ℕ) :
    principalKernelResponse H v γ T=
      (1/(1-γ)) • (((LinearMap.id : Mat d→ₗ[ℝ] Mat d)-constraintImage v)
        (evalPolyMatrix (fun rc=>v rc.1 rc.2)
          (jointCreatedOperator (-finiteSignedActualStemPolynomial H T))))+
      (γ/(1-γ)^2) • ((-1 : ℝ)^T •
        (principalCreatedSource H v T-constraintImage v (principalCreatedSource H v T))) := by
  rw [principalKernelResponse,rawPrimitive_kernel_sum_collapse γ hγ]
  congr 1
  rw [LinearMap.sub_apply,LinearMap.id_apply]
  rw [←sum_principalCreatedSource_eq_jointCreated_finite_signed_stem]
  simp only [smul_sub,Finset.sum_sub_distrib,map_sum,map_smul]

/-- The literal full principal response now has just the collapsed kernel,
the final endpoint, and the decaying positive-spectrum response. -/
theorem principalCreatedResponse_eq_collapsed_signed_stem_add_image
    (H : FramedCombination) (v : Fin m→ Fin d→ℝ)
    (hG : IsUnit (offdiagGram v).det) (γ : ℝ) (hγ : γ≠1) (T : ℕ) :
    principalCreatedResponse H v γ T=
      ((1/(1-γ)) • (((LinearMap.id : Mat d→ₗ[ℝ] Mat d)-constraintImage v)
        (evalPolyMatrix (fun rc=>v rc.1 rc.2)
          (jointCreatedOperator (-finiteSignedActualStemPolynomial H T))))+
      (γ/(1-γ)^2) • ((-1 : ℝ)^T •
        (principalCreatedSource H v T-constraintImage v (principalCreatedSource H v T))))+
      principalImageResponse H v γ T := by
  rw [principalCreatedResponse_eq_kernel_add_image H v hG,
    principalKernelResponse_eq_collapsed_signed_stem H v γ hγ]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_kernel_endpoint` -/

section

open Matrix Polynomial Filter MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  CompressedLiftGram MPInverse WrapTelescope HorizontalMPEvolution MPInsertion
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied Quantitative DoubleHit
  VerticalCoarseEnvelope HorizontalSpaceSupport HomogeneousSourceSlices SingleHitMoments
  GaussianCreationMoment DoubleHitMoments
variable {d m : ℕ}

/-- The exact terminal correction in the collapsed principal kernel. -/
noncomputable def principalKernelEndpoint (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  (γ/(1-γ)^2) • ((-1 : ℝ)^T •
    (principalCreatedSource H v T-constraintImage v (principalCreatedSource H v T)))

theorem constraintImage_eq_offdiagInverseProjection (v : Fin m → Fin d → ℝ)
    (X : Mat d) : constraintImage v X = offdiagInverseProjection v X := rfl

theorem principalKernelEndpoint_zero (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    principalKernelEndpoint 0 v γ T = 0 := by
  simp [principalKernelEndpoint, principalCreatedSource, stemSourcePolynomial]

/-- The terminal term is controlled by the already proved geometric source event. -/
theorem principalKernelEndpoint_qf_of_momentSum (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) {γ F : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hF : 0 ≤ F) (hd : 1 ≤ d) (T : ℕ)
    (hW : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hgood : principalGeometricMomentSum H v T ≤ (F^2*(d : ℝ)^4)^16)
    (hdecay : 8000000*(T+1 : ℝ)^2*(15/16 : ℝ)^T ≤ (d : ℝ)^(-10 : ℝ)) :
    QFBound (principalKernelEndpoint H v γ T) (F*(d : ℝ)^(-3/8 : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one hd1
  have hsource := principalGeometricMomentSum_controls_sources H v T (by positivity) hgood T le_rfl
  have hoff : offdiagProjection d (principalCreatedSource H v T) = principalCreatedSource H v T := by
    apply Matrix.ext
    intro i j
    by_cases hij : i=j
    · subst j
      simp [offdiagProjection_apply, SeedAlgebra.seedOffDiag, principalCreatedSource_diag]
    · simp [offdiagProjection_apply, SeedAlgebra.seedOffDiag, hij]
  have hbase := JacobiKernel.qfBound_sub_offdiagInverseProjection v
    (isUnit_det_of_mp_window hγ hγ1 hW) (principalCreatedSource_isSymm H v T) hoff
    (ρ := F*(d : ℝ)^2*(15/16 : ℝ)^T) (by positivity)
    (by convert hsource using 1; ring)
  have hcoeff : |γ/(1-γ)^2| ≤ 12 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ γ/(1-γ)^2)]
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < 1-γ))).mpr
    nlinarith [sq_nonneg (γ-3/4)]
  have hpow : 24*(15/16 : ℝ)^T ≤ (d : ℝ)^(-10 : ℝ) := by
    apply le_trans _ hdecay
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    nlinarith [sq_nonneg (T : ℝ)]
  have hscaled := (hbase.smul ((-1 : ℝ)^T)).smul (γ/(1-γ)^2)
  rw [←constraintImage_eq_offdiagInverseProjection] at hscaled
  change QFBound (principalKernelEndpoint H v γ T) _ at hscaled
  apply hscaled.mono
  rw [abs_neg_one_pow, one_mul]
  calc
    _ ≤ 12*(2*(F*(d : ℝ)^2*(15/16 : ℝ)^T)) := by gcongr
    _ = F*((d : ℝ)^2*(24*(15/16 : ℝ)^T)) := by ring
    _ ≤ F*((d : ℝ)^2*(d : ℝ)^(-10 : ℝ)) := by gcongr
    _ = F*(d : ℝ)^(-8 : ℝ) := by
      rw [←Real.rpow_natCast (d : ℝ) 2, ←Real.rpow_add hd0]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)) hF

/-- A source-uniform moment gate for every actual created stem at the literal cap. -/
theorem eventually_principalGeometricMomentSum_failure_le (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A γ : ℝ),
      HorizontalBudget H Dv A → 0 < A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀ m : ℕ, (m : ℝ)/(d : ℝ)^2 = γ/2 → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | ((A*4^Dv)^2*(d : ℝ)^4)^16 <
        principalGeometricMomentSum H v (mpLongInverseCap κ d N)} ≤
        ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
  filter_upwards [eventually_doubleHit_polynomial_metadata κ ((2 : ℝ)^145) 15
    (by linarith only [hκ]) (by positivity), eventually_ge_atTop (1 : ℕ)]
    with d hmeta hd1 H N Dv A γ hH hA0 hbudget m hcal hγ hγ1
  obtain ⟨hd,hsmall,hnumeric⟩ := hmeta N Dv hbudget
  let T := mpLongInverseCap κ d N
  let F : ℝ := A*4^Dv
  let C : ℝ := (2 : ℝ)^145*(Dv+T+2 : ℝ)^15
  have hA : 0 ≤ A := hA0.le
  have hF : 0 < F := by dsimp [F]; positivity
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : (m : ℝ) ≤ (d : ℝ)^2 := by
    have hr : (m : ℝ)/(d : ℝ)^2 ≤ 1 := by linarith only [hcal,hγ1]
    exact (div_le_iff₀ (sq_pos_of_pos hdR)).mp hr |>.trans_eq (one_mul _)
  have hmoment (j : ℕ) (hj : j≤ T) :
      (∫v : Fin m → Fin d → ℝ,
        frobInner (principalCreatedSource H v j) (principalCreatedSource H v j)^16
          ∂gaussianSample d m)≤(d : ℝ)*(C*F*(7/8 : ℝ)^j)^32 := by
    have hs := integral_jointCreated_stem_geometric_le hd hm H (horizontalSpace_support hH.1)
      (fun n v=>evaluate_framedSquareSlice_isSymm v H hH.1 n) hH.2.1 hA hH.2.2
      (by linarith only [hγ] : 0≤γ) hγ1 hcal hsmall j hj
    have he : (∫v : Fin m → Fin d → ℝ,
        frobInner (principalCreatedSource H v j) (principalCreatedSource H v j)^16
          ∂gaussianSample d m)=
      ∫v : Fin m → Fin d → ℝ,frobInner
        (evalPolyMatrix (fun rc=>v rc.1 rc.2) (jointCreatedOperator (stemSourcePolynomial H j)))
        (evalPolyMatrix (fun rc=>v rc.1 rc.2) (jointCreatedOperator (stemSourcePolynomial H j)))^16
          ∂gaussianSample d m := by
      simp only [principalCreatedSource,map_neg,frobInner_eq_sum,Matrix.neg_apply,neg_mul_neg]
    rw [he]
    apply hs.trans
    have hc := jointCreated_geometric_coefficient_le Dv T
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    apply pow_le_pow_left₀ (by dsimp [singleHitMomentNumerator,freshRowMomentConstant,columnOccupancyMomentConstant]; positivity)
    change (Dv+1 : ℝ)*(8*(singleHitMomentNumerator (4*(Dv+T))+1)*F*(7/8 : ℝ)^j)≤_
    calc
      _ = ((Dv+1 : ℝ)*8*(singleHitMomentNumerator (4*(Dv+T))+1))*F*(7/8 : ℝ)^j := by ring
      _ ≤ _ := by dsimp only [C];gcongr
  have hMean := integral_principalGeometricMomentSum_le H T (show 0≤ C by dsimp [C];positivity)
    hF.le hmoment
  exact principalGeometricMomentSum_failure_le hd H T hF hMean
    (principalImage_numeric_of_metadata d T hd1 hnumeric)

/-- The original endpoint needs no additional source-family hypothesis. -/
theorem eventually_principalKernelEndpoint_failure_le (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → 1 ≤ q →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀ m : ℕ, (m : ℝ)/(d : ℝ)^2 = γ/2 → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (principalKernelEndpoint H v γ (mpLongInverseCap κ d N))
          (rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N)} ≤
        ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
  filter_upwards [eventually_principalGeometricMomentSum_failure_le κ hκ,
    eventually_principalImage_receiver_decay κ hκ, eventually_ge_atTop (1 : ℕ)]
    with d hmoment hdecay hd H N Dv q A γ hH hA hq hbudget m hcal hγ hγ1
  have hradius : A*4^Dv*(d : ℝ)^(-3/8 : ℝ) ≤
      rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N := by
    apply le_trans _ (coarse_radius_le_original_noise_add_tail hA hq)
    gcongr
    norm_num
  by_cases hAz : A=0
  · have hHz : H=0 := eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    have hRad : 0 ≤ rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N :=
      (show 0 ≤ A*4^Dv*(d : ℝ)^(-3/8 : ℝ) by positivity).trans hradius
    apply le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro v ⟨hW,hbad⟩
    exact (hbad (by rw [hHz,principalKernelEndpoint_zero]; exact QFBound.zero hRad)).elim
  apply (measure_mono (μ:=gaussianSample d m) ?_).trans
    (hmoment H N Dv A γ hH (lt_of_le_of_ne hA (Ne.symm hAz)) hbudget m hcal hγ hγ1)
  rintro v ⟨hW,hbad⟩
  by_contra hn
  exact hbad ((principalKernelEndpoint_qf_of_momentSum H v hγ hγ1
    (by positivity : 0 ≤ A*4^Dv) hd (mpLongInverseCap κ d N) hW
    (le_of_not_gt hn) (hdecay N)).mono hradius)

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_kernel_assembly` -/

section

open Matrix Polynomial Filter MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  CompressedLiftGram MPInverse MPInsertion WrapTelescope MPInsertion.GaussianIBP
variable {d m : ℕ}

/-- The projected finite signed actual created source, before its bounded scalar coefficient. -/
noncomputable def principalSignedCreatedKernel (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (T : ℕ) : Mat d :=
  ((LinearMap.id : Mat d →ₗ[ℝ] Mat d)-constraintImage v)
    (evalPolyMatrix (fun rc=>v rc.1 rc.2)
      (jointCreatedOperator (-finiteSignedActualStemPolynomial H T)))

theorem principalKernelResponse_eq_signedCreatedKernel_add_endpoint
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : γ≠1) (T : ℕ) :
    principalKernelResponse H v γ T =
      (1/(1-γ)) • principalSignedCreatedKernel H v T + principalKernelEndpoint H v γ T :=
  principalKernelResponse_eq_collapsed_signed_stem H v γ hγ T

theorem principalKernelResponse_qf_of_signedCreatedKernel
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) {γ R S : ℝ}
    (_hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (hR : 0 ≤ R) (T : ℕ)
    (hmain : QFBound (principalSignedCreatedKernel H v T) R)
    (hend : QFBound (principalKernelEndpoint H v γ T) S) :
    QFBound (principalKernelResponse H v γ T) (4*R+S) := by
  have hscalar : |1/(1-γ)| ≤ 4 := by
    rw [abs_of_nonneg (div_nonneg (by norm_num) (by linarith) : 0 ≤ 1/(1-γ))]
    apply (div_le_iff₀ (by linarith : 0 < 1-γ)).mpr
    linarith
  rw [principalKernelResponse_eq_signedCreatedKernel_add_endpoint H v (by linarith) T]
  exact ((hmain.smul (1/(1-γ))).add hend).mono (by nlinarith)

/-- It suffices to bound the finite signed created source. The literal endpoint,
its original cap, and its 1/128 failure reserve are supplied by proved estimates. -/
theorem principalKernel_exists_of_signedCreatedKernel
    {ε : ℝ} {a : ℕ} {m : ℕ→ℕ} {γ : ℕ→ℝ}
    (h : AdmissibleFamily ε a m γ) (rMax : ℝ := 1) (hRatio : 1/16 < rMax := by norm_num)
    (hmain : ∃ κ₀ : ℝ, 1280 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      ∃ C r : ℝ, 0< C ∧ 0< r ∧ r< rMax ∧
        ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
          HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
          (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
          gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
            QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
              (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
            ¬QFBound (principalSignedCreatedKernel H v (mpLongInverseCap κ d N))
              (C*(rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A+
                (1+RH)*tailEnvelope r N))} ≤ ENNReal.ofReal (1/(128*(d : ℝ)^2))) :
    ∃ κ₀ : ℝ, 1280 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      ∃ C r : ℝ, 0< C ∧ 0< r ∧ r< rMax ∧
        ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
          HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
          (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
          gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
            QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
              (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
            ¬QFBound (principalKernelResponse H v (γ d) (mpLongInverseCap κ d N))
              (C*(rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A+
                (1+RH)*tailEnvelope r N))} ≤ ENNReal.ofReal (2/(128*(d : ℝ)^2)) := by
  obtain ⟨κ₀,hκ₀,hm⟩ := hmain
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hκ
  obtain ⟨C,r,hC,hr,hr1,hm⟩ := hm κ hκ
  refine ⟨4*C+1,max r (1/16),by positivity,lt_of_lt_of_le hr (le_max_left _ _),
    max_lt hr1 hRatio,?_⟩
  filter_upwards [hm,eventually_principalKernelEndpoint_failure_le κ (hκ₀.trans hκ),
    h.calibrated,h.aspect_range,eventually_sharpenedTraceOrder ε]
    with d hm he hcal hwindow horder H N Dv A RH hH hA hRH hbudget
  have hratio : (m d : ℝ)/(d : ℝ)^2 = γ d/2 := by rw [hcal,aspect]; ring
  have hq : 1 ≤ sharpenedTraceOrder ε d := by have hh := horder.2.1; omega
  let noise := rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A
  let B := noise+(1+RH)*tailEnvelope (max r (1/16)) N
  let R := C*(noise+(1+RH)*tailEnvelope r N)
  let S := noise+tailEnvelope (1/16) N
  let MainBad : Set (Fin (m d)→ Fin d→ℝ) := {v |
    QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
      (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
    ¬QFBound (principalSignedCreatedKernel H v (mpLongInverseCap κ d N)) R}
  let EndBad : Set (Fin (m d)→ Fin d→ℝ) := {v |
    QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
      (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
    ¬QFBound (principalKernelEndpoint H v (γ d) (mpLongInverseCap κ d N)) S}
  have htail {s : ℝ} (hs : 0 ≤ s) (hle : s ≤ max r (1/16)) :
      tailEnvelope s N ≤ tailEnvelope (max r (1/16)) N := by
    unfold tailEnvelope
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hle N) (by positivity)
  have hR : R ≤ C*B := mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (htail hr.le (le_max_left _ _)) (by linarith only [hRH] : 0 ≤ 1+RH))) hC.le
  have hS : S ≤ B := by
    apply add_le_add le_rfl
    apply (htail (by norm_num) (le_max_right _ _)).trans
    exact le_mul_of_one_le_left (by unfold tailEnvelope; positivity) (by linarith only [hRH])
  have hR0 : 0 ≤ R := by
    dsimp [R,noise,rawGraphNoise,coefficientMomentFactor,rawCoefficientBudget,tailEnvelope]
    positivity
  have hsub : {v : Fin (m d)→ Fin d→ℝ |
      QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
      ¬QFBound (principalKernelResponse H v (γ d) (mpLongInverseCap κ d N))
        ((4*C+1)*B)} ⊆ MainBad ∪ EndBad := by
    rintro v ⟨hinput,hW,hbad⟩
    by_cases hmv : QFBound (principalSignedCreatedKernel H v (mpLongInverseCap κ d N)) R
    · by_cases hev : QFBound (principalKernelEndpoint H v (γ d) (mpLongInverseCap κ d N)) S
      · exact (hbad ((principalKernelResponse_qf_of_signedCreatedKernel H v hwindow.1
          hwindow.2 hR0 (mpLongInverseCap κ d N) hmv hev).mono (by nlinarith))).elim
      · exact Or.inr ⟨hW,hev⟩
    · exact Or.inl ⟨hinput,hW,hmv⟩
  have hmb : gaussianSample d (m d) MainBad ≤ ENNReal.ofReal (1/(128*(d : ℝ)^2)) :=
    hm H N Dv A RH hH hA hRH hbudget
  have heb : gaussianSample d (m d) EndBad ≤ ENNReal.ofReal (1/(128*(d : ℝ)^2)) :=
    he H N Dv (sharpenedTraceOrder ε d) A (γ d) hH hA hq hbudget
      (m d) hratio hwindow.1 hwindow.2
  apply (measure_mono (μ:=gaussianSample d (m d)) hsub).trans
  apply ((measure_union_le MainBad EndBad).trans (add_le_add hmb heb)).trans_eq
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_ward` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open GaussianPolynomialEnergy MPInsertion.GaussianIBP GaussianMehler GaussianCreationMoment
variable {d m : ℕ}

theorem expectation_creationOperator_mul (i : Fin m×Fin d) (P Q : SamplePoly d m) :
    expectation d m (creationOperator d i P*Q)=
      (d : ℝ)⁻¹*expectation d m (P*MvPolynomial.pderiv i Q) :=
  expectation_creation_mul i P Q

theorem expectation_two_creationOperator_mul (i j : Fin m×Fin d) (P Q : SamplePoly d m) :
    expectation d m (creationOperator d i (creationOperator d j P)*Q)=
      ((d : ℝ)⁻¹)^2*expectation d m (P*MvPolynomial.pderiv j (MvPolynomial.pderiv i Q)) := by
  rw [expectation_creationOperator_mul,expectation_creationOperator_mul]
  ring

theorem expectation_four_creationOperator_mul (i j u v : Fin m×Fin d) (P Q : SamplePoly d m) :
    expectation d m (creationOperator d i (creationOperator d j
      (creationOperator d u (creationOperator d v P)))*Q)=
      ((d : ℝ)⁻¹)^4*expectation d m
        (P*MvPolynomial.pderiv v (MvPolynomial.pderiv u
          (MvPolynomial.pderiv j (MvPolynomial.pderiv i Q)))) := by
  rw [expectation_two_creationOperator_mul,expectation_two_creationOperator_mul]
  ring

/-- Exact four-creation transfer. Every derivative acts on the complete
receiver/test, and no independence of that test from the source is used. -/
theorem expectation_oneFourthRow_mul (r : Fin m) (i j : Fin d)
    (K : PolyMat (Fin m×Fin d) d) (Q : SamplePoly d m) :
    expectation d m (oneFourthRow r i j K*Q)=
      ((d : ℝ)⁻¹)^4*∑u : Fin d,∑v : Fin d, expectation d m
        (singleMaskLinear r i (K u v)*MvPolynomial.pderiv (r,v)
          (MvPolynomial.pderiv (r,u) (MvPolynomial.pderiv (r,j) (MvPolynomial.pderiv (r,i) Q)))) := by
  simp only [oneFourthRow,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,map_sum,
    expectation_four_creationOperator_mul,Finset.mul_sum]

/-- Exact two-creation contact transfer, keeping all four coincidences. -/
theorem expectation_oneSecondRow_mul (r : Fin m) (i j : Fin d)
    (K : PolyMat (Fin m×Fin d) d) (Q : SamplePoly d m) :
    expectation d m (oneSecondRow r i j K*Q)=
      ((d : ℝ)⁻¹)^2*(
        (∑v : Fin d,expectation d m (singleMaskLinear r i (K i v)*
          MvPolynomial.pderiv (r,v) (MvPolynomial.pderiv (r,j) Q)))+
        (∑u : Fin d,expectation d m (singleMaskLinear r i (K u i)*
          MvPolynomial.pderiv (r,u) (MvPolynomial.pderiv (r,j) Q)))+
        (∑v : Fin d,expectation d m (singleMaskLinear r i (K j v)*
          MvPolynomial.pderiv (r,v) (MvPolynomial.pderiv (r,i) Q)))+
        (∑u : Fin d,expectation d m (singleMaskLinear r i (K u j)*
          MvPolynomial.pderiv (r,u) (MvPolynomial.pderiv (r,i) Q)))) := by
  simp only [oneSecondRow,LinearMap.coe_mk,AddHom.coe_mk,add_mul,Finset.sum_mul,map_sum,map_add,
    expectation_two_creationOperator_mul,Finset.mul_sum,mul_add]

/-- The selected source mask is transferred in reverse order. This is the
adjoint needed when comparing the creation Ward to the insertion Ward. -/
theorem expectation_singleMask_mul (r : Fin m) (i : Fin d) (P Q : SamplePoly d m) :
    expectation d m (singleMaskLinear r i P*Q)=
      expectation d m (P*columnOccupancyLinear i (Q-rowOccupancyLinear r Q)) := by
  simp only [singleMaskLinear,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
    sub_mul,map_sub,mul_sub]
  rw [expectation_rowOccupancy_mul,expectation_columnOccupancy_mul,
    expectation_columnOccupancy_mul]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
