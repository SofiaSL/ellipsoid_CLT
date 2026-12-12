import roadmap.critical_fluctuation_rows_entry
import graph.vertical.gaussian.pair_collision_probability
import roadmap.critical_window_construction
import graph.root.pair_coordinate_sum

/-!
# Critical vertical polynomial

This module collects the following parts, each in its own section:

- `critical_fluctuation_rows_tail`: Entrywise tails for the full propagated two-column remainder
- `critical_vertical_poly_base`: The components of the coupled vertical matrix before the identity projection.
- `critical_vertical_poly_entries`: Polynomial entries of the coupled vertical correction
- `critical_vertical_polynomial`: Clearing the projected-identity denominator in the coupled vertical estimate.
-/

/-! ## `critical_fluctuation_rows_tail` -/

section

/-! # Entrywise tails for the full propagated two-column remainder

At any prescribed off-diagonal entry and deterministic spectral test point,
the whole difference between the actual signed collision sum and the
conditioned bilinear kernel has radius arbitrarily close to the inverse
square root of dimension, with a polynomially vanishing exceptional probability.
-/

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap.HorizontalPair
open EllipsoidFitting.Graph Graph.ProperRecursion Graph.OriginalEstimatesProof Quantitative
  Graph.HorizontalJoin.ColumnCollision Graph.PhysicalColumnLeverage
open private row_fluctuation_poly from roadmap.critical_remainder_random_rows

private theorem propagated_column_remainder_poly {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ)
    (x : ℝ) {i j : Fin d} (hij : i≠j) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => propagatedColumnRemainder f K x v i j) := by
  apply IsPolyFn.sum
  intro s hs
  have hs' : 0< s := by have := (Finset.mem_Ico.mp hs).1; omega
  simp_rw [columnRemainder_eq f hs' _ hij]
  apply IsPolyFn.smul
  apply IsPolyFn.add
  · exact IsPolyFn.sum _ fun k _ => (row_fluctuation_poly f (by decide) hij k).mul
      (horizontalRecurrenceLevel_isPolyFn f s j k)
  · apply IsPolyFn.sum
    intro k _
    apply IsPolyFn.mul _ (row_fluctuation_poly f hs' hij.symm k)
    have he (v : Fin m → Fin d → ℝ) : (meanRow f 1 v i j *ᵥ (fun r => v r i)) k =
        horizontalRecurrenceLevel f 1 v i k + (-1)*rowFluctuation f 1 v i j k := by simp [rowFluctuation]
    simp_rw [he]
    exact (horizontalRecurrenceLevel_isPolyFn f 1 i k).add ((row_fluctuation_poly f (by decide) hij k).smul _)

/-- Polynomial exceptional probability at an inverse-square-root radius
with any positive power slack. The bound is uniform in the choice of entry
and deterministic test point on the enlarged edge. -/
theorem calibrated_propagated_column_tail {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    (hη : 0<η) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ i j : Fin d, i≠j → ∀ x : ℝ, |x| ≤ 2+edgeMargin ε d →
      let f := retainedWith ε c (witness hε hu).size d
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η) < |propagatedColumnRemainder f (degree ε d) x v i j|} ≤
        ENNReal.ofReal ((d:ℝ)^(-η/2)) := by
  let A := Real.sqrt 2 * (4*Real.exp 2)
  let C := A * Real.sqrt (2*600000001) * 3
  have hC : 0< C := by dsimp [C,A]; positivity
  have hl := ((isLittleO_log_rpow_atTop (show 0<η/2 by positivity)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (inv_pos.mpr hC)
  filter_upwards [calibrated_propagated_column_remainder hε hu hs fam,levels_le_dimension hε hu,
    hl,(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with d h hdJ hl hl1 hd2 i j hij x hx
  let J := 12*degree ε d+2
  let f := retainedWith ε c (witness hε hu).size d
  let F (v : Fin (m d) → Fin d → ℝ) := |propagatedColumnRemainder f (degree ε d) x v i j|
  have hd : 2≤(d:ℝ) := by exact_mod_cast hd2
  have hd0 : 0<(d:ℝ) := by linarith
  have hd1 : 0<(d:ℝ)-1 := by linarith
  have hJ : (J:ℝ) ≤ levels ε d := by exact_mod_cast polynomialEscapeLength_ge (degree ε) d
  have hJ1 : (1:ℝ) ≤ J := by exact_mod_cast (show 1≤ J by dsimp [J]; omega)
  have hLj := Real.log_le_log (by linarith : (0:ℝ)< J) (hJ.trans hdJ)
  have hL0 := Real.log_nonneg hJ1
  change 1 ≤ Real.log d at hl1
  have hR : 1+Real.sqrt (1+Real.log J) ≤ 3*Real.log d := by
    have hsq := Real.sq_sqrt (by linarith : 0≤1+Real.log J)
    nlinarith only [hL0,hl1,hLj,hsq,sq_nonneg (Real.sqrt (1+Real.log J)-1)]
  have hlog : C*Real.log d ≤ (d:ℝ)^(η/2) := by
    change ‖Real.log d‖ ≤ C⁻¹ * ‖(d:ℝ)^(η/2)‖ at hl
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity),←div_eq_inv_mul] at hl
    linarith only [(le_div_iff₀ hC).mp hl]
  have hS : Real.sqrt (600000001/((d:ℝ)-1)) ≤ Real.sqrt (2*600000001)*(d:ℝ)^(-(1/2:ℝ)) := by
    have ht := Real.sqrt_le_sqrt (show 600000001/((d:ℝ)-1) ≤ (2*600000001)/(d:ℝ) from
      (div_le_div_iff₀ hd1 hd0).mpr (by linarith))
    apply ht.trans_eq
    rw [Real.sqrt_div (by positivity),Real.sqrt_eq_rpow (d:ℝ),div_eq_mul_inv,←Real.rpow_neg hd0.le]
  have hM : (∫ v, F v ∂gaussianSample d (m d)) ≤ (d:ℝ)^(-(1/2:ℝ)+η/2) := by
    apply (h i j hij x hx).trans
    calc
      _ ≤ A * (Real.sqrt (2*600000001)*(d:ℝ)^(-(1/2:ℝ))) * (3*Real.log d) := by
        dsimp only [A]
        gcongr
      _ = C*Real.log d * (d:ℝ)^(-(1/2:ℝ)) := by dsimp only [C]; ring
      _ ≤ (d:ℝ)^(η/2)*(d:ℝ)^(-(1/2:ℝ)) := mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = _ := by rw [←Real.rpow_add hd0,add_comm]
  have hi : Integrable F (gaussianSample d (m d)) := (propagated_column_remainder_poly f (degree ε d) x hij).integrable.abs
  have ht := GaussianPairCollisionProbability.nonnegative_moment_tail_le (gaussianSample d (m d)) F
    (fun _ => abs_nonneg _) 1 (by simpa using hi) ((d:ℝ)^(-(1/2:ℝ)+η)) _ (by positivity) (by simpa using hM)
  apply ht.trans
  apply ENNReal.ofReal_le_ofReal
  rw [pow_one,←Real.rpow_sub hd0]
  apply le_of_eq
  congr 1
  ring
end EllipsoidFitting.Roadmap.HorizontalPair

end

/-! ## `critical_vertical_poly_base` -/

section

/-! The components of the coupled vertical matrix before the identity projection. -/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof Quantitative.polynomialWitness
  CompressedLiftGram CompressedLiftGram.PolynomialDiagonal HorizontalMPEvolution
  VerticalLongFiniteCoefficients MPForcedRecurrence

variable {d m : ℕ}

/-- The signed collision convolution and the Schur corrections computed on the full sample. -/
noncomputable def baseMatrix (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) : Mat d :=
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := directSourceWeight H p v
  rawPrimitiveConvolution v γ
    (forcingPrimitive (-horizontalPositiveInitialCollision H v) (collisionRemainderForcing H v))
    ⌈1280*Real.log (d:ℝ)⌉₊ +
    (1-γ)⁻¹ • (offdiagLift v (trialWeights v γ p w) - diagonal (trialCoordinates v γ p w))

/-- The scalar multiplying the identity projection in the coupled residual. -/
noncomputable def meanCoefficient (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) : ℝ :=
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := directSourceWeight H p v
  (1-γ)⁻¹ * (((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ))

end EllipsoidFitting.Roadmap.VerticalPolynomial

end

/-! ## `critical_vertical_poly_entries` -/

section

/-! # Polynomial entries of the coupled vertical correction

All sums use the same Gaussian sample, including every contraction remainder
and each of the two Schur trial steps. -/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof Quantitative.polynomialWitness
  CompressedLiftGram CompressedLiftGram.PolynomialDiagonal HorizontalMPEvolution
  VerticalLongFiniteCoefficients MPForcedRecurrence WrapProductBridge VerticalRepeatedRowSplit
  FreshBoundaryPairContractions PairLinearization WrapTelescope GramRankOne
open private offdiagFeature_entry_isPolyFn from graph.offdiag.gram.target_aligned_sample_unit

variable {d m : ℕ}
private abbrev Sample (d m : ℕ) := Fin m → Fin d → ℝ
private theorem sub_poly {f g : Sample d m → ℝ} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun v => f v - g v) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using hf.add (hg.smul (-1))

private theorem neg_poly {f : Sample d m → ℝ} (hf : IsPolyFn f) : IsPolyFn (fun v => -f v) := by
  simpa only [neg_one_mul] using hf.smul (-1)

private theorem interaction_poly (τ : FramedShape) (a : Fin m) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d) :
    IsPolyFn (fun v => interaction τ v a s c i j) :=
  ((((IsPolyFn.coord a i).mul (IsPolyFn.coord a j)).mul (IsPolyFn.coord a _)).mul (IsPolyFn.coord a _)).mul
    (τ.toShape.labelingWeight_isPolyFn s c)

private theorem remainder_poly (τ : FramedShape) (i j : Fin d) :
    IsPolyFn (fun v : Sample d m => verticalContractionRemainder τ v i j) := by
  have other (t : FramedShape) :
      IsPolyFn (fun v : Sample d m => otherFreshCoordinateCollision t v i j) := by
    unfold otherFreshCoordinateCollision
    split_ifs with h
    · exact IsPolyFn.const 0
    · refine IsPolyFn.sum _ fun a _ => IsPolyFn.sum _ fun s _ => IsPolyFn.sum _ fun c _ => ?_
      split_ifs
      · exact interaction_poly t a s c i j
      · exact IsPolyFn.const 0
  have pair (t : FramedShape) : IsPolyFn (fun v : Sample d m => boundaryPairRemainder t v i j) := by
    unfold boundaryPairRemainder
    split_ifs
    · exact IsPolyFn.const 0
    · refine IsPolyFn.sum _ fun s _ => IsPolyFn.sum _ fun c _ => ?_
      split_ifs
      · apply IsPolyFn.mul _ (t.toShape.labelingWeight_isPolyFn s c)
        apply IsPolyFn.sum
        intro a _
        simp_rw [pairRemainder_eq_square_sub]
        exact sub_poly (((IsPolyFn.coord a i).pow 2).mul ((IsPolyFn.coord a j).pow 2)) (IsPolyFn.const _)
      · exact IsPolyFn.const 0
  have nonroot : IsPolyFn (fun v : Sample d m => nonrootRepeatedSampleCollision τ v i j) := by
    unfold nonrootRepeatedSampleCollision
    split_ifs
    · exact IsPolyFn.const 0
    · exact IsPolyFn.sum _ fun s _ => IsPolyFn.sum _ fun c _ => IsPolyFn.sum _ fun a _ =>
        interaction_poly τ.wrap (s a.succ) s c i j
  simp only [verticalContractionRemainder,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have root := (VerticalRootPairWick.rootPairRemainder_isPolyFn (m:=m) τ i j).add nonroot
  have both := root.add (((pair τ).add (other τ)).smul (rootPairCoefficient τ d))
  exact (both.add (pair τ.wrap)).add (other τ.wrap)

private theorem primitive_poly (H : FramedCombination) (n : ℕ) (i j : Fin d) :
    IsPolyFn (fun v : Sample d m => forcingPrimitive (-horizontalPositiveInitialCollision H v)
      (collisionRemainderForcing H v) n i j) := by
  have hf (l : ℕ) : IsPolyFn (fun v : Sample d m => collisionRemainderForcing H v l i j) := by
    cases l <;> simp only [collisionRemainderForcing,Matrix.neg_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul]
    all_goals exact neg_poly (IsPolyFn.sum _ fun t _ => (remainder_poly _ i j).smul (H t))
  induction n with
  | zero =>
    simpa only [forcingPrimitive_zero,Matrix.neg_apply,neg_one_mul] using
      (InitialWrapHermite.horizontalPositiveInitialCollision_isPolyFn H i j (m:=m)).smul (-1)
  | succ n ih =>
    exact sub_poly (hf n) ih

private theorem mulVec_poly {a b : ℕ} {A : Sample d m → Matrix (Fin a) (Fin b) ℝ}
    {x : Sample d m → Fin b → ℝ} (hA : ∀ i j, IsPolyFn (fun v => A v i j))
    (hx : ∀ i, IsPolyFn (fun v => x v i)) (i : Fin a) : IsPolyFn (fun v => (A v *ᵥ x v) i) :=
  IsPolyFn.sum Finset.univ fun j _ => (hA i j).mul (hx j)

private theorem constraint_poly {H : Sample d m → Mat d} (hh : ∀ i j, IsPolyFn (fun v => H v i j))
    (a : Fin m) : IsPolyFn (fun v => constraintMap v (H v) a) := by
  simp only [constraintMap_apply,Matrix.mulVec,dotProduct]
  exact IsPolyFn.sum _ fun i _ => (IsPolyFn.coord a i).mul (IsPolyFn.sum _ fun j _ =>
    (hh i j).mul (IsPolyFn.coord a j))

private theorem source_poly (H : FramedCombination) (p : ℝ[X]) (a : Fin m) :
    IsPolyFn (fun v : Sample d m => directSourceWeight H p v a) :=
  mulVec_poly (offdiagGram_polynomial_isPolyFn p) (constraint_poly (evaluateFramed_isPolyFn H)) a

private theorem lift_poly {x : Sample d m → Fin m → ℝ} (hx : ∀ i, IsPolyFn (fun v => x v i))
    (i j : Fin d) : IsPolyFn (fun v => offdiagLift v (x v) i j) := by
  simp_rw [offdiagLift_eq_sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ fun k _ => (hx k).mul (offdiagFeature_entry_isPolyFn k i j)

private theorem action_poly (p : ℝ[X]) {H : Sample d m → Mat d}
    (hH : ∀ i j, IsPolyFn (fun v => H v i j)) (i j : Fin d) :
    IsPolyFn (fun v => aeval (offdiagLiftConstraint v) p (H v) i j) := by
  simp_rw [offdiagLiftConstraint_polynomial_split,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((hH i j).smul _).add (lift_poly (mulVec_poly (offdiagGram_polynomial_isPolyFn p.divX)
    (constraint_poly hH)) i j)

private theorem trial_poly (H : FramedCombination) (p : ℝ[X]) (γ : ℝ) :
    (∀ i, IsPolyFn (fun v : Sample d m => trialCoordinates v γ p (directSourceWeight H p v) i)) ∧
    (∀ a, IsPolyFn (fun v : Sample d m => trialWeights v γ p (directSourceWeight H p v) a)) := by
  have hx (i : Fin d) := mulVec_poly (fun i a => traceFreeDiagonalCoordinate_isPolyFn (m:=m) a i)
    (source_poly H p (m:=m) (d:=d)) i
  have hc (i j : Fin d) : IsPolyFn (fun v : Sample d m => centeredPolynomialKernel v γ p i j) := by
    exact sub_poly (traceFreeDiagonalSchurPolynomialKernel_isPolyFn p i j) (IsPolyFn.const _)
  have ht (i : Fin d) : IsPolyFn (fun v : Sample d m => trialCoordinates v γ p (directSourceWeight H p v) i) :=
    sub_poly ((hx i).smul _) ((mulVec_poly hc hx i).smul _)
  exact ⟨ht,mulVec_poly (offdiagGram_polynomial_isPolyFn p) (mulVec_poly traceFreeDiagonalCoordinate_isPolyFn ht)⟩

/-- Every entry of the complete finite collision convolution plus the full-sample
Schur trial correction is a polynomial in the original sample. -/
theorem baseMatrix_poly (γ : ℝ) (H : FramedCombination) (i j : Fin d) :
    IsPolyFn (fun v : Sample d m => baseMatrix v γ H i j) := by
  let p := verticalDiagonalPolynomial (d:=d) γ
  obtain ⟨hc,hw⟩ := trial_poly (d:=d) (m:=m) H p γ
  have hdiag : IsPolyFn (fun v : Sample d m => diagonal (trialCoordinates v γ p (directSourceWeight H p v)) i j) := by
    by_cases h : i=j
    · subst j; simpa only [diagonal_apply_eq] using hc i
    · simpa only [diagonal_apply_ne _ h] using (IsPolyFn.const (d:=d) (m:=m) 0)
  simp only [baseMatrix,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  apply IsPolyFn.add _ ((sub_poly (lift_poly hw i j) hdiag).smul _)
  simp only [rawPrimitiveConvolution,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ fun k _ => (action_poly _ (primitive_poly H k) i j).smul _

/-- The full-sample mean coefficient is polynomial as well. -/
theorem meanCoefficient_poly (γ : ℝ) (H : FramedCombination) :
    IsPolyFn (fun v : Sample d m => meanCoefficient v γ H) := by
  simp only [meanCoefficient,dotProduct,Pi.one_apply,one_mul,div_eq_mul_inv]
  exact ((IsPolyFn.sum _ fun k _ => source_poly H _ k).mul (IsPolyFn.const _)).smul _

end EllipsoidFitting.Roadmap.VerticalPolynomial

end

/-! ## `critical_vertical_polynomial` -/

section

/-! Clearing the projected-identity denominator in the coupled vertical estimate. -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne MPInverse CompressedLiftGram ProjectedIdentityFeedback
  CompressedLiftGram.PolynomialDiagonal AngularProjection

open private response_subtraction from roadmap.angular
open private near_trial_gates source_energy_good_at from roadmap.critical_window_construction

variable {d m : ℕ}

/-- Polynomial approximation to the scalar feedback denominator divided by dimension. -/
noncomputable def polynomialScale (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : ℝ :=
  let u := sampleNormVector v
  (1 + (u ⬝ᵥ (aeval (traceFreeGram v) (mpInversePolynomial γ L) *ᵥ u))/(d:ℝ))/(d:ℝ)

/-- Polynomial coupled vertical observable, with its projected-identity denominator cleared. -/
noncomputable def polynomialResidual (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) : Mat d :=
  let L := mpLongInverseCap 1280 d 0
  polynomialScale v γ L • verticalTraceFreePart (baseMatrix v γ H) +
    (meanCoefficient v γ H/(d:ℝ)) • centeredPath v γ L

open private sub_poly sampleNorm_poly traceFreeGram_poly centeredPath_poly from roadmap.angular

theorem polynomialScale_poly (hd : 0 < d) (γ : ℝ) (L : ℕ) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => polynomialScale v γ L) := by
  let P := mpInversePolynomial γ L
  have hP (i j : Fin m) : IsPolyFn (fun v : Fin m → Fin d → ℝ => aeval (traceFreeGram v) P i j) := by
    simp only [Polynomial.aeval_eq_sum_range,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ fun l _ => (IsPolyFn.matrix_pow (traceFreeGram_poly hd) l i j).smul _
  have hw (i : Fin m) : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      (aeval (traceFreeGram v) P *ᵥ sampleNormVector v) i) := by
    simp only [Matrix.mulVec,dotProduct]
    exact IsPolyFn.sum _ fun j _ => (hP i j).mul (sampleNorm_poly j)
  have hx : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      sampleNormVector v ⬝ᵥ (aeval (traceFreeGram v) P *ᵥ sampleNormVector v)) :=
    IsPolyFn.sum _ fun i _ => (sampleNorm_poly i).mul (hw i)
  simpa only [polynomialScale,div_eq_inv_mul] using ((IsPolyFn.const (1:ℝ)).add (hx.smul ((d:ℝ)⁻¹))).smul ((d:ℝ)⁻¹)

/-- Every entry of the normalized coupled observable is a polynomial in the original
Gaussian sample coordinates. -/
theorem polynomialResidual_poly (hd : 0 < d) (γ : ℝ) (H : FramedCombination) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => polynomialResidual v γ H i j) := by
  let L := mpLongInverseCap 1280 d 0
  have hB : IsPolyFn (fun v : Fin m → Fin d → ℝ => verticalTraceFreePart (baseMatrix v γ H) i j) := by
    simp only [verticalTraceFreePart,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag,div_eq_mul_inv]
    exact sub_poly (baseMatrix_poly γ H i j) (((IsPolyFn.sum _ fun k _ => baseMatrix_poly γ H k k).mul
      (IsPolyFn.const _)).mul (IsPolyFn.const _))
  simp only [polynomialResidual,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv]
  exact ((polynomialScale_poly hd γ L).mul hB).add
    (((meanCoefficient_poly γ H).mul (IsPolyFn.const _)).mul (centeredPath_poly hd γ L i j))

open HorizontalMPEvolution VerticalLongFiniteCoefficients HorizontalStemExpansion
  WrapTelescope MPForcedRecurrence
open EllipsoidFitting.Roadmap.AngularProjection (centeredPath_isSymm)
open private near_source_rows from roadmap.critical_window_construction

/-- The row budget identifies every finite MP deviation with the difference of two
symmetric observables. Hence the coupled polynomial is symmetric on every sample. -/
theorem polynomialResidual_isSymm (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hcal : (m:ℝ)/(d:ℝ)^2 = γ/2)
    (hm : ∀ τ ∈ H.support, τ.squares+⌈1280*Real.log (d:ℝ)⌉₊ ≤ m) :
    (polynomialResidual v γ H).IsSymm := by
  let N : ℕ := ⌈1280*Real.log (d:ℝ)⌉₊
  have hdev (l : ℕ) (hl : l ≤ N) : (horizontalMPDeviation H v γ l).IsSymm := by
    have he := horizontalStem_eq_graphPolynomial_add_deviation H v γ hH hcal l
      (fun τ hτ => (Nat.add_le_add_left hl τ.squares).trans (hm τ hτ))
    have hs : (horizontalStem H v l).IsSymm := by
      rw [← evaluate_horizontalStemExpansion H hH v l]
      exact evaluate_isSymm _ v
    have hp : (aeval (offdiagLiftConstraint v) (mpGraphPolynomial γ (l+1)) (evaluateFramed v H)).IsSymm := by
      rw [offdiagLiftConstraint_polynomial_split]
      exact ((VerticalMPCollision.evaluateFramed_horizontalSpace_isSymm v H hH).smul _).add (offdiagLift_isSymm _ _)
    have h := hs.sub hp
    rwa [he,add_sub_cancel_left] at h
  have hraw : (horizontalRawMPError H v γ N).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [horizontalRawMPError,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun l hl => by
      rw [(hdev l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).apply]
  have hcut := actual_horizontalRawMPError_eq_finite_add_remainder H hH v γ N
  have hconv := hraw.sub (finiteCoefficientRawResponse_isSymm H hH v γ N)
  rw [hcut,add_sub_cancel_left] at hconv
  have hB : (baseMatrix v γ H).IsSymm :=
    hconv.add (((offdiagLift_isSymm _ _).sub (Matrix.isSymm_diagonal _)).smul _)
  have hTF : (verticalTraceFreePart (baseMatrix v γ H)).IsSymm := hB.sub (Matrix.isSymm_one.smul _)
  exact (hTF.smul _).add ((centeredPath_isSymm v γ _).smul _)

private theorem tf_smul (s : ℝ) (A : Mat d) : verticalTraceFreePart (s • A) = s • verticalTraceFreePart A := by
  simp only [verticalTraceFreePart, Matrix.trace_smul, smul_eq_mul, smul_sub, smul_smul, mul_div_assoc]

private theorem scale_subtraction (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    polynomialScale v γ L - identityFeedbackScale v/(d:ℝ) =
      (mpLiftedInverseError v γ L (traceFreeGram v) 1).trace/(d:ℝ)^2 := by
  simp only [polynomialScale,identityFeedbackScale,identityRankOneResponse,mpLiftedInverseError,
    ←sampleNormVector_eq_constraint_one,Matrix.trace_sub,trace_liftMap_eq_sampleNorm_dot hd]
  ring

private theorem identity_scale (hd : 0 < d) (v : Fin m → Fin d → ℝ) (hT : IsUnit (traceFreeGram v).det) :
    (identityFeedbackScale v/(d:ℝ)) • verticalTraceFreePart (projPerp v (1:Mat d)) =
      -(((d:ℝ)⁻¹) • angularResponse v) := by
  have hpos := zero_lt_one.trans_le (identityFeedbackScale_ge_one (by omega) v)
  have htf : verticalTraceFreePart (1-angularResponse v) = -angularResponse v := by
    rw [verticalTraceFreePart,Matrix.trace_sub,Matrix.trace_one,Fintype.card_fin,trace_angularResponse (by omega),
      sub_zero,div_self (Nat.cast_ne_zero.mpr (by omega)),one_smul]
    abel
  rw [projectedIdentity_eq (by omega) v hT,tf_smul,htf,smul_neg,smul_neg,smul_smul]
  congr 2
  field_simp

private theorem inverse_gates {m : ℕ → ℕ} (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      spectralGate v (aspect d (m d)) ∧ WishartProjection.wishartStatistic v ≤ 4096 ∧
      QFBound (mpLiftedInverseError v (aspect d (m d)) (mpLongInverseCap 1280 d 0) (traceFreeGram v) 1)
        (32/(d:ℝ)^2)) := by
  let γ := fun d => aspect d (m d)
  let L := fun d => mpLongInverseCap 1280 d 0
  let G := fun d (v : Fin (m d) → Fin d → ℝ) =>
    QFBound (traceFreeGram v - (1 + γ d) • (1 : Mat (m d)))
      (2 * Real.sqrt (γ d) * (1001/1000 : ℝ))
  have hG : GaussianSampleGood G := by
    apply feedback_good_of_rate (feedback_rate_square 16)
    filter_upwards [ha.aspect_range, eventually_traceFreeGram_window_failure_le] with d hg h
    exact h _ _ (by unfold γ aspect; ring) hg.1 hg.2
  have hW : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      WishartProjection.wishartStatistic v ≤ 4096) := by
    apply feedback_good_of_rate (feedback_rate_square 128)
    filter_upwards [feedback_dimensions ha, eventually_ge_atTop (1 : ℕ)] with d hm hd
    simpa only [not_le] using WishartProjection.wishartStatistic_tail_le hd hm.1
  let E := fun d (v : Fin (m d) → Fin d → ℝ) =>
    mpLiftedInverseError v (γ d) (L d) (traceFreeGram v) (1 : Mat d)
  have hE : GaussianSampleGood (fun d v => QFBound (E d v) (32/(d : ℝ)^2)) := by
    have hlim := (feedback_rate_square 16).add (feedback_rate_square 8)
    apply feedback_good_of_rate (by simpa only [zero_add] using hlim)
    filter_upwards [eventually_mp_lifted_inverse_error_failure_le 1280 (by norm_num),
      ha.aspect_range, eventually_traceFreeGram_window_failure_le,
      eventually_ge_atTop (1 : ℕ)] with d h hg hw hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hm : (m d : ℝ) ≤ (d : ℝ)^2/2 := by
      have hu := (div_le_iff₀ (sq_pos_of_pos hd0)).mp hg.2
      linarith [sq_nonneg (d : ℝ)]
    have hI : QFBound (1 : Mat d) 1 := by
      refine ⟨Matrix.isSymm_one, fun x => ?_⟩
      have hx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
      simp [abs_of_nonneg hx]
    have h' := h (m d) 0 (γ d) 1 traceFreeGram (fun _ => (1 : Mat d))
      hg.1 hg.2 zero_le_one hm
    have hsub : {v | ¬QFBound (E d v) (32/(d : ℝ)^2)} ⊆
        {v | QFBound (1 : Mat d) 1 ∧ ¬QFBound (E d v) (16*(1+1)/(d : ℝ)^2)} := by
      intro v hv
      exact ⟨hI, by norm_num at *; exact hv⟩
    exact ((measure_mono hsub).trans h').trans (add_le_add
      (hw (m d) (γ d) (by unfold γ aspect; ring) hg.1 hg.2) le_rfl)
  exact hG.and (hW.and hE)

/-- On the two Gram events, the polynomial denominator is bounded below uniformly, and
its inverse lift matches the full projected identity up to a cubic inverse power. -/
theorem identity_transfer_good {m : ℕ → ℕ} (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let L := mpLongInverseCap 1280 d 0
      1/8192 ≤ polynomialScale v γ L ∧ QFBound
        (polynomialScale v γ L • verticalTraceFreePart (projPerp v 1) +
          ((d:ℝ)⁻¹) • centeredPath v γ L) (4160/(d:ℝ)^3)) := by
  apply (inverse_gates ha).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,eventually_ge_atTop (100:ℕ)] with d hg hdim hd v hv
  let γ := aspect d (m d)
  let L := mpLongInverseCap 1280 d 0
  let E := mpLiftedInverseError v γ L (traceFreeGram v) 1
  let δ := polynomialScale v γ L
  let Δ := identityFeedbackScale v/(d:ℝ)
  let Y := verticalTraceFreePart (projPerp v (1:Mat d))
  have hd' : (100:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hT := isUnit_det_of_mp_window hg.1 hg.2 hv.1
  have hM := (gramMatrix_inv_eq_rankOne (by omega) v hT).1
  have hproj := (WishartProjection.frob_projected_identity_le_wishartStatistic hdim.2.2.ne' v hM).trans hv.2.1
  have hy : QFBound Y 128 := by
    have hsym : (projPerp v (1:Mat d)).IsSymm := by rw [projPerp_apply]; exact Matrix.isSymm_one.sub (projS_isSymm ..)
    change QFBound _ 128
    rw [show (128:ℝ)=2*64 by norm_num]
    exact verticalTraceFreePart_qf (by omega) (QFBound_of_frobInner_self_le hsym (by norm_num : (0:ℝ)≤64)
      (by norm_num; exact hproj))
  have he : QFBound E (32/(d:ℝ)^2) := hv.2.2
  have hδ : |δ-Δ| ≤ 32/(d:ℝ)^3 := by
    rw [show δ-Δ = E.trace/(d:ℝ)^2 from scale_subtraction (by omega) v γ L, abs_div, abs_of_nonneg (sq_nonneg (d:ℝ))]
    exact (div_le_div_of_nonneg_right (MiddleTailSourceVariance.abs_trace_le_of_qfBound he) (sq_nonneg _)).trans_eq (by field_simp)
  have hΔ : 1/4096 ≤ Δ := by
    have hpy := frobInner_projS_one_one v hM
    rw [frobInner_one_right] at hpy
    have htrace : (projPerp v (1 : Mat d)).trace ≤ 4096 := by
      rw [projPerp_apply,Matrix.trace_sub,Matrix.trace_one,Fintype.card_fin]
      linarith only [hpy,hproj]
    rw [trace_projectedIdentity (by omega) v hT] at htrace
    dsimp [Δ]
    rw [le_div_iff₀ hd0]
    have hp := zero_lt_one.trans_le (identityFeedbackScale_ge_one (by omega) v)
    rw [inv_mul_eq_div,div_le_iff₀ hp] at htrace
    linarith only [htrace]
  have hsmall : 32/(d:ℝ)^3 ≤ 1/8192 := by
    rw [div_le_iff₀ (pow_pos hd0 _)]
    have h100 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤100) hd' 3
    norm_num at h100; linarith
  refine ⟨by change _ ≤ δ; linarith only [hΔ,hsmall,(abs_le.mp hδ).1],?_⟩
  have hh := verticalTraceFreePart_qf (by omega : 1 ≤ d) he
  change QFBound (verticalTraceFreePart (mpLiftedInverseError v γ L (traceFreeGram v) 1)) _ at hh
  rw [response_subtraction (by omega)] at hh
  have hid : δ • Y + ((d:ℝ)⁻¹) • centeredPath v γ L =
      (δ-Δ) • Y + ((d:ℝ)⁻¹) • (centeredPath v γ L-angularResponse v) := by
    have h := identity_scale (by omega) v hT
    change Δ • Y = -(_ • angularResponse v) at h
    rw [sub_smul, h, smul_sub]; abel
  change QFBound (δ • Y + (d:ℝ)⁻¹ • centeredPath v γ L) _
  rw [hid]
  apply ((hy.smul (δ-Δ)).add (hh.smul (d:ℝ)⁻¹)).mono
  rw [abs_of_nonneg (inv_nonneg.mpr hd0.le)]
  calc
    _ ≤ (32/(d:ℝ)^3)*128+(d:ℝ)⁻¹*(2*(32/(d:ℝ)^2)) := by gcongr
    _ = _ := by field_simp; ring

private theorem mean_le_energy (hd : 0 < d) (hm : m ≤ d^2) (w : Fin m → ℝ) :
    |((1:Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)| ≤ euclidean w := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (fun _ => (1:ℝ)) w
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hcs
  have he : ((1:Fin m→ℝ) ⬝ᵥ w)^2 ≤ ((d:ℝ)*euclidean w)^2 := by
    simp only [dotProduct,Pi.one_apply,one_mul,mul_pow,euclidean_sq,←sq]
    exact hcs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [abs_div,abs_of_nonneg hd0.le,div_le_iff₀ hd0,mul_comm]
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hd0.le (euclidean_nonneg _))).mp (by simpa only [sq_abs] using he)

private theorem mean_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ)
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      |meanCoefficient v (aspect d (m d)) (source ε c S d)| ≤ 3232*(d:ℝ)) := by
  apply ((near_trial_gates ha).and (source_energy_good_at c S (degree ε) (degree_tendsto hu) hc hv)).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,eventually_ge_atTop (1:ℕ),
    SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num)] with d hg hdim hd hP v h
  let γ := aspect d (m d)
  let H := source ε c S d
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := directSourceWeight H p v
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hk : (degree ε d:ℝ) ≤ 2*(d:ℝ)^(1/4:ℝ) :=
    (degree_bounds hu hd).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd1 (by unfold exponent; linarith)) (by norm_num))
  have he : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤ (4*(d:ℝ))^2 := calc
    _ ≤ (d:ℝ)*(degree ε d:ℝ)^4 := h.2
    _ ≤ (d:ℝ)*(2*(d:ℝ)^(1/4:ℝ))^4 := by gcongr
    _ = _ := by rw [mul_pow,←Real.rpow_mul_natCast hd0.le]; norm_num; ring
  have hp : ‖(offdiagGram v)⁻¹ - aeval (offdiagGram v) p‖ ≤ ((d:ℝ)⁻¹)^2 := by
    simpa only [p,γ,verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using hP (m d) 0 _ v hg.1 hg.2 h.1.1
  have hw := (diagonal_trial_source_gates hd v hg.1 hg.2 H h.1.1 h.1.2.1 hp (by positivity) he).2.2.2
  have hs : |(1-γ)⁻¹| ≤ 4 := by
    have hpos : 0 < 1-γ := by dsimp [γ]; linarith only [hg.2]
    rw [abs_of_pos (inv_pos.mpr hpos)]
    exact (inv_le_comm₀ hpos (by norm_num : (0:ℝ)<4)).mpr (by dsimp [γ]; linarith only [hg.2])
  change |(1-γ)⁻¹ * (((1:Fin (m d)→ℝ) ⬝ᵥ w)/(d:ℝ))| ≤ _
  rw [abs_mul]
  exact (mul_le_mul hs ((mean_le_energy hd hdim.2.1 w).trans hw) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

private theorem restored_difference (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) (U : ℝ) :
    verticalTraceFreePart (baseMatrix v γ H - meanCoefficient v γ H • projPerp v (1:Mat d)) -
      restoredCollisionResidual v γ H U =
      verticalConstraintRemainder v γ H - RestoredColumn.constraintRemainder v γ H U := by
  unfold restoredCollisionResidual baseMatrix meanCoefficient verticalConstraintRemainder RestoredColumn.constraintRemainder directSourceWeight
  simp only [← verticalTraceFreePart_sub]
  apply congrArg verticalTraceFreePart
  module

/-- The polynomial observable at any radius inside the activation slack controls the actual
coupled vertical field on the same sample. -/
theorem restored_collision_of_polynomial {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ)
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    {r : ℕ → ℝ} (hr : r =o[atTop] inverseDegreeCube (degree ε))
    (hpoly : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (polynomialResidual v (aspect d (m d)) (source ε c S d)) (r d))) :
    ∃ r' : ℕ → ℝ, r' =o[atTop] inverseDegreeCube (degree ε) ∧
      GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
        (restoredCollisionResidual v (aspect d (m d)) (source ε c S d) ((d:ℝ)^(1/2+ε/16))) (r' d)) := by
  have hrabs : (fun d => |r d|) =o[atTop] inverseDegreeCube (degree ε) := by
    simpa only [Real.norm_eq_abs] using hr.norm_left
  have hinv : (fun d : ℕ => (1:ℝ)/(d:ℝ)^2) =o[atTop] inverseDegreeCube (degree ε) := by
    simpa only [pow_zero, Real.rpow_two] using pow_div_dimension hu 0 (t:=2) (by unfold exponent; push_cast; linarith)
  let C : ℝ := 3232*4160
  let b := fun d : ℕ => 8192*(|r d|+C*(1/(d:ℝ)^2))+seedRate ε d/2
  refine ⟨b, ?_, ?_⟩
  · simpa only [b,div_eq_inv_mul] using
      ((hrabs.add (hinv.const_mul_left C)).const_mul_left 8192).add ((seedRate_small hε hu).const_mul_left ((2:ℝ)⁻¹))
  apply (((hpoly.and (identity_transfer_good ha)).and (mean_good hε hu ha c S hc hv)).and
    (constraint_difference_near_optimal hε m ha c S)).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v h
  let γ := aspect d (m d)
  let H := source ε c S d
  let L := mpLongInverseCap 1280 d 0
  let δ := polynomialScale v γ L
  let μ := meanCoefficient v γ H
  let Y := verticalTraceFreePart (projPerp v (1:Mat d))
  let X := verticalTraceFreePart (baseMatrix v γ H - μ • projPerp v (1:Mat d))
  obtain ⟨⟨⟨hP,hδ,he⟩,hm⟩,hsub⟩ := h
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hδ0 : 0 < δ := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/8192) hδ
  have hid : δ • X = polynomialResidual v γ H - μ • (δ • Y + (d:ℝ)⁻¹ • centeredPath v γ L) := by
    dsimp only [X,polynomialResidual]
    rw [verticalTraceFreePart_sub,tf_smul]
    dsimp only [δ,Y,μ,L]
    module
  have hq := (hP.mono (le_abs_self (r d))).sub (he.smul μ)
  rw [←hid] at hq
  have hμ : |μ| * (4160/(d:ℝ)^3) ≤ C*(1/(d:ℝ)^2) := by
    apply (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq
    dsimp [C]; field_simp
  have hscalar : |δ⁻¹| ≤ 8192 := by
    rw [abs_of_pos (inv_pos.mpr hδ0),←one_div,div_le_iff₀ hδ0]
    linarith only [hδ]
  have hx := (hq.mono (add_le_add_right hμ _)).smul δ⁻¹
  rw [smul_smul,inv_mul_cancel₀ hδ0.ne',one_smul] at hx
  have hX := hx.mono (mul_le_mul_of_nonneg_right hscalar (by dsimp [C]; positivity))
  have hf := restored_difference v γ H ((d:ℝ)^(1/2+ε/16))
  change X - restoredCollisionResidual v γ H _ = _ at hf
  rw [←hf] at hsub
  have hR := hX.sub hsub
  rw [sub_sub_cancel] at hR
  exact hR

/-- A probabilistic bound on the polynomial residual yields the vertical estimate used by
both certificates. The polynomial retains the signs of both the raw collision and the full-sample Schur terms. -/
theorem vertical_estimate_of_polynomial {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (m : ℕ → ℕ) (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (c : ℕ → ℕ → ℝ) (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0) (S : ℕ → ℕ) (C : ℝ)
    (hS : ∀ d, (S d : ℝ) ≤ C * (degree ε d : ℝ))
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    {r : ℕ → ℝ} (hr : r =o[atTop] inverseDegreeCube (degree ε))
    (hpoly : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (polynomialResidual v (aspect d (m d)) (source ε c S d)) (r d))) :
    Nonempty (VerticalEstimate ε m c S) := by
  obtain ⟨r',hr',hgood⟩ := restored_collision_of_polynomial hε hu ha c S hc hv hr hpoly
  exact vertical_near_optimal_of_restored_collision hε hu m ha c hc S C hS hv hr' hgood

/-- One fixed even trace order suffices on the critical schedule. Clipping the trace
at the operator test threshold allows arbitrary tails above that threshold. -/
theorem vertical_estimate_of_clipped_trace {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (m : ℕ → ℕ) (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (c : ℕ → ℕ → ℝ) (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0) (S : ℕ → ℕ) (C : ℝ)
    (hS : ∀ d, (S d : ℝ) ≤ C * (degree ε d : ℝ))
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    {p : ℕ} (hp : 0 < p) (hpε : 1 < (ε/4)*(2*p:ℕ))
    (hmoment : ∀ᶠ d : ℕ in atTop,
      (∫ v : Fin (m d) → Fin d → ℝ, min
        (((polynomialResidual v (aspect d (m d)) (source ε c S d))^(2*p)).trace)
        ((seedRate ε d)^(2*p)) ∂gaussianSample d (m d)) ≤ (d:ℝ)*((d:ℝ)^(-1/2+ε/4))^(2*p)) :
    Nonempty (VerticalEstimate ε m c S) := by
  apply vertical_estimate_of_polynomial hε hu m ha c hc S C hS hv (seedRate_small hε hu)
  have ht := (tendsto_rpow_neg_atTop (show 0 < ε/4*(2*p:ℕ)-1 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [hmoment,hc,eventually_ge_atTop (1:ℕ),
    near_source_rows hε hu S C hS c (ha.aspect_range.mono fun _ h => h.1)] with d hm h1 hd hrows
  let γ := aspect d (m d)
  let H := source ε c S d
  let X := fun v : Fin (m d) → Fin d → ℝ => polynomialResidual v γ H
  let R := seedRate ε d
  let F := fun v => min (((X v)^(2*p)).trace) (R^(2*p))
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hr : 0 < R := Real.rpow_pos_of_pos hd0 _
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)
  have hs (v) : (X v).IsSymm := polynomialResidual_isSymm v γ H hH (by dsimp [γ,aspect]; ring) hrows
  have htrace (v) : ‖X v‖^(2*p) ≤ ((X v)^(2*p)).trace := norm_even_le_symmetric_trace (hs v) hp
  have hnon (v) : 0 ≤ F v := le_min ((pow_nonneg (norm_nonneg _) _).trans (htrace v)) (pow_nonneg hr.le _)
  have hi : Integrable (fun v => ((X v)^(2*p)).trace) (gaussianSample d (m d)) :=
    (IsPolyFn.trace_pow (polynomialResidual_poly hd γ H) (2*p)).integrable
  have hF : Integrable F (gaussianSample d (m d)) := by
    apply hi.mono' (hi.aestronglyMeasurable.inf aestronglyMeasurable_const)
    exact Eventually.of_forall fun v => by
      change ‖F v‖ ≤ ((X v)^(2*p)).trace
      rw [Real.norm_of_nonneg (hnon v)]
      exact min_le_left _ _
  calc
    _ ≤ ENNReal.ofReal (∫ v, F v / R^(2*p) ∂gaussianSample d (m d)) := by
      apply (hF.div_const _).measure_le_integral
      · exact Eventually.of_forall fun v => div_nonneg (hnon v) (pow_nonneg hr.le _)
      · intro v hbad
        apply (one_le_div (pow_pos hr _)).mpr
        have hn : R < ‖X v‖ := lt_of_not_ge fun h => hbad
          (RadialCoefficientTransfer.qfBound_of_symmetric_operatorNorm (hs v) h)
        exact le_min ((pow_le_pow_left₀ hr.le hn.le _).trans (htrace v)) le_rfl
    _ ≤ ENNReal.ofReal ((d:ℝ)*((d:ℝ)^(-1/2+ε/4))^(2*p)/R^(2*p)) := by
      rw [integral_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hm (pow_nonneg hr.le _))
    _ = _ := by
      change ENNReal.ofReal _ = ENNReal.ofReal ((d:ℝ)^(-(ε/4*(2*p:ℕ)-1)))
      dsimp only [R,seedRate]
      rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le]
      nth_rw 1 [←Real.rpow_one (d:ℝ)]
      rw [←Real.rpow_add hd0,←Real.rpow_sub hd0]
      congr 2
      ring

end EllipsoidFitting.Roadmap.VerticalPolynomial

end
