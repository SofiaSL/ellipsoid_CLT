import proof.vertical.long_single_initial_root_moment
import graph.offdiag.schur.original.root_receiver_alphabet
import graph.vertical.used.boundary
import graph.vertical.inverse.receiver
import graph.vertical.fresh.boundary_unrestricted_response
import graph.vertical.fresh.split_coefficient_measurable
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import graph.horizontal.mp_whole_terminal_bound
import graph.mp.orthogonal_window_criterion

/-!
# Long single

This module collects the following parts, each in its own section:

- `long_single_initial_root_reduction`
- `long_single_initial_fresh_radial`
- `long_single_initial_fresh_receiver_proxy`
- `long_single_initial_finite_exclusion_proxy`
- `long_single_initial_binary_average`
- `long_single_initial_binary_moment`
- `long_single_kernel_coefficient`
-/

/-! ## `long_single_initial_root_reduction` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  MPInsertion.GaussianIBP GaussianPolynomialEnergy VerticalRootPairWick
  VerticalRootPairWick.OriginalSourceOpening CompressedLiftGram
variable {d m : ℕ}

/-- The literal old-column contribution removed from the root H₂ sum. -/
noncomputable def rootInitialUsedColumnCoordinates (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ := fun r =>
  ∑S : Fin (τ.squares+1) ↪ Fin m, if S 0=r then
    ∑c : Fin (τ.interior+2) ↪ Fin d,
      (∑a : Fin (τ.interior+2),(sampleHermite d 2).eval (v (S 0) (c a)))*
        rootInitialOldBase τ v S c
    else 0

private theorem rootPairFreshSampleWeight_eq_old_base (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    rootPairFreshSampleWeight τ v r=
      ∑S : Fin (τ.squares+1) ↪ Fin m, if S 0=r then
        ∑c : Fin (τ.interior+2) ↪ Fin d,rootInitialOldBase τ v S c else 0 := by
  simp only [rootPairFreshSampleWeight,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Pi.single_apply]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hr : S 0=r
  · simp only [ite_eq_left hr,ite_eq_left hr.symm,mul_one]
    apply Finset.sum_congr rfl
    intro c _
    simp only [rootPairFreshScalar,rootInitialOldBase,rootInitialOldBasePolynomial,map_mul,
      MvPolynomial.eval_X,sourceLabelPolynomial_eval]
    ac_rfl
  · simp only [ite_eq_right hr,ite_eq_right (Ne.symm hr),mul_zero]

/-- The actual root coordinates use the same fresh-source vector as the
proved source opening, plus the explicit old-column correction. -/
theorem rootSingleInitialCoordinates_eq_radial_fresh_sub_used
    (hd : d ≠ 0) (τ : FramedShape) (v : Fin m → Fin d → ℝ) (r : Fin m) :
    rootSingleInitialCoordinates τ v r=
      (2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ))*
        (((∑a : Fin d,(v r a)^2)-1)*rootPairFreshSampleWeight τ v r-
          rootInitialUsedColumnCoordinates τ v r) := by
  rw [rootSingleInitialCoordinates_eq_fresh_hermite,
    rootPairFreshSampleWeight_eq_old_base]
  unfold rootInitialFreshHermiteCoordinates rootInitialUsedColumnCoordinates
  rw [Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hr : S 0=r
  · simp only [ite_eq_left hr]
    rw [←hr]
    simp_rw [sum_unused_hermite_eq_full_sub_used,sum_full_hermite_eq_row_fluctuation hd]
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
  · simp only [ite_eq_right hr,mul_zero,sub_zero]

/-- A source-level identity for the literal root initial: all fresh-row
restrictions are removed using the original source constraint, and both
row occupancy and old-column exclusions remain explicit corrections. -/
theorem rootSingleInitialCoordinates_eq_actual_source_corrections
    (hd : d ≠ 0) (τ : FramedShape) (v : Fin m → Fin d → ℝ) (r : Fin m) :
    rootSingleInitialCoordinates τ v r=
      (2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ))*
        (((∑a : Fin d,(v r a)^2)-1)*
          (constraintMap v (τ.toShape.matrix v) r-sourceOccupiedSampleWeight τ v r)-
          rootInitialUsedColumnCoordinates τ v r) := by
  rw [rootSingleInitialCoordinates_eq_radial_fresh_sub_used hd,
    constraint_source_sample_opening]
  simp only [add_sub_cancel_right]

/-- The source combination keeps its original signed coefficients; the
finite exclusion coefficient is shape-dependent and is not pulled out. -/
theorem rootSingleCombinedInitialCoordinates_eq_actual_source_corrections
    (hd : d ≠ 0) (H : FramedCombination) (v : Fin m → Fin d → ℝ) (r : Fin m) :
    rootSingleCombinedInitialCoordinates H v r=
      ∑τ∈H.support,H τ*((2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ))*
        (((∑a : Fin d,(v r a)^2)-1)*
          (constraintMap v (τ.toShape.matrix v) r-sourceOccupiedSampleWeight τ v r)-
          rootInitialUsedColumnCoordinates τ v r)) := by
  simp only [rootSingleCombinedInitialCoordinates,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    rootSingleInitialCoordinates_eq_actual_source_corrections hd]

/-- Once the source fits, the root factor has an exact O(source-size/d)
defect from two. This is separate from the occupied-row and column terms. -/
theorem rootInitialFiniteFactor_eq_two_sub (τ : FramedShape)
    (hsize : τ.interior+3 ≤ d) :
    2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ)=
      2-2*(τ.interior+3 : ℝ)/(d : ℝ) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hn : d-(τ.interior+2)-1=d-(τ.interior+3) := by omega
  rw [hn,Nat.cast_sub hsize]
  push_cast
  field_simp

/-- The root's occupied-row sample vector is exactly the constraint of
the quarter-row-number source. Its later radial weighting and inverse
receiver are not removed by this identity. -/
theorem sourceOccupiedSampleWeight_eq_quarter_rowNumber_constraint
    (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    sourceOccupiedSampleWeight τ v r=
      MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (sourceConstraintRow r ((1/4 : ℝ) •
          rowNumberPolyMatrix r (τ.toShape.matrixPolynomial d m))) := by
  have h := congrFun (sourceOccupiedSampleWeight_eq_rowNumber τ hrow v) r
  simp only [Pi.smul_apply,smul_eq_mul,rowNumberSourceResponse] at h
  rw [map_smul,MvPolynomial.smul_eval,sourceConstraintRow_eval]
  exact h

/-- The signed occupied sample vector contracts the same actual occupied
matrix source used by the occupied-quadratic moment bound. This does not
bound its radial-weighted or inverse-transported version. -/
theorem sourceOccupied_combination_eq_actual_occupied_constraint
    (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    (∑τ∈H.support,H τ*sourceOccupiedSampleWeight τ v r)=
      constraintMap v (FreshBoundaryUsedRows.occupiedSourceMatrix H v r) r := by
  rw [FreshBoundaryUsedRows.occupiedSourceMatrix,←sourceConstraintRow_eval]
  simp only [framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum,
    map_sum,map_smul,Finset.smul_sum,MvPolynomial.smul_eval]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [sourceOccupiedSampleWeight_eq_quarter_rowNumber_constraint τ (hrow τ hτ) v r]
  simp only [map_smul,MvPolynomial.smul_eval]
  ring

/-- The actual root source decomposition now uses the literal row-number
occupancy operator, with its radial multiplier and used-column term intact. -/
theorem rootSingleInitialCoordinates_eq_rowNumber_source_corrections
    (hd : d ≠ 0) (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    rootSingleInitialCoordinates τ v r=
      (2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ))*
        (((∑a : Fin d,(v r a)^2)-1)*
          (constraintMap v (τ.toShape.matrix v) r-
            MvPolynomial.eval (fun rc => v rc.1 rc.2)
              (sourceConstraintRow r ((1/4 : ℝ) •
                rowNumberPolyMatrix r (τ.toShape.matrixPolynomial d m))))-
          rootInitialUsedColumnCoordinates τ v r) := by
  rw [rootSingleInitialCoordinates_eq_actual_source_corrections hd,
    sourceOccupiedSampleWeight_eq_quarter_rowNumber_constraint τ hrow]

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `long_single_initial_fresh_radial` -/

section

open Matrix Polynomial MeasureTheory Filter
open scoped Classical BigOperators Topology Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram ProperRecursion VerticalRootPairWick
  VerticalRootPairWick.OriginalSourceOpening VerticalLongNormalOccupied
variable {d m : ℕ}

def scaleOneSampleRow (v : Fin m → Fin d → ℝ) (r : Fin m) (a : ℝ) : Fin m → Fin d → ℝ :=
  scaleSampleRows v (fun s=>if s=r then a else 1)

theorem source_labelingWeight_scale_fresh_row (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (r : Fin m) (a : ℝ)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (hr : r∉Set.range S) :
    τ.toShape.labelingWeight (scaleOneSampleRow v r a) S C=
      τ.toShape.labelingWeight v S C := by
  unfold BipartiteShape.labelingWeight
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  have hi : S i≠r := fun hi=>hr ⟨i,hi⟩
  have hv : scaleOneSampleRow v r a (S i) (C j)=v (S i) (C j) := by
    change (if S i=r then a else 1)*v (S i) (C j)=_
    rw [ite_eq_right hi,one_mul]
  exact congrArg (fun x=>(sampleHermite d (τ.toShape.index i j)).eval x) hv

/-- The source labels in the literal fresh-root sample vector avoid r.
Only its two actual boundary coordinates scale with the new row. -/
theorem rootPairFreshSampleWeight_scale_own_row (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (r : Fin m) (a : ℝ) :
    rootPairFreshSampleWeight τ (scaleOneSampleRow v r a) r=
      a^2*rootPairFreshSampleWeight τ v r := by
  simp only [rootPairFreshSampleWeight_eq_sourceFresh,sourceFreshSampleWeight,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hr : r∉Set.range S
  · simp only [ite_eq_left hr,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C _
    unfold sourceColumnScalar
    rw [source_labelingWeight_scale_fresh_row τ v r a S C hr]
    simp only [scaleOneSampleRow,scaleSampleRows,ite_true]
    ring
  · simp only [ite_eq_right hr,mul_zero]

theorem inverseCoordinateReceiver_scale_own_row
    (v : Fin m → Fin d → ℝ) (r : Fin m) (a : ℝ) (ha : a≠0) :
    inverseCoordinateReceiver (scaleOneSampleRow v r a) r=
      (a^2)⁻¹ • inverseCoordinateReceiver v r := by
  simpa only [scaleOneSampleRow,ite_true] using
    inverseCoordinateReceiver_scaleSampleRows v (fun s=>if s=r then a else 1)
      (by intro s;split_ifs <;> simp_all) r

/-- A literal fresh-root coefficient is independent of its own radius:
the feature/inverse degree -2 cancels the fresh constraint degree +2. -/
theorem fresh_inverse_root_coefficient_scale_own_row (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (r : Fin m) (a : ℝ) (ha : a≠0) :
    rootPairFreshSampleWeight τ (scaleOneSampleRow v r a) r •
        inverseCoordinateReceiver (scaleOneSampleRow v r a) r=
      rootPairFreshSampleWeight τ v r • inverseCoordinateReceiver v r := by
  rw [rootPairFreshSampleWeight_scale_own_row,inverseCoordinateReceiver_scale_own_row v r a ha,
    smul_smul]
  congr 1
  field_simp

noncomputable def signedFreshInverseRootCoefficient (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : Fin m) : Mat d :=
  (∑τ∈H.support,H τ*rootPairFreshSampleWeight τ v r) • inverseCoordinateReceiver v r

/-- Original signs remain inside the same rowwise coefficient. No
independence of the other radii or receiver norm bound is asserted. -/
theorem signedFreshInverseRootCoefficient_scale_own_row (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : Fin m) (a : ℝ) (ha : a≠0) :
    signedFreshInverseRootCoefficient H (scaleOneSampleRow v r a) r=
      signedFreshInverseRootCoefficient H v r := by
  unfold signedFreshInverseRootCoefficient
  simp only [Finset.sum_smul,mul_smul]
  simp_rw [fresh_inverse_root_coefficient_scale_own_row _ v r a ha]

theorem offdiagLift_inverse_eq_sum_receivers (v : Fin m → Fin d → ℝ) (c : Fin m → ℝ) :
    offdiagLift v ((offdiagGram v)⁻¹*ᵥc)=
      ∑r : Fin m,c r • inverseCoordinateReceiver v r := by
  let L : (Fin m → ℝ) →ₗ[ℝ] Mat d :=
    (offdiagLift v).comp ((offdiagGram v)⁻¹.mulVecLin)
  change L c= _
  conv_lhs => rw [pi_eq_sum_univ' c]
  simp only [map_sum,map_smul,L,LinearMap.comp_apply,Matrix.mulVecLin_apply,
    ←inverseCoordinateReceiver_eq_lift]

/-- The exact finite exclusion coefficient is retained inside the signed
fresh coefficient; its own-row radius still cancels exactly. -/
noncomputable def initialFreshInverseRootCoefficient (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : Fin m) : Mat d :=
  (∑τ∈H.support,H τ*(2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ))*
    rootPairFreshSampleWeight τ v r) • inverseCoordinateReceiver v r

theorem initialFreshInverseRootCoefficient_scale_own_row (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : Fin m) (a : ℝ) (ha : a≠0) :
    initialFreshInverseRootCoefficient H (scaleOneSampleRow v r a) r=
      initialFreshInverseRootCoefficient H v r := by
  unfold initialFreshInverseRootCoefficient
  simp only [Finset.sum_smul,mul_smul]
  simp_rw [fresh_inverse_root_coefficient_scale_own_row _ v r a ha]

/-- The literal inverse root response separates into a centered radial
sum whose coefficients have the proved own-row scaling invariance, and
the existing explicit used-column correction. -/
theorem root_inverse_response_eq_radial_sum_sub_used
    (hd : d≠0) (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    offdiagLift v ((offdiagGram v)⁻¹*ᵥrootSingleCombinedInitialCoordinates H v)=
      (∑r : Fin m,((∑a : Fin d,(v r a)^2)-1) •
        initialFreshInverseRootCoefficient H v r)-
      ∑r : Fin m,(∑τ∈H.support,H τ*(2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ))*
        rootInitialUsedColumnCoordinates τ v r) • inverseCoordinateReceiver v r := by
  rw [offdiagLift_inverse_eq_sum_receivers,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  simp only [rootSingleCombinedInitialCoordinates,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    rootSingleInitialCoordinates_eq_radial_fresh_sub_used hd,initialFreshInverseRootCoefficient,
    ←sub_smul,smul_smul,Finset.mul_sum,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  ring

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `long_single_initial_fresh_receiver_proxy` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open CompressedLiftGram ProperRecursion OriginalEstimatesProof
  MPInsertion.GaussianIBP VerticalRootPairWick
variable {d m : ℕ}

/-- The actual signed fresh-root receiver square sum, with the radial
variance scale 1/d. This is a variance proxy, not the root matrix itself. -/
noncomputable def scaledFreshReceiverProxy (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  (d : ℝ)⁻¹ • ∑ r, (signedFreshInverseRootCoefficient H v r)^2

theorem scaledFreshReceiverProxy_qfBound (hd : 0< d)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) {γ J : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hJ : 0≤ J) (hcoef : ∀r, |actualFreshCoefficient H v r| ≤ J) :
    QFBound (scaledFreshReceiverProxy H v) (40000*J^2) := by
  have hframe := weighted_inverseCoordinateReceiver_square_qfBound v
    (actualFreshCoefficient H v) hγ hγ1 hG hJ hcoef
  have hscaled := hframe.smul (d : ℝ)⁻¹
  have hdR : (d : ℝ)≠0 := (Nat.cast_pos.mpr hd : (0 : ℝ)< d).ne'
  have he : |(d : ℝ)⁻¹| * (40000*(d : ℝ)*J^2)=40000*J^2 := by
    rw [abs_of_nonneg (by positivity)]
    field_simp
  simpa only [he,scaledFreshReceiverProxy,signedFreshInverseRootCoefficient,
    actualFreshCoefficient] using hscaled

/-- A decaying bound on the literal fresh-root variance proxy, on the
original MP event and with no independence premise on the source. -/
theorem eventually_scaledFreshReceiverProxy_failure_le (b : ℕ) (hb : 0< b) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0≤ A →
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4≤γ → γ≤3/4 →
      gaussianSample d m {v |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (scaledFreshReceiverProxy H v)
          (40000*(8192*(A*4^Dv))^2*(d : ℝ)^(-7/8 : ℝ))} ≤
        ENNReal.ofReal (1/((b : ℝ)*(d : ℝ)^2)) := by
  filter_upwards [eventually_actualFreshCoefficient_max_failure_le b hb,
    eventually_ge_atTop (1 : ℕ)] with d hcoeff hd H N Dv A hH hA hbudget m γ hcal hγ hγ1
  have hdpos : 0< d := by omega
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hdpos
  let J : ℝ := 8192*(A*4^Dv)*(d : ℝ)^(-7/16 : ℝ)
  have hJ : 0≤ J := by dsimp [J];positivity
  have hpow : ((d : ℝ)^(-7/16 : ℝ))^2=(d : ℝ)^(-7/8 : ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hdR.le]
    norm_num
  have he : 40000*J^2=40000*(8192*(A*4^Dv))^2*(d : ℝ)^(-7/8 : ℝ) := by
    dsimp [J]
    rw [mul_pow,hpow,mul_assoc]
  apply (measure_mono (μ:=gaussianSample d m) ?_).trans
    (hcoeff H N Dv A hH.1 hH.2.1 hH.2.2 hA hbudget m γ hcal hγ1)
  rintro v ⟨hMP,hbad⟩
  by_contra hn
  have hc : ∀r, |actualFreshCoefficient H v r|≤ J := by
    intro r
    exact le_of_not_gt (fun hr => hn ⟨r,hr⟩)
  have hh := scaledFreshReceiverProxy_qfBound hdpos H v hγ hγ1 hMP hJ hc
  rw [he] at hh
  exact hbad hh

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `long_single_initial_finite_exclusion_proxy` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  VerticalLongFiniteCoefficients FreshBoundaryCovariance VerticalLongNormalOccupied
  VerticalRootPairWick FreshBoundaryMetadata MPInverse HorizontalSourceMoments
  HorizontalSpaceSupport MPInsertion.GaussianIBP CompressedLiftGram
variable {d m n Dv T : ℕ}

/-- The exact finite source-capacity factor in the actual radial root term. -/
noncomputable def initialRootExclusionWeight (d : ℕ) (τ : FramedShape) : ℝ :=
  2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ)

noncomputable def initialRootWeightedSource (d : ℕ) (H : FramedCombination) :
    FramedCombination := weightedSourceCombination (initialRootExclusionWeight d) H

theorem initialRootExclusionWeight_abs_le (d : ℕ) (τ : FramedShape) :
    |initialRootExclusionWeight d τ|≤2 := by
  unfold initialRootExclusionWeight
  rw [abs_of_nonneg (by positivity)]
  by_cases hd : d=0
  · simp [hd]
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  apply (div_le_iff₀ hdR).mpr
  have hn : (d-(τ.interior+2)-1 : ℕ)≤ d := by omega
  have hnR : ((d-(τ.interior+2)-1 : ℕ) : ℝ)≤ d := by exact_mod_cast hn
  linarith only [hnR]

theorem initialRootWeightedSource_support (d : ℕ) (H : FramedCombination) :
    (initialRootWeightedSource d H).support⊆H.support :=
  weightedSourceCombination_support _ H

theorem initialRootWeightedSource_l1_le (d : ℕ) (H : FramedCombination) {A : ℝ}
    (hA : finiteCoefficientL1 H≤ A) :
    finiteCoefficientL1 (initialRootWeightedSource d H)≤2*A :=
  (weightedSourceCombination_l1_le _ H (fun τ _ => initialRootExclusionWeight_abs_le d τ)).trans
    (mul_le_mul_of_nonneg_left hA (by norm_num))

theorem initialRootExclusionWeight_transposeIso (d : ℕ) (ν μ : FramedShape)
    (e : BipartiteShape.Iso ν.toShape.transpose μ.toShape) :
    initialRootExclusionWeight d ν=initialRootExclusionWeight d μ := by
  have hc := Fintype.card_congr e.circle
  simp only [Fintype.card_fin] at hc
  change ν.interior+2=μ.interior+2 at hc
  have hi : ν.interior=μ.interior := by omega
  simp only [initialRootExclusionWeight,hi]

/-- Proper support and evaluation symmetry are sufficient for the existing
norm moment theorem; no unproved weighted-horizontal-span claim is used. -/
theorem initialRootWeightedSource_isSymm (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m → Fin d → ℝ) : (evaluateFramed v (initialRootWeightedSource d H)).IsSymm := by
  rw [initialRootWeightedSource,evaluate_weightedSourceCombination]
  exact weightedHorizontalEvaluation_isSymm v _ (initialRootExclusionWeight_transposeIso d) H hH

theorem actualFreshCoefficient_weighted (w : FramedShape → ℝ) (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    actualFreshCoefficient (weightedSourceCombination w H) v r=
      ∑τ∈H.support,H τ*w τ*rootPairFreshSampleWeight τ v r := by
  change (Finsupp.linearCombination ℝ (fun τ => rootPairFreshSampleWeight τ v r))
    (weightedSourceCombination w H)=_
  simp only [weightedSourceCombination,map_sum,Finsupp.linearCombination_single,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro τ _
  ring

theorem initialFreshInverseRootCoefficient_eq_weighted (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    initialFreshInverseRootCoefficient H v r=
      signedFreshInverseRootCoefficient (initialRootWeightedSource d H) v r := by
  change _=actualFreshCoefficient (initialRootWeightedSource d H) v r • inverseCoordinateReceiver v r
  rw [initialRootWeightedSource,actualFreshCoefficient_weighted]
  rfl

/-- Uniform fresh coefficient control for the literal finite-capacity root
weighting. Its original signed coefficients are reweighted before taking norms. -/
theorem initialRootWeightedSource_max_failure_le (hd : 0< d)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ1 : γ≤3/4) (hcal : (n+1 : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d≤1/2) :
    gaussianSample d (n+1) {v | ∃r,
      16384*(A*4^Dv)*(d : ℝ)^(-7/16 : ℝ) <
        |actualFreshCoefficient (initialRootWeightedSource d H) v r|} ≤
      ENNReal.ofReal (1/(d : ℝ)^5) := by
  by_cases hAz : A=0
  · have hHz : H=0 := eq_zero_of_finiteCoefficientL1_le_zero H (by simpa only [hAz] using hL1)
    simp [hHz,hAz,actualFreshCoefficient,initialRootWeightedSource,weightedSourceCombination]
  have hApos : 0< A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  let G := initialRootWeightedSource d H
  have hsub : G.support⊆H.support := initialRootWeightedSource_support d H
  have hgrammar : ∀τ∈G.support,ProperHorizontalShape τ :=
    fun τ hτ => horizontalSpace_support hH τ (hsub hτ)
  have hsizeG : ∀τ∈G.support,τ.toShape.vertexCount≤ Dv := fun τ hτ => hsize τ (hsub hτ)
  have hsym (v : Fin n → Fin d → ℝ) : (evaluateFramed v G).IsSymm :=
    initialRootWeightedSource_isSymm H hH v
  have hL1G : finiteCoefficientL1 G≤2*A := initialRootWeightedSource_l1_le d H hL1
  let γ' : ℝ := 2*((n : ℝ)/(d : ℝ)^2)
  have hγ' : 0≤γ' := by dsimp [γ'];positivity
  have hγ'1 : γ'≤3/4 := by
    have hn : (n : ℝ)/(d : ℝ)^2≤(n+1 : ℝ)/(d : ℝ)^2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    rw [hcal] at hn
    dsimp [γ']
    linarith only [hn,hγ1]
  have hcal' : (n : ℝ)/(d : ℝ)^2=γ'/2 := by dsimp [γ'];ring
  have hm : (n+1 : ℝ)≤(d : ℝ)^2 := by
    have hh : (n+1 : ℝ)/(d : ℝ)^2≤1 := by rw [hcal];linarith only [hγ1]
    exact (div_le_one (sq_pos_of_pos hdR)).mp hh
  have hmoment := integral_sourceMap_norm128_of_support_le (m:=n) hd G hgrammar hsym hsizeG
    (show 0≤2*A by positivity) hL1G hγ' hγ'1 hcal' hsmall none (by simp)
  rw [sourceMap_none] at hmoment
  have hgood := freshQuadratic_max_failure_le hd
    (fun v : Fin n → Fin d → ℝ=>evaluateFramed v G) (evaluateFramed_measurable G)
    hsym (fun v => VerticalMPCollision.evaluateFramed_trace_eq_zero v G)
    (integrable_polynomial_matrix_norm_pow _ (evaluateFramed_isPolyFn G) 128)
    (show 0<(2*A)*4^Dv by positivity) hmoment hm
  have he : (8192 : ℝ)*((2*A)*4^Dv)=16384*(A*4^Dv) := by ring
  simpa only [he,actualFreshCoefficient,signedRootPairFresh_eq_deleted_quadratic] using hgood

theorem eventually_initialRootWeightedSource_max_failure_le (b : ℕ) (hb : 0< b) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0≤ A →
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2=γ/2 → γ≤3/4 →
      gaussianSample d m {v | ∃r,
        16384*(A*4^Dv)*(d : ℝ)^(-7/16 : ℝ) <
          |actualFreshCoefficient (initialRootWeightedSource d H) v r|} ≤
        ENNReal.ofReal (1/((b : ℝ)*(d : ℝ)^2)) := by
  filter_upwards [eventually_freshBoundary_metadata 0 (by norm_num),
    eventually_ge_atTop (max 1 b)] with d hmeta hd H N Dv A hH hA hbudget m γ hcal hγ1
  obtain ⟨hdpos,-,hsmall,-,-⟩ := hmeta N Dv hbudget
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hdpos
  have hbR : (0 : ℝ)< b := Nat.cast_pos.mpr hb
  have hd1 : (1 : ℝ)≤ d := by exact_mod_cast (show 1≤ d by omega)
  have hbD : (b : ℝ)≤ d := by exact_mod_cast (show b≤ d by omega)
  have hshare : 1/(d : ℝ)^5≤1/((b : ℝ)*(d : ℝ)^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hp : (d : ℝ)≤(d : ℝ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hd1 (by decide : 1≤3)
    nlinarith only [mul_le_mul_of_nonneg_right (hbD.trans hp) (sq_nonneg (d : ℝ))]
  cases m with
  | zero => simp
  | succ n =>
    have hc : (n+1 : ℝ)/(d : ℝ)^2=γ/2 := by simpa only [Nat.cast_add,Nat.cast_one] using hcal
    exact (initialRootWeightedSource_max_failure_le hdpos H hH.1 hH.2.1 hA hH.2.2 hγ1 hc hsmall).trans
      (ENNReal.ofReal_le_ofReal hshare)

/-- The actual finite-exclusion-weighted variance proxy. -/
noncomputable def scaledInitialFreshReceiverProxy (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  (d : ℝ)⁻¹ • ∑r,(initialFreshInverseRootCoefficient H v r)^2

theorem scaledInitialFreshReceiverProxy_eq_weighted (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    scaledInitialFreshReceiverProxy H v=scaledFreshReceiverProxy (initialRootWeightedSource d H) v := by
  simp only [scaledInitialFreshReceiverProxy,initialFreshInverseRootCoefficient_eq_weighted,
    scaledFreshReceiverProxy]

/-- The finite exclusion weighting costs two in the coefficient radius and
four in the variance proxy. The original MP gate and source budgets are retained. -/
theorem eventually_scaledInitialFreshReceiverProxy_failure_le (b : ℕ) (hb : 0< b) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0≤ A →
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4≤γ → γ≤3/4 →
      gaussianSample d m {v |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (scaledInitialFreshReceiverProxy H v)
          (40000*(16384*(A*4^Dv))^2*(d : ℝ)^(-7/8 : ℝ))} ≤
        ENNReal.ofReal (1/((b : ℝ)*(d : ℝ)^2)) := by
  filter_upwards [eventually_initialRootWeightedSource_max_failure_le b hb,
    eventually_ge_atTop (1 : ℕ)] with d hcoeff hd H N Dv A hH hA hbudget m γ hcal hγ hγ1
  have hdpos : 0< d := by omega
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hdpos
  let J : ℝ := 16384*(A*4^Dv)*(d : ℝ)^(-7/16 : ℝ)
  have hJ : 0≤ J := by dsimp [J];positivity
  have hpow : ((d : ℝ)^(-7/16 : ℝ))^2=(d : ℝ)^(-7/8 : ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hdR.le]
    norm_num
  have he : 40000*J^2=40000*(16384*(A*4^Dv))^2*(d : ℝ)^(-7/8 : ℝ) := by
    dsimp [J]
    rw [mul_pow,hpow,mul_assoc]
  apply (measure_mono (μ:=gaussianSample d m) ?_).trans
    (hcoeff H N Dv A hH hA hbudget m γ hcal hγ1)
  rintro v ⟨hMP,hbad⟩
  by_contra hn
  have hc : ∀r, |actualFreshCoefficient (initialRootWeightedSource d H) v r|≤ J := by
    intro r
    exact le_of_not_gt (fun hr => hn ⟨r,hr⟩)
  have hh := scaledFreshReceiverProxy_qfBound hdpos (initialRootWeightedSource d H) v
    hγ hγ1 hMP hJ hc
  rw [he,←scaledInitialFreshReceiverProxy_eq_weighted] at hh
  exact hbad hh

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `long_single_initial_binary_average` -/

section

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open ProperRecursion RadialRowDecoupling MPInsertion.GaussianIBP FreshQuadraticGate
  RadialGaussianStein CompressedLiftGram VerticalRootPairWick VerticalLongNormalOccupied

variable {d m : ℕ}

/-- The actual finite-exclusion-weighted, signed initial-root coefficients are
an exact uniform average over binary masks. The shape-dependent degree cost
stays inside each split coefficient. -/
theorem initialFreshInverseRoot_sum_eq_binary_average (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    (∑ r : Fin m, w r • initialFreshInverseRootCoefficient H v r) =
      ((2 : ℝ)^m)⁻¹ • ∑ b : Fin m → Bool, ∑ r : Fin m,
        w r • splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r := by
  simpa only [initialFreshInverseRootCoefficient_eq_weighted,
    signedFreshInverseRootCoefficient, splitFreshInverseRootCoefficient, smul_smul] using
    signedFreshReceiver_eq_binary_average (initialRootWeightedSource d H) v w
      (inverseCoordinateReceiver v)

/-- Exact centered-radius form of the actual initial-root averaging identity. -/
theorem initialFreshInverseRoot_radial_sum_eq_binary_average (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    (∑ r : Fin m, (sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r) =
      ((2 : ℝ)^m)⁻¹ • ∑ b : Fin m → Bool, ∑ r : Fin m,
        (sqRadius (v r)-1) •
          splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r :=
  initialFreshInverseRoot_sum_eq_binary_average H v _

/-- The full literal inverse-root response, with its used-column correction
unchanged, and its leading radial sum expressed as the exact mask average. -/
theorem root_inverse_response_eq_binary_radial_average_sub_used (hd : d ≠ 0)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    offdiagLift v ((offdiagGram v)⁻¹ *ᵥ rootSingleCombinedInitialCoordinates H v) =
      ((2 : ℝ)^m)⁻¹ • (∑ b : Fin m → Bool, ∑ r : Fin m,
        (sqRadius (v r)-1) •
          splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r) -
      ∑ r : Fin m, (∑ τ ∈ H.support,
        H τ * (2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ)) *
          rootInitialUsedColumnCoordinates τ v r) • inverseCoordinateReceiver v r := by
  rw [root_inverse_response_eq_radial_sum_sub_used hd]
  change (∑ r : Fin m, (sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r) - _ = _
  rw [initialFreshInverseRoot_radial_sum_eq_binary_average]

/-- Triangle inequality across the uniform mask average. This introduces no
union over masks and retains each complete signed split matrix before its norm. -/
theorem norm_initialFreshInverseRoot_sum_le_binary_average (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    ‖∑ r : Fin m, w r • initialFreshInverseRootCoefficient H v r‖ ≤
      ((2 : ℝ)^m)⁻¹ * ∑ b : Fin m → Bool,
        ‖∑ r : Fin m,
          w r • splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r‖ := by
  rw [initialFreshInverseRoot_sum_eq_binary_average, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ)^m)⁻¹)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `long_single_initial_binary_moment` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open ProperRecursion RadialRowDecoupling MPInsertion.GaussianIBP FreshQuadraticGate
  RadialGaussianStein

/-- Uniform finite Jensen for every natural norm power, including power zero. -/
theorem norm_uniform_average_pow_le {ι E : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (A : ι → E) (p : ℕ) :
    ‖((Fintype.card ι : ℝ)⁻¹) • ∑ i, A i‖^p ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖A i‖^p := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw : (∑ _i : ι, (Fintype.card ι : ℝ)⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hc
  have hconv := (convexOn_univ_norm (E := E)).pow (fun _ _ => norm_nonneg _) p
  have hj := hconv.map_sum_le (t := Finset.univ)
    (w := fun _i : ι => (Fintype.card ι : ℝ)⁻¹) (p := A)
    (fun _ _ => by positivity) hw (fun _ _ => Set.mem_univ _)
  change ‖∑ i, (Fintype.card ι : ℝ)⁻¹ • A i‖^p ≤
    ∑ i, (Fintype.card ι : ℝ)⁻¹ * ‖A i‖^p at hj
  simpa only [← Finset.smul_sum, ← Finset.mul_sum] using hj

/-- Jensen preserves the exact mask normalization. No factor depending on the
number of masks remains in the averaged moment. -/
theorem norm_initialFreshInverseRoot_sum_pow_le_binary_average {d m : ℕ}
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) (p : ℕ) :
    ‖∑ r : Fin m, w r • initialFreshInverseRootCoefficient H v r‖^p ≤
      ((2 : ℝ)^m)⁻¹ * ∑ b : Fin m → Bool,
        ‖∑ r : Fin m,
          w r • splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r‖^p := by
  rw [initialFreshInverseRoot_sum_eq_binary_average]
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] using
    norm_uniform_average_pow_le (fun b : Fin m → Bool => ∑ r : Fin m,
      w r • splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r) p

/-- Actual centered-radius moment inequality, with all original source signs
and finite-exclusion weights retained before taking a norm. -/
theorem norm_initialFreshInverseRoot_radial_sum_pow_le_binary_average {d m : ℕ}
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (p : ℕ) :
    ‖∑ r : Fin m, (sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r‖^p ≤
      ((2 : ℝ)^m)⁻¹ * ∑ b : Fin m → Bool,
        ‖∑ r : Fin m, (sqRadius (v r)-1) •
          splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r‖^p :=
  norm_initialFreshInverseRoot_sum_pow_le_binary_average H v _ p

/-- The actual radial moment on any gate is bounded by the uniform average of
the split moments on that same gate. Split-moment integrability is explicit;
this theorem neither restricts a Stein identity nor intersects mask events. -/
theorem integral_initialFreshInverseRoot_radial_sum_pow_le_binary_average {d m : ℕ}
    (μ : Measure (Fin m → Fin d → ℝ)) (S : Set (Fin m → Fin d → ℝ))
    (H : FramedCombination) (p : ℕ)
    (hI : ∀ b : Fin m → Bool, Integrable
      (fun v => ‖∑ r : Fin m, (sqRadius (v r)-1) •
        splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r‖^p)
      (μ.restrict S)) :
    (∫ v in S, ‖∑ r : Fin m,
      (sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r‖^p ∂μ) ≤
      ((2 : ℝ)^m)⁻¹ * ∑ b : Fin m → Bool,
        ∫ v in S, ‖∑ r : Fin m, (sqRadius (v r)-1) •
          splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r‖^p ∂μ := by
  have hmajor := (integrable_finsetSum Finset.univ (fun b _ => hI b)).const_mul
    (((2 : ℝ)^m)⁻¹)
  calc
    _ ≤ ∫ v in S, ((2 : ℝ)^m)⁻¹ * ∑ b : Fin m → Bool,
          ‖∑ r : Fin m, (sqRadius (v r)-1) •
            splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r‖^p ∂μ :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun v => pow_nonneg (norm_nonneg _) p))
        hmajor (Filter.Eventually.of_forall
          (fun v => norm_initialFreshInverseRoot_radial_sum_pow_le_binary_average H v p))
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun b _ => hI b)]

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `long_single_kernel_coefficient` -/

section

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open MPInverse

theorem signedOrthogonalMode_eval_zero_geometric (γ : ℝ) (n : ℕ) :
    (signedOrthogonalMode γ n).eval 0 = ∑k∈Finset.range (n+1),γ^k := by
  simp only [signedOrthogonalMode,eval_smul,smul_eq_mul,mpOrthogonal_eval_zero]
  rw [←mul_assoc,←mul_pow]
  norm_num

/-- Apart from its literal terminal coefficient, the raw primitive acts by the
same constant on the physical constraint kernel at every finite cutoff. -/
theorem rawMPPrimitivePolynomial_succ_eval_zero (γ : ℝ) (hγ : γ ≠ 1) (n : ℕ) :
    (rawMPPrimitivePolynomial γ (n+1)).eval 0 = 1/(1-γ) := by
  have hden : 1-γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  cases n with
  | zero =>
    rw [rawMPPrimitivePolynomial_one_formula]
    simp only [eval_smul,eval_sub,smul_eq_mul,signedOrthogonalMode_eval_zero_geometric,
      Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    field_simp
    <;> ring
  | succ n =>
    change (rawMPPrimitivePolynomial γ (n+2)).eval 0 = _
    rw [rawMPPrimitivePolynomial_add_two_eq_second_difference γ hγ]
    simp only [eval_smul,eval_add,eval_sub,smul_eq_mul,signedOrthogonalMode_eval_zero_geometric]
    simp only [geom_sum_eq hγ,pow_succ]
    field_simp
    <;> ring

theorem rawMPPrimitivePolynomial_succ_coeff_zero (γ : ℝ) (hγ : γ ≠ 1) (n : ℕ) :
    (rawMPPrimitivePolynomial γ (n+1)).coeff 0 = 1/(1-γ) := by
  simpa only [coeff_zero_eq_eval_zero] using rawMPPrimitivePolynomial_succ_eval_zero γ hγ n

end EllipsoidFitting.Graph.HorizontalMPEvolution

end
