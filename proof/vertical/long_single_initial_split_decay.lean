import proof.vertical.long_single_defect_moment
import proof.vertical.long_single_image_probability
import proof.vertical.long_masked_creation_moment
import proof.vertical.long_single_created_family_mass
import graph.vertical.tail_variance
import proof.vertical.long_double_decomposition
import proof.vertical.long_single_ward
import proof.vertical.fresh_split
import proof.vertical.long_single_initial

/-!
# Long single initial split decay

This module collects the following parts, each in its own section:

- `long_single_defect_bound`
- `long_single_initial_occupied_bound`
- `long_single_initial_occupied_probability`
- `long_single_initial_occupied_bridge`
- `long_single_initial_fresh_probability`
- `long_single_initial_split_tail`
- `long_single_initial_split_decay`
-/

/-! ## `long_single_defect_bound` -/

section

open Matrix MeasureTheory Filter Asymptotics
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  VerticalLongFiniteCoefficients VerticalCoarseEnvelope CompressedLiftGram MPForcedRecurrence
  FreshBoundaryCovariance MPInverse DoubleHit OriginalEstimatesProof.CorePhysical
  HorizontalSpaceSupport HomogeneousSourceSlices
variable {d m : ℕ}

/-- All square slices and all literal stem depths have room for the two
finite root-return labels, uniformly under the original source budget. -/
theorem eventually_rootDefect_capacity (κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ N Dv : ℕ,
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      2 * (Dv + mpLongInverseCap κ d N) + 2 ≤ d := by
  have hs := (((Real.isLittleO_pow_log_id_atTop (n := 1)).const_mul_left
    (2*κ+8)).comp_tendsto tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hs, hl, eventually_ge_atTop (1 : ℕ)] with d hs hl hd N Dv hbudget
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdim : (2*κ+8)*Real.log (d : ℝ) ≤ (d : ℝ) :=
    (le_abs_self _).trans (by
      simpa only [Function.comp_def, id_eq, Real.norm_eq_abs,
        abs_of_nonneg hdR.le, pow_one] using hs)
  have hcap := mpLongInverseCap_le_log_multiple_of_budget hκ hl hbudget
  have hDv : (Dv : ℝ) ≤ Real.log (d : ℝ) := by
    unfold rawVertexBudget at hbudget
    push_cast at hbudget
    nlinarith only [hbudget, Nat.cast_nonneg N (α := ℝ)]
  have hroom : (2 : ℝ) * (Dv + mpLongInverseCap κ d N) + 2 ≤ d := by
    nlinarith only [hDv, hcap, hl, hdim]
  exact_mod_cast hroom

/-- Moments of every literal root-defect forcing are supplied by the
original horizontal source, before applying the spectral receiver. -/
theorem integral_centeredDefectMomentSum_source_le
    {Dv T : ℕ} (hd : 0 < d) (hm : (m : ℝ) ≤ (d : ℝ)^2)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀τ∈H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4) (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (hcapacity : 2*(Dv+T)+2 ≤ d) :
    (∫v : Fin m → Fin d → ℝ, centeredDefectMomentSum H v T ∂gaussianSample d m) ≤
      (T+1 : ℝ)*(d : ℝ)^17*((2 : ℝ)^150*(Dv+T+2 : ℝ)^16*(A*4^Dv)/d)^32 := by
  have hs (j : ℕ) (hj : j < T) := integral_jointCreated_rootDefect_sixteen_le hd hm H
    (horizontalSpace_support hH) (fun n v => evaluate_framedSquareSlice_isSymm v H hH n)
    hsize hA hL1 hγ hγ1 hcal hsmall hcapacity j hj.le
  have hh := integral_centeredDefectMomentSum_le (m:=m) H T
    ((d : ℝ)^17*((2 : ℝ)^150*(Dv+T+2 : ℝ)^16*(A*4^Dv)/d)^32)
    (by positivity) hs
  simpa only [mul_assoc] using hh

/-- The literal finite root-return correction has a full 1/128 failure
reserve at the original noise-plus-tail radius. No principal estimate or
unproved comparison is an input. -/
theorem eventually_centeredFiniteDefectResponse_failure_le (κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      H ∈ horizontalSpace → (∀τ∈H.support, τ.toShape.vertexCount ≤ Dv) →
      0 ≤ A → finiteCoefficientL1 H ≤ A → 1 ≤ q →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀m : ℕ, (m : ℝ)/(d : ℝ)^2 = γ/2 → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (centeredFiniteDefectResponse H v γ (mpLongInverseCap κ d N))
          (rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N)} ≤
        ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
  filter_upwards [eventually_doubleHit_polynomial_metadata κ ((2 : ℝ)^150) 16 hκ (by positivity),
    eventually_rootDefect_capacity κ hκ]
    with d hmeta hcapacity H N Dv q A γ hH hsize hA hL1 hq hbudget m hcal hγ hγ1
  obtain ⟨hd, hsmall, hnumeric⟩ := hmeta N Dv hbudget
  have hdim := hcapacity N Dv hbudget
  let T := mpLongInverseCap κ d N
  let R := A*4^Dv*(d : ℝ)^(-3/8 : ℝ)
  have hRsmall : R ≤ rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N := by
    apply le_trans _ (coarse_radius_le_original_noise_add_tail hA hq)
    dsimp [R]
    gcongr
    norm_num
  by_cases hAz : A = 0
  · have hHz : H = 0 := eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hL1)
    have he : {v : Fin m → Fin d → ℝ |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (centeredFiniteDefectResponse H v γ T)
          (rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      apply hv.2
      rw [hHz, centeredFiniteDefectResponse_zero]
      apply QFBound.zero
      dsimp [rawGraphNoise, coefficientMomentFactor, rawCoefficientBudget, tailEnvelope]
      positivity
    rw [show mpLongInverseCap κ d N = T from rfl, he, measure_empty]
    exact bot_le
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm : (m : ℝ) ≤ (d : ℝ)^2 := by
    have hc := (div_eq_iff (ne_of_gt (pow_pos hdR 2))).mp hcal
    have hg : γ/2 ≤ 1 := by linarith only [hγ1]
    exact hc.le.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hg (sq_nonneg (d : ℝ)))
  have hMean := integral_centeredDefectMomentSum_source_le hd hm H hH hsize hA hL1
    (by linarith only [hγ] : 0 ≤ γ) hγ1 hcal hsmall hdim
  have hcoarse := centeredFiniteDefectResponse_coarse_failure_le_of_moments
    hd H hApos hγ hγ1 hMean hnumeric
  apply (measure_mono _).trans hcoarse
  intro v hv
  exact ⟨hv.1, fun hh => hv.2 (hh.mono hRsmall)⟩

/-- The finite correction is controlled for every admissible family with
the original source and spectral gates. Its failure cost fits inside the
single-hit reserve, leaving 5/128 for the principal comparison. -/
theorem centeredFiniteDefectResponse_failure_of_admissible
    {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) (κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
        QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
          (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
        ¬QFBound (centeredFiniteDefectResponse H v (γ d) (mpLongInverseCap κ d N))
          (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A+
            (1+RH)*tailEnvelope (1/16 : ℝ) N)} ≤
        ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
  filter_upwards [eventually_centeredFiniteDefectResponse_failure_le κ hκ,
    h.calibrated, h.aspect_range, eventually_sharpenedTraceOrder ε]
    with d hbound hcal hwindow horder H N Dv A RH hH hA hRH hbudget
  have hcal' : (m d : ℝ)/(d : ℝ)^2 = γ d/2 := by
    rw [hcal, aspect]
    ring
  have hq : 1 ≤ sharpenedTraceOrder ε d := by have hh := horder.2.1; omega
  have hh := hbound H N Dv (sharpenedTraceOrder ε d) A (γ d)
    hH.1 hH.2.1 hA hH.2.2 hq hbudget (m d) hcal' hwindow.1 hwindow.2
  apply (measure_mono _).trans hh
  rintro v ⟨_hsource, hMP, hbad⟩
  refine ⟨hMP, fun hgood => hbad (hgood.mono ?_)⟩
  have ht : 0 ≤ tailEnvelope (1/16 : ℝ) N := by unfold tailEnvelope; positivity
  have hmul := mul_nonneg hRH ht
  nlinarith only [hmul]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_initial_occupied_bound` -/

section

open Matrix Polynomial MeasureTheory Filter
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  HomogeneousSourceSlices HorizontalSpaceSupport UsedBoundaryMoments
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients VerticalLong.DoubleHit
  VerticalCoarseEnvelope CompressedLiftGram Quantitative HorizontalMPEvolution
variable {d m Dv T : ℕ}

/-- The literal normalized occupied quadratic contraction, expressed linearly
in the source polynomial. For degree-four rows, the quarter number operator
is precisely the occupied-row restriction. -/
noncomputable def occupiedQuadraticOperator :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] PolyMat (Fin m × Fin d) d where
  toFun K := fun i j => (d : ℝ)⁻¹ • ∑r : Fin m, ∑a : Fin d,
    MvPolynomial.X (r,i)*MvPolynomial.X (r,a)*((1/4 : ℝ) • rowNumberOperator r (K a j))
  map_add' K L := by
    funext i j
    simp only [Matrix.add_apply,rowNumberOperator_add,smul_add,mul_add,Finset.sum_add_distrib]
    rfl
  map_smul' c K := by
    funext i j
    simp only [Matrix.smul_apply,rowNumberOperator_smul,smul_comm (1/4 : ℝ) c,
      mul_smul_comm,←Finset.smul_sum,smul_comm (d : ℝ)⁻¹ c,RingHom.id_apply]
    rfl

noncomputable def occupiedSourceMatrix (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  evalPolyMatrix (fun rc => v rc.1 rc.2) (occupiedQuadraticOperator (framedPolynomial d m H))

theorem occupiedQuadraticOperator_eq_actual (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (i j : Fin d) :
    occupiedQuadraticOperator (framedPolynomial d m H) i j = signedOccupiedQuadratic H (i,j) := by
  unfold signedOccupiedQuadratic normalizedOccupiedQuadratic
  simp only [signedOccupiedSourceMatrix_eq_quarter_rowNumber H hrow,Matrix.smul_apply,
    rowNumberPolyMatrix_apply]
  rfl

@[simp] theorem occupiedSourceMatrix_zero (v : Fin m → Fin d → ℝ) :
    occupiedSourceMatrix 0 v = 0 := by
  simp [occupiedSourceMatrix,framedPolynomial]

theorem occupiedSourceMatrix_isPolyFn (H : FramedCombination) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => occupiedSourceMatrix H v i j) :=
  ⟨occupiedQuadraticOperator (framedPolynomial d m H) i j, fun _ => rfl⟩

theorem occupiedSourceMatrix_frob_integrable (H : FramedCombination) :
    Integrable (fun v : Fin m → Fin d → ℝ =>
      frobInner (occupiedSourceMatrix H v) (occupiedSourceMatrix H v)^16)
      (gaussianSample d m) := frob_pow_integrable _ (occupiedSourceMatrix_isPolyFn H) 16

/-- The occupied contraction gains a full d⁻¹ in L32 relative to the original
source's Frobenius moment. No independence from the source is assumed. -/
theorem integral_occupiedSourceMatrix_squareSlice_le (hd : 0< d)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (n : ℕ) (hn : n ≤ Dv) :
    (∫v : Fin m → Fin d → ℝ,
      frobInner (occupiedSourceMatrix (framedSquareSlice H n) v)
        (occupiedSourceMatrix (framedSquareSlice H n) v)^16 ∂gaussianSample d m) ≤
      (d : ℝ)^17*((2 : ℝ)^28*(Dv+1 : ℝ)^3*(A*4^Dv)/d)^32 := by
  by_cases hn0 : n=0
  · subst n
    rw [framedSquareSlice_zero_of_horizontal_support H (horizontalSpace_support hH)]
    simp only [occupiedSourceMatrix_zero,frobInner_eq_sum,Matrix.zero_apply,mul_zero,
      Finset.sum_const_zero,zero_pow (by decide : 16≠0),integral_zero]
    positivity
  let G := framedSquareSlice H n
  have hg : ∀τ∈G.support,ProperHorizontalShape τ :=
    fun τ hτ => horizontalSpace_support hH τ (framedSquareSlice_support_subset H n hτ)
  have hrow : ∀τ∈G.support,τ.DegreeFourRows := fun τ hτ => InitialWrapHermite.degreeFourRows_of_horizontalShape (hg τ hτ)
  have hK (ij : Fin d×Fin d) : framedPolynomial d m G ij.1 ij.2 ∈ chaosSubmodule d (4*n) := by
    simpa only [G,sourceMap_none,sourceDepthCost,Nat.add_zero] using
      sourceMap_squareSlice_chaos H (horizontalSpace_support hH) n none ij.1 ij.2
  have hm := signedOccupiedQuadratic_moment_sixteen_le hd (4*n) (by omega) G hrow hK
  have hs := integral_sourceMap_frob16_of_support_le (T:=T) hd G hg
    (fun v => evaluate_framedSquareSlice_isSymm v H hH n)
    (fun τ hτ => hsize τ (framedSquareSlice_support_subset H n hτ)) hA
    ((framedSquareSlice_l1_le H n).trans hL1) hγ hγ1 hcal hsmall none (by simp)
  have hs' : expectation d m (hilbertEnergyPolynomial
      (fun ij : Fin d×Fin d => framedPolynomial d m G ij.1 ij.2)^16) ≤
      (d : ℝ)^17*(4*(A*4^Dv))^32 := by
    simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,hilbertEnergyPolynomial,
      map_pow,map_sum,Fintype.sum_prod_type,sourceMap_none,framedPolynomial_eval,
      frobInner_eq_sum,pow_two,map_mul] using hs
  have hh := hm.trans (mul_le_mul_of_nonneg_left hs' (by positivity))
  have hdeg : (4*n+3 : ℝ) ≤ 4*(Dv+1 : ℝ) := by exact_mod_cast (by omega : 4*n+3 ≤ 4*(Dv+1))
  have hc : (2^40*(4*n+3 : ℝ)^6/(d : ℝ)^2)^16*
      ((d : ℝ)^17*(4*(A*4^Dv))^32) ≤
      (d : ℝ)^17*((2 : ℝ)^28*(Dv+1 : ℝ)^3*(A*4^Dv)/d)^32 := by
    -- Keep the large source powers opaque during normalization.
    have hscale (x y z : ℝ) :
        (2^40*(4*x)^6/z^2)^16*(z^17*(4*y)^32) =
          z^17*(2^28*x^3*y/z)^32 := by ring
    calc
      _ ≤ (2^40*(4*(Dv+1 : ℝ))^6/(d : ℝ)^2)^16*
          ((d : ℝ)^17*(4*(A*4^Dv))^32) := by gcongr
      _ = _ := hscale (Dv+1) (A*4^Dv) d
  have he : (fun ij : Fin d×Fin d =>
      occupiedQuadraticOperator (framedPolynomial d m G) ij.1 ij.2)=signedOccupiedQuadratic G := by
    funext ij
    exact occupiedQuadraticOperator_eq_actual G hrow _ _
  rw [←he] at hh
  push_cast at hh
  have hout := hh.trans hc
  simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,hilbertEnergyPolynomial,
    map_pow,map_sum,map_mul,Fintype.sum_prod_type,frobInner_eq_sum,pow_two,
    occupiedSourceMatrix,evalPolyMatrix_apply,G] using hout

/-- All original source slices are combined with polynomial metadata cost. -/
theorem integral_occupiedSourceMatrix_le (hd : 0< d)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d ≤ 1/2) :
    (∫v : Fin m → Fin d → ℝ,
      frobInner (occupiedSourceMatrix H v) (occupiedSourceMatrix H v)^16 ∂gaussianSample d m) ≤
      (d : ℝ)^17*((2 : ℝ)^28*(Dv+1 : ℝ)^4*(A*4^Dv)/d)^32 := by
  let R : ℝ := (2 : ℝ)^28*(Dv+1 : ℝ)^3*(A*4^Dv)/d
  have hS : ∀τ∈H.support,τ.squares ≤ Dv := by
    intro τ hτ
    have hh := hsize τ hτ
    change τ.squares+(τ.interior+2) ≤ Dv at hh
    omega
  have hi (n : ℕ) (_hn : n∈Finset.range (Dv+1)) :
      Integrable (fun v : Fin m → Fin d → ℝ =>
        (∑ij : Fin d×Fin d,(occupiedSourceMatrix (framedSquareSlice H n) v ij.1 ij.2)^2)^16)
        (gaussianSample d m) := by
    simpa only [Fintype.sum_prod_type,frobInner_eq_sum,pow_two] using
      occupiedSourceMatrix_frob_integrable (d:=d) (m:=m) (framedSquareSlice H n)
  have hMom (n : ℕ) (hn : n∈Finset.range (Dv+1)) :
      (∫v : Fin m → Fin d → ℝ,
        (∑ij : Fin d×Fin d,(occupiedSourceMatrix (framedSquareSlice H n) v ij.1 ij.2)^2)^16
          ∂gaussianSample d m) ≤ (d : ℝ)^17*R^32 := by
    simpa only [Fintype.sum_prod_type,frobInner_eq_sum,pow_two,R] using
      integral_occupiedSourceMatrix_squareSlice_le hd H hH hsize hA hL1 hγ hγ1 hcal hsmall n
        (by have hh := Finset.mem_range.mp hn;omega)
  have hh := integral_hilbert_sum_sixteen_le (gaussianSample d m) (Finset.range (Dv+1))
    (fun n v (ij : Fin d×Fin d) => occupiedSourceMatrix (framedSquareSlice H n) v ij.1 ij.2)
    ((d : ℝ)^17) R hi hMom
  have he (v : Fin m → Fin d → ℝ) (ij : Fin d×Fin d) :
      occupiedSourceMatrix H v ij.1 ij.2 =
        ∑n∈Finset.range (Dv+1),occupiedSourceMatrix (framedSquareSlice H n) v ij.1 ij.2 := by
    have hs := congrArg (fun G : FramedCombination => occupiedSourceMatrix G v)
      (sum_framedSquareSlice H Dv hS)
    simp only [occupiedSourceMatrix,framedPolynomial,map_sum] at hs
    simpa only [occupiedSourceMatrix,framedPolynomial,Matrix.sum_apply] using congrArg (fun M : Mat d => M ij.1 ij.2) hs.symm
  simp_rw [←he] at hh
  have hr : (Dv+1 : ℝ)*R=(2 : ℝ)^28*(Dv+1 : ℝ)^4*(A*4^Dv)/d := by dsimp [R];ring
  simpa only [Fintype.sum_prod_type,frobInner_eq_sum,pow_two,Finset.card_range,
    Nat.cast_add,Nat.cast_one,hr] using hh

end EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

end

/-! ## `long_single_initial_occupied_probability` -/

section

open Matrix Polynomial MeasureTheory Filter
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  GaussianPolynomialEnergy MPInsertion.GaussianIBP HorizontalSpaceSupport
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients VerticalLong.DoubleHit
  VerticalCoarseEnvelope CompressedLiftGram Quantitative HorizontalMPEvolution MPInverse
variable {d m Dv T : ℕ}

/-- Actual symmetric occupied-row correction in the fresh outer derivative. -/
noncomputable def occupiedInitialCorrection (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d := fun i j => if i=j then 0 else
      2*(occupiedSourceMatrix H v i j+occupiedSourceMatrix H v j i)

theorem occupiedInitialCorrection_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : (occupiedInitialCorrection H v).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [occupiedInitialCorrection]
  by_cases hij : i=j
  · subst j; simp
  · simp [hij,Ne.symm hij,add_comm]

theorem occupiedInitialCorrection_frob_le (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    frobInner (occupiedInitialCorrection H v) (occupiedInitialCorrection H v) ≤
      16*frobInner (occupiedSourceMatrix H v) (occupiedSourceMatrix H v) := by
  calc
    _ ≤ ∑i : Fin d,∑j : Fin d,8*((occupiedSourceMatrix H v i j)^2+
        (occupiedSourceMatrix H v j i)^2) := by
      simp only [frobInner_eq_sum]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i=j
      · simp only [occupiedInitialCorrection,ite_eq_left hij,zero_mul]
        positivity
      · simp only [occupiedInitialCorrection,ite_eq_right hij]
        nlinarith [sq_nonneg (occupiedSourceMatrix H v i j-occupiedSourceMatrix H v j i)]
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,←Finset.mul_sum,frobInner_eq_sum,pow_two]
      rw [Finset.sum_comm (f:=fun i j : Fin d => occupiedSourceMatrix H v j i*occupiedSourceMatrix H v j i)]
      ring

theorem occupiedInitialCorrection_integrable (H : FramedCombination) :
    Integrable (fun v : Fin m → Fin d → ℝ =>
      frobInner (occupiedInitialCorrection H v) (occupiedInitialCorrection H v)^16)
      (gaussianSample d m) := by
  apply frob_pow_integrable
  intro i j
  by_cases hij : i=j
  · simpa only [occupiedInitialCorrection,ite_eq_left hij] using (IsPolyFn.const (d:=d) (m:=m) (0 : ℝ))
  · simpa only [occupiedInitialCorrection,ite_eq_right hij] using
      (IsPolyFn.const (d:=d) (m:=m) (2 : ℝ)).mul
        ((occupiedSourceMatrix_isPolyFn H i j).add (occupiedSourceMatrix_isPolyFn H j i))

theorem integral_occupiedInitialCorrection_le (hd : 0< d)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d ≤ 1/2) :
    (∫v : Fin m → Fin d → ℝ,
      frobInner (occupiedInitialCorrection H v) (occupiedInitialCorrection H v)^16 ∂gaussianSample d m) ≤
      (d : ℝ)^17*((2 : ℝ)^30*(Dv+1 : ℝ)^4*(A*4^Dv)/d)^32 := by
  have hs := integral_occupiedSourceMatrix_le (d:=d) (m:=m) (Dv:=Dv) (T:=T) hd H hH hsize hA hL1 hγ hγ1 hcal hsmall
  have hi := (occupiedSourceMatrix_frob_integrable (d:=d) (m:=m) H).const_mul (16^16 : ℝ)
  have hb := integral_mono_of_nonneg
    (f:=fun v : Fin m → Fin d → ℝ =>
      frobInner (occupiedInitialCorrection H v) (occupiedInitialCorrection H v)^16)
    (Filter.Eventually.of_forall (fun _ => by positivity)) hi
    (Filter.Eventually.of_forall (fun v => by
      have hh := pow_le_pow_left₀ (frobInner_self_nonneg _) (occupiedInitialCorrection_frob_le H v) 16
      simpa only [mul_pow] using hh))
  rw [integral_const_mul] at hb
  apply (hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))).trans_eq
  have hscale (x y : ℝ) : (16 : ℝ)^16*(x*y^32)=x*(4*y)^32 := by
    rw [mul_pow]
    ring
  have hbase : (2 : ℝ)^30*(Dv+1 : ℝ)^4*(A*4^Dv)/d=
      4*((2 : ℝ)^28*(Dv+1 : ℝ)^4*(A*4^Dv)/d) := by ring
  rw [hbase]
  exact hscale _ _

/-- Markov transfer for this same-sample source correction. -/
theorem occupiedInitialCorrection_coarse_failure_le (hd : 0< d)
    (H : FramedCombination) {A C : ℝ} (hA : 0< A)
    (hMean : (∫v : Fin m → Fin d → ℝ,
      frobInner (occupiedInitialCorrection H v) (occupiedInitialCorrection H v)^16 ∂gaussianSample d m) ≤
      (d : ℝ)^17*(C*(A*4^Dv)/d)^32)
    (hnum : C^32 ≤ (d : ℝ)/128) :
    gaussianSample d m {v | ¬QFBound (occupiedInitialCorrection H v)
      (A*4^Dv*(d : ℝ)^(-3/8 : ℝ))} ≤ ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  let F : ℝ := A*4^Dv
  let R : ℝ := F*(d : ℝ)^(-3/8 : ℝ)
  have hF : 0< F := by dsimp [F];positivity
  have hR : 0< R := mul_pos hF (Real.rpow_pos_of_pos hdR _)
  have hi := (occupiedInitialCorrection_integrable (d:=d) (m:=m) H).div_const (R^32)
  have hm := hi.measure_le_integral (s := {v | ¬QFBound (occupiedInitialCorrection H v) R})
    (Filter.Eventually.of_forall (fun _ => by positivity))
    (fun v (hv : ¬QFBound (occupiedInitialCorrection H v) R) => by
      have hb : R^2 < frobInner (occupiedInitialCorrection H v) (occupiedInitialCorrection H v) := by
        apply lt_of_not_ge
        intro hh
        exact hv (QFBound_of_frobInner_self_le (occupiedInitialCorrection_isSymm H v) hR.le hh)
      apply (le_div_iff₀ (pow_pos hR _)).mpr
      simpa only [one_mul,←pow_mul] using pow_le_pow_left₀ (sq_nonneg R) hb.le 16)
  apply hm.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div]
  apply (div_le_div_of_nonneg_right hMean (pow_nonneg hR.le 32)).trans
  have he : (d : ℝ)^17*(C*F/d)^32/R^32 = C^32*(d : ℝ)^(-3 : ℝ) :=
    finite_forcing_moment_quotient hdR hF
  calc
    _ = C^32*(d : ℝ)^(-3 : ℝ) := he
    _ ≤ ((d : ℝ)/128)*(d : ℝ)^(-3 : ℝ) :=
      mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hdR.le _)
    _ = _ := by
      rw [Real.rpow_neg hdR.le,Real.rpow_ofNat]
      field_simp [hdR.ne']

/-- The original source budget pays for the occupied initial correction with
one 1/128 failure share. No spectral or source-value gate is required. -/
theorem eventually_occupiedInitialCorrection_failure_le :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      H∈horizontalSpace → (∀τ∈H.support,τ.toShape.vertexCount ≤ Dv) →
      0 ≤ A → finiteCoefficientL1 H ≤ A → 1 ≤ q →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀m : ℕ, (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | ¬QFBound (occupiedInitialCorrection H v)
        (rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N)} ≤
          ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
  filter_upwards [eventually_doubleHit_polynomial_metadata 0 ((2 : ℝ)^30) 4
    (by norm_num) (by positivity)]
    with d hmeta H N Dv q A γ hH hsize hA hL1 hq hbudget m hcal hγ hγ1
  obtain ⟨hd,hsmall,hnum⟩ := hmeta N Dv hbudget
  by_cases hAz : A=0
  · have hHz := eq_zero_of_finiteCoefficientL1_le_zero H (by simpa only [hAz] using hL1)
    have he : {v : Fin m → Fin d → ℝ | ¬QFBound (occupiedInitialCorrection H v)
        (rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      apply hv
      have hz : occupiedInitialCorrection H v=0 := by
        rw [hHz]
        apply Matrix.ext
        intro i j
        simp only [occupiedInitialCorrection,occupiedSourceMatrix_zero,Matrix.zero_apply,
          add_zero,mul_zero,ite_self]
      rw [hz]
      apply QFBound.zero
      unfold rawGraphNoise coefficientMomentFactor rawCoefficientBudget tailEnvelope
      positivity
    rw [he,measure_empty]
    exact bot_le
  have hApos : 0< A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hMean := integral_occupiedInitialCorrection_le
    (d:=d) (m:=m) (Dv:=Dv) (T:=mpLongInverseCap 0 d N) hd H hH hsize hA hL1
    (by linarith only [hγ] : 0 ≤ γ) hγ1 hcal hsmall
  have hnum' : ((2 : ℝ)^30*(Dv+1 : ℝ)^4)^32 ≤ (d : ℝ)/128 := by
    apply le_trans _ hnum
    have hc : (1 : ℝ) ≤ primitiveFrobConstant := by norm_num [primitiveFrobConstant]
    have ht : (1 : ℝ) ≤ mpLongInverseCap 0 d N+1 := by
      have hcap : (0 : ℝ) ≤ mpLongInverseCap 0 d N := Nat.cast_nonneg _
      linarith only [hcap]
    have hp : (1 : ℝ) ≤ primitiveFrobConstant^32*(mpLongInverseCap 0 d N+1 : ℝ)^80 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (one_le_pow₀ ht)
    calc
      _ ≤ ((2 : ℝ)^30*(Dv+mpLongInverseCap 0 d N+2 : ℝ)^4)^32 := by
        have hcap : (0 : ℝ) ≤ mpLongInverseCap 0 d N := Nat.cast_nonneg _
        gcongr <;> linarith only [hcap]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hp
  have hc := occupiedInitialCorrection_coarse_failure_le
    (d:=d) (m:=m) (Dv:=Dv) (C:=(2 : ℝ)^30*(Dv+1 : ℝ)^4) hd H hApos hMean hnum'
  have hR : A*4^Dv*(d : ℝ)^(-3/8 : ℝ) ≤
      rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N := by
    apply le_trans _ (coarse_radius_le_original_noise_add_tail hA hq)
    gcongr
    norm_num
  apply (measure_mono _).trans hc
  intro v hv
  exact fun hg => hv (hg.mono hR)

end EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

end

/-! ## `long_single_initial_occupied_bridge` -/

section

open Matrix Polynomial MeasureTheory Filter
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients InitialInsertion
variable {d m : ℕ}

theorem eval_occupiedOuterDerivativePolynomial (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) (occupiedOuterDerivativePolynomial H)=
      occupiedInitialCorrection H v := by
  apply Matrix.ext
  intro i j
  by_cases hij : i=j
  · simp only [evalPolyMatrix_apply,occupiedOuterDerivativePolynomial,
      occupiedInitialCorrection,ite_eq_left hij,map_zero]
  · simp only [evalPolyMatrix_apply,occupiedOuterDerivativePolynomial,
      occupiedInitialCorrection,ite_eq_right hij,MvPolynomial.smul_eval,map_add,
      occupiedSourceMatrix,evalPolyMatrix_apply,
      occupiedQuadraticOperator_eq_actual H hrow]

/-- The probability estimate for the occupied field applies to the actual
fresh outer derivative minus its full covariance response. -/
theorem eval_freshOuterDerivative_sub_covariance (H : FramedCombination)
    (hH : H∈horizontalSpace) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2)
      (freshOuterDerivativePolynomial (framedPolynomial d m H)-
        fullOuterCovariancePolynomial (framedPolynomial d m H))=
      -occupiedInitialCorrection H v := by
  rw [freshOuterDerivative_horizontal_eq_covariance_sub_occupied H hH]
  have he : fullOuterCovariancePolynomial (framedPolynomial d m H)-
      occupiedOuterDerivativePolynomial H-fullOuterCovariancePolynomial (framedPolynomial d m H)=
      -occupiedOuterDerivativePolynomial H := by module
  rw [he,map_neg,eval_occupiedOuterDerivativePolynomial]
  intro τ hτ
  exact InitialWrapHermite.degreeFourRows_of_horizontalShape
    (HorizontalSpaceSupport.horizontalSpace_support hH τ hτ)

theorem eventually_freshOuterDerivative_covariance_error_failure_le :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      H∈horizontalSpace → (∀τ∈H.support,τ.toShape.vertexCount ≤ Dv) →
      0 ≤ A → finiteCoefficientL1 H ≤ A → 1 ≤ q →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀m : ℕ, (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | ¬QFBound
        (evalPolyMatrix (fun rc=>v rc.1 rc.2)
          (freshOuterDerivativePolynomial (framedPolynomial d m H)-
            fullOuterCovariancePolynomial (framedPolynomial d m H)))
        (rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N)} ≤
          ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
  filter_upwards [eventually_occupiedInitialCorrection_failure_le] with d hd
  intro H N Dv q A γ hH hsize hA hL1 hq hbudget m hcal hγ hγ1
  apply (measure_mono _).trans (hd H N Dv q A γ hH hsize hA hL1 hq hbudget m hcal hγ hγ1)
  intro v hv hg
  apply hv
  rw [eval_freshOuterDerivative_sub_covariance H hH v]
  exact hg.neg

/-- Evaluation identifies the occupied term in the number-transformed
actual sourceDerivativeInitial identity with its quantitatively bounded
matrix field, without a separate matching hypothesis. -/
theorem eval_initialDerivative_number_eq_selected_covariance_occupied
    (H : FramedCombination) (hH : H∈horizontalSpace) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) (boundaryNumberDefect (initialDerivativeMatrixPolynomial H))=
      (2 : ℝ) • evalPolyMatrix (fun rc=>v rc.1 rc.2) (freshBoundaryNumberClosed (framedPolynomial d m H))-
      (3 : ℝ) • evalPolyMatrix (fun rc=>v rc.1 rc.2) (boundaryNumberDefect (offdiagConstraintPoly (framedPolynomial d m H)))+
      (1/2 : ℝ) • evalPolyMatrix (fun rc=>v rc.1 rc.2) (boundaryNumberDefect (radialConstraintLiftPolynomial (framedPolynomial d m H)))-
      (4 : ℝ) • evalPolyMatrix (fun rc=>v rc.1 rc.2) (fullOuterCovariancePolynomial (framedPolynomial d m H))+
      (4 : ℝ) • occupiedInitialCorrection H v := by
  rw [initialDerivative_number_eq_selected_covariance_occupied H hH]
  simp only [map_add,map_sub,map_smul]
  rw [eval_occupiedOuterDerivativePolynomial]
  intro τ hτ
  exact InitialWrapHermite.degreeFourRows_of_horizontalShape
    (HorizontalSpaceSupport.horizontalSpace_support hH τ hτ)

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_initial_fresh_probability` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof MPInsertion.GaussianIBP
  VerticalLongNormalOccupied InitialInsertion

/-- The literal fresh outer derivative is quantitatively centered at
2γ times the original source. The covariance and occupied failures each
cost 1/128; this component estimate does not close the inverse residual. -/
theorem eventually_freshOuterDerivative_centered_failure_le :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → 1 ≤ q →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀m : ℕ, (m : ℝ)/(d : ℝ)^2 = γ/2 → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | ¬QFBound
        (evalPolyMatrix (fun rc => v rc.1 rc.2)
          (freshOuterDerivativePolynomial (framedPolynomial d m H)) -
            (2*γ) • evaluateFramed v H)
        (33*(rawGraphNoise d q N Dv A + tailEnvelope (1/16 : ℝ) N))} ≤
        ENNReal.ofReal (1/(64*(d : ℝ)^2)) := by
  filter_upwards [eventually_fullOuterCovarianceInitial_centered_failure_le 128 (by norm_num),
    eventually_occupiedInitialCorrection_failure_le, eventually_ge_atTop (1 : ℕ)]
    with d hcov hocc hd H N Dv q A γ hH hA hq hbudget m hcal hγ hγ1
  let R : ℝ := rawGraphNoise d q N Dv A + tailEnvelope (1/16 : ℝ) N
  let C : Set (Fin m → Fin d → ℝ) := {v | ¬QFBound
    (fullOuterCovarianceInitial H v - (2*γ) • evaluateFramed v H) (32*R)}
  let O : Set (Fin m → Fin d → ℝ) := {v | ¬QFBound (occupiedInitialCorrection H v) R}
  have hsub : {v : Fin m → Fin d → ℝ | ¬QFBound
        (evalPolyMatrix (fun rc => v rc.1 rc.2)
          (freshOuterDerivativePolynomial (framedPolynomial d m H)) -
            (2*γ) • evaluateFramed v H) (33*R)} ⊆ C ∪ O := by
    intro v hv
    by_contra hn
    have hc : QFBound (fullOuterCovarianceInitial H v - (2*γ) • evaluateFramed v H) (32*R) :=
      Classical.byContradiction (fun hh => hn (Or.inl hh))
    have ho : QFBound (occupiedInitialCorrection H v) R :=
      Classical.byContradiction (fun hh => hn (Or.inr hh))
    have he : evalPolyMatrix (fun rc => v rc.1 rc.2)
        (freshOuterDerivativePolynomial (framedPolynomial d m H)) -
          (2*γ) • evaluateFramed v H =
        (fullOuterCovarianceInitial H v - (2*γ) • evaluateFramed v H) -
          occupiedInitialCorrection H v := by
      have hh := eval_freshOuterDerivative_sub_covariance H hH.1 v
      rw [map_sub] at hh
      change _ - fullOuterCovarianceInitial H v = _ at hh
      linear_combination (norm := module) hh
    apply hv
    rw [he, show 33*R = 32*R+R by ring]
    exact hc.sub ho
  have htotal := (measure_mono hsub).trans ((measure_union_le C O).trans
    (add_le_add (hcov H N Dv q A γ hH hA hq hbudget m hcal (by linarith) hγ1)
      (hocc H N Dv q A γ hH.1 hH.2.1 hA hH.2.2 hq hbudget m hcal hγ hγ1)))
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsum : ENNReal.ofReal (1/(128*(d : ℝ)^2)) +
      ENNReal.ofReal (1/(128*(d : ℝ)^2)) = ENNReal.ofReal (1/(64*(d : ℝ)^2)) := by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp [hdR.ne']
    <;> ring
  simpa only [R, Nat.cast_ofNat, hsum] using htotal

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_initial_split_tail` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open FreshQuadraticGate RadialRowDecoupling RadialGaussianStein ProperRecursion
  CompressedLiftGram OriginalEstimatesProof

/-- Explicit variance scale after dividing the receiver square sum by d. -/
noncomputable def initialSplitVarianceRadius (d Dv : ℕ) (A : ℝ) : ℝ :=
  40000*(8192*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv))^2*(d : ℝ)^(-7/8 : ℝ)

/-- A probability estimate for every actual binary component under the
original source budget and MP event. All coefficient dependence is handled
by the proved normalization and independence bridge. -/
theorem exists_eventually_initialSplit_radial_tail_bound :
    ∃K : ℝ, 0< K ∧ ∀(c : ℕ), 0< c →
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0≤ A →
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4≤γ → γ≤3/4 →
      ∀b : Fin m → Bool,∀(q : ℕ), 0< q → ∀r : ℝ, 0< r → ∀qAnnulus : ℕ,
      gaussianSample d m {v |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (∑i,(sqRadius (v i)-1) •
          splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b i) r} ≤
        ENNReal.ofReal (1/((c : ℝ)*(d : ℝ)^2)) +
        (ENNReal.ofReal ((d : ℝ)*(((2*q : ℕ) : ℝ)*K*initialSplitVarianceRadius d Dv A)^q/r^(2*q)) +
        ENNReal.ofReal ((m : ℝ)*((8*qAnnulus : ℕ) : ℝ)^(2*qAnnulus)/(d : ℝ)^qAnnulus)) := by
  obtain ⟨K,hK,hbound⟩ := exists_actualSplit_radial_tail_bound_on_event
  refine ⟨K,hK,?_⟩
  intro c hc
  filter_upwards [eventually_splitInitialReceiverVariance_failure_le c hc,
    eventually_ge_atTop (1 : ℕ)] with d hproxy hd H N Dv A hH hA hbudget m γ hcal hγ hγ1 b q hq r hr qAnnulus
  have hdpos : 0< d := by omega
  have hdR : (d : ℝ)≠0 := (Nat.cast_pos.mpr hdpos : (0 : ℝ)< d).ne'
  let U : ℝ := initialSplitVarianceRadius d Dv A
  have hU : 0≤ U := by dsimp [U,initialSplitVarianceRadius];positivity
  let E : Set (Fin m → Fin d → ℝ) := {v |
    QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))}
  have hV : gaussianSample d m {v | v∈E ∧
      ¬QFBound (∑i,(splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b i)^2)
        ((d : ℝ)*U)} ≤ ENNReal.ofReal (1/((c : ℝ)*(d : ℝ)^2)) :=
    hproxy H N Dv A hH hA hbudget m γ hcal hγ hγ1 b
  have hh := hbound d m hdpos (initialRootWeightedSource d H) b
    ((d : ℝ)*U) (by positivity) q hq r hr qAnnulus E _ hV
  have he : ((2*q : ℕ) : ℝ)*(K/(d : ℝ))*((d : ℝ)*U)=((2*q : ℕ) : ℝ)*K*U := by
    field_simp
  simpa only [he,E,Set.mem_ofPred_eq,U] using hh

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `long_single_initial_split_decay` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open FreshQuadraticGate RadialRowDecoupling RadialGaussianStein ProperRecursion
  CompressedLiftGram OriginalEstimatesProof VerticalLongFiniteCoefficients FreshBoundaryCovariance HorizontalSourceMoments
  EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment

/-- Each actual binary split has dimension-decaying radial size under the
original budget and MP gate, at any fixed inverse-square failure allowance.
This theorem is uniform in the mask and does not intersect mask good events. -/
theorem eventually_initialSplit_radial_failure_le (c : ℕ) (hc : 0< c) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0≤ A →
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4≤γ → γ≤3/4 →
      ∀b : Fin m → Bool,
      gaussianSample d m {v |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (∑i,(sqRadius (v i)-1) •
          splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b i)
          ((A*4^Dv)*(d : ℝ)^(-1/8 : ℝ))} ≤
        ENNReal.ofReal (1/((c : ℝ)*(d : ℝ)^2)) := by
  obtain ⟨K,hK,hbound⟩ := exists_eventually_initialSplit_radial_tail_bound
  have hc3 : 0<3*c := by omega
  have hcR : (0 : ℝ)<3*(c : ℝ) := by positivity
  have hcne : (c : ℝ)≠0 := (Nat.cast_pos.mpr hc : (0 : ℝ)< c).ne'
  filter_upwards [hbound (3*c) hc3,
    eventually_radial_order32_tail_le_fraction K (40000*32768^2) (3*(c : ℝ)) hK.le hcR,
    eventually_radial_order32_cubic_le_fraction (40 : ℝ) (3*(c : ℝ)) hcR,
    eventually_ge_atTop (1 : ℕ)] with d htail hnumeric hann hd H N Dv A hH hA hbudget m γ hcal hγ hγ1 b
  have hdpos : 0< d := by omega
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hdpos
  have hdne : (d : ℝ)≠0 := hdR.ne'
  by_cases hAz : A=0
  · have hHz : H=0 := eq_zero_of_finiteCoefficientL1_le_zero H (by simpa only [hAz] using hH.2.2)
    simp [hHz,hAz,initialRootWeightedSource,weightedSourceCombination,
      splitFreshInverseRootCoefficient,QFBound]
  have hApos : 0< A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hF : 0< A*4^Dv := by positivity
  have hR : 0<(A*4^Dv)*(d : ℝ)^(-1/8 : ℝ) := by positivity
  have hU : 0 ≤ initialSplitVarianceRadius d Dv A := by unfold initialSplitVarianceRadius;positivity
  have hUbound : initialSplitVarianceRadius d Dv A≤
      (40000*32768^2)*(A*4^Dv)^2*(d : ℝ)^(-3/8 : ℝ) :=
    scaledMaskedVariance_le (by exact_mod_cast hd) hA (vertex_le_log_of_rawBudget hbudget)
  have hmoment := hnumeric (A*4^Dv) (initialSplitVarianceRadius d Dv A) hF hU hUbound
  have hmR : (m : ℝ)≤(d : ℝ)^2 := by
    apply (div_le_one (sq_pos_of_pos hdR)).mp
    rw [hcal]
    linarith
  have hm : m≤ d^2 := by exact_mod_cast hmR
  have hannulus : (m : ℝ)*((8*5 : ℕ) : ℝ)^(2*5)/(d : ℝ)^5≤
      1/(3*(c : ℝ)*(d : ℝ)^2) := by
    calc
      _ ≤ (40 : ℝ)^10/(d : ℝ)^3 := by
        calc
          _ ≤ (d : ℝ)^2*(40 : ℝ)^10/(d : ℝ)^5 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmR (by positivity)) (by positivity)
          _ = _ := by field_simp [hdne]
      _ ≤ (40 : ℝ)^32/(d : ℝ)^3 := div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤40) (by norm_num : 10≤32)) (by positivity)
      _ ≤ _ := hann
  have ht := htail H N Dv A hH hA hbudget m γ hcal hγ hγ1 b 32
    (by norm_num) ((A*4^Dv)*(d : ℝ)^(-1/8 : ℝ)) hR 5
  have hshare : 1/(((3*c : ℕ) : ℝ)*(d : ℝ)^2)=1/(3*(c : ℝ)*(d : ℝ)^2) := by norm_num
  simp only [hshare,show ((2*32 : ℕ) : ℝ)=(64 : ℝ) by norm_num,
    show 2*32=64 by norm_num] at ht
  apply ht.trans
  apply le_trans (add_le_add le_rfl
    (add_le_add (ENNReal.ofReal_le_ofReal hmoment) (ENNReal.ofReal_le_ofReal hannulus)))
  have he : 1/(3*(c : ℝ)*(d : ℝ)^2) +
      (1/(3*(c : ℝ)*(d : ℝ)^2)+1/(3*(c : ℝ)*(d : ℝ)^2))=
      1/((c : ℝ)*(d : ℝ)^2) := by field_simp [hcne,hdne]; ring
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity),he]

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end
