import proof.ridge.diagonal_moment
import graph.vertical.physical.feature_moments
import graph.vertical.receiver_leave_one_row
import proof.progress
import proof.polynomial.dual.inverse_trace
import graph.original.estimates_budgets
import quantitative.witness_calibration

/-!
# Angular

This module collects the following parts, each in its own section:

- `isotropy`: Exact second moments of unit-direction measurements
- `distance`: The average leave-one-out distance of the Gaussian rank-one features
- `trace`: Polynomial precision for the angular inverse trace at calibrated sample sizes
-/

/-! ## `isotropy` -/

section

/-! # Exact second moments of unit-direction measurements

Radial independence and the Gaussian quadratic moment give the fourth-order
spherical tensor with denominator `d(d+2)`.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open GaussianQuadratic ProjectedIdentityRotation CompressedLiftGram

private theorem standard_quadratic_mean {d : ℕ} (T : Mat d) :
    (∫ z, z ⬝ᵥ (T *ᵥ z) ∂standardGaussian d) = T.trace := by
  change (∫ z : Fin d → ℝ, ∑ i, z i * (T i ⬝ᵥ z) ∂standardGaussian d) = _
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    have h := integral_coordinate_mul_eval i (linearPolynomial (T i))
    have he : MvPolynomial.pderiv i (linearPolynomial (T i)) = MvPolynomial.C (T i i) := by
      simp [linearPolynomial, MvPolynomial.pderiv_X, Pi.single_apply]
    change (∫ z : Fin d → ℝ, z i*(T i ⬝ᵥ z) ∂standardGaussian d) = T i i
    simpa only [he, eval_linearPolynomial, MvPolynomial.eval_C, integral_const, probReal_univ,
      one_smul] using h
  · intro i _
    have h := integrable_polynomial_eval (MvPolynomial.X i * linearPolynomial (T i))
    exact h.congr (Filter.Eventually.of_forall fun z => by simp [eval_linearPolynomial])

/-- The second moment of any symmetric quadratic form, including its trace component. -/
theorem integral_gaussianPoint_quadratic_sq {d : ℕ} (T : Mat d) (hT : T.IsSymm) :
    (∫ x, (x ⬝ᵥ (T *ᵥ x))^2 ∂gaussianPoint d) = (2*frobInner T T + T.trace^2)/(d : ℝ)^2 := by
  let q := centeredQuadratic T
  have hi : Integrable q (standardGaussian d) := by simpa only [pow_one] using integrable_centeredQuadratic_pow T 1
  have hMean : (∫ z, q z ∂standardGaussian d) = 0 := by
    have hraw : Integrable (fun z => z ⬝ᵥ (T *ᵥ z)) (standardGaussian d) := by
      convert hi.add (integrable_const T.trace) using 1
      funext z
      simp [q,centeredQuadratic]
    rw [show q = fun z => z ⬝ᵥ (T *ᵥ z) - T.trace from rfl, integral_sub hraw (integrable_const _),
      standard_quadratic_mean]
    simp
  have hvar : (∫ z, q z ^ 2 ∂standardGaussian d) = 2*frobInner T T := by
    simpa using centeredQuadratic_moment_recurrence T hT 0 |>.trans (by simp [integral_squareGradient])
  have hs (z : Fin d → ℝ) : (z ⬝ᵥ (T *ᵥ z))^2 = q z ^ 2 + (2*T.trace)*(q z) + T.trace^2 := by
    dsimp [q,centeredQuadratic]; ring
  have hstd : (∫ z, (z ⬝ᵥ (T *ᵥ z))^2 ∂standardGaussian d) = 2*frobInner T T + T.trace^2 := by
    simp_rw [hs]
    have h2 : Integrable (fun z => q z ^ 2) (standardGaussian d) := integrable_centeredQuadratic_pow T 2
    rw [integral_add (f := fun z => q z^2+(2*T.trace)*q z) (g := fun _ => T.trace^2) (h2.fun_add (hi.const_mul _)) (integrable_const _),
      integral_add h2 (hi.const_mul (2*T.trace)), integral_const_mul, hMean, hvar]
    simp
  have hr : ((Real.sqrt (d : ℝ))⁻¹)^2 = (d : ℝ)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
  have he (z : Fin d → ℝ) :
      (((Real.sqrt (d : ℝ))⁻¹ • z) ⬝ᵥ (T *ᵥ ((Real.sqrt (d : ℝ))⁻¹ • z)))^2 =
        ((d : ℝ)⁻¹)^2*(z ⬝ᵥ (T *ᵥ z))^2 := by
    simp only [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [←mul_assoc,←pow_two,hr,mul_pow]
  rw [gaussianPoint_eq_map_smul, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [he]
  rw [integral_const_mul]
  change (d : ℝ)⁻¹^2*(∫ z, (z ⬝ᵥ (T *ᵥ z))^2 ∂standardGaussian d) = _
  rw [hstd, inv_pow, div_eq_mul_inv, mul_comm]

/-- The exact spherical fourth moment for an arbitrary fixed symmetric matrix. -/
theorem integral_unitDir_quadratic_sq {d : ℕ} (hd : 0 < d) (T : Mat d) (hT : T.IsSymm) :
    (∫ g, (unitDir g ⬝ᵥ (T *ᵥ unitDir g))^2 ∂gaussianPoint d) =
      (2*frobInner T T + T.trace^2)/((d : ℝ)*(d+2)) := by
  have hfm : Measurable (fun θ : Fin d → ℝ => (θ ⬝ᵥ (T *ᵥ θ))^2) := by fun_prop
  have hsq : Measurable (fun x : Fin d → ℝ => x ⬝ᵥ x) := (continuous_id.dotProduct continuous_id).measurable
  have hprod := (indepFun_unitDir_sqNorm hd).integral_fun_comp_mul_comp
    measurable_unitDir.aemeasurable hsq.aemeasurable hfm.aestronglyMeasurable
    (measurable_id.pow_const 2).aestronglyMeasurable
  have hV (g : Fin d → ℝ) : (unitDir g ⬝ᵥ (T *ᵥ unitDir g))^2*(g ⬝ᵥ g)^2 =
      (g ⬝ᵥ (T *ᵥ g))^2 := by rw [quadratic_eq_sqNorm_mul_unitDir T g]; ring
  change (∫ g, (unitDir g ⬝ᵥ (T *ᵥ unitDir g))^2*(g ⬝ᵥ g)^2 ∂gaussianPoint d) = _ at hprod
  simp_rw [hV] at hprod
  have hrad := integral_gaussianPoint_quadratic_sq (1 : Mat d) isSymm_one
  simp only [Matrix.one_mulVec, frobInner_one_one, Matrix.trace_one, Fintype.card_fin] at hrad
  simp only [id_eq] at hprod
  rw [integral_gaussianPoint_quadratic_sq T hT, hrad] at hprod
  have hdp : 0 < (d : ℝ) := by exact_mod_cast hd
  field_simp at hprod ⊢
  nlinarith only [hprod]

private noncomputable def dirQuad {d : ℕ} (T : Mat d) (g : Fin d → ℝ) :=
  unitDir g ⬝ᵥ (T *ᵥ unitDir g)

private theorem integrable_dirQuad_sq {d : ℕ} (hd : 0 < d) (T : Mat d) (hT : T.IsSymm) :
    Integrable (fun g => dirQuad T g ^ 2) (gaussianPoint d) := by
  by_cases h : T = 0
  · simp [h, dirQuad]
  by_contra hn
  have hz := integral_undef hn
  change (∫ g, (unitDir g ⬝ᵥ (T *ᵥ unitDir g))^2 ∂gaussianPoint d) = 0 at hz
  rw [integral_unitDir_quadratic_sq hd T hT] at hz
  have hp : 0 < frobInner T T := lt_of_le_of_ne (frobInner_self_nonneg T)
    (Ne.symm (fun e => h (frobInner_self_eq_zero_iff.mp e)))
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  exact (ne_of_gt (by positivity)) hz

private theorem integrable_dirQuad_mul {d : ℕ} (hd : 0 < d) (A B : Mat d)
    (ha : A.IsSymm) (hb : B.IsSymm) :
    Integrable (fun g => dirQuad A g * dirQuad B g) (gaussianPoint d) := by
  have hm (T : Mat d) : Measurable (fun g => dirQuad T g) :=
    (show Measurable fun x : Fin d → ℝ => x ⬝ᵥ (T *ᵥ x) by fun_prop).comp measurable_unitDir
  apply ((integrable_dirQuad_sq hd A ha).add (integrable_dirQuad_sq hd B hb)).mono'
    ((hm A).mul (hm B)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro g
  change ‖dirQuad A g * dirQuad B g‖ ≤ (dirQuad A g)^2+(dirQuad B g)^2
  rw [Real.norm_eq_abs,abs_mul]
  nlinarith only [sq_nonneg (|dirQuad A g|-|dirQuad B g|), mul_nonneg (abs_nonneg (dirQuad A g)) (abs_nonneg (dirQuad B g)), sq_abs (dirQuad A g), sq_abs (dirQuad B g)]

/-- The polarized spherical fourth moment includes all trace components. -/
theorem integral_unitDir_quadratic_mul {d : ℕ} (hd : 0 < d) (A B : Mat d)
    (ha : A.IsSymm) (hb : B.IsSymm) :
    (∫ g, (unitDir g ⬝ᵥ (A *ᵥ unitDir g))*(unitDir g ⬝ᵥ (B *ᵥ unitDir g)) ∂gaussianPoint d) =
      (2*frobInner A B + A.trace*B.trace)/((d : ℝ)*(d+2)) := by
  have hadd := integral_unitDir_quadratic_sq hd (A+B) (ha.add hb)
  have e (g : Fin d → ℝ) :
      (unitDir g ⬝ᵥ ((A+B) *ᵥ unitDir g))^2 = (dirQuad A g)^2 + (dirQuad B g)^2 +
      2*(dirQuad A g*dirQuad B g) := by
    simp only [Matrix.add_mulVec,dotProduct_add,dirQuad]
    ring
  let D := (d : ℝ)*(d+2)
  have hdp : 0 < (d : ℝ) := by exact_mod_cast hd
  have hD : 0 < D := by dsimp [D]; positivity
  simp_rw [e] at hadd
  have h1 := integrable_dirQuad_sq hd A ha
  have h2 := integrable_dirQuad_sq hd B hb
  have h3 := integrable_dirQuad_mul hd A B ha hb
  rw [integral_add (f := fun g => (dirQuad A g)^2+(dirQuad B g)^2)
      (g := fun g => 2*(dirQuad A g*dirQuad B g)) (h1.fun_add h2) (h3.const_mul 2),
    integral_add h1 h2, integral_const_mul] at hadd
  dsimp only [dirQuad] at hadd
  rw [integral_unitDir_quadratic_sq hd A ha, integral_unitDir_quadratic_sq hd B hb,
    frobInner_add_right, frobInner_add_left, frobInner_add_left, frobInner_comm B A, Matrix.trace_add] at hadd
  field_simp at hadd ⊢
  linarith only [hadd]

private theorem projection_energy_sum {d n : ℕ} (v : Fin n → Fin d → ℝ) (X : Mat d) :
    frobInner X (projS v X) = ∑ i, ∑ j, (gramMatrix v)⁻¹ i j *
      (constraintMap v X i * constraintMap v X j) := by
  rw [projS_apply, frobInner_liftMap_right]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem unitDir_ae_norm_one {d : ℕ} (hd : 0 < d) :
    ∀ᵐ g ∂gaussianPoint d, unitDir g ⬝ᵥ unitDir g = 1 := by
  have : NullSingletonClass (gaussianReal 0 ((d : NNReal)⁻¹)) :=
    nullSingletonClass_gaussianReal (inv_ne_zero (by exact_mod_cast hd.ne'))
  have : NullSingletonClass (gaussianPoint d) := by
    unfold gaussianPoint
    exact Measure.pi_nullSingletonClass ⟨0,hd⟩
  have hae : ∀ᵐ x ∂gaussianPoint d, x ≠ (0 : Fin d → ℝ) := by
    rw [ae_iff]
    simpa only [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using (measure_singleton (μ:=gaussianPoint d) 0)
  exact hae.mono (fun _ h => unitDir_dot_self_of_ne_zero h)

/-- For any fixed independent measurement span, the expected squared projection
distance of a fresh spherical rank-one feature is exact. -/
theorem integral_projPerp_unitDir_energy {d n : ℕ} (hd : 0 < d) (v : Fin n → Fin d → ℝ)
    (hv : IsUnit (gramMatrix v).det) :
    (∫ x : Fin d → ℝ, let Y := projPerp v (vecMulVec (unitDir x) (unitDir x))
      frobInner Y Y ∂gaussianPoint d) =
      1 - (2*(n : ℝ) + frobInner 1 (projS v 1)) / ((d : ℝ)*(d+2)) := by
  let T (i : Fin n) := vecMulVec (v i) (v i)
  let X (x : Fin d → ℝ) := vecMulVec (unitDir x) (unitDir x)
  let M := (gramMatrix v)⁻¹
  let D := (d : ℝ)*(d+2)
  have hT (i) : (T i).IsSymm := by
    ext a b
    change v i b * v i a = v i a * v i b
    ring
  have hq (x : Fin d → ℝ) (i : Fin n) :
      constraintMap v (X x) i = dirQuad (T i) x := by
    rw [constraintMap_apply, ← frobInner_vecMulVec_same_eq_quadratic, frobInner_comm]
    exact frobInner_vecMulVec_same_eq_quadratic _ _
  have hF (i j : Fin n) : frobInner (T i) (T j) = gramMatrix v j i := by
    rw [show T j = vecMulVec (v j) (v j) from rfl, frobInner_vecMulVec_same_eq_quadratic]
    simp only [T, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
      gramMatrix_apply, dotProduct_comm (v i) (v j), sq]
  have htr (i : Fin n) : (T i).trace = constraintMap v 1 i := by
    simp [T, trace_vecMulVec, constraintMap_apply]
  have hpoint (x : Fin d → ℝ) :
      frobInner (X x) (projS v (X x)) = ∑ i, ∑ j, M i j *
        (dirQuad (T i) x * dirQuad (T j) x) := by
    simp only [projection_energy_sum,hq,M]
  have hint (i j : Fin n) : Integrable (fun x => M i j*(dirQuad (T i) x * dirQuad (T j) x))
      (gaussianPoint d) := (integrable_dirQuad_mul hd _ _ (hT i) (hT j)).const_mul _
  have hin : Integrable (fun x => frobInner (X x) (projS v (X x))) (gaussianPoint d) := by
    simp_rw [hpoint]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))
  have htrace : (∑ i, ∑ j, M i j*gramMatrix v j i) = (n : ℝ) := by
    change (M * gramMatrix v).trace = _
    rw [nonsing_inv_mul _ hv, Matrix.trace_one, Fintype.card_fin]
  have hProj : (∫ x, frobInner (X x) (projS v (X x)) ∂gaussianPoint d) =
      (2*(n:ℝ) + frobInner 1 (projS v 1))/D := by
    simp_rw [hpoint]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hint _ j), integral_const_mul]
    simp only [dirQuad, integral_unitDir_quadratic_mul hd _ _ (hT _) (hT _),hF,htr]
    rw [← htrace, projection_energy_sum]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    unfold M D
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hae : (fun x => frobInner (projPerp v (X x)) (projPerp v (X x))) =ᵐ[gaussianPoint d]
      fun x => 1 - frobInner (X x) (projS v (X x)) := by
    filter_upwards [unitDir_ae_norm_one hd] with x hx
    have hh := frobInner_pythagoras v hv (X x)
    rw [← frobInner_self_projS v hv] at hh
    have hX : frobInner (X x) (X x) = 1 := by rw [frobInner_vecMulVec_self_same, hx]; norm_num
    linarith
  rw [integral_congr_ae hae, integral_sub (integrable_const _) hin, hProj]
  simp [D]

/-- Two-sided projection-distance estimate, uniform over every full-rank frozen
sample. In particular one can substitute `v = unitRows w`. -/
theorem integral_projPerp_unitDir_energy_bounds {d n : ℕ} (hd : 0 < d) (v : Fin n → Fin d → ℝ)
    (hv : IsUnit (gramMatrix v).det) :
    let E := ∫ x : Fin d → ℝ, let Y := projPerp v (vecMulVec (unitDir x) (unitDir x))
      frobInner Y Y ∂gaussianPoint d
    1-(2*(n : ℝ)+d)/((d : ℝ)*(d+2)) ≤ E ∧ E ≤ 1-2*(n : ℝ)/((d : ℝ)*(d+2)) := by
  dsimp only
  rw [integral_projPerp_unitDir_energy hd v hv, frobInner_self_projS v hv]
  have hp := frobInner_pythagoras v hv (1 : Mat d)
  rw [frobInner_one_one] at hp
  have h1 := frobInner_self_nonneg (projS v 1)
  have h2 := frobInner_self_nonneg (projPerp v 1)
  have h : 0 ≤ (d : ℝ)*(d+2) := by positivity
  exact ⟨sub_le_sub_left (div_le_div_of_nonneg_right (by linarith only [hp,h2]) h) _,
    sub_le_sub_left (div_le_div_of_nonneg_right (by linarith only [h1]) h) _⟩

/-- The expected squared length of the orthogonal projection onto any fixed
subspace of traceless symmetric matrices depends only on its dimension. -/
theorem integral_unitDir_traceless_projection {d : ℕ} (hd : 0 < d)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d × Fin d)))
    (hs : ∀ z ∈ S, ((frobeniusCoordinates d).symm z).IsSymm ∧
      ((frobeniusCoordinates d).symm z).trace = 0) :
    (∫ g, ‖S.orthogonalProjectionOnto (frobeniusCoordinates d (vecMulVec (unitDir g) (unitDir g)))‖^2
      ∂gaussianPoint d) = 2*(Module.finrank ℝ S : ℝ)/((d : ℝ)*(d+2)) := by
  let B := stdOrthonormalBasis ℝ S
  let T (i : Fin (Module.finrank ℝ S)) := (frobeniusCoordinates d).symm (B i).val
  have he (i) : frobeniusCoordinates d (T i) = (B i).val := (frobeniusCoordinates d).apply_symm_apply _
  have hT (i) : (T i).IsSymm ∧ (T i).trace = 0 := hs _ (B i).property
  have hn (i) : frobInner (T i) (T i) = 1 := by
    rw [←frobeniusCoordinates_norm_sq, he]
    change ‖B i‖^2 = 1
    rw [B.orthonormal.norm_eq_one i, one_pow]
  have hsum (g : Fin d → ℝ) : ‖S.orthogonalProjectionOnto (frobeniusCoordinates d
        (vecMulVec (unitDir g) (unitDir g)))‖^2 = ∑ i, dirQuad (T i) g ^ 2 := by
    rw [←B.sum_sq_inner_right]
    apply Finset.sum_congr rfl
    intro i _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, ← he,
      frobeniusCoordinates_inner, frobInner_vecMulVec_same_eq_quadratic]
    rfl
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun i _ => integrable_dirQuad_sq hd _ (hT i).1)]
  simp only [dirQuad, integral_unitDir_quadratic_sq hd _ (hT _).1, (hT _).2, hn]
  simp
  ring

end EllipsoidFitting.Graph.RemainingScaffold

end

/-! ## `distance` -/

section

/-! # The average leave-one-out distance of the Gaussian rank-one features -/

open MeasureTheory Filter Matrix
namespace EllipsoidFitting.Graph.RemainingScaffold

/-- First-moment lower bound when one of the `n+2` rows is left out. -/
noncomputable def angularDistanceLower (d n : ℕ) : ℝ := 1-(2*((n:ℝ)+1)+d)/((d:ℝ)*(d+2))

/-- First-moment upper bound when two rows are left out. -/
noncomputable def angularDistanceUpper (d n : ℕ) : ℝ := 1-2*(n:ℝ)/((d:ℝ)*(d+2))

end EllipsoidFitting.Graph.RemainingScaffold

end

/-! ## `trace` -/

section

/-! # Polynomial precision for the angular inverse trace at calibrated sample sizes -/

open Matrix MeasureTheory Filter Topology
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof Quantitative

private theorem angular_scalars {D N γ t : ℝ} (hd : 8 ≤ D) (_hn : 0 ≤ N)
    (hcal : 2*(N+2)=γ*D^2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (ht : 1/D ≤ t/2) :
    let a := 1-(2*(N+1)+D)/(D*(D+2))
    let u := 1-2*N/(D*(D+2))
    0 ≤ a ∧ a+t/2 ≤ 1-γ+t ∧ 1/(N+2)+u^2-a^2 ≤ 3/D := by
  let a := 1-(2*(N+1)+D)/(D*(D+2))
  let u := 1-2*N/(D*(D+2))
  have hD : 0 < D := by linarith
  have hP : 0 < D*(D+2) := by positivity
  have hm : D ≤ N+2 := by nlinarith only [hcal, mul_le_mul_of_nonneg_right hγ (sq_nonneg D),
    mul_le_mul_of_nonneg_right hd hD.le]
  have ha : 0 ≤ a := by
    dsimp [a]
    rw [sub_nonneg, div_le_one hP]
    nlinarith only [hcal, mul_le_mul_of_nonneg_right hγ1 (sq_nonneg D), hD.le, sq_nonneg D]
  have hau : a ≤ 1 := by dsimp [a]; linarith only [div_nonneg (show 0≤2*(N+1)+D by linarith) hP.le]
  have hu : u ≤ 1 := by dsimp [u]; linarith only [div_nonneg (show 0≤2*N by linarith) hP.le]
  have hdiff : u-a = 1/D := by dsimp [u,a]; field_simp; ring
  have hnear : a - (1-γ) ≤ 1/D := by
    dsimp [a]
    rw [show 1-(2*(N+1)+D)/(D*(D+2))-(1-γ)=γ-(2*(N+1)+D)/(D*(D+2)) by ring,
      sub_le_iff_le_add]
    field_simp
    nlinarith only [hcal, mul_le_mul_of_nonneg_right hγ1 hD.le, hD.le]
  refine ⟨ha, by linarith only [hnear,ht], ?_⟩
  change 1/(N+2)+u^2-a^2 ≤ _
  have hsq : u^2-a^2 ≤ 2/D := by
    rw [show u^2-a^2=(u-a)*(u+a) by ring, hdiff]
    calc _ ≤ (1/D)*2 := mul_le_mul_of_nonneg_left (by linarith only [hu,hau]) (by positivity)
         _ = _ := by ring
  linarith only [one_div_le_one_div_of_le hD hm, hsq, show 1/D+2/D=3/D by ring]

private theorem angular_sample_room {d m : ℕ} {γ : ℝ} (hd : 8 ≤ d)
    (hcal : γ = aspect d m) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) :
    2 ≤ m ∧ m ≤ d*(d+1)/2 ∧ 2*(m:ℝ)=γ*(d:ℝ)^2 := by
  have hdR : (8:ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < (d:ℝ) := by linarith
  have h := (eq_div_iff (sq_pos_of_pos hpos).ne').mp hcal
  have hl := mul_le_mul_of_nonneg_right hγ (sq_nonneg (d:ℝ))
  have hu := mul_le_mul_of_nonneg_right hγ1 (sq_nonneg (d:ℝ))
  refine ⟨?_, ?_, h.symm⟩
  · have hh : (2:ℝ) ≤ m := by nlinarith only [h, hl, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hdR 2]
    exact_mod_cast hh
  · apply Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
    exact_mod_cast (show (m:ℝ)*2 ≤ (d:ℝ)*((d:ℝ)+1) by nlinarith only [h,hu,hpos.le,sq_nonneg (d:ℝ)])

private theorem angular_tail_asymptotics :
    (∀ᶠ d : ℕ in atTop, 1/(d:ℝ) ≤ ((d:ℝ)^(-(1/16:ℝ)))/2) ∧
    Tendsto (fun d : ℕ => ENNReal.ofReal ((3/(d:ℝ))/(((d:ℝ)^(-(1/16:ℝ)))/2)^2))
      atTop (𝓝 0) := by
  have hsmall := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<15/16)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/8)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 12
  constructor
  · filter_upwards [hsmall.eventually_le_const (by norm_num : (0:ℝ)<1/2),
      eventually_gt_atTop (0:ℕ)] with d he hd
    have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
    have h := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hdR.le (-(1/16:ℝ)))
    change (d:ℝ)^(-(15/16:ℝ))*(d:ℝ)^(-(1/16:ℝ)) ≤ _ at h
    rw [← Real.rpow_add hdR, show -(15/16:ℝ)+-(1/16:ℝ)= -1 by norm_num, Real.rpow_neg_one] at h
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using h
  · rw [← ENNReal.ofReal_zero]
    apply ((ENNReal.tendsto_ofReal (by simpa only [mul_zero] using hlim))).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    congr 1
    have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
    have he : ((d:ℝ)^(-(1/16:ℝ)))^2 = (d:ℝ)^(-(1/8:ℝ)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hdR.le]; norm_num
    have hf : (d:ℝ)^(-(7/8:ℝ))=(d:ℝ)⁻¹/(d:ℝ)^(-(1/8:ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_sub hdR]; norm_num
    change 12*(d:ℝ)^(-(7/8:ℝ)) = _
    rw [div_pow, he, hf]
    ring

/-- Conversion from inverse trace to the radial energy scale. The angular
denominator perturbation costs at most sixteen times its size in energy per dimension. -/
theorem angular_energy_of_inverse_trace {d m : ℕ} (hd : 0 < d) {γ t T : ℝ}
    (hcal : γ = aspect d m) (_hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (ht : 0 ≤ t)
    (hinv : (m:ℝ)/(1-γ+t) ≤ T) :
    (d:ℝ)*(γ/(1-γ)-16*t) ≤ (2/(d:ℝ))*T := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have ha : 0 < 1-γ := by linarith
  have hb : 0 < 1-γ+t := by linarith
  have hprod := mul_le_mul (show 1/4 ≤ 1-γ by linarith) (show 1/4 ≤ 1-γ+t by linarith)
    (by norm_num : (0:ℝ)≤1/4) ha.le
  have hloss : γ/(1-γ)-16*t ≤ γ/(1-γ+t) := by
    apply (le_div_iff₀ hb).mpr
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right
      (show γ ≤ 16*((1-γ)*(1-γ+t)) by linarith only [hprod,hγ1]) ht]
  have h := (eq_div_iff (sq_pos_of_pos hdR).ne').mp hcal
  calc
    _ ≤ (d:ℝ)*(γ/(1-γ+t)) := mul_le_mul_of_nonneg_left hloss hdR.le
    _ = (2/(d:ℝ))*((m:ℝ)/(1-γ+t)) := by field_simp; nlinarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left hinv (by positivity)

end EllipsoidFitting.Graph.RemainingScaffold

end
