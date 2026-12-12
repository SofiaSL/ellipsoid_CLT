import proof.ridge.gaussian
import graph.seed.leaf_bridge
import graph.vertical.gaussian.pair_collision_probability
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.PhysicalReceiverMoments

noncomputable def physicalCoefficient {d : ℕ} (Q : Mat d →ₗ[ℝ] Mat d)
    (z : Fin d → ℝ) (i : Fin d) : Mat d :=
  fun a b => (Q (Matrix.single a b 1) *ᵥ z) i

theorem physicalCoefficient_represents {d : ℕ} (Q : Mat d →ₗ[ℝ] Mat d)
    (z : Fin d → ℝ) (i : Fin d) (A : Mat d) :
    (Q A *ᵥ z) i = frobInner A (physicalCoefficient Q z i) := by
  have he : A = ∑ a, ∑ b, A a b • Matrix.single a b (1 : ℝ) := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single A
  conv_lhs => rw [he]
  simp only [map_sum, map_smul, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, frobInner_eq_sum, physicalCoefficient]

theorem physicalCoefficient_energy_le {d : ℕ} (Q : Mat d →ₗ[ℝ] Mat d)
    (hQ : ∀ A, frobInner (Q A) (Q A) ≤ frobInner A A)
    (z : Fin d → ℝ) (i : Fin d) :
    frobInner (physicalCoefficient Q z i) (physicalCoefficient Q z i) ≤ z ⬝ᵥ z := by
  let B := physicalCoefficient Q z i
  have hz : 0 ≤ z ⬝ᵥ z := by simpa using dotProduct_star_self_nonneg z
  have hr : ∑ j, (Q B i j)^2 ≤ frobInner (Q B) (Q B) := by
    rw [frobInner_eq_sum]
    simp only [←pow_two]
    exact Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg _))
      (Finset.mem_univ i)
  have hc : ((Q B *ᵥ z) i)^2 ≤ (∑ j, (Q B i j)^2) * (z ⬝ᵥ z) := by
    simpa only [Matrix.mulVec, dotProduct, pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (Q B i) z
  rw [physicalCoefficient_represents] at hc
  have hh := hc.trans (mul_le_mul_of_nonneg_right (hr.trans (hQ B)) hz)
  change frobInner B B ≤ z ⬝ᵥ z
  change (frobInner B B)^2 ≤ frobInner B B * (z ⬝ᵥ z) at hh
  nlinarith [frobInner_self_nonneg B]

noncomputable def offdiagSymmetrize {d : ℕ} (B : Mat d) : Mat d :=
  fun a b => if a = b then 0 else (B a b + B b a) / 2

theorem offdiagSymmetrize_isSymm {d : ℕ} (B : Mat d) :
    (offdiagSymmetrize B).IsSymm := by
  apply Matrix.IsSymm.ext
  intro a b
  unfold offdiagSymmetrize
  split_ifs <;> simp_all [add_comm]

theorem offdiagSymmetrize_trace {d : ℕ} (B : Mat d) :
    (offdiagSymmetrize B).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, offdiagSymmetrize, ite_true, Finset.sum_const_zero]

theorem offdiagSymmetrize_energy_le {d : ℕ} (B : Mat d) :
    frobInner (offdiagSymmetrize B) (offdiagSymmetrize B) ≤ frobInner B B := by
  have hp (a b : Fin d) : (offdiagSymmetrize B a b)^2 ≤ ((B a b)^2 + (B b a)^2)/2 := by
    unfold offdiagSymmetrize
    split_ifs <;> nlinarith [sq_nonneg (B a b - B b a), sq_nonneg (B a b), sq_nonneg (B b a)]
  simp only [frobInner_eq_sum, ←pow_two]
  calc
    _ ≤ ∑ a, ∑ b, ((B a b)^2 + (B b a)^2)/2 :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hp a b))
    _ = _ := by
      simp only [←Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun a b => (B b a)^2)]
      ring

theorem offdiagSymmetrize_quadratic {d : ℕ} (B : Mat d) (x : Fin d → ℝ) :
    x ⬝ᵥ (offdiagSymmetrize B *ᵥ x) =
      frobInner (SeedAlgebra.seedOffDiag (vecMulVec x x)) B := by
  let T : Mat d := SeedAlgebra.seedOffDiag B
  have he (a b : Fin d) : offdiagSymmetrize B a b = (T a b + T b a)/2 := by
    dsimp [offdiagSymmetrize, T, SeedAlgebra.seedOffDiag]
    split_ifs <;> simp_all
  have hswap : (∑ a, ∑ b, x a * T b a * x b) = ∑ a, ∑ b, x a * T a b * x b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, he]
  simp_rw [show ∀ a b, x a * ((T a b + T b a)/2 * x b) =
    (x a * T a b * x b + x a * T b a * x b)/2 by intros; ring]
  simp only [←Finset.sum_div, Finset.sum_add_distrib]
  rw [hswap]
  have hh : (∑ a, ∑ b, x a * T a b * x b) =
      frobInner (SeedAlgebra.seedOffDiag (vecMulVec x x)) B := by
    simp only [frobInner_eq_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    dsimp [T, SeedAlgebra.seedOffDiag, vecMulVec]
    split_ifs <;> ring
  rw [hh]
  ring

noncomputable def physicalQuadraticCoefficient {d : ℕ} (Q : Mat d →ₗ[ℝ] Mat d)
    (z : Fin d → ℝ) (i : Fin d) : Mat d :=
  offdiagSymmetrize (physicalCoefficient Q z i)

theorem physicalQuadraticCoefficient_represents {d : ℕ} (Q : Mat d →ₗ[ℝ] Mat d)
    (z : Fin d → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    (Q (SeedAlgebra.seedOffDiag (vecMulVec x x)) *ᵥ z) i =
      x ⬝ᵥ (physicalQuadraticCoefficient Q z i *ᵥ x) := by
  rw [physicalCoefficient_represents]
  exact (offdiagSymmetrize_quadratic _ _).symm

theorem physicalQuadraticCoefficient_energy_le {d : ℕ} (Q : Mat d →ₗ[ℝ] Mat d)
    (hQ : ∀ A, frobInner (Q A) (Q A) ≤ frobInner A A)
    (z : Fin d → ℝ) (i : Fin d) :
    frobInner (physicalQuadraticCoefficient Q z i) (physicalQuadraticCoefficient Q z i) ≤ z ⬝ᵥ z :=
  (offdiagSymmetrize_energy_le _).trans (physicalCoefficient_energy_le Q hQ z i)

end EllipsoidFitting.Graph.PhysicalReceiverMoments


open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical NNReal

namespace EllipsoidFitting.Graph.PhysicalReceiverMoments
open GaussianQuadratic GaussianProductQuadratic GaussianLinearHilbertMoment

theorem integral_centeredQuadraticVariance_sq (ν : ℝ≥0) {d : ℕ} (A : Mat d)
    (hA : A.IsSymm) :
    (∫ x, centeredQuadraticVariance ν A x ^ 2 ∂iidGaussian (Fin d) ν) =
      2 * (ν : ℝ)^2 * frobInner A A := by
  have he (x : Fin d → ℝ) : centeredQuadraticVariance ν A (Real.sqrt (ν : ℝ) • x) =
      (ν : ℝ) * centeredQuadratic A x := by
    unfold centeredQuadraticVariance centeredQuadratic
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [←mul_assoc, ←sq, Real.sq_sqrt ν.coe_nonneg]
    ring
  rw [iidGaussian_eq_map_sqrt (Fin d) ν,
    integral_map (by fun_prop) (by unfold centeredQuadraticVariance; fun_prop)]
  simp_rw [he, mul_pow]
  rw [integral_const_mul]
  have hr := centeredQuadratic_moment_recurrence A hA 0
  simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero,
    zero_add, mul_one] at hr
  rw [integral_squareGradient] at hr
  change (ν : ℝ)^2 * (∫ x, centeredQuadratic A x ^ 2 ∂standardGaussian d) = _
  rw [hr]
  ring

theorem integrable_gaussianPoint_traceZero_quadratic_pow {d : ℕ} (A : Mat d)
    (htrace : A.trace = 0) (q : ℕ) :
    Integrable (fun x => (x ⬝ᵥ (A *ᵥ x))^q) (gaussianPoint d) := by
  rw [show gaussianPoint d = iidGaussian (Fin d) (d : ℝ≥0)⁻¹ from rfl]
  have hh := integrable_centeredQuadraticVariance_pow (d : ℝ≥0)⁻¹ A q
  simpa only [centeredQuadraticVariance, htrace, mul_zero, sub_zero] using hh

theorem integral_gaussianPoint_traceZero_quadratic_sq {d : ℕ} (A : Mat d)
    (hA : A.IsSymm) (htrace : A.trace = 0) :
    (∫ x, (x ⬝ᵥ (A *ᵥ x))^2 ∂gaussianPoint d) =
      2 / (d : ℝ)^2 * frobInner A A := by
  rw [show gaussianPoint d = iidGaussian (Fin d) (d : ℝ≥0)⁻¹ from rfl]
  have hh := integral_centeredQuadraticVariance_sq (d : ℝ≥0)⁻¹ A hA
  simpa only [centeredQuadraticVariance, htrace, mul_zero, sub_zero,
    NNReal.coe_inv, NNReal.coe_natCast, inv_pow, div_eq_mul_inv] using hh

theorem integral_gaussianPoint_traceZero_quadratic_fourth_le {d : ℕ} (A : Mat d)
    (hA : A.IsSymm) (htrace : A.trace = 0) :
    (∫ x, (x ⬝ᵥ (A *ᵥ x))^4 ∂gaussianPoint d) ≤
      4096 / (d : ℝ)^4 * (frobInner A A)^2 := by
  rw [show gaussianPoint d = iidGaussian (Fin d) (d : ℝ≥0)⁻¹ from rfl]
  have hh := integral_abs_centeredQuadraticVariance_even_le (d : ℝ≥0)⁻¹ A hA 2
  norm_num only [Nat.reduceMul, Nat.cast_ofNat] at hh
  simp only [show (4 : ℕ) = 2*2 from rfl, pow_abs_two_mul,
    centeredQuadraticVariance, htrace, mul_zero, sub_zero,
    NNReal.coe_inv, NNReal.coe_natCast] at hh
  norm_num only [Nat.reduceMul, show (4 * (2 : ℝ))^4 = 4096 by norm_num] at hh
  simpa only [inv_pow, div_eq_mul_inv] using hh

noncomputable def physicalFeatureEnergy {d : ℕ} (Q : Mat d →ₗ[ℝ] Mat d)
    (z x : Fin d → ℝ) : ℝ :=
  (Q (SeedAlgebra.seedOffDiag (vecMulVec x x)) *ᵥ z) ⬝ᵥ
    (Q (SeedAlgebra.seedOffDiag (vecMulVec x x)) *ᵥ z)

theorem physicalFeatureEnergy_nonneg {d : ℕ} (Q : Mat d →ₗ[ℝ] Mat d)
    (z x : Fin d → ℝ) : 0 ≤ physicalFeatureEnergy Q z x := by
  unfold physicalFeatureEnergy
  simpa using dotProduct_star_self_nonneg (Q (SeedAlgebra.seedOffDiag (vecMulVec x x)) *ᵥ z)

theorem physicalFeatureEnergy_eq_sum {d : ℕ} (Q : Mat d →ₗ[ℝ] Mat d)
    (z x : Fin d → ℝ) :
    physicalFeatureEnergy Q z x = ∑ i, (x ⬝ᵥ (physicalQuadraticCoefficient Q z i *ᵥ x))^2 := by
  unfold physicalFeatureEnergy
  simp only [dotProduct, ←pow_two, physicalQuadraticCoefficient_represents]

theorem physicalFeatureEnergy_continuous {d : ℕ} (Q : Mat d →ₗ[ℝ] Mat d)
    (z : Fin d → ℝ) : Continuous (physicalFeatureEnergy Q z) := by
  have he : physicalFeatureEnergy Q z = fun x =>
      ∑ i, (x ⬝ᵥ (physicalQuadraticCoefficient Q z i *ᵥ x))^2 := by
    funext x
    exact physicalFeatureEnergy_eq_sum Q z x
  rw [he]
  fun_prop

theorem integrable_physicalFeatureEnergy {d : ℕ} (Q : Mat d →ₗ[ℝ] Mat d)
    (z : Fin d → ℝ) : Integrable (physicalFeatureEnergy Q z) (gaussianPoint d) := by
  change Integrable (fun x => physicalFeatureEnergy Q z x) _
  simp_rw [physicalFeatureEnergy_eq_sum]
  exact integrable_finsetSum _ (fun i _ => integrable_gaussianPoint_traceZero_quadratic_pow (physicalQuadraticCoefficient Q z i)
    (offdiagSymmetrize_trace _) 2)

theorem integral_physicalFeatureEnergy_le {d : ℕ} (hd : 0 < d)
    (Q : Mat d →ₗ[ℝ] Mat d)
    (hQ : ∀ A, frobInner (Q A) (Q A) ≤ frobInner A A) (z : Fin d → ℝ) :
    (∫ x, physicalFeatureEnergy Q z x ∂gaussianPoint d) ≤ 2 / (d : ℝ) * (z ⬝ᵥ z) := by
  simp_rw [physicalFeatureEnergy_eq_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_gaussianPoint_traceZero_quadratic_pow (physicalQuadraticCoefficient Q z i)
    (offdiagSymmetrize_trace _) 2)]
  simp_rw [integral_gaussianPoint_traceZero_quadratic_sq (physicalQuadraticCoefficient Q z _)
    (offdiagSymmetrize_isSymm _) (offdiagSymmetrize_trace _)]
  calc
    _ ≤ ∑ _i : Fin d, 2 / (d : ℝ)^2 * (z ⬝ᵥ z) := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (physicalQuadraticCoefficient_energy_le Q hQ z i) (by positivity))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      field_simp

theorem physicalFeatureEnergy_sq_le {d : ℕ} (Q : Mat d →ₗ[ℝ] Mat d)
    (z x : Fin d → ℝ) :
    physicalFeatureEnergy Q z x ^ 2 ≤ (d : ℝ) *
      ∑ i, (x ⬝ᵥ (physicalQuadraticCoefficient Q z i *ᵥ x))^4 := by
  rw [physicalFeatureEnergy_eq_sum]
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun i => (x ⬝ᵥ (physicalQuadraticCoefficient Q z i *ᵥ x))^2) (fun _ => 1)
  simpa only [mul_one, one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ←pow_mul, mul_comm, Nat.reduceMul] using hh

theorem integrable_physicalFeatureEnergy_sq {d : ℕ} (Q : Mat d →ₗ[ℝ] Mat d)
    (z : Fin d → ℝ) : Integrable (fun x => physicalFeatureEnergy Q z x ^ 2) (gaussianPoint d) := by
  have hint := (integrable_finsetSum Finset.univ (fun i _ =>
    integrable_gaussianPoint_traceZero_quadratic_pow (physicalQuadraticCoefficient Q z i)
      (offdiagSymmetrize_trace _) 4)).const_mul (d : ℝ)
  apply hint.mono' (physicalFeatureEnergy_continuous Q z |>.pow 2 |>.aestronglyMeasurable)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact physicalFeatureEnergy_sq_le Q z x

theorem integral_physicalFeatureEnergy_sq_le {d : ℕ} (hd : 0 < d)
    (Q : Mat d →ₗ[ℝ] Mat d)
    (hQ : ∀ A, frobInner (Q A) (Q A) ≤ frobInner A A) (z : Fin d → ℝ) :
    (∫ x, physicalFeatureEnergy Q z x ^ 2 ∂gaussianPoint d) ≤
      4096 / (d : ℝ)^2 * (z ⬝ᵥ z)^2 := by
  have hint := (integrable_finsetSum Finset.univ (fun i _ =>
    integrable_gaussianPoint_traceZero_quadratic_pow (physicalQuadraticCoefficient Q z i)
      (offdiagSymmetrize_trace _) 4)).const_mul (d : ℝ)
  have hh := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    hint (Filter.Eventually.of_forall (physicalFeatureEnergy_sq_le Q z))
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    integrable_gaussianPoint_traceZero_quadratic_pow (physicalQuadraticCoefficient Q z i)
      (offdiagSymmetrize_trace _) 4)] at hh
  have hm (i : Fin d) :
      (∫ x, (x ⬝ᵥ (physicalQuadraticCoefficient Q z i *ᵥ x))^4 ∂gaussianPoint d) ≤
        4096 / (d : ℝ)^4 * (z ⬝ᵥ z)^2 := by
    apply (integral_gaussianPoint_traceZero_quadratic_fourth_le _
      (offdiagSymmetrize_isSymm _) (offdiagSymmetrize_trace _)).trans
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (frobInner_self_nonneg _) (physicalQuadraticCoefficient_energy_le Q hQ z i) 2)
      (by positivity)
  calc
    _ ≤ (d : ℝ) * ∑ _i : Fin d, 4096 / (d : ℝ)^4 * (z ⬝ᵥ z)^2 := hh.trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hm i)) (Nat.cast_nonneg d))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      field_simp

end EllipsoidFitting.Graph.PhysicalReceiverMoments


open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.PhysicalReceiverMoments
open RemainingScaffold.GaussianRidgeMoments

theorem gaussianPoint_square_control_of_fourth {d : ℕ}
    (p : (Fin d → ℝ) → ℝ) (hp : AEStronglyMeasurable p (gaussianPoint d))
    (hp4 : Integrable (fun x => p x ^ 4) (gaussianPoint d))
    {B : ℝ} (hB : 0 ≤ B) (hpm : (∫ x, p x ^ 4 ∂gaussianPoint d) ≤ B^2) :
    Integrable (fun x => p x^2) (gaussianPoint d) ∧
      (∫ x, p x^2 ∂gaussianPoint d) ≤ B := by
  have he : ∀ x, (p x^2)^2 = p x^4 := by intro x; ring
  have hp2 : Integrable (fun x => (p x^2)^2) (gaussianPoint d) := by
    simpa only [he] using hp4
  have hone : Integrable (fun _x : Fin d → ℝ => (1 : ℝ)^2) (gaussianPoint d) :=
    integrable_const _
  have hprod : Integrable (fun x => p x^2 * 1) (gaussianPoint d) :=
    integrable_mul_of_squares _ _ ((hp.pow 2).mul aestronglyMeasurable_const) hp2 hone
  refine ⟨by simpa only [mul_one] using hprod, ?_⟩
  have hh := integral_mul_le_of_square_bounds (fun x => p x^2) (fun _ => (1 : ℝ))
    hp2 hone hprod (a := B^2) (b := 1) (R := B)
    (by simpa only [he] using hpm)
    (by simp) (sq_nonneg B) hB (by simp)
  simpa only [mul_one] using hh

/-- The weight may depend on the same Gaussian row as the feature. -/
theorem physicalFeatureEnergy_weighted_control {d : ℕ} (hd : 0 < d)
    (Q : Mat d →ₗ[ℝ] Mat d)
    (hQ : ∀ A, frobInner (Q A) (Q A) ≤ frobInner A A) (z : Fin d → ℝ)
    (p : (Fin d → ℝ) → ℝ) (hp : AEStronglyMeasurable p (gaussianPoint d))
    (hp4 : Integrable (fun x => p x ^ 4) (gaussianPoint d))
    {B : ℝ} (hB : 0 ≤ B) (hpm : (∫ x, p x ^ 4 ∂gaussianPoint d) ≤ B^2) :
    Integrable (fun x => p x ^ 2 * physicalFeatureEnergy Q z x) (gaussianPoint d) ∧
      (∫ x, p x ^ 2 * physicalFeatureEnergy Q z x ∂gaussianPoint d) ≤
        64 / (d : ℝ) * B * (z ⬝ᵥ z) := by
  have he : ∀ x, (p x^2)^2 = p x^4 := by intro x; ring
  have hp2 : Integrable (fun x => (p x^2)^2) (gaussianPoint d) := by
    simpa only [he] using hp4
  have hE := integrable_physicalFeatureEnergy_sq Q z
  have hprod : Integrable (fun x => p x^2 * physicalFeatureEnergy Q z x) (gaussianPoint d) :=
    integrable_mul_of_squares _ _
      ((hp.pow 2).mul (physicalFeatureEnergy_continuous Q z).aestronglyMeasurable) hp2 hE
  refine ⟨hprod, ?_⟩
  apply integral_mul_le_of_square_bounds (fun x => p x^2) (physicalFeatureEnergy Q z)
    hp2 hE hprod (a := B^2) (b := 4096 / (d : ℝ)^2 * (z ⬝ᵥ z)^2)
  · simpa only [he] using hpm
  · exact integral_physicalFeatureEnergy_sq_le hd Q hQ z
  · positivity
  · have hz : 0 ≤ z ⬝ᵥ z := by simpa using dotProduct_star_self_nonneg z
    positivity
  · have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    apply le_of_eq
    field_simp
    ring

end EllipsoidFitting.Graph.PhysicalReceiverMoments


open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.PhysicalReceiverMoments

noncomputable def matrixEntryCLM {d : ℕ} (a b : Fin d) : Mat d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A a b
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

noncomputable def matrixQuadraticCLM {d : ℕ} (z : Fin d → ℝ) : Mat d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => z ⬝ᵥ (A *ᵥ z)
      map_add' := by intros; simp only [Matrix.add_mulVec, dotProduct_add]
      map_smul' := by intros; simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply] }

theorem integrable_matrix_of_entries {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} (F : Ω → Mat d) (hF : ∀ a b, Integrable (fun x => F x a b) μ) :
    Integrable F μ := by
  have he : F = fun x => ∑ a, ∑ b, F x a b • Matrix.single a b (1 : ℝ) := by
    funext x
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single (F x)
  rw [he]
  exact integrable_finsetSum _ (fun a _ => integrable_finsetSum _
    (fun b _ => (hF a b).smul_const _))

theorem integral_matrix_entry {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {F : Ω → Mat d} (hF : Integrable F μ) (a b : Fin d) :
    (∫ x, F x ∂μ) a b = ∫ x, F x a b ∂μ := by
  exact ((matrixEntryCLM a b).integral_comp_comm hF).symm

theorem integral_matrix_quadratic {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {F : Ω → Mat d} (hF : Integrable F μ) (z : Fin d → ℝ) :
    z ⬝ᵥ ((∫ x, F x ∂μ) *ᵥ z) = ∫ x, z ⬝ᵥ (F x *ᵥ z) ∂μ := by
  exact ((matrixQuadraticCLM z).integral_comp_comm hF).symm

theorem symmetric_entry_polarization {d : ℕ} (A : Mat d) (hA : A.IsSymm) (a b : Fin d) :
    A a b = ((Pi.single a 1 + Pi.single b 1) ⬝ᵥ (A *ᵥ (Pi.single a 1 + Pi.single b 1)) -
      (Pi.single a 1) ⬝ᵥ (A *ᵥ Pi.single a 1) -
      (Pi.single b 1) ⬝ᵥ (A *ᵥ Pi.single b 1)) / 2 := by
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    Matrix.mulVec_single_one, single_dotProduct, Matrix.col_apply, one_mul]
  rw [hA.apply a b]
  ring

theorem integrable_symmetric_matrix_of_quadratic {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} (F : Ω → Mat d) (hs : ∀ x, (F x).IsSymm)
    (hq : ∀ z : Fin d → ℝ, Integrable (fun x => z ⬝ᵥ (F x *ᵥ z)) μ) :
    Integrable F μ := by
  apply integrable_matrix_of_entries F
  intro a b
  have he : (fun x => F x a b) = fun x =>
      ((Pi.single a 1 + Pi.single b 1) ⬝ᵥ (F x *ᵥ (Pi.single a 1 + Pi.single b 1)) -
        (Pi.single a 1) ⬝ᵥ (F x *ᵥ Pi.single a 1) -
        (Pi.single b 1) ⬝ᵥ (F x *ᵥ Pi.single b 1)) / 2 := by
    funext x
    exact symmetric_entry_polarization _ (hs x) a b
  rw [he]
  exact (((hq _).sub (hq _)).sub (hq _)).div_const 2

theorem integral_matrix_isSymm {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {F : Ω → Mat d} (hF : Integrable F μ) (hs : ∀ x, (F x).IsSymm) :
    (∫ x, F x ∂μ).IsSymm := by
  apply Matrix.IsSymm.ext
  intro a b
  rw [integral_matrix_entry hF, integral_matrix_entry hF]
  apply integral_congr_ae
  filter_upwards [] with x
  exact (hs x).apply a b

end EllipsoidFitting.Graph.PhysicalReceiverMoments

