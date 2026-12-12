import graph.vertical.row.creation_hilbert_moment
import graph.vertical.triple_creation_occupied
import graph.vertical.graph.chaos_membership

open Polynomial Matrix MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy GaussianCreationMoment GaussianGraphChaos GaussianMehler

variable {d m : ℕ}

noncomputable def normalOccupiedEnergyPolynomial (τ : FramedShape) : SamplePoly d m :=
  ∑ r : Fin m, sourceNormalOccupiedPolynomial τ r ^ 2

theorem degreeFourRows_graphChaosDegree (τ : FramedShape) (hτ : τ.DegreeFourRows) :
    graphChaosDegree τ.toShape = 4 * τ.squares := by
  unfold graphChaosDegree
  change (∑ r : Fin τ.squares, ∑ a : Fin (τ.interior + 2), τ.edge r a) = _
  have hrow (r : Fin τ.squares) : (∑ a : Fin (τ.interior + 2), τ.edge r a) = 4 := hτ r r.isLt
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  omega

/-- The global masked three-fold divergence is the exact original normal
occupied source. No independent source or row-count premise is inserted. -/
theorem rowThirdField_energy_eq_normalOccupied (τ : FramedShape) (hτ : τ.DegreeFourRows) :
    divergenceEnergyPolynomial d
      (rowThirdField (fun ij : Fin d × Fin d => τ.toShape.matrixPolynomial d m ij.1 ij.2)) =
      (16 : ℝ) • normalOccupiedEnergyPolynomial (d := d) (m := m) τ := by
  have he (r : Fin m) (u : PUnit.{1}) :
      divergencePolynomial d
        (rowThirdField (fun ij : Fin d × Fin d => τ.toShape.matrixPolynomial d m ij.1 ij.2)) (r, u) =
      (4 : ℝ) • sourceNormalOccupiedPolynomial τ r := by
    rw [rowThirdField_divergence]
    exact (normalOccupied_eq_triple_creation_gradient τ hτ r).symm
  simp only [divergenceEnergyPolynomial, Fintype.sum_prod_type,
    Fintype.sum_unique, normalOccupiedEnergyPolynomial, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [he]
  norm_num [_root_.smul_pow]

/-- Every even moment of the occupied normal sample vector has the full
original-source Hilbert moment, with only a polynomial degree cost and
an explicit d^-2 in the squared-energy radius. There is no factor m. -/
theorem normalOccupied_energy_moment_le (τ : FramedShape) (hτ : τ.DegreeFourRows)
    (hd : 0 < d) (q : ℕ) :
    expectation d m (normalOccupiedEnergyPolynomial τ ^ q) ≤
      (128 * (q : ℝ) ^ 3 * (4 * (τ.squares : ℝ) + 3) ^ 4 / (d : ℝ) ^ 2) ^ q *
        expectation d m ((∑ i : Fin d, ∑ j : Fin d, (τ.toShape.matrixPolynomial d m i j) ^ 2) ^ q) := by
  let K : Fin d × Fin d → SamplePoly d m := fun ij => τ.toShape.matrixPolynomial d m ij.1 ij.2
  have hK (ij : Fin d × Fin d) : K ij ∈ chaosSubmodule d (4 * τ.squares) := by
    simpa only [degreeFourRows_graphChaosDegree τ hτ] using
      matrixPolynomial_mem_chaosSubmodule τ.toShape d m ij.1 ij.2
  have hh := rowTripleCreation_gradient_moment_le hd (4 * τ.squares) K hK q
  rw [show divergenceEnergyPolynomial d (rowThirdField K) =
      (16 : ℝ) • normalOccupiedEnergyPolynomial (d := d) (m := m) τ from
      rowThirdField_energy_eq_normalOccupied τ hτ, _root_.smul_pow, map_smul] at hh
  simp only [smul_eq_mul] at hh
  have hcoef : 2048 * (q : ℝ) ^ 3 * (4 * (τ.squares : ℝ) + 3) ^ 4 / (d : ℝ) ^ 2 =
      16 * (128 * (q : ℝ) ^ 3 * (4 * (τ.squares : ℝ) + 3) ^ 4 / (d : ℝ) ^ 2) := by ring
  simp only [Nat.cast_mul, Nat.cast_ofNat, hilbertEnergyPolynomial,
    Fintype.sum_prod_type, K] at hh
  rw [hcoef, mul_pow, mul_assoc] at hh
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 16 ^ q)).mp hh

/-- Literal normalized Gaussian sample form, retaining the original graph
matrix and occupied normal sample vector. -/
theorem integral_normalOccupied_energy_pow_le (τ : FramedShape) (hτ : τ.DegreeFourRows)
    (hd : 0 < d) (q : ℕ) :
    (∫ v : Fin m → Fin d → ℝ,
      (normalOccupiedSampleWeight τ v ⬝ᵥ normalOccupiedSampleWeight τ v) ^ q ∂gaussianSample d m) ≤
      (128 * (q : ℝ) ^ 3 * (4 * (τ.squares : ℝ) + 3) ^ 4 / (d : ℝ) ^ 2) ^ q *
        ∫ v : Fin m → Fin d → ℝ,
          frobInner (τ.toShape.matrix v) (τ.toShape.matrix v) ^ q ∂gaussianSample d m := by
  simpa only [expectation, LinearMap.coe_mk, AddHom.coe_mk, map_pow, map_sum, map_mul,
    normalOccupiedEnergyPolynomial, normalOccupiedSampleWeight, dotProduct,
    frobInner_eq_sum, BipartiteShape.matrixPolynomial_eval, pow_two] using
    normalOccupied_energy_moment_le (m := m) τ hτ hd q

theorem integrable_normalOccupied_energy_pow (τ : FramedShape) (q : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ =>
      (normalOccupiedSampleWeight τ v ⬝ᵥ normalOccupiedSampleWeight τ v) ^ q) (gaussianSample d m) := by
  apply IsPolyFn.integrable
  refine ⟨normalOccupiedEnergyPolynomial (d := d) (m := m) τ ^ q, fun v => ?_⟩
  simp only [normalOccupiedEnergyPolynomial, map_pow, map_sum, map_mul,
    normalOccupiedSampleWeight, dotProduct, pow_two]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP
