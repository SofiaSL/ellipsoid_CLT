import Mathlib.Analysis.CStarAlgebra.Matrix
import linalg.psd
import definitions

/-!
# Duality

This module collects the following parts, each in its own section:

- `real_matrix_operator_norm`: Real rectangular matrix identities for the Euclidean operator norm.
- `duality`: Weak duality, the refutation objective, and the witness closed forms
-/

/-! ## `real_matrix_operator_norm` -/

section

/-! Real rectangular matrix identities for the Euclidean operator norm. -/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace EllipsoidFitting

/-- Transposition preserves the Euclidean operator norm of a real matrix. -/
theorem realMatrix_l2_opNorm_transpose {u v : ℕ} (A : Matrix (Fin u) (Fin v) ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose A

/-- A real rectangular Gram matrix has squared Euclidean operator norm. -/
theorem realMatrix_l2_opNorm_transpose_mul_self {u v : ℕ} (A : Matrix (Fin u) (Fin v) ℝ) :
    ‖Aᵀ * A‖ = ‖A‖ ^ 2 := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, pow_two] using
    Matrix.l2_opNorm_conjTranspose_mul_self A

end EllipsoidFitting

end

/-! ## `duality` -/

section

/-!
# Weak duality, the refutation objective, and the witness closed forms

Certificates of infeasibility for the ellipsoid fitting SDP (refutation_overview.tex 21–42,
116–120; def:refutation-sdp, def:target-refutation-witness).

* `not_hasEllipsoidFit_of_certificate`: if `𝓛* y ⪰ 0` and `∑ yᵢ < 0`, no ellipsoid fits.
* `not_hasEllipsoidFit_of_dual`: the paper's form, `Λ ∈ 𝒮`, `Λ ⪰ 0`, `𝓛 X₀ = 𝟙`, `⟨Λ, X₀⟩ < 0`.
* `sixTerm`: the exact expansion of `⟨Π I + c 𝓡 + Z, I − 𝓡⟩`.
* `not_hasEllipsoidFit_of_target`: the non-asymptotic content of def:target-refutation-witness.

Closed forms for the primal and dual witnesses `primalWitness`, `dualWitness` of `linalg/defs.lean`
(prop:concrete-iteration-invariant, prop:concrete-dual-iteration-invariant):

* `primalWitness_eq`: `Λ = I − 𝓡 + (C (1 − γ))⁻¹ Π^⊥ A`, hence `𝓛 Λ = 𝟙` exactly
  (`constraintMap_primalWitness`). This is the corrected form of the paper's concrete invariant
  (prop:concrete-iteration-invariant), which omits the initialization error.
* `dualWitness_eq_dualZ`: `Λ_R = Π I + c 𝓡 + Z` with `Z = dualZ v γ C A ∈ 𝒮` (`dualZ_mem`).

Neither closed form needs invertibility of `M`, and neither depends on the polynomial `p` or
on the matrix it is applied to. The PSD conclusions are drawn for the size-cutoff witnesses in
`graph/size_witness.lean`.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Polynomial
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ} (v : Fin m → Fin d → ℝ)

/-- If `Λ` is a fitting ellipsoid then `𝓛 Λ = 𝟙`. -/
theorem constraintMap_eq_one_of_isFittingEllipsoid {Λ : Mat d} (h : IsFittingEllipsoid Λ v) :
    constraintMap v Λ = 1 := by
  funext i
  rw [constraintMap_apply, h.2 i, Pi.one_apply]

/-- If `𝓛 X = 𝟙` then `⟨𝓛* y, X⟩ = ∑ yᵢ`. -/
theorem frobInner_liftMap_of_constraint {X : Mat d} (hX : constraintMap v X = 1)
    (y : Fin m → ℝ) : frobInner (liftMap v y) X = ∑ i, y i := by
  rw [frobInner_liftMap_left, hX, dotProduct_one]

/-- The `y`-form certificate (no `M`, no `𝓡` needed): if `∑ yᵢ vᵢ vᵢᵀ ⪰ 0` and
`∑ yᵢ < 0`, then no centered ellipsoid passes through the `vᵢ`.

Paper: Prop def:refutation-sdp (refutation:21); weak-duality proposition (refutation:31). -/
theorem not_hasEllipsoidFit_of_certificate (y : Fin m → ℝ)
    (hY : (liftMap v y).PosSemidef) (hy : ∑ i, y i < 0) : ¬ HasEllipsoidFit v := by
  rintro ⟨Λ, hΛ⟩
  have h1 := frobInner_liftMap_of_constraint v (constraintMap_eq_one_of_isFittingEllipsoid v hΛ) y
  have h2 := frobInner_nonneg_of_posSemidef hY hΛ.1
  linarith

/-- Weak duality, paper form (def:refutation-sdp, refutation_overview.tex 21–42).

Paper: Prop def:refutation-sdp (refutation:21); weak-duality proposition (refutation:31). -/
theorem not_hasEllipsoidFit_of_dual (Λ X₀ : Mat d) (hS : Λ ∈ rankOneSpan v)
    (hΛ : Λ.PosSemidef) (hX₀ : constraintMap v X₀ = 1) (hneg : frobInner Λ X₀ < 0) :
    ¬ HasEllipsoidFit v := by
  obtain ⟨y, rfl⟩ := (mem_rankOneSpan_iff v).1 hS
  refine not_hasEllipsoidFit_of_certificate v y hΛ ?_
  rwa [← frobInner_liftMap_of_constraint v hX₀ y]

/-- `⟨Π I, 𝓡⟩ = Tr 𝓡`.

Paper: Def target-refutation-witness and its proposition (refutation:45, 88). -/
theorem frobInner_projS_one_calR (hM : IsUnit (gramMatrix v).det) :
    frobInner (projS v 1) (calR v) = (calR v).trace := by
  rw [frobInner_projS_comm v hM, projS_of_mem v hM (calR_mem v), frobInner_one_left]

/-- **Six-term identity** (refutation_overview.tex 116–120):
`⟨Π I + c 𝓡 + Z, I − 𝓡⟩ = d − ‖Π^⊥ I‖² + (c − 1) Tr 𝓡 + Tr Z − c ‖𝓡‖² − ⟨Z, 𝓡⟩`.
Here `Z` is arbitrary.

Paper: Def target-refutation-witness and its proposition (refutation:45, 88). -/
theorem sixTerm (hM : IsUnit (gramMatrix v).det) (c : ℝ) (Z : Mat d) :
    frobInner (projS v 1 + c • calR v + Z) (1 - calR v)
      = d - frobInner (projPerp v 1) (projPerp v 1) + (c - 1) * (calR v).trace + Z.trace
        - c * frobInner (calR v) (calR v) - frobInner Z (calR v) := by
  rw [frobInner_sub_right, frobInner_add_left, frobInner_add_left, frobInner_add_left,
    frobInner_add_left, frobInner_smul_left, frobInner_smul_left, frobInner_projS_one_one v hM,
    frobInner_projS_one_calR v hM, frobInner_one_right, frobInner_one_right]
  ring

/-- Upper bound for the objective (dropping `−‖Π^⊥ I‖² ≤ 0`).

Paper: Def target-refutation-witness and its proposition (refutation:45, 88). -/
theorem objective_le (hM : IsUnit (gramMatrix v).det) (c : ℝ) (Z : Mat d) :
    frobInner (projS v 1 + c • calR v + Z) (1 - calR v)
      ≤ d + |c - 1| * |(calR v).trace| + |Z.trace| + |frobInner Z (calR v)|
        - c * frobInner (calR v) (calR v) := by
  rw [sixTerm v hM c Z]
  have h1 := frobInner_self_nonneg (projPerp v 1)
  have h2 : (c - 1) * (calR v).trace ≤ |c - 1| * |(calR v).trace| := by
    rw [← abs_mul]; exact le_abs_self _
  have h3 := le_abs_self Z.trace
  have h4 := neg_abs_le (frobInner Z (calR v))
  linarith

/-- **Target witness ⇒ infeasible** (def:target-refutation-witness, non-asymptotic form).

Paper: Def target-refutation-witness and its proposition (refutation:45, 88). -/
theorem not_hasEllipsoidFit_of_target (hM : IsUnit (gramMatrix v).det) (c : ℝ) (Z : Mat d)
    (hZ : Z ∈ rankOneSpan v) (hpsd : (projS v 1 + c • calR v + Z).PosSemidef)
    (hobj : (d : ℝ) + |c - 1| * |(calR v).trace| + |Z.trace| + |frobInner Z (calR v)|
      < c * frobInner (calR v) (calR v)) :
    ¬ HasEllipsoidFit v := by
  refine not_hasEllipsoidFit_of_dual v _ (1 - calR v) ?_ hpsd (constraintMap_one_sub_calR v hM) ?_
  · exact Submodule.add_mem _ (Submodule.add_mem _ (projS_mem v 1)
      (Submodule.smul_mem _ c (calR_mem v))) hZ
  · have := objective_le v hM c Z
    linarith

/-! ### The primal witness -/

/-- Closed form of the primal witness (no invertibility of `M` needed).

Paper: prop:invariant-primal (overview:885); prop:invariant-dual (refutation:261), at height zero. -/
theorem primalWitness_eq {γ C : ℝ} (hγ : γ ≠ 1) (hC : C ≠ 0) (p : ℝ[X]) (Q A : Mat d) :
    primalWitness v γ C p Q A = 1 - calR v + (C * (1 - γ))⁻¹ • projPerp v A := by
  have hinner : aeval Q p - horizonErr C p Q A - (Q + C • calR v) + corrPrimal v γ A
      = C • (1 - calR v) + (corrPrimal v γ A + A) := by
    unfold horizonErr
    rw [smul_sub]
    abel
  rw [primalWitness, hinner, smul_add, smul_smul, inv_mul_cancel₀ hC, one_smul,
    corrPrimal_add_self v hγ, smul_smul, mul_inv]

/-- The primal witness satisfies the constraints exactly: `𝓛 Λ = 𝟙`.

Paper: prop:invariant-primal (overview:885); prop:invariant-dual (refutation:261), at height zero. -/
theorem constraintMap_primalWitness (hM : IsUnit (gramMatrix v).det) {γ C : ℝ} (hγ : γ ≠ 1)
    (hC : C ≠ 0) (p : ℝ[X]) (Q A : Mat d) :
    constraintMap v (primalWitness v γ C p Q A) = 1 := by
  rw [primalWitness_eq v hγ hC, map_add, constraintMap_one_sub_calR v hM, map_smul,
    constraintMap_projPerp v hM, smul_zero, add_zero]

/-! ### The dual witness -/

/-- Closed form of the dual witness (no invertibility of `M` needed):
`Λ_R = Π I + c 𝓡 + Z` with `Z = dualZ v γ C A = (γ C)⁻¹ Π A`.

Paper: prop:invariant-primal (overview:885); prop:invariant-dual (refutation:261), at height zero. -/
theorem dualWitness_eq_dualZ {γ C : ℝ} (hγ : γ ≠ 0) (hC : C ≠ 0) (c : ℝ)
    (p : ℝ[X]) (W A : Mat d) :
    dualWitness v γ C c p W A = projS v 1 + c • calR v + dualZ v γ C A := by
  have hinner : aeval W p - horizonErr C p W A - (W - (C * c) • calR v) + corrDual v γ A
      = C • (1 + c • calR v) + (corrDual v γ A + A) := by
    unfold horizonErr
    rw [smul_add, smul_smul]
    abel
  rw [dualZ, dualWitness, hinner, smul_add, smul_smul, inv_mul_cancel₀ hC, one_smul,
    corrDual_add_self v hγ, smul_smul, projPerp_apply, mul_comm γ C, mul_inv]
  abel

/-- `Z = dualZ v γ C A ∈ 𝒮`.

Paper: prop:invariant-primal (overview:885); prop:invariant-dual (refutation:261), at height zero. -/
theorem dualZ_mem (γ C : ℝ) (A : Mat d) : dualZ v γ C A ∈ rankOneSpan v :=
  Submodule.smul_mem _ _ (projS_mem v A)

end EllipsoidFitting

end
