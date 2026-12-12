import Mathlib

/-!
# Operators

This module collects the following parts, each in its own section:

- `defs`: The SDP operators and the objects of the witness constructions
- `operators`: The constraint operators and Frobenius algebra
-/

/-! ## `defs` -/

section

/-!
# The SDP operators and the objects of the witness constructions

For points `v₁, …, vₘ ∈ ℝᵈ`, the ellipsoid fitting problem is the SDP `Λ ⪰ 0`, `𝓛(Λ) = 𝟙`. This
file defines its constraint operators and the matrices from which the fitting and refutation
witnesses are built. The fit predicate and the Gaussian model are defined in
`definitions.lean`.

## Main definitions

* `constraintMap v` (`𝓛`), `liftMap v` (`𝓛*`), `gramMatrix v` (`M = 𝓛𝓛*`), `frobInner`
  (`⟨A, B⟩ = Tr(AᵀB)`), `rankOneSpan v` (`𝒮`).
* Proof objects: `aspect` (`γ`), `dualRatio` (`ρ`), `eta` (`η`), `projS` (`Π`), `projPerp`
  (`Π^⊥`), `calR` (`𝓡`), `corrPrimal`, `corrDual`, `QFBound`, `LoewnerLB`, `horizonErr`,
  `primalWitness`, `dualWitness`, `dualZ`.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ}

/-! ### The constraint operators of the SDP -/

/-- The constraint map `𝓛(X) = (vᵢᵀ X vᵢ)ᵢ`. -/
def constraintMap (v : Fin m → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin m → ℝ) where
  toFun X i := v i ⬝ᵥ (X *ᵥ v i)
  map_add' X Y := by ext i; simp [add_mulVec, dotProduct_add]
  map_smul' c X := by ext i; simp [smul_mulVec, dotProduct_smul]

/-- The lift `𝓛*(w) = ∑ᵢ wᵢ vᵢ vᵢᵀ`, the adjoint of `𝓛` for the Frobenius inner product. -/
def liftMap (v : Fin m → Fin d → ℝ) : (Fin m → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun w := ∑ i, w i • vecMulVec (v i) (v i)
  map_add' w w' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, smul_smul]

/-- The Gram matrix `M = 𝓛 𝓛*`, with entries `Mᵢⱼ = ⟨vᵢ, vⱼ⟩²`. -/
def gramMatrix (v : Fin m → Fin d → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => (v i ⬝ᵥ v j) ^ 2

/-- The Frobenius (trace) inner product `⟨A, B⟩ = Tr(Aᵀ B)`. -/
def frobInner (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ := (Aᵀ * B).trace

/-- The span `𝒮 = span {vᵢ vᵢᵀ}` of the rank-one forms, i.e. the range of `𝓛*`. -/
def rankOneSpan (v : Fin m → Fin d → ℝ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  Submodule.span ℝ (Set.range fun i => vecMulVec (v i) (v i))

/-! ## Objects used in the proof

Everything below is used by the witness constructions (`linalg/duality.lean`,
`graph/size_witness.lean`). Several of these definitions take **junk values** in degenerate
situations, following Mathlib conventions:

* `(gramMatrix v)⁻¹ = 0` when `M = gramMatrix v` is singular (`Matrix.inv` is `Ring.inverse`),
  so then `projS v = 0`, `projPerp v = id` and `calR v = 0`. Every lemma about `Π`, `𝓡` therefore
  carries the hypothesis `hM : IsUnit (gramMatrix v).det`.
* `(1 - γ)⁻¹ = 0` at `γ = 1` and `γ⁻¹ = 0` at `γ = 0`, so `corrPrimal v 1 = 0` and
  `corrDual v 0 = 0`; `dualRatio 0 = 0`.
* `aspect 0 m = 0` (division by zero).
* `cfc f A = 0` when `A` is not symmetric (self-adjoint); this concerns lemmas elsewhere.
-/

open Polynomial

/-- The type `Mat d` of `d × d` real matrices. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- The aspect ratio `γ = 2m / d²` (intro.tex, Notation; `γ = m / N₀` up to lower order in the
paper). The threshold `m = d² / 4` corresponds to `γ = 1/2`.
Junk value: `aspect 0 m = 0`. -/
noncomputable def aspect (d m : ℕ) : ℝ := 2 * (m : ℝ) / (d : ℝ) ^ 2

/-- The dual ratio `ρ = (1 - γ) / γ` (refutation_overview.tex). Junk value: `dualRatio 0 = 0`. -/
noncomputable def dualRatio (γ : ℝ) : ℝ := (1 - γ) / γ

section ops
variable (v : Fin m → Fin d → ℝ)

/-- The deviation `η = 𝓛(I_d) − 𝟙_m`, i.e. `ηᵢ = ‖vᵢ‖² − 1` (overview.tex). -/
def eta : Fin m → ℝ := constraintMap v 1 - 1

/-- The map `Π = 𝓛* M⁻¹ 𝓛`. When `M` is invertible this is the Frobenius-orthogonal projection
onto `𝒮 = rankOneSpan v` (overview.tex).
**Junk value:** when `M` is singular, `M⁻¹ = 0` and `projS v = 0`. -/
noncomputable def projS : Mat d →ₗ[ℝ] Mat d :=
  liftMap v ∘ₗ Matrix.mulVecLin (gramMatrix v)⁻¹ ∘ₗ constraintMap v

/-- The complementary map `Π^⊥ = id − Π` (orthogonal projection onto `𝒮^⊥` when `M` is
invertible). **Junk value:** `projPerp v = id` when `M` is singular. -/
noncomputable def projPerp : Mat d →ₗ[ℝ] Mat d := LinearMap.id - projS v

/-- The identity perturbation `𝓡 = 𝓛* M⁻¹ η`, so that `𝓛(I − 𝓡) = 𝟙` when `M` is invertible
(overview.tex l.556, where `𝓛` should read `𝓛*`). **Junk value:** `calR v = 0` when `M` is
singular. -/
noncomputable def calR : Mat d := liftMap v ((gramMatrix v)⁻¹ *ᵥ eta v)

/-- The primal correction operator `corr(H) = (1 - γ)⁻¹ (γ H − Π H)` (overview.tex l.766; the
signs at overview l.3591 and vertical.tex l.13 are wrong). It satisfies `𝓛(corr H) = −𝓛 H`.
**Junk value:** `corrPrimal v 1 = 0`.

Paper: Correction primitive corr / corr_dual; eq:primal-dual-correction. -/
noncomputable def corrPrimal (γ : ℝ) : Mat d →ₗ[ℝ] Mat d :=
  (1 - γ)⁻¹ • (γ • LinearMap.id - projS v)

/-- The dual correction operator `corr_dual(H) = γ⁻¹ (Π H − γ H)` (refutation_overview.tex
l.193). It satisfies `Π^⊥(corr_dual H) = −Π^⊥ H`. **Junk value:** `corrDual v 0 = 0`.

Paper: Correction primitive corr / corr_dual; eq:primal-dual-correction. -/
noncomputable def corrDual (γ : ℝ) : Mat d →ₗ[ℝ] Mat d :=
  γ⁻¹ • (projS v - γ • LinearMap.id)

end ops

/-- `QFBound E r`: `E` is symmetric and `|xᵀ E x| ≤ r · xᵀ x` for all `x`. For symmetric `E`
and `r ≥ 0` this is equivalent to `‖E‖_op ≤ r`. Note that for `d = 0` it holds for every `r`. -/
def QFBound {d : ℕ} (E : Mat d) (r : ℝ) : Prop :=
  E.IsSymm ∧ ∀ x : Fin d → ℝ, |x ⬝ᵥ (E *ᵥ x)| ≤ r * (x ⬝ᵥ x)

/-- `LoewnerLB A a`: `A` is symmetric and `A ⪰ a · I`, i.e. `a · xᵀx ≤ xᵀ A x` for all `x`. -/
def LoewnerLB {d : ℕ} (A : Mat d) (a : ℝ) : Prop :=
  A.IsSymm ∧ ∀ x : Fin d → ℝ, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)

/-- The horizon error `Hor = p(Q) − C I − Q − A` (HorizonErr, verification-param.tex): the
difference between the truncated polynomial `p` applied to `Q` and its "constant + linear +
Chebyshev part" decomposition. -/
noncomputable def horizonErr {d : ℕ} (C : ℝ) (p : ℝ[X]) (Q A : Mat d) : Mat d :=
  aeval Q p - C • (1 : Mat d) - Q - A

section witnesses
variable (v : Fin m → Fin d → ℝ)

/-- The paper's primal witness (verification-param.tex 140–170) for a matrix `Q` and a
Chebyshev part `A`: `Λ = C⁻¹ (p(Q) − Hor − Init + corr(A))`, with `Hor = horizonErr C p Q A` and
`Init = Q + C 𝓡`; the paper omits `Init`. The construction instantiates `Q` with the retained
graph expansion itself (`graph/size_witness.lean`), so the paper's accumulated update errors do
not occur. This is the fitting witness used by `sharpened_threshold_positive`.
**Junk values:** `C⁻¹ = 0` at `C = 0`; see also `projS`, `corrPrimal`.

Paper: prop:invariant-primal (overview:885); prop:invariant-dual (refutation:261), at height zero. -/
noncomputable def primalWitness (γ C : ℝ) (p : ℝ[X]) (Q A : Mat d) : Mat d :=
  C⁻¹ • (aeval Q p - horizonErr C p Q A - (Q + C • calR v) + corrPrimal v γ A)

/-- The paper's dual (refutation) witness (verification-param.tex 239–340,
defer_constructon.tex 141–170 [commented-out source]):
`Λ_R = C⁻¹ (p(W) − Hor − Init + corr_dual(A)) − Π^⊥ I`, with `Init = W − C c 𝓡`. As for
`primalWitness`, `W` is the retained graph expansion itself. This is the refutation witness used
by `sharpened_threshold_negative`.
**Junk values:** as for `primalWitness`, with `corrDual`.

Paper: prop:invariant-primal (overview:885); prop:invariant-dual (refutation:261), at height zero. -/
noncomputable def dualWitness (γ C c : ℝ) (p : ℝ[X]) (W A : Mat d) : Mat d :=
  C⁻¹ • (aeval W p - horizonErr C p W A - (W - (C * c) • calR v) + corrDual v γ A) - projPerp v 1

/-- The matrix `Z = (γ C)⁻¹ Π A`, so that `Λ_R = Π I + c 𝓡 + Z` (def:target-refutation-witness).
**Junk value:** `0` if `γ = 0` or `C = 0`. -/
noncomputable def dualZ (γ C : ℝ) (A : Mat d) : Mat d := (γ * C)⁻¹ • projS v A

end witnesses

end EllipsoidFitting

end

/-! ## `operators` -/

section

/-!
# The constraint operators and Frobenius algebra

Basic algebra of `frobInner`, of the constraint map `𝓛 = constraintMap v`, its adjoint
`𝓛* = liftMap v`, and the Gram matrix `M = 𝓛 𝓛* = gramMatrix v` (overview.tex, "the SDP").

## Main statements

* `frobInner` is a symmetric bilinear form, positive definite.
* `constraintMap_liftMap : 𝓛 (𝓛* w) = M w` and the adjointness relations.
* `gramMatrix_isSymm`, `range_liftMap`.
* `isUnit_gram_iff_linearIndependent`, `frobInner_nonneg_of_posSemidef`.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ}

/-! ### The Frobenius inner product -/

/-- `⟨A, B⟩ = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ`. -/
theorem frobInner_eq_sum (A B : Mat d) : frobInner A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem frobInner_comm (A B : Mat d) : frobInner A B = frobInner B A := by
  simp only [frobInner_eq_sum, mul_comm]

theorem frobInner_add_left (A B C : Mat d) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp [frobInner, Matrix.add_mul, Matrix.trace_add]

theorem frobInner_add_right (A B C : Mat d) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp [frobInner, Matrix.mul_add, Matrix.trace_add]

theorem frobInner_smul_left (c : ℝ) (A B : Mat d) :
    frobInner (c • A) B = c * frobInner A B := by
  simp [frobInner, Matrix.trace_smul]

theorem frobInner_sub_right (A B C : Mat d) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp [frobInner, Matrix.mul_sub, Matrix.trace_sub]

theorem frobInner_zero_left (A : Mat d) : frobInner 0 A = 0 := by
  simp [frobInner]

theorem frobInner_self_nonneg (A : Mat d) : 0 ≤ frobInner A A := by
  rw [frobInner_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

theorem frobInner_self_eq_zero_iff {A : Mat d} : frobInner A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [frobInner_eq_sum] at h
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)).mp h
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (A i j)).mp
      (hrow i (Finset.mem_univ _)) j (Finset.mem_univ _)
    simpa using mul_self_eq_zero.mp hij
  · rintro rfl
    exact frobInner_zero_left 0

/-- `⟨I, X⟩ = Tr X`. -/
theorem frobInner_one_left (X : Mat d) : frobInner 1 X = X.trace := by
  simp [frobInner]

/-- `⟨X, I⟩ = Tr X`. -/
theorem frobInner_one_right (X : Mat d) : frobInner X 1 = X.trace := by
  simp [frobInner]

/-- `⟨I, I⟩ = d`. -/
theorem frobInner_one_one : frobInner (1 : Mat d) 1 = d := by
  simp [frobInner]

/-! ### `𝓛`, `𝓛*`, `M` -/

/-- `xᵀ (y yᵀ) x = ⟨y, x⟩²`. -/
private theorem dotProduct_vecMulVec_mulVec (x y : Fin d → ℝ) :
    x ⬝ᵥ (vecMulVec y y *ᵥ x) = (y ⬝ᵥ x) ^ 2 := by
  rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm x y, sq]

/-- `Tr(A B) ≥ 0` for positive semidefinite `A`, `B` (write `B = Xᴴ X`; then
`Tr(A B) = Tr(X A Xᴴ)`). -/
private theorem trace_mul_nonneg_of_posSemidef {A B : Mat d} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  open scoped MatrixOrder in
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hA.mul_mul_conjTranspose_same X).trace_nonneg

section ops
variable (v : Fin m → Fin d → ℝ)

theorem constraintMap_apply (X : Mat d) (i : Fin m) :
    constraintMap v X i = v i ⬝ᵥ (X *ᵥ v i) := rfl

theorem liftMap_apply (w : Fin m → ℝ) : liftMap v w = ∑ i, w i • vecMulVec (v i) (v i) := rfl

/-- `gramMatrix v i j = ⟨vᵢ, vⱼ⟩²`. -/
theorem gramMatrix_apply (i j : Fin m) : gramMatrix v i j = (v i ⬝ᵥ v j) ^ 2 := rfl

/-- `𝓛 𝓛* = M`.

Paper: SDP operators; Π projection facts; 𝓛(I − 𝓡) = 𝟙. -/
theorem constraintMap_liftMap (w : Fin m → ℝ) :
    constraintMap v (liftMap v w) = gramMatrix v *ᵥ w := by
  ext k
  rw [constraintMap_apply, liftMap_apply, sum_mulVec, dotProduct_sum]
  simp only [smul_mulVec, dotProduct_smul, dotProduct_vecMulVec_mulVec, smul_eq_mul]
  show _ = ∑ i, gramMatrix v k i * w i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gramMatrix_apply, dotProduct_comm (v k) (v i), mul_comm]

/-- Adjointness: `⟨X, 𝓛* w⟩ = 𝓛 X ⬝ w`. -/
theorem frobInner_liftMap_right (X : Mat d) (w : Fin m → ℝ) :
    frobInner X (liftMap v w) = constraintMap v X ⬝ᵥ w := by
  rw [frobInner, liftMap_apply, Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  show _ = ∑ i, constraintMap v X i * w i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, constraintMap_apply]
  congr 1
  rw [Matrix.mul_vecMulVec, trace_vecMulVec, mulVec_transpose, dotProduct_mulVec]

/-- Adjointness: `⟨𝓛* w, X⟩ = w ⬝ 𝓛 X`.

Paper: SDP operators; Π projection facts; 𝓛(I − 𝓡) = 𝟙. -/
theorem frobInner_liftMap_left (w : Fin m → ℝ) (X : Mat d) :
    frobInner (liftMap v w) X = w ⬝ᵥ constraintMap v X := by
  rw [frobInner_comm, frobInner_liftMap_right, dotProduct_comm]

/-- `⟨𝓛* w, 𝓛* w'⟩ = wᵀ M w'`. -/
theorem frobInner_liftMap_liftMap (w w' : Fin m → ℝ) :
    frobInner (liftMap v w) (liftMap v w') = w ⬝ᵥ (gramMatrix v *ᵥ w') := by
  rw [frobInner_liftMap_left, constraintMap_liftMap]

/-! ### The span `𝒮` and invertibility of `M` -/

/-- Paper: SDP operators; Π projection facts; 𝓛(I − 𝓡) = 𝟙. -/
theorem gramMatrix_isSymm : (gramMatrix v).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  rw [gramMatrix_apply, gramMatrix_apply, dotProduct_comm]

/-- `range 𝓛* = 𝒮`.

Paper: SDP operators; Π projection facts; 𝓛(I − 𝓡) = 𝟙. -/
theorem range_liftMap : LinearMap.range (liftMap v) = rankOneSpan v := by
  ext X
  simp only [LinearMap.mem_range, rankOneSpan, Submodule.mem_span_range_iff_exists_fun,
    liftMap_apply]

theorem mem_rankOneSpan_iff {X : Mat d} : X ∈ rankOneSpan v ↔ ∃ w, liftMap v w = X := by
  rw [← range_liftMap, LinearMap.mem_range]

theorem liftMap_mem_rankOneSpan (w : Fin m → ℝ) : liftMap v w ∈ rankOneSpan v :=
  (mem_rankOneSpan_iff v).mpr ⟨w, rfl⟩

/-- `M` is invertible iff the rank-one forms `vᵢ vᵢᵀ` are linearly independent. -/
theorem isUnit_gram_iff_linearIndependent :
    IsUnit (gramMatrix v).det ↔ LinearIndependent ℝ (fun i => vecMulVec (v i) (v i)) := by
  have key : ∀ w, gramMatrix v *ᵥ w = 0 ↔ liftMap v w = 0 := by
    intro w
    constructor
    · intro h
      apply frobInner_self_eq_zero_iff.mp
      rw [frobInner_liftMap_liftMap, h, dotProduct_zero]
    · intro h
      rw [← constraintMap_liftMap, h, map_zero]
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
    Fintype.linearIndependent_iff]
  constructor
  · intro hinj g hg
    have h0 : gramMatrix v *ᵥ g = gramMatrix v *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      exact (key g).mpr hg
    intro i
    rw [hinj h0]
    rfl
  · intro h w w' hww'
    have h0 : gramMatrix v *ᵥ (w - w') = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]
      exact hww'
    have h2 := h (w - w') ((key _).mp h0)
    funext i
    exact sub_eq_zero.mp (h2 i)

end ops

/-- `⟨A, B⟩ ≥ 0` for positive semidefinite `A`, `B`. -/
theorem frobInner_nonneg_of_posSemidef {A B : Mat d} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ frobInner A B := by
  have hAt : Aᵀ = A := hA.isHermitian.isSymm
  rw [frobInner, hAt]
  exact trace_mul_nonneg_of_posSemidef hA hB

end EllipsoidFitting

end
