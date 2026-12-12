import linalg.operators
import linalg.psd

/-!
# Gram positive rank one decomposition

This module collects the following parts, each in its own section:

- `woodbury_algebra`: The centered Gram matrix and the Woodbury inverse of `M`
- `woodbury_seed`: The joint Woodbury seed and its identity cancellation
- `gram_positive_rank_one_decomposition`: The actual Gram matrix has one positive rank-one update of its trace-free part
-/

/-! ## `woodbury_algebra` -/

section

/-!
# The centered Gram matrix and the Woodbury inverse of `M`

(Formerly `Optional/MInverse.lean`.)

Blueprint §2.I, item I1 (Ainverse.tex, lem:M-inverse). With `xᵢ = vᵢ vᵢᵀ − I/d`, the centered Gram
matrix `A = (⟨xᵢ, xⱼ⟩)ᵢⱼ` (which equals the paper's `(1 + 1/d) I + M_α + M_β + M_D`) satisfies

  `M = A + (1/d) (J + η 𝟙ᵀ + 𝟙 ηᵀ)`,

where `J` is the all-ones matrix and `ηᵢ = ⟨xᵢ, I⟩ = ‖vᵢ‖² − 1`.

## Main statements

* `gramMatrix_eq_centeredGram_add`: the decomposition above (eq:M-decomposition).
* `centeredGram_posSemidef`, `centeredGram_isSymm`: `A` is a symmetric PSD Gram matrix.
* `gramMatrix_inv_eq_woodbury`: the Woodbury-type formula for `M⁻¹` (overview.tex, lem:M-inverse),
  with the hypotheses missing from the paper made explicit: `A` invertible and `s² ≠ ru`, where
  `r = 𝟙ᵀA⁻¹𝟙/d`, `s = 1 + ηᵀA⁻¹𝟙/d`, `u = −1 + ηᵀA⁻¹η/d` (`woodburyR`, `woodburyS`,
  `woodburyU`). Under the same hypotheses `M` is invertible
  (`isUnit_gramMatrix_det_of_woodbury`).
-/

open Matrix
open scoped BigOperators

namespace EllipsoidFitting

variable {d m : ℕ}

/-! Helpers removed from the current small Frobenius interface. -/

private theorem frobInner_smul_right (c : ℝ) (A B : Mat d) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm B A]

private theorem frobInner_sub_left (A B C : Mat d) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  rw [frobInner_comm, frobInner_sub_right, frobInner_comm C A, frobInner_comm C B]

private theorem constraintMap_one_apply (v : Fin m → Fin d → ℝ) (i : Fin m) :
    constraintMap v 1 i = v i ⬝ᵥ v i := by
  rw [constraintMap_apply, one_mulVec]

/-- The centered Gram matrix `Aᵢⱼ = ⟨vᵢ vᵢᵀ − I/d, vⱼ vⱼᵀ − I/d⟩`. -/
noncomputable def centeredGram (v : Fin m → Fin d → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    frobInner (vecMulVec (v i) (v i) - (d : ℝ)⁻¹ • (1 : Mat d))
      (vecMulVec (v j) (v j) - (d : ℝ)⁻¹ • (1 : Mat d))

/-- `⟨vᵢ vᵢᵀ − I/d, I⟩ = ηᵢ` (for `d ≠ 0`). -/
theorem frobInner_centered_one (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) (i : Fin m) :
    frobInner (vecMulVec (v i) (v i) - (d : ℝ)⁻¹ • (1 : Mat d)) 1 = eta v i := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [frobInner_one_right, trace_sub, trace_vecMulVec, trace_smul, trace_one, Fintype.card_fin,
    smul_eq_mul, inv_mul_cancel₀ hd']
  simp [eta, constraintMap_one_apply]

/-- `⟨x xᵀ, y yᵀ⟩ = ⟨x, y⟩²`. -/
private theorem frobInner_vecMulVec_self (x y : Fin d → ℝ) :
    frobInner (vecMulVec x x) (vecMulVec y y) = (x ⬝ᵥ y) ^ 2 := by
  rw [frobInner_eq_sum, sq, dotProduct, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [vecMulVec_apply]
  ring

/-- `M = A + (1/d) (J + η 𝟙ᵀ + 𝟙 ηᵀ)`. -/
theorem gramMatrix_eq_centeredGram_add (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    gramMatrix v = centeredGram v + (d : ℝ)⁻¹ • (Matrix.of (fun _ _ => (1 : ℝ))
      + vecMulVec (eta v) (fun _ => 1) + vecMulVec (fun _ => 1) (eta v)) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  ext i j
  set c : ℝ := (d : ℝ)⁻¹
  -- write `vₖ vₖᵀ = xₖ + c I` and expand `⟨xᵢ + c I, xⱼ + c I⟩` bilinearly
  set X : Fin m → Mat d := fun k => vecMulVec (v k) (v k) - c • (1 : Mat d) with hX
  have hv : ∀ k, vecMulVec (v k) (v k) = X k + c • (1 : Mat d) := fun k => by simp [hX]
  have hXi : frobInner (X i) 1 = eta v i := frobInner_centered_one hd v i
  have hXj : frobInner 1 (X j) = eta v j := by
    rw [frobInner_comm]; exact frobInner_centered_one hd v j
  have hcd : c * c * (d : ℝ) = c := by
    simp only [c]; field_simp
  rw [gramMatrix_apply, ← frobInner_vecMulVec_self, hv i, hv j, frobInner_add_left,
    frobInner_add_right, frobInner_add_right, frobInner_smul_left, frobInner_smul_left,
    frobInner_smul_right, frobInner_smul_right, hXi, hXj, frobInner_one_one]
  simp only [centeredGram, Matrix.add_apply, Matrix.smul_apply, of_apply, vecMulVec_apply,
    smul_eq_mul]
  change _ = frobInner (X i) (X j) + _
  linear_combination hcd

/-- `A` is positive semidefinite (a Gram matrix). -/
theorem centeredGram_posSemidef (v : Fin m → Fin d → ℝ) : (centeredGram v).PosSemidef := by
  -- `A = B Bᵀ` with `B` the `m × d²` matrix whose `i`-th row is the flattening of `xᵢ`
  set B : Matrix (Fin m) (Fin d × Fin d) ℝ :=
    Matrix.of fun i p => (vecMulVec (v i) (v i) - (d : ℝ)⁻¹ • (1 : Mat d)) p.1 p.2 with hB
  have h : centeredGram v = B * Bᴴ := by
    ext i j
    simp only [centeredGram, of_apply, frobInner_eq_sum, Matrix.mul_apply, conjTranspose_apply,
      star_trivial, hB, Fintype.sum_prod_type]
  rw [h]
  exact posSemidef_self_mul_conjTranspose B

/-- `A` is symmetric. -/
theorem centeredGram_isSymm (v : Fin m → Fin d → ℝ) : (centeredGram v).IsSymm :=
  IsSymm.ext fun i j => by simp only [centeredGram, of_apply, frobInner_comm]

/-! ### The explicit inverse of `M` (lem:M-inverse) -/

/-- The Woodbury scalar `r = 𝟙ᵀ A⁻¹ 𝟙 / d` (overview.tex, lem:M-inverse). -/
noncomputable def woodburyR (v : Fin m → Fin d → ℝ) : ℝ :=
  (fun _ => (1 : ℝ)) ⬝ᵥ ((centeredGram v)⁻¹ *ᵥ fun _ => 1) / d

/-- The Woodbury scalar `s = 1 + ηᵀ A⁻¹ 𝟙 / d` (overview.tex, lem:M-inverse). -/
noncomputable def woodburyS (v : Fin m → Fin d → ℝ) : ℝ :=
  1 + eta v ⬝ᵥ ((centeredGram v)⁻¹ *ᵥ fun _ => 1) / d

/-- The Woodbury scalar `u = −1 + ηᵀ A⁻¹ η / d` (overview.tex, lem:M-inverse). -/
noncomputable def woodburyU (v : Fin m → Fin d → ℝ) : ℝ :=
  -1 + eta v ⬝ᵥ ((centeredGram v)⁻¹ *ᵥ eta v) / d

/-- `M (A⁻¹ + M_W) = I`: the right-inverse computation behind lem:M-inverse. Writing
`a = A⁻¹𝟙`, `b = A⁻¹η` (and using `A⁻¹` symmetric), every term is a multiple of one of
`𝟙aᵀ, ηaᵀ, 𝟙bᵀ, ηbᵀ`, and all four coefficients vanish since `𝟙ᵀa = dr`, `ηᵀa = 𝟙ᵀb = d(s − 1)`,
`ηᵀb = d(u + 1)`. -/
private theorem gramMatrix_mul_woodbury (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    gramMatrix v * ((centeredGram v)⁻¹ + (woodburyS v ^ 2 - woodburyR v * woodburyU v)⁻¹ •
      ((centeredGram v)⁻¹ * ((d : ℝ)⁻¹ • (woodburyU v • vecMulVec (fun _ => 1) (fun _ => 1)
        - woodburyS v • (vecMulVec (eta v) (fun _ => 1) + vecMulVec (fun _ => 1) (eta v))
        + woodburyR v • vecMulVec (eta v) (eta v))) * (centeredGram v)⁻¹)) = 1 := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [gramMatrix_eq_centeredGram_add hd]
  set A := centeredGram v with hAdef
  set Ai := A⁻¹ with hAidef
  set e : Fin m → ℝ := fun _ => 1 with he
  set η := eta v with hη
  set a := Ai *ᵥ e with ha
  set b := Ai *ᵥ η with hb
  have hJ : (Matrix.of fun _ => e : Matrix (Fin m) (Fin m) ℝ) = vecMulVec e e := by
    ext i j; simp [vecMulVec_apply, e]
  have hAAi : A * Ai = 1 := mul_nonsing_inv A hA
  have hsymm : Aiᵀ = Ai := (centeredGram_isSymm v).inv.eq
  have hvecMul : ∀ y, y ᵥ* Ai = Ai *ᵥ y := fun y => by
    rw [← vecMul_transpose, hsymm]
  have hAa : A *ᵥ a = e := by rw [ha, mulVec_mulVec, hAAi, one_mulVec]
  have hAb : A *ᵥ b = η := by rw [hb, mulVec_mulVec, hAAi, one_mulVec]
  have hq : e ⬝ᵥ b = η ⬝ᵥ a := by
    rw [hb, dotProduct_mulVec, hvecMul, dotProduct_comm]
  have hp : e ⬝ᵥ a = d * woodburyR v := by
    simp only [woodburyR, ← hAdef, ← hAidef, ← he, ← ha]; field_simp
  have hq' : η ⬝ᵥ a = d * (woodburyS v - 1) := by
    simp only [woodburyS, ← hAdef, ← hAidef, ← he, ← ha, ← hη]; field_simp; ring
  have ht : η ⬝ᵥ b = d * (woodburyU v + 1) := by
    simp only [woodburyU, ← hAdef, ← hAidef, ← hb, ← hη]; field_simp; ring
  clear_value a b
  generalize woodburyR v = r at *
  generalize woodburyS v = s at *
  generalize woodburyU v = u at *
  -- distribute, then collapse all products of rank-one matrices
  simp only [hJ, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_sub, Matrix.sub_mul]
  simp only [mul_vecMulVec, vecMulVec_mul, hvecMul, ← ha, ← hb, hAAi, hAa, hAb,
    vecMulVec_mulVec, op_smul_eq_smul, hq, hp, hq', ht]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, he]
  field_simp
  ring

/-- **lem:M-inverse** (overview.tex l.2195), with the hypotheses missing from the paper made
explicit: if `A` is invertible and `s² ≠ ru`, then
`M⁻¹ = A⁻¹ + (s² − ru)⁻¹ A⁻¹ (u 𝟙𝟙ᵀ/d − s (η𝟙ᵀ + 𝟙ηᵀ)/d + r ηηᵀ/d) A⁻¹`. -/
theorem gramMatrix_inv_eq_woodbury (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    (gramMatrix v)⁻¹ = (centeredGram v)⁻¹ + (woodburyS v ^ 2 - woodburyR v * woodburyU v)⁻¹ •
      ((centeredGram v)⁻¹ * ((d : ℝ)⁻¹ • (woodburyU v • vecMulVec (fun _ => 1) (fun _ => 1)
        - woodburyS v • (vecMulVec (eta v) (fun _ => 1) + vecMulVec (fun _ => 1) (eta v))
        + woodburyR v • vecMulVec (eta v) (eta v))) * (centeredGram v)⁻¹) :=
  inv_eq_right_inv (gramMatrix_mul_woodbury hd v hA hD)

/-- Under the hypotheses of lem:M-inverse (`A` invertible, `s² ≠ ru`), `M` is invertible. -/
theorem isUnit_gramMatrix_det_of_woodbury (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    IsUnit (gramMatrix v).det :=
  isUnit_det_of_right_inverse (gramMatrix_mul_woodbury hd v hA hD)

end EllipsoidFitting

end

/-! ## `woodbury_seed` -/

section

/-!
# The joint Woodbury seed and its identity cancellation

The two large lifted inverse terms are kept together. Their exact combination
is the actual seed calR, and its trace depends only on s+u rather than on the
size of either lift separately. Subtracting that trace component gives an
exact expression in two traceless lifted matrices.

These are deterministic identities with explicit invertibility and nonzero
denominator hypotheses. They do not assert concentration of the Woodbury
scalars, a shrinking traceless operator norm, or agreement with the proper
vertical graph truncation.
-/

open Matrix
open scoped BigOperators

namespace EllipsoidFitting

variable {d m : ℕ}

noncomputable def woodburyOneVector (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  (centeredGram v)⁻¹ *ᵥ fun _ => 1

noncomputable def woodburyEtaVector (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  (centeredGram v)⁻¹ *ᵥ eta v

theorem woodbury_one_dot_one (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    (fun _ => (1 : ℝ)) ⬝ᵥ woodburyOneVector v = (d : ℝ) * woodburyR v := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  unfold woodburyOneVector woodburyR
  field_simp [hdR]

theorem woodbury_eta_dot_one (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    eta v ⬝ᵥ woodburyOneVector v = (d : ℝ) * (woodburyS v - 1) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  unfold woodburyOneVector woodburyS
  field_simp [hdR]
; ring

theorem woodbury_eta_dot_eta (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    eta v ⬝ᵥ woodburyEtaVector v = (d : ℝ) * (woodburyU v + 1) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  unfold woodburyEtaVector woodburyU
  field_simp [hdR]
; ring

theorem woodbury_one_dot_eta (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    (fun _ => (1 : ℝ)) ⬝ᵥ woodburyEtaVector v = (d : ℝ) * (woodburyS v - 1) := by
  have hsymm : ((centeredGram v)⁻¹)ᵀ = (centeredGram v)⁻¹ :=
    (centeredGram_isSymm v).inv.eq
  have hvec (y : Fin m → ℝ) :
      y ᵥ* (centeredGram v)⁻¹ = (centeredGram v)⁻¹ *ᵥ y := by
    rw [← vecMul_transpose, hsymm]
  calc
    _ = eta v ⬝ᵥ woodburyOneVector v := by
      unfold woodburyEtaVector woodburyOneVector
      rw [dotProduct_mulVec, hvec, dotProduct_comm]
    _ = _ := woodbury_eta_dot_one hd v

/-- Trace of the actual lift, split into its constant and centered parts. -/
theorem trace_liftMap_eq_one_add_eta_dot (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    (liftMap v w).trace = (fun _ => (1 : ℝ)) ⬝ᵥ w + eta v ⬝ᵥ w := by
  have he : constraintMap v 1 = (fun _ => (1 : ℝ)) + eta v := by
    ext i
    simp only [eta, Pi.add_apply, Pi.sub_apply, Pi.one_apply]
    ring
  rw [← frobInner_one_left, frobInner_liftMap_right, he, add_dotProduct]

theorem woodbury_lift_one_trace (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    (liftMap v (woodburyOneVector v)).trace =
      (d : ℝ) * (woodburyR v + woodburyS v - 1) := by
  rw [trace_liftMap_eq_one_add_eta_dot, woodbury_one_dot_one hd v, woodbury_eta_dot_one hd v]
  ring

theorem woodbury_lift_eta_trace (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    (liftMap v (woodburyEtaVector v)).trace = (d : ℝ) * (woodburyS v + woodburyU v) := by
  rw [trace_liftMap_eq_one_add_eta_dot, woodbury_one_dot_eta hd v, woodbury_eta_dot_eta hd v]
  ring

/-- Apply the exact Woodbury inverse to the actual seed vector η. -/
theorem gramMatrix_inv_mulVec_eta_eq_joint_woodbury (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    (gramMatrix v)⁻¹ *ᵥ eta v =
      (woodburyS v ^ 2 - woodburyR v * woodburyU v)⁻¹ •
        ((woodburyR v + woodburyS v) • woodburyEtaVector v -
          (woodburyU v + woodburyS v) • woodburyOneVector v) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  set Ai := (centeredGram v)⁻¹
  set e : Fin m → ℝ := fun _ => 1
  set a := Ai *ᵥ e with ha
  set b := Ai *ᵥ eta v with hb
  have heb : e ⬝ᵥ b = (d : ℝ) * (woodburyS v - 1) := woodbury_one_dot_eta hd v
  have hηb : eta v ⬝ᵥ b = (d : ℝ) * (woodburyU v + 1) := woodbury_eta_dot_eta hd v
  have hform := congrArg (fun K : Mat m => K *ᵥ eta v)
    (gramMatrix_inv_eq_woodbury hd v hA hD)
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← mulVec_mulVec,
    Matrix.sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul] at hform
  change (gramMatrix v)⁻¹ *ᵥ eta v =
    b + (woodburyS v ^ 2 - woodburyR v * woodburyU v)⁻¹ • (d : ℝ)⁻¹ •
      (woodburyU v • ((e ⬝ᵥ b) • a) -
        woodburyS v • ((e ⬝ᵥ b) • b + (eta v ⬝ᵥ b) • a) +
        woodburyR v • ((eta v ⬝ᵥ b) • b)) at hform
  rw [heb, hηb] at hform
  rw [hform]
  change _ = (woodburyS v ^ 2 - woodburyR v * woodburyU v)⁻¹ •
    ((woodburyR v + woodburyS v) • b - (woodburyU v + woodburyS v) • a)
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hdR, hD]
; ring

/-- The actual seed is one joint combination of the two lifted inverse vectors. -/
theorem calR_eq_joint_woodbury (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    calR v = (woodburyS v ^ 2 - woodburyR v * woodburyU v)⁻¹ •
      ((woodburyR v + woodburyS v) • liftMap v (woodburyEtaVector v) -
        (woodburyU v + woodburyS v) • liftMap v (woodburyOneVector v)) := by
  rw [calR, gramMatrix_inv_mulVec_eta_eq_joint_woodbury hd v hA hD,
    map_smul, map_sub, map_smul, map_smul]

/-- The two identity contributions cancel exactly to this joint scalar. -/
theorem trace_calR_eq_joint_woodbury (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    (calR v).trace = (d : ℝ) * (woodburyS v + woodburyU v) /
      (woodburyS v ^ 2 - woodburyR v * woodburyU v) := by
  rw [calR_eq_joint_woodbury hd v hA hD]
  simp only [Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul,
    woodbury_lift_eta_trace hd v, woodbury_lift_one_trace hd v]
  field_simp [hD]
; ring

/-- Center both actual lifted inverse terms before taking the joint seed error. -/
theorem calR_centered_eq_joint_woodbury (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    calR v - ((woodburyS v + woodburyU v) /
        (woodburyS v ^ 2 - woodburyR v * woodburyU v)) • (1 : Mat d) =
      (woodburyS v ^ 2 - woodburyR v * woodburyU v)⁻¹ •
        ((woodburyR v + woodburyS v) •
            (liftMap v (woodburyEtaVector v) - (woodburyS v + woodburyU v) • (1 : Mat d)) -
          (woodburyU v + woodburyS v) •
            (liftMap v (woodburyOneVector v) -
              (woodburyR v + woodburyS v - 1) • (1 : Mat d))) := by
  rw [calR_eq_joint_woodbury hd v hA hD]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hD]
; ring

theorem woodbury_lift_eta_centered_trace (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    (liftMap v (woodburyEtaVector v) - (woodburyS v + woodburyU v) • (1 : Mat d)).trace = 0 := by
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, woodbury_lift_eta_trace hd v]
  ring

theorem woodbury_lift_one_centered_trace (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    (liftMap v (woodburyOneVector v) -
      (woodburyR v + woodburyS v - 1) • (1 : Mat d)).trace = 0 := by
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, woodbury_lift_one_trace hd v]
  ring

end EllipsoidFitting

end

/-! ## `gram_positive_rank_one_decomposition` -/

section

/-! # The actual Gram matrix has one positive rank-one update of its trace-free part

The matrix B below removes the sample-norm fluctuation direction from the
already centered Gram matrix. The identity for the original Gram matrix is
exact. No spectral confinement or positive lower bound for B is asserted.
-/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GramRankOne

variable {d m : ℕ}

noncomputable def traceFreeGram (v : Fin m → Fin d → ℝ) : Mat m :=
  centeredGram v-(d : ℝ)⁻¹ • vecMulVec (eta v) (eta v)

noncomputable def sampleNormVector (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  (fun _ => 1)+eta v

theorem sampleNormVector_eq_constraint_one (v : Fin m → Fin d → ℝ) :
    sampleNormVector v=constraintMap v 1 := by
  ext i
  simp only [sampleNormVector,eta,Pi.add_apply,Pi.sub_apply,Pi.one_apply]
  ring

/-- The original Gram differs from B by a single positive rank-one term,
not by the indefinite three-term update from centeredGram. -/
theorem gramMatrix_eq_traceFreeGram_add_rankOne (hd : d≠0) (v : Fin m → Fin d → ℝ) :
    gramMatrix v=traceFreeGram v+(d : ℝ)⁻¹ •
      vecMulVec (sampleNormVector v) (sampleNormVector v) := by
  rw [gramMatrix_eq_centeredGram_add hd]
  ext i j
  simp only [traceFreeGram,sampleNormVector,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Matrix.of_apply,Pi.add_apply]
  ring

/-- The removed fluctuation direction is also explicit in the original
centered Gram matrix. -/
theorem centeredGram_eq_traceFreeGram_add_rankOne (v : Fin m → Fin d → ℝ) :
    centeredGram v=traceFreeGram v+(d : ℝ)⁻¹ • vecMulVec (eta v) (eta v) := by
  simp only [traceFreeGram,sub_add_cancel]

theorem traceFreeGram_isSymm (v : Fin m → Fin d → ℝ) : (traceFreeGram v).IsSymm := by
  apply (centeredGram_isSymm v).sub
  apply Matrix.IsSymm.smul
  exact Matrix.IsSymm.ext (fun i j => by simp [vecMulVec,mul_comm])

end EllipsoidFitting.Graph.GramRankOne

end
