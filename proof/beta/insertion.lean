import proof.lift.pattern_expansion
import graph.offdiag.schur.retained.insertion_lift_transfer

/-!
# Insertion

This module collects the following parts, each in its own section:

- `insertion_hermite`: The `h₂` primitive of the diagonal insertion stage `𝒟₀`
- `insertion_closure`: Pattern expansion of the diagonal insertion stage `𝒟₀`
-/

/-! ## `insertion_hermite` -/

section

/-!
# The `h₂` primitive of the diagonal insertion stage `𝒟₀`

Write `v : Fin m → Fin d → ℝ` for the sample vectors `v_r`, `h_k = sampleHermite d k` for the
sample Hermite polynomials (so `h₂(x) = x² − 1/d`), `M(τ) = τ.matrix v` for the matrix of a shape
`τ`, and `s`, `c` for the labelings of its squares by samples and of its circles by coordinates.
The stage `𝒟₀ X = Diag(H₂ᵀ L X)`, where `L = constraintMap v` and `H₂` is the `m × d` matrix with
the entries `h₂(v_r(b))`, multiplies the two lift factors `v_{s(u)}(c L) v_{s(u)}(c R)` of a
decorated square `u` at the boundary circles `L`, `R` by one factor `h₂(v_{s(u)}(c a))` at the
output circle `a`. This file absorbs that factor exactly, in one three-branch step, before the
degree-one decorations:

* `sampleHermite_two_mul`: `h₂ h_k = h_{k+2} + (2k/d) h_k + (k(k−1)/d²) h_{k−2}`; branch `β` has
  coefficient `h2Coeff d k β` and index `h2Index k β = k + 2 − 2β`;
* `h2Coeff_eq_zero_of_lt`, `abs_h2Coeff_le`: `h2Coeff d k β = 0` for `k < β`, and
  `|h2Coeff d k β| ≤ (2B + 2)^β / d^β` for `k ≤ B`;
* `sum_h2Row`: for an index row `r` with `β ≤ r_a`, the row `h2Row r a β` after the branch `β` of
  an `h₂` at the circle `a` has the sum `Σ_w r_w + 2 − 2β`;
* `wt_mul_h2`: an extra factor `h₂(x_{uw})` on a labeling weight `∏_{p, q} h_{idx(p, q)}(x_{pq})`
  (`wt`) is absorbed by the entry `(u, w)` in the three branches of `sampleHermite_two_mul`;
* `h2dmatrix_eq_sum`: the decorated matrix with an extra `h₂` factor (`h2dmatrix`) is the
  combination, with the coefficients `h2Coeff`, of the decorated matrices (`dmatrix`, same
  decorations) of the shape with the row of the decorated square replaced by `h2Row`;
* `h2dmatrix_eq_terms`: absorbing the degree-one decorations as well (`dmatrix_eq_sum`), it is an
  exact combination of shape matrices `M(τ)`.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

namespace BetaInsertion

open BipartiteShape PatternExpansion

/-- Coefficients of `h₂ h_k = h_{k+2} + (2k/d) h_k + (k(k−1)/d²) h_{k−2}`. -/
noncomputable def h2Coeff (d k : ℕ) (β : Fin 3) : ℝ :=
  ![1, 2 * (k : ℝ) / d, (k : ℝ) * ((k : ℝ) - 1) / (d : ℝ) ^ 2] β

/-- The index after branch `β`: `k + 2`, `k`, `k − 2`. -/
def h2Index (k : ℕ) (β : Fin 3) : ℕ := k + 2 - 2 * β.val

private theorem h2Coeff_zero (d k : ℕ) : h2Coeff d k 0 = 1 := rfl

private theorem h2Coeff_one (d k : ℕ) : h2Coeff d k 1 = 2 * (k : ℝ) / d := rfl

private theorem h2Coeff_two (d k : ℕ) :
    h2Coeff d k 2 = (k : ℝ) * ((k : ℝ) - 1) / (d : ℝ) ^ 2 := rfl

private theorem h2Index_zero (k : ℕ) : h2Index k 0 = k + 2 := rfl

private theorem h2Index_one (k : ℕ) : h2Index k 1 = k := rfl

private theorem h2Index_two (k : ℕ) : h2Index k 2 = k - 2 := rfl

/-- The two-step recurrence of the sample Hermite polynomials:
`h₂ h_k = h_{k+2} + (2k/d) h_k + (k(k−1)/d²) h_{k−2}` (the last coefficient vanishes for
`k < 2`). -/
theorem sampleHermite_two_mul (d k : ℕ) :
    sampleHermite d 2 * sampleHermite d k =
      ∑ β : Fin 3, Polynomial.C (h2Coeff d k β) * sampleHermite d (h2Index k β) := by
  have h2 : sampleHermite d 2 = X * X - C (1 / (d : ℝ)) := by
    rw [show sampleHermite d 2 =
      X * sampleHermite d 1 - C (((0 : ℕ) + 1 : ℝ) / d) * sampleHermite d 0 from rfl]
    simp
  rw [Fin.sum_univ_three, h2Coeff_zero, h2Coeff_one, h2Coeff_two, h2Index_zero, h2Index_one,
    h2Index_two, map_one, one_mul]
  match k with
  | 0 => simp
  | 1 =>
    have hA : X * sampleHermite d 2 =
        sampleHermite d (1 + 2) + C (2 / (d : ℝ)) * sampleHermite d 1 := by
      rw [X_mul_sampleHermite]
      push_cast
      rfl
    have e1 : C (2 * ((1 : ℕ) : ℝ) / d) = C (2 / (d : ℝ)) := by
      congr 1
      push_cast
      ring
    have e2 : C (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) / (d : ℝ) ^ 2) = 0 := by simp
    rw [e1, e2, zero_mul, add_zero]
    rw [sampleHermite_one] at hA ⊢
    linear_combination hA
  | n + 2 =>
    have hA : X * sampleHermite d (n + 2) =
        sampleHermite d (n + 3) + C (((n : ℝ) + 2) / d) * sampleHermite d (n + 1) := by
      rw [X_mul_sampleHermite]
      push_cast
      rfl
    have hB : X * sampleHermite d (n + 3) =
        sampleHermite d (n + 2 + 2) + C (((n : ℝ) + 3) / d) * sampleHermite d (n + 2) := by
      rw [X_mul_sampleHermite]
      push_cast
      rfl
    have hD : X * sampleHermite d (n + 1) =
        sampleHermite d (n + 2) + C (((n : ℝ) + 1) / d) * sampleHermite d n := by
      rw [X_mul_sampleHermite]
      push_cast
      rfl
    have e1 : C (2 * ((n + 2 : ℕ) : ℝ) / d) =
        C (((n : ℝ) + 3) / d) + C (((n : ℝ) + 2) / d) - C (1 / (d : ℝ)) := by
      rw [← map_add, ← map_sub]
      congr 1
      push_cast
      ring
    have e2 : C (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) / (d : ℝ) ^ 2) =
        C (((n : ℝ) + 2) / d) * C (((n : ℝ) + 1) / d) := by
      rw [← map_mul]
      congr 1
      push_cast
      ring
    rw [e1, e2, h2, Nat.add_sub_cancel]
    linear_combination X * hA + hB + C (((n : ℝ) + 2) / d) * hD

/-- `h2Coeff d k β = 0` for `k < β`: `2k/d` vanishes at `k = 0` and `k(k−1)/d²` at `k ≤ 1`. -/
theorem h2Coeff_eq_zero_of_lt {d k : ℕ} {β : Fin 3} (h : k < β.val) : h2Coeff d k β = 0 := by
  obtain ⟨_ | _ | _ | n, hβ⟩ := β
  · exact absurd h (Nat.not_lt_zero _)
  · have hk : k = 0 := by simp only at h; omega
    subst hk
    show 2 * ((0 : ℕ) : ℝ) / d = 0
    simp
  · have hk : k = 0 ∨ k = 1 := by simp only at h; omega
    rcases hk with rfl | rfl
    · show ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) / (d : ℝ) ^ 2 = 0
      simp
    · show ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) / (d : ℝ) ^ 2 = 0
      simp
  · omega

/-- `|h2Coeff d k β| ≤ (2B + 2)^β / d^β` for `k ≤ B`. -/
theorem abs_h2Coeff_le (d k : ℕ) (β : Fin 3) {B : ℕ} (hk : k ≤ B) :
    |h2Coeff d k β| ≤ ((2 * B + 2 : ℕ) : ℝ) ^ β.val / (d : ℝ) ^ β.val := by
  have hk' : (k : ℝ) ≤ B := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨_ | _ | _ | n, hβ⟩ := β
  · show |(1 : ℝ)| ≤ ((2 * B + 2 : ℕ) : ℝ) ^ 0 / (d : ℝ) ^ 0
    simp
  · show |2 * (k : ℝ) / d| ≤ ((2 * B + 2 : ℕ) : ℝ) ^ 1 / (d : ℝ) ^ 1
    rw [pow_one, pow_one, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * k),
      abs_of_nonneg hd]
    gcongr
    push_cast
    linarith
  · show |(k : ℝ) * ((k : ℝ) - 1) / (d : ℝ) ^ 2| ≤ ((2 * B + 2 : ℕ) : ℝ) ^ 2 / (d : ℝ) ^ 2
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2)]
    gcongr
    push_cast
    rw [abs_le]
    constructor <;> nlinarith
  · omega

/-- The row after branch `β` of an `h₂` at the circle `a`. -/
def h2Row {n : ℕ} (r : Fin n → ℕ) (a : Fin n) (β : Fin 3) : Fin n → ℕ :=
  Function.update r a (h2Index (r a) β)

/-- A branch `β ≤ r_a` changes the row sum by `2 − 2β`. -/
theorem sum_h2Row {n : ℕ} (r : Fin n → ℕ) (a : Fin n) (β : Fin 3) (h : β.val ≤ r a) :
    ((∑ w, h2Row r a β w : ℕ) : ℤ) = (∑ w, r w : ℕ) + 2 - 2 * β.val := by
  have hs : (∑ w, h2Row r a β w) + r a = (∑ w, r w) + h2Index (r a) β := by
    unfold h2Row
    rw [Finset.sum_update_of_mem (Finset.mem_univ a),
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ a) r]
    ring
  have hβ := β.isLt
  unfold h2Index at hs
  omega

/-- The labeling weight with the entry `(u, w)` replaced by `n`: the factor `h_n(x_{uw})` times
the other factors. -/
private theorem wt_update_row {S C : ℕ} (d : ℕ) (x : Fin S → Fin C → ℝ)
    (idx : Fin S → Fin C → ℕ) (u : Fin S) (w : Fin C) (n : ℕ) :
    wt d x (fun u' w' => if u' = u then Function.update (idx u) w n w' else idx u' w') =
      (sampleHermite d n).eval (x u w) *
        ((∏ w' ∈ ({w}ᶜ : Finset (Fin C)), (sampleHermite d (idx u w')).eval (x u w')) *
          ∏ u' ∈ ({u}ᶜ : Finset (Fin S)), ∏ w', (sampleHermite d (idx u' w')).eval (x u' w')) := by
  unfold wt
  rw [Fintype.prod_eq_mul_prod_compl u, Fintype.prod_eq_mul_prod_compl w]
  have hrest : (∏ u' ∈ ({u}ᶜ : Finset (Fin S)), ∏ w',
      (sampleHermite d (if u' = u then Function.update (idx u) w n w' else idx u' w')).eval
        (x u' w')) = ∏ u' ∈ ({u}ᶜ : Finset (Fin S)), ∏ w',
          (sampleHermite d (idx u' w')).eval (x u' w') := by
    refine Finset.prod_congr rfl (fun u' hu' => ?_)
    have : u' ≠ u := by simpa using hu'
    simp [this]
  have hrow : (∏ w' ∈ ({w}ᶜ : Finset (Fin C)),
      (sampleHermite d (if u = u then Function.update (idx u) w n w' else idx u w')).eval
        (x u w')) = ∏ w' ∈ ({w}ᶜ : Finset (Fin C)),
          (sampleHermite d (idx u w')).eval (x u w') := by
    refine Finset.prod_congr rfl (fun w' hw' => ?_)
    have : w' ≠ w := by simpa using hw'
    simp [Function.update_of_ne this]
  rw [hrest, hrow]
  simp only [ite_true, Function.update_self]
  ring

/-- One factor `h₂(x_{uw})` is absorbed by the entry `(u, w)` in three branches:
`h₂ h_k = h_{k+2} + (2k/d) h_k + (k(k−1)/d²) h_{k−2}`. -/
theorem wt_mul_h2 {S C : ℕ} (d : ℕ) (x : Fin S → Fin C → ℝ) (idx : Fin S → Fin C → ℕ)
    (u : Fin S) (w : Fin C) :
    (sampleHermite d 2).eval (x u w) * wt d x idx = ∑ β : Fin 3, h2Coeff d (idx u w) β *
      wt d x (fun u' w' => if u' = u then h2Row (idx u) w β w' else idx u' w') := by
  have h0 : wt d x idx = wt d x (fun u' w' =>
      if u' = u then Function.update (idx u) w (idx u w) w' else idx u' w') := by
    congr 1
    funext u' w'
    by_cases h : u' = u
    · subst h
      simp
    · simp [h]
  simp only [h2Row]
  rw [h0, wt_update_row]
  simp only [wt_update_row]
  have hP := congrArg (Polynomial.eval (x u w)) (sampleHermite_two_mul d (idx u w))
  simp only [eval_mul, eval_finsetSum, eval_C] at hP
  rw [← mul_assoc, hP, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  ring

end BetaInsertion

/-! ## The decorated matrix with an `h₂` factor -/

namespace BipartiteShape

open BetaInsertion

variable {d m : ℕ}

/-- Replacing the same row twice keeps only the second replacement. -/
private theorem setRow_setRow (σ : BipartiteShape) (u : Fin σ.squares)
    (r r' : Fin σ.circles → ℕ) : (σ.setRow u r).setRow u r' = σ.setRow u r' := by
  obtain ⟨S, C, idx, L, R⟩ := σ
  simp only [setRow, BipartiteShape.mk.injEq, heq_eq_eq, true_and, and_true]
  funext u' w
  by_cases h : u' = u <;> simp [h]

/-- The decorated matrix of `σ` with an extra factor `h₂(v_{s(u)}(c a))`: the matrix of `σ` with
the lift factors `∏ₜ v_{s(u)}(c(D t))` of the decorations `D` and one second sample Hermite
polynomial at the circle `a`, all at the square `u`. -/
noncomputable def h2dmatrix (σ : BipartiteShape) (u : Fin σ.squares) (a : Fin σ.circles)
    {k : ℕ} (D : Fin k → Fin σ.circles) (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => ∑ s : Fin σ.squares ↪ Fin m, ∑ c : Fin σ.circles ↪ Fin d,
    if c σ.left = i ∧ c σ.right = j then
      (sampleHermite d 2).eval (v (s u) (c a)) *
        ((∏ t, v (s u) (c (D t))) * σ.labelingWeight v s c) else 0

/-- The `h₂` factor at `(u, a)` is absorbed in three branches, the decorations `D` kept: with
`r = σ.index u` the row of `u` and `σ_β = σ.setRow u (h2Row r a β)`,
`σ.h2dmatrix u a D v = Σ_β h2Coeff d (r a) β • σ_β.dmatrix u D v`. -/
theorem h2dmatrix_eq_sum (σ : BipartiteShape) (u : Fin σ.squares) (a : Fin σ.circles) {k : ℕ}
    (D : Fin k → Fin σ.circles) (v : Fin m → Fin d → ℝ) :
    σ.h2dmatrix u a D v = ∑ β : Fin 3,
      h2Coeff d (σ.index u a) β • (σ.setRow u (h2Row (σ.index u) a β)).dmatrix u D v := by
  ext i j
  have hR : ∀ β : Fin 3, (σ.setRow u (h2Row (σ.index u) a β)).dmatrix u D v i j =
      ∑ s : Fin σ.squares ↪ Fin m, ∑ c : Fin σ.circles ↪ Fin d,
        if c σ.left = i ∧ c σ.right = j then (∏ t, v (s u) (c (D t))) *
          wt d (fun u' w' => v (s u') (c w'))
            (fun u' w' => if u' = u then h2Row (σ.index u) a β w' else σ.index u' w') else 0 :=
    fun β => rfl
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, hR, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  show (if c σ.left = i ∧ c σ.right = j then
      (sampleHermite d 2).eval (v (s u) (c a)) *
        ((∏ t, v (s u) (c (D t))) * wt d (fun u' w' => v (s u') (c w')) σ.index) else 0) = _
  by_cases hb : c σ.left = i ∧ c σ.right = j
  · simp only [hb, and_self, ite_true]
    rw [mul_left_comm, wt_mul_h2 d (fun u' w' => v (s u') (c w')) σ.index u a, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    ring
  · simp only [hb, ite_false, mul_zero, Finset.sum_const_zero]

/-- **Full linearization (exact, any shape).** With `r = σ.index u` the row of `u`,
`r_β = h2Row r a β` the row after the `h₂` branch `β`, `b : Fin k → Bool` the raise/lower choices
of the decorations `D` on `r_β` and `σ_{β, b} = σ.setRow u (linIndex k r_β D b)`,
`σ.h2dmatrix u a D v = Σ_{β, b} (h2Coeff d (r a) β · linCoeff d k r_β D b) • M(σ_{β, b})`. -/
theorem h2dmatrix_eq_terms (σ : BipartiteShape) (u : Fin σ.squares) (a : Fin σ.circles)
    {k : ℕ} (D : Fin k → Fin σ.circles) (v : Fin m → Fin d → ℝ) :
    σ.h2dmatrix u a D v = ∑ β : Fin 3, ∑ b : Fin k → Bool,
      (h2Coeff d (σ.index u a) β * linCoeff d k (h2Row (σ.index u) a β) D b) •
        (σ.setRow u (linIndex k (h2Row (σ.index u) a β) D b)).matrix v := by
  rw [h2dmatrix_eq_sum]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [dmatrix_eq_sum (σ.setRow u (h2Row (σ.index u) a β)) u D v, Finset.smul_sum,
    setRow_index_self σ u (h2Row (σ.index u) a β)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [smul_smul]
  congr 2
  exact setRow_setRow σ u _ _

end BipartiteShape

end EllipsoidFitting.Graph

end

/-! ## `insertion_closure` -/

section

/-!
# Pattern expansion of the diagonal insertion stage `𝒟₀`

For samples `v : Fin m → Fin d → ℝ`, `𝒟₀ X = Diag(H₂ᵀ L X)`, where
`H₂ = CompressedLiftGram.centeredSquareCoordinates v` has the entries `h₂(v_{r i})`, with
`h₂(x) = x² − 1/d` the second sample Hermite polynomial, and `L = constraintMap v`;
`M(ρ) = ρ.matrix v` is the matrix of a shape `ρ`. On one shape `σ` the diagonal entry of
`𝒟₀ M(σ)` at `i` is `Σ_r h₂(v_{r i}) Σ_{s, c} v_{r, c(L)} v_{r, c(R)} W(s, c)`, over the injective
labelings `s` of the squares by samples and `c` of the circles by coordinates, with `W` the
labeling weight of `σ` and, as circles here and below, `L, R` the boundary circles of `σ`. A
pattern `π = (t, a)` records the lift sample `t` (an old square, or `none` when fresh) and the
output circle `a` (an old circle, `L` and `R` included, or `none` when fresh). Its decorated shape
(`d0Decorated`) has the fresh vertices in position `0`, the diagonal boundary `(a, a)`, the
degree-one decorations `L, R` and the `h₂` decoration at `a`, all at the lift sample. For every
`BipartiteShape σ`:

  `diagonal_closure_eq_patterns : Diag(H₂ᵀ L M(σ)) = Σ_π d0Matrix σ π v`
  `diagonal_closure_eq_terms    : Diag(H₂ᵀ L M(σ)) = Σ_{π, β, b} d0Coeff π β b • M(d0Shape π β b)`

Here `β` is the `h₂` branch (absorbed first, `h2dmatrix_eq_terms`) and `b` the raise/lower
choices of `L, R`; every term shape `d0Shape π β b` is diagonal (`d0Shape_left_eq_right`). The
file also proves the facts used by the order rules and by the traversal transfer: the boundary
`(a, a)` and the vertex counts of the decorated shape; for admissible `σ`, every square other than
the decorated one is active, and every circle other than a fresh output circle has an edge, at an
old square when the lift sample is fresh; off the output circle and the decorations, the
linearized row `d0Row` is the row of the decorated square; and the index of the raw term shape
`d0Raw` on and off the decorated square.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

namespace BetaInsertion

open BipartiteShape PatternExpansion

variable {d m : ℕ}

/-- A pattern of `𝒟₀` on `σ`: the lift sample (an old square, or `none` when fresh) and the
output circle (an old circle, or `none` when fresh). -/
abbrev D0Pattern (σ : BipartiteShape) := Option (Fin σ.squares) × Option (Fin σ.circles)

/-- A shape with a decorated square, an output circle and two degree-one decorations. -/
structure D0Decorated where
  /-- The decorated shape. -/
  shape : BipartiteShape
  /-- The decorated square. -/
  sq : Fin shape.squares
  /-- The output circle, decorated by `h₂`. -/
  out : Fin shape.circles
  /-- The degree-one decorations. -/
  dec : Fin 2 → Fin shape.circles

/-- The decorated shape of a pattern: the fresh vertices are added in position `0`, the new
boundary is `(a, a)` and the decorations are `L, R` and `h₂` at `a`, at the lift sample. -/
def d0Decorated (σ : BipartiteShape) : D0Pattern σ → D0Decorated
  | (none, none) =>
      ⟨σ.addSquare.addCircle.withBoundary (0 : Fin (σ.circles + 1)) (0 : Fin (σ.circles + 1)),
        (0 : Fin (σ.squares + 1)), (0 : Fin (σ.circles + 1)), ![σ.left.succ, σ.right.succ]⟩
  | (none, some x) =>
      ⟨σ.addSquare.withBoundary x x, (0 : Fin (σ.squares + 1)), x, ![σ.left, σ.right]⟩
  | (some t, none) =>
      ⟨σ.addCircle.withBoundary (0 : Fin (σ.circles + 1)) (0 : Fin (σ.circles + 1)), t,
        (0 : Fin (σ.circles + 1)), ![σ.left.succ, σ.right.succ]⟩
  | (some t, some x) => ⟨σ.withBoundary x x, t, x, ![σ.left, σ.right]⟩

/-- The left boundary of the decorated shape is the output circle. -/
theorem d0Decorated_left (σ : BipartiteShape) (π : D0Pattern σ) :
    (d0Decorated σ π).shape.left = (d0Decorated σ π).out := by
  rcases π with ⟨_ | t, _ | x⟩ <;> rfl

/-- The right boundary of the decorated shape is the output circle. -/
theorem d0Decorated_right (σ : BipartiteShape) (π : D0Pattern σ) :
    (d0Decorated σ π).shape.right = (d0Decorated σ π).out := by
  rcases π with ⟨_ | t, _ | x⟩ <;> rfl

/-- The decorated shape has `σ.squares + 1` squares when the lift sample is fresh and
`σ.squares` otherwise. -/
theorem d0Decorated_squares (σ : BipartiteShape) (π : D0Pattern σ) :
    (d0Decorated σ π).shape.squares = σ.squares + (if π.1 = none then 1 else 0) := by
  rcases π with ⟨_ | t, _ | x⟩ <;> rfl

/-- The decorated shape has `σ.circles + 1` circles when the output circle is fresh and
`σ.circles` otherwise. -/
theorem d0Decorated_circles (σ : BipartiteShape) (π : D0Pattern σ) :
    (d0Decorated σ π).shape.circles = σ.circles + (if π.2 = none then 1 else 0) := by
  rcases π with ⟨_ | t, _ | x⟩ <;> rfl

/-- The decorated matrix of a pattern: the matrix of the decorated shape with the lift factors
`v_{s(t)}(c L) v_{s(t)}(c R)` and the factor `h₂(v_{s(t)}(c a))`. -/
noncomputable def d0Matrix (σ : BipartiteShape) (π : D0Pattern σ) (v : Fin m → Fin d → ℝ) :
    Mat d :=
  (d0Decorated σ π).shape.h2dmatrix (d0Decorated σ π).sq (d0Decorated σ π).out
    (d0Decorated σ π).dec v

/-! ### The pattern expansion -/

/-- The output stage: the output coordinate `i` is a fresh circle or an old one. -/
private theorem sum_output_stage {n : ℕ} (i : Fin d) (L R : Fin n) (x : Fin d → ℝ)
    (W : (Fin n ↪ Fin d) → ℝ) :
    (∑ c : Fin n ↪ Fin d, (sampleHermite d 2).eval (x i) * (x (c L) * x (c R) * W c)) =
      (∑ C : Fin (n + 1) ↪ Fin d, if C 0 = i then
        (sampleHermite d 2).eval (x (C 0)) *
          (x (C L.succ) * x (C R.succ) * W (Fin.Embedding.tail C)) else 0) +
      ∑ y : Fin n, ∑ c : Fin n ↪ Fin d, if c y = i then
        (sampleHermite d 2).eval (x (c y)) * (x (c L) * x (c R) * W c) else 0 :=
  sum_coord_split i (fun i' c => (sampleHermite d 2).eval (x i') * (x (c L) * x (c R) * W c))

theorem d0Matrix_nn (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    d0Matrix σ (none, none) v i i =
      ∑ S : Fin (σ.squares + 1) ↪ Fin m, ∑ C : Fin (σ.circles + 1) ↪ Fin d,
        if C 0 = i then (sampleHermite d 2).eval (v (S 0) (C 0)) *
          (v (S 0) (C σ.left.succ) * v (S 0) (C σ.right.succ) *
            σ.labelingWeight v (Fin.Embedding.tail S) (Fin.Embedding.tail C)) else 0 := by
  show (∑ S : Fin (σ.squares + 1) ↪ Fin m, ∑ C : Fin (σ.circles + 1) ↪ Fin d,
      if C 0 = i ∧ C 0 = i then (sampleHermite d 2).eval (v (S 0) (C 0)) *
        ((∏ t, v (S 0) (C (![σ.left.succ, σ.right.succ] t))) *
          σ.addSquare.addCircle.labelingWeight v S C) else 0) = _
  refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun C _ => ?_))
  simp only [and_self, Fin.prod_univ_two]
  erw [labelingWeight_addCircle, labelingWeight_addSquare]
  rfl

theorem d0Matrix_ns (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    ∑ x : Fin σ.circles, d0Matrix σ (none, some x) v i i =
      ∑ S : Fin (σ.squares + 1) ↪ Fin m, ∑ y : Fin σ.circles, ∑ c : Fin σ.circles ↪ Fin d,
        if c y = i then (sampleHermite d 2).eval (v (S 0) (c y)) *
          (v (S 0) (c σ.left) * v (S 0) (c σ.right) *
            σ.labelingWeight v (Fin.Embedding.tail S) c) else 0 := by
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  show (∑ S : Fin (σ.squares + 1) ↪ Fin m, ∑ c : Fin σ.circles ↪ Fin d,
      if c x = i ∧ c x = i then (sampleHermite d 2).eval (v (S 0) (c x)) *
        ((∏ t, v (S 0) (c (![σ.left, σ.right] t))) * σ.addSquare.labelingWeight v S c)
        else 0) = _
  refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun c _ => ?_))
  simp only [and_self, Fin.prod_univ_two]
  erw [labelingWeight_addSquare]
  rfl

private theorem d0Matrix_sn (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i : Fin d)
    (t : Fin σ.squares) :
    d0Matrix σ (some t, none) v i i =
      ∑ s : Fin σ.squares ↪ Fin m, ∑ C : Fin (σ.circles + 1) ↪ Fin d,
        if C 0 = i then (sampleHermite d 2).eval (v (s t) (C 0)) *
          (v (s t) (C σ.left.succ) * v (s t) (C σ.right.succ) *
            σ.labelingWeight v s (Fin.Embedding.tail C)) else 0 := by
  show (∑ s : Fin σ.squares ↪ Fin m, ∑ C : Fin (σ.circles + 1) ↪ Fin d,
      if C 0 = i ∧ C 0 = i then (sampleHermite d 2).eval (v (s t) (C 0)) *
        ((∏ t', v (s t) (C (![σ.left.succ, σ.right.succ] t'))) *
          σ.addCircle.labelingWeight v s C) else 0) = _
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun C _ => ?_))
  simp only [and_self, Fin.prod_univ_two]
  erw [labelingWeight_addCircle]
  rfl

private theorem d0Matrix_ss (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i : Fin d)
    (t : Fin σ.squares) :
    ∑ x : Fin σ.circles, d0Matrix σ (some t, some x) v i i =
      ∑ s : Fin σ.squares ↪ Fin m, ∑ y : Fin σ.circles, ∑ c : Fin σ.circles ↪ Fin d,
        if c y = i then (sampleHermite d 2).eval (v (s t) (c y)) *
          (v (s t) (c σ.left) * v (s t) (c σ.right) * σ.labelingWeight v s c) else 0 := by
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  show (∑ s : Fin σ.squares ↪ Fin m, ∑ c : Fin σ.circles ↪ Fin d,
      if c x = i ∧ c x = i then (sampleHermite d 2).eval (v (s t) (c x)) *
        ((∏ t', v (s t) (c (![σ.left, σ.right] t'))) * σ.labelingWeight v s c) else 0) = _
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun c _ => ?_))
  simp only [and_self, Fin.prod_univ_two]
  rfl

/-- Off the diagonal every decorated matrix vanishes: its boundary is `(out, out)`. -/
theorem d0Matrix_apply_of_ne (σ : BipartiteShape) (π : D0Pattern σ)
    (v : Fin m → Fin d → ℝ) {i j : Fin d} (hij : i ≠ j) : d0Matrix σ π v i j = 0 := by
  have hLR : (d0Decorated σ π).shape.left = (d0Decorated σ π).shape.right :=
    (d0Decorated_left σ π).trans (d0Decorated_right σ π).symm
  simp only [d0Matrix, h2dmatrix]
  refine Finset.sum_eq_zero (fun s _ => Finset.sum_eq_zero (fun c _ => ?_))
  rw [ite_eq_right_iff]
  rintro ⟨h1, h2⟩
  exact absurd (h1.symm.trans ((congrArg c hLR).trans h2)) hij

/-- **Pattern expansion of `𝒟₀` (exact, any shape).** `Diag(H₂ᵀ L M(σ)) = Σ_π d0Matrix σ π v`,
the sum over all patterns `π` of `σ`. -/
theorem diagonal_closure_eq_patterns (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) :
    Matrix.diagonal ((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ
        constraintMap v (σ.matrix v)) = ∑ π : D0Pattern σ, d0Matrix σ π v := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    have hz : ((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ
        constraintMap v (σ.matrix v)) i =
          ∑ r : Fin m, ∑ s : Fin σ.squares ↪ Fin m, ∑ c : Fin σ.circles ↪ Fin d,
            (sampleHermite d 2).eval (v r i) *
              (v r (c σ.left) * v r (c σ.right) * σ.labelingWeight v s c) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        CompressedLiftGram.centeredSquareCoordinates,
        CompressedLiftGram.RetainedLift.centeredSquareCoordinate_eq_hermite_two,
        WrapProductBridge.constraint_graph_labeling_sum, Finset.mul_sum]
    rw [Matrix.diagonal_apply_eq, hz, sum_sample_split (fun r s => ∑ c : Fin σ.circles ↪ Fin d,
      (sampleHermite d 2).eval (v r i) *
        (v r (c σ.left) * v r (c σ.right) * σ.labelingWeight v s c))]
    simp only [sum_output_stage i σ.left σ.right, Finset.sum_add_distrib]
    rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_option]
    simp only [Fintype.sum_option, Finset.sum_add_distrib]
    rw [d0Matrix_nn, d0Matrix_ns]
    simp only [d0Matrix_sn, d0Matrix_ss]
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact (Finset.sum_eq_zero (fun π _ => d0Matrix_apply_of_ne σ π v hij)).symm

/-! ### The expansion into diagonal Hermite shapes -/

/-- The linearized row of a term: the row of the decorated square after the `h₂` branch `β` at
the output circle and the raise/lower choices `b` at the decorations `L, R`. -/
def d0Row (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    Fin (d0Decorated σ π).shape.circles → ℕ :=
  linIndex 2 (h2Row ((d0Decorated σ π).shape.index (d0Decorated σ π).sq)
    (d0Decorated σ π).out β) (d0Decorated σ π).dec b

/-- At every circle `w` other than the output circle and the decorations `L, R`, the linearized
row is the row of the decorated square: `d0Row σ π β b w` is the index of the decorated shape at
the decorated square and `w`. -/
theorem d0Row_of_ne (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (w : Fin (d0Decorated σ π).shape.circles) (hout : w ≠ (d0Decorated σ π).out)
    (hdec : ∀ t, (d0Decorated σ π).dec t ≠ w) :
    d0Row σ π β b w = (d0Decorated σ π).shape.index (d0Decorated σ π).sq w := by
  rw [d0Row, linIndex_of_forall_ne 2 _ _ b w hdec, h2Row, Function.update_of_ne hout]

/-- The raw term shape: the decorated shape with the linearized row at the decorated square. -/
def d0Raw (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    BipartiteShape :=
  (d0Decorated σ π).shape.setRow (d0Decorated σ π).sq (d0Row σ π β b)

/-- The term shape: the raw term shape with its isolated vertices pruned (`prune`), except its
boundary circle (the output circle), which is kept even when it carries no edge. -/
noncomputable def d0Shape (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : BipartiteShape := (d0Raw σ π β b).prune

/-- The coefficient of a term: the product of the `h₂` branch coefficient `h2Coeff d k β`, with
`k` the index of the decorated square at the output circle, the linearization coefficient of the
decorations `L, R` with the choices `b` on the row after the branch, and the pruning factor of
the raw term shape. -/
noncomputable def d0Coeff (σ : BipartiteShape) (d m : ℕ) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : ℝ :=
  h2Coeff d ((d0Decorated σ π).shape.index (d0Decorated σ π).sq (d0Decorated σ π).out) β *
    linCoeff d 2 (h2Row ((d0Decorated σ π).shape.index (d0Decorated σ π).sq)
      (d0Decorated σ π).out β) (d0Decorated σ π).dec b *
    ((d0Raw σ π β b).pruneFactor d m : ℝ)

/-- **The `𝒟₀` expansion into diagonal Hermite shapes (exact, any shape).**
`Diag(H₂ᵀ L M(σ)) = Σ_{π, β, b} d0Coeff σ d m π β b • M(d0Shape σ π β b)`, over the patterns `π`,
the `h₂` branches `β` and the raise/lower choices `b` of the decorations `L, R`; every term shape
`d0Shape σ π β b` is diagonal (`d0Shape_left_eq_right`). -/
theorem diagonal_closure_eq_terms (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) :
    Matrix.diagonal ((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ
        constraintMap v (σ.matrix v)) =
      ∑ π : D0Pattern σ, ∑ β : Fin 3, ∑ b : Fin 2 → Bool,
        d0Coeff σ d m π β b • (d0Shape σ π β b).matrix v := by
  rw [diagonal_closure_eq_patterns]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  rw [d0Matrix, h2dmatrix_eq_terms]
  refine Finset.sum_congr rfl (fun β _ => Finset.sum_congr rfl (fun b _ => ?_))
  show (_ : ℝ) • (d0Raw σ π β b).matrix v = _
  rw [matrix_eq_prune (d0Raw σ π β b) v, smul_smul]
  rfl

/-- Every raw term shape is diagonal: both boundary circles are the output circle. -/
theorem d0Raw_left_eq_right (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : (d0Raw σ π β b).left = (d0Raw σ π β b).right :=
  (d0Decorated_left σ π).trans (d0Decorated_right σ π).symm

/-- Pruning keeps a diagonal boundary diagonal. -/
private theorem prune_left_eq_right (ρ : BipartiteShape) (h : ρ.left = ρ.right) :
    ρ.prune.left = ρ.prune.right := by
  apply (ρ.keptCircles.orderEmbOfFin rfl).injective
  rw [orderEmbOfFin_keptCircles_prune_left, orderEmbOfFin_keptCircles_prune_right, h]

/-- Every term shape is diagonal. -/
theorem d0Shape_left_eq_right (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : (d0Shape σ π β b).left = (d0Shape σ π β b).right :=
  prune_left_eq_right _ (d0Raw_left_eq_right σ π β b)

/-! ### Decorated-shape facts -/

/-- For admissible `σ`, every square of the decorated shape other than the decorated one is an
old, active square. -/
theorem d0Decorated_square_active (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) :
    ∀ (π : D0Pattern σ) (u : Fin (d0Decorated σ π).shape.squares), u ≠ (d0Decorated σ π).sq →
      ∃ w, (d0Decorated σ π).shape.index u w ≠ 0 := by
  rintro ⟨_ | t, _ | x⟩ u hu
  · obtain ⟨s, rfl⟩ := (Fin.exists_succ_eq (n := σ.squares)).mpr hu
    obtain ⟨c, hc⟩ := hσ.square_active s
    exact ⟨c.succ, hc⟩
  · obtain ⟨s, rfl⟩ := (Fin.exists_succ_eq (n := σ.squares)).mpr hu
    obtain ⟨c, hc⟩ := hσ.square_active s
    exact ⟨c, hc⟩
  · obtain ⟨c, hc⟩ := hσ.square_active u
    exact ⟨c.succ, hc⟩
  · obtain ⟨c, hc⟩ := hσ.square_active u
    exact ⟨c, hc⟩

/-- For admissible `σ`, every circle of the decorated shape other than a fresh output circle is an
old circle: it has an active edge, at an old square when the lift sample is fresh. -/
theorem d0Decorated_exists_index_ne_zero (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) :
    ∀ (π : D0Pattern σ) (w : Fin (d0Decorated σ π).shape.circles),
      (π.2 = none → w ≠ (d0Decorated σ π).out) →
        ∃ u, (d0Decorated σ π).shape.index u w ≠ 0 ∧ (π.1 = none → u ≠ (d0Decorated σ π).sq) := by
  rintro ⟨_ | t, _ | x⟩ w hw
  · obtain ⟨c, rfl⟩ := (Fin.exists_succ_eq (n := σ.circles)).mpr (hw rfl)
    obtain ⟨s, hs⟩ := hσ.circle_active c
    exact ⟨s.succ, hs, fun _ => Fin.succ_ne_zero s⟩
  · obtain ⟨s, hs⟩ := hσ.circle_active w
    exact ⟨s.succ, hs, fun _ => Fin.succ_ne_zero s⟩
  · obtain ⟨c, rfl⟩ := (Fin.exists_succ_eq (n := σ.circles)).mpr (hw rfl)
    obtain ⟨s, hs⟩ := hσ.circle_active c
    exact ⟨s, hs, fun h => by simp at h⟩
  · obtain ⟨s, hs⟩ := hσ.circle_active w
    exact ⟨s, hs, fun h => by simp at h⟩

/-- At the decorated square, the index of `d0Raw` is the linearized row. -/
theorem d0Raw_index_of_eq (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    {u : Fin (d0Raw σ π β b).squares} (h : u = (d0Decorated σ π).sq)
    (w : Fin (d0Raw σ π β b).circles) :
    (d0Raw σ π β b).index u w = d0Row σ π β b w :=
  ite_eq_left h

/-- Off the decorated square, `d0Raw` has the index of the decorated shape. -/
theorem d0Raw_index_of_ne (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (u : Fin (d0Raw σ π β b).squares) (w : Fin (d0Raw σ π β b).circles)
    (h : u ≠ (d0Decorated σ π).sq) :
    (d0Raw σ π β b).index u w = (d0Decorated σ π).shape.index u w :=
  ite_eq_right h

end BetaInsertion

end EllipsoidFitting.Graph

end
