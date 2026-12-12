import proof.wrap_traversal
import proof.lift.pattern_leading
import proof.offdiag_jacobi_series
import proof.lift.pattern_traversal

/-!
# Framed wrap sequences and their forcings as shape combinations

The framed wrap sequence of a framed shape `τ` is `Y₀ = ½(M(τ) + M(τ)ᵀ)`, `Y_k = M(wrap^k τ)`;
it is symmetric and off-diagonal. Its seed forcing `C₀`, its MP forcings `E_{k+1}` and, for a
rooted `τ`, its residual `F₀` are exact finite combinations of shape matrices: the non-leading
pattern terms of `P M(τ)` or `P M(wrap^{k+1} τ)` and the leading-coefficient defects. The terms
inherit traversals from `τ` with boundedly many new exceptional vertices and roots, are admissible
when their coefficient is nonzero (if the valid off-diagonal pattern term shapes are admissible),
and carry total mass `O(d^{-1/2})` relative to `w(τ)`. Weighted families of such sequences combine
linearly into one sequence (`familyWrap`).
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

namespace PatternExpansion

open BipartiteShape WrapTelescope JacobiKernel

variable {d m : ℕ}

/-! ### The framed wrap sequence -/

/-- The framed wrap sequence of `τ`: `Y₀ = ½(M(τ) + M(τ)ᵀ)` and `Y_k = M(wrap^k τ)` for
`k ≥ 1`. -/
noncomputable def framedWrap (v : Fin m → Fin d → ℝ) (τ : FramedShape) : ℕ → Mat d
  | 0 => (1 / 2 : ℝ) • (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ)
  | k + 1 => (FramedShape.stem (k + 1) τ).toShape.matrix v

theorem framedWrap_isSymm (v : Fin m → Fin d → ℝ) (τ : FramedShape) (k : ℕ) :
    (framedWrap v τ k).IsSymm := by
  rcases k with _ | k
  · show ((1 / 2 : ℝ) • (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ)).IsSymm
    exact (Matrix.isSymm_add_transpose_self _).smul _
  · show ((FramedShape.stem k τ).wrap.toShape.matrix v).IsSymm
    exact FramedShape.matrix_isSymm (FramedShape.wrap_boundarySymmetric _) v

/-- Every term of the framed wrap sequence has zero diagonal. -/
private theorem framedWrap_diag (v : Fin m → Fin d → ℝ) (τ : FramedShape) (k : ℕ)
    (i : Fin d) : framedWrap v τ k i i = 0 := by
  rcases k with _ | k
  · show ((1 / 2 : ℝ) • (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ)) i i = 0
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      FramedShape.matrix_diag_eq_zero, add_zero, smul_zero]
  · exact FramedShape.matrix_diag_eq_zero _ v i

theorem framedWrap_offDiag (v : Fin m → Fin d → ℝ) (τ : FramedShape) (k : ℕ) :
    CompressedLiftGram.offdiagProjection d (framedWrap v τ k) = framedWrap v τ k := by
  ext i j
  rw [CompressedLiftGram.offdiagProjection_apply]
  by_cases hij : i = j
  · subst hij
    show (if i = i then 0 else framedWrap v τ k i i) = framedWrap v τ k i i
    rw [ite_eq_left rfl, framedWrap_diag]
  · show (if i = j then 0 else framedWrap v τ k i j) = framedWrap v τ k i j
    rw [ite_eq_right hij]

/-! ### The forcings as shape combinations -/

/-- Coefficients that vanish on `L` and equal `termCoeff` off `L` give the sum of the pattern
terms of `σ` off `L`. -/
private theorem sum_patternTerms_eq_sum_sdiff (σ : BipartiteShape) (v : Fin m → Fin d → ℝ)
    (L : Finset (Pattern σ × (Fin 4 → Bool))) (c : Pattern σ × (Fin 4 → Bool) → ℝ)
    (hc0 : ∀ j ∈ L, c j = 0) (hc : ∀ j ∉ L, c j = termCoeff σ d m j.1 j.2) :
    ∑ j, c j • (termShape σ j.1 j.2).matrix v =
      ∑ j ∈ Finset.univ \ L, termCoeff σ d m j.1 j.2 • (termShape σ j.1 j.2).matrix v := by
  rw [← Finset.sum_sdiff (Finset.subset_univ L),
    Finset.sum_eq_zero (s := L) (fun j hj => by rw [hc0 j hj, zero_smul]), add_zero]
  exact Finset.sum_congr rfl fun j hj => by rw [hc j (Finset.mem_sdiff.mp hj).2]

/-- Terms of `mpForcing k`: the pattern terms of `wrap^{k+1} τ` (zero on the six leading ones)
and the coefficient defects on `wrap^{k+1} τ`, `wrap^k τ`, `(wrap^k τ)ᵀ`. -/
abbrev WrapTerm (τ : FramedShape) (k : ℕ) :=
  (Pattern (FramedShape.stem (k + 1) τ).toShape × (Fin 4 → Bool)) ⊕ Option Bool

/-- The shapes of the terms of `E_{k+1}`: the pattern terms of `wrap^{k+1} τ`, then `wrap^{k+1} τ`,
`wrap^k τ` and `(wrap^k τ)ᵀ`. -/
noncomputable def wrapTermShape (τ : FramedShape) (k : ℕ) : WrapTerm τ k → BipartiteShape
  | .inl j => termShape (FramedShape.stem (k + 1) τ).toShape j.1 j.2
  | .inr none => (FramedShape.stem (k + 1) τ).toShape
  | .inr (some true) => (FramedShape.stem k τ).toShape
  | .inr (some false) => (FramedShape.stem k τ).toShape.transpose

/-- The coefficients of the terms of `E_{k+1}`: `termCoeff` off the six leading terms (zero on
them), then the defects of the two leading coefficients. -/
noncomputable def wrapTermCoeff (τ : FramedShape) (d m : ℕ) (γ : ℝ) (k : ℕ) :
    WrapTerm τ k → ℝ
  | .inl j => if j ∈ wrapLeading (FramedShape.stem k τ) then 0
      else termCoeff (FramedShape.stem (k + 1) τ).toShape d m j.1 j.2
  | .inr none =>
      ((((d - ((FramedShape.stem k τ).interior + 4)).descFactorial 2 : ℕ) : ℝ) +
        2 * ((m - ((FramedShape.stem k τ).squares + 1) : ℕ) : ℝ)) / (d : ℝ) ^ 2 - (1 + γ)
  | .inr (some _) =>
      ((((m - (FramedShape.stem k τ).squares) *
        (d - ((FramedShape.stem k τ).interior + 2)).descFactorial 2 : ℕ) : ℝ) / (d : ℝ) ^ 4) -
          γ / 2

/-- **`E_{k+1}` of a framed wrap sequence as a combination (exact, any framed shape).** It is
the sum of the non-leading pattern terms of `P M(wrap^{k+1} τ)` and of the defects of the
leading coefficients on `M(wrap^{k+1} τ)`, `M(wrap^k τ)` and `M(wrap^k τ)ᵀ`. -/
theorem mpForcing_framedWrap_eq (v : Fin m → Fin d → ℝ) (τ : FramedShape) (γ : ℝ) (k : ℕ) :
    mpForcing v γ (framedWrap v τ) k =
      ∑ j : WrapTerm τ k, wrapTermCoeff τ d m γ k j • (wrapTermShape τ k j).matrix v := by
  -- The identity for `σ = wrap^k τ`, with `wrap^{k+1} τ` written as `wrap σ`.
  have key : ∀ (σ : FramedShape) (Y : ℕ → Mat d), Y (k + 1) = σ.wrap.toShape.matrix v →
      Y (k + 2) = σ.wrap.wrap.toShape.matrix v →
      Y k = (1 / 2 : ℝ) • (σ.toShape.matrix v + (σ.toShape.matrix v)ᵀ) →
      mpForcing v γ Y k =
        ∑ j ∈ Finset.univ \ wrapLeading σ,
            termCoeff σ.wrap.toShape d m j.1 j.2 • (termShape σ.wrap.toShape j.1 j.2).matrix v +
          ((((((d - (σ.interior + 4)).descFactorial 2 : ℕ) : ℝ) +
              2 * ((m - (σ.squares + 1) : ℕ) : ℝ)) / (d : ℝ) ^ 2 - (1 + γ)) •
                σ.wrap.toShape.matrix v +
            ((((((m - σ.squares) * (d - (σ.interior + 2)).descFactorial 2 : ℕ) : ℝ) /
                (d : ℝ) ^ 4) - γ / 2) • σ.toShape.matrix v +
              (((((m - σ.squares) * (d - (σ.interior + 2)).descFactorial 2 : ℕ) : ℝ) /
                (d : ℝ) ^ 4) - γ / 2) • σ.toShape.transpose.matrix v)) := by
    intro σ Y h1 h2 h0
    rw [BipartiteShape.matrix_transpose]
    show offdiagLiftConstraint v (Y (k + 1)) - Y (k + 2) - (1 + γ) • Y (k + 1) - γ • Y k = _
    rw [h1, h2, h0, offdiagLiftConstraint_wrap_eq σ v]
    module
  -- `Y_k = ½(M(wrap^k τ) + M(wrap^k τ)ᵀ)`: by definition at `k = 0`, by symmetry for `k ≥ 1`.
  have h0 : framedWrap v τ k = (1 / 2 : ℝ) • ((FramedShape.stem k τ).toShape.matrix v +
      ((FramedShape.stem k τ).toShape.matrix v)ᵀ) := by
    rcases k with _ | k
    · rfl
    · have hs : ((FramedShape.stem (k + 1) τ).toShape.matrix v)ᵀ =
          (FramedShape.stem (k + 1) τ).toShape.matrix v :=
        (framedWrap_isSymm v τ (k + 1)).eq
      show (FramedShape.stem (k + 1) τ).toShape.matrix v = _
      rw [hs]
      module
  -- The pattern sum, re-indexed by the defeq type `Pattern (wrap (wrap^k τ))`; the leading terms
  -- carry coefficient zero. The `if` inside `wrapTermCoeff` has a classical decidability
  -- instance, so it is only ever eliminated by `ite_eq_left`/`ite_eq_right`.
  have hS : ∑ a : Pattern (FramedShape.stem (k + 1) τ).toShape × (Fin 4 → Bool),
        wrapTermCoeff τ d m γ k (Sum.inl a) • (wrapTermShape τ k (Sum.inl a)).matrix v =
      ∑ j ∈ Finset.univ \ wrapLeading (FramedShape.stem k τ),
        termCoeff (FramedShape.stem k τ).wrap.toShape d m j.1 j.2 •
          (termShape (FramedShape.stem k τ).wrap.toShape j.1 j.2).matrix v :=
    sum_patternTerms_eq_sum_sdiff (FramedShape.stem k τ).wrap.toShape v
      (wrapLeading (FramedShape.stem k τ)) (fun a => wrapTermCoeff τ d m γ k (Sum.inl a))
      (fun _ hj => ite_eq_left hj) (fun _ hj => ite_eq_right hj)
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool, hS]
  exact key (FramedShape.stem k τ) (framedWrap v τ) rfl rfl h0

/-- Terms of `C₀` (type (a)): pattern terms of `τ` off `framedLeading`, defects on `τ`, `τᵀ`. -/
abbrev FreeTerm (τ : FramedShape) := (Pattern τ.toShape × (Fin 4 → Bool)) ⊕ Bool

/-- The shapes of the terms of `C₀`: the pattern terms of `τ`, then `τ` and `τᵀ`. -/
noncomputable def freeTermShape (τ : FramedShape) : FreeTerm τ → BipartiteShape
  | .inl j => termShape τ.toShape j.1 j.2
  | .inr true => τ.toShape
  | .inr false => τ.toShape.transpose

/-- The coefficients of the terms of `C₀`: `termCoeff` off `framedLeading` (zero on it), then the
defect `(m − sq)/d² − γ/2` on `τ` and `τᵀ`. -/
noncomputable def freeTermCoeff (τ : FramedShape) (d m : ℕ) (γ : ℝ) : FreeTerm τ → ℝ
  | .inl j => if j ∈ framedLeading τ then 0 else termCoeff τ.toShape d m j.1 j.2
  | .inr _ => ((m - τ.squares : ℕ) : ℝ) / (d : ℝ) ^ 2 - γ / 2

/-- **`C₀ = P Y₀ − Y₁ − γ Y₀` as a combination (exact, any framed shape).** Since
`P(M(τ)ᵀ) = P(M(τ))`, `C₀` is the sum of the pattern terms of `P M(τ)` off `framedLeading` and
of the defects `(m − sq)/d² − γ/2` on `M(τ)` and `M(τ)ᵀ`. -/
theorem seedForcing_framedWrap_eq (v : Fin m → Fin d → ℝ) (τ : FramedShape) (γ : ℝ) :
    seedForcing v γ (framedWrap v τ) =
      ∑ j : FreeTerm τ, freeTermCoeff τ d m γ j • (freeTermShape τ j).matrix v := by
  have h0 : framedWrap v τ 0 = (1 / 2 : ℝ) • (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) := rfl
  have h1 : framedWrap v τ 1 = τ.wrap.toShape.matrix v := rfl
  have hP : offdiagLiftConstraint v (framedWrap v τ 0) =
      offdiagLiftConstraint v (τ.toShape.matrix v) := by
    rw [h0, map_smul, map_add, HorizontalMPEvolution.offdiagLiftConstraint_transpose_eq]
    module
  have hS : ∑ j : Pattern τ.toShape × (Fin 4 → Bool),
        freeTermCoeff τ d m γ (Sum.inl j) • (freeTermShape τ (Sum.inl j)).matrix v =
      ∑ j ∈ Finset.univ \ framedLeading τ,
        termCoeff τ.toShape d m j.1 j.2 • (termShape τ.toShape j.1 j.2).matrix v :=
    sum_patternTerms_eq_sum_sdiff τ.toShape v (framedLeading τ)
      (fun j => freeTermCoeff τ d m γ (Sum.inl j)) (fun _ hj => ite_eq_left hj)
      (fun _ hj => ite_eq_right hj)
  rw [Fintype.sum_sum_type, hS, Fintype.sum_bool]
  show offdiagLiftConstraint v (framedWrap v τ 0) - framedWrap v τ 1 - γ • framedWrap v τ 0 = _
  rw [hP, h1, h0, offdiagLiftConstraint_framed_eq τ v]
  simp only [freeTermCoeff, freeTermShape, BipartiteShape.matrix_transpose]
  module

/-- Terms of `F₀` (type (b)): pattern terms off `rootedLeading`, the defect on `τ`. -/
abbrev RootTerm (τ : FramedShape) := (Pattern τ.toShape × (Fin 4 → Bool)) ⊕ Unit

/-- The shapes of the terms of `F₀`: the pattern terms of `τ`, then `τ`. -/
noncomputable def rootTermShape (τ : FramedShape) : RootTerm τ → BipartiteShape
  | .inl j => termShape τ.toShape j.1 j.2
  | .inr _ => τ.toShape

/-- The coefficients of the terms of `F₀`: `termCoeff` off `rootedLeading` (zero on it), then the
defect of the merged leading coefficient on `τ`. -/
noncomputable def rootTermCoeff (τ : FramedShape) (t : Fin τ.toShape.squares) (d m : ℕ)
    (γ : ℝ) : RootTerm τ → ℝ
  | .inl j => if j ∈ rootedLeading τ t then 0 else termCoeff τ.toShape d m j.1 j.2
  | .inr _ => ((((d - (τ.interior + 2)).descFactorial 2 : ℕ) : ℝ) +
      2 * ((m - τ.squares : ℕ) : ℝ)) / (d : ℝ) ^ 2 - (1 + γ)

/-- **`F₀ = P Y₀ − Y₁ − (1+γ) Y₀` as a combination (exact, rooted framed shape).** If both
boundary circles are `h₁`-leaves of the square `t`, then `M(τ)` is symmetric, `Y₀ = M(τ)`, and
`F₀` is the sum of the pattern terms of `P M(τ)` off `rootedLeading` and of the defect of the
merged leading coefficient on `M(τ)`. -/
theorem mpResidual_framedWrap_eq (v : Fin m → Fin d → ℝ) (τ : FramedShape)
    (t : Fin τ.toShape.squares)
    (hL : τ.toShape.index t τ.toShape.left = 1) (hR : τ.toShape.index t τ.toShape.right = 1)
    (hu : ∀ u, u ≠ t → τ.toShape.index u τ.toShape.left = 0 ∧
      τ.toShape.index u τ.toShape.right = 0) (γ : ℝ) :
    mpResidual v γ (framedWrap v τ) 0 =
      ∑ j : RootTerm τ, rootTermCoeff τ t d m γ j • (rootTermShape τ j).matrix v := by
  have hsymm : (τ.toShape.matrix v)ᵀ = τ.toShape.matrix v :=
    (matrix_isSymm_of_index_left_eq τ.toShape (fun s => by
      by_cases hs : s = t
      · rw [hs, hL, hR]
      · rw [(hu s hs).1, (hu s hs).2]) v).eq
  have h0 : framedWrap v τ 0 = τ.toShape.matrix v := by
    show (1 / 2 : ℝ) • (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) = τ.toShape.matrix v
    rw [hsymm]
    module
  have h1 : framedWrap v τ 1 = τ.wrap.toShape.matrix v := rfl
  have hS : ∑ j : Pattern τ.toShape × (Fin 4 → Bool),
        rootTermCoeff τ t d m γ (Sum.inl j) • (rootTermShape τ (Sum.inl j)).matrix v =
      ∑ j ∈ Finset.univ \ rootedLeading τ t,
        termCoeff τ.toShape d m j.1 j.2 • (termShape τ.toShape j.1 j.2).matrix v :=
    sum_patternTerms_eq_sum_sdiff τ.toShape v (rootedLeading τ t)
      (fun j => rootTermCoeff τ t d m γ (Sum.inl j)) (fun _ hj => ite_eq_left hj)
      (fun _ hj => ite_eq_right hj)
  rw [Fintype.sum_sum_type, hS, Fintype.sum_unique]
  show offdiagLiftConstraint v (framedWrap v τ 0) - framedWrap v τ 1 -
    (1 + γ) • framedWrap v τ 0 = _
  rw [h1, h0, offdiagLiftConstraint_rooted_eq τ t hL hR hu v]
  simp only [rootTermCoeff, rootTermShape]
  module

/-! ### One term: coefficient and weight -/

/-- The pruned boundary of an off-diagonal term stays off-diagonal. -/
theorem termShape_left_ne_right (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool)
    (hnd : (decorated σ π).shape.left ≠ (decorated σ π).shape.right) :
    (termShape σ π b).left ≠ (termShape σ π b).right := by
  intro h
  apply hnd
  exact (orderEmbOfFin_keptCircles_prune_left (termRaw σ π b)).symm.trans
    ((congrArg ((termRaw σ π b).keptCircles.orderEmbOfFin rfl) h).trans
      (orderEmbOfFin_keptCircles_prune_right (termRaw σ π b)))

/-- **One term: coefficient times weight.** If the term `(π, b)` has `effTwice ≤ e` whenever
it is valid and off-diagonal, then its coefficient `c` satisfies
`|c| w(term) ≤ (I+2)⁴ ((I+4)!)² √(∏_{σ} index!) γ^{(sq σ − 1)/2} d^{e/2}`. -/
theorem termMass_le (σ : BipartiteShape) {I : ℕ} (hI : ∀ u w, σ.index u w ≤ I) {d m : ℕ}
    {γ : ℝ} (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (π : Pattern σ) (b : Fin 4 → Bool) (e : ℤ)
    (he : TermValid σ π b → (decorated σ π).shape.left ≠ (decorated σ π).shape.right →
      effTwice σ π b ≤ e) :
    |termCoeff σ d m π b| * GeometricWord.shapeWeight d γ (termShape σ π b) ≤
      ((I + 2 : ℕ) : ℝ) ^ 4 * (((I + 4).factorial : ℕ) : ℝ) ^ 2 *
        Real.sqrt (GeometricWord.hermiteFactorialWeight σ) *
          γ ^ (((σ.squares : ℝ) - 1) / 2) * (d : ℝ) ^ ((e : ℝ) / 2) := by
  have hx0 : (0 : ℝ) < d := by linarith
  have hB : 0 ≤ ((I + 2 : ℕ) : ℝ) ^ 4 * (((I + 4).factorial : ℕ) : ℝ) ^ 2 *
      Real.sqrt (GeometricWord.hermiteFactorialWeight σ) *
        γ ^ (((σ.squares : ℝ) - 1) / 2) * (d : ℝ) ^ ((e : ℝ) / 2) := by positivity
  by_cases hc0 : termCoeff σ d m π b = 0
  · rw [hc0, abs_zero, zero_mul]
    exact hB
  obtain ⟨hv, hnd⟩ := termValid_and_left_ne_right_of_termCoeff_ne_zero σ π b hc0
  have heff := he hv hnd
  unfold effTwice at heff
  have hsq := termShape_squares σ π b
  have hc := abs_termCoeff_le (d := d) (m := m) σ hI π b
  have hw := termShape_hermiteFactorialWeight_le σ hI π b
  -- the `d`-exponent
  have heR : ((GeometricWord.twiceExponent (termShape σ π b) : ℤ) : ℝ) -
      2 * (lowerings b : ℝ) + 2 * (removedCircles σ π b : ℝ) +
        4 * (removedSquares σ π b : ℝ) ≤ (e : ℝ) := by exact_mod_cast heff
  have hpow : (d : ℝ) ^ removedCircles σ π b * (d : ℝ) ^ (2 * removedSquares σ π b) *
      (d : ℝ) ^ ((GeometricWord.twiceExponent (termShape σ π b) : ℝ) / 2) /
        (d : ℝ) ^ lowerings b ≤ (d : ℝ) ^ ((e : ℝ) / 2) := by
    rw [← Real.rpow_natCast (d : ℝ) (removedCircles σ π b),
      ← Real.rpow_natCast (d : ℝ) (2 * removedSquares σ π b),
      ← Real.rpow_natCast (d : ℝ) (lowerings b), ← Real.rpow_add hx0, ← Real.rpow_add hx0,
      ← Real.rpow_sub hx0]
    apply Real.rpow_le_rpow_of_exponent_le hd
    push_cast
    linarith
  have hm_pow : (m : ℝ) ^ removedSquares σ π b =
      (γ / 2) ^ removedSquares σ π b * (d : ℝ) ^ (2 * removedSquares σ π b) := by
    rw [hm, mul_pow, ← pow_mul]
  have hcx : |termCoeff σ d m π b| *
      (d : ℝ) ^ ((GeometricWord.twiceExponent (termShape σ π b) : ℝ) / 2) ≤
        ((I + 2 : ℕ) : ℝ) ^ 4 * (γ / 2) ^ removedSquares σ π b * (d : ℝ) ^ ((e : ℝ) / 2) := by
    have hX0 : 0 ≤ (d : ℝ) ^ ((GeometricWord.twiceExponent (termShape σ π b) : ℝ) / 2) :=
      Real.rpow_nonneg hx0.le _
    calc |termCoeff σ d m π b| *
          (d : ℝ) ^ ((GeometricWord.twiceExponent (termShape σ π b) : ℝ) / 2)
        ≤ (((I + 2 : ℕ) : ℝ) ^ 4 * (d : ℝ) ^ removedCircles σ π b *
            (m : ℝ) ^ removedSquares σ π b / (d : ℝ) ^ lowerings b) *
            (d : ℝ) ^ ((GeometricWord.twiceExponent (termShape σ π b) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hc hX0
      _ = ((I + 2 : ℕ) : ℝ) ^ 4 * (γ / 2) ^ removedSquares σ π b *
            ((d : ℝ) ^ removedCircles σ π b * (d : ℝ) ^ (2 * removedSquares σ π b) *
            (d : ℝ) ^ ((GeometricWord.twiceExponent (termShape σ π b) : ℝ) / 2) /
              (d : ℝ) ^ lowerings b) := by
          rw [hm_pow]
          ring
      _ ≤ ((I + 2 : ℕ) : ℝ) ^ 4 * (γ / 2) ^ removedSquares σ π b *
            (d : ℝ) ^ ((e : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  -- the `γ`-power
  have hγpow : (γ / 2) ^ removedSquares σ π b * γ ^ (((termShape σ π b).squares : ℝ) / 2) ≤
      γ ^ (((σ.squares : ℝ) - 1) / 2) := by
    have h1 : (γ / 2) ^ removedSquares σ π b ≤ γ ^ ((removedSquares σ π b : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    calc (γ / 2) ^ removedSquares σ π b * γ ^ (((termShape σ π b).squares : ℝ) / 2)
        ≤ γ ^ ((removedSquares σ π b : ℕ) : ℝ) * γ ^ (((termShape σ π b).squares : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = γ ^ ((removedSquares σ π b : ℝ) + ((termShape σ π b).squares : ℝ) / 2) := by
          rw [Real.rpow_add hγ0]
      _ ≤ γ ^ (((σ.squares : ℝ) - 1) / 2) := by
          apply Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1
          have h2 : σ.squares ≤ (termShape σ π b).squares + removedSquares σ π b := by
            rw [hsq]
            exact Nat.le_add_right _ _
          have h3 : (σ.squares : ℝ) ≤ ((termShape σ π b).squares : ℝ) +
              (removedSquares σ π b : ℝ) := by exact_mod_cast h2
          linarith
  -- the Hermite weight
  have hW : Real.sqrt (GeometricWord.hermiteFactorialWeight (termShape σ π b)) ≤
      Real.sqrt (GeometricWord.hermiteFactorialWeight σ) *
        (((I + 4).factorial : ℕ) : ℝ) ^ 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (((I + 4).factorial : ℕ) : ℝ) ^ 2),
      ← Real.sqrt_mul (Nat.cast_nonneg _)]
    apply Real.sqrt_le_sqrt
    have h8 : (GeometricWord.hermiteFactorialWeight (termShape σ π b) : ℝ) ≤
        (GeometricWord.hermiteFactorialWeight σ : ℝ) * (((I + 4).factorial : ℕ) : ℝ) ^ 4 := by
      exact_mod_cast hw
    calc (GeometricWord.hermiteFactorialWeight (termShape σ π b) : ℝ)
        ≤ (GeometricWord.hermiteFactorialWeight σ : ℝ) * (((I + 4).factorial : ℕ) : ℝ) ^ 4 := h8
      _ = (GeometricWord.hermiteFactorialWeight σ : ℝ) *
          ((((I + 4).factorial : ℕ) : ℝ) ^ 2) ^ 2 := by ring
  unfold GeometricWord.shapeWeight
  calc |termCoeff σ d m π b| *
        ((d : ℝ) ^ ((GeometricWord.twiceExponent (termShape σ π b) : ℝ) / 2) *
          (γ ^ (((termShape σ π b).squares : ℝ) / 2) *
            Real.sqrt (GeometricWord.hermiteFactorialWeight (termShape σ π b))))
      = (|termCoeff σ d m π b| *
          (d : ℝ) ^ ((GeometricWord.twiceExponent (termShape σ π b) : ℝ) / 2)) *
          (γ ^ (((termShape σ π b).squares : ℝ) / 2) *
            Real.sqrt (GeometricWord.hermiteFactorialWeight (termShape σ π b))) := by ring
    _ ≤ (((I + 2 : ℕ) : ℝ) ^ 4 * (γ / 2) ^ removedSquares σ π b * (d : ℝ) ^ ((e : ℝ) / 2)) *
          (γ ^ (((termShape σ π b).squares : ℝ) / 2) *
            Real.sqrt (GeometricWord.hermiteFactorialWeight (termShape σ π b))) :=
        mul_le_mul_of_nonneg_right hcx (by positivity)
    _ = ((I + 2 : ℕ) : ℝ) ^ 4 * (d : ℝ) ^ ((e : ℝ) / 2) *
          ((γ / 2) ^ removedSquares σ π b * γ ^ (((termShape σ π b).squares : ℝ) / 2)) *
            Real.sqrt (GeometricWord.hermiteFactorialWeight (termShape σ π b)) := by ring
    _ ≤ ((I + 2 : ℕ) : ℝ) ^ 4 * (d : ℝ) ^ ((e : ℝ) / 2) * γ ^ (((σ.squares : ℝ) - 1) / 2) *
          (Real.sqrt (GeometricWord.hermiteFactorialWeight σ) *
            (((I + 4).factorial : ℕ) : ℝ) ^ 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hγpow (by positivity)) hW
          (Real.sqrt_nonneg _) (by positivity)
    _ = ((I + 2 : ℕ) : ℝ) ^ 4 * (((I + 4).factorial : ℕ) : ℝ) ^ 2 *
          Real.sqrt (GeometricWord.hermiteFactorialWeight σ) *
            γ ^ (((σ.squares : ℝ) - 1) / 2) * (d : ℝ) ^ ((e : ℝ) / 2) := by ring

/-- Bound on the defect of the leading wrap coefficient `c₁ = ((d−a)(d−a−1) + 2(m−s))/d²`: if
`m = γd²/2`, `1/4 ≤ γ`, `1 ≤ N`, `a ≤ 2N`, `s ≤ N` and `300 N ≤ d`, then
`|c₁ − 1 − γ| ≤ 13 N/d`. -/
theorem abs_wrap_coeff_one_sub_le {d m a s : ℕ} {γ N : ℝ}
    (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2) (hγ : 1 / 4 ≤ γ) (hN : 1 ≤ N)
    (ha : (a : ℝ) ≤ 2 * N) (hs : (s : ℝ) ≤ N) (hx : 300 * N ≤ d) :
    |((((d - a).descFactorial 2 : ℕ) : ℝ) + 2 * ((m - s : ℕ) : ℝ)) / (d : ℝ) ^ 2 - (1 + γ)| ≤
      13 * N / d := by
  have hx0 : (0 : ℝ) < d := by linarith
  have hxne : (d : ℝ) ≠ 0 := hx0.ne'
  have hx1 : (1 : ℝ) ≤ d := by linarith
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have had : a ≤ d := by
    have h : (a : ℝ) ≤ d := by linarith
    exact_mod_cast h
  have hdd : (d : ℝ) * 1 ≤ (d : ℝ) * d := mul_le_mul_of_nonneg_left hx1 hx0.le
  have hsm : s ≤ m := by
    have h : (s : ℝ) ≤ m := by
      rw [hm]
      linarith [mul_le_mul_of_nonneg_right hγ (sq_nonneg (d : ℝ))]
    exact_mod_cast h
  have heq : ((((d - a).descFactorial 2 : ℕ) : ℝ) + 2 * ((m - s : ℕ) : ℝ)) / (d : ℝ) ^ 2 -
      (1 + γ) = (-(2 * (a : ℝ) + 1) * d + (a : ℝ) ^ 2 + a - 2 * s) / (d : ℝ) ^ 2 := by
    rw [Nat.cast_descFactorial_two, Nat.cast_sub had, Nat.cast_sub hsm, hm]
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) ^ 2),
    div_le_div_iff₀ (by positivity) hx0]
  have h1 : (a : ℝ) * d ≤ 2 * N * d := mul_le_mul_of_nonneg_right ha hx0.le
  have h2 : (a : ℝ) * a ≤ 2 * N * (2 * N) := mul_le_mul ha ha ha0 (by linarith)
  have h3 : N * (300 * N) ≤ N * d := mul_le_mul_of_nonneg_left hx (by linarith)
  have h5 : 1 * (d : ℝ) ≤ N * d := mul_le_mul_of_nonneg_right hN hx0.le
  have h6 : 0 ≤ (a : ℝ) * d := mul_nonneg ha0 hx0.le
  have h7 : 0 ≤ (a : ℝ) * a := mul_nonneg ha0 ha0
  have hab : |(-(2 * (a : ℝ) + 1) * d + (a : ℝ) ^ 2 + a - 2 * s)| ≤ 13 * N * d := by
    rw [abs_le]
    constructor
    · linarith
    · linarith
  calc |(-(2 * (a : ℝ) + 1) * d + (a : ℝ) ^ 2 + a - 2 * s)| * d ≤ 13 * N * d * d :=
        mul_le_mul_of_nonneg_right hab hx0.le
    _ = 13 * N * (d : ℝ) ^ 2 := by ring

/-- Bound on the defect of the leading inner-pair coefficient `c₂ = (m−s)(d−a)(d−a−1)/d⁴`: if
`m = γd²/2`, `1/4 ≤ γ ≤ 1`, `1 ≤ N`, `a ≤ 2N`, `s ≤ N` and `300 N ≤ d`, then
`|c₂ − γ/2| ≤ 4 N/d`. -/
theorem abs_wrap_coeff_two_sub_le {d m a s : ℕ} {γ N : ℝ}
    (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2) (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 1) (hN : 1 ≤ N)
    (ha : (a : ℝ) ≤ 2 * N) (hs : (s : ℝ) ≤ N) (hx : 300 * N ≤ d) :
    |(((m - s) * (d - a).descFactorial 2 : ℕ) : ℝ) / (d : ℝ) ^ 4 - γ / 2| ≤ 4 * N / d := by
  have hx0 : (0 : ℝ) < d := by linarith
  have hxne : (d : ℝ) ≠ 0 := hx0.ne'
  have hx1 : (1 : ℝ) ≤ d := by linarith
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have haR : (a : ℝ) ≤ d := by linarith
  have had : a ≤ d := by exact_mod_cast haR
  have hdd : (d : ℝ) * 1 ≤ (d : ℝ) * d := mul_le_mul_of_nonneg_left hx1 hx0.le
  have hsm : s ≤ m := by
    have h : (s : ℝ) ≤ m := by
      rw [hm]
      linarith [mul_le_mul_of_nonneg_right hγ (sq_nonneg (d : ℝ))]
    exact_mod_cast h
  have heq : (((m - s) * (d - a).descFactorial 2 : ℕ) : ℝ) / (d : ℝ) ^ 4 - γ / 2 =
      (γ * (d : ℝ) ^ 2 * (((d : ℝ) - a) * ((d : ℝ) - a - 1) - (d : ℝ) ^ 2) -
        2 * (s : ℝ) * (((d : ℝ) - a) * ((d : ℝ) - a - 1))) / (2 * (d : ℝ) ^ 4) := by
    rw [Nat.cast_mul, Nat.cast_descFactorial_two, Nat.cast_sub had, Nat.cast_sub hsm, hm]
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (d : ℝ) ^ 4),
    div_le_div_iff₀ (by positivity) hx0]
  have h1 : (a : ℝ) * d ≤ 2 * N * d := mul_le_mul_of_nonneg_right ha hx0.le
  have h6 : 0 ≤ (a : ℝ) * d := mul_nonneg ha0 hx0.le
  have h7 : 0 ≤ (a : ℝ) * a := mul_nonneg ha0 ha0
  have h8 : (a : ℝ) * a ≤ a * d := mul_le_mul_of_nonneg_left haR ha0
  have hQ0 : 0 ≤ ((d : ℝ) - a) * ((d : ℝ) - a - 1) := mul_nonneg (by linarith) (by linarith)
  have hQ2 : ((d : ℝ) - a) * ((d : ℝ) - a - 1) ≤ (d : ℝ) ^ 2 := by linarith
  have hQ1 : (d : ℝ) ^ 2 - ((d : ℝ) - a) * ((d : ℝ) - a - 1) ≤ (4 * N + 1) * d := by linarith
  have hγd : γ * (d : ℝ) ^ 2 ≤ 1 * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hγ1 (sq_nonneg _)
  have hγd0 : 0 ≤ γ * (d : ℝ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have e1 : γ * (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - ((d : ℝ) - a) * ((d : ℝ) - a - 1)) ≤
      1 * (d : ℝ) ^ 2 * ((4 * N + 1) * d) :=
    mul_le_mul hγd hQ1 (by linarith) (by positivity)
  have e2 : 0 ≤ γ * (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - ((d : ℝ) - a) * ((d : ℝ) - a - 1)) :=
    mul_nonneg hγd0 (by linarith)
  have e3 : (s : ℝ) * (((d : ℝ) - a) * ((d : ℝ) - a - 1)) ≤ N * (d : ℝ) ^ 2 :=
    mul_le_mul hs hQ2 hQ0 (by linarith)
  have e4 : 0 ≤ (s : ℝ) * (((d : ℝ) - a) * ((d : ℝ) - a - 1)) := mul_nonneg hs0 hQ0
  have e5 : N * (d : ℝ) ^ 2 * 1 ≤ N * (d : ℝ) ^ 2 * d :=
    mul_le_mul_of_nonneg_left hx1 (mul_nonneg (by linarith) (sq_nonneg _))
  have e6 : 1 * (d : ℝ) ^ 3 ≤ N * (d : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hN (by positivity)
  have hab : |γ * (d : ℝ) ^ 2 * (((d : ℝ) - a) * ((d : ℝ) - a - 1) - (d : ℝ) ^ 2) -
      2 * (s : ℝ) * (((d : ℝ) - a) * ((d : ℝ) - a - 1))| ≤ 8 * N * (d : ℝ) ^ 3 := by
    rw [abs_le]
    constructor
    · linarith
    · linarith
  calc |γ * (d : ℝ) ^ 2 * (((d : ℝ) - a) * ((d : ℝ) - a - 1) - (d : ℝ) ^ 2) -
      2 * (s : ℝ) * (((d : ℝ) - a) * ((d : ℝ) - a - 1))| * d ≤ 8 * N * (d : ℝ) ^ 3 * d :=
        mul_le_mul_of_nonneg_right hab hx0.le
    _ = 4 * N * (2 * (d : ℝ) ^ 4) := by ring

/-! ### Relative masses of the term families -/

/-- `1 ≤ (I+2)⁴ ((I+4)!)²`. -/
private theorem one_le_add_two_pow_four_mul_factorial_sq (I : ℕ) :
    (1 : ℝ) ≤ ((I + 2 : ℕ) : ℝ) ^ 4 * (((I + 4).factorial : ℕ) : ℝ) ^ 2 :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Nat.one_le_cast.mpr (by omega)))
    (one_le_pow₀ (Nat.one_le_cast.mpr (Nat.factorial_pos _)))

/-- A coefficient `|c| ≤ A/d` is at most `A d^{-1/2}` for `d ≥ 1`. -/
private theorem abs_le_mul_rpow_neg_half {d : ℕ} {c A : ℝ} (hd : 1 ≤ (d : ℝ)) (hA : 0 ≤ A)
    (hc : |c| ≤ A / d) : |c| ≤ A * (d : ℝ) ^ (-1 / 2 : ℝ) := by
  refine hc.trans ?_
  rw [div_eq_mul_inv, ← Real.rpow_neg_one]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)) hA

/-- **One second-order term.** If `effTwice ≤ 2e(σ) − 1` whenever the term is valid and
off-diagonal, then `|c| w(term) ≤ 2 K_I d^{-1/2} w(σ)` with `K_I = (I+2)⁴ ((I+4)!)²`. -/
private theorem patternTerm_mass_le (σ : BipartiteShape) {I : ℕ}
    (hI : ∀ u w, σ.index u w ≤ I) {d m : ℕ} {γ : ℝ} (hd : 1 ≤ (d : ℝ))
    (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2) (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 1)
    (π : Pattern σ) (b : Fin 4 → Bool)
    (he : TermValid σ π b → (decorated σ π).shape.left ≠ (decorated σ π).shape.right →
      effTwice σ π b ≤ GeometricWord.twiceExponent σ - 1) :
    |termCoeff σ d m π b| * GeometricWord.shapeWeight d γ (termShape σ π b) ≤
      2 * (((I + 2 : ℕ) : ℝ) ^ 4 * (((I + 4).factorial : ℕ) : ℝ) ^ 2) *
        (d : ℝ) ^ (-1 / 2 : ℝ) * GeometricWord.shapeWeight d γ σ := by
  have hγ0 : 0 < γ := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  refine (termMass_le σ hI hd hm hγ0 hγ1 π b (GeometricWord.twiceExponent σ - 1) he).trans ?_
  have hγs : γ ^ (((σ.squares : ℝ) - 1) / 2) * Real.sqrt γ = γ ^ ((σ.squares : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hγ0]
    congr 1
    ring
  have hds : (d : ℝ) ^ (((GeometricWord.twiceExponent σ - 1 : ℤ) : ℝ) / 2) =
      (d : ℝ) ^ ((GeometricWord.twiceExponent σ : ℝ) / 2) * (d : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_add hd0]
    congr 1
    push_cast
    ring
  have hsq : 1 / 2 ≤ Real.sqrt γ := by
    have h0 := Real.sqrt_nonneg γ
    have h1 := Real.sq_sqrt hγ0.le
    nlinarith
  have hG : 0 ≤ γ ^ (((σ.squares : ℝ) - 1) / 2) := Real.rpow_nonneg hγ0.le _
  have hP : 0 ≤ ((I + 2 : ℕ) : ℝ) ^ 4 * (((I + 4).factorial : ℕ) : ℝ) ^ 2 *
      Real.sqrt (GeometricWord.hermiteFactorialWeight σ) * γ ^ (((σ.squares : ℝ) - 1) / 2) *
      ((d : ℝ) ^ ((GeometricWord.twiceExponent σ : ℝ) / 2) * (d : ℝ) ^ (-1 / 2 : ℝ)) :=
    mul_nonneg (mul_nonneg (by positivity) hG) (by positivity)
  rw [hds, GeometricWord.shapeWeight, ← hγs]
  nlinarith [mul_le_mul_of_nonneg_left hsq hP]

/-- **Counting.** There are `(sq+1)(c+1)²` patterns and `2⁴` sign vectors, so a sum over the
pattern terms of `σ` of summands `≤ B` is at most `16 S C² B` when `sq + 1 ≤ S`, `c + 1 ≤ C`. -/
private theorem sum_patternTerms_le (σ : BipartiteShape) {S C : ℝ}
    (hS : (σ.squares : ℝ) + 1 ≤ S) (hC : (σ.circles : ℝ) + 1 ≤ C)
    (f : Pattern σ × (Fin 4 → Bool) → ℝ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ j, f j ≤ B) :
    ∑ j, f j ≤ 16 * S * C ^ 2 * B := by
  have hS0 : (0 : ℝ) ≤ S := by linarith [(Nat.cast_nonneg σ.squares : (0 : ℝ) ≤ σ.squares)]
  have h0 : (0 : ℝ) ≤ (σ.circles : ℝ) + 1 := by positivity
  have h3 := mul_le_mul hS (mul_le_mul hC hC h0 (h0.trans hC)) (by positivity) hS0
  have hc : (Fintype.card (Pattern σ × (Fin 4 → Bool)) : ℝ) ≤ 16 * S * C ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool]
    push_cast
    nlinarith [h3]
  calc ∑ j, f j ≤ ∑ _j : Pattern σ × (Fin 4 → Bool), B := Finset.sum_le_sum fun j _ => hf j
    _ = (Fintype.card (Pattern σ × (Fin 4 → Bool)) : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 16 * S * C ^ 2 * B := mul_le_mul_of_nonneg_right hc hB

/-- **Pattern terms off the leading ones.** Let `L` contain every leading valid off-diagonal
term of an admissible `σ`, and let the coefficients `c` vanish on `L` and equal `termCoeff` off
`L`. Then the pattern terms of `P M(σ)` have total mass `≤ 16 S C² · 2 K_I d^{-1/2} w(σ)`
(`K_I = (I+2)⁴ ((I+4)!)²`, `sq(σ) + 1 ≤ S`, `circles(σ) + 1 ≤ C`). -/
private theorem patternTerms_mass_le (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    {I : ℕ} (hI : ∀ u w, σ.index u w ≤ I) {S C : ℝ} (hS : (σ.squares : ℝ) + 1 ≤ S)
    (hC : (σ.circles : ℝ) + 1 ≤ C) {d m : ℕ} {γ : ℝ} (hd : 1 ≤ (d : ℝ))
    (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2) (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 1)
    (L : Finset (Pattern σ × (Fin 4 → Bool)))
    (hL : ∀ π b, TermValid σ π b → (decorated σ π).shape.left ≠ (decorated σ π).shape.right →
      IsLeading σ π b → (π, b) ∈ L)
    (c : Pattern σ × (Fin 4 → Bool) → ℝ) (hc0 : ∀ j ∈ L, c j = 0)
    (hc : ∀ j ∉ L, c j = termCoeff σ d m j.1 j.2) :
    ∑ j, |c j| * GeometricWord.shapeWeight d γ (termShape σ j.1 j.2) ≤
      16 * S * C ^ 2 * (2 * (((I + 2 : ℕ) : ℝ) ^ 4 * (((I + 4).factorial : ℕ) : ℝ) ^ 2) *
        (d : ℝ) ^ (-1 / 2 : ℝ) * GeometricWord.shapeWeight d γ σ) := by
  have hγ0 : 0 < γ := by linarith
  have hW := GeometricWord.shapeWeight_nonneg d hγ0.le σ
  have hB : 0 ≤ 2 * (((I + 2 : ℕ) : ℝ) ^ 4 * (((I + 4).factorial : ℕ) : ℝ) ^ 2) *
      (d : ℝ) ^ (-1 / 2 : ℝ) * GeometricWord.shapeWeight d γ σ := by positivity
  refine sum_patternTerms_le σ hS hC _ hB fun j => ?_
  by_cases hmem : j ∈ L
  · rw [hc0 j hmem, abs_zero, zero_mul]
    exact hB
  · rw [hc j hmem]
    exact patternTerm_mass_le σ hI hd hm hγ hγ1 j.1 j.2 fun hv hnd =>
      effTwice_le_of_not_leading σ hσ j.1 j.2 hv fun h => hmem (hL j.1 j.2 hv hnd h)

/-- `w(wrap^j τ) = γ^{j/2} w(τ) ≤ γ^{k/2} w(τ)` for `k ≤ j` and `γ ≤ 1`. -/
private theorem shapeWeight_stem_le {d : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (τ : FramedShape) {j k : ℕ} (hjk : k ≤ j) :
    GeometricWord.shapeWeight d γ (FramedShape.stem j τ).toShape ≤
      γ ^ ((k : ℝ) / 2) * GeometricWord.shapeWeight d γ τ.toShape := by
  rw [FramedShape.shapeWeight_stem d j hγ0 τ]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1 ?_)
    (GeometricWord.shapeWeight_nonneg d hγ0.le τ.toShape)
  have : (k : ℝ) ≤ j := by exact_mod_cast hjk
  linarith

/-- A coefficient defect `|c| ≤ B N / d` on a wrap `wrap^j τ`, `j ≥ k`, costs at most
`B N³ γ^{k/2} d^{-1/2} w(τ)`. -/
private theorem abs_mul_shapeWeight_stem_le {d : ℕ} {γ c N B : ℝ} (j k : ℕ) (τ : FramedShape)
    (hd : 1 ≤ (d : ℝ)) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hN : 1 ≤ N) (hjk : k ≤ j) (hB : 0 ≤ B)
    (hc : |c| ≤ B * N / d) :
    |c| * GeometricWord.shapeWeight d γ (FramedShape.stem j τ).toShape ≤
      B * N ^ 3 * (γ ^ ((k : ℝ) / 2) * (d : ℝ) ^ (-1 / 2 : ℝ) *
        GeometricWord.shapeWeight d γ τ.toShape) := by
  have hN0 : 0 ≤ N := by linarith
  have hD : 0 ≤ (d : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hN3 : N ≤ N ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hN0 hN0) (sub_nonneg.mpr hN),
      mul_nonneg hN0 (sub_nonneg.mpr hN)]
  have hc' : |c| ≤ B * N ^ 3 * (d : ℝ) ^ (-1 / 2 : ℝ) :=
    (abs_le_mul_rpow_neg_half hd (mul_nonneg hB hN0) hc).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN3 hB) hD)
  calc |c| * GeometricWord.shapeWeight d γ (FramedShape.stem j τ).toShape
      ≤ (B * N ^ 3 * (d : ℝ) ^ (-1 / 2 : ℝ)) *
          (γ ^ ((k : ℝ) / 2) * GeometricWord.shapeWeight d γ τ.toShape) :=
        mul_le_mul hc' (shapeWeight_stem_le hγ0 hγ1 τ hjk)
          (GeometricWord.shapeWeight_nonneg d hγ0.le _) (by positivity)
    _ = B * N ^ 3 * (γ ^ ((k : ℝ) / 2) * (d : ℝ) ^ (-1 / 2 : ℝ) *
        GeometricWord.shapeWeight d γ τ.toShape) := by ring

/-- If `S ≤ 288 K N³ X`, `t₀ ≤ 13 N³ X` and `t₁, t₂ ≤ 4 N³ X` with `K, N ≥ 1` and `X ≥ 0`, then
`S + t₀ + t₁ + t₂ ≤ 310 K N³ X` (the pattern terms and the three defects of `E_{k+1}`). -/
private theorem add_add_add_le_mul_pow_three {S t0 t1 t2 K N X : ℝ} (hK : 1 ≤ K) (hN : 1 ≤ N)
    (hX : 0 ≤ X) (hS : S ≤ 288 * K * N ^ 3 * X) (h0 : t0 ≤ 13 * N ^ 3 * X)
    (h1 : t1 ≤ 4 * N ^ 3 * X) (h2 : t2 ≤ 4 * N ^ 3 * X) :
    S + (t0 + (t1 + t2)) ≤ 310 * K * N ^ 3 * X := by
  have e0 : 0 ≤ N ^ 3 * X := mul_nonneg (pow_nonneg (by linarith) 3) hX
  have e1 : 1 * (N ^ 3 * X) ≤ K * (N ^ 3 * X) := mul_le_mul_of_nonneg_right hK e0
  linarith

/-- **Mass of `E_{k+1}`** of the framed wrap sequence of an admissible framed shape:
`≲ (n+k+1)³ γ^{k/2} d^{-1/2} w(τ)`. The non-leading pattern terms lose a factor `d^{-1/2}`
against `w(wrap^{k+1} τ) = γ^{(k+1)/2} w(τ)`, and the coefficient defects are
`O((n+k+1)/d)`. -/
theorem wrapTerm_mass_le (I : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {d m : ℕ} {γ : ℝ} (τ : FramedShape)
    (k n : ℕ), GeometricWord.Admissible τ.toShape → (∀ s c, τ.toShape.index s c ≤ I) →
    τ.squares + (τ.interior + 2) ≤ n →
    (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 → C * ((n : ℝ) + k + 1) ≤ d →
    ∑ j : WrapTerm τ k, |wrapTermCoeff τ d m γ k j| *
        GeometricWord.shapeWeight d γ (wrapTermShape τ k j) ≤
      C * ((n : ℝ) + k + 1) ^ 3 * γ ^ ((k : ℝ) / 2) * (d : ℝ) ^ (-1 / 2 : ℝ) *
        GeometricWord.shapeWeight d γ τ.toShape := by
  have hK1 := one_le_add_two_pow_four_mul_factorial_sq (I + 1)
  refine ⟨310 * (((I + 1 + 2 : ℕ) : ℝ) ^ 4 * (((I + 1 + 4).factorial : ℕ) : ℝ) ^ 2),
    by positivity, ?_⟩
  intro d m γ τ k n hτ hI hn hcal hγ hγ1 hd
  have hN1 : (1 : ℝ) ≤ (n : ℝ) + k + 1 := by linarith
  have hx : 300 * ((n : ℝ) + k + 1) ≤ d := by
    have h := mul_le_mul_of_nonneg_right hK1 (by linarith : (0 : ℝ) ≤ 310 * ((n : ℝ) + k + 1))
    linarith
  have hx1 : (1 : ℝ) ≤ d := by linarith
  have hx0 : (0 : ℝ) < d := by linarith
  have hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2 := (div_eq_iff (pow_pos hx0 2).ne').mp hcal
  have hγ0 : 0 < γ := by linarith
  have hγ1' : γ ≤ 1 := by linarith
  have hW0 := GeometricWord.shapeWeight_nonneg d hγ0.le τ.toShape
  have hX0 : 0 ≤ γ ^ ((k : ℝ) / 2) * (d : ℝ) ^ (-1 / 2 : ℝ) *
      GeometricWord.shapeWeight d γ τ.toShape := by positivity
  -- the pattern terms of `P M(wrap^{k+1} τ)` off the six leading ones
  have hσ : GeometricWord.Admissible (FramedShape.stem (k + 1) τ).toShape :=
    FramedShape.admissible_stem (k + 1) hτ
  have hI' : ∀ u w, (FramedShape.stem (k + 1) τ).toShape.index u w ≤ I + 1 := fun u w =>
    (FramedShape.index_stem_le (k + 1) τ hI u w).trans (max_le (by omega) (by omega))
  have hsq : ((FramedShape.stem (k + 1) τ).toShape.squares : ℝ) + 1 ≤ (n : ℝ) + k + 1 := by
    have h : (FramedShape.stem (k + 1) τ).toShape.squares + 1 ≤ n + k + 1 := by
      rw [FramedShape.toShape_squares, FramedShape.stem_squares]
      omega
    exact_mod_cast h
  have hci : ((FramedShape.stem (k + 1) τ).toShape.circles : ℝ) + 1 ≤
      3 * ((n : ℝ) + k + 1) := by
    have h : (FramedShape.stem (k + 1) τ).toShape.circles + 1 ≤ 3 * (n + k + 1) := by
      rw [FramedShape.toShape_circles, FramedShape.stem_interior]
      omega
    exact_mod_cast h
  have hS : ∑ a : Pattern (FramedShape.stem (k + 1) τ).toShape × (Fin 4 → Bool),
      |wrapTermCoeff τ d m γ k (Sum.inl a)| *
        GeometricWord.shapeWeight d γ (wrapTermShape τ k (Sum.inl a)) ≤
      288 * (((I + 1 + 2 : ℕ) : ℝ) ^ 4 * (((I + 1 + 4).factorial : ℕ) : ℝ) ^ 2) *
        ((n : ℝ) + k + 1) ^ 3 * (γ ^ ((k : ℝ) / 2) * (d : ℝ) ^ (-1 / 2 : ℝ) *
          GeometricWord.shapeWeight d γ τ.toShape) := by
    refine (patternTerms_mass_le _ hσ hI' hsq hci hx1 hm hγ hγ1'
      (wrapLeading (FramedShape.stem k τ))
      (fun π b hv _ h => (isLeading_wrap_iff (FramedShape.stem k τ) hσ π b hv).mp h)
      (fun a => wrapTermCoeff τ d m γ k (Sum.inl a)) (fun _ hj => ite_eq_left hj)
      (fun _ hj => ite_eq_right hj)).trans ?_
    calc _ = 288 * (((I + 1 + 2 : ℕ) : ℝ) ^ 4 * (((I + 1 + 4).factorial : ℕ) : ℝ) ^ 2) *
          ((n : ℝ) + k + 1) ^ 3 * (d : ℝ) ^ (-1 / 2 : ℝ) *
            GeometricWord.shapeWeight d γ (FramedShape.stem (k + 1) τ).toShape := by ring
      _ ≤ 288 * (((I + 1 + 2 : ℕ) : ℝ) ^ 4 * (((I + 1 + 4).factorial : ℕ) : ℝ) ^ 2) *
          ((n : ℝ) + k + 1) ^ 3 * (d : ℝ) ^ (-1 / 2 : ℝ) *
            (γ ^ ((k : ℝ) / 2) * GeometricWord.shapeWeight d γ τ.toShape) :=
        mul_le_mul_of_nonneg_left (shapeWeight_stem_le hγ0 hγ1' τ (Nat.le_succ k))
          (by positivity)
      _ = _ := by ring
  -- the coefficient defects on `M(wrap^{k+1} τ)`, `M(wrap^k τ)` and `M(wrap^k τ)ᵀ`
  have ha1 : (((FramedShape.stem k τ).interior + 4 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) + k + 1) := by
    have h : (FramedShape.stem k τ).interior + 4 ≤ 2 * (n + k + 1) := by
      rw [FramedShape.stem_interior]
      omega
    exact_mod_cast h
  have hs1 : (((FramedShape.stem k τ).squares + 1 : ℕ) : ℝ) ≤ (n : ℝ) + k + 1 := by
    have h : (FramedShape.stem k τ).squares + 1 ≤ n + k + 1 := by
      rw [FramedShape.stem_squares]
      omega
    exact_mod_cast h
  have ha2 : (((FramedShape.stem k τ).interior + 2 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) + k + 1) := by
    have h : (FramedShape.stem k τ).interior + 2 ≤ 2 * (n + k + 1) := by
      rw [FramedShape.stem_interior]
      omega
    exact_mod_cast h
  have hs2 : (((FramedShape.stem k τ).squares : ℕ) : ℝ) ≤ (n : ℝ) + k + 1 := by
    have h : (FramedShape.stem k τ).squares ≤ n + k + 1 := by
      rw [FramedShape.stem_squares]
      omega
    exact_mod_cast h
  have hnone : |wrapTermCoeff τ d m γ k (Sum.inr none)| *
      GeometricWord.shapeWeight d γ (wrapTermShape τ k (Sum.inr none)) ≤
        13 * ((n : ℝ) + k + 1) ^ 3 * (γ ^ ((k : ℝ) / 2) * (d : ℝ) ^ (-1 / 2 : ℝ) *
          GeometricWord.shapeWeight d γ τ.toShape) :=
    abs_mul_shapeWeight_stem_le (k + 1) k τ hx1 hγ0 hγ1' hN1 (Nat.le_succ k) (by norm_num)
      (abs_wrap_coeff_one_sub_le hm hγ hN1 ha1 hs1 hx)
  have hsome : ∀ c : Bool, |wrapTermCoeff τ d m γ k (Sum.inr (some c))| *
      GeometricWord.shapeWeight d γ (wrapTermShape τ k (Sum.inr (some c))) ≤
        4 * ((n : ℝ) + k + 1) ^ 3 * (γ ^ ((k : ℝ) / 2) * (d : ℝ) ^ (-1 / 2 : ℝ) *
          GeometricWord.shapeWeight d γ τ.toShape) := by
    intro c
    have key := abs_mul_shapeWeight_stem_le k k τ hx1 hγ0 hγ1' hN1 le_rfl (by norm_num)
      (abs_wrap_coeff_two_sub_le hm hγ hγ1' hN1 ha2 hs2 hx)
    cases c
    · exact key
    · exact key
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool]
  refine (add_add_add_le_mul_pow_three hK1 hN1 hX0 hS hnone (hsome true) (hsome false)).trans
    (le_of_eq ?_)
  ring

/-- The free defect `(m − S)/d² − γ/2 = −S/d²` is at most `(n+1)/d` in absolute value. -/
private theorem abs_free_coeff_sub_le {d m S n : ℕ} {γ : ℝ}
    (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2) (hγ : 1 / 4 ≤ γ) (hS : S ≤ n)
    (hx : 8 * ((n : ℝ) + 1) ≤ d) :
    |((m - S : ℕ) : ℝ) / (d : ℝ) ^ 2 - γ / 2| ≤ ((n : ℝ) + 1) / d := by
  have hx0 : (0 : ℝ) < d := by linarith
  have hxne : (d : ℝ) ≠ 0 := hx0.ne'
  have hSn : (S : ℝ) ≤ n := by exact_mod_cast hS
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have hSm : S ≤ m := by
    have h : (S : ℝ) ≤ m := by
      rw [hm]
      nlinarith [mul_nonneg (sub_nonneg.mpr hγ) (sq_nonneg (d : ℝ)),
        mul_nonneg hx0.le (by linarith : (0 : ℝ) ≤ (d : ℝ) - 8)]
    exact_mod_cast h
  have heq : ((m - S : ℕ) : ℝ) / (d : ℝ) ^ 2 - γ / 2 = -(S : ℝ) / (d : ℝ) ^ 2 := by
    rw [Nat.cast_sub hSm, hm]
    field_simp
    ring
  rw [heq, abs_div, abs_neg, abs_of_nonneg hS0,
    abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) ^ 2), div_le_div_iff₀ (by positivity) hx0]
  nlinarith [mul_le_mul_of_nonneg_right (show (S : ℝ) ≤ (n : ℝ) + 1 by linarith) hx0.le,
    mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
      (mul_nonneg hx0.le (by linarith : (0 : ℝ) ≤ (d : ℝ) - 1))]

/-- If `P ≤ 16 N · N² · 2 K D w` and `T ≤ c N D w` with `K, N ≥ 1`, `c, D, w ≥ 0` and
`(32 + c) K ≤ C`, then `P + T ≤ C N³ D w` (the pattern terms and the defects of `C₀` or `F₀`). -/
private theorem add_le_mul_pow_three {P T K N c C D w : ℝ} (hK : 1 ≤ K) (hN : 1 ≤ N)
    (hD : 0 ≤ D) (hw : 0 ≤ w) (hc : 0 ≤ c) (hC : (32 + c) * K ≤ C)
    (hP : P ≤ 16 * N * N ^ 2 * (2 * K * D * w)) (hT : T ≤ c * N * D * w) :
    P + T ≤ C * N ^ 3 * D * w := by
  have hDw : 0 ≤ D * w := mul_nonneg hD hw
  have hX : 0 ≤ N ^ 3 * (D * w) := mul_nonneg (pow_nonneg (by linarith) 3) hDw
  have e1 : N * (D * w) ≤ N ^ 3 * (D * w) :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hN (by norm_num)) hDw
  have e2 : c * (N * (D * w)) ≤ c * (K * (N ^ 3 * (D * w))) :=
    mul_le_mul_of_nonneg_left (e1.trans (le_mul_of_one_le_left hX hK)) hc
  have e3 : (32 + c) * K * (N ^ 3 * (D * w)) ≤ C * (N ^ 3 * (D * w)) :=
    mul_le_mul_of_nonneg_right hC hX
  linarith

/-- **Mass of `C₀`** of a non-rooted admissible framed shape: `≲ (n+1)³ d^{-1/2} w(τ)`. -/
theorem freeTerm_mass_le (I : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {d m : ℕ} {γ : ℝ} (τ : FramedShape)
    (n : ℕ), GeometricWord.Admissible τ.toShape →
    (∀ t, τ.toShape.index t τ.toShape.left = 1 → τ.toShape.index t τ.toShape.right = 1 →
      ∃ u, u ≠ t ∧ (τ.toShape.index u τ.toShape.left ≠ 0 ∨
        τ.toShape.index u τ.toShape.right ≠ 0)) →
    (∀ s c, τ.toShape.index s c ≤ I) → τ.squares + (τ.interior + 2) ≤ n →
    (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 → C * ((n : ℝ) + 1) ≤ d →
    ∑ j : FreeTerm τ, |freeTermCoeff τ d m γ j| *
        GeometricWord.shapeWeight d γ (freeTermShape τ j) ≤
      C * ((n : ℝ) + 1) ^ 3 * (d : ℝ) ^ (-1 / 2 : ℝ) * GeometricWord.shapeWeight d γ τ.toShape := by
  have hK1 := one_le_add_two_pow_four_mul_factorial_sq I
  refine ⟨40 * (((I + 2 : ℕ) : ℝ) ^ 4 * (((I + 4).factorial : ℕ) : ℝ) ^ 2), by linarith, ?_⟩
  intro d m γ τ n hτ hroot hI hn hcal hγ hγ1 hd
  have hx8 : 8 * ((n : ℝ) + 1) ≤ d := by
    have h := mul_le_mul_of_nonneg_right hK1 (by positivity : (0 : ℝ) ≤ 40 * ((n : ℝ) + 1))
    linarith
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hx0 : (0 : ℝ) < d := by linarith
  have hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2 := (div_eq_iff (pow_pos hx0 2).ne').mp hcal
  have hγ0 : 0 < γ := by linarith
  have hγ1' : γ ≤ 1 := by linarith
  have hW := GeometricWord.shapeWeight_nonneg d hγ0.le τ.toShape
  have hD : 0 ≤ (d : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  -- the pattern terms off `framedLeading` are second order
  have hP := patternTerms_mass_le τ.toShape hτ hI (S := (n : ℝ) + 1) (C := (n : ℝ) + 1)
    (by exact_mod_cast (by omega : τ.squares + 1 ≤ n + 1))
    (by exact_mod_cast (by omega : τ.interior + 2 + 1 ≤ n + 1)) hd1 hm hγ hγ1' (framedLeading τ)
    (fun π b hv _ h => (isLeading_framed_iff τ hτ hroot π b hv).mp h)
    (fun j => freeTermCoeff τ d m γ (Sum.inl j)) (fun _ hj => ite_eq_left hj)
    (fun _ hj => ite_eq_right hj)
  -- the two coefficient defects `−sq/d²` on `M(τ)` and `M(τ)ᵀ`
  have hc : |((m - τ.squares : ℕ) : ℝ) / (d : ℝ) ^ 2 - γ / 2| ≤
      ((n : ℝ) + 1) * (d : ℝ) ^ (-1 / 2 : ℝ) :=
    abs_le_mul_rpow_neg_half hd1 (by positivity)
      (abs_free_coeff_sub_le hm hγ (show τ.squares ≤ n by omega) hx8)
  have hinr : ∀ b : Bool, |freeTermCoeff τ d m γ (Sum.inr b)| *
      GeometricWord.shapeWeight d γ (freeTermShape τ (Sum.inr b)) ≤
      ((n : ℝ) + 1) * (d : ℝ) ^ (-1 / 2 : ℝ) * GeometricWord.shapeWeight d γ τ.toShape := by
    intro b
    cases b
    · show |((m - τ.squares : ℕ) : ℝ) / (d : ℝ) ^ 2 - γ / 2| *
          GeometricWord.shapeWeight d γ τ.toShape.transpose ≤ _
      rw [GeometricWord.shapeWeight_transpose]
      exact mul_le_mul_of_nonneg_right hc hW
    · show |((m - τ.squares : ℕ) : ℝ) / (d : ℝ) ^ 2 - γ / 2| *
          GeometricWord.shapeWeight d γ τ.toShape ≤ _
      exact mul_le_mul_of_nonneg_right hc hW
  have hT : ∑ b : Bool, |freeTermCoeff τ d m γ (Sum.inr b)| *
      GeometricWord.shapeWeight d γ (freeTermShape τ (Sum.inr b)) ≤
      2 * ((n : ℝ) + 1) * (d : ℝ) ^ (-1 / 2 : ℝ) * GeometricWord.shapeWeight d γ τ.toShape := by
    rw [Fintype.sum_bool]
    linarith [hinr true, hinr false]
  rw [Fintype.sum_sum_type]
  exact add_le_mul_pow_three hK1 (by linarith) hD hW (by norm_num) (by linarith) hP hT

/-- **Mass of `F₀`** of a rooted admissible framed shape without an inner pair:
`≲ (n+1)³ d^{-1/2} w(τ)`. -/
theorem rootTerm_mass_le (I : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {d m : ℕ} {γ : ℝ} (τ : FramedShape)
    (t : Fin τ.toShape.squares) (n : ℕ), GeometricWord.Admissible τ.toShape →
    τ.toShape.index t τ.toShape.left = 1 → τ.toShape.index t τ.toShape.right = 1 →
    (∀ u, u ≠ t → τ.toShape.index u τ.toShape.left = 0 ∧
      τ.toShape.index u τ.toShape.right = 0) →
    ((∑ w, τ.toShape.index t w) ≠ 4 ∨ ∃ w, 1 < τ.toShape.index t w) →
    (∀ s c, τ.toShape.index s c ≤ I) → τ.squares + (τ.interior + 2) ≤ n →
    (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 → C * ((n : ℝ) + 1) ≤ d →
    ∑ j : RootTerm τ, |rootTermCoeff τ t d m γ j| *
        GeometricWord.shapeWeight d γ (rootTermShape τ j) ≤
      C * ((n : ℝ) + 1) ^ 3 * (d : ℝ) ^ (-1 / 2 : ℝ) * GeometricWord.shapeWeight d γ τ.toShape := by
  have hK1 := one_le_add_two_pow_four_mul_factorial_sq I
  refine ⟨300 * (((I + 2 : ℕ) : ℝ) ^ 4 * (((I + 4).factorial : ℕ) : ℝ) ^ 2), by linarith, ?_⟩
  intro d m γ τ t n hτ hL hR hu hinner hI hn hcal hγ hγ1 hd
  have hN1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hx : 300 * ((n : ℝ) + 1) ≤ d := by
    have h := mul_le_mul_of_nonneg_right hK1 (by positivity : (0 : ℝ) ≤ 300 * ((n : ℝ) + 1))
    linarith
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hx0 : (0 : ℝ) < d := by linarith
  have hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2 := (div_eq_iff (pow_pos hx0 2).ne').mp hcal
  have hγ0 : 0 < γ := by linarith
  have hγ1' : γ ≤ 1 := by linarith
  have hW := GeometricWord.shapeWeight_nonneg d hγ0.le τ.toShape
  have hD : 0 ≤ (d : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  -- the pattern terms off `rootedLeading` are second order (when valid and off-diagonal)
  have hP := patternTerms_mass_le τ.toShape hτ hI (S := (n : ℝ) + 1) (C := (n : ℝ) + 1)
    (by exact_mod_cast (by omega : τ.squares + 1 ≤ n + 1))
    (by exact_mod_cast (by omega : τ.interior + 2 + 1 ≤ n + 1)) hd1 hm hγ hγ1'
    (rootedLeading τ t)
    (fun π b hv hnd h => (isLeading_rooted_iff τ hτ t hL hR hu hinner π b hv hnd).mp h)
    (fun j => rootTermCoeff τ t d m γ (Sum.inl j)) (fun _ hj => ite_eq_left hj)
    (fun _ hj => ite_eq_right hj)
  -- the merged coefficient defect, `abs_wrap_coeff_one_sub_le` at `a = c(τ)`, `s = sq(τ)`
  have ha : ((τ.interior + 2 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
    exact_mod_cast (by omega : τ.interior + 2 ≤ 2 * (n + 1))
  have hs : (τ.squares : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : τ.squares ≤ n + 1)
  have hc : |((((d - (τ.interior + 2)).descFactorial 2 : ℕ) : ℝ) +
      2 * ((m - τ.squares : ℕ) : ℝ)) / (d : ℝ) ^ 2 - (1 + γ)| ≤
      13 * ((n : ℝ) + 1) * (d : ℝ) ^ (-1 / 2 : ℝ) :=
    abs_le_mul_rpow_neg_half hd1 (by positivity) (abs_wrap_coeff_one_sub_le hm hγ hN1 ha hs hx)
  have hT : ∑ u : Unit, |rootTermCoeff τ t d m γ (Sum.inr u)| *
      GeometricWord.shapeWeight d γ (rootTermShape τ (Sum.inr u)) ≤
      13 * ((n : ℝ) + 1) * (d : ℝ) ^ (-1 / 2 : ℝ) * GeometricWord.shapeWeight d γ τ.toShape := by
    rw [Fintype.sum_unique]
    show |((((d - (τ.interior + 2)).descFactorial 2 : ℕ) : ℝ) +
        2 * ((m - τ.squares : ℕ) : ℝ)) / (d : ℝ) ^ 2 - (1 + γ)| *
          GeometricWord.shapeWeight d γ τ.toShape ≤ _
    exact mul_le_mul_of_nonneg_right hc hW
  rw [Fintype.sum_sum_type]
  exact add_le_mul_pow_three hK1 hN1 hD hW (by norm_num) (by linarith) hP hT

/-! ### Traversals and admissibility of the term shapes -/

/-- Traversals of the terms of `E_{k+1}` from a traversal of `τ`. -/
noncomputable def wrapTermTraversal (τ : FramedShape) (T : GeometricWord.Traversal τ.toShape)
    (k : ℕ) : ∀ j : WrapTerm τ k, GeometricWord.Traversal (wrapTermShape τ k j)
  | .inl j => termTraversal _ (GeometricWord.stemTraversal τ T (k + 1)) j.1 j.2
  | .inr none => GeometricWord.stemTraversal τ T (k + 1)
  | .inr (some true) => GeometricWord.stemTraversal τ T k
  | .inr (some false) => (GeometricWord.stemTraversal τ T k).transpose

/-- The term traversals of `E_{k+1}` have at most seven more exceptional vertices than `T`:
two from the wraps and five from the pattern term. -/
theorem wrapTermTraversal_exceptionalCount_le (τ : FramedShape)
    (T : GeometricWord.Traversal τ.toShape) (k : ℕ) (j : WrapTerm τ k) :
    (wrapTermTraversal τ T k j).exceptionalCount ≤ T.exceptionalCount + 7 := by
  have h1 := GeometricWord.stemTraversal_exceptionalCount_le τ T (k + 1)
  have h0 := GeometricWord.stemTraversal_exceptionalCount_le τ T k
  match j with
  | .inl j =>
    exact (termTraversal_exceptionalCount_le _ (GeometricWord.stemTraversal τ T (k + 1)) j.1
      j.2).trans (by omega)
  | .inr none => exact h1.trans (by omega)
  | .inr (some true) => exact h0.trans (by omega)
  | .inr (some false) =>
    show (GeometricWord.stemTraversal τ T k).transpose.exceptionalCount ≤ _
    rw [GeometricWord.Traversal.exceptionalCount_transpose]
    exact h0.trans (by omega)

/-- The term traversals of `E_{k+1}` have at most eight more roots than `T` (wraps add
none). -/
theorem wrapTermTraversal_roots_card_le (τ : FramedShape) (T : GeometricWord.Traversal τ.toShape)
    (k : ℕ) (j : WrapTerm τ k) : (wrapTermTraversal τ T k j).roots.card ≤ T.roots.card + 8 := by
  have h1 := GeometricWord.stemTraversal_roots_card_le τ T (k + 1)
  have h0 := GeometricWord.stemTraversal_roots_card_le τ T k
  match j with
  | .inl j =>
    exact (termTraversal_roots_card_le _ (GeometricWord.stemTraversal τ T (k + 1)) j.1
      j.2).trans (by omega)
  | .inr none => exact h1.trans (by omega)
  | .inr (some true) => exact h0.trans (by omega)
  | .inr (some false) =>
    show (GeometricWord.stemTraversal τ T k).transpose.roots.card ≤ _
    exact h0.trans (by omega)

/-- If `τ` is admissible and every valid off-diagonal pattern term of `wrap^{k+1} τ` has an
admissible shape, then the terms of `E_{k+1}` with a nonzero coefficient are admissible: such
pattern terms are valid and off-diagonal, and the defect shapes are wraps of `τ` and a
transpose of one. -/
theorem wrapTermShape_admissible {d m : ℕ} {γ : ℝ} (τ : FramedShape)
    (hτ : GeometricWord.Admissible τ.toShape) (k : ℕ)
    (hterm : ∀ (π : Pattern (FramedShape.stem (k + 1) τ).toShape) (b : Fin 4 → Bool),
      TermValid _ π b → (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
      GeometricWord.Admissible (termShape (FramedShape.stem (k + 1) τ).toShape π b))
    (j : WrapTerm τ k) (hj : wrapTermCoeff τ d m γ k j ≠ 0) :
    GeometricWord.Admissible (wrapTermShape τ k j) := by
  match j, hj with
  | .inl j, hj =>
    have hc : termCoeff (FramedShape.stem (k + 1) τ).toShape d m j.1 j.2 ≠ 0 := fun h0 =>
      hj (by simp only [wrapTermCoeff, h0, ite_self])
    have hvd := termValid_and_left_ne_right_of_termCoeff_ne_zero _ _ _ hc
    exact hterm j.1 j.2 hvd.1 hvd.2
  | .inr none, _ => exact FramedShape.admissible_stem (k + 1) hτ
  | .inr (some true), _ => exact FramedShape.admissible_stem k hτ
  | .inr (some false), _ =>
    exact GeometricWord.admissible_transpose (FramedShape.admissible_stem k hτ)

/-- Traversals of the terms of `C₀` (type (a)). -/
noncomputable def freeTermTraversal (τ : FramedShape) (T : GeometricWord.Traversal τ.toShape) :
    ∀ j : FreeTerm τ, GeometricWord.Traversal (freeTermShape τ j)
  | .inl j => termTraversal _ T j.1 j.2
  | .inr true => T
  | .inr false => T.transpose

theorem freeTermTraversal_exceptionalCount_le (τ : FramedShape)
    (T : GeometricWord.Traversal τ.toShape) (j : FreeTerm τ) :
    (freeTermTraversal τ T j).exceptionalCount ≤ T.exceptionalCount + 5 := by
  match j with
  | .inl j => exact termTraversal_exceptionalCount_le _ T j.1 j.2
  | .inr true => exact Nat.le_add_right _ _
  | .inr false =>
    show T.transpose.exceptionalCount ≤ _
    rw [GeometricWord.Traversal.exceptionalCount_transpose]
    exact Nat.le_add_right _ _

theorem freeTermTraversal_roots_card_le (τ : FramedShape) (T : GeometricWord.Traversal τ.toShape)
    (j : FreeTerm τ) : (freeTermTraversal τ T j).roots.card ≤ T.roots.card + 8 := by
  match j with
  | .inl j => exact termTraversal_roots_card_le _ T j.1 j.2
  | .inr true => exact Nat.le_add_right _ _
  | .inr false => exact Nat.le_add_right T.roots.card 8

theorem freeTermShape_admissible {d m : ℕ} {γ : ℝ} (τ : FramedShape)
    (hτ : GeometricWord.Admissible τ.toShape)
    (hterm : ∀ (π : Pattern τ.toShape) (b : Fin 4 → Bool), TermValid _ π b →
      (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
      GeometricWord.Admissible (termShape τ.toShape π b))
    (j : FreeTerm τ) (hj : freeTermCoeff τ d m γ j ≠ 0) :
    GeometricWord.Admissible (freeTermShape τ j) := by
  match j, hj with
  | .inl j, hj =>
    have hc : termCoeff τ.toShape d m j.1 j.2 ≠ 0 := fun h0 =>
      hj (by simp only [freeTermCoeff, h0, ite_self])
    have hvd := termValid_and_left_ne_right_of_termCoeff_ne_zero _ _ _ hc
    exact hterm j.1 j.2 hvd.1 hvd.2
  | .inr true, _ => exact hτ
  | .inr false, _ => exact GeometricWord.admissible_transpose hτ

/-- Traversals of the terms of `F₀` (type (b)). -/
noncomputable def rootTermTraversal (τ : FramedShape) (T : GeometricWord.Traversal τ.toShape) :
    ∀ j : RootTerm τ, GeometricWord.Traversal (rootTermShape τ j)
  | .inl j => termTraversal _ T j.1 j.2
  | .inr _ => T

theorem rootTermTraversal_exceptionalCount_le (τ : FramedShape)
    (T : GeometricWord.Traversal τ.toShape) (j : RootTerm τ) :
    (rootTermTraversal τ T j).exceptionalCount ≤ T.exceptionalCount + 5 := by
  match j with
  | .inl j => exact termTraversal_exceptionalCount_le _ T j.1 j.2
  | .inr _ => exact Nat.le_add_right _ _

theorem rootTermTraversal_roots_card_le (τ : FramedShape) (T : GeometricWord.Traversal τ.toShape)
    (j : RootTerm τ) : (rootTermTraversal τ T j).roots.card ≤ T.roots.card + 8 := by
  match j with
  | .inl j => exact termTraversal_roots_card_le _ T j.1 j.2
  | .inr _ => exact Nat.le_add_right _ _

theorem rootTermShape_admissible {d m : ℕ} {γ : ℝ} (τ : FramedShape) (t : Fin τ.toShape.squares)
    (hτ : GeometricWord.Admissible τ.toShape)
    (hterm : ∀ (π : Pattern τ.toShape) (b : Fin 4 → Bool), TermValid _ π b →
      (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
      GeometricWord.Admissible (termShape τ.toShape π b))
    (j : RootTerm τ) (hj : rootTermCoeff τ t d m γ j ≠ 0) :
    GeometricWord.Admissible (rootTermShape τ j) := by
  match j, hj with
  | .inl j, hj =>
    have hc : termCoeff τ.toShape d m j.1 j.2 ≠ 0 := fun h0 =>
      hj (by simp only [rootTermCoeff, h0, ite_self])
    have hvd := termValid_and_left_ne_right_of_termCoeff_ne_zero _ _ _ hc
    exact hterm j.1 j.2 hvd.1 hvd.2
  | .inr _, _ => exact hτ

/-! ### Weighted families of framed wrap sequences -/

/-- A weighted finite family of framed wrap sequences, as one sequence (all identities are
linear in the sequence). -/
noncomputable def familyWrap {ι : Type*} [Fintype ι] (v : Fin m → Fin d → ℝ)
    (τ : ι → FramedShape) (c : ι → ℝ) : ℕ → Mat d :=
  fun k => ∑ i, c i • framedWrap v (τ i) k

theorem familyWrap_isSymm {ι : Type*} [Fintype ι] (v : Fin m → Fin d → ℝ)
    (τ : ι → FramedShape) (c : ι → ℝ) (k : ℕ) : (familyWrap v τ c k).IsSymm := by
  show (∑ i, c i • framedWrap v (τ i) k)ᵀ = ∑ i, c i • framedWrap v (τ i) k
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.transpose_smul, (framedWrap_isSymm v (τ i) k).eq]

theorem familyWrap_offDiag {ι : Type*} [Fintype ι] (v : Fin m → Fin d → ℝ)
    (τ : ι → FramedShape) (c : ι → ℝ) (k : ℕ) :
    CompressedLiftGram.offdiagProjection d (familyWrap v τ c k) = familyWrap v τ c k := by
  show CompressedLiftGram.offdiagProjection d (∑ i, c i • framedWrap v (τ i) k) =
    ∑ i, c i • framedWrap v (τ i) k
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, framedWrap_offDiag]

/-! The forcings and residuals of a family sequence are the weighted sums of those of its
members. -/

theorem seedForcing_familyWrap {ι : Type*} [Fintype ι] (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (τ : ι → FramedShape) (c : ι → ℝ) :
    seedForcing v γ (familyWrap v τ c) = ∑ i, c i • seedForcing v γ (framedWrap v (τ i)) := by
  simp only [seedForcing, familyWrap, map_sum, map_smul]
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_sub, smul_sub, smul_comm γ (c i)]

theorem mpForcing_familyWrap {ι : Type*} [Fintype ι] (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (τ : ι → FramedShape) (c : ι → ℝ) (k : ℕ) :
    mpForcing v γ (familyWrap v τ c) k = ∑ i, c i • mpForcing v γ (framedWrap v (τ i)) k := by
  simp only [mpForcing, familyWrap, map_sum, map_smul]
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_sub, smul_sub, smul_sub, smul_comm γ (c i), smul_comm (1 + γ) (c i)]

theorem mpResidual_familyWrap {ι : Type*} [Fintype ι] (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (τ : ι → FramedShape) (c : ι → ℝ) (k : ℕ) :
    mpResidual v γ (familyWrap v τ c) k = ∑ i, c i • mpResidual v γ (framedWrap v (τ i)) k := by
  rcases k with _ | k
  · simp only [mpResidual, familyWrap, map_sum, map_smul]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_sub, smul_sub, smul_comm (1 + γ) (c i)]
  · exact mpForcing_familyWrap v γ τ c k

end PatternExpansion

end EllipsoidFitting.Graph
