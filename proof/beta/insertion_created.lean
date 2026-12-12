import proof.vertical.long_single_created

/-!
# The created family as an input of the insertion stage `𝒟₀`

For samples `v : Fin m → Fin d → ℝ` the insertion stage is `𝒟₀ X = Diag(H₂ᵀ L X)`, with
`H₂ = CompressedLiftGram.centeredSquareCoordinates v` and `L = constraintMap v`. A framed shape `τ`
has the matrix `M(τ) = τ.toShape.matrix v`, the weight `w(τ) = shapeWeight d γ τ.toShape` and the
doubled `d`-exponent `2e(τ) = twiceExponent τ.toShape`; `w` and `e` are used for bipartite shapes
as well. `L` and `R` also denote the left and right boundary circles of the shape at hand.

**Created terms.** A created term `(x, y, b)` of a framed shape `τ` (`SingleCreatedIndex τ`) is
the term of the lift pattern `(none, some x, y)` of `τ.toShape` with the raise/lower choices
`b : Fin 4 → Bool` (`true` for a raise), with the coefficient `termCoeff` and the shape
`termShape`: a fresh square gets the decorations `x`, `y`, `L`, `R`, where `L`, `R` are the
boundary circles of `τ` and `y = none` stands for a fresh circle `z`; its zero row is raised or
lowered by one at each decoration in turn, the new boundary is `(x, y)`, and the isolated vertices
other than the new boundary circles are pruned. The term is a *single hit* if `y = none` and a
*double hit* if `y = some y'`. It is *retained* if it is neither of the two leading boundary pairs
`(L, some R, b₀)`, `(R, some L, b₀)` with `b₀ = ![true, true, false, false]`
(`singleCreatedTerms`), and *active* if it is moreover valid (no lowering at a zero entry,
`TermValid`) and its new boundary circles are distinct (`singleCreatedActiveTerms`).

**The family.** For a source combination `H : FramedCombination` and `T : ℕ`, an index
`p = (j, τ, (x, y, b)) : SignedCreatedIndex H T` consists of a stem length `j ≤ T`, a source `τ`
in the support of `H` and an active created term `(x, y, b)` of `stem j τ` (`FramedShape.stem`,
`j` wraps of `τ`). It has the framed term `τ_p = signedCreatedFrame H T p` (the created term,
renumbered canonically), the coefficient `c_p = signedCreatedCoefficient H T d m p` and the factor
`f_p = signedCreatedFactor H T p = 12ⁿ`, where `τ` has `n` vertices. The insertion stage is
applied to `W_K(𝒦) = Σ_{k ≤ K} (k + 1)(−1)^k 𝒦_k` (`JacobiKernel.weightedSeries 𝒦 K`) for the
wrapped family `𝒦 = familyWrap v (signedCreatedFrame H T) (signedCreatedCoefficient H T d m)`,
whose terms are `𝒦_k = Σ_p c_p framedWrap v τ_p k`. Here `framedWrap v τ_p k` is `M(stem k τ_p)`
for `k ≥ 1` and `½(M(τ_p) + M(τ_p)ᵀ)` for `k = 0`, on which `𝒟₀` acts as on `M(τ_p)`
(`L(Xᵀ) = L(X)`). This file proves the conditions (H\*) and (Hncl) of the `𝒟₀` order rules for
these inputs and bounds the mass of the double hits by `d⁻¹`.

* (H\*) "no zeroable row": a square whose row is odd at both boundary circles and vanishes outside
  them and one more circle `c` has row sum `≥ 6`.
  - **Wraps** `k ≥ 1` (`stem_succ_row_sum_ge_six`): the outer square of `stem k τ`, for any
    framed `τ`, has the index-one neighbors `2, 3` off the boundary, and no other square meets
    the boundary.
  - **Single hits** `y = none` (`signedCreatedFrame_row_sum_ge_six`): an old square has index `0`
    at the fresh right boundary circle `z`; the fresh square has the zero row plus `±1` at each of
    the decorations `x, z, L, R`, so it has the two neighbors `L, R` off the boundary `{x, z}`
    when `x ∉ {L, R}`, and the even entry `1 ± 1` at its left boundary circle `x` when
    `x ∈ {L, R}`.
* (Hncl) "no square is the only neighbor of both boundary circles": for every square `u`, some
  square `u' ≠ u` has a nonzero entry at a boundary circle. For the **double hits** `y = some y'`
  of proper horizontal sources (`signedCreatedFrame_noCommonLeaf`): for the fresh square, an old
  square meets `x`, since the stems of the sources are admissible; for an old square, the fresh
  square meets `x` or `y'`, since a fresh row vanishing at both vanishes everywhere and makes
  `(x, some y', b)` a leading boundary pair, which the created family excludes.
* **Masses.** Let `HorizontalBudget H Dv A`, `1 ≤ d`, `m = γd²/2` and `0 < γ ≤ 1`. The whole
  family has the mass `Σ_p |c_p| w(τ_p) f_p ≤ A 16^{Dv} (Dv + T + 3)³ createdMassConstant d^{-1/2}`
  (`signedCreated_mass_le`). A retained double hit is two half-orders below its source
  (`doubleCreated_effTwice_eq`), so the double hits alone carry the mass
  `A 16^{Dv} (Dv + T + 3)³ createdMassConstant d⁻¹` (`signedDouble_mass_le`).

The conditions on the created hits are proved on the raw term shape `termRaw` and transported along
`prune` (removed vertices carry only zero entries, the boundary is kept) and along the framed
renumbering `toFramedIso` (an isomorphism keeps the entries and the boundary).
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion ProperRecursion OriginalEstimatesProof
  HorizontalSpaceSupport GeometricWord GeometricWord.BranchWeighted

variable {d m : ℕ}

/-! ## Double hits: the order and the mass -/

/-- **A retained double hit is two half-orders below its source.** For admissible `τ`, a valid
retained double hit `(x, some y, b)` of `τ` has `effTwice = 2e(τ) − 2`. -/
theorem doubleCreated_effTwice_eq (τ : FramedShape) (hσ : GeometricWord.Admissible τ.toShape)
    (x y : Fin τ.toShape.circles) (b : Fin 4 → Bool)
    (hp : (x, some y, b) ∈ singleCreatedTerms τ)
    (hv : TermValid τ.toShape (none, some x, some y) b) :
    effTwice τ.toShape (none, some x, some y) b = twiceExponent τ.toShape - 2 := by
  rw [effTwice_eq τ.toShape _ b hv]
  have hrc := removedCircles_eq_zero τ.toShape hσ (none, some x, some y) b rfl
  have hnl := singleCreated_not_leading τ hσ (x, some y, b) hp hv
  have hrs1 : removedSquares τ.toShape (none, some x, some y) b ≠ 1 := fun h =>
    hnl (Or.inr (Or.inl ⟨rfl, by simp, by simp, h⟩))
  have hrs := removedSquares_le_one τ.toShape hσ (none, some x, some y) b
  have hf : freshWeight (σ := τ.toShape) (none, some x, some y) = 2 := rfl
  omega

/-- **The `d⁻¹` mass of one retained double hit.** Let `τ` be admissible with `e(τ) = 0`, `s`
squares and indices `≤ I`, and let `1 ≤ d`, `m = γd²/2` and `0 < γ ≤ 1`. A retained double hit
`(x, some y, b)` of `τ` with coefficient `c` and shape `ρ` has
`|c| w(ρ) ≤ (I + 2)⁴ ((I + 4)!)² √(hermiteFactorialWeight τ.toShape) γ^{(s − 1)/2} d⁻¹`. -/
theorem doubleCreated_termMass_le (τ : FramedShape) (hσ : GeometricWord.Admissible τ.toShape)
    (hbal : twiceExponent τ.toShape = 0) {I : ℕ}
    (hI : ∀ u w, τ.toShape.index u w ≤ I) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (x y : Fin τ.toShape.circles) (b : Fin 4 → Bool)
    (hp : (x, some y, b) ∈ singleCreatedTerms τ) :
    |termCoeff τ.toShape d m (none, some x, some y) b| *
      shapeWeight d γ (termShape τ.toShape (none, some x, some y) b) ≤
        ((I + 2 : ℕ) : ℝ)^4 * (((I + 4).factorial : ℕ) : ℝ)^2 *
          Real.sqrt (hermiteFactorialWeight τ.toShape) *
            γ ^ (((τ.toShape.squares : ℝ) - 1) / 2) * (d : ℝ) ^ (-(1 : ℝ)) := by
  apply (termMass_le τ.toShape hI hd hm hγ0 hγ1 _ _ (-2) ?_).trans_eq
  · norm_num
  · intro hv _
    have h := doubleCreated_effTwice_eq τ hσ x y b hp hv
    rw [hbal] at h
    omega

/-- **The framed `d⁻¹` mass of one retained double hit.** Let `τ` be admissible with `e(τ) = 0`,
`s` squares and indices `≤ I`, and let `1 ≤ d`, `m = γd²/2` and `0 < γ ≤ 1`. A retained double
hit `p` of `τ` with coefficient `c`, renumbered canonically to `τ' = singleCreatedFramed τ p` and
with the factor two of the symmetrization, has
`|2c| w(τ') ≤ 2 (I + 2)⁴ ((I + 4)!)² √(hermiteFactorialWeight τ.toShape) γ^{(s − 1)/2} d⁻¹`. -/
theorem doubleCreated_framedMass_le (τ : FramedShape) (hσ : GeometricWord.Admissible τ.toShape)
    (hbal : twiceExponent τ.toShape = 0) {I : ℕ}
    (hI : ∀ u w, τ.toShape.index u w ≤ I) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (p : SingleCreatedIndex τ) (hp : p ∈ singleCreatedTerms τ) (hdouble : p.2.1 ≠ none) :
    |2 * termCoeff τ.toShape d m (none, some p.1, p.2.1) p.2.2| *
      shapeWeight d γ (singleCreatedFramed τ p).toShape ≤
        2 * (((I + 2 : ℕ) : ℝ)^4 * (((I + 4).factorial : ℕ) : ℝ)^2 *
          Real.sqrt (hermiteFactorialWeight τ.toShape) *
            γ ^ (((τ.toShape.squares : ℝ) - 1) / 2) * (d : ℝ) ^ (-(1 : ℝ))) := by
  rcases p with ⟨x, _ | y, b⟩
  · exact (hdouble rfl).elim
  by_cases hc : termCoeff τ.toShape d m (none, some x, some y) b = 0
  · change |2 * termCoeff τ.toShape d m (none, some x, some y) b| * _ ≤ _
    rw [hc, mul_zero, abs_zero, zero_mul]
    positivity
  · obtain ⟨_, hnd⟩ := termValid_and_left_ne_right_of_termCoeff_ne_zero
      τ.toShape (none, some x, some y) b hc
    have hiso := ((termShape τ.toShape (none, some x, some y) b).toFramedIso
      (termShape_left_ne_right τ.toShape (none, some x, some y) b hnd)).shapeWeight_eq d γ
    change |2 * termCoeff τ.toShape d m (none, some x, some y) b| *
      shapeWeight d γ (termShape τ.toShape (none, some x, some y) b).toFramed.toShape ≤ _
    rw [hiso, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (doubleCreated_termMass_le τ hσ hbal hI hd hm hγ0 hγ1 x y b hp) (by norm_num)

/-- **One source and one stem: the double hits carry a `d⁻¹` mass.** Let `τ` be a proper
horizontal shape with `n ≤ Dv` vertices, and let `j ≤ T`, `1 ≤ d`, `m = γd²/2` and
`0 < γ ≤ 1`. The active double hits `q` of `stem j τ`, with coefficients `c_q` and framed terms
`ρ_q = singleCreatedFramed (stem j τ) q`, satisfy
`Σ_q |2c_q| w(ρ_q) 12ⁿ ≤ createdMassConstant 16^{Dv} (Dv + T + 3)² d⁻¹`. -/
theorem activeDouble_stem_mass_le (τ : FramedShape) (hτ : ProperHorizontalShape τ)
    (Dv T j : ℕ) (hsize : τ.toShape.vertexCount ≤ Dv) (hj : j ≤ T) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ)^2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑ p ∈ (singleCreatedActiveTerms (FramedShape.stem j τ)).filter (fun p => p.2.1 ≠ none),
      |2 * termCoeff (FramedShape.stem j τ).toShape d m (none, some p.1, p.2.1) p.2.2| *
        (shapeWeight d γ (singleCreatedFramed (FramedShape.stem j τ) p).toShape *
          (12 : ℝ)^τ.toShape.vertexCount)) ≤
      createdMassConstant * 16^Dv * (Dv + T + 3 : ℝ)^2 * (d : ℝ)^(-(1 : ℝ)) := by
  have hadm := FramedShape.admissible_stem j hτ.admissible
  have hbal : twiceExponent (FramedShape.stem j τ).toShape = 0 := by
    rw [FramedShape.twiceExponent_stem, hτ.twiceExponent]
  have hI := FramedShape.stem_boundedIndex j hτ.boundedIndex
  have hrow := InitialWrapHermite.degreeFourRows_of_horizontalShape hτ
  let K : ℝ := ((2 + 2 : ℕ) : ℝ)^4 * (((2 + 4).factorial : ℕ) : ℝ)^2 *
    Real.sqrt (hermiteFactorialWeight (FramedShape.stem j τ).toShape) *
      γ ^ ((((FramedShape.stem j τ).toShape.squares : ℝ) - 1) / 2) * (d : ℝ) ^ (-(1 : ℝ))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hterm : ∀ p ∈ (singleCreatedActiveTerms (FramedShape.stem j τ)).filter
      (fun p => p.2.1 ≠ none),
      |2 * termCoeff (FramedShape.stem j τ).toShape d m (none, some p.1, p.2.1) p.2.2| *
        shapeWeight d γ (singleCreatedFramed (FramedShape.stem j τ) p).toShape ≤ 2 * K := by
    intro p hp
    obtain ⟨hpa, hpd⟩ := Finset.mem_filter.mp hp
    exact doubleCreated_framedMass_le (FramedShape.stem j τ) hadm hbal (I := 2)
      (fun u w => hI u.val w.val) hd hm hγ0 hγ1 p
      (Finset.filter_subset _ _ hpa) hpd
  have hcard : (((singleCreatedActiveTerms (FramedShape.stem j τ)).filter
      (fun p => p.2.1 ≠ none)).card : ℝ) ≤
      16 * ((FramedShape.stem j τ).toShape.circles : ℝ) *
        ((FramedShape.stem j τ).toShape.circles + 1) := by
    have hsub : singleCreatedActiveTerms (FramedShape.stem j τ) ⊆
        singleCreatedTerms (FramedShape.stem j τ) := Finset.filter_subset _ _
    have h1 := (Finset.card_le_card ((Finset.filter_subset
      (fun p : SingleCreatedIndex (FramedShape.stem j τ) => p.2.1 ≠ none) _).trans hsub)).trans
        (singleCreatedTerms_card_le (FramedShape.stem j τ))
    exact_mod_cast h1
  have hsum : (∑ p ∈ (singleCreatedActiveTerms (FramedShape.stem j τ)).filter
      (fun p => p.2.1 ≠ none),
      |2 * termCoeff (FramedShape.stem j τ).toShape d m (none, some p.1, p.2.1) p.2.2| *
        shapeWeight d γ (singleCreatedFramed (FramedShape.stem j τ) p).toShape) ≤
      (16 * ((FramedShape.stem j τ).toShape.circles : ℝ) *
        ((FramedShape.stem j τ).toShape.circles + 1)) * (2 * K) := by
    calc _ ≤ ∑ p ∈ (singleCreatedActiveTerms (FramedShape.stem j τ)).filter
          (fun p => p.2.1 ≠ none), 2 * K := Finset.sum_le_sum hterm
      _ = (((singleCreatedActiveTerms (FramedShape.stem j τ)).filter
          (fun p => p.2.1 ≠ none)).card : ℝ) * (2 * K) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hb : τ.interior + 1 = 2 * τ.squares := VerticalRootPairGramWick.properHorizontalShape_balanced hτ
  have hs3 : 3 * τ.squares ≤ τ.toShape.vertexCount := by
    change 3 * τ.squares ≤ τ.squares + (τ.interior + 2)
    omega
  have hh : (hermiteFactorialWeight τ.toShape : ℝ) ≤ (4 : ℝ)^τ.squares := by
    exact_mod_cast FramedShape.hermiteFactorialWeight_le hrow hτ.boundedIndex
  have hherm : (12 : ℝ)^τ.toShape.vertexCount * Real.sqrt (hermiteFactorialWeight τ.toShape) ≤
      16^Dv := by
    calc
      _ ≤ (12 : ℝ)^τ.toShape.vertexCount * 2^τ.squares :=
        mul_le_mul_of_nonneg_left (sqrt_le_two_pow_of_le_four_pow hh) (by positivity)
      _ ≤ 16^τ.toShape.vertexCount := twelve_pow_mul_two_pow_le_sixteen_pow hs3
      _ ≤ 16^Dv := pow_le_pow_right₀ (by norm_num) hsize
  have hpow : γ ^ (((((FramedShape.stem j τ).toShape.squares : ℕ) : ℝ) - 1) / 2) ≤ 1 := by
    apply Real.rpow_le_one hγ0.le hγ1
    have hs : 1 ≤ (FramedShape.stem j τ).toShape.squares := by
      change 1 ≤ (FramedShape.stem j τ).squares
      rw [FramedShape.stem_squares]
      omega
    have hs' : (1 : ℝ) ≤ (FramedShape.stem j τ).toShape.squares := by exact_mod_cast hs
    linarith
  have hcnat : (FramedShape.stem j τ).toShape.circles + 1 ≤ 2 * (Dv + T + 3) := by
    change (FramedShape.stem j τ).interior + 2 + 1 ≤ _
    rw [FramedShape.stem_interior]
    change τ.squares + (τ.interior + 2) ≤ Dv at hsize
    omega
  have hc1 : ((FramedShape.stem j τ).toShape.circles : ℝ) + 1 ≤ 2 * (Dv + T + 3 : ℝ) := by
    exact_mod_cast hcnat
  have hc : ((FramedShape.stem j τ).toShape.circles : ℝ) ≤ 2 * (Dv + T + 3 : ℝ) := by linarith
  calc
    _ = (∑ p ∈ (singleCreatedActiveTerms (FramedShape.stem j τ)).filter
          (fun p => p.2.1 ≠ none),
      |2 * termCoeff (FramedShape.stem j τ).toShape d m (none, some p.1, p.2.1) p.2.2| *
        shapeWeight d γ (singleCreatedFramed (FramedShape.stem j τ) p).toShape) *
          (12 : ℝ)^τ.toShape.vertexCount := by rw [Finset.sum_mul]; simp only [mul_assoc]
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_right hsum
        (by positivity : 0 ≤ (12 : ℝ)^τ.toShape.vertexCount)
      apply he.trans
      dsimp only [K]
      rw [FramedShape.hermiteFactorialWeight_stem]
      calc
        _ = 32 * ((FramedShape.stem j τ).toShape.circles : ℝ) *
            ((FramedShape.stem j τ).toShape.circles + 1) * ((4 : ℝ)^4 * (720 : ℝ)^2) *
            ((12 : ℝ)^τ.toShape.vertexCount * Real.sqrt (hermiteFactorialWeight τ.toShape)) *
            γ ^ (((((FramedShape.stem j τ).toShape.squares : ℕ) : ℝ) - 1) / 2) *
              (d : ℝ)^(-(1 : ℝ)) := by norm_num; ring
        _ ≤ 32 * (2 * (Dv + T + 3 : ℝ)) * (2 * (Dv + T + 3 : ℝ)) *
            ((4 : ℝ)^4 * (720 : ℝ)^2) * 16^Dv * 1 * (d : ℝ)^(-(1 : ℝ)) := by
          gcongr
        _ = _ := by unfold createdMassConstant; ring

/-- **The double hits of the signed created family carry a `d⁻¹` mass.** Let
`HorizontalBudget H Dv A` hold (`H` lies in the horizontal space, its sources have at most `Dv`
vertices and `Σ_τ |H τ| ≤ A`), and let `1 ≤ d`, `m = γd²/2` and `0 < γ ≤ 1`. The indices
`p : SignedCreatedIndex H T` of double hits satisfy
`Σ_p |c_p| w(τ_p) f_p ≤ A 16^{Dv} (Dv + T + 3)³ createdMassConstant d⁻¹`. -/
theorem signedDouble_mass_le (H : FramedCombination) (Dv T : ℕ) (A : ℝ)
    (hH : HorizontalBudget H Dv A) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ)^2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑ p : SignedCreatedIndex H T, if p.2.2.val.2.1 = none then 0 else
      |signedCreatedCoefficient H T d m p| *
        (shapeWeight d γ (signedCreatedFrame H T p).toShape * signedCreatedFactor H T p)) ≤
      (A * 16^Dv * (Dv + T + 3 : ℝ)^3) * (createdMassConstant * (d : ℝ)^(-(1 : ℝ))) := by
  let W : ℝ := Dv + T + 3
  let B : ℝ := createdMassConstant * 16^Dv * W^2 * (d : ℝ)^(-(1 : ℝ))
  have hB : 0 ≤ B := by unfold B createdMassConstant; positivity
  have hL : (∑ τ : {τ // τ ∈ H.support}, |H τ.val|) ≤ A := by
    rw [← Finset.sum_subtype H.support (fun _ => Iff.rfl) (fun τ => |H τ|)]
    exact hH.2.2
  have hjW : ((T + 1 : ℕ) : ℝ) ≤ W := by
    dsimp [W]; push_cast; linarith [Nat.cast_nonneg Dv (α := ℝ)]
  have hper (j : Fin (T + 1)) (τ : {τ // τ ∈ H.support}) :
      (∑ p : {p : SingleCreatedIndex (FramedShape.stem j.val τ.val) //
          p ∈ singleCreatedActiveTerms (FramedShape.stem j.val τ.val)},
        if p.val.2.1 = none then 0 else
        |2 * termCoeff (FramedShape.stem j.val τ.val).toShape d m
          (none, some p.val.1, p.val.2.1) p.val.2.2| *
          (shapeWeight d γ (singleCreatedFramed (FramedShape.stem j.val τ.val) p.val).toShape *
            (12 : ℝ)^τ.val.toShape.vertexCount)) ≤ B := by
    have hh := activeDouble_stem_mass_le τ.val (horizontalSpace_support hH.1 _ τ.property)
      Dv T j.val (hH.2.1 _ τ.property) (by omega) hd hm hγ0 hγ1
    rw [Finset.sum_filter, Finset.sum_subtype
      (singleCreatedActiveTerms (FramedShape.stem j.val τ.val)) (fun _ => Iff.rfl)] at hh
    refine Eq.trans_le (Finset.sum_congr rfl fun p _ => ?_) hh
    by_cases hn : p.val.2.1 = none
    · simp [hn]
    · simp only [hn, ite_false, ne_eq, not_false_eq_true, ite_true]
  simp only [Fintype.sum_sigma, signedCreatedCoefficient_abs, signedCreatedFrame,
    signedCreatedFactor]
  calc
    _ = ∑ j : Fin (T + 1), ∑ τ : {τ // τ ∈ H.support}, |H τ.val| *
      (∑ p : {p : SingleCreatedIndex (FramedShape.stem j.val τ.val) //
          p ∈ singleCreatedActiveTerms (FramedShape.stem j.val τ.val)},
        if p.val.2.1 = none then 0 else
        |2 * termCoeff (FramedShape.stem j.val τ.val).toShape d m
          (none, some p.val.1, p.val.2.1) p.val.2.2| *
          (shapeWeight d γ (singleCreatedFramed (FramedShape.stem j.val τ.val) p.val).toShape *
            (12 : ℝ)^τ.val.toShape.vertexCount)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ _ =>
        Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    _ ≤ ∑ j : Fin (T + 1), ∑ τ : {τ // τ ∈ H.support}, |H τ.val| * B := by
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun τ _ =>
        mul_le_mul_of_nonneg_left (hper j τ) (abs_nonneg _)
    _ = ((T + 1 : ℕ) : ℝ) * ((∑ τ : {τ // τ ∈ H.support}, |H τ.val|) * B) := by
      rw [← Finset.sum_mul]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ W * (A * B) := by
      apply mul_le_mul hjW (mul_le_mul_of_nonneg_right hL hB)
        (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hB)
        (by dsimp [W]; positivity)
    _ = _ := by dsimp [B, W]; ring

/-! ## Wraps: no zeroable row -/

/-- **(H\*) for wraps.** In `stem (k + 1) τ` the outer square has the two index-one neighbors
`2, 3` off the boundary, and no other square touches the boundary: a square whose row vanishes
outside `{L, R, c}` and is odd at `L` does not exist (so the row-sum bound holds vacuously). -/
theorem stem_succ_row_sum_ge_six (τ : FramedShape) (k : ℕ)
    (u : Fin (FramedShape.stem (k + 1) τ).toShape.squares)
    (c : Fin (FramedShape.stem (k + 1) τ).toShape.circles)
    (hsupp : ∀ w, w ≠ (FramedShape.stem (k + 1) τ).toShape.left →
      w ≠ (FramedShape.stem (k + 1) τ).toShape.right → w ≠ c →
        (FramedShape.stem (k + 1) τ).toShape.index u w = 0)
    (hLo : Odd ((FramedShape.stem (k + 1) τ).toShape.index u
      (FramedShape.stem (k + 1) τ).toShape.left)) :
    6 ≤ ∑ w, (FramedShape.stem (k + 1) τ).toShape.index u w := by
  exfalso
  have hc4 : 4 ≤ (FramedShape.stem (k + 1) τ).toShape.circles := by
    change 4 ≤ (FramedShape.stem k τ).interior + 2 + 2
    omega
  by_cases hu : u.val = 0
  · let w₂ : Fin (FramedShape.stem (k + 1) τ).toShape.circles := ⟨2, by omega⟩
    let w₃ : Fin (FramedShape.stem (k + 1) τ).toShape.circles := ⟨3, by omega⟩
    have h2 : (FramedShape.stem (k + 1) τ).toShape.index u w₂ = 1 := by
      simp [FramedShape.toShape, FramedShape.stem, FramedShape.wrap, hu, w₂]
    have h3 : (FramedShape.stem (k + 1) τ).toShape.index u w₃ = 1 := by
      simp [FramedShape.toShape, FramedShape.stem, FramedShape.wrap, hu, w₃]
    have hL2 : w₂ ≠ (FramedShape.stem (k + 1) τ).toShape.left := fun h => by
      have := congrArg Fin.val h; simp [w₂, FramedShape.toShape] at this
    have hR2 : w₂ ≠ (FramedShape.stem (k + 1) τ).toShape.right := fun h => by
      have := congrArg Fin.val h; simp [w₂, FramedShape.toShape] at this
    have hL3 : w₃ ≠ (FramedShape.stem (k + 1) τ).toShape.left := fun h => by
      have := congrArg Fin.val h; simp [w₃, FramedShape.toShape] at this
    have hR3 : w₃ ≠ (FramedShape.stem (k + 1) τ).toShape.right := fun h => by
      have := congrArg Fin.val h; simp [w₃, FramedShape.toShape] at this
    by_cases hc : w₂ = c
    · have h23 : w₃ ≠ c := fun h => by
        have := congrArg Fin.val (h.trans hc.symm); simp [w₂, w₃] at this
      have := hsupp w₃ hL3 hR3 h23
      omega
    · have := hsupp w₂ hL2 hR2 hc
      omega
  · have h0 : (FramedShape.stem (k + 1) τ).toShape.index u
        (FramedShape.stem (k + 1) τ).toShape.left = 0 := by
      simp [FramedShape.toShape, FramedShape.stem, FramedShape.wrap, hu]
    rw [h0] at hLo
    obtain ⟨r, hr⟩ := hLo
    omega

/-! ## Transport along `prune` and along isomorphisms -/

/-- The prune of `ρ` has the entries of `ρ` at the kept vertices. -/
private theorem prune_index_eq (ρ : BipartiteShape) (u : Fin ρ.prune.squares)
    (w : Fin ρ.prune.circles) :
    ρ.prune.index u w =
      ρ.index (ρ.keptSquares.orderEmbOfFin rfl u) (ρ.keptCircles.orderEmbOfFin rfl w) := rfl

/-- An active circle of `ρ` is a circle of its prune. -/
private theorem exists_keptCircles_eq (ρ : BipartiteShape) {u : Fin ρ.squares}
    {w : Fin ρ.circles} (h : ρ.index u w ≠ 0) :
    ∃ w' : Fin ρ.prune.circles, ρ.keptCircles.orderEmbOfFin rfl w' = w := by
  have hw : w ∈ ρ.keptCircles := by
    simp only [BipartiteShape.keptCircles, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl ⟨u, h⟩
  have hr : w ∈ Set.range (ρ.keptCircles.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hw
  exact hr

/-- An active square of `ρ` is a square of its prune. -/
private theorem exists_keptSquares_eq (ρ : BipartiteShape) {u : Fin ρ.squares}
    {w : Fin ρ.circles} (h : ρ.index u w ≠ 0) :
    ∃ u' : Fin ρ.prune.squares, ρ.keptSquares.orderEmbOfFin rfl u' = u := by
  have hu : u ∈ ρ.keptSquares := by
    simp only [BipartiteShape.keptSquares, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, h⟩
  have hr : u ∈ Set.range (ρ.keptSquares.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hu
  exact hr

/-- If the square of `ρ` underlying a square `u` of `ρ.prune` has a non-odd boundary entry, or two
distinct neighbors off the boundary, then `u` has the same property in `ρ.prune`. -/
private theorem prune_row_bad (ρ : BipartiteShape) (u : Fin ρ.prune.squares)
    (h : ¬Odd (ρ.index (ρ.keptSquares.orderEmbOfFin rfl u) ρ.left) ∨
      ¬Odd (ρ.index (ρ.keptSquares.orderEmbOfFin rfl u) ρ.right) ∨
      ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ≠ ρ.left ∧ w₁ ≠ ρ.right ∧ w₂ ≠ ρ.left ∧ w₂ ≠ ρ.right ∧
        ρ.index (ρ.keptSquares.orderEmbOfFin rfl u) w₁ ≠ 0 ∧
        ρ.index (ρ.keptSquares.orderEmbOfFin rfl u) w₂ ≠ 0) :
    ¬Odd (ρ.prune.index u ρ.prune.left) ∨ ¬Odd (ρ.prune.index u ρ.prune.right) ∨
      ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ≠ ρ.prune.left ∧ w₁ ≠ ρ.prune.right ∧ w₂ ≠ ρ.prune.left ∧
        w₂ ≠ ρ.prune.right ∧ ρ.prune.index u w₁ ≠ 0 ∧ ρ.prune.index u w₂ ≠ 0 := by
  have hL := orderEmbOfFin_keptCircles_prune_left ρ
  have hR := orderEmbOfFin_keptCircles_prune_right ρ
  rcases h with h | h | ⟨w₁, w₂, h12, h1L, h1R, h2L, h2R, h1, h2⟩
  · left
    rw [prune_index_eq, hL]
    exact h
  · right; left
    rw [prune_index_eq, hR]
    exact h
  · obtain ⟨w₁', rfl⟩ := exists_keptCircles_eq ρ h1
    obtain ⟨w₂', rfl⟩ := exists_keptCircles_eq ρ h2
    refine Or.inr (Or.inr ⟨w₁', w₂', fun h => h12 (by rw [h]), fun h => h1L (by rw [h, hL]),
      fun h => h1R (by rw [h, hR]), fun h => h2L (by rw [h, hL]), fun h => h2R (by rw [h, hR]),
      h1, h2⟩)

/-- For an isomorphism `e : A ≅ B`: if the square `e.square u` of `B` has a non-odd boundary entry,
or two distinct neighbors off the boundary, then `u` has the same property in `A`. -/
private theorem iso_row_bad {A B : BipartiteShape} (e : Iso A B) (u : Fin A.squares)
    (h : ¬Odd (B.index (e.square u) B.left) ∨ ¬Odd (B.index (e.square u) B.right) ∨
      ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ≠ B.left ∧ w₁ ≠ B.right ∧ w₂ ≠ B.left ∧ w₂ ≠ B.right ∧
        B.index (e.square u) w₁ ≠ 0 ∧ B.index (e.square u) w₂ ≠ 0) :
    ¬Odd (A.index u A.left) ∨ ¬Odd (A.index u A.right) ∨
      ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ≠ A.left ∧ w₁ ≠ A.right ∧ w₂ ≠ A.left ∧ w₂ ≠ A.right ∧
        A.index u w₁ ≠ 0 ∧ A.index u w₂ ≠ 0 := by
  rcases h with h | h | ⟨w₁, w₂, h12, h1L, h1R, h2L, h2R, h1, h2⟩
  · left
    rw [← e.edge, e.left]
    exact h
  · right; left
    rw [← e.edge, e.right]
    exact h
  · refine Or.inr (Or.inr ⟨e.circle.symm w₁, e.circle.symm w₂,
      fun h => h12 (e.circle.symm.injective h), ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · intro h
      apply h1L
      rw [← e.left, ← h, Equiv.apply_symm_apply]
    · intro h
      apply h1R
      rw [← e.right, ← h, Equiv.apply_symm_apply]
    · intro h
      apply h2L
      rw [← e.left, ← h, Equiv.apply_symm_apply]
    · intro h
      apply h2R
      rw [← e.right, ← h, Equiv.apply_symm_apply]
    · rw [← e.edge, Equiv.apply_symm_apply]
      exact h1
    · rw [← e.edge, Equiv.apply_symm_apply]
      exact h2

/-- If a square of `ρ` other than the one underlying `u` has a nonzero entry at the left or at the
right boundary circle, then so does a square of `ρ.prune` other than `u`. -/
private theorem prune_noCommonLeaf (ρ : BipartiteShape) (u : Fin ρ.prune.squares)
    (h : (∃ u', u' ≠ ρ.keptSquares.orderEmbOfFin rfl u ∧ ρ.index u' ρ.left ≠ 0) ∨
      (∃ u', u' ≠ ρ.keptSquares.orderEmbOfFin rfl u ∧ ρ.index u' ρ.right ≠ 0)) :
    (∃ u', u' ≠ u ∧ ρ.prune.index u' ρ.prune.left ≠ 0) ∨
      (∃ u', u' ≠ u ∧ ρ.prune.index u' ρ.prune.right ≠ 0) := by
  rcases h with ⟨u', hu', h⟩ | ⟨u', hu', h⟩
  · obtain ⟨u'', rfl⟩ := exists_keptSquares_eq ρ h
    refine Or.inl ⟨u'', fun he => hu' (by rw [he]), ?_⟩
    rw [prune_index_eq, orderEmbOfFin_keptCircles_prune_left]
    exact h
  · obtain ⟨u'', rfl⟩ := exists_keptSquares_eq ρ h
    refine Or.inr ⟨u'', fun he => hu' (by rw [he]), ?_⟩
    rw [prune_index_eq, orderEmbOfFin_keptCircles_prune_right]
    exact h

/-- For an isomorphism `e : A ≅ B`: if a square of `B` other than `e.square u` has a nonzero entry
at the left or at the right boundary circle, then so does a square of `A` other than `u`. -/
private theorem iso_noCommonLeaf {A B : BipartiteShape} (e : Iso A B) (u : Fin A.squares)
    (h : (∃ u', u' ≠ e.square u ∧ B.index u' B.left ≠ 0) ∨
      (∃ u', u' ≠ e.square u ∧ B.index u' B.right ≠ 0)) :
    (∃ u', u' ≠ u ∧ A.index u' A.left ≠ 0) ∨ (∃ u', u' ≠ u ∧ A.index u' A.right ≠ 0) := by
  rcases h with ⟨u', hu', h⟩ | ⟨u', hu', h⟩
  · refine Or.inl ⟨e.square.symm u', fun he => hu' (by rw [← he, Equiv.apply_symm_apply]), ?_⟩
    rw [← e.edge, Equiv.apply_symm_apply, e.left]
    exact h
  · refine Or.inr ⟨e.square.symm u', fun he => hu' (by rw [← he, Equiv.apply_symm_apply]), ?_⟩
    rw [← e.edge, Equiv.apply_symm_apply, e.right]
    exact h

/-! ## Single hits: no zeroable row -/

/-- In a valid raw single hit `(x, none, b)` of a framed shape, every square has a non-odd entry at
a boundary circle or two distinct neighbors off the boundary. An old square has index `0` at the
fresh right boundary circle `z`. The fresh square has the zero row plus `±1` at each of the
decorations `x, z, L, R`: for `x ∉ {L, R}` its entries at `L` and `R` are one, for `x ∈ {L, R}`
its entry at the left boundary circle `x` is `1 ± 1`. -/
private theorem singleRaw_row_bad (τ : FramedShape) (x : Fin τ.toShape.circles)
    (b : Fin 4 → Bool) (hv : TermValid τ.toShape (none, some x, none) b)
    (u : Fin (termRaw τ.toShape (none, some x, none) b).squares) :
    ¬Odd ((termRaw τ.toShape (none, some x, none) b).index u
        (termRaw τ.toShape (none, some x, none) b).left) ∨
      ¬Odd ((termRaw τ.toShape (none, some x, none) b).index u
        (termRaw τ.toShape (none, some x, none) b).right) ∨
      ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ≠ (termRaw τ.toShape (none, some x, none) b).left ∧
        w₁ ≠ (termRaw τ.toShape (none, some x, none) b).right ∧
        w₂ ≠ (termRaw τ.toShape (none, some x, none) b).left ∧
        w₂ ≠ (termRaw τ.toShape (none, some x, none) b).right ∧
        (termRaw τ.toShape (none, some x, none) b).index u w₁ ≠ 0 ∧
        (termRaw τ.toShape (none, some x, none) b).index u w₂ ≠ 0 := by
  by_cases hu : u = (decorated τ.toShape (none, some x, none)).sq
  swap
  · -- an old square misses the fresh right boundary circle
    refine Or.inr (Or.inl ?_)
    rw [termRaw_index_of_ne _ _ b u _ hu]
    rintro ⟨r, hr⟩
    have h0 : (decorated τ.toShape (none, some x, none)).shape.index u
        (termRaw τ.toShape (none, some x, none) b).right = 0 := rfl
    omega
  have hbase : ∀ w : Fin (decorated τ.toShape (none, some x, none)).shape.circles,
      (decorated τ.toShape (none, some x, none)).shape.index
        (decorated τ.toShape (none, some x, none)).sq w = 0 := by
    show ∀ w : Fin (τ.interior + 2 + 1), _
    intro w
    refine Fin.cases ?_ (fun w' => ?_) w <;> rfl
  have key : ∀ w : Fin (termRaw τ.toShape (none, some x, none) b).circles,
      ((termRaw τ.toShape (none, some x, none) b).index u w : ℤ) =
        (if (x : ℕ) + 1 = (w : ℕ) then choiceSign (b 0) else 0) +
        (if 0 = (w : ℕ) then choiceSign (b 1) else 0) +
        (if 1 = (w : ℕ) then choiceSign (b 2) else 0) +
        (if 2 = (w : ℕ) then choiceSign (b 3) else 0) := by
    intro w
    rw [termRaw_index_of_eq _ _ b hu w]
    have h := termRow_eq_add_of_valid _ _ b hv w
    rw [hbase w, Nat.cast_zero, zero_add] at h
    exact h
  have hs0 := (choiceSign_eq_one_or_eq_neg_one (b 0)).imp_right And.left
  have hs1 := (choiceSign_eq_one_or_eq_neg_one (b 1)).imp_right And.left
  have hs2 := (choiceSign_eq_one_or_eq_neg_one (b 2)).imp_right And.left
  have hs3 := (choiceSign_eq_one_or_eq_neg_one (b 3)).imp_right And.left
  have hl : @Fin.val (termRaw τ.toShape (none, some x, none) b).circles
      (termRaw τ.toShape (none, some x, none) b).left = (x : ℕ) + 1 := rfl
  have hr : @Fin.val (termRaw τ.toShape (none, some x, none) b).circles
      (termRaw τ.toShape (none, some x, none) b).right = 0 := rfl
  rcases Nat.lt_or_ge (x : ℕ) 2 with hx | hx
  · -- `x ∈ {L, R}`: the left boundary entry is `1 ± 1`
    refine Or.inl ?_
    have e := key (termRaw τ.toShape (none, some x, none) b).left
    rintro ⟨r, hr'⟩
    split_ifs at e <;> omega
  · -- `x ∉ {L, R}`: the entries at `L` and `R` are one
    have h2 : @Fin.val (termRaw τ.toShape (none, some x, none) b).circles
        ((decorated τ.toShape (none, some x, none)).dec 2) = 1 := rfl
    have h3 : @Fin.val (termRaw τ.toShape (none, some x, none) b).circles
        ((decorated τ.toShape (none, some x, none)).dec 3) = 2 := rfl
    have e2 := key ((decorated τ.toShape (none, some x, none)).dec 2)
    have e3 := key ((decorated τ.toShape (none, some x, none)).dec 3)
    refine Or.inr (Or.inr ⟨(decorated τ.toShape (none, some x, none)).dec 2,
      (decorated τ.toShape (none, some x, none)).dec 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · intro h
      have := congrArg Fin.val h
      omega
    · intro h
      have := congrArg Fin.val h
      omega
    · intro h
      have := congrArg Fin.val h
      omega
    · intro h
      have := congrArg Fin.val h
      omega
    · intro h
      have := congrArg Fin.val h
      omega
    · split_ifs at e2 <;> omega
    · split_ifs at e3 <;> omega

/-- (H\*) for the active single hits of a framed shape, on the framed representative. -/
private theorem singleCreatedFramed_row_sum_ge_six (τ : FramedShape) (q : SingleCreatedIndex τ)
    (hq : q ∈ singleCreatedActiveTerms τ) (hsingle : q.2.1 = none)
    (u : Fin (singleCreatedFramed τ q).toShape.squares)
    (c : Fin (singleCreatedFramed τ q).toShape.circles)
    (hsupp : ∀ w, w ≠ (singleCreatedFramed τ q).toShape.left →
      w ≠ (singleCreatedFramed τ q).toShape.right → w ≠ c →
        (singleCreatedFramed τ q).toShape.index u w = 0)
    (hLo : Odd ((singleCreatedFramed τ q).toShape.index u
      (singleCreatedFramed τ q).toShape.left))
    (hRo : Odd ((singleCreatedFramed τ q).toShape.index u
      (singleCreatedFramed τ q).toShape.right)) :
    6 ≤ ∑ w, (singleCreatedFramed τ q).toShape.index u w := by
  exfalso
  rcases q with ⟨x, _ | y, b⟩
  swap
  · exact absurd hsingle (by simp)
  obtain ⟨-, hv, hnd⟩ := Finset.mem_filter.mp hq
  have hLR := termShape_left_ne_right τ.toShape (none, some x, none) b hnd
  rcases iso_row_bad ((termShape τ.toShape (none, some x, none) b).toFramedIso hLR) u
      (prune_row_bad (termRaw τ.toShape (none, some x, none) b) _
        (singleRaw_row_bad τ x b hv _)) with
    h | h | ⟨w₁, w₂, h12, h1L, h1R, h2L, h2R, h1, h2⟩
  · exact h hLo
  · exact h hRo
  · by_cases hc : w₁ = c
    · exact h2 (hsupp w₂ h2L h2R fun h => h12 (hc.trans h.symm))
    · exact h1 (hsupp w₁ h1L h1R hc)

/-- **(H\*) for the single hits** `(x, none, b)`: let `p` be a single hit (an index of the family,
so its created term is active) and `c` a circle of `τ_p`. No square of `τ_p` has a row vanishing
outside `{L, R, c}` and odd at both boundary circles, so the row-sum bound `≥ 6` of (H\*) holds
vacuously. -/
theorem signedCreatedFrame_row_sum_ge_six (H : FramedCombination) (T : ℕ)
    (p : SignedCreatedIndex H T) (hp : p.2.2.val.2.1 = none)
    (u : Fin (signedCreatedFrame H T p).toShape.squares)
    (c : Fin (signedCreatedFrame H T p).toShape.circles)
    (hsupp : ∀ w, w ≠ (signedCreatedFrame H T p).toShape.left →
      w ≠ (signedCreatedFrame H T p).toShape.right → w ≠ c →
        (signedCreatedFrame H T p).toShape.index u w = 0)
    (hLo : Odd ((signedCreatedFrame H T p).toShape.index u
      (signedCreatedFrame H T p).toShape.left))
    (hRo : Odd ((signedCreatedFrame H T p).toShape.index u
      (signedCreatedFrame H T p).toShape.right)) :
    6 ≤ ∑ w, (signedCreatedFrame H T p).toShape.index u w :=
  singleCreatedFramed_row_sum_ge_six _ p.2.2.val p.2.2.property hp u c hsupp hLo hRo

/-! ## Double hits: no common leaf -/

/-- In the raw double hit `(x, some y, b)` of a framed shape with `x ≠ y`, a valid linearized row
vanishing at `x` and at `y` vanishes everywhere: the `±1` of the decoration at `x` (at `y`) must
be canceled by an old boundary decoration `L` or `R`, so `{x, y} = {L, R}` and every decorated
circle is `x` or `y`. -/
private theorem doubleRow_eq_zero (τ : FramedShape) (x y : Fin τ.toShape.circles)
    (b : Fin 4 → Bool) (hv : TermValid τ.toShape (none, some x, some y) b) (hxy : x ≠ y)
    (hx : termRow τ.toShape (none, some x, some y) b x = 0)
    (hy : termRow τ.toShape (none, some x, some y) b y = 0) :
    ∀ w, termRow τ.toShape (none, some x, some y) b w = 0 := by
  have key : ∀ w : Fin τ.toShape.circles,
      (termRow τ.toShape (none, some x, some y) b w : ℤ) =
        (if (x : ℕ) = (w : ℕ) then choiceSign (b 0) else 0) +
        (if (y : ℕ) = (w : ℕ) then choiceSign (b 1) else 0) +
        (if 0 = (w : ℕ) then choiceSign (b 2) else 0) +
        (if 1 = (w : ℕ) then choiceSign (b 3) else 0) := by
    intro w
    have h := termRow_eq_add_of_valid _ _ b hv w
    have h0 : (decorated τ.toShape (none, some x, some y)).shape.index
        (decorated τ.toShape (none, some x, some y)).sq w = 0 := rfl
    rw [h0, Nat.cast_zero, zero_add] at h
    exact h
  have hs0 := (choiceSign_eq_one_or_eq_neg_one (b 0)).imp_right And.left
  have hs1 := (choiceSign_eq_one_or_eq_neg_one (b 1)).imp_right And.left
  have hs2 := (choiceSign_eq_one_or_eq_neg_one (b 2)).imp_right And.left
  have hs3 := (choiceSign_eq_one_or_eq_neg_one (b 3)).imp_right And.left
  have hxy' : (x : ℕ) ≠ (y : ℕ) := fun h => hxy (Fin.ext h)
  have ex := key x
  have ey := key y
  have hx2 : (x : ℕ) < 2 := by
    by_contra hc
    split_ifs at ex <;> omega
  have hy2 : (y : ℕ) < 2 := by
    by_contra hc
    split_ifs at ey <;> omega
  intro w
  by_cases hwx : w = x
  · rw [hwx]
    exact hx
  by_cases hwy : w = y
  · rw [hwy]
    exact hy
  have hwx' : (w : ℕ) ≠ (x : ℕ) := fun h => hwx (Fin.ext h)
  have hwy' : (w : ℕ) ≠ (y : ℕ) := fun h => hwy (Fin.ext h)
  have ew := key w
  split_ifs at ew <;> omega

/-- In the raw double hit `(x, some y, b)` of an admissible framed shape, retained and valid with
`x ≠ y`, every square `u` has a square `u' ≠ u` meeting the boundary circle `x` or `y`. For the
fresh square, an old square meets `x`, since every circle of an admissible shape is active. For an
old square, the fresh square meets `x` or `y`: a fresh row vanishing at both vanishes everywhere
(`doubleRow_eq_zero`), which makes `(x, some y, b)` a leading boundary pair, not retained. -/
private theorem doubleRaw_noCommonLeaf (τ : FramedShape)
    (hσ : GeometricWord.Admissible τ.toShape) (x y : Fin τ.toShape.circles) (b : Fin 4 → Bool)
    (hp : (x, some y, b) ∈ singleCreatedTerms τ)
    (hv : TermValid τ.toShape (none, some x, some y) b) (hxy : x ≠ y)
    (u : Fin (termRaw τ.toShape (none, some x, some y) b).squares) :
    (∃ u', u' ≠ u ∧ (termRaw τ.toShape (none, some x, some y) b).index u'
        (termRaw τ.toShape (none, some x, some y) b).left ≠ 0) ∨
      (∃ u', u' ≠ u ∧ (termRaw τ.toShape (none, some x, some y) b).index u'
        (termRaw τ.toShape (none, some x, some y) b).right ≠ 0) := by
  by_cases hu : u = (decorated τ.toShape (none, some x, some y)).sq
  · -- the fresh square: `x` is active at an old square
    obtain ⟨s, hs⟩ := hσ.circle_active x
    have hne : (s.succ : Fin (τ.toShape.squares + 1)) ≠
        (decorated τ.toShape (none, some x, some y)).sq := Fin.succ_ne_zero s
    refine Or.inl ⟨s.succ, fun h => hne (h.trans hu), ?_⟩
    rw [termRaw_index_of_ne τ.toShape (none, some x, some y) b _ _ hne]
    exact hs
  · -- an old square: the fresh square meets `x` or `y`
    have hsq : (decorated τ.toShape (none, some x, some y)).sq ≠ u := Ne.symm hu
    by_cases hx : termRow τ.toShape (none, some x, some y) b x = 0
    · by_cases hy : termRow τ.toShape (none, some x, some y) b y = 0
      · exfalso
        have hp' : (x, some y, b) ∉ singleCreatedLeading τ := (Finset.mem_sdiff.mp hp).2
        obtain ⟨hxy', hb⟩ := (termRow_eq_zero_iff_boundaryPair τ x y b hv).mp
          (doubleRow_eq_zero τ x y b hv hxy hx hy)
        rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · subst hb
          exact hp' (Finset.mem_insert_self _ _)
        · subst hb
          exact hp' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · refine Or.inr ⟨_, hsq, ?_⟩
        rw [termRaw_index_of_eq τ.toShape (none, some x, some y) b rfl]
        exact hy
    · refine Or.inl ⟨_, hsq, ?_⟩
      rw [termRaw_index_of_eq τ.toShape (none, some x, some y) b rfl]
      exact hx

/-- (Hncl) for the active double hits of an admissible framed shape, on the framed
representative. -/
private theorem singleCreatedFramed_noCommonLeaf (τ : FramedShape)
    (hσ : GeometricWord.Admissible τ.toShape) (q : SingleCreatedIndex τ)
    (hq : q ∈ singleCreatedActiveTerms τ) (hdouble : q.2.1 ≠ none)
    (u : Fin (singleCreatedFramed τ q).toShape.squares) :
    (∃ u', u' ≠ u ∧ (singleCreatedFramed τ q).toShape.index u'
        (singleCreatedFramed τ q).toShape.left ≠ 0) ∨
      (∃ u', u' ≠ u ∧ (singleCreatedFramed τ q).toShape.index u'
        (singleCreatedFramed τ q).toShape.right ≠ 0) := by
  rcases q with ⟨x, _ | y, b⟩
  · exact (hdouble rfl).elim
  obtain ⟨hp, hv, hnd⟩ := Finset.mem_filter.mp hq
  have hLR := termShape_left_ne_right τ.toShape (none, some x, some y) b hnd
  exact iso_noCommonLeaf ((termShape τ.toShape (none, some x, some y) b).toFramedIso hLR) u
    (prune_noCommonLeaf (termRaw τ.toShape (none, some x, some y) b) _
      (doubleRaw_noCommonLeaf τ hσ x y b hp hv hnd _))

/-- **(Hncl) for the double hits** `(x, some y, b)`: if every source of `H` is a proper horizontal
shape, then for a double hit `p` and every square `u` of `τ_p`, some square `u' ≠ u` of `τ_p` has a
nonzero entry at the left or at the right boundary circle. So no square of `τ_p` is the only
neighbor of both boundary circles. -/
theorem signedCreatedFrame_noCommonLeaf (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : SignedCreatedIndex H T)
    (hp : p.2.2.val.2.1 ≠ none) (u : Fin (signedCreatedFrame H T p).toShape.squares) :
    (∃ u', u' ≠ u ∧ (signedCreatedFrame H T p).toShape.index u'
        (signedCreatedFrame H T p).toShape.left ≠ 0) ∨
      (∃ u', u' ≠ u ∧ (signedCreatedFrame H T p).toShape.index u'
        (signedCreatedFrame H T p).toShape.right ≠ 0) :=
  singleCreatedFramed_noCommonLeaf _
    (FramedShape.admissible_stem _ (hH _ p.2.1.property).admissible) p.2.2.val p.2.2.property hp u

end EllipsoidFitting.Graph.BetaInsertion
