import proof.beta.insertion
import proof.shape.iso
import proof.lift.pattern_wrap

/-!
# Order rules of the diagonal insertion stage `𝒟₀`

For `m` samples in `ℝ^d`, a term `(π, β, b)` of the expansion `diagonal_closure_eq_terms` of a shape
`σ` has a pattern `π = (t, a)`, with lift sample `t` and output circle `a` (each old, that is a
vertex of `σ`, or fresh), a branch `β` of the second sample Hermite polynomial `h₂`, and raise/lower
choices `b` of the decorations `L, R`, the boundary circles of `σ`. Write
`2e = GeometricWord.twiceExponent`, `rc` and `rs` for the numbers of circles and squares of the raw
term shape `d0Raw` removed by pruning, and `[P]` for `1` if `P` holds and `0` otherwise.
`d0EffTwice` is twice the `d`-exponent of `|d0Coeff| · d^{e(d0Shape)}`: a lowering (an `h₂` branch
`β` counts `β` of them) costs `d⁻¹`, a removed circle gains `≤ d` and a removed square gains
`≤ m = γd²/2`. For a valid term (`d0Coeff ≠ 0`),
`d0EffTwice = 2e(σ) + 2[t fresh] + [a fresh] − 4 + rc + 2rs` (`d0EffTwice_eq`). For admissible `σ`:

* `rs ≤ 1`, `rc ≤ 2`, and `rc = 0` for a fresh lift sample;
* `rc = 2` only for an old lift sample that is the only neighbor of each boundary circle
  (`d0_leaves_of_removedCircles_eq_two`);
* a valid term whose output circle has no edge in `d0Raw` has an old lift sample and an old
  output circle (`d0_old_of_isolated`);
* if `L ≠ R`, a valid term has `rs = 1` only for an old lift sample `u` and an old output circle
  `a` such that the row of `u` is supported in `{L, R, a}`, odd at both boundaries, with row sum
  `≤ 4` (`d0_row_of_removedSquares_eq_one`).

Hence two order rules for admissible `σ` with `L ≠ R` and a valid term. Under (H\*) "no zeroable
row" (every square whose row is supported in `{L, R, c}` for some circle `c` and is odd at both
boundaries has row sum `≥ 6`), `rs = 0` (`d0RemovedSquares_eq_zero_of_noZeroableRow`) and
`d0EffTwice ≤ 2e(σ) − 1 − [a old]` (`d0EffTwice_le_of_noZeroableRow`). Under (Hncl) "no square
is the only neighbor of both boundaries" (every square has another square adjacent to `L` or to
`R`), `d0EffTwice ≤ 2e(σ) − 1` (`d0EffTwice_le_of_noCommonLeaf`). Also: an active square of
`d0Raw` when `rs = 0` or `σ` has at least two squares (`d0Raw_exists_index_ne_zero`), the
coefficient bound (`abs_d0Coeff_le`), bounds on the size, the indices, the active degrees and the
Hermite factorial weight of the term shapes, and the mass of one term relative to the weight of
`σ` (`d0Mass_le`).
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

namespace BetaInsertion

open BipartiteShape PatternExpansion

variable {d m : ℕ}

/-- The number of squares of a term removed by pruning. -/
noncomputable def d0RemovedSquares (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : ℕ :=
  (d0Raw σ π β b).squares - (d0Raw σ π β b).keptSquares.card

/-- The number of circles of a term removed by pruning. -/
noncomputable def d0RemovedCircles (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : ℕ :=
  (d0Raw σ π β b).circles - (d0Raw σ π β b).keptCircles.card

/-- The number of lowerings of a term: `β` for the `h₂` branch, plus the lowered decorations. -/
def d0Lowerings (β : Fin 3) (b : Fin 2 → Bool) : ℕ :=
  β.val + (Finset.univ.filter fun t => b t = false).card

/-- The fresh weight `2·[t fresh] + [a fresh]` of a pattern `π = (t, a)` with lift sample `t` and
output circle `a`: decorating raises `2e` by it. -/
def d0FreshWeight {σ : BipartiteShape} (π : D0Pattern σ) : ℕ :=
  2 * (if π.1 = none then 1 else 0) + (if π.2 = none then 1 else 0)

/-- Twice the `d`-exponent of `|d0Coeff| · d^{e(d0Shape)}`: lowerings cost `d⁻¹`, a removed circle
gains `≤ d`, a removed square gains `≤ m = γd²/2`. -/
noncomputable def d0EffTwice (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : ℤ :=
  GeometricWord.twiceExponent (d0Shape σ π β b) - 2 * (d0Lowerings β b : ℤ) +
    2 * (d0RemovedCircles σ π β b : ℤ) + 4 * (d0RemovedSquares σ π β b : ℤ)

/-! ## The exponent formula -/

/-- Decorating adds `d0FreshWeight π` to the doubled exponent: `2` for a fresh square, `1` for a
fresh circle. -/
private theorem twiceExponent_d0Decorated (σ : BipartiteShape) (π : D0Pattern σ) :
    GeometricWord.twiceExponent (d0Decorated σ π).shape =
      GeometricWord.twiceExponent σ + (d0FreshWeight π : ℤ) := by
  rcases π with ⟨_ | t, _ | x⟩
  · show GeometricWord.twiceExponent σ.addSquare.addCircle = _
    have hf : d0FreshWeight (σ := σ) (none, none) = 3 := rfl
    rw [twiceExponent_addCircle, twiceExponent_addSquare]
    omega
  · show GeometricWord.twiceExponent σ.addSquare = _
    have hf : d0FreshWeight (σ := σ) (none, some x) = 2 := rfl
    rw [twiceExponent_addSquare]
    omega
  · show GeometricWord.twiceExponent σ.addCircle = _
    have hf : d0FreshWeight (σ := σ) (some t, none) = 1 := rfl
    rw [twiceExponent_addCircle]
    omega
  · show GeometricWord.twiceExponent σ = _
    have hf : d0FreshWeight (σ := σ) (some t, some x) = 0 := rfl
    omega

/-- A term with a nonzero coefficient is valid: its `h₂` branch lowers at most `r a` times, with
`r` the row of the decorated square and `a` the output circle, and its degree-one linearization
lowers only at positive indices. -/
theorem d0_valid_of_coeff_ne_zero (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (hc : d0Coeff σ d m π β b ≠ 0) :
    β.val ≤ (d0Decorated σ π).shape.index (d0Decorated σ π).sq (d0Decorated σ π).out ∧
      LinValid 2 (h2Row ((d0Decorated σ π).shape.index (d0Decorated σ π).sq)
        (d0Decorated σ π).out β) (d0Decorated σ π).dec b := by
  unfold d0Coeff at hc
  refine ⟨?_, ?_⟩
  · by_contra h
    exact hc (by rw [h2Coeff_eq_zero_of_lt (not_le.mp h), zero_mul, zero_mul])
  · by_contra h
    exact hc (by rw [linCoeff_eq_zero_of_not_valid d _ _ _ h, mul_zero, zero_mul])

/-- The row sum of a valid term: `Σ_w d0Row w = Σ_w r w + 4 − 2·d0Lowerings β b`, with `r` the
row of the decorated square. -/
private theorem sum_d0Row (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (hc : d0Coeff σ d m π β b ≠ 0) :
    ((∑ w, d0Row σ π β b w : ℕ) : ℤ) =
      ((∑ w, (d0Decorated σ π).shape.index (d0Decorated σ π).sq w : ℕ) : ℤ) + 4 -
        2 * (d0Lowerings β b : ℤ) := by
  obtain ⟨hβ, hv⟩ := d0_valid_of_coeff_ne_zero σ π β b hc
  have h1 := sum_linIndex _ _ b hv
  have h2 := sum_h2Row ((d0Decorated σ π).shape.index (d0Decorated σ π).sq)
    (d0Decorated σ π).out β hβ
  have h5 : (Finset.univ.filter fun t => b t = true).card +
      (Finset.univ.filter fun t => b t = false).card = 2 := by
    simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun t => b t = true)
  unfold d0Lowerings d0Row
  omega

/-- A term has at most four lowerings. -/
private theorem d0Lowerings_le_four (β : Fin 3) (b : Fin 2 → Bool) : d0Lowerings β b ≤ 4 := by
  have hb : (Finset.univ.filter fun t => b t = false).card ≤ 2 :=
    le_of_le_of_eq (Finset.card_filter_le _ _) (by simp)
  have := β.isLt
  unfold d0Lowerings
  omega

/-- **Exponent formula.** For a valid term,
`d0EffTwice = 2e(σ) + d0FreshWeight π − 4 + rc + 2rs`. The `h₂` branch and the linearization
raise the sum of the indices by `4 − 2ℓ`, with `ℓ = d0Lowerings β b`, so they change `2e` by
`2ℓ − 4`; the cost `d^{−ℓ}` of the lowerings cancels the `2ℓ`, so `β` and `b` enter only through
`rc` and `rs`. -/
theorem d0EffTwice_eq (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (hc : d0Coeff σ d m π β b ≠ 0) :
    d0EffTwice σ π β b = GeometricWord.twiceExponent σ + d0FreshWeight π - 4 +
      d0RemovedCircles σ π β b + 2 * d0RemovedSquares σ π β b := by
  have h0 : d0EffTwice σ π β b = GeometricWord.twiceExponent (d0Shape σ π β b) -
      2 * (d0Lowerings β b : ℤ) + 2 * (d0RemovedCircles σ π β b : ℤ) +
        4 * (d0RemovedSquares σ π β b : ℤ) := rfl
  have h1 : GeometricWord.twiceExponent (d0Shape σ π β b) =
      GeometricWord.twiceExponent (d0Raw σ π β b) - 2 * (d0RemovedSquares σ π β b : ℤ) -
        (d0RemovedCircles σ π β b : ℤ) := twiceExponent_prune (d0Raw σ π β b)
  have h2 : GeometricWord.twiceExponent (d0Raw σ π β b) =
      GeometricWord.twiceExponent (d0Decorated σ π).shape +
        ((∑ w, (d0Decorated σ π).shape.index (d0Decorated σ π).sq w : ℕ) : ℤ) -
        ((∑ w, d0Row σ π β b w : ℕ) : ℤ) :=
    twiceExponent_setRow (d0Decorated σ π).shape (d0Decorated σ π).sq (d0Row σ π β b)
  have h3 := sum_d0Row σ π β b hc
  have h4 := twiceExponent_d0Decorated σ π
  omega

/-! ## Removal bounds -/

/-- For admissible `σ`, at most one square, the decorated one, is removed. -/
theorem d0RemovedSquares_le_one (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool) : d0RemovedSquares σ π β b ≤ 1 := by
  have hsub : (Finset.univ : Finset (Fin (d0Raw σ π β b).squares)).erase (d0Decorated σ π).sq ⊆
      (d0Raw σ π β b).keptSquares := by
    intro u hu
    have hu' : u ≠ (d0Decorated σ π).sq := Finset.ne_of_mem_erase hu
    obtain ⟨w, hw⟩ := d0Decorated_square_active σ hσ π u hu'
    simp only [BipartiteShape.keptSquares, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, fun h => hw ((d0Raw_index_of_ne σ π β b u w hu').symm.trans h)⟩
  have hcard := Finset.card_le_card hsub
  have herase := Finset.card_erase_of_mem
    (s := (Finset.univ : Finset (Fin (d0Raw σ π β b).squares))) (a := (d0Decorated σ π).sq)
    (Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at herase
  unfold d0RemovedSquares
  omega

/-- The left boundary of the raw term shape is the output circle. -/
private theorem d0Raw_left (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : (d0Raw σ π β b).left = (d0Decorated σ π).out :=
  d0Decorated_left σ π

/-- For admissible `σ`, every circle of `d0Raw` other than the decorations `L`, `R` is kept. -/
private theorem mem_keptCircles_d0Raw_of_ne (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (w : Fin (d0Raw σ π β b).circles) (h0 : w ≠ (d0Decorated σ π).dec 0)
    (h1 : w ≠ (d0Decorated σ π).dec 1) : w ∈ (d0Raw σ π β b).keptCircles := by
  simp only [BipartiteShape.keptCircles, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases ho : w = (d0Decorated σ π).out
  · exact Or.inr (Or.inl (ho.trans (d0Raw_left σ π β b).symm))
  obtain ⟨u, hu, -⟩ := d0Decorated_exists_index_ne_zero σ hσ π w (fun _ => ho)
  refine Or.inl ⟨u, fun h => hu ?_⟩
  by_cases huq : u = (d0Decorated σ π).sq
  · subst huq
    exact (d0Row_of_ne σ π β b w ho (Fin.forall_fin_two.mpr ⟨h0.symm, h1.symm⟩)).symm.trans
      ((d0Raw_index_of_eq σ π β b rfl w).symm.trans h)
  · exact (d0Raw_index_of_ne σ π β b u w huq).symm.trans h

/-- For admissible `σ`, pruning removes at most two circles of `d0Raw`, the decorations `L` and
`R`. -/
theorem d0RemovedCircles_le_two (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool) : d0RemovedCircles σ π β b ≤ 2 := by
  have hsub : (Finset.univ : Finset (Fin (d0Raw σ π β b).circles)) ⊆
      (d0Raw σ π β b).keptCircles ∪ {(d0Decorated σ π).dec 0, (d0Decorated σ π).dec 1} := by
    intro w _
    by_cases h0 : w = (d0Decorated σ π).dec 0
    · subst h0
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    by_cases h1 : w = (d0Decorated σ π).dec 1
    · subst h1
      exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact Finset.mem_union_left _ (mem_keptCircles_d0Raw_of_ne σ hσ π β b w h0 h1)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (d0Raw σ π β b).keptCircles
    ({(d0Decorated σ π).dec 0, (d0Decorated σ π).dec 1} : Finset (Fin (d0Raw σ π β b).circles))
  have h3 : ({(d0Decorated σ π).dec 0, (d0Decorated σ π).dec 1} :
      Finset (Fin (d0Raw σ π β b).circles)).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ, Fintype.card_fin] at h1
  unfold d0RemovedCircles
  omega

/-- For admissible `σ` and a fresh lift sample, no circle is removed: every old circle keeps its
old edges, and a fresh output circle is the boundary. -/
theorem d0RemovedCircles_eq_zero (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool) (h : π.1 = none) :
    d0RemovedCircles σ π β b = 0 := by
  have hall : (d0Raw σ π β b).keptCircles = Finset.univ := by
    refine Finset.eq_univ_of_forall (fun w => ?_)
    simp only [BipartiteShape.keptCircles, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ho : w = (d0Decorated σ π).out
    · exact Or.inr (Or.inl (ho.trans (d0Raw_left σ π β b).symm))
    obtain ⟨u, hu, huq⟩ := d0Decorated_exists_index_ne_zero σ hσ π w (fun _ => ho)
    exact Or.inl ⟨u, fun h' => hu ((d0Raw_index_of_ne σ π β b u w (huq h)).symm.trans h')⟩
  unfold d0RemovedCircles
  rw [hall, Finset.card_univ, Fintype.card_fin, Nat.sub_self]

/-! ## The structure of the removals and of isolated outputs -/

/-- With `L ≠ R` the two decorations are distinct circles. -/
private theorem d0Decorated_dec_ne (σ : BipartiteShape) (hLR : σ.left ≠ σ.right)
    (π : D0Pattern σ) : (d0Decorated σ π).dec 0 ≠ (d0Decorated σ π).dec 1 := by
  rcases π with ⟨_ | t, _ | x⟩
  · exact fun h => hLR (Fin.succ_injective _ h)
  · exact hLR
  · exact fun h => hLR (Fin.succ_injective _ h)
  · exact hLR

/-- A fresh lift sample has a zero row in the decorated shape. -/
private theorem d0Decorated_index_sq_of_fresh (σ : BipartiteShape) (π : D0Pattern σ)
    (h : π.1 = none) (w : Fin (d0Decorated σ π).shape.circles) :
    (d0Decorated σ π).shape.index (d0Decorated σ π).sq w = 0 := by
  rcases π with ⟨_ | t, _ | x⟩
  · rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨w', rfl⟩ <;> rfl
  · rfl
  · simp at h
  · simp at h

/-- A fresh output circle has a zero column in the decorated shape. -/
private theorem d0Decorated_index_out_of_fresh (σ : BipartiteShape) (π : D0Pattern σ)
    (h : π.2 = none) (u : Fin (d0Decorated σ π).shape.squares) :
    (d0Decorated σ π).shape.index u (d0Decorated σ π).out = 0 := by
  rcases π with ⟨_ | t, _ | x⟩
  · rfl
  · simp at h
  · rfl
  · simp at h

/-- A fresh output circle is not a decoration. -/
private theorem d0Decorated_dec_ne_out_of_fresh (σ : BipartiteShape) (π : D0Pattern σ)
    (h : π.2 = none) (t : Fin 2) : (d0Decorated σ π).dec t ≠ (d0Decorated σ π).out := by
  rcases π with ⟨_ | s, _ | x⟩
  · fin_cases t
    · exact Fin.succ_ne_zero _
    · exact Fin.succ_ne_zero _
  · simp at h
  · fin_cases t
    · exact Fin.succ_ne_zero _
    · exact Fin.succ_ne_zero _
  · simp at h

/-- For a valid term with a fresh output circle, the linearized row has the entry `2` at the output
circle (only `β = 0` is valid at a zero index, and no degree-one decoration hits it). -/
private theorem d0Row_out_of_fresh (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) (hc : d0Coeff σ d m π β b ≠ 0) (h : π.2 = none) :
    d0Row σ π β b (d0Decorated σ π).out = 2 := by
  obtain ⟨hβ, -⟩ := d0_valid_of_coeff_ne_zero σ π β b hc
  have hz := d0Decorated_index_out_of_fresh σ π h (d0Decorated σ π).sq
  rw [hz] at hβ
  show linIndex 2 _ _ b _ = 2
  rw [linIndex_of_forall_ne 2 _ _ b _ (d0Decorated_dec_ne_out_of_fresh σ π h)]
  unfold h2Row h2Index
  rw [Function.update_self, hz]
  omega

/-- For admissible `σ`, if a square is removed (`rs = 1`), the linearized row is zero: the removed
square is the decorated one, since every other square is active. -/
private theorem d0Row_eq_zero_of_removedSquares_eq_one (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (hrs : d0RemovedSquares σ π β b = 1) : ∀ w, d0Row σ π β b w = 0 := by
  have h := (squares_sub_card_keptSquares_eq_one_iff (d0Raw σ π β b) (d0Decorated σ π).sq
    (fun u hu => by
      obtain ⟨w, hw⟩ := d0Decorated_square_active σ hσ π u hu
      exact ⟨w, fun h => hw ((d0Raw_index_of_ne σ π β b u w hu).symm.trans h)⟩)).mp hrs
  exact fun w => (d0Raw_index_of_eq σ π β b rfl w).symm.trans (h w)

/-- For `L ≠ R` and a valid term, each decoration is hit once: the linearized row at it is the
row after the `h₂` branch there, plus or minus one. -/
private theorem d0Row_dec_add (σ : BipartiteShape) (hLR : σ.left ≠ σ.right) (π : D0Pattern σ)
    (β : Fin 3) (b : Fin 2 → Bool) (hc : d0Coeff σ d m π β b ≠ 0) (i : Fin 2) :
    ∃ low : ℕ, low ≤ 1 ∧ d0Row σ π β b ((d0Decorated σ π).dec i) + 2 * low =
      h2Row ((d0Decorated σ π).shape.index (d0Decorated σ π).sq) (d0Decorated σ π).out β
        ((d0Decorated σ π).dec i) + 1 := by
  obtain ⟨-, hv⟩ := d0_valid_of_coeff_ne_zero σ π β b hc
  have hne := d0Decorated_dec_ne σ hLR π
  have hS : (∑ t : Fin 2, if (d0Decorated σ π).dec t = (d0Decorated σ π).dec i then (1 : ℕ)
      else 0) = 1 := by
    rw [Fin.sum_univ_two]
    fin_cases i
    · simp [Ne.symm hne]
    · simp [hne]
  obtain ⟨low, hlow, hl⟩ := exists_linIndex_add_two_mul_eq_of_valid 2 _ _ b hv
    ((d0Decorated σ π).dec i)
  rw [hS] at hlow hl
  exact ⟨low, hlow, hl⟩

/-- **The zeroable rows.** For admissible `σ` with `L ≠ R`, a valid term removes a square only
for an old lift sample `u` and an old output circle `x`, where the row of `u` vanishes off
`{L, R, x}`, is odd at both boundaries and has row sum `≤ 4`. -/
theorem d0_row_of_removedSquares_eq_one (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hLR : σ.left ≠ σ.right) (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (hc : d0Coeff σ d m π β b ≠ 0) (hrs : d0RemovedSquares σ π β b = 1) :
    ∃ u x, π = (some u, some x) ∧
      (∀ w, w ≠ σ.left → w ≠ σ.right → w ≠ x → σ.index u w = 0) ∧
      Odd (σ.index u σ.left) ∧ Odd (σ.index u σ.right) ∧ ∑ w, σ.index u w ≤ 4 := by
  have hz := d0Row_eq_zero_of_removedSquares_eq_one σ hσ π β b hrs
  obtain ⟨hβ, -⟩ := d0_valid_of_coeff_ne_zero σ π β b hc
  -- a fresh lift sample leaves an odd entry at `dec 0`
  have h1 : π.1 ≠ none := by
    intro h1
    obtain ⟨low, hlow, hl⟩ := d0Row_dec_add σ hLR π β b hc 0
    have hr := d0Decorated_index_sq_of_fresh σ π h1
    rw [hz] at hl
    rw [hr] at hβ
    unfold h2Row h2Index at hl
    by_cases ho : (d0Decorated σ π).dec 0 = (d0Decorated σ π).out
    · rw [ho, Function.update_self, hr] at hl
      omega
    · rw [Function.update_of_ne ho, hr] at hl
      omega
  -- a fresh output circle keeps the entry `2`
  have h2 : π.2 ≠ none := fun h2 => by
    have := d0Row_out_of_fresh σ π β b hc h2
    rw [hz] at this
    omega
  have hsum := sum_d0Row σ π β b hc
  have hlow4 := d0Lowerings_le_four β b
  obtain ⟨_ | u, _ | x⟩ := π
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact absurd rfl h2
  have hL := d0Row_dec_add σ hLR (some u, some x) β b hc 0
  have hR := d0Row_dec_add σ hLR (some u, some x) β b hc 1
  have hzL := hz σ.left
  have hzR := hz σ.right
  refine ⟨u, x, rfl, fun w hwL hwR hwx => ?_, ?_, ?_, ?_⟩
  · exact (d0Row_of_ne σ (some u, some x) β b w hwx
      (Fin.forall_fin_two.mpr ⟨hwL.symm, hwR.symm⟩)).symm.trans (hz w)
  · obtain ⟨low, hlow, hl⟩ := hL
    change linIndex 2 _ _ b σ.left + 2 * low =
      Function.update (σ.index u) x (h2Index (σ.index u x) β) σ.left + 1 at hl
    change linIndex 2 _ _ b σ.left = 0 at hzL
    change β.val ≤ σ.index u x at hβ
    rw [hzL] at hl
    rw [Nat.odd_iff]
    unfold h2Index at hl
    by_cases hx : σ.left = x
    · subst hx
      rw [Function.update_self] at hl
      omega
    · rw [Function.update_of_ne hx] at hl
      omega
  · obtain ⟨low, hlow, hl⟩ := hR
    change linIndex 2 _ _ b σ.right + 2 * low =
      Function.update (σ.index u) x (h2Index (σ.index u x) β) σ.right + 1 at hl
    change linIndex 2 _ _ b σ.right = 0 at hzR
    change β.val ≤ σ.index u x at hβ
    rw [hzR] at hl
    rw [Nat.odd_iff]
    unfold h2Index at hl
    by_cases hx : σ.right = x
    · subst hx
      rw [Function.update_self] at hl
      omega
    · rw [Function.update_of_ne hx] at hl
      omega
  · have h0 : (∑ w, d0Row σ (some u, some x) β b w) = 0 :=
      Finset.sum_eq_zero (fun w _ => hz w)
    change ((∑ w, d0Row σ (some u, some x) β b w : ℕ) : ℤ) =
      ((∑ w, σ.index u w : ℕ) : ℤ) + 4 - 2 * (d0Lowerings β b : ℤ) at hsum
    rw [h0] at hsum
    omega

/-- **Two removed circles force a common leaf square of both boundaries.** For admissible `σ`, if
two circles are removed, the lift sample is an old square `u` and every other square has index
zero at both boundary circles. -/
theorem d0_leaves_of_removedCircles_eq_two (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (h2 : d0RemovedCircles σ π β b = 2) :
    ∃ u, π.1 = some u ∧ (∀ u', u' ≠ u → σ.index u' σ.left = 0) ∧
      (∀ u', u' ≠ u → σ.index u' σ.right = 0) := by
  -- both decorations are removed
  obtain ⟨-, hL, hR⟩ := (circles_sub_card_keptCircles_eq_two_iff (d0Raw σ π β b)
    ((d0Decorated σ π).dec 0) ((d0Decorated σ π).dec 1)
    (mem_keptCircles_d0Raw_of_ne σ hσ π β b)).mp h2
  obtain ⟨_ | t, _ | x⟩ := π
  · have := d0RemovedCircles_eq_zero σ hσ (none, none) β b rfl
    omega
  · have := d0RemovedCircles_eq_zero σ hσ (none, some x) β b rfl
    omega
  · exact ⟨t, rfl,
      fun u' hu' => (d0Raw_index_of_ne σ (some t, none) β b u' _ hu').symm.trans (hL.1 u'),
      fun u' hu' => (d0Raw_index_of_ne σ (some t, none) β b u' _ hu').symm.trans (hR.1 u')⟩
  · exact ⟨t, rfl,
      fun u' hu' => (d0Raw_index_of_ne σ (some t, some x) β b u' _ hu').symm.trans (hL.1 u'),
      fun u' hu' => (d0Raw_index_of_ne σ (some t, some x) β b u' _ hu').symm.trans (hR.1 u')⟩

/-- **An isolated output needs an old lift sample and an old output circle.** For admissible `σ`,
if the output circle of a valid term has no edge in `d0Raw`, the lift sample and the output
circle are old: a fresh output circle keeps the entry `2` at the lift sample, and an old output
circle keeps an edge at an old square when the lift sample is fresh. -/
theorem d0_old_of_isolated (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool) (hc : d0Coeff σ d m π β b ≠ 0)
    (hiso : ∀ u, (d0Raw σ π β b).index u (d0Raw σ π β b).left = 0) :
    π.1 ≠ none ∧ π.2 ≠ none := by
  rw [d0Raw_left σ π β b] at hiso
  have h2 : π.2 ≠ none := by
    intro h2
    have h := (d0Raw_index_of_eq σ π β b rfl _).symm.trans (hiso (d0Decorated σ π).sq)
    rw [d0Row_out_of_fresh σ π β b hc h2] at h
    exact absurd h (by norm_num)
  refine ⟨fun h1 => ?_, h2⟩
  obtain ⟨u, hu, huq⟩ :=
    d0Decorated_exists_index_ne_zero σ hσ π (d0Decorated σ π).out (fun h => absurd h h2)
  exact hu ((d0Raw_index_of_ne σ π β b u _ (huq h1)).symm.trans (hiso u))

/-! ## The order rules -/

/-- **No square is removed under (H\*) "no zeroable row".** For admissible `σ` with `L ≠ R` in
which every square whose row vanishes off `{L, R, c}` for some circle `c` and is odd at both
boundaries has row sum `≥ 6`, every valid term removes no square: `rs = 0`. -/
theorem d0RemovedSquares_eq_zero_of_noZeroableRow (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) (hLR : σ.left ≠ σ.right)
    (hrow : ∀ (u : Fin σ.squares) (c : Fin σ.circles),
      (∀ w, w ≠ σ.left → w ≠ σ.right → w ≠ c → σ.index u w = 0) →
      Odd (σ.index u σ.left) → Odd (σ.index u σ.right) → 6 ≤ ∑ w, σ.index u w)
    (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool) (hc : d0Coeff σ d m π β b ≠ 0) :
    d0RemovedSquares σ π β b = 0 := by
  have h1 := d0RemovedSquares_le_one σ hσ π β b
  by_contra h0
  obtain ⟨u, x, -, hsupp, hLo, hRo, hsum⟩ :=
    d0_row_of_removedSquares_eq_one σ hσ hLR π β b hc (by omega)
  have := hrow u x hsupp hLo hRo
  omega

/-- **Order rule under (H\*) "no zeroable row".** For admissible `σ` with `L ≠ R` in which every
square whose row vanishes off `{L, R, c}` for some circle `c` and is odd at both boundaries has
row sum `≥ 6`, every valid term has `d0EffTwice ≤ 2e(σ) − 1`, and `≤ 2e(σ) − 2` when the output
circle is old. -/
theorem d0EffTwice_le_of_noZeroableRow (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hLR : σ.left ≠ σ.right)
    (hrow : ∀ (u : Fin σ.squares) (c : Fin σ.circles),
      (∀ w, w ≠ σ.left → w ≠ σ.right → w ≠ c → σ.index u w = 0) →
      Odd (σ.index u σ.left) → Odd (σ.index u σ.right) → 6 ≤ ∑ w, σ.index u w)
    (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool) (hc : d0Coeff σ d m π β b ≠ 0) :
    d0EffTwice σ π β b ≤ GeometricWord.twiceExponent σ - 1 - (if π.2 = none then 0 else 1) := by
  have hrs := d0RemovedSquares_eq_zero_of_noZeroableRow σ hσ hLR hrow π β b hc
  rw [d0EffTwice_eq σ π β b hc, hrs]
  have hrc := d0RemovedCircles_le_two σ hσ π β b
  rcases π with ⟨_ | t, _ | x⟩
  · have h0 := d0RemovedCircles_eq_zero σ hσ (none, none) β b rfl
    have hf : d0FreshWeight (σ := σ) (none, none) = 3 := rfl
    have hi : (if ((none, none) : D0Pattern σ).2 = none then (0 : ℤ) else 1) = 0 := rfl
    rw [hi]
    omega
  · have h0 := d0RemovedCircles_eq_zero σ hσ (none, some x) β b rfl
    have hf : d0FreshWeight (σ := σ) (none, some x) = 2 := rfl
    have hi : (if ((none, some x) : D0Pattern σ).2 = none then (0 : ℤ) else 1) = 1 := rfl
    rw [hi]
    omega
  · have hf : d0FreshWeight (σ := σ) (some t, none) = 1 := rfl
    have hi : (if ((some t, none) : D0Pattern σ).2 = none then (0 : ℤ) else 1) = 0 := rfl
    rw [hi]
    omega
  · have hf : d0FreshWeight (σ := σ) (some t, some x) = 0 := rfl
    have hi : (if ((some t, some x) : D0Pattern σ).2 = none then (0 : ℤ) else 1) = 1 := rfl
    rw [hi]
    omega

/-- **Order rule under (Hncl) "no square is the only neighbor of both boundaries".** For
admissible `σ` with `L ≠ R` in which every square has another square adjacent to the left or to the
right boundary circle, every valid term has `d0EffTwice ≤ 2e(σ) − 1`. -/
theorem d0EffTwice_le_of_noCommonLeaf (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hLR : σ.left ≠ σ.right)
    (hncl : ∀ u : Fin σ.squares, (∃ u', u' ≠ u ∧ σ.index u' σ.left ≠ 0) ∨
      (∃ u', u' ≠ u ∧ σ.index u' σ.right ≠ 0))
    (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool) (hc : d0Coeff σ d m π β b ≠ 0) :
    d0EffTwice σ π β b ≤ GeometricWord.twiceExponent σ - 1 := by
  have hrc : d0RemovedCircles σ π β b ≤ 1 := by
    have h2 := d0RemovedCircles_le_two σ hσ π β b
    by_contra h
    obtain ⟨u, -, hL, hR⟩ := d0_leaves_of_removedCircles_eq_two σ hσ π β b (by omega)
    rcases hncl u with ⟨u', hu', hne⟩ | ⟨u', hu', hne⟩
    · exact hne (hL u' hu')
    · exact hne (hR u' hu')
  have hrs := d0RemovedSquares_le_one σ hσ π β b
  have hrs1 : d0RemovedSquares σ π β b = 1 → π.1 ≠ none ∧ π.2 ≠ none := by
    intro h
    obtain ⟨u, x, hπ, -⟩ := d0_row_of_removedSquares_eq_one σ hσ hLR π β b hc h
    rw [hπ]
    exact ⟨Option.some_ne_none u, Option.some_ne_none x⟩
  rw [d0EffTwice_eq σ π β b hc]
  rcases π with ⟨_ | t, _ | x⟩
  · have h0 := d0RemovedCircles_eq_zero σ hσ (none, none) β b rfl
    have hf : d0FreshWeight (σ := σ) (none, none) = 3 := rfl
    have h1 : d0RemovedSquares σ (none, none) β b ≠ 1 := fun h => (hrs1 h).1 rfl
    omega
  · have h0 := d0RemovedCircles_eq_zero σ hσ (none, some x) β b rfl
    have hf : d0FreshWeight (σ := σ) (none, some x) = 2 := rfl
    have h1 : d0RemovedSquares σ (none, some x) β b ≠ 1 := fun h => (hrs1 h).1 rfl
    omega
  · have hf : d0FreshWeight (σ := σ) (some t, none) = 1 := rfl
    have h1 : d0RemovedSquares σ (some t, none) β b ≠ 1 := fun h => (hrs1 h).2 rfl
    omega
  · have hf : d0FreshWeight (σ := σ) (some t, some x) = 0 := rfl
    omega

/-- **An active square of `d0Raw`.** For admissible `σ`, if no square is removed or `σ` has at
least two squares, some square of `d0Raw` has a nonzero index: in the first case every square is
kept, in the second a square other than the decorated one is active by admissibility. -/
theorem d0Raw_exists_index_ne_zero (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (h : d0RemovedSquares σ π β b = 0 ∨ 2 ≤ σ.squares) :
    ∃ u w, (d0Raw σ π β b).index u w ≠ 0 := by
  rcases h with h | h
  · by_contra hn
    have hall : ∀ u, u ∉ (d0Raw σ π β b).keptSquares := fun u =>
      (notMem_keptSquares_iff _ u).mpr (fun w => by_contra fun hw => hn ⟨u, w, hw⟩)
    have hempty : (d0Raw σ π β b).keptSquares = ∅ := Finset.eq_empty_of_forall_notMem hall
    have hpos : 0 < (d0Raw σ π β b).squares := (d0Decorated σ π).sq.pos
    unfold d0RemovedSquares at h
    rw [hempty, Finset.card_empty] at h
    omega
  · have h2 : 2 ≤ (d0Raw σ π β b).squares := by
      have := d0Decorated_squares σ π
      change 2 ≤ (d0Decorated σ π).shape.squares
      omega
    have : Nontrivial (Fin (d0Raw σ π β b).squares) := Fin.nontrivial_iff_two_le.mpr h2
    obtain ⟨u, hu⟩ := exists_ne (α := Fin (d0Raw σ π β b).squares) (d0Decorated σ π).sq
    obtain ⟨w, hw⟩ := d0Decorated_square_active σ hσ π u hu
    exact ⟨u, w, fun h' => hw ((d0Raw_index_of_ne σ π β b u w hu).symm.trans h')⟩

/-! ## The coefficient bound -/

/-- A property of `σ` preserved by `addSquare`, `addCircle` and `withBoundary` holds for every
decorated shape of `σ`. -/
private theorem d0Decorated_shape_induction (P : BipartiteShape → Prop)
    (hS : ∀ ρ, P ρ → P ρ.addSquare) (hC : ∀ ρ, P ρ → P ρ.addCircle)
    (hB : ∀ ρ L R, P ρ → P (ρ.withBoundary L R)) (σ : BipartiteShape) (hσ : P σ)
    (π : D0Pattern σ) : P (d0Decorated σ π).shape := by
  rcases π with ⟨_ | t, _ | x⟩
  · exact hB _ _ _ (hC _ (hS _ hσ))
  · exact hB _ _ _ (hS _ hσ)
  · exact hB _ _ _ (hC _ hσ)
  · exact hB _ _ _ hσ

/-- Decorating keeps a bound on the indices. -/
private theorem d0Decorated_index_le (σ : BipartiteShape) {I : ℕ}
    (hI : ∀ u w, σ.index u w ≤ I) (π : D0Pattern σ) :
    ∀ u w, (d0Decorated σ π).shape.index u w ≤ I :=
  d0Decorated_shape_induction (fun ρ => ∀ u w, ρ.index u w ≤ I)
    (fun ρ h => index_addSquare_le ρ h) (fun ρ h => index_addCircle_le ρ h)
    (fun _ _ _ h => h) σ hI π

/-- If every entry of `r` is at most `I`, every entry after an `h₂` branch is at most `I + 2`. -/
private theorem h2Row_le {n : ℕ} (r : Fin n → ℕ) (a : Fin n) (β : Fin 3) {I : ℕ}
    (hr : ∀ w, r w ≤ I) (w : Fin n) : h2Row r a β w ≤ I + 2 := by
  unfold h2Row h2Index
  have := hr w
  by_cases hw : w = a
  · subst hw
    rw [Function.update_self]
    omega
  · rw [Function.update_of_ne hw]
    omega

/-- Two decorations hit any circle at most twice. -/
private theorem card_filter_dec_le_two {α : Type*} [DecidableEq α] (D : Fin 2 → α) (w : α) :
    (Finset.univ.filter fun t => D t = w).card ≤ 2 :=
  le_of_le_of_eq (Finset.card_filter_le _ _) (by simp)

/-- If every index of `σ` is at most `I`, the coefficient of a term is at most
`(2I+4)⁴ d^{rc} m^{rs} / d^{low}` in absolute value, with `rc`, `rs` the numbers of removed circles
and squares and `low` the number of lowerings. -/
theorem abs_d0Coeff_le (σ : BipartiteShape) {I : ℕ} (hI : ∀ u w, σ.index u w ≤ I)
    (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    |d0Coeff σ d m π β b| ≤ ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (d : ℝ) ^ d0RemovedCircles σ π β b *
      (m : ℝ) ^ d0RemovedSquares σ π β b / (d : ℝ) ^ d0Lowerings β b := by
  have hrow := d0Decorated_index_le σ hI π (d0Decorated σ π).sq
  have hh2 : |h2Coeff d ((d0Decorated σ π).shape.index (d0Decorated σ π).sq
      (d0Decorated σ π).out) β| ≤ ((2 * I + 2 : ℕ) : ℝ) ^ β.val / (d : ℝ) ^ β.val :=
    abs_h2Coeff_le d _ β (hrow _)
  have hcount : ∀ w, h2Row ((d0Decorated σ π).shape.index (d0Decorated σ π).sq)
      (d0Decorated σ π).out β w +
        (Finset.univ.filter fun t => (d0Decorated σ π).dec t = w).card ≤ (I + 3) + 1 := by
    intro w
    have h1 := h2Row_le _ (d0Decorated σ π).out β hrow w
    have h2 := card_filter_dec_le_two (d0Decorated σ π).dec w
    omega
  have hlin : |linCoeff d 2 (h2Row ((d0Decorated σ π).shape.index (d0Decorated σ π).sq)
      (d0Decorated σ π).out β) (d0Decorated σ π).dec b| ≤
        (((I + 3 : ℕ) : ℝ) / d) ^ (Finset.univ.filter fun t => b t = false).card :=
    abs_linCoeff_le d (I + 3) 2 _ _ b hcount
  have hpf : ((d0Raw σ π β b).pruneFactor d m : ℝ) ≤
      (m : ℝ) ^ d0RemovedSquares σ π β b * (d : ℝ) ^ d0RemovedCircles σ π β b := by
    exact_mod_cast pruneFactor_le (d0Raw σ π β b) d m
  have hlow : β.val + (Finset.univ.filter fun t => b t = false).card ≤ 4 :=
    d0Lowerings_le_four β b
  have hI1 : (1 : ℝ) ≤ ((2 * I + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * I + 4)
  have hA : ((2 * I + 2 : ℕ) : ℝ) ≤ ((2 * I + 4 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * I + 2 ≤ 2 * I + 4)
  have hB : ((I + 3 : ℕ) : ℝ) ≤ ((2 * I + 4 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : I + 3 ≤ 2 * I + 4)
  set l := (Finset.univ.filter fun t => b t = false).card with hl
  have hL : d0Lowerings β b = β.val + l := rfl
  unfold d0Coeff
  rw [abs_mul, abs_mul, Nat.abs_cast, hL]
  calc |h2Coeff d ((d0Decorated σ π).shape.index (d0Decorated σ π).sq (d0Decorated σ π).out) β| *
        |linCoeff d 2 (h2Row ((d0Decorated σ π).shape.index (d0Decorated σ π).sq)
          (d0Decorated σ π).out β) (d0Decorated σ π).dec b| *
        ((d0Raw σ π β b).pruneFactor d m : ℝ)
      ≤ (((2 * I + 2 : ℕ) : ℝ) ^ β.val / (d : ℝ) ^ β.val) * (((I + 3 : ℕ) : ℝ) / d) ^ l *
          ((m : ℝ) ^ d0RemovedSquares σ π β b * (d : ℝ) ^ d0RemovedCircles σ π β b) :=
        mul_le_mul (mul_le_mul hh2 hlin (abs_nonneg _) (by positivity)) hpf (Nat.cast_nonneg _)
          (by positivity)
    _ = ((2 * I + 2 : ℕ) : ℝ) ^ β.val * ((I + 3 : ℕ) : ℝ) ^ l *
          ((d : ℝ) ^ d0RemovedCircles σ π β b * (m : ℝ) ^ d0RemovedSquares σ π β b /
            (d : ℝ) ^ (β.val + l)) := by
        rw [div_pow, pow_add]
        ring
    _ ≤ ((2 * I + 4 : ℕ) : ℝ) ^ β.val * ((2 * I + 4 : ℕ) : ℝ) ^ l *
          ((d : ℝ) ^ d0RemovedCircles σ π β b * (m : ℝ) ^ d0RemovedSquares σ π β b /
            (d : ℝ) ^ (β.val + l)) := by
        gcongr
    _ = ((2 * I + 4 : ℕ) : ℝ) ^ (β.val + l) *
          ((d : ℝ) ^ d0RemovedCircles σ π β b * (m : ℝ) ^ d0RemovedSquares σ π β b /
            (d : ℝ) ^ (β.val + l)) := by
        ring
    _ ≤ ((2 * I + 4 : ℕ) : ℝ) ^ 4 *
          ((d : ℝ) ^ d0RemovedCircles σ π β b * (m : ℝ) ^ d0RemovedSquares σ π β b /
            (d : ℝ) ^ (β.val + l)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hI1 hlow) (by positivity)
    _ = ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (d : ℝ) ^ d0RemovedCircles σ π β b *
          (m : ℝ) ^ d0RemovedSquares σ π β b / (d : ℝ) ^ (β.val + l) := by
        ring

/-! ## Size, indices, active degrees and Hermite factorial weight of the term shapes -/

/-- Every term shape has at most two more vertices than `σ`. -/
theorem d0Shape_size_le (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    (d0Shape σ π β b).squares + (d0Shape σ π β b).circles ≤ σ.squares + σ.circles + 2 := by
  have h1 : (d0Shape σ π β b).squares ≤ (d0Decorated σ π).shape.squares :=
    le_of_le_of_eq (Finset.card_le_univ (d0Raw σ π β b).keptSquares) (Fintype.card_fin _)
  have h2 : (d0Shape σ π β b).circles ≤ (d0Decorated σ π).shape.circles :=
    le_of_le_of_eq (Finset.card_le_univ (d0Raw σ π β b).keptCircles) (Fintype.card_fin _)
  have h3 := d0Decorated_squares σ π
  have h4 := d0Decorated_circles σ π
  have h5 : (if π.1 = none then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h6 : (if π.2 = none then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

/-- If `L ≠ R` and every index of `σ` is at most `I`, every entry of the linearized row is at most
`I + 3`: the `h₂` branch raises an entry by at most two, and the two decorations sit at distinct
circles, so they raise an entry by at most one. -/
private theorem d0Row_le (σ : BipartiteShape) (hLR : σ.left ≠ σ.right) {I : ℕ}
    (hI : ∀ u w, σ.index u w ≤ I) (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool)
    (w : Fin (d0Decorated σ π).shape.circles) : d0Row σ π β b w ≤ I + 3 := by
  have hrow := d0Decorated_index_le σ hI π (d0Decorated σ π).sq
  have h1 := linIndex_le_add_card 2 (h2Row ((d0Decorated σ π).shape.index (d0Decorated σ π).sq)
    (d0Decorated σ π).out β) (d0Decorated σ π).dec b w
  have h2 := h2Row_le _ (d0Decorated σ π).out β hrow w
  have hne := d0Decorated_dec_ne σ hLR π
  have h3 : (Finset.univ.filter fun t => (d0Decorated σ π).dec t = w).card ≤ 1 := by
    rw [Finset.card_filter, Fin.sum_univ_two]
    by_cases h0 : (d0Decorated σ π).dec 0 = w
    · have h1' : ¬(d0Decorated σ π).dec 1 = w := fun h1' => hne (h0.trans h1'.symm)
      rw [ite_eq_left h0, ite_eq_right h1']
    · rw [ite_eq_right h0]
      split_ifs <;> omega
  show linIndex 2 _ _ b w ≤ I + 3
  omega

/-- If `L ≠ R` and every index of `σ` is at most `I`, every index of a term shape is at most
`I + 3`. -/
theorem d0Shape_index_le (σ : BipartiteShape) (hLR : σ.left ≠ σ.right) {I : ℕ}
    (hI : ∀ u w, σ.index u w ≤ I) (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    ∀ u w, (d0Shape σ π β b).index u w ≤ I + 3 := by
  have hraw : ∀ (u : Fin (d0Decorated σ π).shape.squares)
      (w : Fin (d0Decorated σ π).shape.circles), (d0Raw σ π β b).index u w ≤ I + 3 := by
    intro u w
    by_cases hu : u = (d0Decorated σ π).sq
    · rw [d0Raw_index_of_eq σ π β b hu w]
      exact d0Row_le σ hLR hI π β b w
    · rw [d0Raw_index_of_ne σ π β b u w hu]
      exact (d0Decorated_index_le σ hI π u w).trans (Nat.le_add_right I 3)
  -- the pruned shape keeps a subset of the entries
  exact fun u w => hraw _ _

/-- Decorating keeps a bound on the active degrees. -/
private theorem d0Decorated_activeDegree_le (σ : BipartiteShape) {Δ : ℕ}
    (hΔ : ∀ x, GeometricWord.activeDegree σ x ≤ Δ) (π : D0Pattern σ) :
    ∀ x, GeometricWord.activeDegree (d0Decorated σ π).shape x ≤ Δ :=
  d0Decorated_shape_induction (fun ρ => ∀ x, GeometricWord.activeDegree ρ x ≤ Δ)
    (fun ρ h => activeDegree_addSquare_le ρ h)
    (fun ρ h => activeDegree_addCircle_le ρ h)
    (fun ρ L R h => activeDegree_withBoundary_le ρ L R h) σ hΔ π

/-- Every active degree of a term shape is at most three more than the largest active degree
of `σ`: the decorated row changes at the circles `L`, `R` and the output circle. -/
theorem d0Shape_activeDegree_le (σ : BipartiteShape) {Δ : ℕ}
    (hΔ : ∀ x, GeometricWord.activeDegree σ x ≤ Δ) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) : ∀ x, GeometricWord.activeDegree (d0Shape σ π β b) x ≤ Δ + 3 := by
  have hcard : (insert (d0Decorated σ π).out (Finset.univ.image (d0Decorated σ π).dec)).card ≤
      3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans_eq (Finset.card_fin 2)) 1)
  have hraw : ∀ x, GeometricWord.activeDegree (d0Raw σ π β b) x ≤ Δ + 3 := fun x =>
    (activeDegree_setRow_le (d0Decorated σ π).shape (d0Decorated σ π).sq (d0Row σ π β b)
      (insert (d0Decorated σ π).out (Finset.univ.image (d0Decorated σ π).dec))
      (fun w hw => by
        have h1 : w ≠ (d0Decorated σ π).out := fun h => hw (Finset.mem_insert.mpr (Or.inl h))
        have h2 : ∀ t, (d0Decorated σ π).dec t ≠ w := fun t h =>
          hw (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h⟩)))
        exact d0Row_of_ne σ π β b w h1 h2) x).trans
      (Nat.add_le_add (d0Decorated_activeDegree_le σ hΔ π x) hcard)
  exact activeDegree_prune_le (d0Raw σ π β b) hraw

private theorem hermiteFactorialWeight_d0Decorated (σ : BipartiteShape) (π : D0Pattern σ) :
    GeometricWord.hermiteFactorialWeight (d0Decorated σ π).shape =
      GeometricWord.hermiteFactorialWeight σ :=
  d0Decorated_shape_induction
    (fun ρ => GeometricWord.hermiteFactorialWeight ρ = GeometricWord.hermiteFactorialWeight σ)
    (fun ρ h => (hermiteFactorialWeight_addSquare ρ).trans h)
    (fun ρ h => (hermiteFactorialWeight_addCircle ρ).trans h) (fun _ _ _ h => h) σ rfl π

/-- Replacing one entry: `∏_w (update r j x w)! · (r j)! = (∏_w (r w)!) · x!`. -/
private theorem prod_factorial_update {n : ℕ} (r : Fin n → ℕ) (j : Fin n) (x : ℕ) :
    (∏ w, (Function.update r j x w).factorial) * (r j).factorial =
      (∏ w, (r w).factorial) * x.factorial := by
  have e1 := Fintype.prod_eq_mul_prod_compl j (fun w => (Function.update r j x w).factorial)
  have e2 := Fintype.prod_eq_mul_prod_compl j (fun w => (r w).factorial)
  have hrest : (∏ w ∈ ({j}ᶜ : Finset (Fin n)), (Function.update r j x w).factorial) =
      ∏ w ∈ ({j}ᶜ : Finset (Fin n)), (r w).factorial :=
    Finset.prod_congr rfl (fun w hw => by
      rw [Function.update_of_ne (by simpa using hw)])
  rw [e1, e2, hrest, Function.update_self]
  ring

/-- If every entry of `r` is at most `I`, an `h₂` branch multiplies `∏_w (r w)!` by at most
`(I + 2)(I + 1)`. -/
private theorem prod_factorial_h2Row_le {n : ℕ} (r : Fin n → ℕ) (a : Fin n) (β : Fin 3)
    {I : ℕ} (hr : ∀ w, r w ≤ I) :
    ∏ w, (h2Row r a β w).factorial ≤ (∏ w, (r w).factorial) * ((I + 2) * (I + 1)) := by
  have h1 := prod_factorial_update r a (h2Index (r a) β)
  have h2 : (h2Index (r a) β).factorial ≤ (r a).factorial * ((I + 2) * (I + 1)) := by
    have hk : h2Index (r a) β ≤ r a + 1 + 1 := by unfold h2Index; omega
    have hra := hr a
    calc (h2Index (r a) β).factorial ≤ (r a + 1 + 1).factorial := Nat.factorial_le hk
      _ = (r a + 1 + 1) * ((r a + 1) * (r a).factorial) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]
      _ ≤ (I + 2) * ((I + 1) * (r a).factorial) := by
          apply Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
      _ = (r a).factorial * ((I + 2) * (I + 1)) := by ring
  have hpos : 0 < (r a).factorial := Nat.factorial_pos _
  unfold h2Row
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc (∏ w, (Function.update r a (h2Index (r a) β) w).factorial) * (r a).factorial
      = (∏ w, (r w).factorial) * (h2Index (r a) β).factorial := h1
    _ ≤ (∏ w, (r w).factorial) * ((r a).factorial * ((I + 2) * (I + 1))) :=
        Nat.mul_le_mul_left _ h2
    _ = (∏ w, (r w).factorial) * ((I + 2) * (I + 1)) * (r a).factorial := by ring

/-- Linearizing `k` decorations into a row with entries `≤ M` multiplies `∏ (row entries)!` by at
most `(M + k)^k`. -/
private theorem prod_factorial_linIndex_le {n : ℕ} :
    ∀ (k M : ℕ) (r : Fin n → ℕ) (D : Fin k → Fin n) (b : Fin k → Bool), (∀ w, r w ≤ M) →
      ∏ w, (linIndex k r D b w).factorial ≤ (∏ w, (r w).factorial) * (M + k) ^ k
  | 0, M, r, _, _, _ => by simp [linIndex]
  | k + 1, M, r, D, b, hr => by
      obtain ⟨x, hx⟩ : ∃ x, x = (if b 0 then r (D 0) + 1 else r (D 0) - 1) := ⟨_, rfl⟩
      have hx1 : x ≤ r (D 0) + 1 := by rw [hx]; split_ifs <;> omega
      have hr1 : ∀ w, Function.update r (D 0) x w ≤ M + 1 := by
        intro w
        have := hr w
        by_cases hw : w = D 0
        · subst hw
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne hw]
          omega
      have hIH := prod_factorial_linIndex_le k (M + 1) (Function.update r (D 0) x) (Fin.tail D)
        (Fin.tail b) hr1
      have hstep : ∏ w, (Function.update r (D 0) x w).factorial ≤
          (∏ w, (r w).factorial) * (M + 1) := by
        have h1 := prod_factorial_update r (D 0) x
        have h2 : x.factorial ≤ (r (D 0)).factorial * (M + 1) := by
          have hD := hr (D 0)
          calc x.factorial ≤ (r (D 0) + 1).factorial := Nat.factorial_le hx1
            _ = (r (D 0) + 1) * (r (D 0)).factorial := Nat.factorial_succ _
            _ ≤ (M + 1) * (r (D 0)).factorial := Nat.mul_le_mul_right _ (by omega)
            _ = (r (D 0)).factorial * (M + 1) := by ring
        have hpos : 0 < (r (D 0)).factorial := Nat.factorial_pos _
        refine Nat.le_of_mul_le_mul_right ?_ hpos
        calc (∏ w, (Function.update r (D 0) x w).factorial) * (r (D 0)).factorial
            = (∏ w, (r w).factorial) * x.factorial := h1
          _ ≤ (∏ w, (r w).factorial) * ((r (D 0)).factorial * (M + 1)) :=
              Nat.mul_le_mul_left _ h2
          _ = (∏ w, (r w).factorial) * (M + 1) * (r (D 0)).factorial := by ring
      show ∏ w, (linIndex k (Function.update r (D 0)
        (if b 0 then r (D 0) + 1 else r (D 0) - 1)) (Fin.tail D) (Fin.tail b) w).factorial ≤ _
      rw [← hx]
      calc ∏ w, (linIndex k (Function.update r (D 0) x) (Fin.tail D) (Fin.tail b) w).factorial
          ≤ (∏ w, (Function.update r (D 0) x w).factorial) * (M + 1 + k) ^ k := hIH
        _ ≤ (∏ w, (r w).factorial) * (M + 1) * (M + 1 + k) ^ k := Nat.mul_le_mul_right _ hstep
        _ ≤ (∏ w, (r w).factorial) * (M + (k + 1)) * (M + (k + 1)) ^ k := by
            apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
            exact Nat.pow_le_pow_left (by omega) _
        _ = (∏ w, (r w).factorial) * (M + (k + 1)) ^ (k + 1) := by ring

/-- `(I + 2)(I + 1)(I + 4)² ≤ ((I + 3)!)³`. -/
private theorem h2_lin_factor_le (I : ℕ) :
    (I + 2) * (I + 1) * (I + 2 + 2) ^ 2 ≤ ((I + 3).factorial) ^ 3 := by
  have h1 : (I + 3).factorial = (I + 2 + 1) * ((I + 1 + 1) * ((I + 1) * I.factorial)) := by
    rw [show I + 3 = I + 2 + 1 from rfl, Nat.factorial_succ, show I + 2 = I + 1 + 1 from rfl,
      Nat.factorial_succ, Nat.factorial_succ]
  have h2 : 1 ≤ I.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hA : (I + 2) * (I + 1) ≤ (I + 3).factorial := by
    rw [h1]
    calc (I + 2) * (I + 1) ≤ (I + 1 + 1) * ((I + 1) * I.factorial) :=
          Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ h2)
      _ ≤ (I + 2 + 1) * ((I + 1 + 1) * ((I + 1) * I.factorial)) :=
          Nat.le_mul_of_pos_left _ (by omega)
  have hB : I + 2 + 2 ≤ (I + 3).factorial := by
    rw [h1]
    have h3 : 2 ≤ (I + 1 + 1) * ((I + 1) * I.factorial) :=
      le_trans (by omega) (Nat.mul_le_mul (by omega : 2 ≤ I + 1 + 1)
        (Nat.mul_le_mul (by omega : 1 ≤ I + 1) h2))
    calc I + 2 + 2 ≤ (I + 2 + 1) * 2 := by omega
      _ ≤ (I + 2 + 1) * ((I + 1 + 1) * ((I + 1) * I.factorial)) := Nat.mul_le_mul_left _ h3
  calc (I + 2) * (I + 1) * (I + 2 + 2) ^ 2 = (I + 2) * (I + 1) * (I + 2 + 2) * (I + 2 + 2) := by
        ring
    _ ≤ (I + 3).factorial * (I + 3).factorial * (I + 3).factorial :=
        Nat.mul_le_mul (Nat.mul_le_mul hA hB) hB
    _ = ((I + 3).factorial) ^ 3 := by ring

/-- If every index of `σ` is at most `I`, the Hermite factorial weight of a term shape is at most
`((I + 3)!)³` times that of `σ`: the `h₂` branch multiplies the factorials of the decorated row
by `≤ (I + 2)(I + 1)` and each degree-one decoration by `≤ I + 4`. -/
theorem d0Shape_hermiteFactorialWeight_le (σ : BipartiteShape) {I : ℕ}
    (hI : ∀ u w, σ.index u w ≤ I) (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool) :
    GeometricWord.hermiteFactorialWeight (d0Shape σ π β b) ≤
      GeometricWord.hermiteFactorialWeight σ * ((I + 3).factorial) ^ 3 := by
  have hrow := d0Decorated_index_le σ hI π (d0Decorated σ π).sq
  have hh2 := prod_factorial_h2Row_le ((d0Decorated σ π).shape.index (d0Decorated σ π).sq)
    (d0Decorated σ π).out β hrow
  have hlin := prod_factorial_linIndex_le 2 (I + 2)
    (h2Row ((d0Decorated σ π).shape.index (d0Decorated σ π).sq) (d0Decorated σ π).out β)
    (d0Decorated σ π).dec b (h2Row_le _ _ β hrow)
  have hF : ∏ w, (d0Row σ π β b w).factorial ≤
      (∏ w, ((d0Decorated σ π).shape.index (d0Decorated σ π).sq w).factorial) *
        ((I + 3).factorial) ^ 3 := by
    calc ∏ w, (d0Row σ π β b w).factorial
        ≤ (∏ w, (h2Row ((d0Decorated σ π).shape.index (d0Decorated σ π).sq)
            (d0Decorated σ π).out β w).factorial) * (I + 2 + 2) ^ 2 := hlin
      _ ≤ (∏ w, ((d0Decorated σ π).shape.index (d0Decorated σ π).sq w).factorial) *
            ((I + 2) * (I + 1)) * (I + 2 + 2) ^ 2 := Nat.mul_le_mul_right _ hh2
      _ = (∏ w, ((d0Decorated σ π).shape.index (d0Decorated σ π).sq w).factorial) *
            ((I + 2) * (I + 1) * (I + 2 + 2) ^ 2) := by ring
      _ ≤ (∏ w, ((d0Decorated σ π).shape.index (d0Decorated σ π).sq w).factorial) *
            ((I + 3).factorial) ^ 3 := Nat.mul_le_mul_left _ (h2_lin_factor_le I)
  have hset := hermiteFactorialWeight_setRow_mul (d0Decorated σ π).shape (d0Decorated σ π).sq
    (d0Row σ π β b)
  have hpos : 0 < ∏ w, ((d0Decorated σ π).shape.index (d0Decorated σ π).sq w).factorial :=
    Finset.prod_pos (fun w _ => Nat.factorial_pos _)
  have hraw : GeometricWord.hermiteFactorialWeight (d0Raw σ π β b) ≤
      GeometricWord.hermiteFactorialWeight (d0Decorated σ π).shape * ((I + 3).factorial) ^ 3 := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc GeometricWord.hermiteFactorialWeight (d0Raw σ π β b) *
          ∏ w, ((d0Decorated σ π).shape.index (d0Decorated σ π).sq w).factorial
        = GeometricWord.hermiteFactorialWeight (d0Decorated σ π).shape *
          ∏ w, (d0Row σ π β b w).factorial := hset
      _ ≤ GeometricWord.hermiteFactorialWeight (d0Decorated σ π).shape *
          ((∏ w, ((d0Decorated σ π).shape.index (d0Decorated σ π).sq w).factorial) *
            ((I + 3).factorial) ^ 3) := Nat.mul_le_mul_left _ hF
      _ = GeometricWord.hermiteFactorialWeight (d0Decorated σ π).shape *
          ((I + 3).factorial) ^ 3 *
            ∏ w, ((d0Decorated σ π).shape.index (d0Decorated σ π).sq w).factorial := by ring
  have hprune : GeometricWord.hermiteFactorialWeight (d0Shape σ π β b) =
      GeometricWord.hermiteFactorialWeight (d0Raw σ π β b) :=
    hermiteFactorialWeight_prune (d0Raw σ π β b)
  rw [hprune, ← hermiteFactorialWeight_d0Decorated σ π]
  exact hraw

/-! ## One term: coefficient times weight -/

/-- The squares of a term shape and the removed squares make up the decorated squares. -/
private theorem d0Shape_squares_add (σ : BipartiteShape) (π : D0Pattern σ) (β : Fin 3)
    (b : Fin 2 → Bool) :
    (d0Shape σ π β b).squares + d0RemovedSquares σ π β b =
      σ.squares + (if π.1 = none then 1 else 0) := by
  have h1 : (d0Shape σ π β b).squares = (d0Raw σ π β b).keptSquares.card := rfl
  have h2 : (d0Raw σ π β b).keptSquares.card ≤ (d0Raw σ π β b).squares :=
    le_of_le_of_eq (Finset.card_le_univ _) (Fintype.card_fin _)
  have h3 : (d0Raw σ π β b).squares = (d0Decorated σ π).shape.squares := rfl
  have h4 := d0Decorated_squares σ π
  unfold d0RemovedSquares
  omega

/-- **One term: coefficient times weight**, relative to the weight of `σ`. Let every index of `σ`
be at most `I`, let `1 ≤ d` and `m = γd²/2` with `0 < γ ≤ 1`, and write
`w = GeometricWord.shapeWeight d γ`. If, for an integer `r`, the term `(π, β, b)` has
`d0EffTwice ≤ 2e(σ) + r` whenever it is valid, then
`|d0Coeff| · w(d0Shape) ≤ (2I+4)⁴ ((I+3)!)² w(σ) d^{r/2}`. -/
theorem d0Mass_le (σ : BipartiteShape) {I : ℕ} (hI : ∀ u w, σ.index u w ≤ I) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (π : D0Pattern σ) (β : Fin 3) (b : Fin 2 → Bool) (r : ℤ)
    (he : d0Coeff σ d m π β b ≠ 0 →
      d0EffTwice σ π β b ≤ GeometricWord.twiceExponent σ + r) :
    |d0Coeff σ d m π β b| * GeometricWord.shapeWeight d γ (d0Shape σ π β b) ≤
      ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (((I + 3).factorial : ℕ) : ℝ) ^ 2 *
        GeometricWord.shapeWeight d γ σ * (d : ℝ) ^ ((r : ℝ) / 2) := by
  have hx0 : (0 : ℝ) < d := by linarith
  have hB : 0 ≤ ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (((I + 3).factorial : ℕ) : ℝ) ^ 2 *
      GeometricWord.shapeWeight d γ σ * (d : ℝ) ^ ((r : ℝ) / 2) := by
    have := GeometricWord.shapeWeight_nonneg d hγ0.le σ
    positivity
  by_cases hc0 : d0Coeff σ d m π β b = 0
  · rw [hc0, abs_zero, zero_mul]
    exact hB
  have heff := he hc0
  unfold d0EffTwice at heff
  have hsq := d0Shape_squares_add σ π β b
  have hc := abs_d0Coeff_le (d := d) (m := m) σ hI π β b
  have hw := d0Shape_hermiteFactorialWeight_le σ hI π β b
  -- the `d`-exponent
  have heR : ((GeometricWord.twiceExponent (d0Shape σ π β b) : ℤ) : ℝ) -
      2 * (d0Lowerings β b : ℝ) + 2 * (d0RemovedCircles σ π β b : ℝ) +
        4 * (d0RemovedSquares σ π β b : ℝ) ≤
          ((GeometricWord.twiceExponent σ : ℤ) : ℝ) + (r : ℝ) := by
    exact_mod_cast heff
  have hpow : (d : ℝ) ^ d0RemovedCircles σ π β b * (d : ℝ) ^ (2 * d0RemovedSquares σ π β b) *
      (d : ℝ) ^ ((GeometricWord.twiceExponent (d0Shape σ π β b) : ℝ) / 2) /
        (d : ℝ) ^ d0Lowerings β b ≤
          (d : ℝ) ^ ((GeometricWord.twiceExponent σ : ℝ) / 2) * (d : ℝ) ^ ((r : ℝ) / 2) := by
    rw [← Real.rpow_natCast (d : ℝ) (d0RemovedCircles σ π β b),
      ← Real.rpow_natCast (d : ℝ) (2 * d0RemovedSquares σ π β b),
      ← Real.rpow_natCast (d : ℝ) (d0Lowerings β b), ← Real.rpow_add hx0, ← Real.rpow_add hx0,
      ← Real.rpow_sub hx0, ← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hd
    push_cast
    linarith
  have hm_pow : (m : ℝ) ^ d0RemovedSquares σ π β b =
      (γ / 2) ^ d0RemovedSquares σ π β b * (d : ℝ) ^ (2 * d0RemovedSquares σ π β b) := by
    rw [hm, mul_pow, ← pow_mul]
  have hcx : |d0Coeff σ d m π β b| *
      (d : ℝ) ^ ((GeometricWord.twiceExponent (d0Shape σ π β b) : ℝ) / 2) ≤
        ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (γ / 2) ^ d0RemovedSquares σ π β b *
          ((d : ℝ) ^ ((GeometricWord.twiceExponent σ : ℝ) / 2) * (d : ℝ) ^ ((r : ℝ) / 2)) := by
    have hX0 : 0 ≤ (d : ℝ) ^ ((GeometricWord.twiceExponent (d0Shape σ π β b) : ℝ) / 2) :=
      Real.rpow_nonneg hx0.le _
    calc |d0Coeff σ d m π β b| *
          (d : ℝ) ^ ((GeometricWord.twiceExponent (d0Shape σ π β b) : ℝ) / 2)
        ≤ (((2 * I + 4 : ℕ) : ℝ) ^ 4 * (d : ℝ) ^ d0RemovedCircles σ π β b *
            (m : ℝ) ^ d0RemovedSquares σ π β b / (d : ℝ) ^ d0Lowerings β b) *
            (d : ℝ) ^ ((GeometricWord.twiceExponent (d0Shape σ π β b) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hc hX0
      _ = ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (γ / 2) ^ d0RemovedSquares σ π β b *
            ((d : ℝ) ^ d0RemovedCircles σ π β b * (d : ℝ) ^ (2 * d0RemovedSquares σ π β b) *
            (d : ℝ) ^ ((GeometricWord.twiceExponent (d0Shape σ π β b) : ℝ) / 2) /
              (d : ℝ) ^ d0Lowerings β b) := by
          rw [hm_pow]
          ring
      _ ≤ ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (γ / 2) ^ d0RemovedSquares σ π β b *
            ((d : ℝ) ^ ((GeometricWord.twiceExponent σ : ℝ) / 2) * (d : ℝ) ^ ((r : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  -- the `γ`-power
  have hγpow : (γ / 2) ^ d0RemovedSquares σ π β b *
      γ ^ (((d0Shape σ π β b).squares : ℝ) / 2) ≤ γ ^ ((σ.squares : ℝ) / 2) := by
    have h1 : (γ / 2) ^ d0RemovedSquares σ π β b ≤
        γ ^ ((d0RemovedSquares σ π β b : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    calc (γ / 2) ^ d0RemovedSquares σ π β b * γ ^ (((d0Shape σ π β b).squares : ℝ) / 2)
        ≤ γ ^ ((d0RemovedSquares σ π β b : ℕ) : ℝ) *
            γ ^ (((d0Shape σ π β b).squares : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = γ ^ ((d0RemovedSquares σ π β b : ℝ) + ((d0Shape σ π β b).squares : ℝ) / 2) := by
          rw [Real.rpow_add hγ0]
      _ ≤ γ ^ ((σ.squares : ℝ) / 2) := by
          apply Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1
          have h2 : σ.squares ≤ (d0Shape σ π β b).squares + d0RemovedSquares σ π β b := by
            rw [hsq]
            exact Nat.le_add_right _ _
          have h3 : (σ.squares : ℝ) ≤ ((d0Shape σ π β b).squares : ℝ) +
              (d0RemovedSquares σ π β b : ℝ) := by exact_mod_cast h2
          have h4 : (0 : ℝ) ≤ (d0RemovedSquares σ π β b : ℝ) := Nat.cast_nonneg _
          linarith
  -- the Hermite weight
  have hW : Real.sqrt (GeometricWord.hermiteFactorialWeight (d0Shape σ π β b)) ≤
      Real.sqrt (GeometricWord.hermiteFactorialWeight σ) *
        (((I + 3).factorial : ℕ) : ℝ) ^ 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (((I + 3).factorial : ℕ) : ℝ) ^ 2),
      ← Real.sqrt_mul (Nat.cast_nonneg _)]
    apply Real.sqrt_le_sqrt
    have hF1 : (1 : ℝ) ≤ (((I + 3).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h8 : (GeometricWord.hermiteFactorialWeight (d0Shape σ π β b) : ℝ) ≤
        (GeometricWord.hermiteFactorialWeight σ : ℝ) * (((I + 3).factorial : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast hw
    calc (GeometricWord.hermiteFactorialWeight (d0Shape σ π β b) : ℝ)
        ≤ (GeometricWord.hermiteFactorialWeight σ : ℝ) * (((I + 3).factorial : ℕ) : ℝ) ^ 3 := h8
      _ ≤ (GeometricWord.hermiteFactorialWeight σ : ℝ) * (((I + 3).factorial : ℕ) : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hF1 (by norm_num)) (Nat.cast_nonneg _)
      _ = (GeometricWord.hermiteFactorialWeight σ : ℝ) *
          ((((I + 3).factorial : ℕ) : ℝ) ^ 2) ^ 2 := by ring
  unfold GeometricWord.shapeWeight
  calc |d0Coeff σ d m π β b| *
        ((d : ℝ) ^ ((GeometricWord.twiceExponent (d0Shape σ π β b) : ℝ) / 2) *
          (γ ^ (((d0Shape σ π β b).squares : ℝ) / 2) *
            Real.sqrt (GeometricWord.hermiteFactorialWeight (d0Shape σ π β b))))
      = (|d0Coeff σ d m π β b| *
          (d : ℝ) ^ ((GeometricWord.twiceExponent (d0Shape σ π β b) : ℝ) / 2)) *
          (γ ^ (((d0Shape σ π β b).squares : ℝ) / 2) *
            Real.sqrt (GeometricWord.hermiteFactorialWeight (d0Shape σ π β b))) := by ring
    _ ≤ (((2 * I + 4 : ℕ) : ℝ) ^ 4 * (γ / 2) ^ d0RemovedSquares σ π β b *
          ((d : ℝ) ^ ((GeometricWord.twiceExponent σ : ℝ) / 2) * (d : ℝ) ^ ((r : ℝ) / 2))) *
          (γ ^ (((d0Shape σ π β b).squares : ℝ) / 2) *
            Real.sqrt (GeometricWord.hermiteFactorialWeight (d0Shape σ π β b))) :=
        mul_le_mul_of_nonneg_right hcx (by positivity)
    _ = ((2 * I + 4 : ℕ) : ℝ) ^ 4 *
          ((d : ℝ) ^ ((GeometricWord.twiceExponent σ : ℝ) / 2) * (d : ℝ) ^ ((r : ℝ) / 2)) *
          ((γ / 2) ^ d0RemovedSquares σ π β b * γ ^ (((d0Shape σ π β b).squares : ℝ) / 2)) *
            Real.sqrt (GeometricWord.hermiteFactorialWeight (d0Shape σ π β b)) := by ring
    _ ≤ ((2 * I + 4 : ℕ) : ℝ) ^ 4 *
          ((d : ℝ) ^ ((GeometricWord.twiceExponent σ : ℝ) / 2) * (d : ℝ) ^ ((r : ℝ) / 2)) *
          γ ^ ((σ.squares : ℝ) / 2) *
            (Real.sqrt (GeometricWord.hermiteFactorialWeight σ) *
              (((I + 3).factorial : ℕ) : ℝ) ^ 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hγpow (by positivity)) hW
          (Real.sqrt_nonneg _) (by positivity)
    _ = ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (((I + 3).factorial : ℕ) : ℝ) ^ 2 *
          ((d : ℝ) ^ ((GeometricWord.twiceExponent σ : ℝ) / 2) *
            (γ ^ ((σ.squares : ℝ) / 2) * Real.sqrt (GeometricWord.hermiteFactorialWeight σ))) *
          (d : ℝ) ^ ((r : ℝ) / 2) := by ring

end BetaInsertion

end EllipsoidFitting.Graph
