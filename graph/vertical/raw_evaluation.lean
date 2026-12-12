import graph.horizontal.scaling

/-! # Padded raw-path cutoff on the actual vertical graph expansion

For a fixed reduced proper output, the paper's vertical correction has four
records: the proper record, a top intersection, a bottom intersection, and both
intersections. Their raw MP paths have lengths `l`, `l+1`, `l+1`, and `l+2`.
The matching multiplicities are included in the powers of `γ = 2m/d²`.

The scalar bookkeeping shows that the four multipliers `(-γ)^k/(1-γ)^2` sum to
one (`sum_multiplier`), and that truncating raw paths at `L + 2` recovers every
reduced output up to length `L` exactly, leaving two explicit boundary outputs
(`rawPathCut_sum`).

The leading linearized records are then evaluated on the concrete stem/wrap
graph matrices of an arbitrary finite framed combination: a raw path cap `L+2`
recovers the proper reduced cap `L` exactly, with two explicitly displayed
terminal tails. This is an algebraic cutoff identity; the remaining raw errors
`rawVerticalLeading + corrPrimal` and `rawSeedLeading - calR` are exactly what
the `vertical` and `seed` fields of `OriginalGraphEstimates` bound.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalRawEvaluation

/-! ### Scalar bookkeeping of the four records -/

/-- The four records grouped for each reduced vertical output. -/
inductive Kind where
  | proper | top | bottom | both
  deriving DecidableEq

instance : Fintype Kind where
  elems := {.proper, .top, .bottom, .both}
  complete k := by cases k <;> simp

/-- Number of square vertices removed by well-behaved linearization. -/
def Kind.deleted : Kind → ℕ
  | .proper => 0
  | .top | .bottom => 1
  | .both => 2

@[simp] theorem sum_kind {M : Type*} [AddCommMonoid M] (f : Kind → M) :
    (∑ k, f k) = f .proper + f .top + f .bottom + f .both := by
  have hu : (Finset.univ : Finset Kind) = {.proper, .top, .bottom, .both} := by decide
  rw [hu]
  simp [add_assoc]

theorem Kind.deleted_le_two (k : Kind) : k.deleted ≤ 2 := by cases k <;> decide

/-- Multipliers relative to the signed coefficient of the reduced output,
after including the leading contraction factors and matching multiplicities. -/
noncomputable def multiplier (γ : ℝ) (k : Kind) : ℝ :=
  (-γ) ^ k.deleted / (1 - γ) ^ 2

/-- Grouping all four records exactly cancels both normalization factors.

Paper: Quantitative-sharpening note §6.2: vertical records. -/
theorem sum_multiplier (γ : ℝ) (hγ : γ ≠ 1) : (∑ k, multiplier γ k) = 1 := by
  have hz : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  rw [sum_kind]
  simp only [multiplier, Kind.deleted, pow_zero, pow_one, neg_sq]
  field_simp
  ring

/-- A raw path cutoff is harmless only when it includes the two extra raw
steps required by every record of the reduced output. -/
noncomputable def rawPathCutMultiplier (γ : ℝ) (N l : ℕ) : ℝ :=
  ∑ k : Kind, if l + k.deleted ≤ N then multiplier γ k else 0

theorem rawPathCutMultiplier_eq_one (γ : ℝ) (hγ : γ ≠ 1)
    {N l : ℕ} (h : l + 2 ≤ N) : rawPathCutMultiplier γ N l = 1 := by
  unfold rawPathCutMultiplier
  have hk (k : Kind) : l + k.deleted ≤ N := by
    have hd := k.deleted_le_two
    omega
  simp only [ite_eq_left (hk _)]
  exact sum_multiplier γ hγ

/-- Cutting raw paths at the reduced length retains only the proper record,
so the two normalization factors do not cancel. -/
theorem rawPathCutMultiplier_at_boundary (γ : ℝ) (l : ℕ) :
    rawPathCutMultiplier γ l l = 1 / (1 - γ) ^ 2 := by
  rw [rawPathCutMultiplier, sum_kind]
  simp [Kind.deleted, multiplier]

/-- Allowing only one extra raw step still misses the both-intersections
record and gives a different coefficient. -/
theorem rawPathCutMultiplier_next_boundary (γ : ℝ) (l : ℕ) :
    rawPathCutMultiplier γ (l + 1) l = (1 - 2 * γ) / (1 - γ) ^ 2 := by
  rw [rawPathCutMultiplier, sum_kind]
  simp only [Kind.deleted]
  simp [multiplier, Kind.deleted]
  ring

/-- Truncating the raw inverse expansion two steps past the reduced cutoff
recovers every retained output exactly and leaves only two explicit boundary
outputs. The vectors `x l` can be the actual signed graph matrices.

Paper: Quantitative-sharpening note §6.2: vertical records. -/
theorem rawPathCut_sum {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (γ : ℝ) (hγ : γ ≠ 1) (L : ℕ) (x : ℕ → M) :
    (∑ l ∈ Finset.range (L + 3), rawPathCutMultiplier γ (L + 2) l • x l) =
      (∑ l ∈ Finset.range (L + 1), x l) +
        ((1 - 2 * γ) / (1 - γ) ^ 2) • x (L + 1) +
        (1 / (1 - γ) ^ 2) • x (L + 2) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hsum : (∑ l ∈ Finset.range (L + 1), rawPathCutMultiplier γ (L + 2) l • x l) =
      ∑ l ∈ Finset.range (L + 1), x l := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [rawPathCutMultiplier_eq_one γ hγ (by have := Finset.mem_range.mp hl; omega), one_smul]
  rw [hsum, rawPathCutMultiplier_at_boundary]
  rw [show L + 2 = (L + 1) + 1 by omega, rawPathCutMultiplier_next_boundary]

/-! ### Evaluation on the actual stem/wrap graph matrices -/

open Quantitative ProperRecursion

/-- The actual signed graph matrix at one reduced MP-path length. -/
noncomputable def verticalLevel {d m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ) :
    FramedCombination →ₗ[ℝ] Mat d :=
  Finsupp.linearCombination ℝ (fun q =>
    (-1 : ℝ) ^ l • (FramedShape.stem l (FramedShape.wrap q)).toShape.matrix v)

/-- Leading evaluation of all four records whose raw path fits the cap `N`,
with the contraction multipliers already included.

Paper: Quantitative-sharpening note §6.2: vertical records. -/
noncomputable def rawVerticalLeading {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (N : ℕ) : FramedCombination →ₗ[ℝ] Mat d :=
  ∑ l ∈ Finset.range (N + 1), rawPathCutMultiplier γ N l • verticalLevel v l

/-- The corresponding signed seed matrix, with its intrinsic terminal h₂ edge. -/
noncomputable def seedLevel {d m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ) : Mat d :=
  (-1 : ℝ) ^ l • (FramedShape.stem l FramedShape.leaf).toShape.matrix v

/-- Paper: Quantitative-sharpening note §6.2: vertical records. -/
noncomputable def rawSeedLeading {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (N : ℕ) : Mat d :=
  ∑ l ∈ Finset.range (N + 1), rawPathCutMultiplier γ N l • seedLevel v l

noncomputable def firstTailMultiplier (γ : ℝ) : ℝ := (1 - 2 * γ) / (1 - γ) ^ 2
noncomputable def secondTailMultiplier (γ : ℝ) : ℝ := 1 / (1 - γ) ^ 2

theorem properVerticalLift_eq_sum {d m : ℕ} (v : Fin m → Fin d → ℝ) (L : ℕ) :
    properVerticalLift v L = ∑ l ∈ Finset.range (L + 1), verticalLevel v l := by
  apply Finsupp.lhom_ext
  intro q c
  simp only [properVerticalLift, verticalLevel, Finsupp.linearCombination_single,
    LinearMap.sum_apply, Finset.smul_sum]
  exact Fin.sum_univ_eq_sum_range
    (fun l => c • ((-1 : ℝ) ^ l • (FramedShape.stem l q.wrap).toShape.matrix v)) (L + 1)

theorem verticalSeed_eq_sum {d m : ℕ} (v : Fin m → Fin d → ℝ) (L : ℕ) :
    verticalSeed v L = ∑ l ∈ Finset.range (L + 1), seedLevel v l := by
  unfold verticalSeed seedLevel
  exact Fin.sum_univ_eq_sum_range
    (fun l => (-1 : ℝ) ^ l • (FramedShape.stem l FramedShape.leaf).toShape.matrix v) (L + 1)

/-- Exact padded-cutoff identity for every finite framed graph combination.

Paper: Quantitative-sharpening note §6.2: vertical records. -/
theorem rawVerticalLeading_eq {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (hγ : γ ≠ 1) (L : ℕ) :
    rawVerticalLeading v γ (L + 2) = properVerticalLift v L +
      firstTailMultiplier γ • verticalLevel v (L + 1) +
      secondTailMultiplier γ • verticalLevel v (L + 2) := by
  rw [properVerticalLift_eq_sum]
  exact rawPathCut_sum γ hγ L (verticalLevel v)

/-- Paper: Quantitative-sharpening note §6.2: vertical records. -/
theorem rawSeedLeading_eq {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (hγ : γ ≠ 1) (L : ℕ) :
    rawSeedLeading v γ (L + 2) = verticalSeed v L +
      firstTailMultiplier γ • seedLevel v (L + 1) +
      secondTailMultiplier γ • seedLevel v (L + 2) := by
  rw [verticalSeed_eq_sum]
  exact rawPathCut_sum γ hγ L (seedLevel v)

/-- Both boundary multipliers remain uniformly bounded throughout the primal
and dual aspect-ratio window. -/
theorem tail_multiplier_abs_le (γ : ℝ) (hγ : 0 ≤ γ) (hupper : γ ≤ 3 / 4) :
    |firstTailMultiplier γ| ≤ 32 ∧ |secondTailMultiplier γ| ≤ 32 := by
  have hz : 0 < 1 - γ := by linarith
  have hn : |1 - 2 * γ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum : |firstTailMultiplier γ| + |secondTailMultiplier γ| ≤ 32 := by
    simp only [firstTailMultiplier, secondTailMultiplier, abs_div, abs_pow, abs_of_pos hz,
      abs_one]
    rw [← add_div]
    apply (div_le_iff₀ (sq_pos_of_pos hz)).mpr
    nlinarith [sq_nonneg (γ - 3 / 4)]
  exact ⟨by linarith [abs_nonneg (secondTailMultiplier γ)],
    by linarith [abs_nonneg (firstTailMultiplier γ)]⟩

end EllipsoidFitting.Graph.VerticalRawEvaluation
