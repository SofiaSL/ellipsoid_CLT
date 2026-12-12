import graph.gaussian.fourier
import Mathlib.Probability.Moments.Covariance
import graph.routes

/-!
# Hermite geometry

This module collects the following parts, each in its own section:

- `labeled_fourier`: The concrete Fourier array of an injectively labeled graph
- `hermite_geometry`: Exact Fourier geometry and Hermite norms of encoded cactus graphs
-/

/-! ## `labeled_fourier` -/

section

/-!
# The concrete Fourier array of an injectively labeled graph

A labeling places each edge index at its actual sample-coordinate pair and puts
zero on unused coordinates. Reindexing finite products identifies its graph
weight with the corresponding coordinate Hermite monomial. Gaussian inner
products are therefore exactly zero for different arrays; equal arrays have the
intrinsic product of factorial and variance factors.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators

namespace EllipsoidFitting.Graph.BipartiteShape

/-- The actual Fourier-index array after placing an injectively labeled graph in
sample coordinates. Unused coordinates have index zero. -/
noncomputable def placedIndex (τ : BipartiteShape) (hτ : ∀ a b, τ.index a b ≤ 2)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (i : Fin m) (a : Fin d) : Fin 3 :=
  Function.extend s
    (fun u => Function.extend c (fun w => ⟨τ.index u w, by have := hτ u w; omega⟩)
      (fun _ => 0) a) (fun _ => 0) i

@[simp] theorem placedIndex_apply (τ : BipartiteShape) (hτ : ∀ a b, τ.index a b ≤ 2)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (u : Fin τ.squares) (w : Fin τ.circles) :
    τ.placedIndex hτ s c (s u) (c w) = ⟨τ.index u w, by have := hτ u w; omega⟩ := by
  simp only [placedIndex, s.injective.extend_apply, c.injective.extend_apply]

theorem placedIndex_eq_zero_of_not_mem_squareRange (τ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) {d m : ℕ}
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    {i : Fin m} (hi : i ∉ Set.range s) (a : Fin d) :
    τ.placedIndex hτ s c i a = 0 := by
  exact Function.extend_apply' _ _ _ hi

theorem placedIndex_eq_zero_of_not_mem_circleRange (τ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) {d m : ℕ}
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (i : Fin m) {a : Fin d} (ha : a ∉ Set.range c) :
    τ.placedIndex hτ s c i a = 0 := by
  by_cases hi : i ∈ Set.range s
  · obtain ⟨u, rfl⟩ := hi
    simp only [placedIndex, s.injective.extend_apply]
    exact Function.extend_apply' _ _ _ ha
  · exact τ.placedIndex_eq_zero_of_not_mem_squareRange hτ s c hi a

/-- A general product-reindexing identity, retaining dependence on the actual
sample-coordinate pair. Zero indices contribute the multiplicative identity. -/
theorem prod_placedIndex (τ : BipartiteShape) (hτ : ∀ a b, τ.index a b ≤ 2)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (F : Fin m → Fin d → Fin 3 → ℝ) (hF : ∀ i a, F i a 0 = 1) :
    (∏ i, ∏ a, F i a (τ.placedIndex hτ s c i a)) =
      ∏ u, ∏ w, F (s u) (c w) ⟨τ.index u w, by have := hτ u w; omega⟩ := by
  symm
  apply Fintype.prod_of_injective s s.injective
  · intro i hi
    apply Finset.prod_eq_one
    intro a _
    rw [τ.placedIndex_eq_zero_of_not_mem_squareRange hτ s c hi]
    exact hF i a
  · intro u
    apply Fintype.prod_of_injective c c.injective
    · intro a ha
      rw [τ.placedIndex_eq_zero_of_not_mem_circleRange hτ s c (s u) ha]
      exact hF (s u) a
    · intro w
      rw [placedIndex_apply]

/-- The graph labeling weight is exactly a coordinate Hermite monomial. -/
theorem labelingWeight_eq_coordinateHermite (τ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    τ.labelingWeight v s c = coordinateHermite (τ.placedIndex hτ s c) v := by
  exact (τ.prod_placedIndex hτ s c
    (fun i a k => (sampleHermite d k).eval (v i a)) (by intro i a; simp)).symm

/-- The intrinsic squared Hermite norm of a labeled graph. It does not depend on
the labeling, and includes the exact factorial contribution of each index-two edge. -/
noncomputable def hermiteNorm (τ : BipartiteShape) (d : ℕ) : ℝ :=
  ∏ u, ∏ w, ((τ.index u w).factorial : ℝ) * (1 / (d : ℝ)) ^ (τ.index u w)

/-- The coordinate-variance exponent is exactly the graph's total Fourier degree. -/
theorem hermiteNorm_eq_factorial_mul_pow (τ : BipartiteShape) (d : ℕ) :
    τ.hermiteNorm d =
      (∏ u, ∏ w, ((τ.index u w).factorial : ℝ)) *
        (1 / (d : ℝ)) ^ (∑ u, ∑ w, τ.index u w) := by
  simp only [hermiteNorm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- For the proper graph grammar, the factorial factor is exactly one factor of
`2` per second-Hermite edge. -/
theorem hermiteNorm_eq_two_pow (τ : BipartiteShape) (hτ : ∀ a b, τ.index a b ≤ 2)
    (d : ℕ) :
    τ.hermiteNorm d =
      (2 : ℝ) ^ (∑ u, ∑ w, if τ.index u w = 2 then 1 else 0) *
        (1 / (d : ℝ)) ^ (∑ u, ∑ w, τ.index u w) := by
  rw [hermiteNorm_eq_factorial_mul_pow]
  have hf (u : Fin τ.squares) (w : Fin τ.circles) :
      ((τ.index u w).factorial : ℝ) = (2 : ℝ) ^ (if τ.index u w = 2 then 1 else 0) := by
    have hh : τ.index u w = 0 ∨ τ.index u w = 1 ∨ τ.index u w = 2 := by
      have := hτ u w
      omega
    rcases hh with he | he | he <;> simp [he]
  simp_rw [hf, Finset.prod_pow_eq_pow_sum]

theorem integral_labelingWeight_sq (τ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) {d m : ℕ}
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    (∫ v, τ.labelingWeight v s c ^ 2 ∂gaussianSample d m) = τ.hermiteNorm d := by
  simp_rw [τ.labelingWeight_eq_coordinateHermite hτ]
  rw [integral_coordinateHermite_sq]
  exact τ.prod_placedIndex hτ s c
    (fun _ _ k => (k.val.factorial : ℝ) * (1 / (d : ℝ)) ^ k.val) (by intro i a; simp)

/-- Different concrete Fourier arrays are orthogonal under the actual sample law. -/
theorem integral_labelingWeight_mul_eq_zero (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2) {d m : ℕ}
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (h : τ.placedIndex hτ s c ≠ σ.placedIndex hσ s' c') :
    (∫ v, τ.labelingWeight v s c * σ.labelingWeight v s' c' ∂gaussianSample d m) = 0 := by
  simp_rw [τ.labelingWeight_eq_coordinateHermite hτ, σ.labelingWeight_eq_coordinateHermite hσ]
  exact coordinateHermite_orthogonal h

/-- Equal concrete arrays have the exact graph Hermite norm as their inner product. -/
theorem integral_labelingWeight_mul_of_placedIndex_eq (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2) {d m : ℕ}
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (h : τ.placedIndex hτ s c = σ.placedIndex hσ s' c') :
    (∫ v, τ.labelingWeight v s c * σ.labelingWeight v s' c' ∂gaussianSample d m) =
      τ.hermiteNorm d := by
  have he (v : Fin m → Fin d → ℝ) : σ.labelingWeight v s' c' = τ.labelingWeight v s c := by
    rw [τ.labelingWeight_eq_coordinateHermite hτ, σ.labelingWeight_eq_coordinateHermite hσ, h]
  simp_rw [he, ← pow_two]
  exact τ.integral_labelingWeight_sq hτ s c

/-- Full exact two-labeling formula, including collisions of graph encodings. -/
theorem integral_labelingWeight_mul (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2) {d m : ℕ}
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d) :
    (∫ v, τ.labelingWeight v s c * σ.labelingWeight v s' c' ∂gaussianSample d m) =
      if τ.placedIndex hτ s c = σ.placedIndex hσ s' c' then τ.hermiteNorm d else 0 := by
  classical
  split_ifs with h
  · exact τ.integral_labelingWeight_mul_of_placedIndex_eq σ hτ hσ s c s' c' h
  · exact τ.integral_labelingWeight_mul_eq_zero σ hτ hσ s c s' c' h

private theorem coordinateHermite_zero {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    coordinateHermite (0 : Fin m → Fin d → Fin 3) v = 1 := by
  simp [coordinateHermite]

/-- A nonconstant placed Hermite monomial has mean zero. -/
theorem integral_labelingWeight_eq_zero (τ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) {d m : ℕ}
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (h : τ.placedIndex hτ s c ≠ 0) :
    (∫ v, τ.labelingWeight v s c ∂gaussianSample d m) = 0 := by
  simp_rw [τ.labelingWeight_eq_coordinateHermite hτ]
  simpa only [coordinateHermite_zero, mul_one] using coordinateHermite_orthogonal h

/-- Any nonzero graph edge makes every placed labeling a mean-zero monomial. -/
theorem integral_labelingWeight_eq_zero_of_nonzero_index (τ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) {d m : ℕ}
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (hne : ∃ u w, τ.index u w ≠ 0) :
    (∫ v, τ.labelingWeight v s c ∂gaussianSample d m) = 0 := by
  apply τ.integral_labelingWeight_eq_zero hτ s c
  intro hz
  obtain ⟨u, w, hne⟩ := hne
  have he := congrArg Fin.val (congrFun (congrFun hz (s u)) (c w))
  exact hne (by simpa only [placedIndex_apply, Pi.zero_apply, Fin.val_zero] using he)

/-- Distinct placed arrays also have zero centered covariance, including the
case where one of the graph weights is the constant monomial. -/
theorem covariance_labelingWeight_eq_zero (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2) {d m : ℕ}
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (h : τ.placedIndex hτ s c ≠ σ.placedIndex hσ s' c') :
    covariance (fun v => τ.labelingWeight v s c) (fun v => σ.labelingWeight v s' c')
      (gaussianSample d m) = 0 := by
  by_cases hτ0 : τ.placedIndex hτ s c = 0
  · have he : (fun v => τ.labelingWeight v s c) = fun _ => (1 : ℝ) := by
      funext v
      rw [τ.labelingWeight_eq_coordinateHermite hτ, hτ0, coordinateHermite_zero]
    rw [he]
    exact covariance_const_left 1
  by_cases hσ0 : σ.placedIndex hσ s' c' = 0
  · have he : (fun v => σ.labelingWeight v s' c') = fun _ => (1 : ℝ) := by
      funext v
      rw [σ.labelingWeight_eq_coordinateHermite hσ, hσ0, coordinateHermite_zero]
    rw [he]
    exact covariance_const_right 1
  simp only [covariance, τ.integral_labelingWeight_eq_zero hτ s c hτ0,
    σ.integral_labelingWeight_eq_zero hσ s' c' hσ0, sub_zero]
  exact τ.integral_labelingWeight_mul_eq_zero σ hτ hσ s c s' c' h

end EllipsoidFitting.Graph.BipartiteShape

end

/-! ## `hermite_geometry` -/

section

/-! # Exact Fourier geometry and Hermite norms of encoded cactus graphs -/

open scoped BigOperators

namespace EllipsoidFitting.Graph
namespace FramedShape

/-- All edges belong to the first two Hermite modes. -/
def BoundedIndex (τ : FramedShape) : Prop := ∀ s c, τ.edge s c ≤ 2

theorem value_le_two {τ : FramedShape} (hτ : τ.BoundedIndex) (s c : ℕ) : τ.value s c ≤ 2 := by
  unfold value
  split_ifs
  · exact hτ s c
  · omega

theorem leaf_boundedIndex : leaf.BoundedIndex := by
  intro s c
  simp only [leaf]
  split_ifs <;> omega

theorem wrap_boundedIndex {τ : FramedShape} (hτ : τ.BoundedIndex) : τ.wrap.BoundedIndex := by
  intro s c
  simp only [wrap]
  split_ifs
  all_goals first | exact value_le_two hτ _ _ | omega

theorem join_boundedIndex {τ σ : FramedShape} (hτ : τ.BoundedIndex) (hσ : σ.BoundedIndex) :
    (join τ σ).BoundedIndex := by
  intro s c
  simp only [join]
  split_ifs
  all_goals first | exact value_le_two hτ _ _ | exact value_le_two hσ _ _ | omega

theorem chain_boundedIndex (ts : List FramedShape) (h : ∀ τ ∈ ts, τ.BoundedIndex) :
    (chain ts).BoundedIndex := by
  match ts with
  | [] => intro s c; exact Nat.zero_le _
  | [τ] => exact h τ (by simp)
  | τ :: σ :: ts =>
    exact join_boundedIndex (h τ (by simp))
      (chain_boundedIndex (σ :: ts) (by intro q hq; exact h q (by simp [hq])))
termination_by ts.length

theorem terminal_boundedIndex (ts : List FramedShape) (h : ∀ τ ∈ ts, τ.BoundedIndex) :
    (terminal ts).BoundedIndex := by
  cases ts with
  | nil => exact leaf_boundedIndex
  | cons τ ts => exact wrap_boundedIndex (chain_boundedIndex (τ :: ts) h)

theorem stem_boundedIndex (l : ℕ) {τ : FramedShape} (hτ : τ.BoundedIndex) :
    (stem l τ).BoundedIndex := by
  induction l with
  | zero => exact hτ
  | succ l ih => exact wrap_boundedIndex ih
theorem fourierDegree_eq {τ : FramedShape} (hτ : τ.RegularColumns) :
    (∑ s, ∑ c, τ.toShape.index s c) = 2 * τ.interior + 2 := by
  rw [Finset.sum_comm]
  have hcol (c : Fin (τ.interior + 2)) :
      (∑ s : Fin τ.squares, τ.edge s c) = if (c : ℕ) < 2 then 1 else 2 := by
    have h := hτ c
    simpa [column, value, c.isLt] using h
  change (∑ c : Fin (τ.interior + 2), ∑ s : Fin τ.squares, τ.edge s c) = _
  simp_rw [hcol]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ]
  have hz (i : Fin τ.interior) : ¬ ((i : ℕ) + 1 + 1 < 2) := by omega
  simp [hz, Nat.mul_comm]
  omega

/-- Every square participates in at least one Fourier edge. -/
def SquareIncidence (τ : FramedShape) : Prop :=
  ∀ s, s < τ.squares → ∃ c, c < τ.interior + 2 ∧ τ.value s c ≠ 0

theorem leaf_squareIncidence : leaf.SquareIncidence := by
  intro s hs
  have hs0 : s = 0 := by change s < 1 at hs; omega
  subst s
  exact ⟨0, by decide, by decide⟩

theorem wrap_squareIncidence {τ : FramedShape} (hτ : τ.SquareIncidence) :
    τ.wrap.SquareIncidence := by
  intro s hs
  change s < τ.squares + 1 at hs
  by_cases hz : s = 0
  · subst s
    refine ⟨0, by simp [wrap], ?_⟩
    simp [value, wrap]
  · obtain ⟨c, hc, he⟩ := hτ (s - 1) (by omega)
    refine ⟨c + 2, by simp only [wrap]; omega, ?_⟩
    simpa [value, wrap, hs, hz, show c + 2 < τ.interior + 2 + 2 by omega,
      show s - 1 < τ.squares by omega, hc] using he

theorem join_squareIncidence {τ σ : FramedShape}
    (hτ : τ.SquareIncidence) (hσ : σ.SquareIncidence) :
    (join τ σ).SquareIncidence := by
  intro s hs
  change s < τ.squares + σ.squares at hs
  by_cases hleft : s < τ.squares
  · obtain ⟨c, hc, he⟩ := hτ s hleft
    by_cases hc0 : c = 0
    · subst c
      refine ⟨0, by simp [join], ?_⟩
      simpa [value, join, hs, hleft] using he
    by_cases hc1 : c = 1
    · subst c
      refine ⟨2, by simp [join], ?_⟩
      simpa [value, join, hs, hleft] using he
    · refine ⟨c + 1, by simp only [join]; omega, ?_⟩
      have h3 : 3 ≤ c + 1 := by omega
      have hcτ : c + 1 < τ.interior + 3 := by omega
      have hcg : c + 1 < τ.interior + σ.interior + 1 + 2 := by omega
      simpa [value, join, hs, hleft, h3, hcτ, hcg, show c + 1 ≠ 0 by omega,
        show c + 1 ≠ 2 by omega, hc] using he
  · obtain ⟨c, hc, he⟩ := hσ (s - τ.squares) (by omega)
    by_cases hc0 : c = 0
    · subst c
      refine ⟨2, by simp [join], ?_⟩
      simpa [value, join, hs, hleft, show s - τ.squares < σ.squares by omega] using he
    by_cases hc1 : c = 1
    · subst c
      refine ⟨1, by simp [join], ?_⟩
      simpa [value, join, hs, hleft, show s - τ.squares < σ.squares by omega] using he
    · refine ⟨c + (τ.interior + 1), by simp only [join]; omega, ?_⟩
      have h3 : τ.interior + 3 ≤ c + (τ.interior + 1) := by omega
      have hcg : c + (τ.interior + 1) < τ.interior + σ.interior + 1 + 2 := by omega
      simpa [value, join, hs, hleft, h3, hcg,
        show c + (τ.interior + 1) ≠ 1 by omega,
        show c + (τ.interior + 1) ≠ 2 by omega,
        show s - τ.squares < σ.squares by omega, hc] using he

theorem chain_squareIncidence {ts : List FramedShape} (hne : ts ≠ [])
    (h : ∀ τ ∈ ts, τ.SquareIncidence) : (chain ts).SquareIncidence := by
  match ts with
  | [] => contradiction
  | [τ] => exact h τ (by simp)
  | τ :: σ :: ts =>
    exact join_squareIncidence (h τ (by simp))
      (chain_squareIncidence (by simp) (by intro q hq; exact h q (by simp [hq])))
termination_by ts.length

theorem terminal_squareIncidence (ts : List FramedShape)
    (h : ∀ τ ∈ ts, τ.SquareIncidence) : (terminal ts).SquareIncidence := by
  cases ts with
  | nil => exact leaf_squareIncidence
  | cons τ ts => exact wrap_squareIncidence (chain_squareIncidence (by simp) h)

theorem stem_squareIncidence (l : ℕ) {τ : FramedShape} (hτ : τ.SquareIncidence) :
    (stem l τ).SquareIncidence := by
  induction l with
  | zero => exact hτ
  | succ l ih => exact wrap_squareIncidence ih

end FramedShape
namespace Cactus
open Quantitative

theorem encode_boundedIndex (t : DerivationTree) : (encode t).BoundedIndex := by
  match t with
  | .node l ts =>
    rw [encode]
    apply FramedShape.stem_boundedIndex
    apply FramedShape.terminal_boundedIndex
    intro q hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    exact encode_boundedIndex u
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

theorem encode_index_le_two (t : DerivationTree)
    (s : Fin (encode t).toShape.squares) (c : Fin (encode t).toShape.circles) :
    (encode t).toShape.index s c ≤ 2 := encode_boundedIndex t s c
/-- The total Hermite degree is exactly linear in the decorated size. -/
theorem encode_fourierDegree_eq (t : DerivationTree) :
    (∑ s, ∑ c, (encode t).toShape.index s c) = 4 * t.cost := by
  rw [FramedShape.fourierDegree_eq (encode_regularColumns t)]
  have h := encode_balanced t
  simp only [FramedShape.Balanced, encode_squares] at h
  omega


theorem encode_squareIncidence (t : DerivationTree) : (encode t).SquareIncidence := by
  match t with
  | .node l ts =>
    rw [encode]
    apply FramedShape.stem_squareIncidence
    apply FramedShape.terminal_squareIncidence
    intro q hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    exact encode_squareIncidence u
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

theorem encode_square_not_isolated (t : DerivationTree)
    (a : Fin (encode t).toShape.squares) :
    ∃ c, (encode t).toShape.index a c ≠ 0 := by
  obtain ⟨c, hc, he⟩ := encode_squareIncidence t a a.isLt
  refine ⟨⟨c, hc⟩, ?_⟩
  have ha : (a : ℕ) < (encode t).squares := a.isLt
  simpa [FramedShape.value, FramedShape.toShape, ha, hc] using he

theorem encode_circle_not_isolated (t : DerivationTree)
    (c : Fin (encode t).toShape.circles) :
    ∃ a, (encode t).toShape.index a c ≠ 0 := by
  have h := encode_regularColumns t c
  have hc : (c : ℕ) < (encode t).interior + 2 := c.isLt
  change (encode t).column c = _ at h
  have hpos : 0 < (encode t).column c := by rw [h]; split_ifs <;> omega
  obtain ⟨a, _, ha⟩ := Finset.sum_pos_iff.mp hpos
  exact ⟨a, by simpa [FramedShape.value, FramedShape.toShape, a.isLt, hc] using ha.ne'⟩
/-- The exact Gaussian Hermite norm of every encoded cactus derivation. -/
theorem encode_hermiteNorm (t : DerivationTree) (d : ℕ) :
    (encode t).toShape.hermiteNorm d =
      (2 : ℝ) ^ t.leafCount * (1 / (d : ℝ)) ^ (4 * t.cost) := by
  rw [BipartiteShape.hermiteNorm_eq_two_pow _ (encode_index_le_two t),
    encode_indexTwoCount, encode_fourierDegree_eq]

theorem encode_hermiteNorm_div (t : DerivationTree) (d : ℕ) :
    (encode t).toShape.hermiteNorm d =
      (2 : ℝ) ^ t.leafCount / (d : ℝ) ^ (4 * t.cost) := by
  simpa only [one_div_pow, mul_one_div] using encode_hermiteNorm t d


/-- The leading injective-labeling normalizer cancels the exact coordinate
variance exponent, leaving the sample-to-dimension-squared aspect ratio. -/
theorem encode_leading_normalization (t : DerivationTree) (d m : ℕ) (hd : 0 < d) :
    ((m : ℝ) ^ t.cost * (d : ℝ) ^ (2 * t.cost + 1) *
      (encode t).toShape.hermiteNorm d) / (d : ℝ) =
        (2 : ℝ) ^ t.leafCount * ((m : ℝ) / (d : ℝ) ^ 2) ^ t.cost := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  rw [encode_hermiteNorm_div, div_pow, ← pow_mul]
  simp only [pow_add, pow_one, pow_mul']
  field_simp [hdR]

/-- In the paper's aspect-ratio convention the leading weight is
`2^leaves * (γ/2)^cost`, before automorphism and expansion-amplitude factors. -/
theorem encode_leading_normalization_aspect (t : DerivationTree) (d m : ℕ)
    (hd : 0 < d) {γ : ℝ} (hγ : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) :
    ((m : ℝ) ^ t.cost * (d : ℝ) ^ (2 * t.cost + 1) *
      (encode t).toShape.hermiteNorm d) / (d : ℝ) =
        (2 : ℝ) ^ t.leafCount * (γ / 2) ^ t.cost := by
  rw [encode_leading_normalization t d m hd, hγ]

end Cactus
end EllipsoidFitting.Graph

end
