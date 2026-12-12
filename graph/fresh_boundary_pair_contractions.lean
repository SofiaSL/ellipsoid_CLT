import graph.seed.first_wrap_contractions

/-!
# The two fresh-row boundary-pair contractions

Inside the fresh-row coordinate-collision branch, isolate the two literal
matches between the old boundary labels and the two external labels. Their
exact leading coefficient is the number `m - τ.squares` of available sample
labels, divided by `d²`. Both orientations, the matrix transpose, and every
pairRemainder are retained. Aspect calibration is used only with an explicit
sample-count bound. No global four-record or remainder norm estimate is made.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.FreshBoundaryPairContractions

open WrapProductBridge PairLinearization SeedFirstWrapContractions

def boundaryPairMatch (τ : FramedShape) {d : ℕ}
    (c : Fin (τ.interior + 2) ↪ Fin d) (i j : Fin d) : Prop :=
  (c τ.toShape.left = i ∧ c τ.toShape.right = j) ∨
    (c τ.toShape.left = j ∧ c τ.toShape.right = i)

private theorem boundaryPairMatch_mem (τ : FramedShape) {d : ℕ}
    (c : Fin (τ.interior + 2) ↪ Fin d) (i j : Fin d)
    (h : boundaryPairMatch τ c i j) : i ∈ Set.range c ∧ j ∈ Set.range c := by
  rcases h with h | h
  · exact ⟨⟨τ.toShape.left, h.1⟩, ⟨τ.toShape.right, h.2⟩⟩
  · exact ⟨⟨τ.toShape.right, h.2⟩, ⟨τ.toShape.left, h.1⟩⟩

noncomputable def boundaryPairCollision (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        if a ∉ Set.range s ∧ boundaryPairMatch τ c i j then
          interaction τ v a s c i j else 0

noncomputable def otherFreshCoordinateCollision (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        if a ∉ Set.range s ∧ (i ∈ Set.range c ∨ j ∈ Set.range c) ∧
            ¬boundaryPairMatch τ c i j then interaction τ v a s c i j else 0

/-- The two boundary-pair records are an actual disjoint part of the
fresh-row coordinate-collision matrix. -/
theorem freshCoordinateCollision_eq_pair_add_other (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    freshSampleCoordinateCollision τ v =
      boundaryPairCollision τ v + otherFreshCoordinateCollision τ v := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [freshSampleCoordinateCollision, boundaryPairCollision,
      otherFreshCoordinateCollision, Matrix.add_apply, ite_true, add_zero]
  · simp only [freshSampleCoordinateCollision, boundaryPairCollision,
      otherFreshCoordinateCollision, Matrix.add_apply, ite_eq_right hij]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    by_cases ha : a ∉ Set.range s
    · by_cases hb : boundaryPairMatch τ c i j
      · have hc : i ∈ Set.range c ∨ j ∈ Set.range c :=
          Or.inl (boundaryPairMatch_mem τ c i j hb).1
        simp only [ha, hb, hc, not_true_eq_false , and_false
          , ite_false, add_zero]
      · by_cases hc : i ∈ Set.range c ∨ j ∈ Set.range c <;>
          simp only [ha, hb, hc, not_false_eq_true  ,
            and_true, and_false, ite_true, ite_false, zero_add]
    · simp only [ha, false_and, ite_false, add_zero]

private theorem matched_interaction (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (a : Fin m) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior + 2) ↪ Fin d) (i j : Fin d)
    (h : boundaryPairMatch τ c i j) :
    interaction τ v a s c i j =
      (v a i) ^ 2 * (v a j) ^ 2 * τ.toShape.labelingWeight v s c := by
  rcases h with h | h <;> unfold interaction <;> rw [h.1, h.2] <;> ring

private theorem sum_fresh_labels {n m : ℕ} (s : Fin n ↪ Fin m) (F : Fin m → ℝ) :
    (∑ a : Fin m, if a ∉ Set.range s then F a else 0) =
      ∑ a ∈ (Finset.univ.map s)ᶜ, F a := by
  rw [← Finset.sum_filter]
  congr 1
  ext a
  simp [Set.mem_range]

/-- The exact number of fresh sample labels for each existing injective
source labeling. In particular this subtraction is justified by an embedding. -/
theorem available_sample_card (τ : FramedShape) {m : ℕ} (s : Fin τ.squares ↪ Fin m) :
    ((Finset.univ.map s)ᶜ).card = m - τ.squares := by
  simp only [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem boundaryPairCollision_apply_of_ne (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    boundaryPairCollision τ v i j =
      ∑ s : Fin τ.squares ↪ Fin m, ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        if boundaryPairMatch τ c i j then
          ∑ a ∈ (Finset.univ.map s)ᶜ,
            (v a i) ^ 2 * (v a j) ^ 2 * τ.toShape.labelingWeight v s c else 0 := by
  simp only [boundaryPairCollision, ite_eq_right hij]
  rw [Finset.sum_comm]
  calc
    _ = ∑ s : Fin τ.squares ↪ Fin m, ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        ∑ a : Fin m, if a ∉ Set.range s ∧ boundaryPairMatch τ c i j then
          interaction τ v a s c i j else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro c _
      by_cases hb : boundaryPairMatch τ c i j
      · rw [ite_eq_left hb]
        simp only [hb, and_true]
        simp_rw [matched_interaction τ v _ s c i j hb]
        exact sum_fresh_labels s _
      · simp only [hb, and_false, ite_false, Finset.sum_const_zero]

private theorem matching_weight_sum (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    (∑ s : Fin τ.squares ↪ Fin m, ∑ c : Fin (τ.interior + 2) ↪ Fin d,
      if boundaryPairMatch τ c i j then τ.toShape.labelingWeight v s c else 0) =
        τ.toShape.matrix v i j + τ.toShape.matrix v j i := by
  change _ =
    (∑ s : Fin τ.squares ↪ Fin m, ∑ c : Fin (τ.interior + 2) ↪ Fin d,
      if c τ.toShape.left = i ∧ c τ.toShape.right = j then
        τ.toShape.labelingWeight v s c else 0) +
    (∑ s : Fin τ.squares ↪ Fin m, ∑ c : Fin (τ.interior + 2) ↪ Fin d,
      if c τ.toShape.left = j ∧ c τ.toShape.right = i then
        τ.toShape.labelingWeight v s c else 0)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  unfold boundaryPairMatch
  by_cases h1 : c τ.toShape.left = i ∧ c τ.toShape.right = j
  · have h2 : ¬(c τ.toShape.left = j ∧ c τ.toShape.right = i) :=
      fun h => hij (h1.1.symm.trans h.1)
    have hor : (c τ.toShape.left = i ∧ c τ.toShape.right = j) ∨
        (c τ.toShape.left = j ∧ c τ.toShape.right = i) := Or.inl h1
    rw [ite_eq_left hor, ite_eq_left h1, ite_eq_right h2, add_zero]
  · simp only [h1, false_or, ite_false, zero_add]

noncomputable def boundaryPairRemainder (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ s : Fin τ.squares ↪ Fin m, ∑ c : Fin (τ.interior + 2) ↪ Fin d,
      if boundaryPairMatch τ c i j then
        (∑ a ∈ (Finset.univ.map s)ᶜ, pairRemainder d (v a i) (v a j)) *
          τ.toShape.labelingWeight v s c else 0

/-- Both actual boundary matchings, with an exact natural fresh-label count
and an explicit higher Hermite remainder. This remains true when there are
no source embeddings, including `m < τ.squares`. -/
theorem boundaryPairCollision_eq (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    boundaryPairCollision τ v =
      (((m - τ.squares : ℕ) : ℝ) / (d : ℝ) ^ 2) •
        (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) + boundaryPairRemainder τ v := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [boundaryPairCollision, boundaryPairRemainder,
      Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
      FramedShape.matrix_diag_eq_zero, ite_true, add_zero, smul_zero]
  · rw [boundaryPairCollision_apply_of_ne τ v i j hij]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
      boundaryPairRemainder, ite_eq_right hij, smul_eq_mul]
    have hlocal (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d) :
        (∑ a ∈ (Finset.univ.map s)ᶜ,
          (v a i) ^ 2 * (v a j) ^ 2 * τ.toShape.labelingWeight v s c) =
          (((m - τ.squares : ℕ) : ℝ) / (d : ℝ) ^ 2) * τ.toShape.labelingWeight v s c +
            (∑ a ∈ (Finset.univ.map s)ᶜ, pairRemainder d (v a i) (v a j)) *
              τ.toShape.labelingWeight v s c := by
      have hm : τ.squares ≤ m := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding s
      have hcast : ((m - τ.squares : ℕ) : ℝ) = (m : ℝ) - τ.squares :=
        Nat.cast_sub hm
      calc
        _ = ((m : ℝ) / (d : ℝ) ^ 2) * τ.toShape.labelingWeight v s c +
            (∑ a ∈ (Finset.univ.map s)ᶜ, pairRemainder d (v a i) (v a j)) *
              τ.toShape.labelingWeight v s c -
            ((τ.squares : ℝ) / (d : ℝ) ^ 2) * τ.toShape.labelingWeight v s c :=
          pair_labelingWeight τ.toShape v s c i j
        _ = _ := by rw [hcast]; ring
    have hsplit (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d) :
        (if boundaryPairMatch τ c i j then
          ∑ a ∈ (Finset.univ.map s)ᶜ,
            (v a i) ^ 2 * (v a j) ^ 2 * τ.toShape.labelingWeight v s c else 0) =
          (((m - τ.squares : ℕ) : ℝ) / (d : ℝ) ^ 2) *
            (if boundaryPairMatch τ c i j then τ.toShape.labelingWeight v s c else 0) +
          (if boundaryPairMatch τ c i j then
            (∑ a ∈ (Finset.univ.map s)ᶜ, pairRemainder d (v a i) (v a j)) *
              τ.toShape.labelingWeight v s c else 0) := by
      by_cases hb : boundaryPairMatch τ c i j
      · simp only [hb, ite_true, hlocal]
      · simp only [hb, ite_false, mul_zero, add_zero]
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib]
    congr 1
    let F : (Fin τ.squares ↪ Fin m) →
        (Fin (τ.interior + 2) ↪ Fin d) → ℝ := fun s c =>
      if boundaryPairMatch τ c i j then τ.toShape.labelingWeight v s c else 0
    change (∑ s : Fin τ.squares ↪ Fin m, ∑ c : Fin (τ.interior + 2) ↪ Fin d,
      (((m - τ.squares : ℕ) : ℝ) / (d : ℝ) ^ 2) * F s c) = _
    let alpha : ℝ := ((m - τ.squares : ℕ) : ℝ) / (d : ℝ) ^ 2
    have hsum : (∑ s : Fin τ.squares ↪ Fin m,
        ∑ c : Fin (τ.interior + 2) ↪ Fin d, alpha * F s c) =
        alpha * (∑ s : Fin τ.squares ↪ Fin m,
          ∑ c : Fin (τ.interior + 2) ↪ Fin d, F s c) := by
      simp only [Finset.mul_sum]
    exact hsum.trans (congrArg (fun x : ℝ => alpha * x)
      (matching_weight_sum τ v i j hij))

/-- Aspect calibration is used after the exact fresh-label subtraction has
been justified by a sample-count bound. -/
theorem boundaryPairCollision_eq_calibrated (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (hm : τ.squares ≤ m)
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) :
    boundaryPairCollision τ v =
      (γ / 2 - (τ.squares : ℝ) / (d : ℝ) ^ 2) •
        (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) + boundaryPairRemainder τ v := by
  have hcoef : ((m - τ.squares : ℕ) : ℝ) / (d : ℝ) ^ 2 =
      γ / 2 - (τ.squares : ℝ) / (d : ℝ) ^ 2 := by
    rw [Nat.cast_sub hm]
    calc
      _ = (m : ℝ) / (d : ℝ) ^ 2 - (τ.squares : ℝ) / (d : ℝ) ^ 2 := by ring
      _ = _ := by rw [hratio]
  simpa only [hcoef] using boundaryPairCollision_eq τ v

theorem boundaryPairCollision_eq_calibrated_symmetric (τ : FramedShape)
    (hτ : τ.BoundarySymmetric) {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (hm : τ.squares ≤ m) (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) :
    boundaryPairCollision τ v =
      (γ - (2 * τ.squares : ℝ) / (d : ℝ) ^ 2) • τ.toShape.matrix v +
        boundaryPairRemainder τ v := by
  have hsymm : (τ.toShape.matrix v)ᵀ = τ.toShape.matrix v :=
    (BipartiteShape.matrix_isSymm _ (τ.transposeIso hτ) v).eq
  rw [boundaryPairCollision_eq_calibrated τ v γ hm hratio, hsymm]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end EllipsoidFitting.Graph.FreshBoundaryPairContractions
