import graph.wrap
import Mathlib.Data.Fintype.CardEmbedding

/-!
# The repeated-row contraction in the first actual seed wrap

The union collision sum splits disjointly into repeated sample labels and
fresh sample labels with coordinate collisions. For the first seed wrap, the
repeated-sample branch has an exact leading lift of η. Its coefficient keeps
the two excluded distinct coordinate labels. The remaining pairRemainder is
literal, including its higher Hermite factors; no norm estimate is asserted.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.SeedFirstWrapContractions

open WrapProductBridge PairLinearization

noncomputable def repeatedSampleCollision (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        if a ∈ Set.range s then interaction τ v a s c i j else 0

noncomputable def freshSampleCoordinateCollision (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        if a ∉ Set.range s ∧ (i ∈ Set.range c ∨ j ∈ Set.range c) then
          interaction τ v a s c i j else 0

/-- A disjoint split, including simultaneous sample and coordinate repeats
entirely in the repeated-sample branch. -/
theorem wrapCollision_eq_repeated_add_fresh (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    wrapCollision τ v =
      repeatedSampleCollision τ v + freshSampleCoordinateCollision τ v := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [wrapCollision, repeatedSampleCollision, freshSampleCoordinateCollision,
      Matrix.add_apply, ite_true, add_zero]
  · rw [wrapCollision_apply_of_ne τ v i j hij]
    simp only [repeatedSampleCollision, freshSampleCoordinateCollision,
      Matrix.add_apply, ite_eq_right hij]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    by_cases ha : a ∈ Set.range s <;>
      by_cases hc : i ∈ Set.range c ∨ j ∈ Set.range c <;> simp [ha ]

private def leafSquareEquiv (m : ℕ) : (Fin 1 ↪ Fin m) ≃ Fin m where
  toFun s := s 0
  invFun a := ⟨fun _ => a, by
    intro i j _
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega⟩
  left_inv s := by
    apply Function.Embedding.ext
    intro i
    have hi : i = 0 := by apply Fin.ext; have := i.isLt; omega
    rw [hi]
    rfl
  right_inv _ := rfl

private theorem leaf_mem_range_iff {m : ℕ} (s : Fin 1 ↪ Fin m) (a : Fin m) :
    a ∈ Set.range s ↔ a = s 0 := by
  constructor
  · rintro ⟨b, hb⟩
    have hb0 : b = 0 := by apply Fin.ext; have := b.isLt; omega
    simpa only [hb0] using hb.symm
  · rintro rfl
    exact ⟨0, rfl⟩

private theorem leaf_labelingWeight {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (s : Fin 1 ↪ Fin m) (c : Fin 3 ↪ Fin d) :
    FramedShape.leaf.toShape.labelingWeight v s c =
      v (s 0) (c 0) * v (s 0) (c 1) * (sampleHermite d 2).eval (v (s 0) (c 2)) := by
  change (∏ a : Fin 1, ∏ b : Fin 3,
    (sampleHermite d (if (a : ℕ) = 0 then
      if (b : ℕ) < 2 then 1 else if (b : ℕ) = 2 then 2 else 0 else 0)).eval
        (v (s a) (c b))) = _
  rw [Fin.prod_univ_one, Fin.prod_univ_three]
  norm_num [sampleHermite]
  exact Or.inl (pow_two _)

private theorem leaf_repeated_interaction {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (s : Fin 1 ↪ Fin m) (c : Fin 3 ↪ Fin d) (i j : Fin d) :
    interaction FramedShape.leaf v (s 0) s c i j =
      v (s 0) i * v (s 0) j *
        ((v (s 0) (c 0)) ^ 2 * (v (s 0) (c 1)) ^ 2) *
          (sampleHermite d 2).eval (v (s 0) (c 2)) := by
  unfold interaction
  rw [leaf_labelingWeight]
  change v (s 0) i * v (s 0) j * v (s 0) (c 0) * v (s 0) (c 1) *
      (v (s 0) (c 0) * v (s 0) (c 1) *
        (sampleHermite d 2).eval (v (s 0) (c 2))) = _
  ring

theorem repeatedSampleCollision_leaf_apply_of_ne {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    repeatedSampleCollision FramedShape.leaf v i j =
      ∑ b : Fin m, ∑ c : Fin 3 ↪ Fin d,
        v b i * v b j * ((v b (c 0)) ^ 2 * (v b (c 1)) ^ 2) *
          (sampleHermite d 2).eval (v b (c 2)) := by
  change (if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin 1 ↪ Fin m, ∑ c : Fin 3 ↪ Fin d,
      if a ∈ Set.range s then interaction FramedShape.leaf v a s c i j else 0) = _
  rw [ite_eq_right hij, Finset.sum_comm]
  calc
    _ = ∑ s : Fin 1 ↪ Fin m, ∑ c : Fin 3 ↪ Fin d,
        interaction FramedShape.leaf v (s 0) s c i j := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      simp only [leaf_mem_range_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = _ := by
      simp_rw [leaf_repeated_interaction]
      apply Fintype.sum_equiv (leafSquareEquiv m)
      intro s
      rfl

private def tripleEmbedding {d : ℕ} (x y z : Fin d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Fin 3 ↪ Fin d where
  toFun := ![x, y, z]
  inj' := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all

private theorem subtype_pair_ne {d : ℕ} (z : Fin d)
    (e : Fin 2 ↪ {x : Fin d // x ≠ z}) : (e 0).val ≠ (e 1).val := by
  intro h
  have hh := e.injective (Subtype.ext h)
  norm_num at hh

private def circleLastEquiv (d : ℕ) :
    (Fin 3 ↪ Fin d) ≃ Σ z : Fin d, (Fin 2 ↪ {x : Fin d // x ≠ z}) where
  toFun c := ⟨c 2, ⟨fun u => ⟨c u.castSucc, by
    intro h
    have hh := congrArg Fin.val (c.injective h)
    change (u : ℕ) = 2 at hh
    have hu := u.isLt
    omega⟩, by
      intro u w h
      exact Fin.castSucc_injective _ (c.injective (congrArg Subtype.val h))⟩⟩
  invFun p := tripleEmbedding (p.2 0).val (p.2 1).val p.1
    (subtype_pair_ne p.1 p.2) (p.2 0).property (p.2 1).property
  left_inv c := by
    apply Function.Embedding.ext
    intro u
    fin_cases u <;> rfl
  right_inv p := by
    rcases p with ⟨z, e⟩
    dsimp only [tripleEmbedding]
    refine Sigma.ext ?_ ?_
    · rfl
    · apply heq_of_eq
      apply Function.Embedding.ext
      intro u
      apply Subtype.ext
      fin_cases u <;> rfl

private theorem circleLast_card (d : ℕ) (z : Fin d) :
    Fintype.card (Fin 2 ↪ {x : Fin d // x ≠ z}) = (d - 1).descFactorial 2 := by
  have hcard : Fintype.card {x : Fin d // x ≠ z} = d - 1 := by
    rw [Fintype.card_subtype (fun x : Fin d => x ≠ z), Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
      Fintype.card_fin]
  rw [Fintype.card_embedding_eq, Fintype.card_fin, hcard]

private theorem descFactorial_two_cast {d : ℕ} (hd : 2 ≤ d) :
    ((d - 1).descFactorial 2 : ℝ) = ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
  have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub hd, Nat.cast_ofNat]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one,
    Nat.sub_zero, Nat.sub_sub, Nat.reduceAdd, Nat.cast_mul, h1, h2]
  ring

/-- The two distinct coordinate labels removed by the leading contraction
have their exact finite count; no unrestricted-label replacement is made. -/
theorem sum_leaf_circle_terminal {d : ℕ} (hd : 2 ≤ d) (F : Fin d → ℝ) :
    (∑ c : Fin 3 ↪ Fin d, F (c 2)) =
      ((d : ℝ) - 1) * ((d : ℝ) - 2) * ∑ z : Fin d, F z := by
  calc
    _ = ∑ p : Σ z : Fin d, (Fin 2 ↪ {x : Fin d // x ≠ z}), F p.1 := by
      apply Fintype.sum_equiv (circleLastEquiv d)
      intro c
      rfl
    _ = ∑ z : Fin d, ∑ _e : Fin 2 ↪ {x : Fin d // x ≠ z}, F z := by
      rw [Fintype.sum_sigma]
    _ = ((d - 1).descFactorial 2 : ℝ) * ∑ z : Fin d, F z := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, circleLast_card]
      rw [Finset.mul_sum]
    _ = _ := by rw [descFactorial_two_cast hd]

noncomputable def leafRepeatedRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ b : Fin m, ∑ c : Fin 3 ↪ Fin d,
      v b i * v b j * pairRemainder d (v b (c 0)) (v b (c 1)) *
        (sampleHermite d 2).eval (v b (c 2))

/-- The actual repeated-row branch of the first seed wrap. The leading
coefficient includes both excluded coordinate labels, and the full higher
Hermite remainder is retained for all external-coordinate coincidences. -/
theorem repeatedSampleCollision_leaf_eq {d m : ℕ} (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) :
    repeatedSampleCollision FramedShape.leaf v =
      (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) •
        SeedAlgebra.seedOffDiag (liftMap v (eta v)) + leafRepeatedRemainder v := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [repeatedSampleCollision, SeedAlgebra.seedOffDiag,
      leafRepeatedRemainder, Matrix.add_apply, Matrix.smul_apply, ite_true,
      smul_zero, add_zero]
  · have hd2 : 2 ≤ d := by
      by_contra h
      have hi := i.isLt
      have hj := j.isLt
      apply hij
      apply Fin.ext
      omega
    rw [repeatedSampleCollision_leaf_apply_of_ne v i j hij]
    simp only [Matrix.add_apply, Matrix.smul_apply, SeedAlgebra.seedOffDiag,
      leafRepeatedRemainder, ite_eq_right hij, smul_eq_mul]
    have hrow (b : Fin m) :
        (∑ c : Fin 3 ↪ Fin d,
          v b i * v b j * ((v b (c 0)) ^ 2 * (v b (c 1)) ^ 2) *
            (sampleHermite d 2).eval (v b (c 2))) =
          (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) *
            (eta v b * (v b i * v b j)) +
          ∑ c : Fin 3 ↪ Fin d,
            v b i * v b j * pairRemainder d (v b (c 0)) (v b (c 1)) *
              (sampleHermite d 2).eval (v b (c 2)) := by
      calc
        _ = (v b i * v b j / (d : ℝ) ^ 2) *
              (∑ c : Fin 3 ↪ Fin d, (sampleHermite d 2).eval (v b (c 2))) +
            ∑ c : Fin 3 ↪ Fin d,
              v b i * v b j * pairRemainder d (v b (c 0)) (v b (c 1)) *
                (sampleHermite d 2).eval (v b (c 2)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro c _
          rw [pair_square]
          ring
        _ = _ := by
          have hsum : (∑ c : Fin 3 ↪ Fin d,
              (sampleHermite d 2).eval (v b (c 2))) =
              ((d : ℝ) - 1) * ((d : ℝ) - 2) *
                ∑ z : Fin d, (sampleHermite d 2).eval (v b z) :=
            sum_leaf_circle_terminal hd2 (fun z => (sampleHermite d 2).eval (v b z))
          rw [hsum, SeedAlgebra.sum_h2_eq_eta hd v]
          ring
    simp_rw [hrow]
    rw [Finset.sum_add_distrib]
    congr 1
    have hlift : (liftMap v (eta v)) i j =
        ∑ b : Fin m, eta v b * (v b i * v b j) := by
      rw [liftMap_apply, Matrix.sum_apply]
      simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    rw [hlift, Finset.mul_sum]

end EllipsoidFitting.Graph.SeedFirstWrapContractions
