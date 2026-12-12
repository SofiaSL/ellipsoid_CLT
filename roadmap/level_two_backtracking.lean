import roadmap.identity_levels_low
import graph.wrap
import graph.seed.leaf_bridge

/-! # The level-2 backtracking identity for the `𝟙`-terminal

The identity `I = 𝟙 + η` splits the attachment into the repo's `η`-leaf and the `𝟙`-terminal
`pure`: one square joined to the two boundary circles by a degree-one edge each, with matrix
`offdiag(Σ_a v_a v_aᵀ)`. The repo's one-wrap identity `offdiagLiftConstraint_graph` holds for *every*
`FramedShape`, hence for `pure`:

    (𝓛*_off 𝓛) M_pure = M_{wrap pure} + wrapCollision pure.

This file evaluates `M_pure`, and splits `wrapCollision pure` exactly into its **full circle overlap**
(the half-diamond of the paper) `γ_{ij} · M_pure[i,j]` with `γ_{ij} = 2 Σ_a v_a[i]² v_a[j]²`, and the
remaining single-overlap and square-collision terms. -/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Roadmap

open EllipsoidFitting.Graph EllipsoidFitting.Graph.CompressedLiftGram EllipsoidFitting.Graph.WrapTelescope
  EllipsoidFitting.Graph.WrapProductBridge

variable {d m : ℕ}

/-- The `𝟙`-terminal: one square with a degree-one edge to each of the two boundary circles. -/
def pureShape : FramedShape where
  squares := 1
  interior := 0
  edge s c := if s = 0 ∧ c < 2 then 1 else 0

private noncomputable def pureSquareEquiv (m : ℕ) : (Fin 1 ↪ Fin m) ≃ Fin m where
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

private def pureCircleEmbedding {d : ℕ} (i j : Fin d) (hij : i ≠ j) : Fin 2 ↪ Fin d where
  toFun := ![i, j]
  inj' := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all

theorem pure_labelingWeight (v : Fin m → Fin d → ℝ) (s : Fin 1 ↪ Fin m) (c : Fin (0 + 2) ↪ Fin d) :
    pureShape.toShape.labelingWeight v s c = v (s 0) (c 0) * v (s 0) (c 1) := by
  change (∏ a : Fin 1, ∏ b : Fin 2,
    (sampleHermite d (if (a : ℕ) = 0 ∧ (b : ℕ) < 2 then 1 else 0)).eval (v (s a) (c b))) = _
  rw [Fin.prod_univ_one, Fin.prod_univ_two]
  norm_num [sampleHermite]

/-- `M_pure[i,j] = Σ_a v_a[i] v_a[j]` off the diagonal. -/
theorem pure_matrix_apply_of_ne (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    pureShape.toShape.matrix v i j = ∑ a : Fin m, v a i * v a j := by
  change (∑ s : Fin 1 ↪ Fin m, ∑ c : Fin (0 + 2) ↪ Fin d,
    if c 0 = i ∧ c 1 = j then pureShape.toShape.labelingWeight v s c else 0) = _
  simp_rw [pure_labelingWeight]
  apply Fintype.sum_equiv (pureSquareEquiv m)
  intro s
  rw [Finset.sum_eq_single (pureCircleEmbedding i j hij)]
  · have h0 : pureCircleEmbedding i j hij 0 = i := rfl
    have h1 : pureCircleEmbedding i j hij 1 = j := rfl
    simp only [h0, h1, and_self, if_true, pureSquareEquiv, Equiv.coe_fn_mk]
  · intro c _ hc
    rw [if_neg]
    rintro ⟨h0, h1⟩
    apply hc
    apply Function.Embedding.ext
    intro k
    fin_cases k
    · exact h0
    · exact h1
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pure_matrix_eq (v : Fin m → Fin d → ℝ) :
    pureShape.toShape.matrix v = offdiagProjection d (liftMap v (fun _ => (1 : ℝ))) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [FramedShape.matrix_diag_eq_zero]
    simp [SeedAlgebra.seedOffDiag]
  · rw [pure_matrix_apply_of_ne v i j hij]
    simp only [offdiagProjection_apply, SeedAlgebra.seedOffDiag, if_neg hij, liftMap_apply,
      Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, one_smul]

/-- **The one-wrap identity for the `𝟙`-terminal** (level 2 of the expansion):
`(𝓛*_off 𝓛) M_pure = M_{wrap pure} + wrapCollision pure`. -/
theorem level_two_wrap (v : Fin m → Fin d → ℝ) :
    offdiagLiftConstraint v (pureShape.toShape.matrix v) =
      pureShape.wrap.toShape.matrix v + wrapCollision pureShape v :=
  offdiagLiftConstraint_graph pureShape v

/-- The collision matrix of the `𝟙`-terminal, entrywise. -/
theorem wrapCollision_pure_apply (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    wrapCollision pureShape v i j =
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin 2 ↪ Fin d,
        if a = b ∨ i ∈ Set.range c ∨ j ∈ Set.range c then
          v a i * v a j * v a (c 0) * v a (c 1) * (v b (c 0) * v b (c 1)) else 0 := by
  rw [wrapCollision_apply_of_ne pureShape v i j hij]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Fintype.sum_equiv (pureSquareEquiv m) _ _ fun s => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  have hrange : a ∈ Set.range s ↔ a = s 0 := by
    constructor
    · rintro ⟨k, rfl⟩
      have : k = 0 := by apply Fin.ext; have := k.isLt; omega
      rw [this]
    · intro h; exact ⟨0, h.symm⟩
  have hw := pure_labelingWeight v s c
  have hint : interaction pureShape v a s c i j =
      v a i * v a j * v a (c 0) * v a (c 1) * (v (s 0) (c 0) * v (s 0) (c 1)) := by
    unfold interaction
    rw [hw]
    rfl
  rw [hint]
  exact if_congr (or_congr_left hrange) rfl rfl

/-- `γ_{ij} = 2 Σ_a v_a[i]² v_a[j]²`, with mean `2m/d²`. -/
noncomputable def gammaPair (v : Fin m → Fin d → ℝ) (i j : Fin d) : ℝ :=
  2 * ∑ a : Fin m, v a i ^ 2 * v a j ^ 2

/-- Everything in the collision sum except the full circle overlap `{c₀, c₁} = {i, j}`. -/
noncomputable def collisionRest (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) : ℝ :=
  ∑ a : Fin m, ∑ b : Fin m,
    ∑ c ∈ Finset.univ.filter (fun c : Fin 2 ↪ Fin d =>
        ¬(c = pureCircleEmbedding i j hij ∨ c = pureCircleEmbedding j i hij.symm)),
      if a = b ∨ i ∈ Set.range c ∨ j ∈ Set.range c then
        v a i * v a j * v a (c 0) * v a (c 1) * (v b (c 0) * v b (c 1)) else 0

/-- **The level-2 backtracking identity (half-diamond), exact.** The collision matrix of the `𝟙`-terminal is
`γ_{ij} · M_pure[i,j]` (the full circle overlap, both orderings) plus the remaining collision terms:
`wrapCollision pure [i,j] = γ_{ij} Σ_a v_a[i]v_a[j] + collisionRest`. -/
theorem wrapCollision_pure_split (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    wrapCollision pureShape v i j =
      gammaPair v i j * pureShape.toShape.matrix v i j + collisionRest v i j hij := by
  rw [wrapCollision_pure_apply v i j hij, pure_matrix_apply_of_ne v i j hij]
  set e1 := pureCircleEmbedding i j hij with he1
  set e2 := pureCircleEmbedding j i hij.symm with he2
  have hne : e1 ≠ e2 := by
    intro h
    have := congrArg (fun c : Fin 2 ↪ Fin d => c 0) h
    simp [he1, he2, pureCircleEmbedding] at this
    exact hij this
  have hsplit : ∀ a b : Fin m, (∑ c : Fin 2 ↪ Fin d,
      if a = b ∨ i ∈ Set.range c ∨ j ∈ Set.range c then
        v a i * v a j * v a (c 0) * v a (c 1) * (v b (c 0) * v b (c 1)) else 0) =
      2 * (v a i ^ 2 * v a j ^ 2) * (v b i * v b j) +
      ∑ c ∈ Finset.univ.filter (fun c : Fin 2 ↪ Fin d => ¬(c = e1 ∨ c = e2)),
        if a = b ∨ i ∈ Set.range c ∨ j ∈ Set.range c then
          v a i * v a j * v a (c 0) * v a (c 1) * (v b (c 0) * v b (c 1)) else 0 := by
    intro a b
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin 2 ↪ Fin d => c = e1 ∨ c = e2)]
    congr 1
    have hf : Finset.univ.filter (fun c : Fin 2 ↪ Fin d => c = e1 ∨ c = e2) = {e1, e2} := by
      ext c; simp
    rw [hf, Finset.sum_pair hne]
    have h1 : i ∈ Set.range e1 := ⟨0, rfl⟩
    have h2 : i ∈ Set.range e2 := ⟨1, rfl⟩
    rw [if_pos (Or.inr (Or.inl h1)), if_pos (Or.inr (Or.inl h2))]
    have c10 : e1 0 = i := rfl
    have c11 : e1 1 = j := rfl
    have c20 : e2 0 = j := rfl
    have c21 : e2 1 = i := rfl
    rw [c10, c11, c20, c21]
    ring
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib]
  unfold gammaPair collisionRest
  congr 1
  have key : ∀ f g : Fin m → ℝ, ∑ a, ∑ b, 2 * f a * g b = (2 * ∑ a, f a) * ∑ b, g b := by
    intro f g
    have : (2 * ∑ a, f a) = ∑ a, 2 * f a := Finset.mul_sum _ _ _
    rw [this, Finset.sum_mul_sum]
  exact key (fun a => v a i ^ 2 * v a j ^ 2) (fun b => v b i * v b j)

/-- The half-diamond matrix `[γ_{ij} M_pure[i,j]]` (zero diagonal). -/
noncomputable def halfDiamond (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else gammaPair v i j * pureShape.toShape.matrix v i j

/-- The remaining collision terms (zero diagonal). -/
noncomputable def collisionRestMat (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if h : i = j then 0 else collisionRest v i j h

/-- **The level-2 backtracking identity, as matrices.** For every sample `v`,

`(𝓛*_off 𝓛) M_pure = M_{wrap pure} + halfDiamond + collisionRest`,

with `halfDiamond[i,j] = γ_{ij} M_pure[i,j]`, `γ_{ij} = 2 Σ_a v_a[i]² v_a[j]²` (mean `2m/d²`, i.e. `γ`). -/
theorem level_two_backtracking (v : Fin m → Fin d → ℝ) :
    offdiagLiftConstraint v (pureShape.toShape.matrix v) =
      pureShape.wrap.toShape.matrix v + halfDiamond v + collisionRestMat v := by
  rw [level_two_wrap]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [wrapCollision, halfDiamond, collisionRestMat]
  · have := wrapCollision_pure_split v i j hij
    simp only [Matrix.add_apply, halfDiamond, collisionRestMat, if_neg hij, dif_neg hij, this]
    ring

/-- The Schur product of `M_pure` with the fluctuation `γ_{ij} − γ`. -/
noncomputable def halfDiamondFluct (v : Fin m → Fin d → ℝ) (γ : ℝ) : Mat d :=
  fun i j => if i = j then 0 else (gammaPair v i j - γ) * pureShape.toShape.matrix v i j

/-- The half-diamond with `γ_{ij}` replaced by a constant `γ`: `γ M_pure` plus the Schur product with the
fluctuation `γ_{ij} − γ`. -/
theorem halfDiamond_eq (v : Fin m → Fin d → ℝ) (γ : ℝ) :
    halfDiamond v = γ • pureShape.toShape.matrix v + halfDiamondFluct v γ := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [halfDiamond, halfDiamondFluct, FramedShape.matrix_diag_eq_zero]
  · simp only [halfDiamond, halfDiamondFluct, Matrix.add_apply, Matrix.smul_apply, if_neg hij, smul_eq_mul]
    ring

/-! ## Splitting `collisionRest` -/

/-- Embeddings `Fin 2 ↪ Fin d` as ordered pairs of distinct points. -/
private noncomputable def embPairEquiv (d : ℕ) :
    (Fin 2 ↪ Fin d) ≃ {p : Fin d × Fin d // p.1 ≠ p.2} where
  toFun c := ⟨(c 0, c 1), fun h => by
    have := c.injective h
    exact absurd (congrArg Fin.val this) (by decide)⟩
  invFun p := pureCircleEmbedding p.1.1 p.1.2 p.2
  left_inv c := by
    apply Function.Embedding.ext
    intro k
    fin_cases k <;> rfl
  right_inv p := by
    apply Subtype.ext
    rfl

theorem sum_embedding_two (g : (Fin 2 ↪ Fin d) → ℝ) :
    ∑ c : Fin 2 ↪ Fin d, g c =
      ∑ x : Fin d, ∑ y : Fin d, if h : x ≠ y then g (pureCircleEmbedding x y h) else 0 := by
  set f : Fin d × Fin d → ℝ := fun q => if h : q.1 ≠ q.2 then g (pureCircleEmbedding q.1 q.2 h) else 0
    with hf
  have h1 : ∑ c : Fin 2 ↪ Fin d, g c = ∑ p : {p : Fin d × Fin d // p.1 ≠ p.2}, f p.1 := by
    rw [← Fintype.sum_equiv (embPairEquiv d)  g (fun p => f p.1)]
    intro c
    simp only [hf, dif_pos (embPairEquiv d c).2]
    exact (congrArg g ((embPairEquiv d).symm_apply_apply c)).symm
  have h2 : ∑ p : {p : Fin d × Fin d // p.1 ≠ p.2}, f p.1 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 ≠ q.2), f q :=
    (Finset.sum_subtype _ (by intro q; simp) f).symm
  have h3 : ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 ≠ q.2), f q = ∑ q, f q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : q.1 ≠ q.2
    · simp [h]
    · simp [h, hf]
  rw [h1, h2, h3, Fintype.sum_prod_type]

/-- The pairs `(x, y)` of distinct points touching `{i, j}` in exactly one place. -/
def touchOne (i j x y : Fin d) : Prop :=
  x ≠ y ∧ (x = i ∨ y = i ∨ x = j ∨ y = j) ∧ ¬((x = i ∧ y = j) ∨ (x = j ∧ y = i))

/-- The single-overlap pairs are `(i,z), (z,i), (j,z), (z,j)` with `z ∉ {i, j}`. -/
theorem sum_touchOne (H : Fin d → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    ∑ x : Fin d, ∑ y : Fin d, (if touchOne i j x y then H x y else 0) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin d => z ≠ i ∧ z ≠ j),
        (H i z + H z i + H j z + H z j) := by
  have hpoint : ∀ x : Fin d, (∑ y : Fin d, if touchOne i j x y then H x y else 0) =
      (if x = i then ∑ y ∈ Finset.univ.filter (fun y : Fin d => y ≠ i ∧ y ≠ j), H i y else 0) +
      (if x = j then ∑ y ∈ Finset.univ.filter (fun y : Fin d => y ≠ i ∧ y ≠ j), H j y else 0) +
      (if x ≠ i ∧ x ≠ j then H x i + H x j else 0) := by
    intro x
    by_cases hxi : x = i
    · subst hxi
      have : ∀ y : Fin d, (if touchOne x j x y then H x y else 0) = (if y ≠ x ∧ y ≠ j then H x y else 0) := by
        intro y
        by_cases h1 : y = x
        · subst h1; simp [touchOne]
        · by_cases h2 : y = j <;> simp [touchOne, h1, h2, Ne.symm h1]
      simp only [this, Finset.sum_filter, if_true]
      simp [hij]
    · by_cases hxj : x = j
      · subst hxj
        have : ∀ y : Fin d, (if touchOne i x x y then H x y else 0) = (if y ≠ i ∧ y ≠ x then H x y else 0) := by
          intro y
          by_cases h1 : y = x
          · subst h1; simp [touchOne]
          · by_cases h2 : y = i <;> simp [touchOne, h1, h2, Ne.symm h1, hij]
        simp only [this, Finset.sum_filter]
        simp [hxi]
      · have : ∀ y : Fin d, (if touchOne i j x y then H x y else 0) = (if y = i ∨ y = j then H x y else 0) := by
          intro y
          by_cases h1 : y = i
          · subst h1; simp [touchOne, hxi, Ne.symm hxi, hxj]
          · by_cases h2 : y = j
            · subst h2; simp [touchOne, hxj, Ne.symm hxj, hxi, h1]
            · simp [touchOne, h1, h2, hxi, hxj]
        simp only [this]
        have hf : Finset.univ.filter (fun y : Fin d => y = i ∨ y = j) = {i, j} := by ext y; simp
        rw [← Finset.sum_filter, hf, Finset.sum_pair hij]
        simp [hxi, hxj]
  simp_rw [hpoint]
  simp only [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [show (∑ x : Fin d, if x ≠ i ∧ x ≠ j then H x i + H x j else 0) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin d => z ≠ i ∧ z ≠ j), (H z i + H z j) from
    (Finset.sum_filter _ _).symm]
  simp only [Finset.sum_add_distrib]
  ring

/-- The summand of the collision sum. -/
def collF (v : Fin m → Fin d → ℝ) (i j : Fin d) (a b : Fin m) (x y : Fin d) : ℝ :=
  v a i * v a j * v a x * v a y * (v b x * v b y)

/-- `collisionRest` as a sum over ordered pairs of coordinates. -/
theorem collisionRest_pairs (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    collisionRest v i j hij = ∑ a : Fin m, ∑ b : Fin m, ∑ x : Fin d, ∑ y : Fin d,
      if x ≠ y ∧ ¬((x = i ∧ y = j) ∨ (x = j ∧ y = i)) ∧ (a = b ∨ x = i ∨ y = i ∨ x = j ∨ y = j)
      then collF v i j a b x y else 0 := by
  unfold collisionRest
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_filter, sum_embedding_two]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x ≠ y
  · rw [dif_pos hxy]
    have h1 : pureCircleEmbedding x y hxy = pureCircleEmbedding i j hij ↔ (x = i ∧ y = j) := by
      constructor
      · intro h
        exact ⟨congrArg (fun c : Fin 2 ↪ Fin d => c 0) h, congrArg (fun c : Fin 2 ↪ Fin d => c 1) h⟩
      · rintro ⟨rfl, rfl⟩; rfl
    have h2 : pureCircleEmbedding x y hxy = pureCircleEmbedding j i hij.symm ↔ (x = j ∧ y = i) := by
      constructor
      · intro h
        exact ⟨congrArg (fun c : Fin 2 ↪ Fin d => c 0) h, congrArg (fun c : Fin 2 ↪ Fin d => c 1) h⟩
      · rintro ⟨rfl, rfl⟩; rfl
    have hi : i ∈ Set.range (pureCircleEmbedding x y hxy) ↔ (x = i ∨ y = i) := by
      constructor
      · rintro ⟨k, hk⟩
        fin_cases k
        · exact Or.inl hk
        · exact Or.inr hk
      · rintro (h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
    have hj : j ∈ Set.range (pureCircleEmbedding x y hxy) ↔ (x = j ∨ y = j) := by
      constructor
      · rintro ⟨k, hk⟩
        fin_cases k
        · exact Or.inl hk
        · exact Or.inr hk
      · rintro (h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
    have hv : (pureCircleEmbedding x y hxy) 0 = x ∧ (pureCircleEmbedding x y hxy) 1 = y := ⟨rfl, rfl⟩
    by_cases hP : ¬((x = i ∧ y = j) ∨ (x = j ∧ y = i))
    · have hP' : ¬(pureCircleEmbedding x y hxy = pureCircleEmbedding i j hij ∨
          pureCircleEmbedding x y hxy = pureCircleEmbedding j i hij.symm) := by
        rw [h1, h2]; exact hP
      by_cases hQ : a = b ∨ x = i ∨ y = i ∨ x = j ∨ y = j
      · have hQ' : a = b ∨ i ∈ Set.range (pureCircleEmbedding x y hxy) ∨
            j ∈ Set.range (pureCircleEmbedding x y hxy) := by
          rw [hi, hj]
          rcases hQ with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (Or.inl h))
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        rw [if_pos hP', if_pos hQ', if_pos ⟨hxy, hP, hQ⟩]
        simp only [collF, hv.1, hv.2]
      · have hQ' : ¬(a = b ∨ i ∈ Set.range (pureCircleEmbedding x y hxy) ∨
            j ∈ Set.range (pureCircleEmbedding x y hxy)) := by
          rw [hi, hj]
          intro h
          apply hQ
          rcases h with h | (h | h) | (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        rw [if_pos hP', if_neg hQ', if_neg (fun h => hQ h.2.2)]
    · have hP'' : (pureCircleEmbedding x y hxy = pureCircleEmbedding i j hij ∨
          pureCircleEmbedding x y hxy = pureCircleEmbedding j i hij.symm) := by
        rw [h1, h2]; exact not_not.mp hP
      rw [if_neg (not_not.mpr hP''), if_neg (fun h => hP h.2.1)]
  · rw [dif_neg hxy, if_neg (fun h => hxy h.1)]

/-- The square-collision (`a = b`, diamond) part of `collisionRest`: both sample labels coincide and
the circle pair avoids `i` and `j`. -/
noncomputable def squareOnlyRest (v : Fin m → Fin d → ℝ) (i j : Fin d) : ℝ :=
  ∑ a : Fin m, ∑ x : Fin d, ∑ y : Fin d,
    if x ≠ y ∧ ¬(x = i ∨ y = i ∨ x = j ∨ y = j) then collF v i j a a x y else 0

/-- The single-overlap kernel `(Σ_a v_a[i]v_a[j]v_a[x]v_a[y]) · (Σ_b v_b[x]v_b[y])`. -/
noncomputable def pairKernel (v : Fin m → Fin d → ℝ) (i j x y : Fin d) : ℝ :=
  (∑ a : Fin m, v a i * v a j * v a x * v a y) * ∑ b : Fin m, v b x * v b y

/-- The circle-overlap part: the circle pair touches `{i, j}` in exactly one place. -/
noncomputable def circleRest (v : Fin m → Fin d → ℝ) (i j : Fin d) : ℝ :=
  ∑ x : Fin d, ∑ y : Fin d, if touchOne i j x y then pairKernel v i j x y else 0

/-- **The `collisionRest` split, exact.** `collisionRest = squareOnlyRest + circleRest`. -/
theorem collisionRest_split (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    collisionRest v i j hij = squareOnlyRest v i j + circleRest v i j := by
  rw [collisionRest_pairs]
  have step2 : ∀ a : Fin m, (∑ b : Fin m, ∑ x : Fin d, ∑ y : Fin d,
      if x ≠ y ∧ ¬((x = i ∧ y = j) ∨ (x = j ∧ y = i)) ∧ (a = b ∨ x = i ∨ y = i ∨ x = j ∨ y = j)
      then collF v i j a b x y else 0) =
      ∑ x : Fin d, ∑ y : Fin d, ∑ b : Fin m,
        if x ≠ y ∧ ¬((x = i ∧ y = j) ∨ (x = j ∧ y = i)) ∧ (a = b ∨ x = i ∨ y = i ∨ x = j ∨ y = j)
        then collF v i j a b x y else 0 := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  have step3 : ∀ (a : Fin m) (x y : Fin d),
      (∑ b : Fin m, if x ≠ y ∧ ¬((x = i ∧ y = j) ∨ (x = j ∧ y = i)) ∧
          (a = b ∨ x = i ∨ y = i ∨ x = j ∨ y = j) then collF v i j a b x y else 0) =
      (if x ≠ y ∧ ¬(x = i ∨ y = i ∨ x = j ∨ y = j) then collF v i j a a x y else 0) +
      (if touchOne i j x y then ∑ b : Fin m, collF v i j a b x y else 0) := by
    intro a x y
    by_cases hT : x = i ∨ y = i ∨ x = j ∨ y = j
    · have hcond : ∀ b : Fin m, (x ≠ y ∧ ¬((x = i ∧ y = j) ∨ (x = j ∧ y = i)) ∧
          (a = b ∨ x = i ∨ y = i ∨ x = j ∨ y = j)) ↔ touchOne i j x y := by
        intro b
        unfold touchOne
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h1, hT, h2⟩
        · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3, Or.inr hT⟩
      have e : ∀ b : Fin m, (if x ≠ y ∧ ¬((x = i ∧ y = j) ∨ (x = j ∧ y = i)) ∧
          (a = b ∨ x = i ∨ y = i ∨ x = j ∨ y = j) then collF v i j a b x y else 0) =
          (if touchOne i j x y then collF v i j a b x y else 0) := fun b => if_congr (hcond b) rfl rfl
      rw [Finset.sum_congr rfl (fun b _ => e b), if_neg (fun h => h.2 hT), zero_add]
      by_cases htouch : touchOne i j x y
      · simp only [if_pos htouch]
      · simp only [if_neg htouch, Finset.sum_const_zero]
    · have hnotfull : ¬((x = i ∧ y = j) ∨ (x = j ∧ y = i)) := by
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hT (Or.inl h)
        · exact hT (Or.inr (Or.inr (Or.inl h)))
      have htouch : ¬touchOne i j x y := fun h => hT h.2.1
      have e : ∀ b : Fin m, (if x ≠ y ∧ ¬((x = i ∧ y = j) ∨ (x = j ∧ y = i)) ∧
          (a = b ∨ x = i ∨ y = i ∨ x = j ∨ y = j) then collF v i j a b x y else 0) =
          (if x ≠ y then (if a = b then collF v i j a b x y else 0) else 0) := by
        intro b
        by_cases h1 : x ≠ y
        · by_cases h2 : a = b
          · rw [if_pos ⟨h1, hnotfull, Or.inl h2⟩, if_pos h1, if_pos h2]
          · rw [if_neg (fun h => by
              rcases h.2.2 with h3 | h3
              · exact h2 h3
              · exact hT h3), if_pos h1, if_neg h2]
        · rw [if_neg (fun h => h1 h.1), if_neg h1]
      rw [Finset.sum_congr rfl (fun b _ => e b), if_neg htouch, add_zero]
      by_cases hxy : x ≠ y
      · rw [if_pos (And.intro hxy hT)]
        simp only [if_pos hxy]
        rw [Finset.sum_ite_eq]
        simp
      · rw [if_neg (fun h => hxy h.1)]
        simp only [if_neg hxy, Finset.sum_const_zero]
  simp_rw [step2, step3]
  simp only [Finset.sum_add_distrib]
  unfold squareOnlyRest circleRest
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases ht : touchOne i j x y
  · simp only [if_pos ht]
    unfold pairKernel collF
    rw [Finset.sum_mul_sum]
  · simp only [if_neg ht, Finset.sum_const_zero]

theorem pairKernel_comm (v : Fin m → Fin d → ℝ) (i j x y : Fin d) :
    pairKernel v i j x y = pairKernel v i j y x := by
  unfold pairKernel
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by ring
  · exact Finset.sum_congr rfl fun b _ => by ring

/-- **The circle-overlap part in closed form**: `2 Σ_{z ∉ {i,j}} (K(i,z) + K(j,z))` with
`K(i,z) = (Σ_a v_a[i]² v_a[j] v_a[z]) · S_{iz}` and `K(j,z) = (Σ_a v_a[i] v_a[j]² v_a[z]) · S_{jz}`. -/
theorem circleRest_eq (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    circleRest v i j = 2 * ∑ z ∈ Finset.univ.filter (fun z : Fin d => z ≠ i ∧ z ≠ j),
      ((∑ a : Fin m, v a i ^ 2 * v a j * v a z) * (∑ b : Fin m, v b i * v b z) +
       (∑ a : Fin m, v a i * v a j ^ 2 * v a z) * (∑ b : Fin m, v b j * v b z)) := by
  unfold circleRest
  rw [sum_touchOne (pairKernel v i j) i j hij, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [pairKernel_comm v i j z i, pairKernel_comm v i j z j]
  unfold pairKernel
  have h1 : ∑ a : Fin m, v a i * v a j * v a i * v a z = ∑ a : Fin m, v a i ^ 2 * v a j * v a z :=
    Finset.sum_congr rfl fun a _ => by ring
  have h2 : ∑ a : Fin m, v a i * v a j * v a j * v a z = ∑ a : Fin m, v a i * v a j ^ 2 * v a z :=
    Finset.sum_congr rfl fun a _ => by ring
  rw [h1, h2]
  ring

/-- **The square-collision part in closed form**:
`Σ_a v_a[i] v_a[j] · (Σ_{x ≠ y, x,y ∉ {i,j}} v_a[x]² v_a[y]²)`, i.e. `S_{ij}` times
`‖v_a‖⁴ − O(Σ_x v_a[x]⁴)`, so leading coefficient `1` on `M_pure`. -/
theorem squareOnlyRest_eq (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    squareOnlyRest v i j = ∑ a : Fin m, v a i * v a j *
      ∑ x : Fin d, ∑ y : Fin d,
        if x ≠ y ∧ ¬(x = i ∨ y = i ∨ x = j ∨ y = j) then v a x ^ 2 * v a y ^ 2 else 0 := by
  unfold squareOnlyRest
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x ≠ y ∧ ¬(x = i ∨ y = i ∨ x = j ∨ y = j)
  · simp only [if_pos h, collF]; ring
  · simp only [if_neg h, mul_zero]

/-- **The level-2 identity with the split `collisionRest`** (exact):
`(𝓛*_off 𝓛) M_pure [i,j] = M_{wrap pure}[i,j] + γ_{ij} S_{ij} + squareOnlyRest + circleRest` for `i ≠ j`. -/
theorem level_two_full_split (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    offdiagLiftConstraint v (pureShape.toShape.matrix v) i j =
      pureShape.wrap.toShape.matrix v i j + gammaPair v i j * pureShape.toShape.matrix v i j +
        squareOnlyRest v i j + circleRest v i j := by
  have h := congrFun (congrFun (level_two_backtracking v) i) j
  simp only [Matrix.add_apply, halfDiamond, collisionRestMat, if_neg hij, dif_neg hij] at h
  rw [h, collisionRest_split v i j hij]
  ring

/-! ## The operator-level split: valid for every off-diagonal symmetric `X` (pure and leaf sectors at once) -/

/-- The full-overlap pairs `(c,e)` and `(e,c)`. -/
theorem sum_fullPairs (H : Fin d → Fin d → ℝ) (c e : Fin d) (hce : c ≠ e) :
    ∑ x : Fin d, ∑ y : Fin d, (if ((x = c ∧ y = e) ∨ (x = e ∧ y = c)) then H x y else 0) = H c e + H e c := by
  have h : ∀ x y : Fin d, (if ((x = c ∧ y = e) ∨ (x = e ∧ y = c)) then H x y else 0) =
      (if x = c then (if y = e then H x y else 0) else 0) + (if x = e then (if y = c then H x y else 0) else 0) := by
    intro x y
    by_cases hx : x = c
    · subst hx
      by_cases hy : y = e
      · subst hy; simp [hce, Ne.symm hce]
      · simp [hy, hce]
    · by_cases hx2 : x = e
      · subst hx2
        by_cases hy : y = c
        · subst hy; simp [hx]
        · simp [hy, hx]
      · simp [hx, hx2]
  simp_rw [h, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']

/-- The third part: pairs of distinct points both outside `{c, e}`. -/
def disjointPair (c e x y : Fin d) : Prop := x ≠ y ∧ ¬(x = c ∨ y = c ∨ x = e ∨ y = e)

/-- **The operator-level half-diamond split.** For an off-diagonal symmetric `X` and `c ≠ e`,
`(𝓛*_off 𝓛) X [c,e] = γ_{ce} X[c,e] + singleOverlap + disjointPart`. -/
theorem olc_three_way (v : Fin m → Fin d → ℝ) (X : Mat d) (hsym : ∀ a b, X a b = X b a)
    (hdiag : ∀ a, X a a = 0) (c e : Fin d) (hce : c ≠ e) :
    offdiagLiftConstraint v X c e =
      gammaPair v c e * X c e +
      ∑ r : Fin m, v r c * v r e * (∑ z ∈ Finset.univ.filter (fun z : Fin d => z ≠ c ∧ z ≠ e),
        2 * (v r c * v r z * X c z + v r e * v r z * X e z)) +
      ∑ r : Fin m, v r c * v r e * ∑ x : Fin d, ∑ y : Fin d,
        (if disjointPair c e x y then v r x * v r y * X x y else 0) := by
  rw [offdiagLiftConstraint_apply]
  simp only [SeedAlgebra.seedOffDiag, if_neg hce]
  rw [liftMap_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, constraintMap_apply]
  have hq : ∀ r : Fin m, v r ⬝ᵥ (X *ᵥ v r) = ∑ x : Fin d, ∑ y : Fin d, v r x * v r y * X x y := by
    intro r
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hsplit : ∀ r : Fin m, (∑ x : Fin d, ∑ y : Fin d, v r x * v r y * X x y) =
      (2 * (v r c * v r e * X c e)) +
      ∑ z ∈ Finset.univ.filter (fun z : Fin d => z ≠ c ∧ z ≠ e),
        2 * (v r c * v r z * X c z + v r e * v r z * X e z) +
      ∑ x : Fin d, ∑ y : Fin d, (if disjointPair c e x y then v r x * v r y * X x y else 0) := by
    intro r
    set H : Fin d → Fin d → ℝ := fun x y => v r x * v r y * X x y with hH
    have hHsym : ∀ x y, H x y = H y x := fun x y => by simp only [hH]; rw [hsym x y]; ring
    have hpt : ∀ x y : Fin d, H x y =
        (if ((x = c ∧ y = e) ∨ (x = e ∧ y = c)) then H x y else 0) +
        (if touchOne c e x y then H x y else 0) +
        (if disjointPair c e x y then H x y else 0) := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        have : H x x = 0 := by simp [hH, hdiag]
        simp [this]
      · by_cases hT : x = c ∨ y = c ∨ x = e ∨ y = e
        · by_cases hf : (x = c ∧ y = e) ∨ (x = e ∧ y = c)
          · have : ¬touchOne c e x y := fun h => h.2.2 hf
            have : ¬disjointPair c e x y := fun h => h.2 hT
            simp [hf, *]
          · have ht : touchOne c e x y := ⟨hxy, hT, hf⟩
            have : ¬disjointPair c e x y := fun h => h.2 hT
            simp [hf, ht, *]
        · have hf : ¬((x = c ∧ y = e) ∨ (x = e ∧ y = c)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hT (Or.inl h)
            · exact hT (Or.inr (Or.inr (Or.inl h)))
          have ht : ¬touchOne c e x y := fun h => hT h.2.1
          have hd : disjointPair c e x y := ⟨hxy, hT⟩
          simp [hf, ht, hd]
    calc (∑ x : Fin d, ∑ y : Fin d, H x y) =
        ∑ x : Fin d, ∑ y : Fin d, ((if ((x = c ∧ y = e) ∨ (x = e ∧ y = c)) then H x y else 0) +
          (if touchOne c e x y then H x y else 0) + (if disjointPair c e x y then H x y else 0)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hpt x y
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [sum_fullPairs H c e hce, sum_touchOne H c e hce]
        have : ∀ z : Fin d, H c z + H z c + H e z + H z e = 2 * (H c z + H e z) := fun z => by
          rw [hHsym z c, hHsym z e]; ring
        simp_rw [this]
        simp only [hH]
        rw [hsym e c]
        ring
  simp_rw [hq, hsplit]
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · unfold gammaPair
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    · refine Finset.sum_congr rfl fun r _ => ?_
      ring
  · refine Finset.sum_congr rfl fun r _ => ?_
    ring

/-- The level-one matrix `W₁ = (𝓛*_off 𝓛) I` is symmetric with zero diagonal. -/
theorem levelOne_symm_diag (v : Fin m → Fin d → ℝ) :
    (∀ a b, offdiagLiftConstraint v (1 : Mat d) a b = offdiagLiftConstraint v (1 : Mat d) b a) ∧
      ∀ a, offdiagLiftConstraint v (1 : Mat d) a a = 0 := by
  have hs := liftMap_isSymm v (constraintMap v (1 : Mat d))
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · simp only [offdiagLiftConstraint_apply, SeedAlgebra.seedOffDiag]
    by_cases h : a = b
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
      exact hs.apply b a
  · simp [offdiagLiftConstraint_apply, SeedAlgebra.seedOffDiag]

/-- **Level 2 of the identity expansion, split three ways** (exact): with `W₁ = (𝓛*_off 𝓛) I` and `c ≠ e`,
`(𝓛*_off 𝓛)² I [c,e] = γ_{ce} W₁[c,e] + singleOverlap(W₁) + disjointPart(W₁)`. -/
theorem level_two_of_level_one (v : Fin m → Fin d → ℝ) (c e : Fin d) (hce : c ≠ e) :
    offdiagLiftConstraint v (offdiagLiftConstraint v (1 : Mat d)) c e =
      gammaPair v c e * offdiagLiftConstraint v (1 : Mat d) c e +
      ∑ r : Fin m, v r c * v r e * (∑ z ∈ Finset.univ.filter (fun z : Fin d => z ≠ c ∧ z ≠ e),
        2 * (v r c * v r z * offdiagLiftConstraint v (1 : Mat d) c z +
             v r e * v r z * offdiagLiftConstraint v (1 : Mat d) e z)) +
      ∑ r : Fin m, v r c * v r e * ∑ x : Fin d, ∑ y : Fin d,
        (if disjointPair c e x y then v r x * v r y * offdiagLiftConstraint v (1 : Mat d) x y else 0) :=
  olc_three_way v _ (levelOne_symm_diag v).1 (levelOne_symm_diag v).2 c e hce

end EllipsoidFitting.Roadmap
