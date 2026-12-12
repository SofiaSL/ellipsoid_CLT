import graph.iso_gluing

/-!
# Join

This module collects the following parts, each in its own section:

- `join_labeling`: Actual injective labels under a horizontal join
- `join_weight`: Exact Hermite weights of the fresh horizontal product
- `join_product`: Exact horizontal matrix product and its complete collision sum
-/

/-! ## `join_labeling` -/

section

/-!
# Actual injective labels under a horizontal join

Two individually injective graph labels glue to one injective join label
exactly when their sample ranges are disjoint and their coordinate ranges
meet only at the prescribed shared boundary. The weight factorization keeps
all original Hermite factors. No properness hypothesis or collision bound
is used.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape

theorem square_images_ne (τ σ : FramedShape)
    (a : Fin τ.toShape.squares) (b : Fin σ.toShape.squares) :
    (joinLeftEmbedding τ σ).square a ≠ (joinRightEmbedding τ σ).square b := by
  intro h
  have hv := congrArg Fin.val h
  change (a : ℕ) = (b : ℕ)+τ.squares at hv
  have ha : (a : ℕ) < τ.squares := a.isLt
  omega

theorem circle_images_eq_iff (τ σ : FramedShape)
    (a : Fin τ.toShape.circles) (b : Fin σ.toShape.circles) :
    (joinLeftEmbedding τ σ).circle a = (joinRightEmbedding τ σ).circle b ↔
      a = τ.toShape.right ∧ b = σ.toShape.left := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    change (if (a : ℕ)=0 then 0 else if (a : ℕ)=1 then 2 else (a : ℕ)+1) =
      (if (b : ℕ)=0 then 2 else if (b : ℕ)=1 then 1 else (b : ℕ)+(τ.interior+1)) at hv
    have ha : (a : ℕ) < τ.interior+2 := a.isLt
    have hb : (b : ℕ) < σ.interior+2 := b.isLt
    have h1 : (a : ℕ)=1 := by split_ifs at hv <;> omega
    have h0 : (b : ℕ)=0 := by split_ifs at hv <;> omega
    exact ⟨Fin.ext h1,Fin.ext h0⟩
  · rintro ⟨rfl,rfl⟩
    rfl

structure PairLabeling (τ σ : FramedShape) (d m : ℕ) where
  leftSquare : Fin τ.toShape.squares ↪ Fin m
  rightSquare : Fin σ.toShape.squares ↪ Fin m
  leftCircle : Fin τ.toShape.circles ↪ Fin d
  rightCircle : Fin σ.toShape.circles ↪ Fin d
  glue : leftCircle τ.toShape.right = rightCircle σ.toShape.left

@[ext] theorem PairLabeling.ext {τ σ : FramedShape} {d m : ℕ}
    {L R : PairLabeling τ σ d m}
    (hs : L.leftSquare=R.leftSquare) (ht : L.rightSquare=R.rightSquare)
    (hc : L.leftCircle=R.leftCircle) (hd : L.rightCircle=R.rightCircle) : L=R := by
  cases L
  cases R
  cases hs
  cases ht
  cases hc
  cases hd
  rfl

def PairLabeling.Fresh {τ σ : FramedShape} {d m : ℕ} (L : PairLabeling τ σ d m) : Prop :=
  (∀ a b, L.leftSquare a ≠ L.rightSquare b) ∧
    (∀ a b, L.leftCircle a = L.rightCircle b → a=τ.toShape.right ∧ b=σ.toShape.left)

/-- Freshness also excludes equality of the two external matrix indices.
Diagonal products therefore remain in the collision part. -/
theorem PairLabeling.fresh_outer_ne {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) (h : L.Fresh) :
    L.leftCircle τ.toShape.left ≠ L.rightCircle σ.toShape.right := by
  intro he
  have hv := congrArg Fin.val (h.2 τ.toShape.left σ.toShape.right he).1
  change 0=1 at hv
  omega

private instance pairLabelingFinite (τ σ : FramedShape) (d m : ℕ) :
    Finite (PairLabeling τ σ d m) := by
  apply Finite.of_injective (fun L : PairLabeling τ σ d m =>
    ((L.leftSquare,L.rightSquare),(L.leftCircle,L.rightCircle)))
  intro L R h
  exact PairLabeling.ext
    (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.1.2) h)
    (congrArg (fun z => z.2.1) h) (congrArg (fun z => z.2.2) h)

noncomputable instance pairLabelingFintype (τ σ : FramedShape) (d m : ℕ) :
    Fintype (PairLabeling τ σ d m) := Fintype.ofFinite _

def PairLabeling.restrict (τ σ : FramedShape) {d m : ℕ}
    (s : Fin (join τ σ).toShape.squares ↪ Fin m)
    (c : Fin (join τ σ).toShape.circles ↪ Fin d) : PairLabeling τ σ d m where
  leftSquare := (joinLeftEmbedding τ σ).square.trans s
  rightSquare := (joinRightEmbedding τ σ).square.trans s
  leftCircle := (joinLeftEmbedding τ σ).circle.trans c
  rightCircle := (joinRightEmbedding τ σ).circle.trans c
  glue := rfl

theorem PairLabeling.restrict_fresh (τ σ : FramedShape) {d m : ℕ}
    (s : Fin (join τ σ).toShape.squares ↪ Fin m)
    (c : Fin (join τ σ).toShape.circles ↪ Fin d) :
    (PairLabeling.restrict τ σ s c).Fresh := by
  constructor
  · intro a b h
    exact square_images_ne τ σ a b (s.injective h)
  · intro a b h
    exact (circle_images_eq_iff τ σ a b).mp (c.injective h)

def PairLabeling.mergeSquare {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) (h : L.Fresh) :
    Fin (join τ σ).toShape.squares ↪ Fin m where
  toFun := joinSquareMap τ σ L.leftSquare L.rightSquare
  inj' := by
    intro a b hab
    rcases join_square_cover τ σ a with ⟨u,rfl⟩ | ⟨u,rfl⟩ <;>
      rcases join_square_cover τ σ b with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · rw [joinSquareMap_left,joinSquareMap_left] at hab
      exact congrArg (joinLeftEmbedding τ σ).square (L.leftSquare.injective hab)
    · rw [joinSquareMap_left,joinSquareMap_right] at hab
      exact False.elim (h.1 u v hab)
    · rw [joinSquareMap_right,joinSquareMap_left] at hab
      exact False.elim (h.1 v u hab.symm)
    · rw [joinSquareMap_right,joinSquareMap_right] at hab
      exact congrArg (joinRightEmbedding τ σ).square (L.rightSquare.injective hab)

def PairLabeling.mergeCircle {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) (h : L.Fresh) :
    Fin (join τ σ).toShape.circles ↪ Fin d where
  toFun := joinCircleMap τ σ L.leftCircle L.rightCircle
  inj' := by
    intro a b hab
    rcases join_circle_cover τ σ a with ⟨u,rfl⟩ | ⟨u,rfl⟩ <;>
      rcases join_circle_cover τ σ b with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · rw [joinCircleMap_left,joinCircleMap_left] at hab
      exact congrArg (joinLeftEmbedding τ σ).circle (L.leftCircle.injective hab)
    · rw [joinCircleMap_left,joinCircleMap_right _ _ _ _ L.glue] at hab
      exact (circle_images_eq_iff τ σ u v).mpr (h.2 u v hab)
    · rw [joinCircleMap_right _ _ _ _ L.glue,joinCircleMap_left] at hab
      exact ((circle_images_eq_iff τ σ v u).mpr (h.2 v u hab.symm)).symm
    · rw [joinCircleMap_right _ _ _ _ L.glue,joinCircleMap_right _ _ _ _ L.glue] at hab
      exact congrArg (joinRightEmbedding τ σ).circle (L.rightCircle.injective hab)

/-- No labels are forgotten in the fresh part: it is exactly the injective
labeling type of the actual prescribed horizontal join. -/
def joinLabelingEquiv (τ σ : FramedShape) (d m : ℕ) :
    ((Fin (join τ σ).toShape.squares ↪ Fin m) ×
      (Fin (join τ σ).toShape.circles ↪ Fin d)) ≃
      {L : PairLabeling τ σ d m // L.Fresh} where
  toFun z := ⟨PairLabeling.restrict τ σ z.1 z.2,PairLabeling.restrict_fresh τ σ z.1 z.2⟩
  invFun z := (z.val.mergeSquare z.property,z.val.mergeCircle z.property)
  left_inv z := by
    apply Prod.ext
    · apply Function.Embedding.ext
      intro a
      rcases join_square_cover τ σ a with ⟨b,rfl⟩ | ⟨b,rfl⟩
      · exact joinSquareMap_left τ σ _ _ b
      · exact joinSquareMap_right τ σ _ _ b
    · apply Function.Embedding.ext
      intro c
      rcases join_circle_cover τ σ c with ⟨b,rfl⟩ | ⟨b,rfl⟩
      · exact joinCircleMap_left τ σ _ _ b
      · exact joinCircleMap_right τ σ _ _ (PairLabeling.restrict τ σ z.1 z.2).glue b
  right_inv z := by
    apply Subtype.ext
    apply PairLabeling.ext <;> apply Function.Embedding.ext
    · exact joinSquareMap_left τ σ _ _
    · exact joinSquareMap_right τ σ _ _
    · exact joinCircleMap_left τ σ _ _
    · exact joinCircleMap_right τ σ _ _ z.val.glue

/-- Every nonfresh actual pair has a literal repeated sample vertex or an
extra repeated coordinate vertex, not an assumed improper graph class. -/
theorem PairLabeling.not_fresh_iff {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) :
    ¬L.Fresh ↔
      (∃ a b, L.leftSquare a = L.rightSquare b) ∨
      (∃ a b, L.leftCircle a=L.rightCircle b ∧
        (a≠τ.toShape.right ∨ b≠σ.toShape.left)) := by
  classical
  simp only [PairLabeling.Fresh,not_and_or,not_forall,not_not,exists_prop]

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `join_weight` -/

section

/-!
# Exact Hermite weights of the fresh horizontal product

The two square blocks are disjoint. Each keeps its whole incidence row,
so restricting one globally injective join labeling factors its weight into
the original two graph weights. This remains valid for arbitrary shapes.
-/

open Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape

private theorem rowProduct_restrict {τ σ : BipartiteShape}
    (e : Embedding τ σ) (he : e.RowSurjective) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (S : Fin σ.squares ↪ Fin m)
    (C : Fin σ.circles ↪ Fin d) (a : Fin τ.squares) :
    (∏ c : Fin σ.circles,
      (sampleHermite d (σ.index (e.square a) c)).eval (v (S (e.square a)) (C c))) =
      ∏ c : Fin τ.circles,
        (sampleHermite d (τ.index a c)).eval (v (S (e.square a)) (C (e.circle c))) := by
  let F : Fin σ.circles → ℝ := fun c =>
    (sampleHermite d (σ.index (e.square a) c)).eval (v (S (e.square a)) (C c))
  have hout (c : Fin σ.circles) (hc : c ∉ Finset.univ.image e.circle) : F c=1 := by
    have hz : σ.index (e.square a) c=0 := by
      by_contra hz
      obtain ⟨b,hb⟩ := he a c hz
      exact hc (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,hb⟩)
    simp only [F,hz,sampleHermite_zero,eval_one]
  change (∏ c, F c) = _
  calc
    _ = ∏ c ∈ Finset.univ.image e.circle, F c :=
      (Finset.prod_subset (Finset.subset_univ _) (fun c _ hc => hout c hc)).symm
    _ = ∏ c, F (e.circle c) := Finset.prod_image e.circle.injective.injOn
    _ = _ := by
      apply Finset.prod_congr rfl
      intro c _
      simp only [F,e.edge]

noncomputable def joinSquareEquiv (τ σ : FramedShape) :
    (Fin τ.toShape.squares ⊕ Fin σ.toShape.squares) ≃ Fin (join τ σ).toShape.squares :=
  Equiv.ofBijective (Sum.elim (joinLeftEmbedding τ σ).square (joinRightEmbedding τ σ).square) (by
    constructor
    · intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl ((joinLeftEmbedding τ σ).square.injective hab)
        | inr b => exact False.elim (square_images_ne τ σ a b hab)
      | inr a =>
        cases b with
        | inl b => exact False.elim (square_images_ne τ σ b a hab.symm)
        | inr b => exact congrArg Sum.inr ((joinRightEmbedding τ σ).square.injective hab)
    · intro a
      rcases join_square_cover τ σ a with ⟨b,hb⟩ | ⟨b,hb⟩
      · exact ⟨.inl b,hb⟩
      · exact ⟨.inr b,hb⟩)

/-- The concrete graph labeling weight factors exactly, rather than being
bounded entrywise or replaced by a proper-cactus approximation. -/
theorem labelingWeight_join (τ σ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ)
    (S : Fin (join τ σ).toShape.squares ↪ Fin m)
    (C : Fin (join τ σ).toShape.circles ↪ Fin d) :
    (join τ σ).toShape.labelingWeight v S C =
      τ.toShape.labelingWeight v ((joinLeftEmbedding τ σ).square.trans S)
        ((joinLeftEmbedding τ σ).circle.trans C) *
      σ.toShape.labelingWeight v ((joinRightEmbedding τ σ).square.trans S)
        ((joinRightEmbedding τ σ).circle.trans C) := by
  unfold BipartiteShape.labelingWeight
  rw [← (joinSquareEquiv τ σ).prod_comp,Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro a _
    exact rowProduct_restrict (joinLeftEmbedding τ σ)
      (joinLeftEmbedding_rowSurjective τ σ) v S C a
  · apply Finset.prod_congr rfl
    intro a _
    exact rowProduct_restrict (joinRightEmbedding τ σ)
      (joinRightEmbedding_rowSurjective τ σ) v S C a

noncomputable def PairLabeling.weight {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) (v : Fin m → Fin d → ℝ) : ℝ :=
  τ.toShape.labelingWeight v L.leftSquare L.leftCircle *
    σ.toShape.labelingWeight v L.rightSquare L.rightCircle

theorem PairLabeling.restrict_weight (τ σ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ)
    (S : Fin (join τ σ).toShape.squares ↪ Fin m)
    (C : Fin (join τ σ).toShape.circles ↪ Fin d) :
    (PairLabeling.restrict τ σ S C).weight v = (join τ σ).toShape.labelingWeight v S C :=
  (labelingWeight_join τ σ v S C).symm

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `join_product` -/

section

/-!
# Exact horizontal matrix product and its complete collision sum

The proper join is precisely the globally fresh part of the product of
individual injective graph labelings. The complement retains all original
Hermite factors, including repeated samples, repeated coordinates, and
coincident external matrix indices. No collided shape is called proper.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape

private abbrev RawPair (τ σ : FramedShape) (d m : ℕ) :=
  ((Fin τ.toShape.squares ↪ Fin m) × (Fin τ.toShape.circles ↪ Fin d)) ×
    ((Fin σ.toShape.squares ↪ Fin m) × (Fin σ.toShape.circles ↪ Fin d))

private def rawGlue {τ σ : FramedShape} {d m : ℕ} (z : RawPair τ σ d m) : Prop :=
  z.1.2 τ.toShape.right = z.2.2 σ.toShape.left

private def pairRawEquiv (τ σ : FramedShape) (d m : ℕ) :
    PairLabeling τ σ d m ≃ {z : RawPair τ σ d m // rawGlue z} where
  toFun L := ⟨((L.leftSquare,L.leftCircle),(L.rightSquare,L.rightCircle)),L.glue⟩
  invFun z := ⟨z.val.1.1,z.val.2.1,z.val.1.2,z.val.2.2,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def PairLabeling.entryWeight {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) (v : Fin m → Fin d → ℝ) (i j : Fin d) : ℝ :=
  if L.leftCircle τ.toShape.left=i ∧ L.rightCircle σ.toShape.right=j then L.weight v else 0

theorem sum_subtype_indicator {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (F : α → ℝ) :
    (∑ a : {a // P a}, F a.val) = ∑ a, if P a then F a else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by intro a; simp) _).symm

private theorem sum_glued_entries {d : ℕ} (i j a b c e : Fin d) (x y : ℝ) :
    (∑ n : Fin d, (if a=i ∧ b=n then x else 0) * (if c=n ∧ e=j then y else 0)) =
      if b=c ∧ a=i ∧ e=j then x*y else 0 := by
  by_cases ha : a=i
  · by_cases he : e=j
    · rw [Finset.sum_eq_single b]
      · by_cases hbc : b=c <;> simp [ha,he,hbc,eq_comm]
      · intro n _ hnb
        have hbn : b≠n := Ne.symm hnb
        simp [hbn]
      · simp
    · simp [he]
  · simp [ha]

/-- Every ordered pair of individual injective graph labels is retained,
with the actual intermediate matrix index eliminated by its equality. -/
theorem matrix_product_eq_pair_sum (τ σ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    (τ.toShape.matrix v * σ.toShape.matrix v) i j =
      ∑ L : PairLabeling τ σ d m, L.entryWeight v i j := by
  let F : RawPair τ σ d m → ℝ := fun z =>
    if z.1.2 τ.toShape.left=i ∧ z.2.2 σ.toShape.right=j then
      τ.toShape.labelingWeight v z.1.1 z.1.2 *
        σ.toShape.labelingWeight v z.2.1 z.2.2 else 0
  have hraw : (∑ L : PairLabeling τ σ d m, L.entryWeight v i j) =
      ∑ z : RawPair τ σ d m, if rawGlue z then F z else 0 := by
    calc
      _ = ∑ z : {z : RawPair τ σ d m // rawGlue z}, F z.val := by
        apply Fintype.sum_equiv (pairRawEquiv τ σ d m)
        intro L
        rfl
      _ = _ := sum_subtype_indicator _ _
  rw [hraw]
  simp only [Fintype.sum_prod_type]
  change (∑ n : Fin d,
    (∑ sl, ∑ cl, if cl τ.toShape.left=i ∧ cl τ.toShape.right=n then
      τ.toShape.labelingWeight v sl cl else 0) *
    (∑ sr, ∑ cr, if cr σ.toShape.left=n ∧ cr σ.toShape.right=j then
      σ.toShape.labelingWeight v sr cr else 0)) = _
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro sl _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro cl _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro sr _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro cr _
  rw [sum_glued_entries]
  dsimp only [rawGlue,F]
  convert (ite_and (P := cl τ.toShape.right=cr σ.toShape.left)
    (Q := cl τ.toShape.left=i ∧ cr σ.toShape.right=j)
    (a := τ.toShape.labelingWeight v sl cl * σ.toShape.labelingWeight v sr cr)
    (b := (0 : ℝ))) using 1; congr!
  funext x y
  by_cases hg : cl τ.toShape.right = cr σ.toShape.left
  · trans x
    · exact ite_eq_left hg
    · exact (ite_eq_left hg).symm
  · trans y
    · exact ite_eq_right hg
    · exact (ite_eq_right hg).symm

/-- Freshness cancels the entire actual join graph, with the same labels
and Hermite products. In particular no entrywise probabilistic comparison
is involved in this cancellation. -/
theorem matrix_join_eq_fresh_pair_sum (τ σ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    (join τ σ).toShape.matrix v i j =
      ∑ L : PairLabeling τ σ d m, if L.Fresh then L.entryWeight v i j else 0 := by
  rw [← sum_subtype_indicator (fun L : PairLabeling τ σ d m => L.Fresh)
    (fun L => L.entryWeight v i j)]
  calc
    _ = ∑ z : (Fin (join τ σ).toShape.squares ↪ Fin m) ×
        (Fin (join τ σ).toShape.circles ↪ Fin d),
        if z.2 (join τ σ).toShape.left=i ∧ z.2 (join τ σ).toShape.right=j then
          (join τ σ).toShape.labelingWeight v z.1 z.2 else 0 :=
      (Fintype.sum_prod_type _).symm
    _ = _ := by
      apply Fintype.sum_equiv (joinLabelingEquiv τ σ d m)
      intro z
      change (if z.2 (join τ σ).toShape.left=i ∧ z.2 (join τ σ).toShape.right=j then
        (join τ σ).toShape.labelingWeight v z.1 z.2 else 0) =
          (PairLabeling.restrict τ σ z.1 z.2).entryWeight v i j
      unfold PairLabeling.entryWeight
      rw [PairLabeling.restrict_weight]
      rfl

/-- The union of all nonfresh-label events is kept once; overlapping sample
and coordinate collisions are not counted multiple times. -/
noncomputable def collisionMatrix (τ σ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) : Mat d := fun i j =>
  ∑ L : PairLabeling τ σ d m, if L.Fresh then 0 else L.entryWeight v i j

theorem matrix_product_eq_join_add_collision (τ σ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    τ.toShape.matrix v * σ.toShape.matrix v =
      (join τ σ).toShape.matrix v + collisionMatrix τ σ v := by
  ext i j
  rw [Matrix.add_apply,matrix_product_eq_pair_sum,matrix_join_eq_fresh_pair_sum]
  unfold collisionMatrix
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro L _
  by_cases hf : L.Fresh <;> simp [hf]

theorem matrix_product_sub_join_eq_collision (τ σ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    τ.toShape.matrix v * σ.toShape.matrix v - (join τ σ).toShape.matrix v =
      collisionMatrix τ σ v := by
  rw [matrix_product_eq_join_add_collision]
  abel

end EllipsoidFitting.Graph.HorizontalJoin

end
