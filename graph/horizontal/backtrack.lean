import graph.horizontal.full_backtrack
import graph.hermite_geometry
import random_matrix.gaussian

/-!
# Backtrack

This module collects the following parts, each in its own section:

- `backtrack_compensation`: Exact conditional compensation of a full horizontal backtrack
- `backtrack_labels`: The exact label parameterization of a full horizontal backtrack
-/

/-! ## `backtrack_compensation` -/

section

/-!
# Exact conditional compensation of a full horizontal backtrack

Fresh Gaussian rows are substituted only at the sample labels of the matched
piece. The original tail is fixed under this substitution, since its sample
labels are disjoint from the matched piece. The Gaussian mean of the square is
therefore its exact Hermite norm, and its centered remainder has conditional
mean zero. No asymptotic estimate or replacement of a finite labeling count is
made here.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape

/-- Replace exactly the rows in the image of an injective sample labeling. -/
noncomputable def resampleSquareRows {n d m : ℕ} (s : Fin n ↪ Fin m)
    (x : Fin n → Fin d → ℝ) (v : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ :=
  Function.extend s x v

@[simp] theorem resampleSquareRows_image {n d m : ℕ} (s : Fin n ↪ Fin m)
    (x : Fin n → Fin d → ℝ) (v : Fin m → Fin d → ℝ) (a : Fin n) :
    resampleSquareRows s x v (s a) = x a := by
  exact s.injective.extend_apply x v a

theorem resampleSquareRows_outside {n d m : ℕ} (s : Fin n ↪ Fin m)
    (x : Fin n → Fin d → ℝ) (v : Fin m → Fin d → ℝ) (i : Fin m)
    (hi : i ∉ Set.range s) : resampleSquareRows s x v i = v i := by
  exact Function.extend_apply' x v i hi

/-- The resampled matched piece is precisely the same graph on the fresh rows. -/
theorem labelingWeight_resample_self (μ : BipartiteShape) {d m : ℕ}
    (s : Fin μ.squares ↪ Fin m) (c : Fin μ.circles ↪ Fin d)
    (x : Fin μ.squares → Fin d → ℝ) (v : Fin m → Fin d → ℝ) :
    μ.labelingWeight (resampleSquareRows s x v) s c =
      μ.labelingWeight x (Function.Embedding.refl _) c := by
  unfold BipartiteShape.labelingWeight
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro b _
  simp only [resampleSquareRows_image,Function.Embedding.refl_apply]

/-- Disjointness of actual sample labels leaves the entire original tail fixed. -/
theorem labelingWeight_resample_disjoint (μ ν : BipartiteShape) {d m : ℕ}
    (s : Fin μ.squares ↪ Fin m) (_c : Fin μ.circles ↪ Fin d)
    (s' : Fin ν.squares ↪ Fin m) (c' : Fin ν.circles ↪ Fin d)
    (hdisj : ∀ a b, s a ≠ s' b)
    (x : Fin μ.squares → Fin d → ℝ) (v : Fin m → Fin d → ℝ) :
    ν.labelingWeight (resampleSquareRows s x v) s' c' = ν.labelingWeight v s' c' := by
  unfold BipartiteShape.labelingWeight
  apply Finset.prod_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro z _
  have hn : s' b ∉ Set.range s := by
    rintro ⟨a,ha⟩
    exact hdisj a b ha
  rw [resampleSquareRows_outside s x v (s' b) hn]

/-- Exact mean with the tail held pointwise fixed, rather than averaged away. -/
theorem integral_resampled_square_mul_tail (μ ν : BipartiteShape)
    (hμ : ∀ a b, μ.index a b ≤ 2) {d m : ℕ}
    (s : Fin μ.squares ↪ Fin m) (c : Fin μ.circles ↪ Fin d)
    (s' : Fin ν.squares ↪ Fin m) (c' : Fin ν.circles ↪ Fin d)
    (hdisj : ∀ a b, s a ≠ s' b) (v : Fin m → Fin d → ℝ) :
    (∫ x, μ.labelingWeight (resampleSquareRows s x v) s c ^ 2 *
        ν.labelingWeight (resampleSquareRows s x v) s' c'
      ∂gaussianSample d μ.squares) = μ.hermiteNorm d * ν.labelingWeight v s' c' := by
  simp_rw [labelingWeight_resample_self,
    labelingWeight_resample_disjoint μ ν s c s' c' hdisj]
  rw [integral_mul_const,μ.integral_labelingWeight_sq hμ]

/-- The compensated matched square has exact conditional mean zero. -/
theorem integral_resampled_centered_square_mul_tail (μ ν : BipartiteShape)
    (hμ : ∀ a b, μ.index a b ≤ 2) {d m : ℕ}
    (s : Fin μ.squares ↪ Fin m) (c : Fin μ.circles ↪ Fin d)
    (s' : Fin ν.squares ↪ Fin m) (c' : Fin ν.circles ↪ Fin d)
    (hdisj : ∀ a b, s a ≠ s' b) (v : Fin m → Fin d → ℝ) :
    (∫ x, (μ.labelingWeight (resampleSquareRows s x v) s c ^ 2 - μ.hermiteNorm d) *
        ν.labelingWeight (resampleSquareRows s x v) s' c'
      ∂gaussianSample d μ.squares) = 0 := by
  simp_rw [labelingWeight_resample_self,
    labelingWeight_resample_disjoint μ ν s c s' c' hdisj]
  rw [integral_mul_const]
  have hi : Integrable (fun x : Fin μ.squares → Fin d → ℝ =>
      μ.labelingWeight x (Function.Embedding.refl _) c ^ 2)
      (gaussianSample d μ.squares) :=
    ((μ.labelingWeight_isPolyFn (Function.Embedding.refl _) c).pow 2).integrable
  rw [integral_sub hi (integrable_const _),μ.integral_labelingWeight_sq hμ]
  simp

/-- The terminal two-piece backtrack has the same exact norm subtraction.
This case does not introduce a raw empty injective graph as a tail. -/
noncomputable def PairLabeling.backtrackCentered {τ μ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ μ d m) (v : Fin m → Fin d → ℝ) : ℝ :=
  μ.toShape.labelingWeight v L.rightSquare L.rightCircle ^ 2 - μ.toShape.hermiteNorm d

theorem PairLabeling.backtracks_compensated_split {τ μ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ μ d m) (h : L.Backtracks) (v : Fin m → Fin d → ℝ) :
    L.weight v = L.backtrackCentered v + μ.toShape.hermiteNorm d := by
  rw [L.backtracks_weight_eq_square h]
  unfold PairLabeling.backtrackCentered
  ring

theorem PairLabeling.integral_backtrackCentered {τ μ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ μ d m) (hμ : ∀ a b, μ.toShape.index a b ≤ 2) :
    (∫ v, L.backtrackCentered v ∂gaussianSample d m) = 0 := by
  unfold PairLabeling.backtrackCentered
  rw [integral_sub
    (((μ.toShape.labelingWeight_isPolyFn L.rightSquare L.rightCircle).pow 2).integrable)
    (integrable_const _),μ.toShape.integral_labelingWeight_sq hμ]
  simp

theorem PairLabeling.integral_backtracks {τ μ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ μ d m) (h : L.Backtracks)
    (hμ : ∀ a b, μ.toShape.index a b ≤ 2) :
    (∫ v, L.weight v ∂gaussianSample d m) = μ.toShape.hermiteNorm d := by
  simp_rw [L.backtracks_weight_eq_square h]
  exact μ.toShape.integral_labelingWeight_sq hμ L.rightSquare L.rightCircle

/-- The centered part of the actual first-piece square, multiplied by the
untouched tail. This is defined without a chosen backtrack isomorphism. -/
noncomputable def PairLabeling.backtrackFirstCentered {τ μ ν : FramedShape} {d m : ℕ}
    (L : PairLabeling τ (join μ ν) d m) (v : Fin m → Fin d → ℝ) : ℝ :=
  ((μ.toShape.labelingWeight v ((joinLeftEmbedding μ ν).square.trans L.rightSquare)
      ((joinLeftEmbedding μ ν).circle.trans L.rightCircle)) ^ 2 - μ.toShape.hermiteNorm d) *
    ν.toShape.labelingWeight v ((joinRightEmbedding μ ν).square.trans L.rightSquare)
      ((joinRightEmbedding μ ν).circle.trans L.rightCircle)

/-- A full backtrack splits into its exact compensated Hermite square and its
exact norm times the original tail, before any coefficient or label summation. -/
theorem PairLabeling.backtracksFirst_compensated_split
    {τ μ ν : FramedShape} {d m : ℕ}
    (L : PairLabeling τ (join μ ν) d m) (h : L.BacktracksFirst)
    (v : Fin m → Fin d → ℝ) :
    L.weight v = L.backtrackFirstCentered v + μ.toShape.hermiteNorm d *
      ν.toShape.labelingWeight v ((joinRightEmbedding μ ν).square.trans L.rightSquare)
        ((joinRightEmbedding μ ν).circle.trans L.rightCircle) := by
  rw [L.backtracksFirst_weight_eq_square_mul_tail h]
  unfold PairLabeling.backtrackFirstCentered
  ring

/-- The two actual pieces of the injective right chain have disjoint sample
labels. No additional probabilistic independence hypothesis is supplied. -/
theorem PairLabeling.right_piece_sample_disjoint {τ μ ν : FramedShape} {d m : ℕ}
    (L : PairLabeling τ (join μ ν) d m) (a : Fin μ.toShape.squares)
    (b : Fin ν.toShape.squares) :
    ((joinLeftEmbedding μ ν).square.trans L.rightSquare) a ≠
      ((joinRightEmbedding μ ν).square.trans L.rightSquare) b := by
  intro he
  exact square_images_ne μ ν a b (L.rightSquare.injective he)

/-- The compensated actual backtrack term vanishes when only the matched
piece's sample rows are averaged, for every fixed value of the tail rows. -/
theorem PairLabeling.integral_backtrackFirstCentered_resampled
    {τ μ ν : FramedShape} {d m : ℕ}
    (L : PairLabeling τ (join μ ν) d m) (hμ : ∀ a b, μ.toShape.index a b ≤ 2)
    (v : Fin m → Fin d → ℝ) :
    (∫ x, L.backtrackFirstCentered
      (resampleSquareRows ((joinLeftEmbedding μ ν).square.trans L.rightSquare) x v)
      ∂gaussianSample d μ.toShape.squares) = 0 := by
  exact integral_resampled_centered_square_mul_tail μ.toShape ν.toShape hμ
    ((joinLeftEmbedding μ ν).square.trans L.rightSquare)
    ((joinLeftEmbedding μ ν).circle.trans L.rightCircle)
    ((joinRightEmbedding μ ν).square.trans L.rightSquare)
    ((joinRightEmbedding μ ν).circle.trans L.rightCircle)
    L.right_piece_sample_disjoint v

/-- Exact fixed-tail expectation of the original full-backtrack factor product. -/
theorem PairLabeling.integral_backtracksFirst_resampled
    {τ μ ν : FramedShape} {d m : ℕ}
    (L : PairLabeling τ (join μ ν) d m) (h : L.BacktracksFirst)
    (hμ : ∀ a b, μ.toShape.index a b ≤ 2) (v : Fin m → Fin d → ℝ) :
    (∫ x, L.weight
      (resampleSquareRows ((joinLeftEmbedding μ ν).square.trans L.rightSquare) x v)
      ∂gaussianSample d μ.toShape.squares) = μ.toShape.hermiteNorm d *
        ν.toShape.labelingWeight v ((joinRightEmbedding μ ν).square.trans L.rightSquare)
          ((joinRightEmbedding μ ν).circle.trans L.rightCircle) := by
  simp_rw [L.backtracksFirst_weight_eq_square_mul_tail h]
  exact integral_resampled_square_mul_tail μ.toShape ν.toShape hμ
    ((joinLeftEmbedding μ ν).square.trans L.rightSquare)
    ((joinLeftEmbedding μ ν).circle.trans L.rightCircle)
    ((joinRightEmbedding μ ν).square.trans L.rightSquare)
    ((joinRightEmbedding μ ν).circle.trans L.rightCircle)
    L.right_piece_sample_disjoint v

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `backtrack_labels` -/

section

/-!
# The exact label parameterization of a full horizontal backtrack

For each injective labeling of the right graph, a reversed graph isomorphism
uniquely determines the left labeling. Conversely, injectivity makes the
isomorphism unique once both actual labelings are fixed. Thus the existential
backtrack property has exactly one isomorphism multiplicity, with no choice
of an isomorphism counted twice for a fixed original pair of labels.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape

/-- Two purported full-backtrack isomorphisms agreeing with the original
injective labels are equal on every vertex. -/
theorem PairLabeling.backtracksFirst_iso_unique {τ μ ν : FramedShape} {d m : ℕ}
    (L : PairLabeling τ (join μ ν) d m) (e f : Iso τ.toShape.transpose μ.toShape)
    (hes : ∀ a, L.leftSquare a=L.rightSquare ((joinLeftEmbedding μ ν).square (e.square a)))
    (hec : ∀ b, L.leftCircle b=L.rightCircle ((joinLeftEmbedding μ ν).circle (e.circle b)))
    (hfs : ∀ a, L.leftSquare a=L.rightSquare ((joinLeftEmbedding μ ν).square (f.square a)))
    (hfc : ∀ b, L.leftCircle b=L.rightCircle ((joinLeftEmbedding μ ν).circle (f.circle b))) : e=f := by
  apply Iso.ext
  · apply Equiv.ext
    intro a
    apply (joinLeftEmbedding μ ν).square.injective
    apply L.rightSquare.injective
    exact (hes a).symm.trans (hfs a)
  · apply Equiv.ext
    intro b
    apply (joinLeftEmbedding μ ν).circle.injective
    apply L.rightCircle.injective
    exact (hec b).symm.trans (hfc b)

/-- The literal source labels generated by a reversed isomorphism and the
actual injective labeling of the complete right chain. -/
def backtrackFirstOfRight {τ μ ν : FramedShape} {d m : ℕ}
    (e : Iso τ.toShape.transpose μ.toShape)
    (s : Fin (join μ ν).toShape.squares ↪ Fin m)
    (c : Fin (join μ ν).toShape.circles ↪ Fin d) : PairLabeling τ (join μ ν) d m where
  leftSquare := e.square.toEmbedding.trans ((joinLeftEmbedding μ ν).square.trans s)
  rightSquare := s
  leftCircle := e.circle.toEmbedding.trans ((joinLeftEmbedding μ ν).circle.trans c)
  rightCircle := c
  glue := by
    change c ((joinLeftEmbedding μ ν).circle (e.circle τ.toShape.transpose.left)) =
      c (join μ ν).toShape.left
    rw [e.left]
    rfl

theorem backtrackFirstOfRight_backtracks {τ μ ν : FramedShape} {d m : ℕ}
    (e : Iso τ.toShape.transpose μ.toShape)
    (s : Fin (join μ ν).toShape.squares ↪ Fin m)
    (c : Fin (join μ ν).toShape.circles ↪ Fin d) :
    (backtrackFirstOfRight e s c).BacktracksFirst := ⟨e,fun _ => rfl,fun _ => rfl⟩

/-- A full backtrack is exactly one reversed isomorphism and one ordinary
injective labeling of the complete right graph. -/
noncomputable def backtrackFirstLabelingEquiv (τ μ ν : FramedShape) (d m : ℕ) :
    {L : PairLabeling τ (join μ ν) d m // L.BacktracksFirst} ≃
      (Iso τ.toShape.transpose μ.toShape) ×
        ((Fin (join μ ν).toShape.squares ↪ Fin m) ×
          (Fin (join μ ν).toShape.circles ↪ Fin d)) where
  toFun z := (Classical.choose z.property,(z.val.rightSquare,z.val.rightCircle))
  invFun z := ⟨backtrackFirstOfRight z.1 z.2.1 z.2.2,
    backtrackFirstOfRight_backtracks z.1 z.2.1 z.2.2⟩
  left_inv z := by
    apply Subtype.ext
    apply PairLabeling.ext
    · apply Function.Embedding.ext
      intro a
      exact ((Classical.choose_spec z.property).1 a).symm
    · rfl
    · apply Function.Embedding.ext
      intro b
      exact ((Classical.choose_spec z.property).2 b).symm
    · rfl
  right_inv z := by
    apply Prod.ext
    · exact PairLabeling.backtracksFirst_iso_unique
        (backtrackFirstOfRight z.1 z.2.1 z.2.2) _ z.1
        (Classical.choose_spec (backtrackFirstOfRight_backtracks z.1 z.2.1 z.2.2)).1
        (Classical.choose_spec (backtrackFirstOfRight_backtracks z.1 z.2.1 z.2.2)).2
        (fun _ => rfl) (fun _ => rfl)
    · rfl

/-- Consequently any function of the actual right labeling sums with exactly
the number of reversed graph isomorphisms, and no further label multiplicity. -/
theorem sum_backtracksFirst_right (τ μ ν : FramedShape) (d m : ℕ)
    (F : (Fin (join μ ν).toShape.squares ↪ Fin m) →
      (Fin (join μ ν).toShape.circles ↪ Fin d) → ℝ) :
    (∑ L : {L : PairLabeling τ (join μ ν) d m // L.BacktracksFirst},
      F L.val.rightSquare L.val.rightCircle) =
        (Fintype.card (Iso τ.toShape.transpose μ.toShape) : ℝ) * ∑ s, ∑ c, F s c := by
  calc
    _ = ∑ z : (Iso τ.toShape.transpose μ.toShape) ×
        ((Fin (join μ ν).toShape.squares ↪ Fin m) ×
          (Fin (join μ ν).toShape.circles ↪ Fin d)), F z.2.1 z.2.2 := by
      apply Fintype.sum_equiv (backtrackFirstLabelingEquiv τ μ ν d m)
      intro L
      rfl
    _ = _ := by simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul]

/-- The original full-backtrack sum retains the actual square of the first
right piece and the untouched tail, with its exact isomorphism multiplicity. -/
theorem sum_backtracksFirst_weight (τ μ ν : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    (∑ L : {L : PairLabeling τ (join μ ν) d m // L.BacktracksFirst}, L.val.weight v) =
      (Fintype.card (Iso τ.toShape.transpose μ.toShape) : ℝ) *
        ∑ s : Fin (join μ ν).toShape.squares ↪ Fin m,
        ∑ c : Fin (join μ ν).toShape.circles ↪ Fin d,
          (μ.toShape.labelingWeight v ((joinLeftEmbedding μ ν).square.trans s)
            ((joinLeftEmbedding μ ν).circle.trans c))^2 *
          ν.toShape.labelingWeight v ((joinRightEmbedding μ ν).square.trans s)
            ((joinRightEmbedding μ ν).circle.trans c) := by
  calc
    _ = ∑ L : {L : PairLabeling τ (join μ ν) d m // L.BacktracksFirst},
        (μ.toShape.labelingWeight v ((joinLeftEmbedding μ ν).square.trans L.val.rightSquare)
          ((joinLeftEmbedding μ ν).circle.trans L.val.rightCircle))^2 *
        ν.toShape.labelingWeight v ((joinRightEmbedding μ ν).square.trans L.val.rightSquare)
          ((joinRightEmbedding μ ν).circle.trans L.val.rightCircle) := by
      apply Finset.sum_congr rfl
      intro L _
      exact L.val.backtracksFirst_weight_eq_square_mul_tail L.property v
    _ = _ := sum_backtracksFirst_right τ μ ν d m (fun s c =>
      (μ.toShape.labelingWeight v ((joinLeftEmbedding μ ν).square.trans s)
        ((joinLeftEmbedding μ ν).circle.trans c))^2 *
      ν.toShape.labelingWeight v ((joinRightEmbedding μ ν).square.trans s)
        ((joinRightEmbedding μ ν).circle.trans c))

/-- The same exact count holds entrywise, with the recovered outer endpoint
at the tail's actual left boundary. It includes coincident matrix endpoints. -/
theorem sum_backtracksFirst_entryWeight (τ μ ν : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    (∑ L : {L : PairLabeling τ (join μ ν) d m // L.BacktracksFirst},
      L.val.entryWeight v i j) =
      (Fintype.card (Iso τ.toShape.transpose μ.toShape) : ℝ) *
        ∑ s : Fin (join μ ν).toShape.squares ↪ Fin m,
        ∑ c : Fin (join μ ν).toShape.circles ↪ Fin d,
          if c ((joinRightEmbedding μ ν).circle ν.toShape.left)=i ∧
              c ((joinRightEmbedding μ ν).circle ν.toShape.right)=j then
            (μ.toShape.labelingWeight v ((joinLeftEmbedding μ ν).square.trans s)
              ((joinLeftEmbedding μ ν).circle.trans c))^2 *
            ν.toShape.labelingWeight v ((joinRightEmbedding μ ν).square.trans s)
              ((joinRightEmbedding μ ν).circle.trans c) else 0 := by
  calc
    _ = ∑ L : {L : PairLabeling τ (join μ ν) d m // L.BacktracksFirst},
        if L.val.rightCircle ((joinRightEmbedding μ ν).circle ν.toShape.left)=i ∧
            L.val.rightCircle ((joinRightEmbedding μ ν).circle ν.toShape.right)=j then
          (μ.toShape.labelingWeight v ((joinLeftEmbedding μ ν).square.trans L.val.rightSquare)
            ((joinLeftEmbedding μ ν).circle.trans L.val.rightCircle))^2 *
          ν.toShape.labelingWeight v ((joinRightEmbedding μ ν).square.trans L.val.rightSquare)
            ((joinRightEmbedding μ ν).circle.trans L.val.rightCircle) else 0 := by
      apply Finset.sum_congr rfl
      intro L _
      unfold PairLabeling.entryWeight
      rw [L.val.backtracksFirst_outer_eq_tail_left L.property,
        L.val.backtracksFirst_weight_eq_square_mul_tail L.property]
      rfl
    _ = _ := sum_backtracksFirst_right τ μ ν d m (fun s c =>
      if c ((joinRightEmbedding μ ν).circle ν.toShape.left)=i ∧
          c ((joinRightEmbedding μ ν).circle ν.toShape.right)=j then
        (μ.toShape.labelingWeight v ((joinLeftEmbedding μ ν).square.trans s)
          ((joinLeftEmbedding μ ν).circle.trans c))^2 *
        ν.toShape.labelingWeight v ((joinRightEmbedding μ ν).square.trans s)
          ((joinRightEmbedding μ ν).circle.trans c) else 0)

end EllipsoidFitting.Graph.HorizontalJoin

end
