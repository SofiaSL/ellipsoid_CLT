import graph.horizontal.join

/-!
# Full backtrack

This module collects the following parts, each in its own section:

- `collision_label_deficit`: Actual label loss in a nonfresh horizontal product
- `full_backtrack`: Actual isolated full-backtrack products
-/

/-! ## `collision_label_deficit` -/

section

/-!
# Actual label loss in a nonfresh horizontal product

The counts are the literal ranges of the original two injective labels.
The prescribed glue costs one circle label. Every additional collision
removes at least one more weighted label, with sample labels carrying
weight two. No properness assertion about a merged collision is required;
no assertion about summing losses across different copies is made here.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open FramedShape

noncomputable def PairLabeling.sampleLabels {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) : Finset (Fin m) :=
  Finset.univ.image L.leftSquare ∪ Finset.univ.image L.rightSquare

noncomputable def PairLabeling.coordinateLabels {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) : Finset (Fin d) :=
  Finset.univ.image L.leftCircle ∪ Finset.univ.image L.rightCircle

private theorem sample_card_balance {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) :
    L.sampleLabels.card +
      (Finset.univ.image L.leftSquare ∩ Finset.univ.image L.rightSquare).card =
        τ.toShape.squares+σ.toShape.squares := by
  have hl : (Finset.univ.image L.leftSquare).card=τ.toShape.squares := by
    rw [Finset.card_image_of_injective _ L.leftSquare.injective,Finset.card_univ,Fintype.card_fin]
  have hr : (Finset.univ.image L.rightSquare).card=σ.toShape.squares := by
    rw [Finset.card_image_of_injective _ L.rightSquare.injective,Finset.card_univ,Fintype.card_fin]
  simpa only [PairLabeling.sampleLabels,hl,hr] using
    Finset.card_union_add_card_inter (Finset.univ.image L.leftSquare) (Finset.univ.image L.rightSquare)

private theorem coordinate_card_balance {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) :
    L.coordinateLabels.card +
      (Finset.univ.image L.leftCircle ∩ Finset.univ.image L.rightCircle).card =
        τ.toShape.circles+σ.toShape.circles := by
  have hl : (Finset.univ.image L.leftCircle).card=τ.toShape.circles := by
    rw [Finset.card_image_of_injective _ L.leftCircle.injective,Finset.card_univ,Fintype.card_fin]
  have hr : (Finset.univ.image L.rightCircle).card=σ.toShape.circles := by
    rw [Finset.card_image_of_injective _ L.rightCircle.injective,Finset.card_univ,Fintype.card_fin]
  simpa only [PairLabeling.coordinateLabels,hl,hr] using
    Finset.card_union_add_card_inter (Finset.univ.image L.leftCircle) (Finset.univ.image L.rightCircle)

private theorem glue_mem_intersection {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) :
    L.leftCircle τ.toShape.right ∈
      Finset.univ.image L.leftCircle ∩ Finset.univ.image L.rightCircle :=
  Finset.mem_inter.mpr
    ⟨Finset.mem_image.mpr ⟨τ.toShape.right,Finset.mem_univ _,rfl⟩,
      Finset.mem_image.mpr ⟨σ.toShape.left,Finset.mem_univ _,L.glue.symm⟩⟩

theorem PairLabeling.sampleLabels_card_le {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) : L.sampleLabels.card ≤ (join τ σ).toShape.squares := by
  have hh := sample_card_balance L
  change L.sampleLabels.card ≤ τ.toShape.squares+σ.toShape.squares
  omega

theorem PairLabeling.coordinateLabels_card_le {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) : L.coordinateLabels.card ≤ (join τ σ).toShape.circles := by
  have hh := coordinate_card_balance L
  have hp := Finset.card_pos.mpr ⟨_,glue_mem_intersection L⟩
  change L.coordinateLabels.card ≤ τ.interior+σ.interior+1+2
  change L.coordinateLabels.card + _ = (τ.interior+2)+(σ.interior+2) at hh
  omega

theorem PairLabeling.sample_repeat_label_loss {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) (a : Fin τ.toShape.squares) (b : Fin σ.toShape.squares)
    (he : L.leftSquare a=L.rightSquare b) :
    L.sampleLabels.card+1 ≤ τ.toShape.squares+σ.toShape.squares := by
  have hm : L.leftSquare a ∈ Finset.univ.image L.leftSquare ∩ Finset.univ.image L.rightSquare :=
    Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,
      Finset.mem_image.mpr ⟨b,Finset.mem_univ _,he.symm⟩⟩
  have hp := Finset.card_pos.mpr ⟨_,hm⟩
  have hh := sample_card_balance L
  omega

theorem PairLabeling.extra_coordinate_label_loss {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) (a : Fin τ.toShape.circles) (b : Fin σ.toShape.circles)
    (he : L.leftCircle a=L.rightCircle b)
    (hbad : a≠τ.toShape.right ∨ b≠σ.toShape.left) :
    L.coordinateLabels.card+2 ≤ τ.toShape.circles+σ.toShape.circles := by
  have hm : L.leftCircle a ∈ Finset.univ.image L.leftCircle ∩ Finset.univ.image L.rightCircle :=
    Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,
      Finset.mem_image.mpr ⟨b,Finset.mem_univ _,he.symm⟩⟩
  have hne : L.leftCircle τ.toShape.right ≠ L.leftCircle a := by
    intro h
    have ha : τ.toShape.right=a := L.leftCircle.injective h
    have hb : σ.toShape.left=b := L.rightCircle.injective ((L.glue.symm.trans h).trans he)
    exact hbad.elim (fun hn => hn ha.symm) (fun hn => hn hb.symm)
  have hp := Finset.Nontrivial.two_le_card
    (show (Finset.univ.image L.leftCircle ∩ Finset.univ.image L.rightCircle).Nontrivial from
      ⟨_,glue_mem_intersection L,_,hm,hne⟩)
  have hh := coordinate_card_balance L
  omega

/-- A nonfresh pair always loses an actual sample or coordinate label
relative to the precise fresh horizontal join. -/
theorem PairLabeling.nonfresh_label_loss {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) (h : ¬L.Fresh) :
    L.sampleLabels.card < (join τ σ).toShape.squares ∨
      L.coordinateLabels.card < (join τ σ).toShape.circles := by
  rcases (L.not_fresh_iff.mp h) with ⟨a,b,he⟩ | ⟨a,b,he,hbad⟩
  · left
    have hh := L.sample_repeat_label_loss a b he
    change L.sampleLabels.card < τ.toShape.squares+σ.toShape.squares
    omega
  · right
    have hh := L.extra_coordinate_label_loss a b he hbad
    change L.coordinateLabels.card < τ.interior+σ.interior+1+2
    change L.coordinateLabels.card+2 ≤ (τ.interior+2)+(σ.interior+2) at hh
    omega

/-- Literal weighted vertex-label loss, with square labels weighted by two
as required by the actual m≈d² calibration. -/
theorem PairLabeling.nonfresh_weighted_label_loss {τ σ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ σ d m) (h : ¬L.Fresh) :
    2*L.sampleLabels.card+L.coordinateLabels.card+1 ≤
      2*(join τ σ).toShape.squares+(join τ σ).toShape.circles := by
  have hs := L.sampleLabels_card_le
  have hc := L.coordinateLabels_card_le
  rcases L.nonfresh_label_loss h with hh | hh <;> omega

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `full_backtrack` -/

section

/-!
# Actual isolated full-backtrack products

A backtrack is witnessed by a boundary-reversing graph isomorphism and
literal agreement of both vertex-label maps. This is a property of the
original pair labels, not an additional counted orientation. Its complete
Hermite factor product is exactly a square, times the untouched tail when
present. No Gaussian constant extraction or small-error bound is assumed.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape

theorem labelingWeight_eq_of_labels {τ μ : BipartiteShape} (e : Iso τ μ) {d m : ℕ}
    (v : Fin m → Fin d → ℝ)
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin μ.squares ↪ Fin m) (c' : Fin μ.circles ↪ Fin d)
    (hs : ∀ a, s a=s' (e.square a)) (hc : ∀ b, c b=c' (e.circle b)) :
    τ.labelingWeight v s c = μ.labelingWeight v s' c' := by
  unfold BipartiteShape.labelingWeight
  apply Fintype.prod_equiv e.square
  intro a
  apply Fintype.prod_equiv e.circle
  intro b
  rw [e.edge,hs a,hc b]

/-- All source labels coincide with one reversed full target graph. The
isomorphism is an existential witness, not a separately counted code field. -/
def PairLabeling.Backtracks {τ μ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ μ d m) : Prop :=
  ∃ e : Iso τ.toShape.transpose μ.toShape,
    (∀ a, L.leftSquare a=L.rightSquare (e.square a)) ∧
      (∀ b, L.leftCircle b=L.rightCircle (e.circle b))

theorem PairLabeling.backtracks_outer_eq {τ μ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ μ d m) (h : L.Backtracks) :
    L.leftCircle τ.toShape.left = L.rightCircle μ.toShape.right := by
  obtain ⟨e,hs,hc⟩ := h
  have hh := hc τ.toShape.left
  change L.leftCircle τ.toShape.left = L.rightCircle (e.circle τ.toShape.transpose.right) at hh
  rw [e.right] at hh
  exact hh

theorem PairLabeling.backtracks_not_fresh {τ μ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ μ d m) (hτ : 0<τ.squares) (h : L.Backtracks) : ¬L.Fresh := by
  obtain ⟨e,hs,hc⟩ := h
  intro hf
  let a : Fin τ.toShape.squares := ⟨0,hτ⟩
  exact hf.1 a (e.square a) (hs a)

/-- The original factor product of an isolated full backtrack is the exact
square of the target's actual injective-label Hermite product. -/
theorem PairLabeling.backtracks_weight_eq_square {τ μ : FramedShape} {d m : ℕ}
    (L : PairLabeling τ μ d m) (h : L.Backtracks) (v : Fin m → Fin d → ℝ) :
    L.weight v = (μ.toShape.labelingWeight v L.rightSquare L.rightCircle)^2 := by
  obtain ⟨e,hs,hc⟩ := h
  have hh := labelingWeight_eq_of_labels e v L.leftSquare L.leftCircle
    L.rightSquare L.rightCircle hs hc
  change τ.toShape.labelingWeight v L.leftSquare L.leftCircle =
    μ.toShape.labelingWeight v L.rightSquare L.rightCircle at hh
  unfold PairLabeling.weight
  rw [hh,pow_two]

/-- A full backtrack against the first actual piece of a longer joined
chain. No condition is imposed on the tail's graph type. -/
def PairLabeling.BacktracksFirst {τ μ ν : FramedShape} {d m : ℕ}
    (L : PairLabeling τ (join μ ν) d m) : Prop :=
  ∃ e : Iso τ.toShape.transpose μ.toShape,
    (∀ a, L.leftSquare a=L.rightSquare ((joinLeftEmbedding μ ν).square (e.square a))) ∧
      (∀ b, L.leftCircle b=L.rightCircle ((joinLeftEmbedding μ ν).circle (e.circle b)))

theorem PairLabeling.backtracksFirst_outer_eq_tail_left {τ μ ν : FramedShape} {d m : ℕ}
    (L : PairLabeling τ (join μ ν) d m) (h : L.BacktracksFirst) :
    L.leftCircle τ.toShape.left =
      L.rightCircle ((joinRightEmbedding μ ν).circle ν.toShape.left) := by
  obtain ⟨e,hs,hc⟩ := h
  have hh := hc τ.toShape.left
  change L.leftCircle τ.toShape.left =
    L.rightCircle ((joinLeftEmbedding μ ν).circle (e.circle τ.toShape.transpose.right)) at hh
  rw [e.right] at hh
  exact hh

theorem PairLabeling.backtracksFirst_not_fresh {τ μ ν : FramedShape} {d m : ℕ}
    (L : PairLabeling τ (join μ ν) d m) (hτ : 0<τ.squares)
    (h : L.BacktracksFirst) : ¬L.Fresh := by
  obtain ⟨e,hs,hc⟩ := h
  intro hf
  let a : Fin τ.toShape.squares := ⟨0,hτ⟩
  exact hf.1 a ((joinLeftEmbedding μ ν).square (e.square a)) (hs a)

/-- Full-backtrack extraction leaves precisely the original target-piece
Hermite square multiplied by the untouched original tail weight. -/
theorem PairLabeling.backtracksFirst_weight_eq_square_mul_tail
    {τ μ ν : FramedShape} {d m : ℕ}
    (L : PairLabeling τ (join μ ν) d m) (h : L.BacktracksFirst)
    (v : Fin m → Fin d → ℝ) :
    L.weight v =
      (μ.toShape.labelingWeight v ((joinLeftEmbedding μ ν).square.trans L.rightSquare)
        ((joinLeftEmbedding μ ν).circle.trans L.rightCircle))^2 *
      ν.toShape.labelingWeight v ((joinRightEmbedding μ ν).square.trans L.rightSquare)
        ((joinRightEmbedding μ ν).circle.trans L.rightCircle) := by
  obtain ⟨e,hs,hc⟩ := h
  have hh := labelingWeight_eq_of_labels e v L.leftSquare L.leftCircle
    ((joinLeftEmbedding μ ν).square.trans L.rightSquare)
    ((joinLeftEmbedding μ ν).circle.trans L.rightCircle) hs hc
  change τ.toShape.labelingWeight v L.leftSquare L.leftCircle =
    μ.toShape.labelingWeight v ((joinLeftEmbedding μ ν).square.trans L.rightSquare)
      ((joinLeftEmbedding μ ν).circle.trans L.rightCircle) at hh
  unfold PairLabeling.weight
  rw [labelingWeight_join,hh]
  ring

end EllipsoidFitting.Graph.HorizontalJoin

end
