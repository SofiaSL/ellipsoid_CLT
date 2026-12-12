import graph.horizontal.interval_labels

/-!
# Tuple chain boundary links

This module collects the following parts, each in its own section:

- `chain_embedding_naturality`: Concrete original chain embeddings commute with the first-factor split
- `tuple_chain_boundary_links`: Actual incoming, outgoing, and consecutive boundary labels of a chain
-/

/-! ## `chain_embedding_naturality` -/

section

/-!
# Concrete original chain embeddings commute with the first-factor split

The auxiliary equality isomorphism used in actualChainIso transports finite
vertices without changing their values.  Consequently the first and remaining
original embeddings are exactly the concrete join embeddings, including the
nontrivial boundary-circle renumbering.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.HorizontalChainGeometry

open BipartiteShape FramedShape

private def equalityIso {σ ρ : FramedShape} (h : σ=ρ) : Iso σ.toShape ρ.toShape := by
  rw [h]
  exact Iso.refl _

private theorem equalityIso_square_val {σ ρ : FramedShape} (h : σ=ρ)
    (a : Fin σ.toShape.squares) : ((equalityIso h).square a).val=a.val := by
  subst ρ
  rfl

private theorem equalityIso_circle_val {σ ρ : FramedShape} (h : σ=ρ)
    (a : Fin σ.toShape.circles) : ((equalityIso h).circle a).val=a.val := by
  subst ρ
  rfl

theorem actualChainIso_square_val (n : ℕ) (τ : Fin n → FramedShape)
    (a : Fin (tupleChain n τ).toShape.squares) :
    ((actualChainIso n τ).square a).val=a.val :=
  equalityIso_square_val (tupleChain_eq_chain n τ) a

theorem actualChainIso_circle_val (n : ℕ) (τ : Fin n → FramedShape)
    (a : Fin (tupleChain n τ).toShape.circles) :
    ((actualChainIso n τ).circle a).val=a.val :=
  equalityIso_circle_val (tupleChain_eq_chain n τ) a

theorem actualEmbedding_square_val (n : ℕ) (τ : Fin n → FramedShape) (i : Fin n)
    (a : Fin (τ i).toShape.squares) :
    ((actualEmbedding n τ i).square a).val=((pieceEmbedding n τ i).square a).val := by
  change ((actualChainIso n τ).square ((pieceEmbedding n τ i).square a)).val=_
  exact actualChainIso_square_val n τ _

theorem actualEmbedding_circle_val (n : ℕ) (τ : Fin n → FramedShape) (i : Fin n)
    (a : Fin (τ i).toShape.circles) :
    ((actualEmbedding n τ i).circle a).val=((pieceEmbedding n τ i).circle a).val := by
  change ((actualChainIso n τ).circle ((pieceEmbedding n τ i).circle a)).val=_
  exact actualChainIso_circle_val n τ _

theorem actualEmbedding_zero_square_val (n : ℕ) (τ : Fin (n+2) → FramedShape)
    (a : Fin (τ 0).toShape.squares) :
    ((actualEmbedding (n+2) τ 0).square a).val=
      ((joinLeftEmbedding (τ 0) (chain (List.ofFn (fun i => τ i.succ)))).square a).val := by
  rw [actualEmbedding_square_val,pieceEmbedding_zero]
  rfl

theorem actualEmbedding_zero_circle_val (n : ℕ) (τ : Fin (n+2) → FramedShape)
    (a : Fin (τ 0).toShape.circles) :
    ((actualEmbedding (n+2) τ 0).circle a).val=
      ((joinLeftEmbedding (τ 0) (chain (List.ofFn (fun i => τ i.succ)))).circle a).val := by
  rw [actualEmbedding_circle_val,pieceEmbedding_zero]
  rfl

theorem actualEmbedding_succ_square_val (n : ℕ) (τ : Fin (n+2) → FramedShape)
    (i : Fin (n+1)) (a : Fin (τ i.succ).toShape.squares) :
    ((actualEmbedding (n+2) τ i.succ).square a).val=
      ((joinRightEmbedding (τ 0) (chain (List.ofFn (fun j => τ j.succ)))).square
        ((actualEmbedding (n+1) (fun j => τ j.succ) i).square a)).val := by
  rw [actualEmbedding_square_val,pieceEmbedding_succ]
  change ((pieceEmbedding (n+1) (fun j => τ j.succ) i).square a).val+(τ 0).squares=
    ((actualEmbedding (n+1) (fun j => τ j.succ) i).square a).val+(τ 0).squares
  rw [actualEmbedding_square_val]

theorem actualEmbedding_succ_circle_val (n : ℕ) (τ : Fin (n+2) → FramedShape)
    (i : Fin (n+1)) (a : Fin (τ i.succ).toShape.circles) :
    ((actualEmbedding (n+2) τ i.succ).circle a).val=
      ((joinRightEmbedding (τ 0) (chain (List.ofFn (fun j => τ j.succ)))).circle
        ((actualEmbedding (n+1) (fun j => τ j.succ) i).circle a)).val := by
  rw [actualEmbedding_circle_val,pieceEmbedding_succ]
  change (if ((pieceEmbedding (n+1) (fun j => τ j.succ) i).circle a).val=0 then 2
      else if ((pieceEmbedding (n+1) (fun j => τ j.succ) i).circle a).val=1 then 1
      else ((pieceEmbedding (n+1) (fun j => τ j.succ) i).circle a).val+((τ 0).interior+1))=
    (if ((actualEmbedding (n+1) (fun j => τ j.succ) i).circle a).val=0 then 2
      else if ((actualEmbedding (n+1) (fun j => τ j.succ) i).circle a).val=1 then 1
      else ((actualEmbedding (n+1) (fun j => τ j.succ) i).circle a).val+((τ 0).interior+1))
  rw [actualEmbedding_circle_val]

theorem actualEmbedding_one_square_val (τ : Fin 1 → FramedShape)
    (a : Fin (τ 0).toShape.squares) :
    ((actualEmbedding 1 τ 0).square a).val=a.val := by
  rw [actualEmbedding_square_val]
  rfl

theorem actualEmbedding_one_circle_val (τ : Fin 1 → FramedShape)
    (a : Fin (τ 0).toShape.circles) :
    ((actualEmbedding 1 τ 0).circle a).val=a.val := by
  rw [actualEmbedding_circle_val]
  rfl

theorem chain_one_eq (μ : FramedShape) : chain (List.ofFn (fun _ : Fin 1 => μ))=μ := by
  simp [List.ofFn_succ,chain]

theorem chain_cons_eq (n : ℕ) (μ : FramedShape) (τ : Fin (n+1) → FramedShape) :
    chain (List.ofFn (Fin.cons μ τ))=join μ (chain (List.ofFn τ)) := by
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  have hn : List.ofFn τ≠[] := by
    intro he
    have hh := congrArg List.length he
    simp only [List.length_ofFn,List.length_nil] at hh
    omega
  cases he : List.ofFn τ with
  | nil => exact False.elim (hn he)
  | cons a as => rfl

end EllipsoidFitting.Graph.HorizontalChainGeometry

end

/-! ## `tuple_chain_boundary_links` -/

section

/-!
# Actual incoming, outgoing, and consecutive boundary labels of a chain

These are equalities of the concrete original-factor embeddings. Restricting
one injective chain labeling therefore gives the literal trace glues between
consecutive factors, with the chain's two original outer endpoints.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.HorizontalChainGeometry

open BipartiteShape FramedShape

theorem piece_consecutive_boundary (n : ℕ) :
    ∀ (τ : Fin (n+2) → FramedShape) (i : Fin (n+1)),
      (pieceEmbedding (n+2) τ i.castSucc).circle (τ i.castSucc).toShape.right=
        (pieceEmbedding (n+2) τ i.succ).circle (τ i.succ).toShape.left := by
  induction n with
  | zero =>
      intro τ i
      have hi : i=0 := Fin.ext (by have := i.isLt; omega)
      subst i
      change (joinLeftEmbedding (τ 0) (tupleChain 1 (fun i => τ i.succ))).circle (τ 0).toShape.right=
        (joinRightEmbedding (τ 0) (tupleChain 1 (fun i => τ i.succ))).circle
          ((pieceEmbedding 1 (fun i => τ i.succ) 0).circle (τ 1).toShape.left)
      exact (congrArg
        (joinRightEmbedding (τ 0) (tupleChain 1 (fun i => τ i.succ))).circle
        (piece_zero_left 0 (fun i => τ i.succ))).symm
  | succ n ih =>
      intro τ i
      refine Fin.cases ?_ (fun j => ?_) i
      · change (joinLeftEmbedding (τ 0) (tupleChain (n+2) (fun i => τ i.succ))).circle
            (τ 0).toShape.right=
          (joinRightEmbedding (τ 0) (tupleChain (n+2) (fun i => τ i.succ))).circle
            ((pieceEmbedding (n+2) (fun i => τ i.succ) 0).circle (τ 1).toShape.left)
        exact (congrArg
          (joinRightEmbedding (τ 0) (tupleChain (n+2) (fun i => τ i.succ))).circle
          (piece_zero_left (n+1) (fun i => τ i.succ))).symm
      · exact congrArg
          (joinRightEmbedding (τ 0) (tupleChain (n+2) (fun i => τ i.succ))).circle
          (ih (fun i => τ i.succ) j)

theorem piece_last_right (n : ℕ) :
    ∀ (τ : Fin (n+1) → FramedShape),
      (pieceEmbedding (n+1) τ (Fin.last n)).circle (τ (Fin.last n)).toShape.right=
        (tupleChain (n+1) τ).toShape.right := by
  induction n with
  | zero => intro τ; rfl
  | succ n ih =>
      intro τ
      change (joinRightEmbedding (τ 0) (tupleChain (n+1) (fun i => τ i.succ))).circle
          ((pieceEmbedding (n+1) (fun i => τ i.succ) (Fin.last n)).circle
            (τ (Fin.last n).succ).toShape.right)=_
      rw [ih]
      rfl

theorem actual_consecutive_boundary (n : ℕ) (τ : Fin (n+2) → FramedShape) (i : Fin (n+1)) :
    (actualEmbedding (n+2) τ i.castSucc).circle (τ i.castSucc).toShape.right=
      (actualEmbedding (n+2) τ i.succ).circle (τ i.succ).toShape.left :=
  congrArg (actualChainIso (n+2) τ).circle (piece_consecutive_boundary n τ i)

theorem actual_last_right (n : ℕ) (τ : Fin (n+1) → FramedShape) :
    (actualEmbedding (n+1) τ (Fin.last n)).circle (τ (Fin.last n)).toShape.right=
      (chain (List.ofFn τ)).toShape.right := by
  change (actualChainIso (n+1) τ).circle
    ((pieceEmbedding (n+1) τ (Fin.last n)).circle (τ (Fin.last n)).toShape.right)=_
  rw [piece_last_right,(actualChainIso (n+1) τ).right]

end EllipsoidFitting.Graph.HorizontalChainGeometry

namespace EllipsoidFitting.Graph.HorizontalJoin

open FramedShape HorizontalChainGeometry

theorem chainCircleLabels_consecutive (n : ℕ) (τ : Fin (n+2) → FramedShape) {d : ℕ}
    (c : Fin (chain (List.ofFn τ)).toShape.circles ↪ Fin d) (i : Fin (n+1)) :
    chainCircleLabels (n+2) τ c i.castSucc (τ i.castSucc).toShape.right=
      chainCircleLabels (n+2) τ c i.succ (τ i.succ).toShape.left :=
  congrArg c (actual_consecutive_boundary n τ i)

theorem chainCircleLabels_last (n : ℕ) (τ : Fin (n+1) → FramedShape) {d : ℕ}
    (c : Fin (chain (List.ofFn τ)).toShape.circles ↪ Fin d) :
    chainCircleLabels (n+1) τ c (Fin.last n) (τ (Fin.last n)).toShape.right=
      c (chain (List.ofFn τ)).toShape.right := congrArg c (actual_last_right n τ)

end EllipsoidFitting.Graph.HorizontalJoin

end
