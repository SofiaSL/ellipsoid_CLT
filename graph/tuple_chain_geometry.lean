import graph.horizontal.full_backtrack

/-!
# Concrete embeddings of every original factor in an injective chain

The intermediate recursive chain is definitionally a join at each positive
split. A boundary-preserving isomorphism identifies it with the existing
`FramedShape.chain (List.ofFn ...)`. All factor embeddings, coverage, sample
disjointness, and incoming-boundary uniqueness are derived from the concrete
join maps. No separation property is supplied as a hypothesis.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalChainGeometry

open BipartiteShape FramedShape

private def compose {τ σ υ : BipartiteShape} (e : Embedding τ σ) (f : Embedding σ υ) :
    Embedding τ υ where
  square := e.square.trans f.square
  circle := e.circle.trans f.circle
  edge a b := by
    change υ.index (f.square (e.square a)) (f.circle (e.circle b))=τ.index a b
    rw [f.edge,e.edge]

abbrev tupleChain : (n : ℕ) → (Fin n → FramedShape) → FramedShape
  | 0,_ => chain []
  | 1,τ => τ 0
  | n+2,τ => join (τ 0) (tupleChain (n+1) (fun i => τ i.succ))

theorem tupleChain_eq_chain (n : ℕ) (τ : Fin n → FramedShape) :
    tupleChain n τ=chain (List.ofFn τ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => rfl
      | succ n =>
          cases n with
          | zero => simp [tupleChain,List.ofFn_succ,chain]
          | succ n =>
              rw [tupleChain,ih (n+1) (by omega)]
              have hn : List.ofFn (fun i : Fin (n+1) => τ i.succ) ≠ [] := by
                intro he
                have hh := congrArg List.length he
                simp only [List.length_ofFn,List.length_nil] at hh
                omega
              conv_rhs => rw [List.ofFn_succ]
              cases hlist : List.ofFn (fun i : Fin (n+1) => τ i.succ) with
              | nil => exact False.elim (hn hlist)
              | cons x xs => rfl

def pieceEmbedding : (n : ℕ) → (τ : Fin n → FramedShape) → (i : Fin n) →
    Embedding (τ i).toShape (tupleChain n τ).toShape
  | 0,_,i => Fin.elim0 i
  | 1,τ,i => by
      have hi : i=0 := Subsingleton.elim _ _
      subst i
      exact (Iso.refl _).toEmbedding
  | n+2,τ,i =>
      Fin.cases
        (motive := fun i => Embedding (τ i).toShape (tupleChain (n+2) τ).toShape)
        (joinLeftEmbedding (τ 0) (tupleChain (n+1) (fun i => τ i.succ)))
        (fun j => compose (pieceEmbedding (n+1) (fun i => τ i.succ) j)
          (joinRightEmbedding (τ 0) (tupleChain (n+1) (fun i => τ i.succ)))) i

@[simp] theorem pieceEmbedding_zero (n : ℕ) (τ : Fin (n+2) → FramedShape) :
    pieceEmbedding (n+2) τ 0=
      joinLeftEmbedding (τ 0) (tupleChain (n+1) (fun i => τ i.succ)) := rfl

@[simp] theorem pieceEmbedding_succ (n : ℕ) (τ : Fin (n+2) → FramedShape) (i : Fin (n+1)) :
    pieceEmbedding (n+2) τ i.succ=
      compose (pieceEmbedding (n+1) (fun i => τ i.succ) i)
        (joinRightEmbedding (τ 0) (tupleChain (n+1) (fun i => τ i.succ))) := rfl

theorem piece_square_disjoint (n : ℕ) (τ : Fin n → FramedShape) :
    ∀ i j : Fin n, i≠j → ∀ a : Fin (τ i).toShape.squares,
      ∀ b : Fin (τ j).toShape.squares,
        (pieceEmbedding n τ i).square a ≠ (pieceEmbedding n τ j).square b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => intro i; exact Fin.elim0 i
      | succ n =>
          cases n with
          | zero =>
              intro i j hne
              exact False.elim (hne (Fin.ext (by have := i.isLt; have := j.isLt; omega)))
          | succ n =>
              intro i
              refine Fin.cases ?_ (fun i => ?_) i
              · intro j
                refine Fin.cases ?_ (fun j => ?_) j
                · intro hne; exact False.elim (hne rfl)
                · intro _ a b
                  exact HorizontalJoin.square_images_ne _ _ a
                    ((pieceEmbedding (n+1) (fun i => τ i.succ) j).square b)
              · intro j
                refine Fin.cases ?_ (fun j => ?_) j
                · intro _ a b
                  exact (HorizontalJoin.square_images_ne _ _ b
                    ((pieceEmbedding (n+1) (fun i => τ i.succ) i).square a)).symm
                · intro hne a b he
                  apply ih (n+1) (by omega) (fun i => τ i.succ) i j
                    (fun hij => hne (congrArg Fin.succ hij)) a b
                  exact (joinRightEmbedding (τ 0)
                    (tupleChain (n+1) (fun i => τ i.succ))).square.injective he

theorem piece_square_cover (n : ℕ) (τ : Fin n → FramedShape)
    (a : Fin (tupleChain n τ).toShape.squares) :
    ∃ i : Fin n, ∃ b : Fin (τ i).toShape.squares, (pieceEmbedding n τ i).square b=a := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => exact Fin.elim0 a
      | succ n =>
          cases n with
          | zero => exact ⟨0,a,rfl⟩
          | succ n =>
              rcases join_square_cover (τ 0) (tupleChain (n+1) (fun i => τ i.succ)) a with
                ⟨b,rfl⟩ | ⟨b,rfl⟩
              · exact ⟨0,b,rfl⟩
              · obtain ⟨i,c,hc⟩ := ih (n+1) (by omega) (fun i => τ i.succ) b
                exact ⟨i.succ,c,congrArg
                  (joinRightEmbedding (τ 0) (tupleChain (n+1) (fun i => τ i.succ))).square hc⟩

theorem piece_circle_cover (n : ℕ) (τ : Fin n → FramedShape) (hn : 0< n)
    (a : Fin (tupleChain n τ).toShape.circles) :
    ∃ i : Fin n, ∃ b : Fin (τ i).toShape.circles, (pieceEmbedding n τ i).circle b=a := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => omega
      | succ n =>
          cases n with
          | zero => exact ⟨0,a,rfl⟩
          | succ n =>
              rcases join_circle_cover (τ 0) (tupleChain (n+1) (fun i => τ i.succ)) a with
                ⟨b,rfl⟩ | ⟨b,rfl⟩
              · exact ⟨0,b,rfl⟩
              · obtain ⟨i,c,hc⟩ := ih (n+1) (by omega) (fun i => τ i.succ) (by omega) b
                exact ⟨i.succ,c,congrArg
                  (joinRightEmbedding (τ 0) (tupleChain (n+1) (fun i => τ i.succ))).circle hc⟩

/-- The incoming outer boundary occurs only in the first original factor,
and only at that factor's left boundary. -/
theorem piece_incoming_unique (n : ℕ) (τ : Fin n → FramedShape) (hn : 0< n) :
    ∀ i : Fin n, ∀ c : Fin (τ i).toShape.circles,
      (pieceEmbedding n τ i).circle c=(tupleChain n τ).toShape.left →
        i.val=0 ∧ c=(τ i).toShape.left := by
  cases n with
  | zero => omega
  | succ n =>
      cases n with
      | zero =>
          intro i c hc
          have hi : i=0 := Fin.ext (by have := i.isLt; omega)
          subst i
          exact ⟨rfl,hc⟩
      | succ n =>
          intro i
          refine Fin.cases ?_ (fun i => ?_) i
          · intro c hc
            have hl : (joinLeftEmbedding (τ 0)
                (tupleChain (n+1) (fun i => τ i.succ))).circle (τ 0).toShape.left=
                (tupleChain (n+2) τ).toShape.left := rfl
            exact ⟨rfl,(joinLeftEmbedding _ _).circle.injective (hc.trans hl.symm)⟩
          · intro c hc
            have hl : (joinLeftEmbedding (τ 0)
                (tupleChain (n+1) (fun i => τ i.succ))).circle (τ 0).toShape.left=
                (tupleChain (n+2) τ).toShape.left := rfl
            have he := (HorizontalJoin.circle_images_eq_iff (τ 0)
              (tupleChain (n+1) (fun i => τ i.succ)) (τ 0).toShape.left
              ((pieceEmbedding (n+1) (fun i => τ i.succ) i).circle c)).mp (hl.trans hc.symm)
            exact False.elim ((τ 0).boundary_distinct he.1)

theorem piece_zero_left (n : ℕ) (τ : Fin (n+1) → FramedShape) :
    (pieceEmbedding (n+1) τ 0).circle (τ 0).toShape.left=(tupleChain (n+1) τ).toShape.left := by
  cases n <;> rfl


/-- An actual whole-chain labeling has precisely the original product of
Hermite factors, restricted along the concrete piece embeddings. -/
theorem labelingWeight_tupleChain (n : ℕ) (τ : Fin n → FramedShape)
    {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (s : Fin (tupleChain n τ).toShape.squares ↪ Fin m)
    (c : Fin (tupleChain n τ).toShape.circles ↪ Fin d) :
    (tupleChain n τ).toShape.labelingWeight v s c=
      ∏ i, (τ i).toShape.labelingWeight v ((pieceEmbedding n τ i).square.trans s)
        ((pieceEmbedding n τ i).circle.trans c) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp [tupleChain,BipartiteShape.labelingWeight,chain,toShape]
      | succ n =>
          cases n with
          | zero => simp [tupleChain,pieceEmbedding,Iso.toEmbedding,Iso.refl]; rfl
          | succ n =>
              change (join (τ 0) (tupleChain (n+1) (fun i => τ i.succ))).toShape.labelingWeight v s c = _
              rw [HorizontalJoin.labelingWeight_join]
              rw [ih (n+1) (by omega) (fun i => τ i.succ)]
              conv_rhs => rw [Fin.prod_univ_succ]
              rfl

/-- The recursive target is identified with the repository's literal chain. -/
def actualChainIso (n : ℕ) (τ : Fin n → FramedShape) :
    Iso (tupleChain n τ).toShape (chain (List.ofFn τ)).toShape := by
  rw [tupleChain_eq_chain]
  exact Iso.refl _

def actualEmbedding (n : ℕ) (τ : Fin n → FramedShape) (i : Fin n) :
    Embedding (τ i).toShape (chain (List.ofFn τ)).toShape :=
  compose (pieceEmbedding n τ i) (actualChainIso n τ).toEmbedding

theorem actual_square_disjoint (n : ℕ) (τ : Fin n → FramedShape)
    (i j : Fin n) (hij : i≠j) (a : Fin (τ i).toShape.squares) (b : Fin (τ j).toShape.squares) :
    (actualEmbedding n τ i).square a≠(actualEmbedding n τ j).square b := by
  intro he
  exact piece_square_disjoint n τ i j hij a b ((actualChainIso n τ).square.injective he)

theorem actual_square_cover (n : ℕ) (τ : Fin n → FramedShape)
    (a : Fin (chain (List.ofFn τ)).toShape.squares) :
    ∃ i : Fin n, ∃ b : Fin (τ i).toShape.squares, (actualEmbedding n τ i).square b=a := by
  obtain ⟨i,b,hb⟩ := piece_square_cover n τ ((actualChainIso n τ).square.symm a)
  refine ⟨i,b,?_⟩
  change (actualChainIso n τ).square ((pieceEmbedding n τ i).square b)=a
  rw [hb,Equiv.apply_symm_apply]

theorem actual_circle_cover (n : ℕ) (τ : Fin n → FramedShape) (hn : 0< n)
    (a : Fin (chain (List.ofFn τ)).toShape.circles) :
    ∃ i : Fin n, ∃ b : Fin (τ i).toShape.circles, (actualEmbedding n τ i).circle b=a := by
  obtain ⟨i,b,hb⟩ := piece_circle_cover n τ hn ((actualChainIso n τ).circle.symm a)
  refine ⟨i,b,?_⟩
  change (actualChainIso n τ).circle ((pieceEmbedding n τ i).circle b)=a
  rw [hb,Equiv.apply_symm_apply]

theorem actual_incoming_unique (n : ℕ) (τ : Fin n → FramedShape) (hn : 0< n)
    (i : Fin n) (c : Fin (τ i).toShape.circles)
    (hc : (actualEmbedding n τ i).circle c=(chain (List.ofFn τ)).toShape.left) :
    i.val=0 ∧ c=(τ i).toShape.left := by
  have hh : (pieceEmbedding n τ i).circle c=(tupleChain n τ).toShape.left :=
    (actualChainIso n τ).circle.injective (hc.trans (actualChainIso n τ).left.symm)
  exact piece_incoming_unique n τ hn i c hh

theorem actual_zero_left (n : ℕ) (τ : Fin (n+1) → FramedShape) :
    (actualEmbedding (n+1) τ 0).circle (τ 0).toShape.left=(chain (List.ofFn τ)).toShape.left := by
  change (actualChainIso (n+1) τ).circle ((pieceEmbedding (n+1) τ 0).circle (τ 0).toShape.left)=_
  rw [piece_zero_left,(actualChainIso (n+1) τ).left]

theorem labelingWeight_actualChain (n : ℕ) (τ : Fin n → FramedShape)
    {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (s : Fin (chain (List.ofFn τ)).toShape.squares ↪ Fin m)
    (c : Fin (chain (List.ofFn τ)).toShape.circles ↪ Fin d) :
    (chain (List.ofFn τ)).toShape.labelingWeight v s c=
      ∏ i, (τ i).toShape.labelingWeight v ((actualEmbedding n τ i).square.trans s)
        ((actualEmbedding n τ i).circle.trans c) := by
  rw [← HorizontalJoin.labelingWeight_eq_of_labels (actualChainIso n τ) v
    ((actualChainIso n τ).square.toEmbedding.trans s)
    ((actualChainIso n τ).circle.toEmbedding.trans c) s c (fun _ => rfl) (fun _ => rfl)]
  rw [labelingWeight_tupleChain]
  rfl

end EllipsoidFitting.Graph.HorizontalChainGeometry
