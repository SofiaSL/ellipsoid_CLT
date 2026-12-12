import graph.iso_gluing

/-! # Explicit reassociation and reversal of proper horizontal chains -/

namespace EllipsoidFitting.Graph
namespace FramedShape

open BipartiteShape

/-- Natural-coordinate descriptions of the two concrete circle inclusions. -/
def joinLeftCircleValue (c : ℕ) : ℕ := if c = 0 then 0 else if c = 1 then 2 else c + 1

def joinRightCircleValue (i c : ℕ) : ℕ := if c = 0 then 2 else if c = 1 then 1 else c + (i + 1)

/-- Reassociation rotates only the first joining circle past the first
piece's interior circles; all other coordinates remain fixed. -/
def assocCircleValue (i c : ℕ) : ℕ :=
  if c < 2 then c else if c = 2 then i + 3 else if c < i + 4 then c - 1 else c

def assocCircleInverseValue (i c : ℕ) : ℕ :=
  if c < 2 then c else if c = i + 3 then 2 else if c < i + 3 then c + 1 else c

theorem assocCircle_leftInverse (i c : ℕ) :
    assocCircleInverseValue i (assocCircleValue i c) = c := by
  unfold assocCircleValue assocCircleInverseValue
  split_ifs <;> first | contradiction | omega

theorem assocCircle_rightInverse (i c : ℕ) :
    assocCircleValue i (assocCircleInverseValue i c) = c := by
  unfold assocCircleValue assocCircleInverseValue
  split_ifs <;> first | contradiction | omega

def assocCircleEquiv (τ σ υ : FramedShape) :
    Fin (join (join τ σ) υ).toShape.circles ≃ Fin (join τ (join σ υ)).toShape.circles where
  toFun c := ⟨assocCircleValue τ.interior c, by
    have hc : (c : ℕ) < (τ.interior + σ.interior + 1) + υ.interior + 1 + 2 := c.isLt
    change assocCircleValue τ.interior c < τ.interior + (σ.interior + υ.interior + 1) + 1 + 2
    unfold assocCircleValue
    split_ifs <;> omega⟩
  invFun c := ⟨assocCircleInverseValue τ.interior c, by
    have hc : (c : ℕ) < τ.interior + (σ.interior + υ.interior + 1) + 1 + 2 := c.isLt
    change assocCircleInverseValue τ.interior c < (τ.interior + σ.interior + 1) + υ.interior + 1 + 2
    unfold assocCircleInverseValue
    split_ifs <;> omega⟩
  left_inv c := Fin.ext (assocCircle_leftInverse τ.interior c)
  right_inv c := Fin.ext (assocCircle_rightInverse τ.interior c)

def assocSquareEquiv (τ σ υ : FramedShape) :
    Fin (join (join τ σ) υ).toShape.squares ≃ Fin (join τ (join σ υ)).toShape.squares :=
  finCongr (by change (τ.squares + σ.squares) + υ.squares = τ.squares + (σ.squares + υ.squares); omega)

@[simp] theorem assocCircle_left (τ σ υ : FramedShape) (c : Fin τ.toShape.circles) :
    assocCircleEquiv τ σ υ
      ((joinLeftEmbedding (join τ σ) υ).circle ((joinLeftEmbedding τ σ).circle c)) =
      (joinLeftEmbedding τ (join σ υ)).circle c := by
  apply Fin.ext
  have hc : (c : ℕ) < τ.interior + 2 := c.isLt
  change assocCircleValue τ.interior (joinLeftCircleValue (joinLeftCircleValue c)) = joinLeftCircleValue c
  unfold assocCircleValue joinLeftCircleValue
  split_ifs <;> first | contradiction | omega

@[simp] theorem assocCircle_middle (τ σ υ : FramedShape) (c : Fin σ.toShape.circles) :
    assocCircleEquiv τ σ υ
      ((joinLeftEmbedding (join τ σ) υ).circle ((joinRightEmbedding τ σ).circle c)) =
      (joinRightEmbedding τ (join σ υ)).circle ((joinLeftEmbedding σ υ).circle c) := by
  apply Fin.ext
  have hc : (c : ℕ) < σ.interior + 2 := c.isLt
  change assocCircleValue τ.interior (joinLeftCircleValue (joinRightCircleValue τ.interior c)) =
    joinRightCircleValue τ.interior (joinLeftCircleValue c)
  unfold assocCircleValue joinLeftCircleValue joinRightCircleValue
  split_ifs <;> first | contradiction | omega

@[simp] theorem assocCircle_right (τ σ υ : FramedShape) (c : Fin υ.toShape.circles) :
    assocCircleEquiv τ σ υ ((joinRightEmbedding (join τ σ) υ).circle c) =
      (joinRightEmbedding τ (join σ υ)).circle ((joinRightEmbedding σ υ).circle c) := by
  apply Fin.ext
  have hc : (c : ℕ) < υ.interior + 2 := c.isLt
  change assocCircleValue τ.interior (joinRightCircleValue (τ.interior + σ.interior + 1) c) =
    joinRightCircleValue τ.interior (joinRightCircleValue σ.interior c)
  unfold assocCircleValue joinRightCircleValue
  split_ifs <;> first | contradiction | omega

@[simp] theorem assocSquare_left (τ σ υ : FramedShape) (a : Fin τ.toShape.squares) :
    assocSquareEquiv τ σ υ
      ((joinLeftEmbedding (join τ σ) υ).square ((joinLeftEmbedding τ σ).square a)) =
      (joinLeftEmbedding τ (join σ υ)).square a := Fin.ext rfl

@[simp] theorem assocSquare_middle (τ σ υ : FramedShape) (a : Fin σ.toShape.squares) :
    assocSquareEquiv τ σ υ
      ((joinLeftEmbedding (join τ σ) υ).square ((joinRightEmbedding τ σ).square a)) =
      (joinRightEmbedding τ (join σ υ)).square ((joinLeftEmbedding σ υ).square a) := Fin.ext rfl

@[simp] theorem assocSquare_right (τ σ υ : FramedShape) (a : Fin υ.toShape.squares) :
    assocSquareEquiv τ σ υ ((joinRightEmbedding (join τ σ) υ).square a) =
      (joinRightEmbedding τ (join σ υ)).square ((joinRightEmbedding σ υ).square a) := by
  apply Fin.ext
  change (a : ℕ) + (τ.squares + σ.squares) = (a : ℕ) + σ.squares + τ.squares
  omega

/-- Explicit associativity of horizontal attachment. The graph coordinates
are changed, but each of the three included pieces is preserved exactly. -/
def joinAssocIso (τ σ υ : FramedShape)
    (hτ : τ.toShape.BoundaryConnected) (hσ : σ.toShape.BoundaryConnected)
    (hυ : υ.toShape.BoundaryConnected) :
    Iso (join (join τ σ) υ).toShape (join τ (join σ υ)).toShape where
  square := assocSquareEquiv τ σ υ
  circle := assocCircleEquiv τ σ υ
  left := Fin.ext rfl
  right := Fin.ext rfl
  edge s c := by
    let eτ := (joinLeftPiece τ σ hσ).trans (joinLeftPiece (join τ σ) υ hυ)
    let fτ := joinLeftPiece τ (join σ υ) (join_boundaryConnected hσ hυ)
    let eσ := (joinRightPiece τ σ hτ).trans (joinLeftPiece (join τ σ) υ hυ)
    let fσ := (joinLeftPiece σ υ hυ).trans (joinRightPiece τ (join σ υ) hτ)
    let eυ := joinRightPiece (join τ σ) υ (join_boundaryConnected hτ hσ)
    let fυ := (joinRightPiece σ υ hσ).trans (joinRightPiece τ (join σ υ) hτ)
    rcases join_square_cover (join τ σ) υ s with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rcases join_square_cover τ σ a with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · change (join τ (join σ υ)).toShape.index (assocSquareEquiv τ σ υ (eτ.square b))
          (assocCircleEquiv τ σ υ c) = (join (join τ σ) υ).toShape.index (eτ.square b) c
        have hs : assocSquareEquiv τ σ υ (eτ.square b) = fτ.square b := Fin.ext rfl
        rw [hs]
        exact eτ.toEmbedding.index_eq_of_circle_transport eτ.rowSurjective fτ.toEmbedding
          fτ.rowSurjective (assocCircleEquiv τ σ υ) (assocCircle_left τ σ υ) b c
      · change (join τ (join σ υ)).toShape.index (assocSquareEquiv τ σ υ (eσ.square b))
          (assocCircleEquiv τ σ υ c) = (join (join τ σ) υ).toShape.index (eσ.square b) c
        have hs : assocSquareEquiv τ σ υ (eσ.square b) = fσ.square b := Fin.ext rfl
        rw [hs]
        exact eσ.toEmbedding.index_eq_of_circle_transport eσ.rowSurjective fσ.toEmbedding
          fσ.rowSurjective (assocCircleEquiv τ σ υ) (assocCircle_middle τ σ υ) b c
    · change (join τ (join σ υ)).toShape.index (assocSquareEquiv τ σ υ (eυ.square a))
        (assocCircleEquiv τ σ υ c) = (join (join τ σ) υ).toShape.index (eυ.square a) c
      have hs : assocSquareEquiv τ σ υ (eυ.square a) = fυ.square a := by
        apply Fin.ext
        change (a : ℕ) + (τ.squares + σ.squares) = (a : ℕ) + σ.squares + τ.squares
        omega
      rw [hs]
      exact eυ.toEmbedding.index_eq_of_circle_transport eυ.rowSurjective fυ.toEmbedding
        fυ.rowSurjective (assocCircleEquiv τ σ υ) (assocCircle_right τ σ υ) a c

/-- Reassociation preserves the actual canonical first outgoing circle at
all squares, since it preserves each included piece and its ordering. -/
theorem joinAssocIso_outgoing_first (τ σ υ : FramedShape)
    (hτ : τ.toShape.BoundaryConnected) (hσ : σ.toShape.BoundaryConnected)
    (hυ : υ.toShape.BoundaryConnected)
    (p : OutgoingAssignment τ) (q : OutgoingAssignment σ) (r : OutgoingAssignment υ)
    (s : Fin (join (join τ σ) υ).toShape.squares) :
    (joinAssocIso τ σ υ hτ hσ hυ).circle
      (joinOutgoingAssignment (join τ σ) υ (joinOutgoingAssignment τ σ p q hτ hσ) r
        (join_boundaryConnected hτ hσ) hυ s).first =
      (joinOutgoingAssignment τ (join σ υ) p (joinOutgoingAssignment σ υ q r hσ hυ)
        hτ (join_boundaryConnected hσ hυ)
        ((joinAssocIso τ σ υ hτ hσ hυ).square s)).first := by
  dsimp only [joinAssocIso]
  rcases join_square_cover (join τ σ) υ s with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rcases join_square_cover τ σ a with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [assocSquare_left]
      simp only [joinOutgoingAssignment_left_first]
      exact assocCircle_left τ σ υ (p b).first
    · rw [assocSquare_middle]
      simp only [joinOutgoingAssignment_left_first, joinOutgoingAssignment_right_first]
      exact assocCircle_middle τ σ υ (q b).first
  · rw [assocSquare_right]
    simp only [joinOutgoingAssignment_right_first]
    exact assocCircle_right τ σ υ (r a).first

/-- Isomorphisms carrying the chosen first outgoing circle exactly. -/
structure FirstPortIso {τ σ : FramedShape}
    (p : OutgoingAssignment τ) (q : OutgoingAssignment σ) where
  iso : Iso τ.toShape σ.toShape
  first : ∀ a, iso.circle (p a).first = (q (iso.square a)).first

/-- Boundary-reversing isomorphisms that leave each internal outgoing
orientation unchanged. -/
structure ReverseFirstPortIso {τ σ : FramedShape}
    (p : OutgoingAssignment τ) (q : OutgoingAssignment σ) where
  iso : Iso τ.toShape.transpose σ.toShape
  first : ∀ a, iso.circle (p a).first = (q (iso.square a)).first

def FirstPortIso.refl {τ : FramedShape} (p : OutgoingAssignment τ) : FirstPortIso p p :=
  ⟨Iso.refl _, fun _ => rfl⟩

def FirstPortIso.trans {τ σ υ : FramedShape}
    {p : OutgoingAssignment τ} {q : OutgoingAssignment σ} {r : OutgoingAssignment υ}
    (e : FirstPortIso p q) (f : FirstPortIso q r) : FirstPortIso p r :=
  ⟨e.iso.trans f.iso, fun a => by
    change f.iso.circle (e.iso.circle (p a).first) = (r (f.iso.square (e.iso.square a))).first
    rw [e.first, f.first]⟩

def ReverseFirstPortIso.trans {τ σ υ : FramedShape}
    {p : OutgoingAssignment τ} {q : OutgoingAssignment σ} {r : OutgoingAssignment υ}
    (e : ReverseFirstPortIso p q) (f : FirstPortIso q r) : ReverseFirstPortIso p r :=
  ⟨e.iso.trans f.iso, fun a => by
    change f.iso.circle (e.iso.circle (p a).first) = (r (f.iso.square (e.iso.square a))).first
    rw [e.first, f.first]⟩

/-- Inverting a boundary reversal retains the same internal port equations. -/
def ReverseFirstPortIso.reverseSymm {τ σ : FramedShape}
    {p : OutgoingAssignment τ} {q : OutgoingAssignment σ}
    (e : ReverseFirstPortIso p q) : ReverseFirstPortIso q p where
  iso := e.iso.reverseSymm
  first a := by
    change e.iso.circle.symm (q a).first = (p (e.iso.square.symm a)).first
    apply e.iso.circle.injective
    rw [Equiv.apply_symm_apply]
    exact ((e.first (e.iso.square.symm a)).trans
      (congrArg (fun b => (q b).first) (e.iso.square.apply_symm_apply a))).symm

def assocFirstPortIso (τ σ υ : FramedShape)
    (hτ : τ.toShape.BoundaryConnected) (hσ : σ.toShape.BoundaryConnected)
    (hυ : υ.toShape.BoundaryConnected)
    (p : OutgoingAssignment τ) (q : OutgoingAssignment σ) (r : OutgoingAssignment υ) :
    FirstPortIso
      (joinOutgoingAssignment (join τ σ) υ (joinOutgoingAssignment τ σ p q hτ hσ) r
        (join_boundaryConnected hτ hσ) hυ)
      (joinOutgoingAssignment τ (join σ υ) p (joinOutgoingAssignment σ υ q r hσ hυ)
        hτ (join_boundaryConnected hσ hυ)) :=
  ⟨joinAssocIso τ σ υ hτ hσ hυ, joinAssocIso_outgoing_first τ σ υ hτ hσ hυ p q r⟩

/-- Boundary-preserving replacements of horizontal children preserve their
chosen outgoing circles under the concrete join inclusions. -/
def FirstPortIso.join {τ σ τ' σ' : FramedShape}
    {p : OutgoingAssignment τ} {q : OutgoingAssignment σ}
    {p' : OutgoingAssignment τ'} {q' : OutgoingAssignment σ'}
    (e : FirstPortIso p p') (f : FirstPortIso q q')
    (hτ : τ.toShape.BoundaryConnected) (hσ : σ.toShape.BoundaryConnected)
    (hτ' : τ'.toShape.BoundaryConnected) (hσ' : σ'.toShape.BoundaryConnected) :
    FirstPortIso (joinOutgoingAssignment τ σ p q hτ hσ)
      (joinOutgoingAssignment τ' σ' p' q' hτ' hσ') where
  iso := joinCongrIso e.iso f.iso
  first a := by
    rcases join_square_cover τ σ a with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · change joinCongrCircleFn e.iso f.iso
        (joinOutgoingAssignment τ σ p q hτ hσ ((joinLeftEmbedding τ σ).square b)).first =
        (joinOutgoingAssignment τ' σ' p' q' hτ' hσ'
          (joinCongrSquareFn e.iso f.iso ((joinLeftEmbedding τ σ).square b))).first
      rw [joinCongrSquare_left, joinOutgoingAssignment_left_first,
        joinOutgoingAssignment_left_first, joinCongrCircle_left, e.first]
    · change joinCongrCircleFn e.iso f.iso
        (joinOutgoingAssignment τ σ p q hτ hσ ((joinRightEmbedding τ σ).square b)).first =
        (joinOutgoingAssignment τ' σ' p' q' hτ' hσ'
          (joinCongrSquareFn e.iso f.iso ((joinRightEmbedding τ σ).square b))).first
      rw [joinCongrSquare_right, joinOutgoingAssignment_right_first,
        joinOutgoingAssignment_right_first, joinCongrCircle_right, f.first]

/-- Reverse the order of two boundary-reversed children, retaining the
internal orientation of each child. -/
def ReverseFirstPortIso.join {τ σ τ' σ' : FramedShape}
    {p : OutgoingAssignment τ} {q : OutgoingAssignment σ}
    {p' : OutgoingAssignment τ'} {q' : OutgoingAssignment σ'}
    (e : ReverseFirstPortIso p p') (f : ReverseFirstPortIso q q')
    (hτ : τ.toShape.BoundaryConnected) (hσ : σ.toShape.BoundaryConnected)
    (hτ' : τ'.toShape.BoundaryConnected) (hσ' : σ'.toShape.BoundaryConnected) :
    ReverseFirstPortIso (joinOutgoingAssignment τ σ p q hτ hσ)
      (joinOutgoingAssignment σ' τ' q' p' hσ' hτ') where
  iso := joinReverseIso e.iso f.iso
  first a := by
    rcases join_square_cover τ σ a with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · change joinReverseCircleFn e.iso f.iso
        (joinOutgoingAssignment τ σ p q hτ hσ ((joinLeftEmbedding τ σ).square b)).first =
        (joinOutgoingAssignment σ' τ' q' p' hσ' hτ'
          (joinReverseSquareFn e.iso f.iso ((joinLeftEmbedding τ σ).square b))).first
      rw [joinReverseSquare_left, joinOutgoingAssignment_left_first,
        joinOutgoingAssignment_right_first, joinReverseCircle_left, e.first]
    · change joinReverseCircleFn e.iso f.iso
        (joinOutgoingAssignment τ σ p q hτ hσ ((joinRightEmbedding τ σ).square b)).first =
        (joinOutgoingAssignment σ' τ' q' p' hσ' hτ'
          (joinReverseSquareFn e.iso f.iso ((joinRightEmbedding τ σ).square b))).first
      rw [joinReverseSquare_right, joinOutgoingAssignment_right_first,
        joinOutgoingAssignment_left_first, joinReverseCircle_right, f.first]

end FramedShape
namespace BipartiteShape

/-- Outgoing circles are internal to the graph, since either external boundary
is reachable from itself after any square is removed. -/
theorem OutgoingPair.first_ne_left {τ : BipartiteShape} {a : Fin τ.squares}
    (p : OutgoingPair τ a) : p.first ≠ τ.left := by
  intro h
  have hp := (p.outside_iff p.first).mpr (Or.inl rfl)
  apply hp.2
  rw [h]
  exact Or.inl .refl

theorem OutgoingPair.first_ne_right {τ : BipartiteShape} {a : Fin τ.squares}
    (p : OutgoingPair τ a) : p.first ≠ τ.right := by
  intro h
  have hp := (p.outside_iff p.first).mpr (Or.inl rfl)
  apply hp.2
  rw [h]
  exact Or.inr .refl

end BipartiteShape
namespace SquareTree
open BipartiteShape FramedShape

/-- The encoded graph has interchangeable external boundaries. -/
theorem encode_boundarySymmetric (t : SquareTree) : t.encode.BoundarySymmetric := by
  rw [← encode_compress]
  exact Cactus.encode_boundarySymmetric t.compress

/-- Swapping only the two boundary circles does not affect any outgoing port. -/
noncomputable def boundarySwapFirstPortIso (t : SquareTree) :
    ReverseFirstPortIso (outgoingAssignment t) (outgoingAssignment t) where
  iso := (t.encode.transposeIso (encode_boundarySymmetric t)).symm
  first a := by
    change (Equiv.swap t.encode.toShape.left t.encode.toShape.right).symm
      (outgoingAssignment t a).first = (outgoingAssignment t a).first
    rw [Equiv.symm_swap]
    exact Equiv.swap_apply_of_ne_of_ne (outgoingAssignment t a).first_ne_left
      (outgoingAssignment t a).first_ne_right

/-- The canonical assignment on an actual list of encoded children. -/
abbrev chainPorts (ts : List SquareTree) : OutgoingAssignment (chainFrame ts) :=
  chainOutgoingAssignment ts (fun t _ => outgoingAssignment t)

/-- Reassociate an appended list without altering any internal outgoing
orientation. Nonemptiness avoids the bookkeeping empty-chain graph. -/
noncomputable def chainAppendFirstPortIso (ts us : List SquareTree)
    (hts : ts ≠ []) (hus : us ≠ []) :
    FirstPortIso
      (joinOutgoingAssignment (chainFrame ts) (chainFrame us) (chainPorts ts) (chainPorts us)
        (chainFrame_boundaryConnected ts hts) (chainFrame_boundaryConnected us hus))
      (chainPorts (ts ++ us)) := by
  match ts with
  | [] => exact False.elim (hts rfl)
  | [t] =>
    cases us with
    | nil => exact False.elim (hus rfl)
    | cons u us => exact FirstPortIso.refl _
  | t :: u :: ts =>
    exact (assocFirstPortIso t.encode (chainFrame (u :: ts)) (chainFrame us)
      (encode_boundaryConnected t) (chainFrame_boundaryConnected (u :: ts) (by simp))
      (chainFrame_boundaryConnected us hus)
      (outgoingAssignment t) (chainPorts (u :: ts)) (chainPorts us)).trans
      ((FirstPortIso.refl (outgoingAssignment t)).join
        (chainAppendFirstPortIso (u :: ts) us (by simp) hus)
        (encode_boundaryConnected t)
        (join_boundaryConnected (chainFrame_boundaryConnected (u :: ts) (by simp))
          (chainFrame_boundaryConnected us hus))
        (encode_boundaryConnected t)
        (chainFrame_boundaryConnected ((u :: ts) ++ us) (by simp)))
termination_by ts.length

/-- Reflect a horizontal chain by reversing its children and swapping each
child's external boundaries. All child internal first ports are preserved. -/
noncomputable def chainReverseFirstPortIso (ts : List SquareTree) (hts : ts ≠ []) :
    ReverseFirstPortIso (chainPorts ts) (chainPorts ts.reverse) := by
  match ts with
  | [] => exact False.elim (hts rfl)
  | [t] => exact boundarySwapFirstPortIso t
  | t :: u :: ts =>
    have hr : (u :: ts).reverse ≠ [] := by simp
    let e := (boundarySwapFirstPortIso t).join
      (chainReverseFirstPortIso (u :: ts) (by simp))
      (encode_boundaryConnected t) (chainFrame_boundaryConnected (u :: ts) (by simp))
      (encode_boundaryConnected t) (chainFrame_boundaryConnected (u :: ts).reverse hr)
    let f := chainAppendFirstPortIso (u :: ts).reverse [t] hr (by simp)
    rw [List.reverse_cons]
    exact e.trans f
termination_by ts.length

end SquareTree
end EllipsoidFitting.Graph
