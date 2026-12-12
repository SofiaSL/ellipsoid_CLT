import graph.embedded_chain

/-!
# Explicit isomorphism transport through graph attachments

Child isomorphisms glue to explicit isomorphisms of horizontal joins, either
keeping the boundary order (`joinCongrIso`) or reversing it and exchanging the
two blocks (`joinReverseIso`). Under a fresh α square, boundary-preserving and
boundary-reversing child isomorphisms lift to isomorphisms of the wrapped graphs
(`wrapCongrIso`, `wrapReverseIso`); the reversing lift swaps the new root's two
outgoing ports.
-/

namespace EllipsoidFitting.Graph
namespace BipartiteShape

/-- Invert a boundary-reversing isomorphism while keeping its target in the
canonical (untransposed) type. -/
def Iso.reverseSymm {τ σ : BipartiteShape} (e : Iso τ.transpose σ) : Iso σ.transpose τ where
  square := e.square.symm
  circle := e.circle.symm
  left := by
    change e.circle.symm σ.right = τ.transpose.right
    rw [← e.right]
    exact e.circle.symm_apply_apply _
  right := by
    change e.circle.symm σ.left = τ.transpose.left
    rw [← e.left]
    exact e.circle.symm_apply_apply _
  edge a b := by
    change τ.transpose.index (e.square.symm a) (e.circle.symm b) = σ.index a b
    have h := e.edge (e.square.symm a) (e.circle.symm b)
    exact h.symm.trans (congrArg₂ σ.index (e.square.apply_symm_apply a)
      (e.circle.apply_symm_apply b))

def Embedding.precomposeEquivs {τ σ G : BipartiteShape} (f : Embedding σ G)
    (s : Fin τ.squares ≃ Fin σ.squares) (c : Fin τ.circles ≃ Fin σ.circles)
    (h : ∀ a b, σ.index (s a) (c b) = τ.index a b) : Embedding τ G where
  square := s.toEmbedding.trans f.square
  circle := c.toEmbedding.trans f.circle
  edge := by
    intro a b
    change G.index (f.square (s a)) (f.circle (c b)) = τ.index a b
    rw [f.edge, h]

theorem Embedding.precomposeEquivs_rowSurjective {τ σ G : BipartiteShape}
    (f : Embedding σ G) (hf : f.RowSurjective)
    (s : Fin τ.squares ≃ Fin σ.squares) (c : Fin τ.circles ≃ Fin σ.circles)
    (h : ∀ a b, σ.index (s a) (c b) = τ.index a b) :
    (f.precomposeEquivs s c h).RowSurjective := by
  intro a b hb
  obtain ⟨q, hq⟩ := hf (s a) b hb
  obtain ⟨r, rfl⟩ := c.surjective q
  exact ⟨r, hq⟩

/-- Once both embeddings retain whole square rows, a commuting circle
equivalence transports every entry of those rows. -/
theorem Embedding.index_eq_of_circle_transport {τ σ υ : BipartiteShape}
    (e : Embedding τ σ) (he : e.RowSurjective)
    (f : Embedding τ υ) (hf : f.RowSurjective)
    (q : Fin σ.circles ≃ Fin υ.circles)
    (hq : ∀ c, q (e.circle c) = f.circle c) (a : Fin τ.squares) (c : Fin σ.circles) :
    υ.index (f.square a) (q c) = σ.index (e.square a) c := by
  by_cases hs : σ.index (e.square a) c = 0
  · by_cases ht : υ.index (f.square a) (q c) = 0
    · rw [hs, ht]
    · obtain ⟨b, hb⟩ := hf a (q c) ht
      have hc : e.circle b = c := q.injective ((hq b).trans hb)
      rw [← hc, hq, f.edge, e.edge]
  · obtain ⟨b, rfl⟩ := he a c hs
    rw [hq, f.edge, e.edge]

end BipartiteShape
namespace FramedShape
open BipartiteShape

/-- Glue functions on square blocks. -/
def joinSquareMap {α : Type*} (τ σ : FramedShape)
    (l : Fin τ.toShape.squares → α) (r : Fin σ.toShape.squares → α)
    (a : Fin (join τ σ).toShape.squares) : α :=
  if h : (a : ℕ) < τ.squares then l ⟨a, h⟩
  else r ⟨(a : ℕ) - τ.squares, by
    have := a.isLt
    change (a : ℕ) < τ.squares + σ.squares at this
    change (a : ℕ) - τ.squares < σ.squares
    omega⟩

@[simp] theorem joinSquareMap_left {α : Type*} (τ σ : FramedShape)
    (l : Fin τ.toShape.squares → α) (r : Fin σ.toShape.squares → α)
    (a : Fin τ.toShape.squares) :
    joinSquareMap τ σ l r ((joinLeftEmbedding τ σ).square a) = l a := by
  simp only [joinSquareMap]
  split_ifs with h
  · rfl
  · have := a.isLt
    change ¬(a : ℕ) < τ.squares at h
    exact False.elim (h this)

@[simp] theorem joinSquareMap_right {α : Type*} (τ σ : FramedShape)
    (l : Fin τ.toShape.squares → α) (r : Fin σ.toShape.squares → α)
    (a : Fin σ.toShape.squares) :
    joinSquareMap τ σ l r ((joinRightEmbedding τ σ).square a) = r a := by
  unfold joinSquareMap
  split_ifs with h
  · change (a : ℕ) + τ.squares < τ.squares at h
    omega
  · apply congrArg r
    apply Fin.ext
    change (a : ℕ) + τ.squares - τ.squares = (a : ℕ)
    omega

/-- Glue circle functions that agree at the shared boundary. -/
def joinCircleMap {α : Type*} (τ σ : FramedShape)
    (l : Fin τ.toShape.circles → α) (r : Fin σ.toShape.circles → α)
    (c : Fin (join τ σ).toShape.circles) : α :=
  if (c : ℕ) = 0 then l τ.toShape.left
  else if (c : ℕ) = 1 then r σ.toShape.right
  else if (c : ℕ) = 2 then l τ.toShape.right
  else if h : (c : ℕ) < τ.interior + 3 then
    l ⟨(c : ℕ) - 1, by change _ < τ.interior + 2; omega⟩
  else r ⟨(c : ℕ) - (τ.interior + 1), by
    have := c.isLt
    change (c : ℕ) < τ.interior + σ.interior + 1 + 2 at this
    change _ < σ.interior + 2
    omega⟩

@[simp] theorem joinCircleMap_left {α : Type*} (τ σ : FramedShape)
    (l : Fin τ.toShape.circles → α) (r : Fin σ.toShape.circles → α)
    (c : Fin τ.toShape.circles) :
    joinCircleMap τ σ l r ((joinLeftEmbedding τ σ).circle c) = l c := by
  by_cases h0 : (c : ℕ) = 0
  · have hc : c = τ.toShape.left := Fin.ext h0
    subst c
    rfl
  by_cases h1 : (c : ℕ) = 1
  · have hc : c = τ.toShape.right := Fin.ext h1
    subst c
    rfl
  have hv : (((joinLeftEmbedding τ σ).circle c : Fin (join τ σ).toShape.circles) : ℕ) =
      (c : ℕ) + 1 := by
    change (if (c : ℕ) = 0 then 0 else if (c : ℕ) = 1 then 2 else (c : ℕ) + 1) = _
    simp [h0, h1]
  have hb : (c : ℕ) < τ.interior + 2 := c.isLt
  unfold joinCircleMap
  simp only [hv]
  split_ifs <;> first
    | (exfalso; omega)
    | (apply congrArg l; apply Fin.ext; change (c : ℕ) + 1 - 1 = (c : ℕ); omega)

@[simp] theorem joinCircleMap_right {α : Type*} (τ σ : FramedShape)
    (l : Fin τ.toShape.circles → α) (r : Fin σ.toShape.circles → α)
    (hglue : l τ.toShape.right = r σ.toShape.left) (c : Fin σ.toShape.circles) :
    joinCircleMap τ σ l r ((joinRightEmbedding τ σ).circle c) = r c := by
  by_cases h0 : (c : ℕ) = 0
  · have hc : c = σ.toShape.left := Fin.ext h0
    subst c
    exact hglue
  by_cases h1 : (c : ℕ) = 1
  · have hc : c = σ.toShape.right := Fin.ext h1
    subst c
    rfl
  have hv : (((joinRightEmbedding τ σ).circle c : Fin (join τ σ).toShape.circles) : ℕ) =
      (c : ℕ) + (τ.interior + 1) := by
    change (if (c : ℕ) = 0 then 2 else if (c : ℕ) = 1 then 1 else (c : ℕ) + (τ.interior + 1)) = _
    simp [h0, h1]
  have hb : (c : ℕ) < σ.interior + 2 := c.isLt
  unfold joinCircleMap
  simp only [hv]
  split_ifs <;> first
    | (exfalso; omega)
    | (apply congrArg r; apply Fin.ext; change (c : ℕ) + (τ.interior + 1) - (τ.interior + 1) = (c : ℕ); omega)

def joinReverseSquareFn {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape.transpose τ'.toShape) (f : Iso σ.toShape.transpose σ'.toShape) :
    Fin (join τ σ).toShape.squares → Fin (join σ' τ').toShape.squares :=
  joinSquareMap τ σ (fun a => (joinRightEmbedding σ' τ').square (e.square a))
    (fun a => (joinLeftEmbedding σ' τ').square (f.square a))

def joinReverseCircleFn {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape.transpose τ'.toShape) (f : Iso σ.toShape.transpose σ'.toShape) :
    Fin (join τ σ).toShape.circles → Fin (join σ' τ').toShape.circles :=
  joinCircleMap τ σ (fun c => (joinRightEmbedding σ' τ').circle (e.circle c))
    (fun c => (joinLeftEmbedding σ' τ').circle (f.circle c))

@[simp] theorem joinReverseSquare_left {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape.transpose τ'.toShape) (f : Iso σ.toShape.transpose σ'.toShape)
    (a : Fin τ.toShape.squares) :
    joinReverseSquareFn e f ((joinLeftEmbedding τ σ).square a) =
      (joinRightEmbedding σ' τ').square (e.square a) := joinSquareMap_left _ _ _ _ _

@[simp] theorem joinReverseSquare_right {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape.transpose τ'.toShape) (f : Iso σ.toShape.transpose σ'.toShape)
    (a : Fin σ.toShape.squares) :
    joinReverseSquareFn e f ((joinRightEmbedding τ σ).square a) =
      (joinLeftEmbedding σ' τ').square (f.square a) := joinSquareMap_right _ _ _ _ _

@[simp] theorem joinReverseCircle_left {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape.transpose τ'.toShape) (f : Iso σ.toShape.transpose σ'.toShape)
    (c : Fin τ.toShape.circles) :
    joinReverseCircleFn e f ((joinLeftEmbedding τ σ).circle c) =
      (joinRightEmbedding σ' τ').circle (e.circle c) := joinCircleMap_left _ _ _ _ _

@[simp] theorem joinReverseCircle_right {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape.transpose τ'.toShape) (f : Iso σ.toShape.transpose σ'.toShape)
    (c : Fin σ.toShape.circles) :
    joinReverseCircleFn e f ((joinRightEmbedding τ σ).circle c) =
      (joinLeftEmbedding σ' τ').circle (f.circle c) := by
  apply joinCircleMap_right
  change (joinRightEmbedding σ' τ').circle (e.circle τ.toShape.transpose.left) =
    (joinLeftEmbedding σ' τ').circle (f.circle σ.toShape.transpose.right)
  rw [e.left, f.right]
  rfl

def joinReverseSquareEquiv {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape.transpose τ'.toShape) (f : Iso σ.toShape.transpose σ'.toShape) :
    Fin (join τ σ).toShape.squares ≃ Fin (join σ' τ').toShape.squares where
  toFun := joinReverseSquareFn e f
  invFun := joinReverseSquareFn f.reverseSymm e.reverseSymm
  left_inv a := by
    rcases join_square_cover τ σ a with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [joinReverseSquare_left, joinReverseSquare_right]
      exact congrArg (joinLeftEmbedding τ σ).square (e.square.symm_apply_apply b)
    · rw [joinReverseSquare_right, joinReverseSquare_left]
      exact congrArg (joinRightEmbedding τ σ).square (f.square.symm_apply_apply b)
  right_inv a := by
    rcases join_square_cover σ' τ' a with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [joinReverseSquare_left, joinReverseSquare_right]
      exact congrArg (joinLeftEmbedding σ' τ').square (f.square.apply_symm_apply b)
    · rw [joinReverseSquare_right, joinReverseSquare_left]
      exact congrArg (joinRightEmbedding σ' τ').square (e.square.apply_symm_apply b)

def joinReverseCircleEquiv {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape.transpose τ'.toShape) (f : Iso σ.toShape.transpose σ'.toShape) :
    Fin (join τ σ).toShape.circles ≃ Fin (join σ' τ').toShape.circles where
  toFun := joinReverseCircleFn e f
  invFun := joinReverseCircleFn f.reverseSymm e.reverseSymm
  left_inv c := by
    rcases join_circle_cover τ σ c with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [joinReverseCircle_left, joinReverseCircle_right]
      exact congrArg (joinLeftEmbedding τ σ).circle (e.circle.symm_apply_apply b)
    · rw [joinReverseCircle_right, joinReverseCircle_left]
      exact congrArg (joinRightEmbedding τ σ).circle (f.circle.symm_apply_apply b)
  right_inv c := by
    rcases join_circle_cover σ' τ' c with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [joinReverseCircle_left, joinReverseCircle_right]
      exact congrArg (joinLeftEmbedding σ' τ').circle (f.circle.apply_symm_apply b)
    · rw [joinReverseCircle_right, joinReverseCircle_left]
      exact congrArg (joinRightEmbedding σ' τ').circle (e.circle.apply_symm_apply b)

/-- Reversing each child boundary order and exchanging the two blocks
reverses the boundary order of their entire horizontal join. -/
def joinReverseIso {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape.transpose τ'.toShape) (f : Iso σ.toShape.transpose σ'.toShape) :
    Iso (join τ σ).toShape.transpose (join σ' τ').toShape where
  square := joinReverseSquareEquiv e f
  circle := joinReverseCircleEquiv e f
  left := by
    change joinReverseCircleFn e f ((joinRightEmbedding τ σ).circle σ.toShape.right) = _
    rw [joinReverseCircle_right]
    change (joinLeftEmbedding σ' τ').circle (f.circle σ.toShape.transpose.left) = _
    rw [f.left]
    rfl
  right := by
    change joinReverseCircleFn e f ((joinLeftEmbedding τ σ).circle τ.toShape.left) = _
    rw [joinReverseCircle_left]
    change (joinRightEmbedding σ' τ').circle (e.circle τ.toShape.transpose.right) = _
    rw [e.right]
    rfl
  edge a c := by
    rcases join_square_cover τ σ a with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · change (join σ' τ').toShape.index
        (joinReverseSquareFn e f ((joinLeftEmbedding τ σ).square b))
        (joinReverseCircleEquiv e f c) = (join τ σ).toShape.index ((joinLeftEmbedding τ σ).square b) c
      rw [joinReverseSquare_left]
      let q : Embedding τ.toShape (join σ' τ').toShape :=
        (joinRightEmbedding σ' τ').precomposeEquivs e.square e.circle e.edge
      exact (joinLeftEmbedding τ σ).index_eq_of_circle_transport
        (joinLeftEmbedding_rowSurjective τ σ) q
        ((joinRightEmbedding σ' τ').precomposeEquivs_rowSurjective
          (joinRightEmbedding_rowSurjective σ' τ') e.square e.circle e.edge)
        (joinReverseCircleEquiv e f) (joinReverseCircle_left e f) b c
    · change (join σ' τ').toShape.index
        (joinReverseSquareFn e f ((joinRightEmbedding τ σ).square b))
        (joinReverseCircleEquiv e f c) = (join τ σ).toShape.index ((joinRightEmbedding τ σ).square b) c
      rw [joinReverseSquare_right]
      let q : Embedding σ.toShape (join σ' τ').toShape :=
        (joinLeftEmbedding σ' τ').precomposeEquivs f.square f.circle f.edge
      exact (joinRightEmbedding τ σ).index_eq_of_circle_transport
        (joinRightEmbedding_rowSurjective τ σ) q
        ((joinLeftEmbedding σ' τ').precomposeEquivs_rowSurjective
          (joinLeftEmbedding_rowSurjective σ' τ') f.square f.circle f.edge)
        (joinReverseCircleEquiv e f) (joinReverseCircle_right e f) b c

def joinCongrSquareFn {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape τ'.toShape) (f : Iso σ.toShape σ'.toShape) :
    Fin (join τ σ).toShape.squares → Fin (join τ' σ').toShape.squares :=
  joinSquareMap τ σ (fun a => (joinLeftEmbedding τ' σ').square (e.square a))
    (fun a => (joinRightEmbedding τ' σ').square (f.square a))

def joinCongrCircleFn {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape τ'.toShape) (f : Iso σ.toShape σ'.toShape) :
    Fin (join τ σ).toShape.circles → Fin (join τ' σ').toShape.circles :=
  joinCircleMap τ σ (fun c => (joinLeftEmbedding τ' σ').circle (e.circle c))
    (fun c => (joinRightEmbedding τ' σ').circle (f.circle c))

@[simp] theorem joinCongrSquare_left {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape τ'.toShape) (f : Iso σ.toShape σ'.toShape)
    (a : Fin τ.toShape.squares) :
    joinCongrSquareFn e f ((joinLeftEmbedding τ σ).square a) =
      (joinLeftEmbedding τ' σ').square (e.square a) := joinSquareMap_left _ _ _ _ _

@[simp] theorem joinCongrSquare_right {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape τ'.toShape) (f : Iso σ.toShape σ'.toShape)
    (a : Fin σ.toShape.squares) :
    joinCongrSquareFn e f ((joinRightEmbedding τ σ).square a) =
      (joinRightEmbedding τ' σ').square (f.square a) := joinSquareMap_right _ _ _ _ _

@[simp] theorem joinCongrCircle_left {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape τ'.toShape) (f : Iso σ.toShape σ'.toShape)
    (c : Fin τ.toShape.circles) :
    joinCongrCircleFn e f ((joinLeftEmbedding τ σ).circle c) =
      (joinLeftEmbedding τ' σ').circle (e.circle c) := joinCircleMap_left _ _ _ _ _

@[simp] theorem joinCongrCircle_right {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape τ'.toShape) (f : Iso σ.toShape σ'.toShape)
    (c : Fin σ.toShape.circles) :
    joinCongrCircleFn e f ((joinRightEmbedding τ σ).circle c) =
      (joinRightEmbedding τ' σ').circle (f.circle c) := by
  apply joinCircleMap_right
  rw [e.right, f.left]
  rfl

def joinCongrSquareEquiv {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape τ'.toShape) (f : Iso σ.toShape σ'.toShape) :
    Fin (join τ σ).toShape.squares ≃ Fin (join τ' σ').toShape.squares where
  toFun := joinCongrSquareFn e f
  invFun := joinCongrSquareFn e.symm f.symm
  left_inv a := by
    rcases join_square_cover τ σ a with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [joinCongrSquare_left, joinCongrSquare_left]
      exact congrArg (joinLeftEmbedding τ σ).square (e.square.symm_apply_apply b)
    · rw [joinCongrSquare_right, joinCongrSquare_right]
      exact congrArg (joinRightEmbedding τ σ).square (f.square.symm_apply_apply b)
  right_inv a := by
    rcases join_square_cover τ' σ' a with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [joinCongrSquare_left, joinCongrSquare_left]
      exact congrArg (joinLeftEmbedding τ' σ').square (e.square.apply_symm_apply b)
    · rw [joinCongrSquare_right, joinCongrSquare_right]
      exact congrArg (joinRightEmbedding τ' σ').square (f.square.apply_symm_apply b)

def joinCongrCircleEquiv {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape τ'.toShape) (f : Iso σ.toShape σ'.toShape) :
    Fin (join τ σ).toShape.circles ≃ Fin (join τ' σ').toShape.circles where
  toFun := joinCongrCircleFn e f
  invFun := joinCongrCircleFn e.symm f.symm
  left_inv c := by
    rcases join_circle_cover τ σ c with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [joinCongrCircle_left, joinCongrCircle_left]
      exact congrArg (joinLeftEmbedding τ σ).circle (e.circle.symm_apply_apply b)
    · rw [joinCongrCircle_right, joinCongrCircle_right]
      exact congrArg (joinRightEmbedding τ σ).circle (f.circle.symm_apply_apply b)
  right_inv c := by
    rcases join_circle_cover τ' σ' c with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [joinCongrCircle_left, joinCongrCircle_left]
      exact congrArg (joinLeftEmbedding τ' σ').circle (e.circle.apply_symm_apply b)
    · rw [joinCongrCircle_right, joinCongrCircle_right]
      exact congrArg (joinRightEmbedding τ' σ').circle (f.circle.apply_symm_apply b)

/-- Boundary-preserving child isomorphisms glue to an isomorphism of their
horizontal joins, with explicit restriction maps on both pieces. -/
def joinCongrIso {τ σ τ' σ' : FramedShape}
    (e : Iso τ.toShape τ'.toShape) (f : Iso σ.toShape σ'.toShape) :
    Iso (join τ σ).toShape (join τ' σ').toShape where
  square := joinCongrSquareEquiv e f
  circle := joinCongrCircleEquiv e f
  left := by
    change joinCongrCircleFn e f ((joinLeftEmbedding τ σ).circle τ.toShape.left) = _
    rw [joinCongrCircle_left, e.left]
    rfl
  right := by
    change joinCongrCircleFn e f ((joinRightEmbedding τ σ).circle σ.toShape.right) = _
    rw [joinCongrCircle_right, f.right]
    rfl
  edge a c := by
    rcases join_square_cover τ σ a with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · change (join τ' σ').toShape.index
        (joinCongrSquareFn e f ((joinLeftEmbedding τ σ).square b))
        (joinCongrCircleEquiv e f c) = (join τ σ).toShape.index ((joinLeftEmbedding τ σ).square b) c
      rw [joinCongrSquare_left]
      let q : Embedding τ.toShape (join τ' σ').toShape :=
        (joinLeftEmbedding τ' σ').precomposeEquivs e.square e.circle e.edge
      exact (joinLeftEmbedding τ σ).index_eq_of_circle_transport
        (joinLeftEmbedding_rowSurjective τ σ) q
        ((joinLeftEmbedding τ' σ').precomposeEquivs_rowSurjective
          (joinLeftEmbedding_rowSurjective τ' σ') e.square e.circle e.edge)
        (joinCongrCircleEquiv e f) (joinCongrCircle_left e f) b c
    · change (join τ' σ').toShape.index
        (joinCongrSquareFn e f ((joinRightEmbedding τ σ).square b))
        (joinCongrCircleEquiv e f c) = (join τ σ).toShape.index ((joinRightEmbedding τ σ).square b) c
      rw [joinCongrSquare_right]
      let q : Embedding σ.toShape (join τ' σ').toShape :=
        (joinRightEmbedding τ' σ').precomposeEquivs f.square f.circle f.edge
      exact (joinRightEmbedding τ σ).index_eq_of_circle_transport
        (joinRightEmbedding_rowSurjective τ σ) q
        ((joinRightEmbedding τ' σ').precomposeEquivs_rowSurjective
          (joinRightEmbedding_rowSurjective τ' σ') f.square f.circle f.edge)
        (joinCongrCircleEquiv e f) (joinCongrCircle_right e f) b c

/-! ### Isomorphisms under a fresh cactus square -/

/-- Extend a finite equivalence by one fixed initial point. -/
def liftFinEquiv {n m : ℕ} (e : Fin n ≃ Fin m) : Fin (n + 1) ≃ Fin (m + 1) where
  toFun := Fin.cases 0 (fun a => (e a).succ)
  invFun := Fin.cases 0 (fun a => (e.symm a).succ)
  left_inv a := by
    refine Fin.cases ?_ (fun b => ?_) a
    · rfl
    · simp
  right_inv a := by
    refine Fin.cases ?_ (fun b => ?_) a
    · rfl
    · simp

@[simp] theorem liftFinEquiv_wrapCircle {τ σ : FramedShape}
    (c : Fin τ.toShape.circles ≃ Fin σ.toShape.circles) (a : Fin τ.toShape.circles) :
    liftFinEquiv (liftFinEquiv c) (τ.wrapEmbedding.circle a) =
      σ.wrapEmbedding.circle (c a) := rfl

theorem circle_lt_two_iff (τ : FramedShape) (b : Fin τ.toShape.circles) :
    (b : ℕ) < 2 ↔ b = τ.toShape.left ∨ b = τ.toShape.right := by
  simp only [Fin.ext_iff]
  change (b : ℕ) < 2 ↔ (b : ℕ) = 0 ∨ (b : ℕ) = 1
  omega

/-- Boundary membership, rather than boundary order, is exactly what a new
wrapper needs in order to preserve its fresh square row. -/
def wrapIsoOfEquivs {τ σ : FramedShape}
    (s : Fin τ.toShape.squares ≃ Fin σ.toShape.squares)
    (c : Fin τ.toShape.circles ≃ Fin σ.toShape.circles)
    (he : ∀ a b, σ.toShape.index (s a) (c b) = τ.toShape.index a b)
    (hb : ∀ b, (c b : ℕ) < 2 ↔ (b : ℕ) < 2) :
    Iso τ.wrap.toShape σ.wrap.toShape where
  square := liftFinEquiv s
  circle := liftFinEquiv (liftFinEquiv c)
  left := rfl
  right := rfl
  edge a b := by
    refine Fin.cases ?_ (fun q => ?_) a
    · refine Fin.cases ?_ (fun r => ?_) b
      · rfl
      · refine Fin.cases ?_ (fun r => ?_) r
        · rfl
        · change (if (c r : ℕ) + 2 < 4 then 1 else 0) =
            (if (r : ℕ) + 2 < 4 then 1 else 0)
          have h := hb r
          have h' : (c r : ℕ) + 2 < 4 ↔ (r : ℕ) + 2 < 4 := by omega
          simp only [h']
    · change σ.wrap.toShape.index (σ.wrapEmbedding.square (s q))
        (liftFinEquiv (liftFinEquiv c) b) =
          τ.wrap.toShape.index (τ.wrapEmbedding.square q) b
      let f : Embedding τ.toShape σ.wrap.toShape :=
        σ.wrapEmbedding.precomposeEquivs s c he
      exact τ.wrapEmbedding.index_eq_of_circle_transport
        (wrapEmbedding_rowSurjective τ) f
        (σ.wrapEmbedding.precomposeEquivs_rowSurjective
          (wrapEmbedding_rowSurjective σ) s c he)
        (liftFinEquiv (liftFinEquiv c)) (liftFinEquiv_wrapCircle c) q b

/-- Lift a boundary-preserving isomorphism through a fresh square. -/
def wrapCongrIso {τ σ : FramedShape} (e : Iso τ.toShape σ.toShape) :
    Iso τ.wrap.toShape σ.wrap.toShape :=
  wrapIsoOfEquivs e.square e.circle e.edge (fun b => by
    rw [circle_lt_two_iff, circle_lt_two_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl (e.circle.injective (h.trans e.left.symm))
      · exact Or.inr (e.circle.injective (h.trans e.right.symm))
    · rintro (rfl | rfl)
      · exact Or.inl e.left
      · exact Or.inr e.right)

/-- A child isomorphism that reverses its two boundaries lifts to an ordinary
isomorphism of the wrapped graphs. The two outgoing ports of the new root swap. -/
def wrapReverseIso {τ σ : FramedShape} (e : Iso τ.toShape.transpose σ.toShape) :
    Iso τ.wrap.toShape σ.wrap.toShape :=
  wrapIsoOfEquivs e.square e.circle e.edge (fun b => by
    rw [circle_lt_two_iff, circle_lt_two_iff]
    constructor
    · rintro (h | h)
      · exact Or.inr (e.circle.injective (h.trans e.left.symm))
      · exact Or.inl (e.circle.injective (h.trans e.right.symm))
    · rintro (rfl | rfl)
      · exact Or.inr e.right
      · exact Or.inl e.left)

@[simp] theorem wrapCongrIso_circle_old {τ σ : FramedShape} (e : Iso τ.toShape σ.toShape)
    (a : Fin τ.toShape.circles) :
    (wrapCongrIso e).circle (τ.wrapEmbedding.circle a) =
      σ.wrapEmbedding.circle (e.circle a) := rfl
@[simp] theorem wrapReverseIso_circle_old {τ σ : FramedShape}
    (e : Iso τ.toShape.transpose σ.toShape) (a : Fin τ.toShape.circles) :
    (wrapReverseIso e).circle (τ.wrapEmbedding.circle a) =
      σ.wrapEmbedding.circle (e.circle a) := rfl

@[simp] theorem wrapReverseIso_root_first {τ σ : FramedShape}
    (e : Iso τ.toShape.transpose σ.toShape) :
    (wrapReverseIso e).circle (wrapRootOutgoingPair τ).first =
      (wrapRootOutgoingPair σ).second := by
  exact (wrapReverseIso_circle_old e τ.toShape.left).trans
    (congrArg σ.wrapEmbedding.circle e.right)

end FramedShape
end EllipsoidFitting.Graph
