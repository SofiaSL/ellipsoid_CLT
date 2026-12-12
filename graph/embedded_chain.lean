import graph.routes
import graph.outgoing

/-!
# Subtree embeddings and the concrete child polygon walk

A `PieceEmbedding` keeps the square incidences and intrinsic exterior sides of
an attached piece. The child embeddings of a nonleaf node follow the
deterministic polygon walk from its first outgoing circle
(`nodePieces_polygonWalk`), so they are determined by the root and that circle
(`nodePieces_signatures_unique`), and the list of child embeddings determines
the whole chain embedding (`chainPieces_injective`). Every child inherits the
parent's canonical first outgoing port at each of its squares
(`nodePieces_outgoing_first`).
-/

namespace EllipsoidFitting.Graph
namespace BipartiteShape

/-- An attached piece keeps all of its square incidences and its intrinsic
exterior sides. New graph structure is attached only through its boundaries. -/
structure PieceEmbedding (τ σ : BipartiteShape) extends Embedding τ σ where
  rowSurjective : toEmbedding.RowSurjective
  exterior_iff : ∀ a x,
    σ.ExteriorVertex (toEmbedding.square a) (toEmbedding.vertexEmbedding x) ↔ τ.ExteriorVertex a x

namespace PieceEmbedding

def ofIso {τ σ : BipartiteShape} (e : Iso τ σ) : PieceEmbedding τ σ where
  toEmbedding := e.toEmbedding
  rowSurjective := by intro a c _; exact e.circle.surjective c
  exterior_iff := by
    intro a x
    unfold ExteriorVertex
    rw [← e.left, ← e.right]
    exact or_congr (e.reachAvoid_iff (.inl a) (.inr τ.left) x)
      (e.reachAvoid_iff (.inl a) (.inr τ.right) x)

def trans {τ σ υ : BipartiteShape} (e : PieceEmbedding τ σ) (f : PieceEmbedding σ υ) :
    PieceEmbedding τ υ where
  square := e.square.trans f.square
  circle := e.circle.trans f.circle
  edge := by
    intro a c
    change υ.index (f.square (e.square a)) (f.circle (e.circle c)) = τ.index a c
    rw [f.edge, e.edge]
  rowSurjective := by
    intro a c hc
    change υ.index (f.square (e.square a)) c ≠ 0 at hc
    obtain ⟨b, rfl⟩ := f.rowSurjective (e.square a) c hc
    have hb : σ.index (e.square a) b ≠ 0 := by simpa only [f.edge] using hc
    obtain ⟨d, rfl⟩ := e.rowSurjective a b hb
    exact ⟨d, rfl⟩
  exterior_iff := by
    intro a x
    cases x with
    | inl b => exact (f.exterior_iff (e.square a) (.inl (e.square b))).trans (e.exterior_iff a (.inl b))
    | inr c => exact (f.exterior_iff (e.square a) (.inr (e.circle c))).trans (e.exterior_iff a (.inr c))

theorem parentPartners_map {τ σ : BipartiteShape} (e : PieceEmbedding τ σ)
    {a : Fin τ.squares} {l r : Fin τ.circles} (h : τ.ParentPartners a l r) :
    σ.ParentPartners (e.square a) (e.circle l) (e.circle r) := by
  refine ⟨e.circle.injective.ne h.1, ?_, ?_, ?_, ?_⟩
  · rw [e.edge]; exact h.2.1
  · rw [e.edge]; exact h.2.2.1
  · exact (e.exterior_iff a (.inr l)).mpr h.2.2.2.1
  · exact (e.exterior_iff a (.inr r)).mpr h.2.2.2.2

end PieceEmbedding
end BipartiteShape
namespace FramedShape

def wrapPiece (τ : FramedShape) : BipartiteShape.PieceEmbedding τ.toShape τ.wrap.toShape where
  toEmbedding := τ.wrapEmbedding
  rowSurjective := wrapEmbedding_rowSurjective τ
  exterior_iff := wrap_exteriorVertex_iff τ

def joinLeftPiece (τ σ : FramedShape) (hσ : σ.toShape.BoundaryConnected) :
    BipartiteShape.PieceEmbedding τ.toShape (join τ σ).toShape where
  toEmbedding := joinLeftEmbedding τ σ
  rowSurjective := joinLeftEmbedding_rowSurjective τ σ
  exterior_iff := joinLeft_exteriorVertex_iff τ σ hσ

def joinRightPiece (τ σ : FramedShape) (hτ : τ.toShape.BoundaryConnected) :
    BipartiteShape.PieceEmbedding σ.toShape (join τ σ).toShape where
  toEmbedding := joinRightEmbedding τ σ
  rowSurjective := joinRightEmbedding_rowSurjective τ σ
  exterior_iff := joinRight_exteriorVertex_iff τ σ hτ

end FramedShape
namespace SquareTree

open BipartiteShape

theorem encode_rootedBoundary (t : SquareTree) : t.encode.RootedBoundary := by
  rw [← encode_compress]
  exact Cactus.encode_rootedBoundary _

def root (t : SquareTree) : Fin t.encode.toShape.squares :=
  ⟨0, by change 0 < t.encode.squares; rw [encode_squares]; exact t.size_pos⟩

theorem root_parentPartners (t : SquareTree) :
    t.encode.toShape.ParentPartners t.root t.encode.toShape.left t.encode.toShape.right := by
  refine ⟨t.encode.boundary_distinct, ?_, ?_, Or.inl .refl, Or.inr .refl⟩
  · exact (encode_rootedBoundary t 0).1
  · exact (encode_rootedBoundary t 0).2

/-- A square tree together with its actual attached graph embedding. -/
def EmbeddedPiece (G : BipartiteShape) := Σ t : SquareTree, PieceEmbedding t.encode.toShape G

/-- The child pieces of a horizontal chain, with their concrete embeddings in
an ambient graph. The list retains the original left-to-right child order. -/
def chainPieces {G : BipartiteShape} (ts : List SquareTree) (hne : ts ≠ [])
    (e : PieceEmbedding (chainFrame ts).toShape G) : List (EmbeddedPiece G) :=
  match ts with
  | [] => False.elim (hne rfl)
  | [t] => [⟨t, e⟩]
  | t :: u :: ts =>
    let τ := t.encode
    let σ := chainFrame (u :: ts)
    let eL := (FramedShape.joinLeftPiece τ σ (chainFrame_boundaryConnected _ (by simp))).trans e
    let eR := (FramedShape.joinRightPiece τ σ (encode_boundaryConnected t)).trans e
    ⟨t, eL⟩ :: chainPieces (u :: ts) (by simp) eR
termination_by structural ts

/-- Root and exit-circle coordinates recorded by the child polygon walk. -/
def pieceRoute {G : BipartiteShape} (p : EmbeddedPiece G) : Fin G.squares × Fin G.circles :=
  (p.2.square p.1.root, p.2.circle p.1.encode.toShape.right)

/-- Root plus ordered entry/exit boundary circles of an attached child. -/
def pieceSignature {G : BipartiteShape} (p : EmbeddedPiece G) :
    Fin G.squares × Fin G.circles × Fin G.circles :=
  (p.2.square p.1.root, p.2.circle p.1.encode.toShape.left, p.2.circle p.1.encode.toShape.right)

theorem chainPieces_boundaryLinks {G : BipartiteShape} (ts : List SquareTree) (hne : ts ≠ [])
    (e : PieceEmbedding (chainFrame ts).toShape G) :
    BoundaryLinks (e.circle (chainFrame ts).toShape.left)
      ((chainPieces ts hne e).map pieceSignature) := by
  match ts with
  | [] => contradiction
  | [t] => exact ⟨rfl, trivial⟩
  | t :: u :: ts =>
    change _ = _ ∧ BoundaryLinks _ ((chainPieces (u :: ts) _ _).map pieceSignature)
    refine ⟨rfl, ?_⟩
    exact chainPieces_boundaryLinks (u :: ts) (by simp)
      ((FramedShape.joinRightPiece t.encode (chainFrame (u :: ts)) (encode_boundaryConnected t)).trans e)
termination_by ts.length

@[simp] theorem map_pieceSignature_route {G : BipartiteShape} (ps : List (EmbeddedPiece G)) :
    (ps.map pieceSignature).map (fun p => (p.1, p.2.2)) = ps.map pieceRoute := by
  simp only [List.map_map]
  rfl

theorem chainPieces_sources {G : BipartiteShape} (ts : List SquareTree) (hne : ts ≠ [])
    (e : PieceEmbedding (chainFrame ts).toShape G) :
    (chainPieces ts hne e).map Sigma.fst = ts := by
  match ts with
  | [] => contradiction
  | [t] => rfl
  | t :: u :: ts =>
    change t :: (chainPieces (u :: ts) _ _).map Sigma.fst = t :: u :: ts
    rw [chainPieces_sources]
termination_by ts.length

/-- Actual child embeddings follow the deterministic polygon route in the
ambient graph. Root and previous are outside this chain's square image. -/
theorem chainPieces_polygonWalk {G : BipartiteShape} (ts : List SquareTree) (hne : ts ≠ [])
    (e : PieceEmbedding (chainFrame ts).toShape G) (r previous : Fin G.squares)
    (hr : ∀ a, e.square a ≠ r) (hp : ∀ a, e.square a ≠ previous)
    (hend : G.index r (e.circle (chainFrame ts).toShape.right) = 1) :
    G.PolygonWalk r previous (e.circle (chainFrame ts).toShape.left)
      ((chainPieces ts hne e).map pieceRoute) := by
  match ts with
  | [] => contradiction
  | [t] =>
    change e.square t.root ≠ r ∧ e.square t.root ≠ previous ∧
      G.ParentPartners (e.square t.root) (e.circle t.encode.toShape.left) (e.circle t.encode.toShape.right) ∧
      G.index r (e.circle t.encode.toShape.right) = 1 ∧ r ≠ e.square t.root
    exact ⟨hr _, hp _, e.parentPartners_map (root_parentPartners t), hend, (hr _).symm⟩
  | t :: u :: ts =>
    let τ := t.encode
    let σ := chainFrame (u :: ts)
    let fL := FramedShape.joinLeftPiece τ σ (chainFrame_boundaryConnected _ (by simp))
    let fR := FramedShape.joinRightPiece τ σ (encode_boundaryConnected t)
    let eL := fL.trans e
    let eR := fR.trans e
    have hrr (a : Fin σ.toShape.squares) : eR.square a ≠ r := hr (fR.square a)
    have hpr (a : Fin σ.toShape.squares) : eR.square a ≠ eL.square t.root := by
      intro h
      have hi := e.square.injective h
      have hv := congrArg Fin.val hi
      change (a : ℕ) + τ.squares = 0 at hv
      have ht : 0 < τ.squares := by change 0 < t.encode.squares; rw [encode_squares]; exact t.size_pos
      omega
    have htail := chainPieces_polygonWalk (u :: ts) (by simp) eR r (eL.square t.root) hrr hpr hend
    change eL.square t.root ≠ r ∧ eL.square t.root ≠ previous ∧
      G.ParentPartners (eL.square t.root) (eL.circle τ.toShape.left) (eL.circle τ.toShape.right) ∧
      G.PolygonWalk r (eL.square t.root) (eL.circle τ.toShape.right)
        ((chainPieces (u :: ts) _ eR).map pieceRoute)
    exact ⟨hr (fL.square t.root), hp (fL.square t.root),
      eL.parentPartners_map (root_parentPartners t), htail⟩
termination_by ts.length

/-- The structural first outgoing circle always has local index two. -/
def firstCircle (t : SquareTree) : Fin t.encode.toShape.circles :=
  ⟨2, by rw [← encode_compress, Cactus.encode_circles]; have h := t.compress.cost_pos; omega⟩

theorem root_first_index (ts : List SquareTree) :
    (SquareTree.node ts : SquareTree).encode.toShape.index (SquareTree.node ts).root (SquareTree.node ts).firstCircle =
      if ts = [] then 2 else 1 := by
  cases ts <;> rfl

@[simp] theorem outgoingAssignment_root_firstCircle (t : SquareTree) :
    (outgoingAssignment t t.root).first = t.firstCircle := by
  cases t with
  | node ts =>
    apply Fin.ext
    rw [outgoingAssignment_node]
    cases ts <;> rfl

/-- Attach the concrete child embeddings beneath a nonleaf node. -/
def nodePieces {G : BipartiteShape} (ts : List SquareTree) (hne : ts ≠ [])
    (e : PieceEmbedding (SquareTree.node ts : SquareTree).encode.toShape G) : List (EmbeddedPiece G) :=
  match ts with
  | [] => False.elim (hne rfl)
  | t :: ts => chainPieces (t :: ts) (by simp)
      ((FramedShape.wrapPiece (chainFrame (t :: ts))).trans e)

theorem nodePieces_sources {G : BipartiteShape} (ts : List SquareTree) (hne : ts ≠ [])
    (e : PieceEmbedding (SquareTree.node ts : SquareTree).encode.toShape G) :
    (nodePieces ts hne e).map Sigma.fst = ts := by
  cases ts with
  | nil => contradiction
  | cons t ts => exact chainPieces_sources _ _ _

theorem nodePieces_boundaryLinks {G : BipartiteShape} (ts : List SquareTree) (hne : ts ≠ [])
    (e : PieceEmbedding (SquareTree.node ts : SquareTree).encode.toShape G) :
    BoundaryLinks (e.circle (SquareTree.node ts).firstCircle) ((nodePieces ts hne e).map pieceSignature) := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    exact chainPieces_boundaryLinks (t :: ts) (by simp)
      ((FramedShape.wrapPiece (chainFrame (t :: ts))).trans e)

/-- In every actual embedding, the child list follows the polygon beginning
at the structurally first outgoing circle and ending back at its root. -/
theorem nodePieces_polygonWalk {G : BipartiteShape} (ts : List SquareTree) (hne : ts ≠ [])
    (e : PieceEmbedding (SquareTree.node ts : SquareTree).encode.toShape G) :
    G.PolygonWalk (e.square (SquareTree.node ts).root) (e.square (SquareTree.node ts).root)
      (e.circle (SquareTree.node ts).firstCircle) ((nodePieces ts hne e).map pieceRoute) := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    let τ := chainFrame (t :: ts)
    let f := (FramedShape.wrapPiece τ).trans e
    have hr (a : Fin τ.toShape.squares) : f.square a ≠ e.square (SquareTree.node (t :: ts)).root := by
      intro h
      have he := e.square.injective h
      have hv := congrArg Fin.val he
      change (a : ℕ) + 1 = 0 at hv
      omega
    have hend : G.index (e.square (SquareTree.node (t :: ts)).root) (f.circle τ.toShape.right) = 1 := by
      change G.index (e.square (SquareTree.node (t :: ts)).root)
        (e.circle ⟨3, by change 3 < τ.interior + 2 + 2; omega⟩) = 1
      rw [e.edge]
      rfl
    exact chainPieces_polygonWalk (t :: ts) (by simp) f _ _ hr hr hend

/-- Two embedded nodes with the same root and oriented first outgoing circle
have identical ordered child root/boundary signatures. -/
theorem nodePieces_signatures_unique {G : BipartiteShape}
    (hcol : G.H1NeighborsUnique) (hp : G.ParentPairs)
    (ts us : List SquareTree) (hts : ts ≠ []) (hus : us ≠ [])
    (e : PieceEmbedding (SquareTree.node ts : SquareTree).encode.toShape G)
    (f : PieceEmbedding (SquareTree.node us : SquareTree).encode.toShape G)
    (hroot : e.square (SquareTree.node ts).root = f.square (SquareTree.node us).root)
    (hfirst : e.circle (SquareTree.node ts).firstCircle = f.circle (SquareTree.node us).firstCircle) :
    (nodePieces ts hts e).map pieceSignature = (nodePieces us hus f).map pieceSignature := by
  have he := nodePieces_polygonWalk ts hts e
  have hf := nodePieces_polygonWalk us hus f
  rw [← hroot, ← hfirst] at hf
  have hstart : G.index (e.square (SquareTree.node ts).root) (e.circle (SquareTree.node ts).firstCircle) = 1 := by
    rw [e.edge, root_first_index]
    simp [hts]
  have hroute := BipartiteShape.PolygonWalk.unique hcol hp _ _ _ hstart he hf
  have hle := nodePieces_boundaryLinks ts hts e
  have hlf := nodePieces_boundaryLinks us hus f
  rw [← hfirst] at hlf
  apply BoundaryLinks.unique _ hle hlf
  simpa only [map_pieceSignature_route] using hroute

end SquareTree

/-! ### Extensional reconstruction of attached graph pieces -/

namespace BipartiteShape.PieceEmbedding

@[ext] theorem ext {τ σ : BipartiteShape} {e f : PieceEmbedding τ σ}
    (hs : ∀ a, e.square a = f.square a) (hc : ∀ c, e.circle c = f.circle c) : e = f := by
  cases e with
  | mk e er ep =>
    cases f with
    | mk f fr fp =>
      have he : e = f := by
        cases e with
        | mk es ec ee =>
          cases f with
          | mk fs fc fe =>
            have hsq : es = fs := Function.Embedding.ext hs
            have hci : ec = fc := Function.Embedding.ext hc
            subst fs
            subst fc
            rfl
      subst f
      rfl

end BipartiteShape.PieceEmbedding
namespace FramedShape
open BipartiteShape

theorem join_square_cover (τ σ : FramedShape) (a : Fin (join τ σ).toShape.squares) :
    (∃ b, (joinLeftEmbedding τ σ).square b = a) ∨
      (∃ b, (joinRightEmbedding τ σ).square b = a) := by
  by_cases ha : (a : ℕ) < τ.squares
  · exact Or.inl ⟨⟨a, ha⟩, Fin.ext rfl⟩
  · have haB : (a : ℕ) < τ.squares + σ.squares := a.isLt
    refine Or.inr ⟨⟨(a : ℕ) - τ.squares, by change _ < σ.squares; omega⟩, ?_⟩
    apply Fin.ext
    change (a : ℕ) - τ.squares + τ.squares = (a : ℕ)
    omega

theorem join_circle_cover (τ σ : FramedShape) (c : Fin (join τ σ).toShape.circles) :
    (∃ b, (joinLeftEmbedding τ σ).circle b = c) ∨
      (∃ b, (joinRightEmbedding τ σ).circle b = c) := by
  by_cases hc0 : (c : ℕ) = 0
  · refine Or.inl ⟨τ.toShape.left, Fin.ext ?_⟩
    change 0 = (c : ℕ)
    omega
  by_cases hc1 : (c : ℕ) = 1
  · refine Or.inr ⟨σ.toShape.right, Fin.ext ?_⟩
    change 1 = (c : ℕ)
    omega
  by_cases hc2 : (c : ℕ) = 2
  · refine Or.inl ⟨τ.toShape.right, Fin.ext ?_⟩
    change 2 = (c : ℕ)
    omega
  by_cases hcτ : (c : ℕ) < τ.interior + 3
  · refine Or.inl ⟨⟨(c : ℕ) - 1, by change _ < τ.interior + 2; omega⟩, Fin.ext ?_⟩
    change (if (c : ℕ) - 1 = 0 then 0 else if (c : ℕ) - 1 = 1 then 2 else (c : ℕ) - 1 + 1) = (c : ℕ)
    split_ifs <;> omega
  · have hcB : (c : ℕ) < τ.interior + σ.interior + 1 + 2 := c.isLt
    refine Or.inr ⟨⟨(c : ℕ) - (τ.interior + 1), by change _ < σ.interior + 2; omega⟩, Fin.ext ?_⟩
    change (if (c : ℕ) - (τ.interior + 1) = 0 then 2 else if (c : ℕ) - (τ.interior + 1) = 1 then 1
      else (c : ℕ) - (τ.interior + 1) + (τ.interior + 1)) = (c : ℕ)
    split_ifs <;> omega

/-- An embedding of a horizontal join is determined by its two restrictions. -/
theorem joinPiece_ext {G : BipartiteShape} (τ σ : FramedShape)
    (hτ : τ.toShape.BoundaryConnected) (hσ : σ.toShape.BoundaryConnected)
    {e f : PieceEmbedding (join τ σ).toShape G}
    (hl : (joinLeftPiece τ σ hσ).trans e = (joinLeftPiece τ σ hσ).trans f)
    (hr : (joinRightPiece τ σ hτ).trans e = (joinRightPiece τ σ hτ).trans f) : e = f := by
  apply PieceEmbedding.ext
  · intro a
    rcases join_square_cover τ σ a with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact congrArg (fun p => p.square b) hl
    · exact congrArg (fun p => p.square b) hr
  · intro c
    rcases join_circle_cover τ σ c with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact congrArg (fun p => p.circle b) hl
    · exact congrArg (fun p => p.circle b) hr

/-- The old piece, new root, and two outer boundaries determine an embedding
of a wrapped graph. -/
theorem wrapPiece_ext {G : BipartiteShape} (τ : FramedShape)
    {e f : PieceEmbedding τ.wrap.toShape G}
    (hs : e.square ⟨0, by change 0 < τ.squares + 1; omega⟩ =
      f.square ⟨0, by change 0 < τ.squares + 1; omega⟩)
    (hl : e.circle τ.wrap.toShape.left = f.circle τ.wrap.toShape.left)
    (hr : e.circle τ.wrap.toShape.right = f.circle τ.wrap.toShape.right)
    (hp : (wrapPiece τ).trans e = (wrapPiece τ).trans f) : e = f := by
  apply PieceEmbedding.ext
  · intro a
    by_cases ha0 : (a : ℕ) = 0
    · have ha : a = ⟨0, by change 0 < τ.squares + 1; omega⟩ := Fin.ext ha0
      rw [ha]
      exact hs
    · have haB : (a : ℕ) < τ.squares + 1 := a.isLt
      let b : Fin τ.toShape.squares := ⟨(a : ℕ) - 1, by change _ < τ.squares; omega⟩
      have hb : τ.wrapEmbedding.square b = a := by
        apply Fin.ext
        change (a : ℕ) - 1 + 1 = (a : ℕ)
        omega
      rw [← hb]
      exact congrArg (fun p => p.square b) hp
  · intro c
    by_cases hc0 : (c : ℕ) = 0
    · have hc : c = τ.wrap.toShape.left := Fin.ext hc0
      subst c
      exact hl
    by_cases hc1 : (c : ℕ) = 1
    · have hc : c = τ.wrap.toShape.right := Fin.ext hc1
      subst c
      exact hr
    · have hcB : (c : ℕ) < τ.interior + 2 + 2 := c.isLt
      let b : Fin τ.toShape.circles := ⟨(c : ℕ) - 2, by change _ < τ.interior + 2; omega⟩
      have hb : τ.wrapEmbedding.circle b = c := by
        apply Fin.ext
        change (c : ℕ) - 2 + 2 = (c : ℕ)
        omega
      rw [← hb]
      exact congrArg (fun p => p.circle b) hp

end FramedShape
namespace SquareTree
open BipartiteShape

/-- The ordered list of actual child embeddings determines the embedding of
the complete chain, including every square and circle. -/
theorem chainPieces_injective {G : BipartiteShape} (ts : List SquareTree) (hne : ts ≠ [])
    {e f : PieceEmbedding (chainFrame ts).toShape G}
    (h : chainPieces ts hne e = chainPieces ts hne f) : e = f := by
  match ts with
  | [] => contradiction
  | [t] =>
    have he : (⟨t, e⟩ : EmbeddedPiece G) = ⟨t, f⟩ := (List.cons.inj h).1
    exact eq_of_heq (Sigma.mk.inj he).2
  | t :: u :: ts =>
    have hh := List.cons.inj h
    apply FramedShape.joinPiece_ext t.encode (chainFrame (u :: ts))
      (encode_boundaryConnected t) (chainFrame_boundaryConnected _ (by simp))
    · exact eq_of_heq (Sigma.mk.inj hh.1).2
    · exact chainPieces_injective (u :: ts) (by simp) hh.2
termination_by ts.length

/-! ### Canonical outgoing ports under actual child embeddings -/

open FramedShape

/-- Every child's canonical first outgoing port is inherited from the chain's
canonical assignment at its actual embedded square. -/
theorem chainPieces_outgoing_first {G : BipartiteShape}
    (ts : List SquareTree) (hne : ts ≠ [])
    (e : PieceEmbedding (chainFrame ts).toShape G)
    (p : EmbeddedPiece G) (hp : p ∈ chainPieces ts hne e)
    (a : Fin p.1.encode.toShape.squares) :
    ∃ b : Fin (chainFrame ts).toShape.squares,
      p.2.square a = e.square b ∧
      p.2.circle (outgoingAssignment p.1 a).first =
        e.circle (chainOutgoingAssignment ts (fun u _ => outgoingAssignment u) b).first := by
  match ts with
  | [] => contradiction
  | [t] =>
    have he : p = ⟨t, e⟩ := by
      change p ∈ [⟨t, e⟩] at hp
      exact List.mem_singleton.mp hp
    subst p
    exact ⟨a, rfl, rfl⟩
  | t :: u :: ts =>
    let τ := t.encode
    let σ := chainFrame (u :: ts)
    let fL := FramedShape.joinLeftPiece τ σ (chainFrame_boundaryConnected _ (by simp))
    let fR := FramedShape.joinRightPiece τ σ (encode_boundaryConnected t)
    let eL := fL.trans e
    let eR := fR.trans e
    change p ∈ (⟨t, eL⟩ :: chainPieces (u :: ts) (by simp) eR) at hp
    rcases List.mem_cons.mp hp with hp | hp
    · subst p
      refine ⟨fL.square a, rfl, ?_⟩
      change e.circle ((joinLeftEmbedding τ σ).circle (outgoingAssignment t a).first) = _
      apply congrArg e.circle
      symm
      change (joinOutgoingAssignment τ σ _ _ _ _ ((joinLeftEmbedding τ σ).square a)).first = _
      exact joinOutgoingAssignment_left_first _ _ _ _ _ _ _
    · obtain ⟨b, hb, hc⟩ := chainPieces_outgoing_first (u :: ts) (by simp) eR p hp a
      refine ⟨fR.square b, hb, ?_⟩
      calc
        p.2.circle (outgoingAssignment p.1 a).first =
            e.circle ((joinRightEmbedding τ σ).circle
              (chainOutgoingAssignment (u :: ts) (fun v _ => outgoingAssignment v) b).first) := hc
        _ = e.circle (chainOutgoingAssignment (t :: u :: ts)
              (fun v _ => outgoingAssignment v) (fR.square b)).first := by
          apply congrArg e.circle
          symm
          change (joinOutgoingAssignment τ σ _ _ _ _ ((joinRightEmbedding τ σ).square b)).first = _
          exact joinOutgoingAssignment_right_first _ _ _ _ _ _ _
termination_by ts.length

/-- Actual child embeddings inherit the parent's canonical first outgoing
port at every square, including all descendants of that child. -/
theorem nodePieces_outgoing_first {G : BipartiteShape}
    (ts : List SquareTree) (hne : ts ≠ [])
    (e : PieceEmbedding (.node ts : SquareTree).encode.toShape G)
    (p : EmbeddedPiece G) (hp : p ∈ nodePieces ts hne e)
    (a : Fin p.1.encode.toShape.squares) :
    ∃ b : Fin (.node ts : SquareTree).encode.toShape.squares,
      p.2.square a = e.square b ∧
      p.2.circle (outgoingAssignment p.1 a).first =
        e.circle (outgoingAssignment (.node ts) b).first := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    let τ := chainFrame (t :: ts)
    let f := (FramedShape.wrapPiece τ).trans e
    obtain ⟨b, hb, hc⟩ := chainPieces_outgoing_first (t :: ts) (by simp) f p hp a
    refine ⟨τ.wrapEmbedding.square b, hb, ?_⟩
    calc
      p.2.circle (outgoingAssignment p.1 a).first =
          e.circle (τ.wrapEmbedding.circle
            (chainOutgoingAssignment (t :: ts) (fun u _ => outgoingAssignment u) b).first) := hc
      _ = e.circle (outgoingAssignment (.node (t :: ts)) (τ.wrapEmbedding.square b)).first := by
        exact congrArg e.circle (outgoingAssignment_childChain_first t ts b).symm

end SquareTree
end EllipsoidFitting.Graph
