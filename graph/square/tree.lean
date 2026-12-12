import graph.cactus

/-!
# Ordinary square trees and unique MP-path compression

Expanding an MP path into unary nodes turns a decorated derivation into an
ordinary ordered rooted tree, with one node for each square of its actual
cactus graph. Proper derivations have no unary terminal attachments, so this
expansion has a unique inverse obtained by compressing consecutive unary nodes.
The graph encoding is preserved exactly, before taking isomorphism classes.
-/

namespace EllipsoidFitting.Graph

open Quantitative

/-- An ordinary ordered rooted tree, with one node per graph square. -/
inductive SquareTree where
  | node (children : List SquareTree)

namespace SquareTree

/-- Number of square vertices. -/
def size : SquareTree → ℕ
  | .node ts => 1 + (ts.map size).sum

@[simp] theorem size_node (ts : List SquareTree) :
    (.node ts : SquareTree).size = 1 + (ts.map size).sum := by rw [size]

theorem size_pos (t : SquareTree) : 0 < t.size := by cases t; simp

theorem size_lt_parent {t : SquareTree} {ts : List SquareTree} (ht : t ∈ ts) :
    t.size < (.node ts : SquareTree).size := by
  have h : t.size ≤ (ts.map size).sum := List.single_le_sum (by simp) _
    (List.mem_map.mpr ⟨t, ht, rfl⟩)
  simp only [size_node]
  omega

/-- An MP attachment is a chain of unary square nodes. -/
def stem : ℕ → SquareTree → SquareTree
  | 0, t => t
  | l + 1, t => .node [stem l t]

/-- Expand every path decoration into its individual graph squares. -/
def expand : DerivationTree → SquareTree
  | .node l ts => stem l (.node (ts.map expand))

/-- Add to the top MP-path decoration of a compressed derivation. -/
def addPath (l : ℕ) : DerivationTree → DerivationTree
  | .node k ts => .node (l + k) ts

/-- Collapse every maximal unary chain into its unique MP-path decoration. -/
def compress : SquareTree → DerivationTree
  | .node ts =>
    match ts.map compress with
    | [t] => addPath 1 t
    | cs => .node 0 cs

theorem addPath_add (l k : ℕ) (t : DerivationTree) :
    addPath l (addPath k t) = addPath (l + k) t := by
  cases t
  simp only [addPath, Nat.add_assoc]

@[simp] theorem addPath_zero (t : DerivationTree) : addPath 0 t = t := by
  cases t
  simp [addPath]

theorem compress_stem (l : ℕ) (t : SquareTree) :
    compress (stem l t) = addPath l (compress t) := by
  induction l with
  | zero => simp [stem]
  | succ l ih =>
    simp only [stem, compress, List.map_cons, List.map_nil, ih, addPath_add]
    congr 1
    omega

/-- Only unary nodes are compressed; all other nodes retain their ordered list. -/
theorem compress_node_of_arity_ne_one (ts : List SquareTree) (h : ts.length ≠ 1) :
    compress (.node ts) = .node 0 (ts.map compress) := by
  match ts with
  | [] => simp [compress]
  | [_t] => simp at h
  | _t :: _u :: _ts => simp [compress]

theorem addPath_proper (l : ℕ) (t : DerivationTree) (ht : Cactus.Proper t) :
    Cactus.Proper (addPath l t) := by
  cases ht with
  | leaf k => exact .leaf (l + k)
  | branch k ts hn hc => exact .branch (l + k) ts hn hc

/-- Compression always produces a proper derivation. -/
theorem compress_proper (t : SquareTree) : Cactus.Proper (compress t) := by
  match t with
  | .node [] => simpa only [compress, List.map_nil] using Cactus.Proper.leaf 0
  | .node [u] =>
    simpa only [compress, List.map_cons, List.map_nil] using addPath_proper 1 _ (compress_proper u)
  | .node (u :: v :: ts) =>
    rw [compress_node_of_arity_ne_one _ (by simp)]
    apply Cactus.Proper.branch 0 _ (by simp)
    intro w hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact compress_proper x
termination_by t.size
decreasing_by all_goals apply size_lt_parent; simp_all

/-- Splitting a unary chain is associative. -/
theorem stem_add (l k : ℕ) (t : SquareTree) : stem (l + k) t = stem l (stem k t) := by
  induction l with
  | zero => simp [stem]
  | succ l ih => simp [Nat.succ_add, stem, ih]

theorem expand_addPath (l : ℕ) (t : DerivationTree) :
    expand (addPath l t) = stem l (expand t) := by
  cases t
  simp only [addPath, expand, stem_add]

/-- Every ordinary ordered square tree is the expansion of its compression.

Paper: Quantitative-sharpening note §6: actual graph grammar. -/
theorem expand_compress (t : SquareTree) : expand (compress t) = t := by
  match t with
  | .node [] => simp [compress, expand, stem]
  | .node [u] =>
    simp only [compress, List.map_cons, List.map_nil]
    rw [expand_addPath, expand_compress u]
    rfl
  | .node (u :: v :: ts) =>
    rw [compress_node_of_arity_ne_one _ (by simp), expand]
    change SquareTree.node (((u :: v :: ts).map compress).map expand) = .node (u :: v :: ts)
    congr 1
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (u :: v :: ts)]
    apply List.map_congr_left
    intro x hx
    exact expand_compress x
termination_by t.size
decreasing_by all_goals apply size_lt_parent; simp_all

/-- The proper grammar is exactly what makes path compression a left inverse.

Paper: Quantitative-sharpening note §6: actual graph grammar. -/
theorem compress_expand (t : DerivationTree) (ht : Cactus.Proper t) :
    compress (expand t) = t := by
  match t with
  | .node l ts =>
    rw [expand, compress_stem,
      compress_node_of_arity_ne_one _ (by simpa only [List.length_map] using ht.arity_ne_one)]
    have he : (ts.map expand).map compress = ts := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id ts]
      apply List.map_congr_left
      intro u hu
      exact compress_expand u (ht.children u hu)
    rw [he]
    simp [addPath]
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

/-- Distinct proper decorated derivations remain distinct after unary expansion. -/
theorem expand_injective_on_proper {t u : DerivationTree}
    (ht : Cactus.Proper t) (hu : Cactus.Proper u) (h : expand t = expand u) : t = u := by
  have he := congrArg compress h
  simpa only [compress_expand t ht, compress_expand u hu] using he

theorem stem_size (l : ℕ) (t : SquareTree) : (stem l t).size = l + t.size := by
  induction l with
  | zero => simp [stem]
  | succ l ih => simp only [stem, size_node, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, ih]; omega

/-- Unary expansion preserves the actual decorated-size budget. -/
theorem size_expand (t : DerivationTree) : (expand t).size = t.cost := by
  match t with
  | .node l ts =>
    simp only [expand, stem_size, size_node, List.map_map, Function.comp_def, DerivationTree.cost_node]
    have he : ts.map (fun u => (expand u).size) = ts.map DerivationTree.cost := by
      apply List.map_congr_left
      intro u hu
      exact size_expand u
    rw [he]
    omega
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

mutual
  /-- A square-tree node is a leaf deviation when empty, and otherwise the
  wrapped horizontal chain of its ordered children. -/
  def encode (t : SquareTree) : FramedShape :=
    match t with
    | .node ts => FramedShape.terminal (encodeList ts)
  termination_by structural t

  /-- Structurally recursive child encodings. Keeping this recursion explicit
  makes node and child graph indices definitionally compatible. -/
  def encodeList (ts : List SquareTree) : List FramedShape :=
    match ts with
    | [] => []
    | t :: ts => encode t :: encodeList ts
  termination_by structural ts
end

@[simp] theorem encodeList_eq_map (ts : List SquareTree) : encodeList ts = ts.map encode := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [encodeList, List.map_cons, ih]

theorem encode_stem (l : ℕ) (t : SquareTree) :
    (stem l t).encode = FramedShape.stem l t.encode := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [stem, encode, encodeList, FramedShape.terminal,
      FramedShape.chain, FramedShape.stem, ih]

/-- The expanded tree gives literally the same framed Hermite graph as the
original derivation, not merely an isomorphic or equal-size graph. -/
theorem encode_expand (t : DerivationTree) : (expand t).encode = Cactus.encode t := by
  match t with
  | .node l ts =>
    simp only [expand, encode_stem, encode, encodeList_eq_map, Cactus.encode, List.map_map, Function.comp_def]
    congr 2
    apply List.map_congr_left
    intro u hu
    exact encode_expand u
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

/-- Compression also preserves the actual framed graph.

Paper: Quantitative-sharpening note §6: actual graph grammar. -/
theorem encode_compress (t : SquareTree) : Cactus.encode (compress t) = t.encode := by
  rw [← encode_expand, expand_compress]

/-- The ordinary node count agrees with the actual number of graph squares. -/
theorem encode_squares (t : SquareTree) : t.encode.squares = t.size := by
  rw [← encode_compress, Cactus.encode_squares, ← size_expand, expand_compress]

end SquareTree
end EllipsoidFitting.Graph
