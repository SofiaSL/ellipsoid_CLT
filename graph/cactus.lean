import random_matrix.poly_null
import quantitative.scalars

/-!
# Cactus

This module collects the following parts, each in its own section:

- `shape`: Concrete bipartite Hermite graph matrices
- `cactus`: Concrete cactus encoding of decorated derivations
-/

/-! ## `shape` -/

section

/-!
# Concrete bipartite Hermite graph matrices

Shapes have square sample vertices, circle coordinate vertices, Fourier edge
indices, and ordered circle boundaries. Their matrices sum the edge products
over vertex-injective labelings, as in Definitions 2.4--2.6 of the paper. These
are actual polynomial functions of the Gaussian sample, not opaque matrices.
-/

open Polynomial

namespace EllipsoidFitting.Graph

/-- Hermite polynomials for a centered Gaussian of variance `1/d`, in the
paper's unnormalized convention (`h₁(x)=x`, `h₂(x)=x²−1/d`). -/
noncomputable def sampleHermite (d : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * sampleHermite d (n + 1) - C ((n + 1 : ℝ) / d) * sampleHermite d n

@[simp] theorem sampleHermite_zero (d : ℕ) : sampleHermite d 0 = 1 := rfl
@[simp] theorem sampleHermite_one (d : ℕ) : sampleHermite d 1 = X := rfl

/-- The Fourier index zero denotes an absent edge. Positive indices denote
the Hermite factor on the corresponding square-circle incidence.

Paper: Quantitative-sharpening note §6: actual graph grammar. -/
structure BipartiteShape where
  squares : ℕ
  circles : ℕ
  index : Fin squares → Fin circles → ℕ
  left : Fin circles
  right : Fin circles

namespace BipartiteShape

def vertexCount (τ : BipartiteShape) : ℕ := τ.squares + τ.circles

/-- Exchange the ordered circle boundaries without changing any edge. -/
def transpose (τ : BipartiteShape) : BipartiteShape :=
  { τ with left := τ.right, right := τ.left }

/-- A genuine boundary-preserving isomorphism of bipartite Fourier graphs. -/
structure Iso (τ σ : BipartiteShape) where
  square : Fin τ.squares ≃ Fin σ.squares
  circle : Fin τ.circles ≃ Fin σ.circles
  left : circle τ.left = σ.left
  right : circle τ.right = σ.right
  edge : ∀ a b, σ.index (square a) (circle b) = τ.index a b

private def relabelEmbedding {α β γ : Type*} (e : α ≃ β) : (α ↪ γ) ≃ (β ↪ γ) where
  toFun f := e.symm.toEmbedding.trans f
  invFun f := e.toEmbedding.trans f
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

noncomputable def labelingWeight (τ : BipartiteShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) : ℝ :=
  ∏ a, ∏ b, (sampleHermite d (τ.index a b)).eval (v (s a) (c b))

/-- The finite injective-labeling definition of the graph matrix.

Paper: Quantitative-sharpening note §6: actual graph grammar. -/
noncomputable def matrix (τ : BipartiteShape) {d m : ℕ} (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => ∑ s : Fin τ.squares ↪ Fin m, ∑ c : Fin τ.circles ↪ Fin d,
    if c τ.left = i ∧ c τ.right = j then τ.labelingWeight v s c else 0

private theorem Iso.labelingWeight_eq {τ σ : BipartiteShape} (e : Iso τ σ)
    {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    τ.labelingWeight v s c =
      σ.labelingWeight v (relabelEmbedding e.square s) (relabelEmbedding e.circle c) := by
  unfold labelingWeight
  apply Fintype.prod_equiv e.square
  intro a
  apply Fintype.prod_equiv e.circle
  intro b
  simp [relabelEmbedding, e.edge]

/-- The injective-labeling matrix depends only on the actual graph isomorphism
class. In particular, encoding an orientation does not make duplicate graphs
orthogonal or independent.

Paper: Quantitative-sharpening note §6: actual graph grammar. -/
theorem Iso.matrix_eq {τ σ : BipartiteShape} (e : Iso τ σ)
    {d m : ℕ} (v : Fin m → Fin d → ℝ) : τ.matrix v = σ.matrix v := by
  classical
  ext i j
  unfold matrix
  apply Fintype.sum_equiv (relabelEmbedding e.square)
  intro s
  apply Fintype.sum_equiv (relabelEmbedding e.circle)
  intro c
  have hl : (relabelEmbedding e.circle c) σ.left = c τ.left := by
    rw [← e.left]
    simp [relabelEmbedding]
  have hr : (relabelEmbedding e.circle c) σ.right = c τ.right := by
    rw [← e.right]
    simp [relabelEmbedding]
  rw [hl, hr]
  split_ifs
  · exact e.labelingWeight_eq v s c
  · rfl

theorem matrix_transpose (τ : BipartiteShape) {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    τ.transpose.matrix v = (τ.matrix v).transpose := by
  ext i j
  simp only [matrix, Matrix.transpose_apply, transpose, labelingWeight, and_comm]
  rfl

theorem matrix_isSymm (τ : BipartiteShape) (e : Iso τ τ.transpose)
    {d m : ℕ} (v : Fin m → Fin d → ℝ) : (τ.matrix v).IsSymm := by
  have h := e.matrix_eq v
  rw [matrix_transpose] at h
  exact h.symm

private theorem polynomial_eval_isPolyFn {d m : ℕ} (p : ℝ[X]) (i : Fin m) (a : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => p.eval (v i a)) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  apply IsPolyFn.sum
  intro n _
  exact ((IsPolyFn.coord i a).pow n).smul (p.coeff n)

theorem labelingWeight_isPolyFn (τ : BipartiteShape) {d m : ℕ}
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => τ.labelingWeight v s c) := by
  apply IsPolyFn.prod
  intro a _
  apply IsPolyFn.prod
  intro b _
  exact polynomial_eval_isPolyFn _ _ _

/-- Every graph entry is a polynomial in the sample coordinates.

Paper: Quantitative-sharpening note §6: actual graph grammar. -/
theorem matrix_isPolyFn (τ : BipartiteShape) {d m : ℕ} (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => τ.matrix v i j) := by
  classical
  apply IsPolyFn.sum
  intro s _
  apply IsPolyFn.sum
  intro c _
  by_cases h : c τ.left = i ∧ c τ.right = j
  · simpa only [ite_eq_left h] using τ.labelingWeight_isPolyFn s c
  · simpa only [ite_eq_right h] using (IsPolyFn.const (d := d) (m := m) 0)

end BipartiteShape

end EllipsoidFitting.Graph

end

/-! ## `cactus` -/

section

/-!
# Concrete cactus encoding of decorated derivations

The constructors below create genuine Fourier-indexed bipartite graphs. A leaf
has a two-edge backbone and an `h₂` terminal edge. `wrap` adds a fresh backbone;
wrapping one child adds an α diamond, while wrapping a horizontal chain of at
least two children creates a terminal cycle of length at least six.

The two outer boundary vertices always have the same neighbor. The resulting
matrices are therefore symmetric under exchanging their boundaries. Ordered
derivations are not injective modulo graph isomorphism: the isomorphism fibers
are exactly the local-reorientation classes
(`SquareTree.Realization.reoriented_of_same_graph`).
-/

namespace EllipsoidFitting.Graph

namespace BipartiteShape

namespace Iso

def refl (τ : BipartiteShape) : Iso τ τ where
  square := Equiv.refl _
  circle := Equiv.refl _
  left := rfl
  right := rfl
  edge _ _ := rfl

def symm {τ σ : BipartiteShape} (e : Iso τ σ) : Iso σ τ where
  square := e.square.symm
  circle := e.circle.symm
  left := by rw [← e.left]; simp
  right := by rw [← e.right]; simp
  edge a b := by
    have h := e.edge (e.square.symm a) (e.circle.symm b)
    simpa only [Equiv.apply_symm_apply] using h.symm

def trans {τ σ υ : BipartiteShape} (e : Iso τ σ) (f : Iso σ υ) : Iso τ υ where
  square := e.square.trans f.square
  circle := e.circle.trans f.circle
  left := by simp [e.left, f.left]
  right := by simp [e.right, f.right]
  edge a b := by simp only [Equiv.trans_apply, f.edge, e.edge]

@[ext] theorem ext {τ σ : BipartiteShape} (e f : Iso τ σ)
    (hs : e.square = f.square) (hc : e.circle = f.circle) : e = f := by
  cases e
  cases f
  cases hs
  cases hc
  rfl

noncomputable instance {τ σ : BipartiteShape} : Fintype (Iso τ σ) :=
  Fintype.ofInjective (fun e : Iso τ σ => (e.square, e.circle)) (by
    intro e f h
    exact ext e f (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- Inversion matches the isomorphisms in the two directions. -/
theorem card_comm (τ σ : BipartiteShape) : Fintype.card (Iso τ σ) = Fintype.card (Iso σ τ) :=
  Fintype.card_congr ⟨symm, symm, fun e => by apply Iso.ext <;> rfl,
    fun e => by apply Iso.ext <;> rfl⟩

end Iso

end BipartiteShape

/-- A graph with two distinguished circle vertices, numbered zero and one.
`interior` counts the remaining circles. Natural-number indices make disjoint
unions explicit; `value` extends the finite index matrix by zero. -/
structure FramedShape where
  squares : ℕ
  interior : ℕ
  edge : ℕ → ℕ → ℕ

namespace FramedShape

def value (τ : FramedShape) (s c : ℕ) : ℕ :=
  if s < τ.squares ∧ c < τ.interior + 2 then τ.edge s c else 0

def toShape (τ : FramedShape) : BipartiteShape where
  squares := τ.squares
  circles := τ.interior + 2
  index s c := τ.edge s c
  left := ⟨0, by omega⟩
  right := ⟨1, by omega⟩

@[simp] theorem toShape_squares (τ : FramedShape) : τ.toShape.squares = τ.squares := rfl
@[simp] theorem toShape_circles (τ : FramedShape) : τ.toShape.circles = τ.interior + 2 := rfl

/-- The base deviation: an `h₂` edge at the backbone square. -/
def leaf : FramedShape where
  squares := 1
  interior := 1
  edge s c := if s = 0 then if c < 2 then 1 else if c = 2 then 2 else 0 else 0

/-- Add a fresh backbone square and two fresh outer circle vertices. The old
boundaries are joined to the new square. For a backbone child this is exactly
an α four-cycle, with no vertex collisions. -/
def wrap (τ : FramedShape) : FramedShape where
  squares := τ.squares + 1
  interior := τ.interior + 2
  edge s c := if s = 0 then if c < 4 then 1 else 0
    else if 2 ≤ c then τ.value (s - 1) (c - 2) else 0

/-- Proper horizontal concatenation: identify only the right boundary of `τ`
with the left boundary of `σ`. The shared circle is numbered two. The remaining
vertices lie in disjoint, explicitly prescribed ranges. -/
def join (τ σ : FramedShape) : FramedShape where
  squares := τ.squares + σ.squares
  interior := τ.interior + σ.interior + 1
  edge s c := if s < τ.squares then
      if c = 0 then τ.value s 0
      else if c = 2 then τ.value s 1
      else if 3 ≤ c ∧ c < τ.interior + 3 then τ.value s (c - 1)
      else 0
    else
      if c = 2 then σ.value (s - τ.squares) 0
      else if c = 1 then σ.value (s - τ.squares) 1
      else if τ.interior + 3 ≤ c then σ.value (s - τ.squares) (c - (τ.interior + 1))
      else 0

/-- Horizontal concatenation of a nonempty list. The empty value is used only
as a bookkeeping default: terminal construction treats an empty list as a leaf. -/
def chain : List FramedShape → FramedShape
  | [] => ⟨0, 0, fun _ _ => 0⟩
  | [τ] => τ
  | τ :: σ :: ts => join τ (chain (σ :: ts))

def terminal : List FramedShape → FramedShape
  | [] => leaf
  | τ :: ts => wrap (chain (τ :: ts))

/-- Attach exactly `l` α gadgets above the terminal construction. -/
def stem : ℕ → FramedShape → FramedShape
  | 0, τ => τ
  | l + 1, τ => wrap (stem l τ)

/-- The vertex count relation characteristic of the proper cactus grammar. -/
def Balanced (τ : FramedShape) : Prop := τ.interior + 1 = 2 * τ.squares

@[simp] theorem leaf_balanced : leaf.Balanced := by norm_num [Balanced, leaf]

theorem wrap_balanced {τ : FramedShape} (hτ : τ.Balanced) : τ.wrap.Balanced := by
  simp only [Balanced, wrap] at *
  omega

theorem join_balanced {τ σ : FramedShape} (hτ : τ.Balanced) (hσ : σ.Balanced) :
    (join τ σ).Balanced := by
  simp only [Balanced, join] at *
  omega

theorem chain_balanced {ts : List FramedShape} (hne : ts ≠ [])
    (h : ∀ τ ∈ ts, τ.Balanced) : (chain ts).Balanced := by
  match ts with
  | [] => contradiction
  | [τ] => exact h τ (by simp)
  | τ :: σ :: ts =>
    exact join_balanced (h τ (by simp))
      (chain_balanced (by simp) (by intro q hq; exact h q (by simp [hq])))
termination_by ts.length

theorem terminal_balanced (ts : List FramedShape) (h : ∀ τ ∈ ts, τ.Balanced) :
    (terminal ts).Balanced := by
  cases ts with
  | nil => exact leaf_balanced
  | cons τ ts => exact wrap_balanced (chain_balanced (by simp) h)

theorem stem_balanced (l : ℕ) {τ : FramedShape} (hτ : τ.Balanced) : (stem l τ).Balanced := by
  induction l with
  | zero => exact hτ
  | succ l ih => exact wrap_balanced ih

theorem chain_squares (ts : List FramedShape) :
    (chain ts).squares = (ts.map squares).sum := by
  match ts with
  | [] => rfl
  | [τ] => simp [chain]
  | τ :: σ :: ts =>
    simp only [chain, join, List.map_cons, List.sum_cons]
    rw [chain_squares (σ :: ts)]
    rfl
termination_by ts.length

theorem terminal_squares (ts : List FramedShape) :
    (terminal ts).squares = 1 + (ts.map squares).sum := by
  cases ts with
  | nil => rfl
  | cons τ ts => simp only [terminal, wrap, chain_squares]; omega

theorem stem_squares (l : ℕ) (τ : FramedShape) : (stem l τ).squares = l + τ.squares := by
  induction l with
  | zero => simp [stem]
  | succ l ih => simp only [stem, wrap, ih]; omega

/-- The two outer circle boundaries have identical Fourier incidence. -/
def BoundarySymmetric (τ : FramedShape) : Prop := ∀ s, τ.edge s 0 = τ.edge s 1

@[simp] theorem leaf_boundarySymmetric : leaf.BoundarySymmetric := by
  intro s
  simp [leaf]

theorem wrap_boundarySymmetric (τ : FramedShape) : τ.wrap.BoundarySymmetric := by
  intro s
  simp [wrap]

theorem terminal_boundarySymmetric (ts : List FramedShape) :
    (terminal ts).BoundarySymmetric := by
  cases ts with
  | nil => exact leaf_boundarySymmetric
  | cons τ ts => exact wrap_boundarySymmetric _

theorem stem_boundarySymmetric (l : ℕ) {τ : FramedShape} (hτ : τ.BoundarySymmetric) :
    (stem l τ).BoundarySymmetric := by
  cases l with
  | zero => exact hτ
  | succ l => exact wrap_boundarySymmetric _

theorem boundary_distinct (τ : FramedShape) : τ.toShape.left ≠ τ.toShape.right := by
  intro h
  have he := congrArg Fin.val h
  change (0 : ℕ) = 1 at he
  omega

/-- Swapping the outer circle leaves is an actual graph isomorphism, hence
matrix symmetry follows from the concrete injective-labeling definition. -/
noncomputable def transposeIso (τ : FramedShape) (hτ : τ.BoundarySymmetric) :
    BipartiteShape.Iso τ.toShape τ.toShape.transpose where
  square := Equiv.refl _
  circle := Equiv.swap τ.toShape.left τ.toShape.right
  left := Equiv.swap_apply_left _ _
  right := Equiv.swap_apply_right _ _
  edge s c := by
    change τ.edge s (Equiv.swap τ.toShape.left τ.toShape.right c).val = τ.edge s c
    by_cases h0 : c = τ.toShape.left
    · rw [h0, Equiv.swap_apply_left]
      exact (hτ s).symm
    by_cases h1 : c = τ.toShape.right
    · rw [h1, Equiv.swap_apply_right]
      exact hτ s
    · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]

end FramedShape

namespace Cactus

open Quantitative

/-- The proper grammar excludes unary terminal attachments: the linear
Chebyshev mode belongs to the backbone, and its branching coefficient is zero.
This restriction is essential before counting orientation fibers, because a
unary attachment would otherwise be indistinguishable from an MP diamond.

Paper: Quantitative-sharpening note §6: actual graph grammar. -/
inductive Proper : DerivationTree → Prop where
  | leaf (l : ℕ) : Proper (.node l [])
  | branch (l : ℕ) (ts : List DerivationTree) (hlen : 2 ≤ ts.length)
      (children : ∀ t ∈ ts, Proper t) : Proper (.node l ts)

theorem Proper.children {l : ℕ} {ts : List DerivationTree} (h : Proper (.node l ts)) :
    ∀ t ∈ ts, Proper t := by
  cases h with
  | leaf => simp
  | branch _ _ _ hc => exact hc

theorem Proper.arity_ne_one {l : ℕ} {ts : List DerivationTree} (h : Proper (.node l ts)) :
    ts.length ≠ 1 := by
  cases h with
  | leaf => simp
  | branch _ _ hn _ => omega

theorem Proper.node_iff {l : ℕ} {ts : List DerivationTree} :
    Proper (.node l ts) ↔ ts.length ≠ 1 ∧ ∀ t ∈ ts, Proper t := by
  constructor
  · intro h
    exact ⟨h.arity_ne_one, h.children⟩
  · rintro ⟨hn, hc⟩
    cases ts with
    | nil => exact .leaf l
    | cons t ts => exact .branch l (t :: ts) (by simp only [List.length_cons] at hn ⊢; omega) hc

/-- The canonical labeled graph built by the paper's proper recursive rules.

Paper: Quantitative-sharpening note §6: actual graph grammar. -/
def encode : DerivationTree → FramedShape
  | .node l ts => FramedShape.stem l (FramedShape.terminal (ts.map encode))

/-- Exactly one square vertex per unit of decorated derivation cost.

Paper: Quantitative-sharpening note §6: actual graph grammar. -/
theorem encode_squares (t : DerivationTree) : (encode t).squares = t.cost := by
  match t with
  | .node l ts =>
    simp only [encode, FramedShape.stem_squares, FramedShape.terminal_squares,
      List.map_map, Function.comp_def, DerivationTree.cost_node]
    have he : (ts.map (fun t => (encode t).squares)).sum = (ts.map DerivationTree.cost).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro u hu
      exact encode_squares u
    rw [he]
    omega
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

theorem encode_balanced (t : DerivationTree) : (encode t).Balanced := by
  match t with
  | .node l ts =>
    rw [encode]
    apply FramedShape.stem_balanced
    apply FramedShape.terminal_balanced
    intro q hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    exact encode_balanced u
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

/-- Paper: Quantitative-sharpening note §6: actual graph grammar. -/
theorem encode_circles (t : DerivationTree) : (encode t).toShape.circles = 2 * t.cost + 1 := by
  have h := encode_balanced t
  simp only [FramedShape.Balanced, encode_squares] at h
  simp only [FramedShape.toShape_circles]
  omega

/-- The exact graph vertex count gives the claimed linear transfer from tree
cost. It is independent of the polynomial degree and of the tree depth.

Paper: Quantitative-sharpening note §6: actual graph grammar. -/
theorem encode_vertexCount (t : DerivationTree) : (encode t).toShape.vertexCount = 3 * t.cost + 1 := by
  rw [BipartiteShape.vertexCount, encode_circles, FramedShape.toShape_squares, encode_squares]
  omega

theorem encode_boundarySymmetric (t : DerivationTree) : (encode t).BoundarySymmetric := by
  cases t with
  | node l ts =>
    rw [encode]
    exact FramedShape.stem_boundarySymmetric l (FramedShape.terminal_boundarySymmetric _)

/-- Paper: Quantitative-sharpening note §6: actual graph grammar. -/
theorem encode_matrix_isSymm (t : DerivationTree) {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    ((encode t).toShape.matrix v).IsSymm :=
  BipartiteShape.matrix_isSymm _ ((encode t).transposeIso (encode_boundarySymmetric t)) v

theorem retained_vertexCount_le {S : ℕ} {t : DerivationTree} (h : t.Retained S) :
    (encode t).toShape.vertexCount ≤ 3 * S + 1 := by
  rw [encode_vertexCount]
  change t.cost ≤ S at h
  omega

end Cactus
end EllipsoidFitting.Graph

end
