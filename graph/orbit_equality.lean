import graph.square.tree
import graph.first.exit
import graph.chain_reversal
import graph.horizontal.join
import graph.orbit_count

/-!
# Orbit equality

This module collects the following parts, each in its own section:

- `reorientation`: Coefficient invariance under local orientation reversals
- `single_flip`: Single outgoing-port flips
- `orbit_equality`: Orientation surjectivity, exact orbit count and coefficient constancy
-/

/-! ## `reorientation` -/

section

/-! # Coefficient invariance under local orientation reversals -/

namespace EllipsoidFitting.Graph.SquareTree
open Quantitative ProperRecursion

/-- Reordering a terminal by reversal, with independent reorientations inside
its children, does not change the underlying unordered rooted square tree. -/
inductive Reoriented : SquareTree → SquareTree → Prop where
  | refl (t : SquareTree) : Reoriented t t
  | reverse (ts : List SquareTree) : Reoriented (.node ts.reverse) (.node ts)
  | node {ts us : List SquareTree} (h : List.Forall₂ Reoriented ts us) :
      Reoriented (.node ts) (.node us)
  | trans {t u v : SquareTree} : Reoriented t u → Reoriented u v → Reoriented t v

private theorem map_eq_of_forall₂ {α β γ : Type*} {ts : List α} {us : List β}
    (f : α → γ) (g : β → γ) (h : List.Forall₂ (fun t u => f t = g u) ts us) :
    ts.map f = us.map g := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h, ih]

/-- Reorientation preserves every node and hence the actual number of squares. -/
theorem Reoriented.size_eq {t u : SquareTree} (h : Reoriented t u) : t.size = u.size := by
  refine Reoriented.rec
    (motive_1 := fun t u _ => t.size = u.size)
    (motive_2 := fun ts us _ => List.Forall₂ (fun t u => t.size = u.size) ts us)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro t
    rfl
  · intro ts
    simp only [size_node, List.map_reverse, List.sum_reverse]
  · intro ts us _ ih
    rw [size_node, size_node, map_eq_of_forall₂ size size ih]
  · intro t u v _ _ htu huv
    exact htu.trans huv
  · exact .nil
  · intro t u ts us _ _ htu hts
    exact .cons htu hts

/-- Strengthened coefficient invariance permits an arbitrary additional top
MP path, which is necessary when a unary square is compressed. -/
theorem Reoriented.fullCoefficient_addPath_eq {t u : SquareTree} (h : Reoriented t u)
    (b : ℕ → ℝ) (L D : ℕ) (k : ℕ) :
    fullCoefficient b L D (addPath k t.compress) =
      fullCoefficient b L D (addPath k u.compress) := by
  refine Reoriented.rec
    (motive_1 := fun t u _ => ∀ k,
      fullCoefficient b L D (addPath k t.compress) =
        fullCoefficient b L D (addPath k u.compress))
    (motive_2 := fun ts us _ => List.Forall₂ (fun t u => ∀ k,
      fullCoefficient b L D (addPath k t.compress) =
        fullCoefficient b L D (addPath k u.compress)) ts us)
    ?_ ?_ ?_ ?_ ?_ ?_ h k
  · intro t k
    rfl
  · intro ts k
    by_cases hs : ts.length = 1
    · obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hs
      rfl
    · rw [compress_node_of_arity_ne_one ts.reverse (by simpa only [List.length_reverse] using hs),
        compress_node_of_arity_ne_one ts hs]
      simp only [addPath, Nat.add_zero, fullCoefficient, List.length_map,
        List.length_reverse, List.map_reverse, List.prod_reverse]
  · intro ts us _ ih k
    by_cases hs : ts.length = 1
    · obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hs
      cases ih with
      | cons ht htail =>
        cases htail
        simpa only [compress, List.map_cons, List.map_nil, addPath_add] using ht (k + 1)
    · have hu : us.length ≠ 1 := by rw [← ih.length_eq]; exact hs
      have hm := map_eq_of_forall₂
        (fun t => fullCoefficient b L D t.compress)
        (fun u => fullCoefficient b L D u.compress)
        (ih.imp (fun t u htu => by simpa only [addPath_zero] using htu 0))
      rw [compress_node_of_arity_ne_one ts hs, compress_node_of_arity_ne_one us hu]
      simp only [addPath, Nat.add_zero, fullCoefficient, List.length_map,
        List.map_map, Function.comp_def, ih.length_eq, hm]
  · intro t u v _ _ htu huv k
    exact (htu k).trans (huv k)
  · exact .nil
  · intro t u ts us _ _ htu hts
    exact .cons htu hts

/-- Compression counts the same graph squares, so size cutoffs are invariant.

Paper: Quantitative-sharpening note §6: automorphisms and derivation fibers. -/
theorem Reoriented.compress_cost_eq {t u : SquareTree} (h : Reoriented t u) :
    t.compress.cost = u.compress.cost := by
  rw [← size_expand, ← size_expand, expand_compress, expand_compress]
  exact h.size_eq

/-- The retained signed coefficient is constant throughout any sequence of
local orientation choices.

Paper: Quantitative-sharpening note §6: automorphisms and derivation fibers. -/
theorem Reoriented.retainedCoefficient_eq {t u : SquareTree} (h : Reoriented t u)
    (b : ℕ → ℝ) (L D S : ℕ) :
    retainedCoefficient b L D S t.compress = retainedCoefficient b L D S u.compress := by
  have hfull : fullCoefficient b L D t.compress = fullCoefficient b L D u.compress := by
    simpa only [addPath_zero] using h.fullCoefficient_addPath_eq b L D 0
  simp only [retainedCoefficient, h.compress_cost_eq, hfull]

end EllipsoidFitting.Graph.SquareTree

end

/-! ## `single_flip` -/

section

/-!
# Single outgoing-port flips

A `SingleFlipIso` is a graph isomorphism that exchanges the two outgoing ports
at one target square and preserves the first port at every other square. Such a
flip is carried through horizontal joins and under a fresh α square.

The base case is a terminal root (`rootSingleFlip`): its horizontal child chain
is reflected while every child's internal orientation is retained. After adding
the terminal root this exchanges exactly the root's two outgoing ports; the
exterior boundaries and all other first ports stay fixed.
-/

namespace EllipsoidFitting.Graph
namespace FramedShape
open BipartiteShape

/-- An isomorphism changes the outgoing orientation at one prescribed target
square and preserves the first port at every other square. -/
structure SingleFlipIso {τ σ : FramedShape}
    (p : OutgoingAssignment τ) (q : OutgoingAssignment σ) (a : Fin σ.toShape.squares) where
  iso : Iso τ.toShape σ.toShape
  hit : ∀ b, iso.square b = a → iso.circle (p b).first = (q a).second
  miss : ∀ b, iso.square b ≠ a → iso.circle (p b).first = (q (iso.square b)).first

/-- Carry a flip in the left piece through an unchanged right piece. -/
def SingleFlipIso.joinLeft {τ τ' σ : FramedShape}
    {p : OutgoingAssignment τ} {p' : OutgoingAssignment τ'}
    (q : OutgoingAssignment σ) {a : Fin τ'.toShape.squares}
    (e : SingleFlipIso p p' a)
    (hτ : τ.toShape.BoundaryConnected) (hτ' : τ'.toShape.BoundaryConnected)
    (hσ : σ.toShape.BoundaryConnected) :
    SingleFlipIso (joinOutgoingAssignment τ σ p q hτ hσ)
      (joinOutgoingAssignment τ' σ p' q hτ' hσ) ((joinLeftEmbedding τ' σ).square a) where
  iso := joinCongrIso e.iso (Iso.refl _)
  hit b hb := by
    change joinCongrSquareFn e.iso (Iso.refl _) b = _ at hb
    change joinCongrCircleFn e.iso (Iso.refl _) _ = _
    rcases join_square_cover τ σ b with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [joinCongrSquare_left] at hb
      have hc := (joinLeftEmbedding τ' σ).square.injective hb
      rw [joinOutgoingAssignment_left_first, joinCongrCircle_left,
        e.hit c hc, joinOutgoingAssignment_left_second]
    · rw [joinCongrSquare_right] at hb
      exact False.elim ((HorizontalJoin.square_images_ne τ' σ a c) hb.symm)
  miss b hb := by
    change joinCongrSquareFn e.iso (Iso.refl _) b ≠ _ at hb
    change joinCongrCircleFn e.iso (Iso.refl _) _ =
      (joinOutgoingAssignment τ' σ p' q hτ' hσ (joinCongrSquareFn e.iso (Iso.refl _) b)).first
    rcases join_square_cover τ σ b with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · have hc : e.iso.square c ≠ a := by
        intro h
        apply hb
        exact (joinCongrSquare_left e.iso (Iso.refl _) c).trans
          (congrArg (joinLeftEmbedding τ' σ).square h)
      rw [joinOutgoingAssignment_left_first, joinCongrCircle_left, e.miss c hc,
        joinCongrSquare_left, joinOutgoingAssignment_left_first]
    · rw [joinOutgoingAssignment_right_first, joinCongrCircle_right,
        joinCongrSquare_right]
      exact (joinOutgoingAssignment_right_first τ' σ p' q hτ' hσ c).symm

/-- Carry a flip in the right piece through an unchanged left piece. -/
def SingleFlipIso.joinRight {τ σ σ' : FramedShape}
    (p : OutgoingAssignment τ) {q : OutgoingAssignment σ} {q' : OutgoingAssignment σ'}
    {a : Fin σ'.toShape.squares} (e : SingleFlipIso q q' a)
    (hτ : τ.toShape.BoundaryConnected) (hσ : σ.toShape.BoundaryConnected)
    (hσ' : σ'.toShape.BoundaryConnected) :
    SingleFlipIso (joinOutgoingAssignment τ σ p q hτ hσ)
      (joinOutgoingAssignment τ σ' p q' hτ hσ') ((joinRightEmbedding τ σ').square a) where
  iso := joinCongrIso (Iso.refl _) e.iso
  hit b hb := by
    change joinCongrSquareFn (Iso.refl _) e.iso b = _ at hb
    change joinCongrCircleFn (Iso.refl _) e.iso _ = _
    rcases join_square_cover τ σ b with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [joinCongrSquare_left] at hb
      exact False.elim ((HorizontalJoin.square_images_ne τ σ' c a) hb)
    · rw [joinCongrSquare_right] at hb
      have hc := (joinRightEmbedding τ σ').square.injective hb
      rw [joinOutgoingAssignment_right_first, joinCongrCircle_right,
        e.hit c hc, joinOutgoingAssignment_right_second]
  miss b hb := by
    change joinCongrSquareFn (Iso.refl _) e.iso b ≠ _ at hb
    change joinCongrCircleFn (Iso.refl _) e.iso _ =
      (joinOutgoingAssignment τ σ' p q' hτ hσ' (joinCongrSquareFn (Iso.refl _) e.iso b)).first
    rcases join_square_cover τ σ b with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [joinOutgoingAssignment_left_first, joinCongrCircle_left,
        joinCongrSquare_left]
      exact (joinOutgoingAssignment_left_first τ σ' p q' hτ hσ' c).symm
    · have hc : e.iso.square c ≠ a := by
        intro h
        apply hb
        exact (joinCongrSquare_right (Iso.refl _) e.iso c).trans
          (congrArg (joinRightEmbedding τ σ').square h)
      rw [joinOutgoingAssignment_right_first, joinCongrCircle_right, e.miss c hc,
        joinCongrSquare_right, joinOutgoingAssignment_right_first]

/-- A descendant flip does not change the new root orientation. -/
def SingleFlipIso.wrap {τ σ : FramedShape}
    {p : OutgoingAssignment τ} {q : OutgoingAssignment σ} {a : Fin σ.toShape.squares}
    (e : SingleFlipIso p q a) :
    SingleFlipIso (wrapOutgoingAssignment τ p) (wrapOutgoingAssignment σ q)
      (σ.wrapEmbedding.square a) where
  iso := wrapCongrIso e.iso
  hit b := by
    refine Fin.cases ?_ (fun c => ?_) b
    · intro h
      have hh := congrArg Fin.val h
      change 0 = (a : ℕ) + 1 at hh
      omega
    · intro h
      have hc : e.iso.square c = a := σ.wrapEmbedding.square.injective h
      change (wrapCongrIso e.iso).circle
        (τ.wrapEmbedding.circle (p c).first) =
          (wrapOutgoingAssignment σ q (σ.wrapEmbedding.square a)).second
      rw [wrapCongrIso_circle_old, e.hit c hc, wrapOutgoingAssignment_image_second]
  miss b := by
    refine Fin.cases ?_ (fun c => ?_) b
    · intro _
      change (wrapCongrIso e.iso).circle (τ.wrapEmbedding.circle τ.toShape.left) =
        σ.wrapEmbedding.circle σ.toShape.left
      rw [wrapCongrIso_circle_old, e.iso.left]
    · intro h
      have hc : e.iso.square c ≠ a := by
        intro he
        apply h
        exact congrArg σ.wrapEmbedding.square he
      change (wrapCongrIso e.iso).circle
        (τ.wrapEmbedding.circle (p c).first) =
          (wrapOutgoingAssignment σ q (σ.wrapEmbedding.square (e.iso.square c))).first
      rw [wrapCongrIso_circle_old, e.miss c hc, wrapOutgoingAssignment_image_first]

end FramedShape

namespace SquareTree
open BipartiteShape FramedShape

/-- Adding a fresh root converts reversal of its child chain into a flip
of that root's two outgoing circles. -/
noncomputable def rootFlipOfChainIso (t : SquareTree) (ts : List SquareTree)
    (u : SquareTree) (us : List SquareTree)
    (e : ReverseFirstPortIso (chainPorts (t :: ts)) (chainPorts (u :: us))) :
    SingleFlipIso (outgoingAssignment (.node (t :: ts))) (outgoingAssignment (.node (u :: us)))
      (SquareTree.node (u :: us)).root where
  iso := wrapReverseIso e.iso
  hit b hb := by
    have h : b = (SquareTree.node (t :: ts)).root := by
      apply (wrapReverseIso e.iso).square.injective
      exact hb
    subst b
    rw [outgoingAssignment_node, outgoingAssignment_node]
    exact wrapReverseIso_root_first e.iso
  miss a := by
    refine Fin.cases ?_ (fun b _ => ?_) a
    · intro h
      exact False.elim (h rfl)
    · change (wrapReverseIso e.iso).circle
        (outgoingAssignment (.node (t :: ts)) ((chainFrame (t :: ts)).wrapEmbedding.square b)).first =
        (outgoingAssignment (.node (u :: us))
          ((wrapReverseIso e.iso).square ((chainFrame (t :: ts)).wrapEmbedding.square b))).first
      exact (congrArg (wrapReverseIso e.iso).circle
        (outgoingAssignment_childChain_first t ts b)).trans
        ((wrapReverseIso_circle_old e.iso _).trans
          ((congrArg (chainFrame (u :: us)).wrapEmbedding.circle (e.first b)).trans
            (outgoingAssignment_childChain_first u us (e.iso.square b)).symm))

/-- Reversing a terminal's ordered child list gives an explicit isomorphism
that exchanges only that terminal's outgoing orientation, including the
degenerate repeated port of a leaf. -/
noncomputable def rootSingleFlip (ts : List SquareTree) :
    SingleFlipIso (outgoingAssignment (.node ts.reverse)) (outgoingAssignment (.node ts))
      (SquareTree.node ts).root := by
  cases ts with
  | nil =>
    change SingleFlipIso (outgoingAssignment (.node [])) (outgoingAssignment (.node []))
      (SquareTree.node []).root
    have hroot (a : Fin (SquareTree.node []).encode.toShape.squares) :
        a = (SquareTree.node []).root := by
      apply Fin.ext
      have hb : (a : ℕ) < 1 := a.isLt
      change (a : ℕ) = 0
      omega
    refine ⟨Iso.refl _, fun a _ => ?_, fun a ha => False.elim (ha (hroot a))⟩
    rw [hroot a]
    simp only [outgoingAssignment_node]
    rfl
  | cons t ts =>
    have e := (chainReverseFirstPortIso (t :: ts) (by simp)).reverseSymm
    cases h : (t :: ts).reverse with
    | nil => simp at h
    | cons u us =>
      have e' : ReverseFirstPortIso (chainPorts (u :: us)) (chainPorts (t :: ts)) := by
        exact h ▸ e
      simpa only [h] using rootFlipOfChainIso u us t ts e'

end SquareTree
end EllipsoidFitting.Graph

end

/-! ## `orbit_equality` -/

section

/-!
# Orientation surjectivity, exact orbit count and coefficient constancy

A local reversal at any square of an ordered realization changes exactly the
outgoing port at that square and stays in the local-reorientation class
(`exists_singleFlip`). Filling one coordinate at a time, every intrinsic
outgoing-orientation profile of a fixed graph is realized by a locally
reoriented ordered tree (`Realization.profile_surjective_reoriented`).
Combined with reconstruction, every graph-isomorphism fiber is exactly one
local-reorientation class (`Realization.reoriented_of_same_graph`).

Consequently the hereditary retained coefficient is constant on proper
isomorphism fibers, and the orbit bound of `OrbitCount` becomes an equality for
proper families closed under graph isomorphism, including the terminal
Hermite-two factor.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph
open Quantitative BipartiteShape

/-- On a finite set of coordinates, a nonempty family closed under changing
one coordinate realizes every profile. The coordinates may have different
types, as for the intrinsic outgoing-circle choices of different squares. -/
theorem surjective_of_coordinate_updates {α X : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} (profile : X → ∀ a, β a) (initial : X)
    (hupdate : ∀ x a (b : β a), ∃ y, profile y = Function.update (profile x) a b) :
    Function.Surjective profile := by
  classical
  intro target
  have hfill (s : Finset α) : ∃ x, ∀ a ∈ s, profile x a = target a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨initial, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy⟩ := hupdate x a (target a)
      refine ⟨y, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rw [hy, Function.update_self]
      · have hba : b ≠ a := by intro h; subst b; exact ha hb
        rw [hy, Function.update_of_ne hba]
        exact hx b hb
  obtain ⟨x, hx⟩ := hfill Finset.univ
  exact ⟨x, funext (fun a => hx a (Finset.mem_univ a))⟩

namespace SquareTree
open FramedShape

/-! ### Transport of individual outgoing orientations -/

/-- Change the ordered realization while retaining its ambient graph. -/
def Realization.precompose {G : BipartiteShape} (r : Realization G) (u : SquareTree)
    (e : Iso u.encode.toShape r.1.encode.toShape) : Realization G :=
  ⟨u, e.trans r.2⟩

theorem Realization.precompose_firstPorts {G : BipartiteShape}
    (r : Realization G) (u : SquareTree) (e : Iso u.encode.toShape r.1.encode.toShape)
    (a : Fin u.encode.toShape.squares) :
    (r.precompose u e).firstPorts (r.2.square (e.square a)) =
      r.2.circle (e.circle (outgoingAssignment u a).first) := by
  change r.2.circle (e.circle
    (outgoingAssignment u ((e.square.trans r.2.square).symm
      ((e.square.trans r.2.square) a))).first) = _
  rw [Equiv.symm_apply_apply]

/-- Precomposing with an isomorphism that sends the first port at square `a` to
its second port, and preserves every other first port, changes exactly the
coordinate `r.2.square a` of the ambient first-port profile. -/
theorem Realization.precompose_single_flip {G : BipartiteShape}
    (r : Realization G) (u : SquareTree) (e : Iso u.encode.toShape r.1.encode.toShape)
    (a : Fin r.1.encode.toShape.squares)
    (hfirst : ∀ b, e.square b = a → e.circle (outgoingAssignment u b).first =
      (outgoingAssignment r.1 a).second)
    (hother : ∀ b, e.square b ≠ a → e.circle (outgoingAssignment u b).first =
      (outgoingAssignment r.1 (e.square b)).first) :
    (r.precompose u e).firstPorts = Function.update r.firstPorts
      (r.2.square a) (r.2.circle (outgoingAssignment r.1 a).second) := by
  funext c
  obtain ⟨b, rfl⟩ := (e.square.trans r.2.square).surjective c
  change (r.precompose u e).firstPorts (r.2.square (e.square b)) = _
  rw [Realization.precompose_firstPorts]
  simp only [Equiv.trans_apply]
  by_cases hb : e.square b = a
  · rw [hb, Function.update_self, hfirst b hb]
  · have hne : r.2.square (e.square b) ≠ r.2.square a :=
      fun h => hb (r.2.square.injective h)
    rw [Function.update_of_ne hne, hother b hb]
    change r.2.circle (outgoingAssignment r.1 (e.square b)).first =
      r.2.circle (outgoingAssignment r.1
        (r.2.square.symm (r.2.square (e.square b)))).first
    rw [Equiv.symm_apply_apply]

/-! ### Every intrinsic outgoing orientation is realized by a proper cactus -/

private theorem reoriented_list_refl (ts : List SquareTree) : List.Forall₂ Reoriented ts ts := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih => exact .cons (.refl t) ih

/-- A flip in one child is transported through its whole horizontal chain. -/
theorem chain_exists_singleFlip (ts : List SquareTree) (hne : ts ≠ [])
    (ht : ∀ t ∈ ts, ∀ a : Fin t.encode.toShape.squares,
      ∃ u, Reoriented u t ∧ Nonempty (SingleFlipIso (outgoingAssignment u) (outgoingAssignment t) a))
    (a : Fin (chainFrame ts).toShape.squares) :
    ∃ us, us ≠ [] ∧ List.Forall₂ Reoriented us ts ∧
      Nonempty (SingleFlipIso (chainPorts us) (chainPorts ts) a) := by
  match ts with
  | [] => exact False.elim (hne rfl)
  | [t] =>
    obtain ⟨u, hu, ⟨e⟩⟩ := ht t (by simp) a
    exact ⟨[u], by simp, .cons hu .nil, ⟨e⟩⟩
  | t :: v :: ts =>
    rcases join_square_cover t.encode (chainFrame (v :: ts)) a with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨u, hu, ⟨e⟩⟩ := ht t (by simp) b
      exact ⟨u :: v :: ts, by simp, .cons hu (reoriented_list_refl _),
        ⟨e.joinLeft (chainPorts (v :: ts)) (encode_boundaryConnected u)
          (encode_boundaryConnected t) (chainFrame_boundaryConnected _ (by simp))⟩⟩
    · obtain ⟨us, hus, hrel, ⟨e⟩⟩ := chain_exists_singleFlip (v :: ts) (by simp)
        (fun u hu => ht u (List.mem_cons_of_mem _ hu)) b
      cases us with
      | nil => exact False.elim (hus rfl)
      | cons u us =>
        exact ⟨t :: u :: us, by simp, .cons (.refl t) hrel,
          ⟨e.joinRight (outgoingAssignment t) (encode_boundaryConnected t)
            (chainFrame_boundaryConnected _ (by simp))
            (chainFrame_boundaryConnected _ (by simp))⟩⟩
termination_by ts.length

/-- At any actual square vertex, a local reversal changes exactly that
outgoing port and preserves the reorientation class of the ordered tree.

Paper: Quantitative-sharpening note §6: automorphisms and derivation fibers. -/
theorem exists_singleFlip (t : SquareTree) (a : Fin t.encode.toShape.squares) :
    ∃ u, Reoriented u t ∧ Nonempty (SingleFlipIso (outgoingAssignment u) (outgoingAssignment t) a) := by
  match t with
  | .node ts =>
    by_cases ha : a = (SquareTree.node ts).root
    · subst a
      exact ⟨.node ts.reverse, .reverse ts, ⟨rootSingleFlip ts⟩⟩
    · cases ts with
      | nil =>
        apply False.elim
        apply ha
        apply Fin.ext
        have h : (a : ℕ) < 1 := a.isLt
        change (a : ℕ) = 0
        omega
      | cons v ts =>
        have ha0 : (a : ℕ) ≠ 0 := by
          intro h
          apply ha
          exact Fin.ext h
        let b : Fin (chainFrame (v :: ts)).toShape.squares := ⟨(a : ℕ) - 1, by
          have h := a.isLt
          change (a : ℕ) < (chainFrame (v :: ts)).squares + 1 at h
          change (a : ℕ) - 1 < (chainFrame (v :: ts)).squares
          omega⟩
        have hab : (chainFrame (v :: ts)).wrapEmbedding.square b = a := by
          apply Fin.ext
          change (a : ℕ) - 1 + 1 = (a : ℕ)
          omega
        obtain ⟨us, hus, hrel, ⟨e⟩⟩ := chain_exists_singleFlip (v :: ts) (by simp)
          (fun u hu c => exists_singleFlip u c) b
        cases us with
        | nil => exact False.elim (hus rfl)
        | cons u us =>
          refine ⟨.node (u :: us), .node hrel, ⟨?_⟩⟩
          rw [← hab]
          simpa only [outgoingAssignment_node, terminalOutgoingAssignment, chainPorts,
            chainFrame, encode, encodeList, FramedShape.terminal] using e.wrap
termination_by t.size
decreasing_by
  subst_vars
  exact size_lt_parent hu

/-- The second outgoing port induced by an ordered realization. -/
def Realization.secondPorts {G : BipartiteShape} (r : Realization G) :
    Fin G.squares → Fin G.circles := fun a =>
  r.2.circle (outgoingAssignment r.1 (r.2.square.symm a)).second

/-- Any intrinsic choice is one of the two ports transported by any realization. -/
theorem Realization.choice_eq_first_or_second {G : BipartiteShape} (r : Realization G)
    (p : ∀ a, OutgoingPair G a) (a : Fin G.squares) (c : (p a).Choice) :
    c.val = r.firstPorts a ∨ c.val = r.secondPorts a := by
  let e := PieceEmbedding.ofIso r.2
  let b := r.2.square.symm a
  let q := e.toEmbedding.mapOutgoingPair e.rowSurjective b (e.exterior_iff b)
    (outgoingAssignment r.1 b)
  have hab : r.2.square b = a := r.2.square.apply_symm_apply a
  have hc : c.val = (p (r.2.square b)).first ∨ c.val = (p (r.2.square b)).second := by
    rcases c.property with hc | hc
    · exact Or.inl (hc.trans (congrArg (fun z => (p z).first) hab).symm)
    · exact Or.inr (hc.trans (congrArg (fun z => (p z).second) hab).symm)
  exact (q.outside_iff c.val).mp ((p (r.2.square b)).outside_iff c.val |>.mpr hc)

/-- Every profile is realized while retaining the local-reversal class of
any prescribed initial ordered realization.

Paper: Quantitative-sharpening note §6: automorphisms and derivation fibers. -/
theorem Realization.profile_surjective_reoriented {G : BipartiteShape}
    (p : ∀ a, OutgoingPair G a) (initial : Realization G) :
    ∀ target : OutgoingProfile p,
      ∃ r : Realization G, Reoriented r.1 initial.1 ∧ r.profile p = target := by
  classical
  let X := {r : Realization G // Reoriented r.1 initial.1}
  let f : X → OutgoingProfile p := fun x => x.val.profile p
  have hsurj : Function.Surjective f := by
    apply surjective_of_coordinate_updates f ⟨initial, .refl _⟩
    intro x a c
    by_cases hc : c.val = x.val.firstPorts a
    · refine ⟨x, ?_⟩
      symm
      apply Function.update_eq_self_iff.mpr
      exact Subtype.ext hc
    · have hc₂ : c.val = x.val.secondPorts a :=
        (x.val.choice_eq_first_or_second p a c).resolve_left hc
      let b := x.val.2.square.symm a
      obtain ⟨u, hu, ⟨e⟩⟩ := exists_singleFlip x.val.1 b
      let y : X := ⟨x.val.precompose u e.iso, hu.trans x.property⟩
      refine ⟨y, ?_⟩
      have hh := x.val.precompose_single_flip u e.iso b e.hit e.miss
      have hab : x.val.2.square b = a := x.val.2.square.apply_symm_apply a
      change y.val.firstPorts = Function.update x.val.firstPorts
        (x.val.2.square b) (x.val.secondPorts a) at hh
      rw [hab, ← hc₂] at hh
      funext z
      apply Subtype.ext
      by_cases hz : z = a
      · subst z
        simpa only [f, Realization.profile, Function.update_self] using congrFun hh a
      · simpa only [f, Realization.profile, Function.update_of_ne hz] using congrFun hh z
  intro target
  obtain ⟨x, hx⟩ := hsurj target
  exact ⟨x.val, x.property, hx⟩

/-- Combined with reconstruction, surjectivity proves that every graph
isomorphism fiber consists precisely of locally reoriented ordered trees.

Paper: Quantitative-sharpening note §6: automorphisms and derivation fibers. -/
theorem Realization.reoriented_of_same_graph {G : BipartiteShape}
    (hcol : G.H1NeighborsUnique) (hp : G.ParentPairs) (p : ∀ a, OutgoingPair G a)
    (r s : Realization G) : Reoriented r.1 s.1 := by
  obtain ⟨u, hu, he⟩ := Realization.profile_surjective_reoriented p s (r.profile p)
  have hur : u = r := Realization.profile_injective hcol hp p he
  exact hur ▸ hu

/-! ### Every ordered realization comes from a proper derivation -/

private theorem cast_iso_surjective {τ σ : FramedShape} {G : BipartiteShape}
    (h : τ = σ) : Function.Surjective (fun e : Iso τ.toShape G => h ▸ e) := by
  cases h
  exact fun e => ⟨e, rfl⟩

private theorem realizationOfDerivation_lift {G : BipartiteShape}
    (t : DerivationTree) (u : SquareTree) (h : expand t = u) (e : Iso u.encode.toShape G) :
    ∃ f : Iso (Cactus.encode t).toShape G, realizationOfDerivation t f = ⟨u, e⟩ := by
  subst u
  obtain ⟨f, hf⟩ := cast_iso_surjective (G := G) (encode_expand t).symm e
  exact ⟨f, congrArg (Sigma.mk (expand t)) hf⟩

/-- Every ordered realization has its unique proper path-compressed derivation. -/
theorem realizationOfDerivation_surjective {G : BipartiteShape} (r : Realization G) :
    ∃ t : DerivationTree, Cactus.Proper t ∧
      ∃ e : Iso (Cactus.encode t).toShape G, realizationOfDerivation t e = r := by
  obtain ⟨e, he⟩ := realizationOfDerivation_lift r.1.compress r.1 (expand_compress r.1) r.2
  exact ⟨r.1.compress, compress_proper _, e, he⟩

end SquareTree

namespace Cactus

/-- The hereditary retained coefficient is constant on every proper
isomorphism fiber.

Paper: Quantitative-sharpening note §6: automorphisms and derivation fibers. -/
theorem retainedCoefficient_eq_of_iso {t u : DerivationTree} (ht : Proper t) (hu : Proper u)
    (e : Iso (encode t).toShape (encode u).toShape) (b : ℕ → ℝ) (L D S : ℕ) :
    ProperRecursion.retainedCoefficient b L D S t =
      ProperRecursion.retainedCoefficient b L D S u := by
  have h := SquareTree.Realization.reoriented_of_same_graph
    (encode_h1NeighborsUnique u) (encode_parentPairs u) (outgoingAssignment u)
    (SquareTree.realizationOfDerivation t e)
    (SquareTree.realizationOfDerivation u (Iso.refl _))
  have he := h.retainedCoefficient_eq b L D S
  change ProperRecursion.retainedCoefficient b L D S (SquareTree.compress (SquareTree.expand t)) =
    ProperRecursion.retainedCoefficient b L D S (SquareTree.compress (SquareTree.expand u)) at he
  simpa only [SquareTree.compress_expand t ht, SquareTree.compress_expand u hu] using he

/-- If a finite proper family contains the whole isomorphism fiber, the
orientation count is exact, including the terminal Hermite-two factor. -/
theorem proper_family_iso_count_eq {α : Type*} [Fintype α]
    (t : DerivationTree) (f : α → DerivationTree) (hf : Function.Injective f)
    (hp : ∀ a, Proper (f a))
    (hfull : ∀ u, Proper u → Nonempty (Iso (encode u).toShape (encode t).toShape) →
      ∃ a, f a = u) :
    (∑ a, Fintype.card (Iso (encode (f a)).toShape (encode t).toShape)) *
      2 ^ t.leafCount = 2 ^ t.cost := by
  let p := outgoingAssignment t
  let g := fun v : Σ a, Iso (encode (f a)).toShape (encode t).toShape =>
    SquareTree.realizationOfDerivation (f v.1) v.2
  have hg : Function.Surjective g := by
    intro r
    obtain ⟨u, hu, e, he⟩ := SquareTree.realizationOfDerivation_surjective r
    obtain ⟨a, ha⟩ := hfull u hu ⟨e⟩
    subst u
    exact ⟨⟨a, e⟩, he⟩
  have hbi : Function.Bijective (SquareTree.Realization.profile p ∘ g) := by
    refine ⟨(SquareTree.Realization.profile_injective (encode_h1NeighborsUnique t)
      (encode_parentPairs t) p).comp
        (SquareTree.realizationOfDerivation_injective f hf hp), fun x => ?_⟩
    obtain ⟨r, _, hr⟩ := SquareTree.Realization.profile_surjective_reoriented p
      (SquareTree.realizationOfDerivation t (Iso.refl _)) x
    obtain ⟨v, rfl⟩ := hg r
    exact ⟨v, hr⟩
  have hc := Fintype.card_congr (Equiv.ofBijective _ hbi)
  rw [Fintype.card_sigma] at hc
  rw [hc]
  exact card_outgoingProfile_mul_leaf_factor t p

/-- Exact finite row sum for a family closed under proper graph isomorphism.

Paper: Quantitative-sharpening note §6: automorphisms and derivation fibers. -/
theorem proper_finset_iso_row_eq (t : DerivationTree) (s : Finset DerivationTree)
    (hs : ∀ u ∈ s, Proper u)
    (hfull : ∀ u, Proper u → Nonempty (Iso (encode t).toShape (encode u).toShape) → u ∈ s) :
    (∑ u ∈ s, Fintype.card (Iso (encode t).toShape (encode u).toShape) *
      2 ^ t.leafCount) = 2 ^ t.cost := by
  have h := proper_family_iso_count_eq t (fun u : s => (u : DerivationTree))
    Subtype.val_injective (fun u => hs u u.property) (fun u hu ⟨e⟩ =>
      ⟨⟨u, hfull u hu ⟨e.symm⟩⟩, rfl⟩)
  rw [Finset.sum_coe_sort s (fun u => Fintype.card (Iso (encode u).toShape (encode t).toShape)),
    Finset.sum_mul] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro u _
  rw [Iso.card_comm]

end Cactus
end EllipsoidFitting.Graph

end
