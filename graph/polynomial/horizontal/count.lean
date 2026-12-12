import graph.component.exploration
import graph.critical.repeated_circle_completion
import graph.embedded_chain
import graph.clean.block_inverse_payload
import graph.sharpened_truncation
import graph.backtrack_leading_covariance

/-!
# Count

This module collects the following parts, each in its own section:

- `count_closed_piece`: Orientation of a complete encoded descendant inside an actual Wick partner
- `count_child_iso`: The matched closed piece at a prescribed target child
- `count_piece_factor`: Exact Wick contraction of an embedded two-block descendant
- `count_child_sum`: Paired child summation with the two hosts' actual size cutoffs
-/

/-! ## `count_closed_piece` -/

section

/-! # Orientation of a complete encoded descendant inside an actual Wick partner

Each internal circle exhausts its partner's column degree and every square
exhausts its partner's row degree. The image of the interior therefore cannot
reach a target boundary without crossing a source boundary. -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph
open BipartiteShape

private theorem saturated_image {A B : Type*} [Fintype A] [Fintype B]
    (f : A ↪ B) (w : B → ℕ) : (∑ b, w b) ≤ (∑ a, w (f a)) →
    ∀ b, w b ≠ 0 → ∃ a, f a = b := by
  classical
  intro h b hb
  by_contra hm
  have hnot : b ∉ Finset.univ.map f := by simpa using hm
  have hs := Finset.sum_le_sum_of_subset (s := insert b (Finset.univ.map f))
    (t := Finset.univ) (f := w) (Finset.subset_univ _)
  rw [Finset.sum_insert hnot, Finset.sum_map] at hs
  omega

private theorem tree_column (t : SquareTree) (c : Fin t.encode.toShape.circles) :
    (∑ a, t.encode.toShape.index a c) =
      if c = t.encode.toShape.left ∨ c = t.encode.toShape.right then 1 else 2 := by
  revert c
  rw [← SquareTree.encode_compress]
  exact OriginalEstimatesProof.CorePhysical.encoded_circle_column_sum (fun _ : Fin 1 => t.compress) 0

private theorem tree_row (t : SquareTree) (a : Fin t.encode.toShape.squares) :
    (∑ c, t.encode.toShape.index a c) = 4 := by
  revert a
  rw [← SquareTree.encode_compress]
  exact Cactus.encode_row_sum t.compress

private theorem embedding_row_full {t u : SquareTree}
    (e : Embedding t.encode.toShape u.encode.toShape) : e.RowSurjective := by
  intro a
  apply saturated_image e.circle
  simp_rw [e.edge]
  rw [tree_row, tree_row]

theorem SquareTree.embedding_internal_column {t u : SquareTree}
    (e : Embedding t.encode.toShape u.encode.toShape) (c : Fin t.encode.toShape.circles)
    (hc : ¬(c = t.encode.toShape.left ∨ c = t.encode.toShape.right)) :
    (¬(e.circle c = u.encode.toShape.left ∨ e.circle c = u.encode.toShape.right)) ∧
    ∀ b, u.encode.toShape.index b (e.circle c) ≠ 0 → ∃ a, e.square a = b := by
  classical
  have hi : (∑ a, u.encode.toShape.index (e.square a) (e.circle c)) = 2 := by
    simp_rw [e.edge]
    rw [tree_column, ite_eq_right hc]
  have htotal := tree_column u (e.circle c)
  have hle := Finset.sum_le_sum_of_subset (s := Finset.univ.map e.square)
    (t := Finset.univ) (f := fun b => u.encode.toShape.index b (e.circle c)) (Finset.subset_univ _)
  rw [Finset.sum_map] at hle
  change (∑ a, u.encode.toShape.index (e.square a) (e.circle c)) ≤ _ at hle
  rw [hi, htotal] at hle
  split_ifs at hle with h
  · omega
  · exact ⟨h, saturated_image _ _ (by rw [hi, htotal, ite_eq_right h])⟩

/-- The interior component on the far side of a deleted source square cannot
leak through unmapped target vertices or contain either target boundary. -/
theorem SquareTree.embedding_exterior_reflect {t u : SquareTree}
    (e : Embedding t.encode.toShape u.encode.toShape) (a : Fin t.encode.toShape.squares)
    (x : t.encode.toShape.Vertex) :
    u.encode.toShape.ExteriorVertex (e.square a) (e.vertexEmbedding x) →
      t.encode.toShape.ExteriorVertex a x := by
  classical
  let P (z : u.encode.toShape.Vertex) : Prop :=
    ∃ x : t.encode.toShape.Vertex, e.vertexEmbedding x = z ∧ ¬t.encode.toShape.ExteriorVertex a x
  have hint (c : Fin t.encode.toShape.circles) (hc : ¬t.encode.toShape.ExteriorVertex a (.inr c)) :
      ¬(c = t.encode.toShape.left ∨ c = t.encode.toShape.right) := by
    rintro (rfl | rfl)
    · exact hc (Or.inl .refl)
    · exact hc (Or.inr .refl)
  have hclosed (z w : u.encode.toShape.Vertex)
      (hs : u.encode.toShape.AvoidStep (.inl (e.square a)) z w) (hz : P z) : P w := by
    obtain ⟨v, rfl, hv⟩ := hz
    have hex : ∃ y, e.vertexEmbedding y = w := by
      cases v with
      | inl b =>
        cases w with
        | inl c => exact False.elim hs.2.2
        | inr c =>
          obtain ⟨q,hq⟩ := embedding_row_full e b c hs.2.2
          exact ⟨.inr q, congrArg Sum.inr hq⟩
      | inr c =>
        cases w with
        | inr q => exact False.elim hs.2.2
        | inl b =>
          obtain ⟨q,hq⟩ := (SquareTree.embedding_internal_column e c (hint c hv)).2 b hs.2.2
          exact ⟨.inl q, congrArg Sum.inl hq⟩
    obtain ⟨y,rfl⟩ := hex
    have hs' : t.encode.toShape.AvoidStep (.inl a) v y :=
      ⟨fun hh => hs.1 (congrArg e.vertexEmbedding hh),
       fun hh => hs.2.1 (congrArg e.vertexEmbedding hh), (e.adjacent_iff _ _).mp hs.2.2⟩
    exact ⟨y, rfl, fun hy => hv ((ExteriorVertex.step_iff hs').mpr hy)⟩
  have hboundary (c : Fin u.encode.toShape.circles)
      (hc : c = u.encode.toShape.left ∨ c = u.encode.toShape.right) : ¬P (.inr c) := by
    rintro ⟨v,hv,hx⟩
    cases v with
    | inl b => cases hv
    | inr q =>
      have hq : e.circle q = c := Sum.inr.inj hv
      exact (SquareTree.embedding_internal_column e q (hint q hx)).1 (hq ▸ hc)
  intro hx
  by_contra hn
  have hP : P (e.vertexEmbedding x) := ⟨x, rfl, hn⟩
  have heq (z w) (hs : u.encode.toShape.AvoidStep (.inl (e.square a)) z w) :
      P z ↔ P w := ⟨hclosed z w hs, hclosed w z hs.symm⟩
  rcases hx with hl | hr
  · exact hboundary _ (Or.inl rfl) ((hl.partition P heq).mpr hP)
  · exact hboundary _ (Or.inr rfl) ((hr.partition P heq).mpr hP)

private theorem tree_parents (t : SquareTree) : t.encode.toShape.ParentPairs := by
  rw [← SquareTree.encode_compress]
  exact Cactus.encode_parentPairs t.compress

private theorem embedding_exterior_neighbor {t u : SquareTree}
    (e : Embedding t.encode.toShape u.encode.toShape) (a : Fin t.encode.toShape.squares)
    (c : Fin t.encode.toShape.circles) (hc : t.encode.toShape.index a c ≠ 0)
    (he : t.encode.toShape.ExteriorVertex a (.inr c)) :
    u.encode.toShape.ExteriorVertex (e.square a) (.inr (e.circle c)) := by
  classical
  obtain ⟨l,r,hlr,_,_,hp⟩ := tree_parents t a
  obtain ⟨L,R,hLR,_,_,hP⟩ := tree_parents u (e.square a)
  have hpre (C : Fin u.encode.toShape.circles) (hC : C = L ∨ C = R) :
      C = e.circle l ∨ C = e.circle r := by
    have hh := (hP C).mpr hC
    obtain ⟨d,rfl⟩ := embedding_row_full e a C hh.1
    have hd := (hp d).mp ⟨by simpa only [e.edge] using hh.1,
      SquareTree.embedding_exterior_reflect e a (.inr d) hh.2⟩
    exact hd.imp (congrArg e.circle) (congrArg e.circle)
  have hboth : e.circle c = L ∨ e.circle c = R := by
    have hc' := (hp c).mp ⟨hc,he⟩
    rcases hpre L (Or.inl rfl) with hL | hL <;>
      rcases hpre R (Or.inr rfl) with hR | hR
    · exact False.elim (hLR (hL.trans hR.symm))
    · exact hc'.imp (fun hh => (congrArg e.circle hh).trans hL.symm)
        (fun hh => (congrArg e.circle hh).trans hR.symm)
    · exact (hc'.imp (fun hh => (congrArg e.circle hh).trans hR.symm)
        (fun hh => (congrArg e.circle hh).trans hL.symm)).symm
    · exact False.elim (hLR (hL.trans hR.symm))
  exact ((hP _).mpr hboth).2

/-- Any induced embedding of an entire encoded tree into another encoded tree
automatically preserves the distinguished exterior at every square. -/
noncomputable def SquareTree.pieceOfEmbedding {t u : SquareTree}
    (e : Embedding t.encode.toShape u.encode.toShape) :
    PieceEmbedding t.encode.toShape u.encode.toShape where
  toEmbedding := e
  rowSurjective := embedding_row_full e
  exterior_iff := by
    intro a x
    refine ⟨SquareTree.embedding_exterior_reflect e a x, ?_⟩
    apply e.exteriorVertex_map
    all_goals
      by_cases ha : a = t.root
      · subst a
        first
        | exact embedding_exterior_neighbor e t.root _ (by rw [t.root_parentPartners.2.1]; decide) (Or.inl .refl)
        | exact embedding_exterior_neighbor e t.root _ (by rw [t.root_parentPartners.2.2.1]; decide) (Or.inr .refl)
      · have hl : t.encode.toShape.AvoidStep (.inl a) (.inr t.encode.toShape.left) (.inl t.root) :=
          ⟨(fun h => nomatch h), fun h => ha (Sum.inl.inj h).symm, by
            change t.encode.toShape.index t.root t.encode.toShape.left ≠ 0
            rw [t.root_parentPartners.2.1]; decide⟩
        have hr : t.encode.toShape.AvoidStep (.inl a) (.inl t.root) (.inr t.encode.toShape.right) :=
          ⟨fun h => ha (Sum.inl.inj h).symm, (fun h => nomatch h), by
            change t.encode.toShape.index t.root t.encode.toShape.right ≠ 0
            rw [t.root_parentPartners.2.2.1]; decide⟩
        have hlr := e.reachAvoid_map ((Relation.ReflTransGen.single hl).tail hr)
        obtain ⟨l,r,_,_,_,hp⟩ := tree_parents t a
        have he := (hp l).mpr (Or.inl rfl)
        have htarget := embedding_exterior_neighbor e a l he.1 he.2
        rcases he.2 with h | h
        · have hleft := htarget.append (e.reachAvoid_map h.symm)
          first | exact hleft | exact hleft.append hlr
        · have hright := htarget.append (e.reachAvoid_map h.symm)
          first | exact hright | exact hright.append hlr.symm

namespace OriginalEstimatesProof

/-- A complete piece in block `i` whose square classes all have the exclusive
partner `j` occurs in `j` with its original quotient labels on *all* vertices
and its exterior side preserved at every square. Its circles can occur in
additional blocks, including either boundary circle. -/
theorem paired_descendant_embedding {k : ℕ} (ts : Fin k → SquareTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (ts i).encode.toShape)) (h : overlapMoment d p ≠ 0)
    {i j : Fin k} (hij : i ≠ j) (t : SquareTree)
    (src : Embedding t.encode.toShape (ts i).encode.toShape)
    (hp : ∀ a, appearanceBlocks p.square Sigma.fst
      (Quotient.mk p.square ⟨i,src.square a⟩) = {i,j}) :
    ∃ dst : PieceEmbedding t.encode.toShape (ts j).encode.toShape,
      (∀ a, Quotient.mk p.square ⟨j,dst.square a⟩ = Quotient.mk p.square ⟨i,src.square a⟩) ∧
      (∀ c, Quotient.mk p.circle ⟨j,dst.circle c⟩ = Quotient.mk p.circle ⟨i,src.circle c⟩) := by
  classical
  have hidx (q : Fin k) : ∀ a c, (ts q).encode.toShape.index a c ≤ 2 := by
    rw [← SquareTree.encode_compress]
    exact Cactus.encode_index_le_two _
  have ha (a) := square_partner_exists_of_appearance_pair p i j (src.square a) (hp a)
  let A := fun a => (ha a).choose
  have hA (a) : Quotient.mk p.square ⟨j,A a⟩ = Quotient.mk p.square ⟨i,src.square a⟩ :=
    (ha a).choose_spec.1
  have hex (c : Fin t.encode.toShape.circles) : ∃ a, 0 < t.encode.toShape.index a c := by
    by_contra! hzero
    have hz : (∑ a, t.encode.toShape.index a c) = 0 :=
      Finset.sum_eq_zero (fun a _ => Nat.le_zero.mp (hzero a))
    rw [tree_column] at hz
    split_ifs at hz
  have hc (c : Fin t.encode.toShape.circles) : ∃ c' : Fin (ts j).encode.toShape.circles,
      Quotient.mk p.circle ⟨j,c'⟩ = Quotient.mk p.circle ⟨i,src.circle c⟩ := by
    obtain ⟨a,ha⟩ := hex c
    obtain ⟨c',hc',_⟩ := twoBlock_square_incidence_partner d p hidx h i j hij
      (src.square a) (A a) (hA a)
      (square_class_exclusive_of_appearance_pair p i j _ (hp a))
      (src.circle c) (by rwa [src.edge])
    exact ⟨c',hc'⟩
  let C := fun c => (hc c).choose
  have hC (c) : Quotient.mk p.circle ⟨j,C c⟩ = Quotient.mk p.circle ⟨i,src.circle c⟩ :=
    (hc c).choose_spec
  have hiA : Function.Injective A := by
    intro a b hab
    apply src.square.injective
    apply p.square_injective i
    apply Quotient.exact
    exact (hA a).symm.trans ((congrArg (fun z => Quotient.mk p.square ⟨j,z⟩) hab).trans (hA b))
  have hiC : Function.Injective C := by
    intro c q hcq
    apply src.circle.injective
    apply p.circle_injective i
    apply Quotient.exact
    exact (hC c).symm.trans ((congrArg (fun z => Quotient.mk p.circle ⟨j,z⟩) hcq).trans (hC q))
  let e : Embedding t.encode.toShape (ts j).encode.toShape :=
    { square := ⟨A, hiA⟩, circle := ⟨C, hiC⟩, edge := fun a c =>
        (twoBlock_coordinate_index_eq d p hidx h i j hij (src.square a) (src.circle c)
          (A a) (C c) (hA a) (hC c) (fun q b _ hb _ =>
            square_class_exclusive_of_appearance_pair p i j _ (hp a) q b hb)).symm.trans
          (src.edge a c) }
  exact ⟨SquareTree.pieceOfEmbedding e, hA, hC⟩

/-- Every actual Wick choice on the matched rows carries parent slots to
parent slots and descendant slots to descendant slots, even at the attachment
row, and including both ordinals of a repeated Hermite slot. -/
theorem paired_descendant_wick_exterior {k : ℕ} (ts : Fin k → SquareTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (ts i).encode.toShape)) (h : overlapMoment d p ≠ 0)
    {i j : Fin k} (hij : i ≠ j) (t : SquareTree)
    (src : PieceEmbedding t.encode.toShape (ts i).encode.toShape)
    (hp : ∀ a, appearanceBlocks p.square Sigma.fst
      (Quotient.mk p.square ⟨i,src.square a⟩) = {i,j}) :
    ∃ (dst : PieceEmbedding t.encode.toShape (ts j).encode.toShape)
      (hs : ∀ a, Quotient.mk p.square ⟨j,dst.square a⟩ = Quotient.mk p.square ⟨i,src.square a⟩),
      (∀ c, Quotient.mk p.circle ⟨j,dst.circle c⟩ = Quotient.mk p.circle ⟨i,src.circle c⟩) ∧
      ∀ a (W : RegularSquareWickChoices p i (src.square a))
        (s : (ts i).encode.toShape.RowSlot (src.square a)),
        let mate := (regularSquareWickEquiv p i j hij (src.square a) (dst.square a) (hs a)
          (square_class_exclusive_of_appearance_pair p i j _ (hp a)) W).val s
        (ts j).encode.toShape.ExteriorVertex (dst.square a) (.inr mate.1) ↔
          (ts i).encode.toShape.ExteriorVertex (src.square a) (.inr s.1) := by
  obtain ⟨dst,hA,hC⟩ := paired_descendant_embedding ts d p h hij t src.toEmbedding hp
  refine ⟨dst,hA,hC,?_⟩
  intro a W s
  let f := regularSquareWickEquiv p i j hij (src.square a) (dst.square a) (hA a)
    (square_class_exclusive_of_appearance_pair p i j _ (hp a)) W
  change (ts j).encode.toShape.ExteriorVertex (dst.square a) (.inr (f.val s).1) ↔ _
  have hpos : (ts i).encode.toShape.index (src.square a) s.1 ≠ 0 :=
    Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) s.2.isLt)
  obtain ⟨c,hc⟩ := src.rowSurjective _ _ hpos
  have hm : (f.val s).1 = dst.circle c := by
    apply p.circle_injective j
    apply Quotient.exact
    exact (f.property s).trans ((congrArg (fun z => Quotient.mk p.circle ⟨i,z⟩) hc.symm).trans (hC c).symm)
  rw [hm, ← hc]
  exact (dst.exterior_iff a (.inr c)).trans (src.exterior_iff a (.inr c)).symm

end OriginalEstimatesProof
end EllipsoidFitting.Graph

end

/-! ## `count_child_iso` -/

section

/-! # The matched closed piece at a prescribed target child

Two attached pieces with the same root in an encoded host have exactly the
same row and circle images. One of the two boundary orders gives the actual
isomorphism of the two pieces, regardless of the order of their children. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph
open BipartiteShape

private theorem squareTree_connected (t : SquareTree) (x : t.encode.toShape.Vertex) :
    Relation.ReflTransGen t.encode.toShape.Adjacent (.inr t.encode.toShape.left) x := by
  revert x
  rw [← SquareTree.encode_compress]
  exact CactusSeparatorProof.encode_connected _

private theorem root_only_row (t : SquareTree) (a : Fin t.encode.toShape.squares)
    (c : Fin t.encode.toShape.circles) (hc : c=t.encode.toShape.left ∨ c=t.encode.toShape.right)
    (h : t.encode.toShape.index a c ≠ 0) : a = t.root := by
  by_contra hn
  have hval : a.val ≠ 0 := fun h => hn (Fin.ext h)
  have hz : t.encode.toShape.index a c = 0 := by
    rcases hc with rfl | rfl
    · exact (t.encode_rootedBoundary a).1.trans (ite_eq_right hval)
    · exact (t.encode_rootedBoundary a).2.trans (ite_eq_right hval)
  exact h hz

private theorem root_boundary (t : SquareTree) (c : Fin t.encode.toShape.circles) :
    t.encode.toShape.ExteriorVertex t.root (.inr c) ↔ c=t.encode.toShape.left ∨ c=t.encode.toShape.right :=
  FramedShape.root_exteriorCircle_iff t.encode t.encode_rootedBoundary _ c

private theorem image_contains {t u v : SquareTree}
    (e : PieceEmbedding t.encode.toShape v.encode.toShape)
    (f : PieceEmbedding u.encode.toShape v.encode.toShape)
    (hr : e.square t.root = f.square u.root) :
    (∀ a, ∃ b, f.square b = e.square a) ∧ (∀ c, ∃ q, f.circle q = e.circle c) := by
  let P : t.encode.toShape.Vertex → Prop
    | .inl a => ∃ b, f.square b = e.square a
    | .inr c => ∃ q, f.circle q = e.circle c
  have hstep (x y : t.encode.toShape.Vertex) (hxy : t.encode.toShape.Adjacent x y) (hx : P x) : P y := by
    cases x with
    | inl a =>
      obtain ⟨b,hb⟩ := hx
      cases y with
      | inr c =>
        apply f.rowSurjective b
        rw [hb,e.edge]
        exact hxy
      | inl b => exact False.elim hxy
    | inr c =>
      obtain ⟨q,hq⟩ := hx
      cases y with
      | inr b => exact False.elim hxy
      | inl a =>
        by_cases hq' : q=u.encode.toShape.left ∨ q=u.encode.toShape.right
        · have hqext := (f.exterior_iff u.root (.inr q)).mpr ((root_boundary u q).mpr hq')
          change v.encode.toShape.ExteriorVertex (f.square u.root) (.inr (f.circle q)) at hqext
          rw [← hr,hq] at hqext
          have hc := (root_boundary t c).mp ((e.exterior_iff t.root (.inr c)).mp hqext)
          exact ⟨u.root, (root_only_row t a c hc hxy) ▸ hr.symm⟩
        · apply (SquareTree.embedding_internal_column f.toEmbedding q hq').2
          rw [hq,e.edge]
          exact hxy
  have hstart : P (.inr t.encode.toShape.left) := by
    apply f.rowSurjective u.root
    rw [← hr,e.edge,t.root_parentPartners.2.1]
    decide
  have hall (x : t.encode.toShape.Vertex) : P x := by
    induction squareTree_connected t x with
    | refl => exact hstart
    | tail _ hxy ih => exact hstep _ _ hxy ih
  exact ⟨fun a => hall (.inl a),fun c => hall (.inr c)⟩

private theorem equal_ranges_equiv {A B X : Type*} (e : A ↪ X) (f : B ↪ X)
    (hf : ∀ a, ∃ b, f b = e a) (he : ∀ b, ∃ a, e a = f b) :
    ∃ E : A ≃ B, ∀ a, f (E a) = e a := by
  let g a := (hf a).choose
  have hg (a) : f (g a) = e a := (hf a).choose_spec
  have hi : Function.Injective g := by
    intro a b hab
    exact e.injective ((hg a).symm.trans ((congrArg f hab).trans (hg b)))
  have hs : Function.Surjective g := by
    intro b
    obtain ⟨a,ha⟩ := he b
    exact ⟨a,f.injective ((hg a).trans ha)⟩
  exact ⟨Equiv.ofBijective g ⟨hi,hs⟩,hg⟩

/-- At a common root the images coincide. The two possible boundary orders
give literal, label-preserving isomorphisms on the entire attached pieces. -/
theorem SquareTree.same_root_piece_iso {t u v : SquareTree}
    (e : PieceEmbedding t.encode.toShape v.encode.toShape)
    (f : PieceEmbedding u.encode.toShape v.encode.toShape)
    (hr : e.square t.root = f.square u.root) :
    (∃ E : Iso t.encode.toShape u.encode.toShape,
      (∀ a, f.square (E.square a) = e.square a) ∧ (∀ c, f.circle (E.circle c) = e.circle c)) ∨
    (∃ E : Iso t.encode.toShape u.encode.toShape.transpose,
      (∀ a, f.square (E.square a) = e.square a) ∧ (∀ c, f.circle (E.circle c) = e.circle c)) := by
  obtain ⟨hs,hc⟩ := image_contains e f hr
  obtain ⟨hs',hc'⟩ := image_contains f e hr.symm
  obtain ⟨A,hA⟩ := equal_ranges_equiv e.square f.square hs hs'
  obtain ⟨C,hC⟩ := equal_ranges_equiv e.circle f.circle hc hc'
  have hedge (a c) : u.encode.toShape.index (A a) (C c) = t.encode.toShape.index a c := by
    rw [← f.edge,hA,hC,e.edge]
  have hbound (c) (hc : c=t.encode.toShape.left ∨ c=t.encode.toShape.right) :
      C c=u.encode.toShape.left ∨ C c=u.encode.toShape.right := by
    have he := (e.exterior_iff t.root (.inr c)).mpr ((root_boundary t c).mpr hc)
    change v.encode.toShape.ExteriorVertex (e.square t.root) (.inr (e.circle c)) at he
    rw [hr,← hC] at he
    exact (root_boundary u _).mp ((f.exterior_iff u.root (.inr (C c))).mp he)
  have hne := C.injective.ne t.encode.boundary_distinct
  rcases hbound _ (Or.inl rfl) with hL | hL <;> rcases hbound _ (Or.inr rfl) with hR | hR
  · exact False.elim (hne (hL.trans hR.symm))
  · exact Or.inl ⟨⟨A,C,hL,hR,hedge⟩,hA,hC⟩
  · exact Or.inr ⟨⟨A,C,hL,hR,hedge⟩,hA,hC⟩
  · exact False.elim (hne (hL.trans hR.symm))

namespace OriginalEstimatesProof

/-- In a nonzero overlap, a receiver descendant with the partner root is a
full mate of the given source descendant. Only the exclusive row classes and
one quotient equality at the distinguished roots are required. -/
theorem paired_descendants_iso {k : ℕ} (ts : Fin k → SquareTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (ts i).encode.toShape)) (h : overlapMoment d p ≠ 0)
    {i j : Fin k} (hij : i ≠ j) (t u : SquareTree)
    (src : PieceEmbedding t.encode.toShape (ts i).encode.toShape)
    (dst : PieceEmbedding u.encode.toShape (ts j).encode.toShape)
    (hp : ∀ a, appearanceBlocks p.square Sigma.fst
      (Quotient.mk p.square ⟨i,src.square a⟩) = {i,j})
    (hr : Quotient.mk p.square ⟨j,dst.square u.root⟩ = Quotient.mk p.square ⟨i,src.square t.root⟩) :
    (∃ E : Iso t.encode.toShape u.encode.toShape,
      (∀ a, Quotient.mk p.square ⟨j,dst.square (E.square a)⟩ = Quotient.mk p.square ⟨i,src.square a⟩) ∧
      (∀ c, Quotient.mk p.circle ⟨j,dst.circle (E.circle c)⟩ = Quotient.mk p.circle ⟨i,src.circle c⟩)) ∨
    (∃ E : Iso t.encode.toShape u.encode.toShape.transpose,
      (∀ a, Quotient.mk p.square ⟨j,dst.square (E.square a)⟩ = Quotient.mk p.square ⟨i,src.square a⟩) ∧
      (∀ c, Quotient.mk p.circle ⟨j,dst.circle (E.circle c)⟩ = Quotient.mk p.circle ⟨i,src.circle c⟩)) := by
  obtain ⟨e,hA,hC⟩ := paired_descendant_embedding ts d p h hij t src.toEmbedding hp
  have hroot : e.square t.root = dst.square u.root :=
    p.square_injective j _ _ (Quotient.exact ((hA t.root).trans hr.symm))
  rcases SquareTree.same_root_piece_iso e dst hroot with he | he
  · left
    obtain ⟨E,hE,hF⟩ := he
    exact ⟨E,fun a => (congrArg (fun q => Quotient.mk p.square ⟨j,q⟩) (hE a)).trans (hA a),
      fun c => (congrArg (fun q => Quotient.mk p.circle ⟨j,q⟩) (hF c)).trans (hC c)⟩
  · right
    obtain ⟨E,hE,hF⟩ := he
    exact ⟨E,fun a => (congrArg (fun q => Quotient.mk p.square ⟨j,q⟩) (hE a)).trans (hA a),
      fun c => (congrArg (fun q => Quotient.mk p.circle ⟨j,q⟩) (hF c)).trans (hC c)⟩

end OriginalEstimatesProof
end EllipsoidFitting.Graph

end

/-! ## `count_piece_factor` -/

section

/-! # Exact Wick contraction of an embedded two-block descendant -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open BipartiteShape

noncomputable local instance descendantSquareFintype {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance descendantCircleFintype {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) := Fintype.ofFinite _

/-- The quotient rows occupied by an embedded descendant. -/
noncomputable def descendantSquareClasses {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) {t : SquareTree}
    (src : PieceEmbedding t.encode.toShape (τ i)) : Finset (Quotient p.square) :=
  Finset.univ.image (fun a => Quotient.mk p.square ⟨i,src.square a⟩)

/-- For a closed descendant whose rows share the exclusive partner block, the
interior factor in the actual global Wick multiplicity is exactly the
Hermite norm of the descendant, even if the ambient blocks are damaged. -/
theorem overlapContractionCount_eq_descendant_factor {k : ℕ} (ts : Fin k → SquareTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (ts i).encode.toShape)) (h : overlapMoment d p ≠ 0)
    {i j : Fin k} (hij : i ≠ j) (t : SquareTree)
    (src : PieceEmbedding t.encode.toShape (ts i).encode.toShape)
    (hp : ∀ a, appearanceBlocks p.square Sigma.fst
      (Quotient.mk p.square ⟨i,src.square a⟩) = {i,j}) :
    overlapContractionCount p = 2 ^ t.compress.leafCount *
      ∏ s ∈ Finset.univ \ descendantSquareClasses p i src,
        ∏ C : Quotient p.circle, overlapCoordinateContractions p (s,C) := by
  classical
  obtain ⟨dst,hA,_⟩ := paired_descendant_embedding ts d p h hij t src.toEmbedding hp
  have hidx (q : Fin k) : ∀ a c, (ts q).encode.toShape.index a c ≤ 2 := by
    rw [← SquareTree.encode_compress]
    exact Cactus.encode_index_le_two _
  have hrow (a) :
      (∏ C : Quotient p.circle, overlapCoordinateContractions p (Quotient.mk p.square ⟨i,src.square a⟩,C)) =
        ∏ c, (t.encode.toShape.index a c).factorial := by
    rw [regularSquare_contraction_product_eq d p hidx h i j hij (src.square a) (dst.square a)
      (hA a) (square_class_exclusive_of_appearance_pair p i j _ (hp a))]
    have hsub := Finset.prod_subset (f := fun c =>
      ((ts i).encode.toShape.index (src.square a) c).factorial)
      (Finset.subset_univ (Finset.univ.map src.circle))
    rw [← hsub,Finset.prod_map]
    · simp_rw [src.edge]
    · intro c _ hm
      have hzero : (ts i).encode.toShape.index (src.square a) c = 0 := by
        by_contra hn
        obtain ⟨q,hq⟩ := src.rowSurjective a c hn
        exact hm (Finset.mem_map.mpr ⟨q,Finset.mem_univ _,hq⟩)
      rw [hzero, Nat.factorial_zero]
  have hfactor : (∏ s ∈ descendantSquareClasses p i src,
      ∏ C : Quotient p.circle, overlapCoordinateContractions p (s,C)) = 2 ^ t.compress.leafCount := by
    rw [descendantSquareClasses, Finset.prod_image]
    · simp_rw [hrow]
      have hcard := cleanIncidencePerms_card t.compress
      rw [SquareTree.encode_compress] at hcard
      simpa only [CleanIncidencePerms,Nat.card_eq_fintype_card,Fintype.card_pi,Fintype.card_perm,
        Fintype.card_fin] using hcard
    · intro a _ b _ hab
      exact src.square.injective (p.square_injective i _ _ (Quotient.exact hab))
  have hsplit := Finset.prod_sdiff (f := fun s : Quotient p.square =>
    ∏ C : Quotient p.circle, overlapCoordinateContractions p (s,C))
    (Finset.subset_univ (descendantSquareClasses p i src))
  have hall : (∏ s : Quotient p.square, ∏ C : Quotient p.circle, overlapCoordinateContractions p (s,C)) =
      overlapContractionCount p := by simp only [overlapContractionCount,Fintype.prod_prod_type]
  rw [hfactor,hall] at hsplit
  exact hsplit.symm.trans (Nat.mul_comm _ _)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `count_child_sum` -/

section

/-! # Paired child summation with the two hosts' actual size cutoffs -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative BipartiteShape

/-- One node on the route from a selected child to the root of its host. -/
structure ChildFrame where
  stem : ℕ
  before : List DerivationTree
  after_ : List DerivationTree

def ChildFrame.insert (c : ChildFrame) (t : DerivationTree) : DerivationTree :=
  .node c.stem (c.before ++ t :: c.after_)

def ChildFrame.cost (c : ChildFrame) : ℕ :=
  1 + c.stem + (c.before.map DerivationTree.cost).sum + (c.after_.map DerivationTree.cost).sum

def ChildFrame.weight (c : ChildFrame) (b : ℕ → ℝ) (L D : ℕ) : ℝ :=
  let n := c.before.length + (c.after_.length + 1)
  if c.stem ≤ L ∧ n ≤ D then
    b n * (-1)^c.stem * (c.before.map (fullCoefficient b L D)).prod *
      (c.after_.map (fullCoefficient b L D)).prod else 0

/-- A route can have arbitrary depth and arities. Its frames are in root-first order. -/
def insertChild (cs : List ChildFrame) (t : DerivationTree) : DerivationTree :=
  cs.foldr ChildFrame.insert t

def outsideChildCost (cs : List ChildFrame) : ℕ := (cs.map ChildFrame.cost).sum

def outsideChildWeight (cs : List ChildFrame) (b : ℕ → ℝ) (L D : ℕ) : ℝ :=
  (cs.map (fun c => c.weight b L D)).prod

/-- The piece given by the actual child at a selected list index, including
when siblings on either side are repeated copies of that same tree. -/
private noncomputable def listedChildPiece (xs : List SquareTree) (i : Fin xs.length) :
    PieceEmbedding xs[i].encode.toShape (SquareTree.node xs).encode.toShape := by
  have hn : xs ≠ [] := by intro h; subst xs; exact Fin.elim0 i
  let pieces := SquareTree.nodePieces xs hn (PieceEmbedding.ofIso (Iso.refl _))
  have h := SquareTree.nodePieces_sources xs hn (PieceEmbedding.ofIso (Iso.refl _))
  change pieces.map Sigma.fst = xs at h
  have hmap : i.val < (pieces.map Sigma.fst).length := by rw [h]; exact i.isLt
  have hlen : i.val < pieces.length := by
    rw [← List.length_map (as := pieces) Sigma.fst]; exact hmap
  let p := pieces[i.val]'hlen
  have hp : p.1 = xs[i] :=
    (List.getElem_map_rev (l := pieces) (n := i.val) (h := hlen) Sigma.fst).trans
      (List.getElem_of_eq h hmap)
  exact hp ▸ p.2

private noncomputable def stemPiece (l : ℕ) (t : SquareTree) :
    PieceEmbedding t.encode.toShape (SquareTree.stem l t).encode.toShape := by
  induction l with
  | zero => exact PieceEmbedding.ofIso (Iso.refl _)
  | succ l ih => exact ih.trans (listedChildPiece [SquareTree.stem l t] 0)

/-- Actual subtree embedding of the inserted derivation in its expanded host. -/
noncomputable def insertedChildPiece (cs : List ChildFrame) (t : DerivationTree) :
    PieceEmbedding (SquareTree.expand t).encode.toShape (SquareTree.expand (insertChild cs t)).encode.toShape := by
  induction cs with
  | nil => exact PieceEmbedding.ofIso (Iso.refl _)
  | cons c cs ih =>
    let w := insertChild cs t
    let xs := (c.before ++ w :: c.after_).map SquareTree.expand
    have hlen : c.before.length < xs.length := by simp [xs]
    have hx : xs[c.before.length] = SquareTree.expand w := by
      simp [xs,List.getElem_append_right]
    let piece : PieceEmbedding (SquareTree.expand w).encode.toShape (SquareTree.node xs).encode.toShape :=
      hx ▸ listedChildPiece xs ⟨c.before.length,hlen⟩
    change PieceEmbedding _ (SquareTree.expand (c.insert w)).encode.toShape
    rw [ChildFrame.insert,SquareTree.expand]
    exact (ih.trans piece).trans (stemPiece c.stem (.node xs))

theorem insertChild_cost (cs : List ChildFrame) (t : DerivationTree) :
    (insertChild cs t).cost = outsideChildCost cs + t.cost := by
  induction cs with
  | nil => simp [insertChild,outsideChildCost]
  | cons c cs ih =>
    change (c.insert (insertChild cs t)).cost = _
    simp only [ChildFrame.insert,DerivationTree.cost_node,List.map_append,List.map_cons,
      List.sum_append,List.sum_cons,ih,outsideChildCost,ChildFrame.cost]
    omega

theorem insertChild_fullCoefficient (cs : List ChildFrame) (b : ℕ → ℝ) (L D : ℕ) (t : DerivationTree) :
    fullCoefficient b L D (insertChild cs t) =
      outsideChildWeight cs b L D * fullCoefficient b L D t := by
  induction cs with
  | nil => simp [insertChild,outsideChildWeight]
  | cons c cs ih =>
    change fullCoefficient b L D (c.insert (insertChild cs t)) = _
    simp only [ChildFrame.insert,fullCoefficient,List.length_append,List.length_cons,
      List.map_append,List.map_cons,List.prod_append,List.prod_cons,ih,
      outsideChildWeight,ChildFrame.weight]
    split_ifs <;> ring

/-- A real retained host coefficient at the selected location. The zero
remaining budget also handles hosts whose fixed exterior already exceeds the cutoff. -/
theorem insertChild_retained (cs : List ChildFrame) (b : ℕ → ℝ) (L D S : ℕ) (t : DerivationTree) :
    retained b L D S (insertChild cs t) =
      outsideChildWeight cs b L D * retained b L D (S - outsideChildCost cs) t := by
  change retainedCoefficient _ _ _ _ _ = _ * retainedCoefficient _ _ _ _ _
  have hpos := t.cost_pos
  have hiff : (insertChild cs t).cost ≤ S ↔ t.cost ≤ S - outsideChildCost cs := by
    rw [insertChild_cost]; omega
  simp only [retainedCoefficient,hiff,insertChild_fullCoefficient]
  split_ifs <;> simp

private theorem retained_mixed_pair (b : ℕ → ℝ) (L D A B : ℕ) (hb : b 1 = 0)
    (γ : ℝ) (t u : DerivationTree) :
    |retained b L D A t| * |retained b L D B u| * Cactus.leadingCovariance γ t u =
      retained b L D (min A B) t * retained b L D (min A B) u * Cactus.leadingCovariance γ t u := by
  classical
  by_cases he : Nonempty (Iso (Cactus.encode t).toShape (Cactus.encode u).toShape)
  · obtain ⟨e⟩ := he
    have hc : t.cost = u.cost := by
      simpa only [Fintype.card_fin,FramedShape.toShape_squares,Cactus.encode_squares] using Fintype.card_congr e.square
    by_cases ha : t.cost ≤ A
    · by_cases hu : u.cost ≤ B
      · have ht' : t.cost ≤ min A B := le_min ha (hc ▸ hu)
        have hu' : u.cost ≤ min A B := hc ▸ ht'
        have hf : retained b L D A t = retained b L D (min A B) t := by
          change retainedCoefficient _ _ _ _ _ = retainedCoefficient _ _ _ _ _
          simp only [retainedCoefficient,ite_eq_left ha,ite_eq_left ht']
        have hg : retained b L D B u = retained b L D (min A B) u := by
          change retainedCoefficient _ _ _ _ _ = retainedCoefficient _ _ _ _ _
          simp only [retainedCoefficient,ite_eq_left hu,ite_eq_left hu']
        rw [hf,hg]
        by_cases hz : retained b L D (min A B) t = 0
        · simp [hz]
        by_cases hw : retained b L D (min A B) u = 0
        · simp [hw]
        have heq : retained b L D (min A B) t = retained b L D (min A B) u :=
          Cactus.retainedCoefficient_eq_of_iso
            (retained_support_proper b L D _ hb t (Finsupp.mem_support_iff.mpr hz))
            (retained_support_proper b L D _ hb u (Finsupp.mem_support_iff.mpr hw)) e b L D _
        rw [heq, ← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
      · have hz : retained b L D B u = 0 := retainedCoefficient_eq_zero hu
        have hz' : retained b L D (min A B) u = 0 :=
          retainedCoefficient_eq_zero (fun h => hu (le_trans h (min_le_right _ _)))
        simp [hz,hz']
    · have hz : retained b L D A t = 0 := retainedCoefficient_eq_zero ha
      have hz' : retained b L D (min A B) t = 0 :=
        retainedCoefficient_eq_zero (fun h => ha (le_trans h (min_le_left _ _)))
      simp [hz,hz']
  · have hzero : Fintype.card (Iso (Cactus.encode t).toShape (Cactus.encode u).toShape) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun e => he ⟨e⟩⟩
    simp [Cactus.leadingCovariance,hzero]

/-- Sum the actual two retained host coefficients over all possible fillings
of two fixed descendant positions. For a fixed ordered correspondence of their
two attachment ports, the covariance counts all internal graph isomorphisms
and the exact Hermite ordinal factor of the paired descendant.
The two global cutoffs yield the smaller of the two remaining budgets. -/
theorem paired_child_sum_eq (cs ds : List ChildFrame) (b : ℕ → ℝ) (L D S T : ℕ)
    (hb : b 1 = 0) (γ : ℝ) :
    (∑ t ∈ DerivationCode.treesUpTo S, ∑ u ∈ DerivationCode.treesUpTo T,
      |retained b L D S (insertChild cs t)| * |retained b L D T (insertChild ds u)| *
        Cactus.leadingCovariance γ t u) =
      |outsideChildWeight cs b L D| * |outsideChildWeight ds b L D| *
        leadingVariance γ (retained b L D (min (S-outsideChildCost cs) (T-outsideChildCost ds))) := by
  classical
  let A := S - outsideChildCost cs
  let B := T - outsideChildCost ds
  let f := retained b L D (min A B)
  have hsubS : f.support ⊆ DerivationCode.treesUpTo S := by
    intro t ht
    exact (DerivationCode.mem_treesUpTo _ _).mpr ((retained_support_cost _ _ _ _ _ ht).trans
      ((min_le_left A B).trans (Nat.sub_le _ _)))
  have hsubT : f.support ⊆ DerivationCode.treesUpTo T := by
    intro t ht
    exact (DerivationCode.mem_treesUpTo _ _).mpr ((retained_support_cost _ _ _ _ _ ht).trans
      ((min_le_right A B).trans (Nat.sub_le _ _)))
  have hsum : (∑ t ∈ DerivationCode.treesUpTo S, ∑ u ∈ DerivationCode.treesUpTo T,
      f t * f u * Cactus.leadingCovariance γ t u) = leadingVariance γ f := by
    unfold leadingVariance
    symm
    calc
      _ = ∑ t ∈ f.support, ∑ u ∈ DerivationCode.treesUpTo T, f t * f u * Cactus.leadingCovariance γ t u := by
        apply Finset.sum_congr rfl
        intro t _
        exact Finset.sum_subset hsubT (fun u _ hu => by simp [Finsupp.notMem_support_iff.mp hu])
      _ = _ := Finset.sum_subset hsubS (fun t _ ht => by simp [Finsupp.notMem_support_iff.mp ht])
  change _ = _ * leadingVariance γ f
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [insertChild_retained,insertChild_retained,abs_mul,abs_mul]
  change (_ * |retained b L D A t|) * (_ * |retained b L D B u|) * _ = _
  have hr := retained_mixed_pair b L D A B hb γ t u
  dsimp only [f]
  calc
    _ = (|outsideChildWeight cs b L D| * |outsideChildWeight ds b L D|) *
        (|retained b L D A t| * |retained b L D B u| * Cactus.leadingCovariance γ t u) := by ring
    _ = _ := congrArg _ hr

/-- The paired child costs at most one at every subcritical calibration,
uniformly in both hosts, their cutoffs, and the size of the matched piece. -/
theorem paired_child_sum_le (cs ds : List ChildFrame) (b : ℕ → ℝ) (L D S T : ℕ)
    (hb : b 1 = 0) (hA : 0 < ∑ j : Fin (D+1), b j.val^2)
    {γ : ℝ} (hγ : 0 ≤ γ) (hcrit : γ*(∑ j : Fin (D+1), b j.val^2) ≤ 1-γ) :
    (∑ t ∈ DerivationCode.treesUpTo S, ∑ u ∈ DerivationCode.treesUpTo T,
      |retained b L D S (insertChild cs t)| * |retained b L D T (insertChild ds u)| *
        Cactus.leadingCovariance γ t u) ≤ |outsideChildWeight cs b L D| * |outsideChildWeight ds b L D| := by
  rw [paired_child_sum_eq cs ds b L D S T hb,retained_leadingVariance_eq b L D _ hb]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (retained_squared_mass_le_one b L D _ hA hγ hcrit)
    (mul_nonneg (abs_nonneg (outsideChildWeight cs b L D)) (abs_nonneg (outsideChildWeight ds b L D)))

/-- The concrete local data for one prescribed ordering of the attachment
ports: a whole matched-child isomorphism and the Wick slot permutations. -/
abbrev PairedChildPayload (reversed : Bool) (t u : DerivationTree) :=
  OriginalEstimatesProof.CleanBlockMatePayload (Cactus.encode t).toShape
    (if reversed then (Cactus.encode u).toShape.transpose else (Cactus.encode u).toShape)

theorem paired_child_payload_weight (reversed : Bool) (t u : DerivationTree) (γ : ℝ) :
    (Nat.card (PairedChildPayload reversed t u) : ℝ) * (γ/2)^t.cost = Cactus.leadingCovariance γ t u := by
  unfold PairedChildPayload
  rw [OriginalEstimatesProof.cleanBlockMatePayload_card,Nat.card_eq_fintype_card]
  cases reversed with
  | false =>
    simp only [Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Cactus.leadingCovariance]
  | true =>
    simp only [ite_true,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Cactus.leadingCovariance]
    rw [Iso.card_comm (Cactus.encode t).toShape (Cactus.encode u).toShape.transpose,
      HorizontalJoin.card_reversed_encode]

/-- For either actual ordering of a paired child's boundary ports, summation
over both host fillings, the complete isomorphism, and all Wick ordinal
choices costs at most the two exterior factors computed from the hosts. -/
theorem paired_child_payload_sum_le (reversed : Bool) (cs ds : List ChildFrame) (b : ℕ → ℝ)
    (L D S T : ℕ) (hb : b 1 = 0) (hA : 0 < ∑ j : Fin (D+1), b j.val^2)
    {γ : ℝ} (hγ : 0 ≤ γ) (hcrit : γ*(∑ j : Fin (D+1), b j.val^2) ≤ 1-γ) :
    (∑ t ∈ DerivationCode.treesUpTo S, ∑ u ∈ DerivationCode.treesUpTo T,
      |retained b L D S (insertChild cs t)| * |retained b L D T (insertChild ds u)| *
        ((Nat.card (PairedChildPayload reversed t u) : ℝ) * (γ/2)^t.cost)) ≤
      |outsideChildWeight cs b L D| * |outsideChildWeight ds b L D| := by
  simp_rw [paired_child_payload_weight]
  exact paired_child_sum_le cs ds b L D S T hb hA hγ hcrit

end EllipsoidFitting.Graph.ProperRecursion

end
