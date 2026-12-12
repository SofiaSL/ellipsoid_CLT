import graph.cactus_separator
import graph.square.tree
import graph.local_group_support_code
import graph.embedded_chain

/-!
# Cycle ownership

This module collects the following parts, each in its own section:

- `fourier_row_partition`: The actual two-plus-two Fourier-slot partition at a cactus square
- `cycle_ownership`: Actual recursive ownership of cactus Fourier slots
-/

/-! ## `fourier_row_partition` -/

section

/-!
# The actual two-plus-two Fourier-slot partition at a cactus square

The parent side of a square contains exactly two distinct index-one
incidences. The descendant side contains two Fourier slots as well, including
the two distinct slots of a repeated index-two incidence. Thus the local star
counts in `four_slot_count` apply to the actual slot partition once a cut
isomorphism is known to preserve it. No such global preservation is assumed or
asserted here.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BipartiteShape

/-- Distinct Fourier half-edge slots incident to one square vertex. -/
abbrev RowSlot (τ : BipartiteShape) (a : Fin τ.squares) :=
  Σ c : Fin τ.circles, Fin (τ.index a c)

/-- The slots on the side connected to the distinguished exterior boundaries
when the square is deleted. -/
abbrev ParentRowSlot (τ : BipartiteShape) (a : Fin τ.squares) :=
  {s : τ.RowSlot a // τ.ExteriorVertex a (.inr s.1)}

/-- The other pair of slots. An index-two outgoing incidence contributes two
slots, even though the circle endpoint is repeated. -/
abbrev DescendantRowSlot (τ : BipartiteShape) (a : Fin τ.squares) :=
  {s : τ.RowSlot a // ¬τ.ExteriorVertex a (.inr s.1)}

/-- The parent-pair theorem counts actual Fourier slots, not merely neighbors. -/
theorem card_parentRowSlot {τ : BipartiteShape} {a : Fin τ.squares}
    (ha : τ.HasParentPair a) : Fintype.card (τ.ParentRowSlot a) = 2 := by
  classical
  obtain ⟨l, r, hlr, hl, hr, hp⟩ := ha
  let P := fun c => τ.index a c ≠ 0 ∧ τ.ExteriorVertex a (.inr c)
  have hi (c : Fin τ.circles) (hc : P c) : τ.index a c = 1 := by
    rcases (hp c).mp hc with h | h
    · simpa only [h] using hl
    · simpa only [h] using hr
  let f : τ.ParentRowSlot a → {c : Fin τ.circles // P c} := fun s =>
    ⟨s.val.1, ⟨by have h := s.val.2.isLt; omega, s.property⟩⟩
  have hfi : Function.Injective f := by
    rintro ⟨⟨c, j⟩, hs⟩ ⟨⟨d, q⟩, ht⟩ h
    have hcd : c = d := congrArg Subtype.val h
    subst d
    have hc : P c := ⟨by have h := j.isLt; omega, hs⟩
    have hindex := hi c hc
    have hjq : j = q := by
      apply Fin.ext
      have hj := j.isLt
      have hq := q.isLt
      omega
    apply Subtype.ext
    exact congrArg (fun z => (⟨c, z⟩ : τ.RowSlot a)) hjq
  have hfs : Function.Surjective f := by
    intro c
    refine ⟨⟨⟨c.val, ⟨0, ?_⟩⟩, c.property.2⟩, Subtype.ext rfl⟩
    rw [hi c.val c.property]
    decide
  calc
    Fintype.card (τ.ParentRowSlot a) = Fintype.card {c : Fin τ.circles // P c} :=
      Fintype.card_congr (Equiv.ofBijective f ⟨hfi, hfs⟩)
    _ = Fintype.card {c : Fin τ.circles // c = l ∨ c = r} :=
      Fintype.card_congr (Equiv.subtypeEquivRight hp)
    _ = 2 := Fintype.card_subtype_eq_or_eq_of_ne hlr

/-- Degree four leaves exactly two slots on the descendant side. -/
theorem card_descendantRowSlot {τ : BipartiteShape} {a : Fin τ.squares}
    (ha : τ.HasParentPair a) (hrow : ∑ c, τ.index a c = 4) :
    Fintype.card (τ.DescendantRowSlot a) = 2 := by
  classical
  change Fintype.card {s : τ.RowSlot a // ¬τ.ExteriorVertex a (.inr s.1)} = 2
  rw [Fintype.card_subtype_compl]
  have hall : Fintype.card (τ.RowSlot a) = 4 := by
    simpa only [RowSlot, Fintype.card_sigma, Fintype.card_fin] using hrow
  have hp := card_parentRowSlot ha
  change Fintype.card {s : τ.RowSlot a // τ.ExteriorVertex a (.inr s.1)} = 2 at hp
  rw [hall, hp]

end EllipsoidFitting.Graph.BipartiteShape

namespace EllipsoidFitting.Graph.SquareTree

/-- Both canonical sides of every actual encoded square contain two Fourier
slots. This includes leaves whose outgoing circle has index two. -/
theorem encode_rowSlot_partition (t : SquareTree)
    (a : Fin t.encode.toShape.squares) :
    Fintype.card (t.encode.toShape.ParentRowSlot a) = 2 ∧
      Fintype.card (t.encode.toShape.DescendantRowSlot a) = 2 := by
  have hp := Cactus.encode_parentPairs (compress t)
  rw [encode_compress] at hp
  have hr := Cactus.encode_row_sum (compress t)
  rw [encode_compress] at hr
  exact ⟨BipartiteShape.card_parentRowSlot (hp a),
    BipartiteShape.card_descendantRowSlot (hp a) (hr a)⟩

end EllipsoidFitting.Graph.SquareTree

end

/-! ## `cycle_ownership` -/

section

/-!
# Actual recursive ownership of cactus Fourier slots

Circle owners are built through the concrete leaf, wrap, and join operations.
`none` denotes the exterior cycle; `some a` denotes the outgoing cycle owned
by square `a`. Every actual row has two slots owned by that row's square and
two slots with a common different parent owner. No recognition theorem for
cut fragments is assumed here.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BipartiteShape

/-- All active parent incidences have one common owner, different from the
square's own owner; all descendant incidences have owner `some a`. -/
def OwnedRow (τ : BipartiteShape) (owner : Fin τ.circles → Option (Fin τ.squares))
    (a : Fin τ.squares) : Prop :=
  ∃ parent, parent ≠ some a ∧ ∀ c, τ.index a c ≠ 0 →
    owner c = if τ.ExteriorVertex a (.inr c) then parent else some a

/-- Transport an actual row through a proper graph attachment and an
injective relabeling of cycle owners. -/
theorem OwnedRow.map {τ σ : BipartiteShape} (e : PieceEmbedding τ σ)
    (owner : Fin τ.circles → Option (Fin τ.squares))
    (owner' : Fin σ.circles → Option (Fin σ.squares))
    (F : Option (Fin τ.squares) → Option (Fin σ.squares))
    (hF : Function.Injective F) (hsome : ∀ a, F (some a) = some (e.square a))
    (howner : ∀ c, owner' (e.circle c) = F (owner c))
    {a : Fin τ.squares} (h : OwnedRow τ owner a) : OwnedRow σ owner' (e.square a) := by
  classical
  obtain ⟨parent, hp, hrow⟩ := h
  refine ⟨F parent, ?_, ?_⟩
  · intro heq
    exact hp (hF (heq.trans (hsome a).symm))
  · intro c hc
    obtain ⟨b, rfl⟩ := e.rowSurjective a c hc
    have hb : τ.index a b ≠ 0 := by simpa only [e.edge] using hc
    rw [howner b, hrow b hb]
    have hext := e.exterior_iff a (.inr b)
    change σ.ExteriorVertex (e.square a) (.inr (e.circle b)) ↔
      τ.ExteriorVertex a (.inr b) at hext
    rw [hext]
    split_ifs <;> simp only [hsome]

end EllipsoidFitting.Graph.BipartiteShape

namespace EllipsoidFitting.Graph.FramedShape

open BipartiteShape

/-- Concrete owner labels with their actual row and boundary properties. -/
structure CycleOwnership (τ : FramedShape) where
  owner : Fin τ.toShape.circles → Option (Fin τ.toShape.squares)
  left_none : owner τ.toShape.left = none
  right_none : owner τ.toShape.right = none
  row : ∀ a, τ.toShape.OwnedRow owner a

private theorem leaf_squares_positive : 0 < leaf.squares := by norm_num [leaf]

/-- Leaf interior slots belong to its sole square. -/
def leafCycleOwnership : CycleOwnership leaf where
  owner c := if c.val < 2 then none else some (rootSquare leaf leaf_squares_positive)
  left_none := rfl
  right_none := rfl
  row a := by
    classical
    have ha : a = rootSquare leaf leaf_squares_positive := by
      apply Fin.ext
      have h := a.isLt
      change a.val = 0
      change a.val < 1 at h
      omega
    subst a
    refine ⟨none, by simp, ?_⟩
    intro c _
    rw [root_exteriorCircle_iff leaf leaf_rootedBoundary leaf_squares_positive c]
    fin_cases c <;> simp [toShape, rootSquare, Fin.ext_iff]

/-- A wrapper turns the old exterior cycle into the new root's outgoing
cycle and shifts all old square owners by one. -/
def wrapOwnerMap (τ : FramedShape) :
    Option (Fin τ.toShape.squares) → Option (Fin τ.wrap.toShape.squares)
  | none => some ⟨0, by change 0 < τ.squares + 1; omega⟩
  | some a => some (τ.wrapEmbedding.square a)

private theorem wrapOwnerMap_injective (τ : FramedShape) :
    Function.Injective (wrapOwnerMap τ) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      have hv := congrArg (fun o => o.map Fin.val) h
      change some 0 = some (b.val + 1) at hv
      simp only [Option.some.injEq] at hv
      omega
  | some a =>
    cases b with
    | none =>
      have hv := congrArg (fun o => o.map Fin.val) h
      change some (a.val + 1) = some 0 at hv
      simp only [Option.some.injEq] at hv
      omega
    | some b =>
      have he : τ.wrapEmbedding.square a = τ.wrapEmbedding.square b := Option.some.inj h
      exact congrArg some (τ.wrapEmbedding.square.injective he)

noncomputable def wrapCircleOwner (τ : FramedShape) (p : CycleOwnership τ)
    (c : Fin τ.wrap.toShape.circles) : Option (Fin τ.wrap.toShape.squares) :=
  if hc : c.val < 2 then none
  else wrapOwnerMap τ (p.owner ⟨c.val - 2, by
    have h := c.isLt
    change c.val < τ.interior + 2 + 2 at h
    change c.val - 2 < τ.interior + 2
    omega⟩)

theorem wrapCircleOwner_image (τ : FramedShape) (p : CycleOwnership τ)
    (c : Fin τ.toShape.circles) :
    wrapCircleOwner τ p (τ.wrapEmbedding.circle c) = wrapOwnerMap τ (p.owner c) := by
  have hn : ¬(τ.wrapEmbedding.circle c).val < 2 := by
    change ¬c.val + 2 < 2
    omega
  simp only [wrapCircleOwner, dite_eq_right hn]
  congr 2

/-- The actual recursive ownership of a wrapped graph. -/
noncomputable def wrapCycleOwnership (τ : FramedShape) (p : CycleOwnership τ) :
    CycleOwnership τ.wrap where
  owner := wrapCircleOwner τ p
  left_none := rfl
  right_none := rfl
  row a := by
    classical
    by_cases ha : a.val = 0
    · have he : a = rootSquare τ.wrap (by simp [wrap]) := Fin.ext ha
      subst a
      refine ⟨none, by simp, ?_⟩
      intro c hc
      rw [root_exteriorCircle_iff τ.wrap (wrap_rootedBoundary τ) (by simp [wrap]) c]
      have hc4 : c.val < 4 := by
        change (if c.val < 4 then 1 else 0) ≠ 0 at hc
        split_ifs at hc <;> omega
      have hcases : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · have heq : c = τ.wrap.toShape.left := Fin.ext h0
        subst c
        have hlt : τ.wrap.toShape.left.val < 2 := by change 0 < 2; omega
        rw [wrapCircleOwner, dite_eq_left hlt]
        exact (ite_eq_left (show τ.wrap.toShape.left = τ.wrap.toShape.left ∨
          τ.wrap.toShape.left = τ.wrap.toShape.right from Or.inl rfl)).symm
      · have heq : c = τ.wrap.toShape.right := Fin.ext h1
        subst c
        have hlt : τ.wrap.toShape.right.val < 2 := by change 1 < 2; omega
        rw [wrapCircleOwner, dite_eq_left hlt]
        exact (ite_eq_left (show τ.wrap.toShape.right = τ.wrap.toShape.left ∨
          τ.wrap.toShape.right = τ.wrap.toShape.right from Or.inr rfl)).symm
      · have hold : (⟨c.val - 2, by change c.val - 2 < τ.interior + 2; omega⟩ :
          Fin τ.toShape.circles) = τ.toShape.left := by
          apply Fin.ext
          change c.val - 2 = 0
          omega
        have houter : ¬(c = τ.wrap.toShape.left ∨ c = τ.wrap.toShape.right) := by
          rintro (heq | heq)
          · have hv := congrArg Fin.val heq
            change c.val = 0 at hv
            omega
          · have hv := congrArg Fin.val heq
            change c.val = 1 at hv
            omega
        have hn : ¬c.val < 2 := by omega
        rw [wrapCircleOwner, dite_eq_right hn, hold, p.left_none, ite_eq_right houter]
        rfl
      · have hold : (⟨c.val - 2, by change c.val - 2 < τ.interior + 2; omega⟩ :
          Fin τ.toShape.circles) = τ.toShape.right := by
          apply Fin.ext
          change c.val - 2 = 1
          omega
        have houter : ¬(c = τ.wrap.toShape.left ∨ c = τ.wrap.toShape.right) := by
          rintro (heq | heq)
          · have hv := congrArg Fin.val heq
            change c.val = 0 at hv
            omega
          · have hv := congrArg Fin.val heq
            change c.val = 1 at hv
            omega
        have hn : ¬c.val < 2 := by omega
        rw [wrapCircleOwner, dite_eq_right hn, hold, p.right_none, ite_eq_right houter]
        rfl
    · let b : Fin τ.toShape.squares := ⟨a.val - 1, by
        have h := a.isLt
        change a.val < τ.squares + 1 at h
        change a.val - 1 < τ.squares
        omega⟩
      have he : τ.wrapEmbedding.square b = a := by
        apply Fin.ext
        change a.val - 1 + 1 = a.val
        omega
      rw [← he]
      exact OwnedRow.map (wrapPiece τ) p.owner (wrapCircleOwner τ p)
        (wrapOwnerMap τ) (wrapOwnerMap_injective τ) (fun _ => rfl)
        (wrapCircleOwner_image τ p) (p.row b)

private theorem join_circle_intersection (τ σ : FramedShape)
    (a : Fin τ.toShape.circles) (b : Fin σ.toShape.circles)
    (h : (joinLeftEmbedding τ σ).circle a = (joinRightEmbedding τ σ).circle b) :
    a = τ.toShape.right ∧ b = σ.toShape.left := by
  have ha : a.val < τ.interior + 2 := a.isLt
  have hb : b.val < σ.interior + 2 := b.isLt
  have hv := congrArg Fin.val h
  change (if a.val = 0 then 0 else if a.val = 1 then 2 else a.val + 1) =
    (if b.val = 0 then 2 else if b.val = 1 then 1 else b.val + (τ.interior + 1)) at hv
  have heq : a.val = 1 ∧ b.val = 0 := by split_ifs at hv <;> omega
  exact ⟨Fin.ext heq.1, Fin.ext heq.2⟩

private theorem join_right_preimage (τ σ : FramedShape)
    (c : Fin (join τ σ).toShape.circles)
    (h : ¬∃ a, (joinLeftEmbedding τ σ).circle a = c) :
    ∃ b, (joinRightEmbedding τ σ).circle b = c :=
  (join_circle_cover τ σ c).resolve_left h

/-- Joining identifies only boundary circles, all of which have owner none.
Thus the two recursively specified owner maps glue consistently. -/
noncomputable def joinCircleOwner (τ σ : FramedShape)
    (p : CycleOwnership τ) (q : CycleOwnership σ)
    (c : Fin (join τ σ).toShape.circles) : Option (Fin (join τ σ).toShape.squares) :=
  if h : ∃ a, (joinLeftEmbedding τ σ).circle a = c then
    (p.owner (Classical.choose h)).map (joinLeftEmbedding τ σ).square
  else (q.owner (Classical.choose (join_right_preimage τ σ c h))).map
    (joinRightEmbedding τ σ).square

theorem joinCircleOwner_left (τ σ : FramedShape) (p : CycleOwnership τ)
    (q : CycleOwnership σ) (c : Fin τ.toShape.circles) :
    joinCircleOwner τ σ p q ((joinLeftEmbedding τ σ).circle c) =
      (p.owner c).map (joinLeftEmbedding τ σ).square := by
  classical
  have h : ∃ a, (joinLeftEmbedding τ σ).circle a = (joinLeftEmbedding τ σ).circle c :=
    ⟨c, rfl⟩
  rw [joinCircleOwner, dite_eq_left h]
  have he : Classical.choose h = c :=
    (joinLeftEmbedding τ σ).circle.injective (Classical.choose_spec h)
  rw [he]

theorem joinCircleOwner_right (τ σ : FramedShape) (p : CycleOwnership τ)
    (q : CycleOwnership σ) (c : Fin σ.toShape.circles) :
    joinCircleOwner τ σ p q ((joinRightEmbedding τ σ).circle c) =
      (q.owner c).map (joinRightEmbedding τ σ).square := by
  classical
  by_cases h : ∃ a, (joinLeftEmbedding τ σ).circle a = (joinRightEmbedding τ σ).circle c
  · rw [joinCircleOwner, dite_eq_left h]
    obtain ⟨ha, hc⟩ := join_circle_intersection τ σ (Classical.choose h) c
      (Classical.choose_spec h)
    rw [ha, hc, p.right_none, q.left_none]
    simp only [Option.map_none]
  · rw [joinCircleOwner, dite_eq_right h]
    have he : Classical.choose (join_right_preimage τ σ
        ((joinRightEmbedding τ σ).circle c) h) = c :=
      (joinRightEmbedding τ σ).circle.injective
        (Classical.choose_spec (join_right_preimage τ σ
          ((joinRightEmbedding τ σ).circle c) h))
    rw [he]

/-- Actual ownership for a horizontal concatenation. -/
noncomputable def joinCycleOwnership (τ σ : FramedShape)
    (p : CycleOwnership τ) (q : CycleOwnership σ)
    (hτ : τ.toShape.BoundaryConnected) (hσ : σ.toShape.BoundaryConnected) :
    CycleOwnership (join τ σ) where
  owner := joinCircleOwner τ σ p q
  left_none := by
    have h := joinCircleOwner_left τ σ p q τ.toShape.left
    change joinCircleOwner τ σ p q (join τ σ).toShape.left = _ at h
    simpa only [p.left_none, Option.map_none] using h
  right_none := by
    have h := joinCircleOwner_right τ σ p q σ.toShape.right
    change joinCircleOwner τ σ p q (join τ σ).toShape.right = _ at h
    simpa only [q.right_none, Option.map_none] using h
  row a := by
    rcases join_square_cover τ σ a with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact OwnedRow.map (joinLeftPiece τ σ hσ) p.owner (joinCircleOwner τ σ p q)
        (Option.map (joinLeftEmbedding τ σ).square)
        (Option.map_injective (joinLeftEmbedding τ σ).square.injective)
        (fun _ => rfl) (joinCircleOwner_left τ σ p q) (p.row b)
    · exact OwnedRow.map (joinRightPiece τ σ hτ) q.owner (joinCircleOwner τ σ p q)
        (Option.map (joinRightEmbedding τ σ).square)
        (Option.map_injective (joinRightEmbedding τ σ).square.injective)
        (fun _ => rfl) (joinCircleOwner_right τ σ p q) (q.row b)

end EllipsoidFitting.Graph.FramedShape

namespace EllipsoidFitting.Graph.SquareTree

open FramedShape BipartiteShape

/-- Ownership of the actual concatenated child graph, before adding its root. -/
noncomputable def chainCycleOwnership (ts : List SquareTree) (hne : ts ≠ [])
    (p : ∀ t ∈ ts, CycleOwnership t.encode) : CycleOwnership (chainFrame ts) := by
  match ts with
  | [] => exact (hne rfl).elim
  | [t] => exact p t (by simp)
  | t :: u :: ts =>
    exact joinCycleOwnership t.encode (chainFrame (u :: ts)) (p t (by simp))
      (chainCycleOwnership (u :: ts) (by simp) (fun v hv => p v (by simp [hv])))
      (encode_boundaryConnected t) (chainFrame_boundaryConnected _ (by simp))
termination_by structural ts

/-- Recursive owner labels on the actual encoded graph. -/
noncomputable def cycleOwnership (t : SquareTree) : CycleOwnership t.encode := by
  match t with
  | .node [] => exact leafCycleOwnership
  | .node (u :: ts) =>
    exact wrapCycleOwnership (chainFrame (u :: ts))
      (chainCycleOwnership (u :: ts) (by simp) (fun v _ => cycleOwnership v))
termination_by t.size
decreasing_by exact size_lt_parent (by simp_all)

noncomputable def circleOwner (t : SquareTree) :
    Fin t.encode.toShape.circles → Option (Fin t.encode.toShape.squares) :=
  (cycleOwnership t).owner

/-- Every Fourier slot of one circle has the same owner, by the actual
circle-only definition. -/
noncomputable def rowSlotOwner (t : SquareTree) (a : Fin t.encode.toShape.squares)
    (s : t.encode.toShape.RowSlot a) : Option (Fin t.encode.toShape.squares) :=
  t.circleOwner s.1

@[simp] theorem circleOwner_left (t : SquareTree) :
    t.circleOwner t.encode.toShape.left = none := (cycleOwnership t).left_none

@[simp] theorem circleOwner_right (t : SquareTree) :
    t.circleOwner t.encode.toShape.right = none := (cycleOwnership t).right_none

/-- The actual own-cycle predicate agrees exactly with the descendant side. -/
theorem rowSlotOwner_eq_self_iff (t : SquareTree) (a : Fin t.encode.toShape.squares)
    (s : t.encode.toShape.RowSlot a) :
    t.rowSlotOwner a s = some a ↔ ¬t.encode.toShape.ExteriorVertex a (.inr s.1) := by
  classical
  obtain ⟨parent, hp, hrow⟩ := (cycleOwnership t).row a
  have hindex : t.encode.toShape.index a s.1 ≠ 0 := by have h := s.2.isLt; omega
  have heq := hrow s.1 hindex
  change t.rowSlotOwner a s = _ at heq
  rw [heq]
  by_cases hext : t.encode.toShape.ExteriorVertex a (.inr s.1)
  · rw [ite_eq_left hext]
    exact iff_of_false hp (fun hn => hn hext)
  · rw [ite_eq_right hext]
    exact iff_of_true rfl hext

/-- Every square owns exactly two of its actual Fourier slots. -/
theorem card_ownedRowSlot (t : SquareTree) (a : Fin t.encode.toShape.squares) :
    Fintype.card {s : t.encode.toShape.RowSlot a // t.rowSlotOwner a s = some a} = 2 := by
  classical
  calc
    _ = Fintype.card (t.encode.toShape.DescendantRowSlot a) :=
      Fintype.card_congr (Equiv.subtypeEquivRight (t.rowSlotOwner_eq_self_iff a))
    _ = 2 := (encode_rowSlot_partition t a).2

/-- The other two slots have one common, different parent-cycle owner. -/
theorem parentRowSlot_common_owner (t : SquareTree) (a : Fin t.encode.toShape.squares) :
    ∃ parent, parent ≠ some a ∧ ∀ s : t.encode.toShape.ParentRowSlot a,
      t.rowSlotOwner a s.val = parent := by
  classical
  obtain ⟨parent, hp, hrow⟩ := (cycleOwnership t).row a
  refine ⟨parent, hp, ?_⟩
  intro s
  have hindex : t.encode.toShape.index a s.val.1 ≠ 0 := by
    have h := s.val.2.isLt
    omega
  have heq := hrow s.val.1 hindex
  simpa only [rowSlotOwner, circleOwner, ite_eq_left s.property] using heq

end EllipsoidFitting.Graph.SquareTree

end
