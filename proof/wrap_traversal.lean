import proof.shape.iso

/-!
# Wrap traversals and the geometric-word data of stems

Wrapping a framed shape transfers a traversal: old vertices keep rank and parent, the new square
hangs at the old left boundary and the two new boundary circles at the new square, ranked last.
Only the two old boundaries can become exceptional, so any number of wraps adds at most two
exceptional vertices and no root, and none if both boundaries are visited after their neighbors.
Hence every stem `g_l = stem l leaf` and `M(a,b)` (one square on the two boundary circles, with
indices `a` and `b`) have traversals with no exceptional vertex and at most one root. Wraps keep
the exponent, the Hermite weight and admissibility, multiply the weight by `γ^{1/2}` and keep
indices and degrees bounded; the leaf and `M(a,b)` have explicit bounds.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

namespace GeometricWord

/-! ## Two counting facts on shapes -/

/-- At most `k` vertices are circles numbered below `k`. -/
private theorem card_le_of_forall_inr_lt {σ : BipartiteShape} {k : ℕ} (hk : k ≤ σ.circles)
    (s : Finset σ.Vertex) (hs : ∀ y ∈ s, ∃ c : Fin σ.circles, y = .inr c ∧ c.val < k) :
    s.card ≤ k := by
  have hsub : s ⊆ Finset.univ.image
      (fun i : Fin k => (Sum.inr ⟨i.val, i.isLt.trans_le hk⟩ : σ.Vertex)) := by
    intro y hy
    obtain ⟨c, rfl, hc⟩ := hs y hy
    exact Finset.mem_image.mpr ⟨⟨c.val, hc⟩, Finset.mem_univ _, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- No vertex is adjacent to itself, so the active degree is below the vertex count. -/
private theorem activeDegree_le_size_sub_one (τ : BipartiteShape) (x : τ.Vertex) :
    activeDegree τ x ≤ τ.squares + τ.circles - 1 := by
  have hne : ∀ y : τ.Vertex, τ.Adjacent x y → y ≠ x := by
    intro y h hyx
    rw [hyx] at h
    rcases x with _ | _
    · exact h
    · exact h
  unfold activeDegree
  calc _ ≤ (Finset.univ.erase x).card :=
        Finset.card_le_card fun y hy =>
          Finset.mem_erase.mpr ⟨hne y (Finset.mem_filter.mp hy).2, Finset.mem_univ _⟩
    _ = τ.squares + τ.circles - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_sum,
          Fintype.card_fin, Fintype.card_fin]

/-! ## The wrap as a transfer -/

namespace Wrap

variable (τ : FramedShape)

/-- Row `0` of the wrap: the new square meets the circles `0, …, 3` once. -/
private theorem edge_zero (c : ℕ) : τ.wrap.edge 0 c = if c < 4 then 1 else 0 := by
  simp [FramedShape.wrap]

/-- The old squares of the wrap do not meet the new boundary circles `0, 1`. -/
private theorem edge_low {s c : ℕ} (hs : s ≠ 0) (hc : c < 2) : τ.wrap.edge s c = 0 := by
  simp only [FramedShape.wrap]
  rw [ite_eq_right hs, ite_eq_right (by omega)]

/-- The old rows of the wrap are shifted copies. -/
private theorem edge_shift {s c : ℕ} (hs : s < τ.squares) (hc : c < τ.interior + 2) :
    τ.wrap.edge (s + 1) (c + 2) = τ.edge s c := by
  simp [FramedShape.wrap, FramedShape.value, hs, hc]

/-- The copy of an old square (shifted by one). -/
def shiftSq (s : Fin τ.toShape.squares) : Fin τ.wrap.toShape.squares :=
  ⟨s.val + 1, by
    have h := s.isLt
    change s.val < τ.squares at h
    change s.val + 1 < τ.squares + 1
    omega⟩

/-- The copy of an old circle (shifted by two). -/
def shiftCi (c : Fin τ.toShape.circles) : Fin τ.wrap.toShape.circles :=
  ⟨c.val + 2, by
    have h := c.isLt
    change c.val < τ.interior + 2 at h
    change c.val + 2 < τ.interior + 2 + 2
    omega⟩

/-- The new square `0`. -/
def sqZero : Fin τ.wrap.toShape.squares := ⟨0, by change 0 < τ.squares + 1; omega⟩

/-- The copy of an old vertex. -/
def shift : τ.toShape.Vertex → τ.wrap.toShape.Vertex
  | .inl s => .inl (shiftSq τ s)
  | .inr c => .inr (shiftCi τ c)

/-- The old vertex of a vertex of the wrap. -/
def old : τ.wrap.toShape.Vertex → Option τ.toShape.Vertex
  | .inl s => if h : s.val = 0 then none else some (.inl ⟨s.val - 1, by
      have h1 := s.isLt
      change s.val < τ.squares + 1 at h1
      change s.val - 1 < τ.squares
      omega⟩)
  | .inr c => if h : c.val < 2 then none else some (.inr ⟨c.val - 2, by
      have h1 := c.isLt
      change c.val < τ.interior + 2 + 2 at h1
      change c.val - 2 < τ.interior + 2
      omega⟩)

/-- The copy of an old vertex is old, with that vertex as preimage. -/
private theorem old_shift (x : τ.toShape.Vertex) : old τ (shift τ x) = some x := by
  rcases x with s | c
  · simp only [shift, old]
    rw [dite_eq_right (show ¬(shiftSq τ s).val = 0 from fun h => by simp [shiftSq] at h)]
    rfl
  · simp only [shift, old]
    rw [dite_eq_right (show ¬(shiftCi τ c).val < 2 from fun h => by simp [shiftCi] at h)]
    rfl

/-- A vertex of the wrap with an old preimage is its copy. -/
private theorem eq_shift_of_old {w : τ.wrap.toShape.Vertex} {x : τ.toShape.Vertex}
    (h : old τ w = some x) : w = shift τ x := by
  rcases w with s | c
  · simp only [old] at h
    by_cases hs : s.val = 0
    · rw [dite_eq_left hs] at h
      cases h
    · rw [dite_eq_right hs] at h
      cases h
      exact congrArg Sum.inl (Fin.ext (show s.val = s.val - 1 + 1 by omega))
  · simp only [old] at h
    by_cases hc : c.val < 2
    · rw [dite_eq_left hc] at h
      cases h
    · rw [dite_eq_right hc] at h
      cases h
      exact congrArg Sum.inr (Fin.ext (show c.val = c.val - 2 + 2 by omega))

/-- Copies are adjacent exactly when the old vertices are. -/
private theorem adjacent_shift (x y : τ.toShape.Vertex) :
    τ.wrap.toShape.Adjacent (shift τ x) (shift τ y) ↔ τ.toShape.Adjacent x y := by
  rcases x with s | c <;> rcases y with t | e
  · exact Iff.rfl
  · show τ.wrap.edge (s.val + 1) (e.val + 2) ≠ 0 ↔ τ.edge s.val e.val ≠ 0
    rw [edge_shift τ s.isLt e.isLt]
  · show τ.wrap.edge (t.val + 1) (c.val + 2) ≠ 0 ↔ τ.edge t.val c.val ≠ 0
    rw [edge_shift τ t.isLt c.isLt]
  · exact Iff.rfl

/-- The only new square is square `0`. -/
private theorem old_inl_eq_none {s : Fin τ.wrap.toShape.squares} (h : old τ (.inl s) = none) :
    s = sqZero τ := by
  by_contra hs
  have hs' : s.val ≠ 0 := fun h0 => hs (Fin.ext h0)
  simp only [old, dite_eq_right hs'] at h
  cases h

/-- The new circles are `0` and `1`. -/
private theorem old_inr_eq_none {c : Fin τ.wrap.toShape.circles} (h : old τ (.inr c) = none) :
    c.val < 2 := by
  by_contra hc
  simp only [old, dite_eq_right hc] at h
  cases h

/-- Square `0` is new. -/
private theorem old_sqZero : old τ (.inl (sqZero τ)) = none := by
  simp [sqZero, old]

/-- Circles `0` and `1` are new. -/
private theorem old_low {c : Fin τ.wrap.toShape.circles} (hc : c.val < 2) :
    old τ (.inr c) = none := by
  simp [old, hc]

/-- The transfer data of the wrap. -/
def transfer : Transfer τ.toShape τ.wrap.toShape where
  old := old τ
  old_inj := by
    intro w w' v h h'
    rw [eq_shift_of_old τ h, eq_shift_of_old τ h']
  old_kind := by
    intro w v h
    rw [eq_shift_of_old τ h]
    rcases v with s | c <;> rfl

/-- Square `0` meets the circles `0, …, 3`. -/
private theorem adj_sqZero (c : Fin τ.wrap.toShape.circles) (hc : c.val < 4) :
    τ.wrap.toShape.Adjacent (.inl (sqZero τ)) (.inr c) := by
  show τ.wrap.edge 0 c.val ≠ 0
  rw [edge_zero, ite_eq_left hc]
  exact one_ne_zero

/-- The old left boundary, now circle `2`. -/
def leftCopy : τ.wrap.toShape.Vertex := shift τ (.inr τ.toShape.left)

/-- New square `0` hangs at the old left boundary, the new circles at square `0`. -/
def newData : (transfer τ).NewData where
  rank
    | .inl _ => 0
    | .inr c => c.val + 1
  parent
    | .inl _ => some (leftCopy τ)
    | .inr _ => some (.inl (sqZero τ))
  rank_inj := by
    intro w w' hw hw' h
    rcases w with s | c <;> rcases w' with s' | c'
    · rw [old_inl_eq_none τ hw, old_inl_eq_none τ hw']
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · simp only [Nat.add_right_cancel_iff] at h
      exact congrArg Sum.inr (Fin.ext h)
  parent_adj := by
    intro w u hw h
    rcases w with s | c
    · simp only [Option.some.injEq] at h
      subst h
      rw [old_inl_eq_none τ hw]
      exact (adj_sqZero τ (shiftCi τ τ.toShape.left) (by simp [shiftCi, FramedShape.toShape])).symm
    · have hc := old_inr_eq_none τ hw
      simp only [Option.some.injEq] at h
      subst h
      exact (adj_sqZero τ c (by omega)).symm
  parent_lt := by
    intro w u hw h hu
    rcases w with s | c
    · simp only [Option.some.injEq] at h
      subst h
      have : old τ (leftCopy τ) = some (.inr τ.toShape.left) := old_shift τ _
      change old τ (leftCopy τ) = none at hu
      rw [this] at hu
      cases hu
    · simp only [Option.some.injEq] at h
      subst h
      show 0 < c.val + 1
      omega

end Wrap

/-- The wrap of a traversal: old vertices keep rank and parent, the new square hangs at the old
left boundary and the new boundary circles at the new square, ranked last. -/
noncomputable def Traversal.wrap {τ : FramedShape} (T : Traversal τ.toShape) :
    Traversal τ.wrap.toShape :=
  T.transfer (Wrap.transfer τ) (Wrap.newData τ)

/-- Both boundary circles are visited after all their neighbors. -/
private def BoundaryLast {τ : FramedShape} (T : Traversal τ.toShape) : Prop :=
  T.laterDegree (.inr τ.toShape.left) = 0 ∧ T.laterDegree (.inr τ.toShape.right) = 0

namespace Wrap

variable {τ : FramedShape} (T : Traversal τ.toShape)

/-- Old vertices keep their rank. -/
private theorem rank_shift (x : τ.toShape.Vertex) : T.wrap.rank (shift τ x) = T.rank x :=
  (transfer τ).rank'_old T (newData τ) (old_shift τ x)

/-- New vertices are ranked after all old ones, in the order of `newData`. -/
private theorem rank_new {w : τ.wrap.toShape.Vertex} (h : old τ w = none) :
    T.wrap.rank w = Finset.univ.sup T.rank + 1 + (newData τ).rank w :=
  (transfer τ).rank'_new T (newData τ) h

/-- Old vertices are ranked before new ones. -/
private theorem rank_old_lt_new {w w' : τ.wrap.toShape.Vertex} {x : τ.toShape.Vertex}
    (h : old τ w = some x) (h' : old τ w' = none) : T.wrap.rank w < T.wrap.rank w' :=
  (transfer τ).rank'_old_lt_new T (newData τ) h h'

/-- The new square has only the two new boundary circles as later neighbors. -/
private theorem laterDegree_sqZero : T.wrap.laterDegree (.inl (sqZero τ)) ≤ 2 := by
  unfold Traversal.laterDegree
  refine card_le_of_forall_inr_lt (by change 2 ≤ τ.interior + 2 + 2; omega) _ ?_
  intro y hy
  obtain ⟨hadj, hr⟩ := (Finset.mem_filter.mp hy).2
  rcases y with t | c
  · exact (hadj : False).elim
  · refine ⟨c, rfl, ?_⟩
    by_contra hc
    obtain ⟨x, hx⟩ : ∃ x, old τ (.inr c) = some x := by
      cases h : old τ (.inr c) with
      | none => exact absurd (old_inr_eq_none τ h) hc
      | some x => exact ⟨x, rfl⟩
    exact absurd hr (not_lt.mpr (rank_old_lt_new T hx (old_sqZero τ)).le)

/-- The new boundary circles have no later neighbors. -/
private theorem laterDegree_low {c : Fin τ.wrap.toShape.circles} (hc : c.val < 2) :
    T.wrap.laterDegree (.inr c) = 0 := by
  unfold Traversal.laterDegree
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro (s | e) - ⟨hadj, hr⟩
  · by_cases hs : s.val = 0
    · have hs0 : s = sqZero τ := Fin.ext hs
      subst hs0
      rw [rank_new T (old_low τ hc), rank_new T (old_sqZero τ)] at hr
      have e1 : (newData τ).rank (.inr c) = c.val + 1 := rfl
      have e2 : (newData τ).rank (.inl (sqZero τ)) = 0 := rfl
      omega
    · exact (hadj : τ.wrap.toShape.index s c ≠ 0) (edge_low τ hs hc)
  · exact (hadj : False)

/-- An old boundary visited after all its old neighbors gains only the new square. -/
private theorem laterDegree_shift_le {c : Fin τ.toShape.circles} (h : T.laterDegree (.inr c) = 0) :
    T.wrap.laterDegree (shift τ (.inr c)) ≤ 1 := by
  unfold Traversal.laterDegree
  have hsub : Finset.univ.filter (fun y => τ.wrap.toShape.Adjacent (shift τ (.inr c)) y ∧
      T.wrap.rank (shift τ (.inr c)) < T.wrap.rank y) ⊆ {.inl (sqZero τ)} := by
    intro y hy
    obtain ⟨hadj, hr⟩ := (Finset.mem_filter.mp hy).2
    rw [Finset.mem_singleton]
    cases ho : old τ y with
    | none =>
      rcases y with t | e
      · rw [old_inl_eq_none τ ho]
      · exact (hadj : False).elim
    | some x =>
      exfalso
      have hy' := eq_shift_of_old τ ho
      subst hy'
      rw [adjacent_shift] at hadj
      rw [rank_shift, rank_shift] at hr
      have hmem : x ∈ Finset.univ.filter (fun y => τ.toShape.Adjacent (.inr c) y ∧
          T.rank (.inr c) < T.rank y) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hr⟩
      unfold Traversal.laterDegree at h
      rw [Finset.card_eq_zero] at h
      rw [h] at hmem
      exact Finset.notMem_empty _ hmem
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le

/-- Every changed vertex of the wrap is one of the three new vertices or one of the two old
boundaries. -/
private theorem mem_changed {w : τ.wrap.toShape.Vertex} (hw : w ∈ (transfer τ).changed) :
    old τ w = none ∨ w = shift τ (.inr τ.toShape.left) ∨ w = shift τ (.inr τ.toShape.right) := by
  rcases (Finset.mem_filter.mp hw).2 with h | ⟨u, hadj, hno⟩
  · exact Or.inl h
  · cases ho : old τ w with
    | none => exact Or.inl rfl
    | some x =>
      right
      have hwx := eq_shift_of_old τ ho
      subst hwx
      cases hu : old τ u with
      | some y =>
        exfalso
        have huy := eq_shift_of_old τ hu
        subst huy
        exact hno ⟨x, y, ho, hu, (adjacent_shift τ x y).mp hadj⟩
      | none =>
        rcases x with s | c
        · exfalso
          rcases u with t | e
          · exact (hadj : False)
          · have he := old_inr_eq_none τ hu
            exact (hadj : τ.wrap.toShape.index (shiftSq τ s) e ≠ 0)
              (edge_low τ (s := s.val + 1) (Nat.add_one_ne_zero _) he)
        · rcases u with t | e
          · have ht := old_inl_eq_none τ hu
            subst ht
            have h4 : (shiftCi τ c).val < 4 := by
              by_contra h4
              have h0 : τ.wrap.edge 0 (shiftCi τ c).val ≠ 0 := hadj
              rw [edge_zero, ite_eq_right h4] at h0
              exact h0 rfl
            have hc : c.val < 2 := by
              have : (shiftCi τ c).val = c.val + 2 := rfl
              omega
            rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h0 | h1
            · left
              have : c = τ.toShape.left := Fin.ext (show c.val = 0 by omega)
              rw [this]
            · right
              have : c = τ.toShape.right := Fin.ext (show c.val = 1 by omega)
              rw [this]
          · exact (hadj : False).elim

/-- A new vertex of the wrap is never exceptional (any `T`). -/
private theorem not_isExceptional_of_old_eq_none {w : τ.wrap.toShape.Vertex}
    (hw : old τ w = none) : ¬T.wrap.IsExceptional w := by
  apply Traversal.not_isExceptional_of_laterDegree_le
  rcases w with s | c
  · rw [old_inl_eq_none τ hw]
    exact laterDegree_sqZero T
  · rw [laterDegree_low T (old_inr_eq_none τ hw)]
    exact Nat.zero_le _

/-- If both old boundaries are visited after their neighbors, no changed vertex is
exceptional. -/
private theorem not_isExceptional_of_changed (hT : BoundaryLast T) {w : τ.wrap.toShape.Vertex}
    (hw : w ∈ (transfer τ).changed) : ¬T.wrap.IsExceptional w := by
  rcases mem_changed hw with h | h | h
  · exact not_isExceptional_of_old_eq_none T h
  · apply Traversal.not_isExceptional_of_laterDegree_le
    rw [h]
    exact laterDegree_shift_le T hT.1
  · apply Traversal.not_isExceptional_of_laterDegree_le
    rw [h]
    exact laterDegree_shift_le T hT.2

/-- **Sharp wrap lemma.** Wrapping creates no exceptional vertex when both boundaries are
visited after all their neighbors. -/
private theorem exceptionalCount_wrap_le (hT : BoundaryLast T) :
    T.wrap.exceptionalCount ≤ T.exceptionalCount := by
  have h := (transfer τ).transfer_exceptionalCount_le T (newData τ)
  have h0 : (transfer τ).changed.filter (T.transfer (transfer τ) (newData τ)).IsExceptional =
      ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w hw
    exact not_isExceptional_of_changed T hT hw
  rw [h0, Finset.card_empty, Nat.add_zero] at h
  exact h

/-- The new boundary circles are visited after all their neighbors. -/
private theorem boundaryLast_wrap : BoundaryLast T.wrap :=
  ⟨laterDegree_low T (c := τ.wrap.toShape.left) (show 0 < 2 by omega),
    laterDegree_low T (c := τ.wrap.toShape.right) (show 1 < 2 by omega)⟩

/-- A wrap creates no new root. -/
private theorem roots_card_wrap_le : T.wrap.roots.card ≤ T.roots.card := by
  have h := (transfer τ).transfer_roots_card_le T (newData τ)
  have h1 : (transfer τ).orphans T = ∅ := by
    rw [Transfer.orphans, Finset.filter_eq_empty_iff]
    rintro w - ⟨v, hv, hvr, hk⟩
    apply hk
    have hw := eq_shift_of_old τ hv
    subst hw
    exact ⟨v, shift τ (T.parent v), hv, hvr, old_shift τ _,
      (adjacent_shift τ _ _).mpr (T.parent_adj v hvr)⟩
  have h2 : Finset.univ.filter (fun w => (transfer τ).old w = none ∧
      (newData τ).parent w = none) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro (s | c) - ⟨-, h⟩ <;> simp [newData] at h
  rw [h1, h2, Finset.card_empty, Nat.add_zero] at h
  exact h

/-- **Wrap lemma, any traversal.** Only the two old boundaries can become exceptional. -/
private theorem exceptionalCount_wrap_le_add_two :
    T.wrap.exceptionalCount ≤ T.exceptionalCount + 2 := by
  have h := (transfer τ).transfer_exceptionalCount_le T (newData τ)
  have hsub : (transfer τ).changed.filter (T.transfer (transfer τ) (newData τ)).IsExceptional ⊆
      {shift τ (.inr τ.toShape.left), shift τ (.inr τ.toShape.right)} := by
    intro w hw
    obtain ⟨hwc, hwe⟩ := Finset.mem_filter.mp hw
    rcases mem_changed hwc with h0 | h1 | h2
    · exact absurd hwe (not_isExceptional_of_old_eq_none T h0)
    · rw [h1]
      exact Finset.mem_insert_self _ _
    · rw [h2]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact h.trans (Nat.add_le_add_left ((Finset.card_le_card hsub).trans Finset.card_le_two) _)

end Wrap

/-! ## The deep-rooted traversal of a stem -/

/-- Wrap `k` times: the traversal of `stem k τ₀` that starts with `T₀` on the innermost piece
and then visits the wrap squares from the inside out, each followed by its two outer circles. -/
noncomputable def stemTraversal (τ₀ : FramedShape) (T₀ : Traversal τ₀.toShape) :
    (k : ℕ) → Traversal (FramedShape.stem k τ₀).toShape
  | 0 => T₀
  | k + 1 => (stemTraversal τ₀ T₀ k).wrap

/-- **Generic wrap transfer.** Any number of wraps of any traversal creates at most two
exceptional vertices. -/
theorem stemTraversal_exceptionalCount_le (τ₀ : FramedShape) (T₀ : Traversal τ₀.toShape)
    (k : ℕ) : (stemTraversal τ₀ T₀ k).exceptionalCount ≤ T₀.exceptionalCount + 2 := by
  rcases k with _ | k
  · exact Nat.le_add_right _ _
  · induction k with
    | zero => exact Wrap.exceptionalCount_wrap_le_add_two T₀
    | succ k ih =>
      exact (Wrap.exceptionalCount_wrap_le _ (Wrap.boundaryLast_wrap _)).trans ih

/-- If both boundary circles are visited after all their neighbors, no exceptional vertex is
created. -/
theorem stemTraversal_exceptionalCount_le_of_boundaryLast (τ₀ : FramedShape)
    (T₀ : Traversal τ₀.toShape) (hL : T₀.laterDegree (.inr τ₀.toShape.left) = 0)
    (hR : T₀.laterDegree (.inr τ₀.toShape.right) = 0) (k : ℕ) :
    (stemTraversal τ₀ T₀ k).exceptionalCount ≤ T₀.exceptionalCount := by
  have h₀ : BoundaryLast T₀ := ⟨hL, hR⟩
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hk : BoundaryLast (stemTraversal τ₀ T₀ k) := by
      rcases k with _ | k
      · exact h₀
      · exact Wrap.boundaryLast_wrap _
    exact (Wrap.exceptionalCount_wrap_le _ hk).trans ih

/-- Wraps create no new root. -/
theorem stemTraversal_roots_card_le (τ₀ : FramedShape) (T₀ : Traversal τ₀.toShape) (k : ℕ) :
    (stemTraversal τ₀ T₀ k).roots.card ≤ T₀.roots.card := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (Wrap.roots_card_wrap_le _).trans ih

/-! ## The leaf rooted at its interior circle -/

/-- The interior circle `2` of the leaf. -/
def leafMid : Fin FramedShape.leaf.toShape.circles := ⟨2, by decide⟩

/-- The leaf square. -/
def leafSq : Fin FramedShape.leaf.toShape.squares := ⟨0, by decide⟩

/-- The leaf has index one at the boundary circles and two at the interior circle. -/
theorem leaf_index_eq (s : Fin FramedShape.leaf.toShape.squares)
    (c : Fin FramedShape.leaf.toShape.circles) :
    FramedShape.leaf.toShape.index s c = if c.val < 2 then 1 else 2 := by
  have hs : s.val = 0 := by
    have h : s.val < 1 := s.isLt
    omega
  have hc : c.val < 3 := c.isLt
  show FramedShape.leaf.edge s.val c.val = _
  simp only [FramedShape.leaf, hs, ite_true]
  split_ifs <;> omega

/-- Circle `2`, then the square, then circles `0` and `1`. -/
def leafTraversal : Traversal FramedShape.leaf.toShape where
  roots := {.inr leafMid}
  rank
    | .inl _ => 1
    | .inr c => if c.val = 2 then 0 else c.val + 2
  rank_injective := by
    rintro (s | c) (s' | c') h
    · have h1 : s.val < 1 := s.isLt
      have h2 : s'.val < 1 := s'.isLt
      exact congrArg Sum.inl (Fin.ext (by omega))
    · simp only at h
      split_ifs at h
      omega
    · simp only at h
      split_ifs at h
      omega
    · simp only at h
      exact congrArg Sum.inr (Fin.ext (by split_ifs at h <;> omega))
  parent
    | .inl _ => .inr leafMid
    | .inr _ => .inl leafSq
  parent_adj := by
    rintro (s | c) hx
    · show FramedShape.leaf.toShape.index s leafMid ≠ 0
      rw [leaf_index_eq]
      simp [leafMid]
    · have hc2 : c.val ≠ 2 := fun h => hx (Finset.mem_singleton.mpr
        (congrArg Sum.inr (Fin.ext h)))
      have hc : c.val < 3 := c.isLt
      show FramedShape.leaf.toShape.index leafSq c ≠ 0
      rw [leaf_index_eq]
      rw [ite_eq_left (by omega)]
      exact one_ne_zero
  parent_lt := by
    rintro (s | c) hx
    · show (if leafMid.val = 2 then 0 else leafMid.val + 2) < 1
      simp [leafMid]
    · have hc2 : c.val ≠ 2 := fun h => hx (Finset.mem_singleton.mpr
        (congrArg Sum.inr (Fin.ext h)))
      show 1 < (if c.val = 2 then 0 else c.val + 2)
      rw [ite_eq_right hc2]
      omega

/-- A circle of the leaf has at most the square as a later neighbor. -/
private theorem leafTraversal_laterDegree_inr_le (c : Fin FramedShape.leaf.toShape.circles) :
    leafTraversal.laterDegree (.inr c) ≤ 1 := by
  unfold Traversal.laterDegree
  have hsub : Finset.univ.filter (fun y => FramedShape.leaf.toShape.Adjacent (.inr c) y ∧
      leafTraversal.rank (.inr c) < leafTraversal.rank y) ⊆ {.inl leafSq} := by
    rintro (s | e) hy
    · have hs : s = leafSq := by
        have h : s.val < 1 := s.isLt
        exact Fin.ext (show s.val = 0 by omega)
      rw [hs]
      exact Finset.mem_singleton_self _
    · exact ((Finset.mem_filter.mp hy).2.1 : False).elim
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le

/-- The boundary circles of the leaf are visited after the square. -/
private theorem leafTraversal_laterDegree_boundary (c : Fin FramedShape.leaf.toShape.circles)
    (hc : c.val < 2) : leafTraversal.laterDegree (.inr c) = 0 := by
  unfold Traversal.laterDegree
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro (s | e) - ⟨hadj, hr⟩
  · have hr' : (if c.val = 2 then 0 else c.val + 2) < 1 := hr
    rw [ite_eq_right (by omega)] at hr'
    omega
  · exact (hadj : False).elim

/-- The leaf square has only the two boundary circles as later neighbors. -/
private theorem leafTraversal_laterDegree_inl_le (s : Fin FramedShape.leaf.toShape.squares) :
    leafTraversal.laterDegree (.inl s) ≤ 2 := by
  unfold Traversal.laterDegree
  refine card_le_of_forall_inr_lt (by decide) _ ?_
  rintro (t | c) hy
  · exact ((Finset.mem_filter.mp hy).2.1 : False).elim
  · have hr : 1 < (if c.val = 2 then 0 else c.val + 2) := (Finset.mem_filter.mp hy).2.2
    have hc : c.val < 3 := c.isLt
    have hc2 : c.val ≠ 2 := by
      intro h
      rw [ite_eq_left h] at hr
      omega
    exact ⟨c, rfl, by omega⟩

/-- The leaf traversal visits both boundaries last and has no exceptional vertex and one
root. -/
private theorem leafTraversal_spec :
    BoundaryLast leafTraversal ∧ leafTraversal.exceptionalCount = 0 ∧
      leafTraversal.roots.card = 1 := by
  refine ⟨⟨leafTraversal_laterDegree_boundary _ (by decide),
    leafTraversal_laterDegree_boundary _ (by decide)⟩, ?_, Finset.card_singleton _⟩
  unfold Traversal.exceptionalCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro (s | c) -
  · exact Traversal.not_isExceptional_of_laterDegree_le _ _ (leafTraversal_laterDegree_inl_le s)
  · exact Traversal.not_isExceptional_of_laterDegree_le _ _ (leafTraversal_laterDegree_inr_le c)

/-- **Stems.** Every `g_l = stem l leaf` has a traversal with no exceptional vertex and at most
one root. -/
theorem stem_leafTraversal_spec (l : ℕ) :
    (stemTraversal FramedShape.leaf leafTraversal l).exceptionalCount = 0 ∧
      (stemTraversal FramedShape.leaf leafTraversal l).roots.card ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := leafTraversal_spec
  exact ⟨Nat.le_zero.mp
    (h1 ▸ stemTraversal_exceptionalCount_le_of_boundaryLast _ _ h0.1 h0.2 l),
    h2 ▸ stemTraversal_roots_card_le _ _ l⟩

/-! ## `M(a,b)` rooted at its square -/

/-- One square on the two boundary circles, with Hermite indices `a` (left) and `b` (right). -/
def oneSquareFramed (a b : ℕ) : FramedShape where
  squares := 1
  interior := 0
  edge s c := if s = 0 then (if c = 0 then a else if c = 1 then b else 0) else 0

/-- The square-rooted traversal of `M(a,b)`: the square, then both circles. -/
def baseTraversal (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Traversal (oneSquareFramed a b).toShape where
  roots := {.inl ⟨0, by show 0 < 1; omega⟩}
  rank
    | .inl _ => 0
    | .inr c => c.val + 1
  rank_injective := by
    rintro (s | c) (s' | c') h
    · have h1 : s.val < 1 := s.isLt
      have h2 : s'.val < 1 := s'.isLt
      exact congrArg Sum.inl (Fin.ext (by omega))
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · simp only [Nat.add_right_cancel_iff] at h
      exact congrArg Sum.inr (Fin.ext h)
  parent
    | .inl s => .inl s
    | .inr _ => .inl ⟨0, by show 0 < 1; omega⟩
  parent_adj := by
    rintro (s | c) hx
    · exfalso
      apply hx
      have : s.val < 1 := s.isLt
      rw [Finset.mem_singleton]
      exact congrArg Sum.inl (Fin.ext (by simp; omega))
    · have hc : c.val < 2 := c.isLt
      show (GeometricWord.oneSquareFramed a b).edge 0 c.val ≠ 0
      simp only [GeometricWord.oneSquareFramed, ite_true]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h0 | h1
      · rw [ite_eq_left (by omega)]
        exact ha
      · rw [ite_eq_right (by omega), ite_eq_left h1]
        exact hb
  parent_lt := by
    rintro (s | c) hx
    · exfalso
      apply hx
      have : s.val < 1 := s.isLt
      rw [Finset.mem_singleton]
      exact congrArg Sum.inl (Fin.ext (by simp; omega))
    · show 0 < c.val + 1
      omega

/-- The circles of `M(a,b)` have no later neighbors. -/
private theorem baseTraversal_laterDegree_inr (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (c : Fin (GeometricWord.oneSquareFramed a b).toShape.circles) :
    (baseTraversal a b ha hb).laterDegree (.inr c) = 0 := by
  unfold Traversal.laterDegree
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro (s | e) - ⟨hadj, hr⟩
  · exact absurd hr (by show ¬(c.val + 1 < 0); omega)
  · exact (hadj : False)

/-- The square of `M(a,b)` has at most the two circles as later neighbors. -/
private theorem baseTraversal_laterDegree_inl (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (s : Fin (GeometricWord.oneSquareFramed a b).toShape.squares) :
    (baseTraversal a b ha hb).laterDegree (.inl s) ≤ 2 := by
  unfold Traversal.laterDegree
  refine card_le_of_forall_inr_lt le_rfl _ ?_
  rintro (t | c) hy
  · exact ((Finset.mem_filter.mp hy).2.1 : False).elim
  · exact ⟨c, rfl, c.isLt⟩

/-- `M(a,b)`: no exceptional vertex, one root. -/
theorem baseTraversal_spec (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (baseTraversal a b ha hb).exceptionalCount = 0 ∧
      (baseTraversal a b ha hb).roots.card = 1 := by
  refine ⟨?_, Finset.card_singleton _⟩
  unfold Traversal.exceptionalCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro (s | c) -
  · exact Traversal.not_isExceptional_of_laterDegree_le _ _
      (baseTraversal_laterDegree_inl a b ha hb s)
  · apply Traversal.not_isExceptional_of_laterDegree_le
    rw [baseTraversal_laterDegree_inr]
    exact Nat.zero_le _

end GeometricWord

namespace FramedShape

/-! ## Exponent, Hermite weight, degrees, indices and admissibility along stems -/

/-- A stem `wrap^k τ` has `2k` more interior circles. -/
theorem stem_interior (k : ℕ) (τ : FramedShape) : (stem k τ).interior = τ.interior + 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (stem k τ).interior + 2 = τ.interior + 2 * (k + 1)
    rw [ih]
    ring

/-- The total index of a framed shape as a double sum over ranges. -/
private theorem totalIndex_eq_sum_range (σ : FramedShape) :
    GeometricWord.totalIndex σ.toShape =
      ∑ s ∈ Finset.range σ.squares, ∑ c ∈ Finset.range (σ.interior + 2), σ.edge s c := by
  unfold GeometricWord.totalIndex
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun s _ => Fin.sum_univ_eq_sum_range (fun c => σ.edge s.val c) _)

/-- A wrap adds total index `4`. -/
private theorem totalIndex_wrap (σ : FramedShape) :
    GeometricWord.totalIndex σ.wrap.toShape = GeometricWord.totalIndex σ.toShape + 4 := by
  rw [totalIndex_eq_sum_range, totalIndex_eq_sum_range]
  show ∑ s ∈ Finset.range (σ.squares + 1), ∑ c ∈ Finset.range (σ.interior + 2 + 2),
      σ.wrap.edge s c = _
  have hrow : ∀ s ∈ Finset.range σ.squares,
      ∑ c ∈ Finset.range (σ.interior + 2 + 2), σ.wrap.edge (s + 1) c =
        ∑ c ∈ Finset.range (σ.interior + 2), σ.edge s c := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [Finset.sum_range_succ', Finset.sum_range_succ',
      GeometricWord.Wrap.edge_low σ (Nat.add_one_ne_zero s) (show 0 < 2 by norm_num),
      GeometricWord.Wrap.edge_low σ (Nat.add_one_ne_zero s) (show 0 + 1 < 2 by norm_num),
      add_zero, add_zero]
    exact Finset.sum_congr rfl
      (fun c hc => GeometricWord.Wrap.edge_shift σ hs (Finset.mem_range.mp hc))
  have h0 : ∑ c ∈ Finset.range (σ.interior + 2 + 2), σ.wrap.edge 0 c = 4 := by
    simp only [GeometricWord.Wrap.edge_zero]
    rw [Finset.sum_boole, Nat.cast_id]
    have hf : (Finset.range (σ.interior + 2 + 2)).filter (fun c => c < 4) = Finset.range 4 := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range]
  rw [Finset.sum_range_succ', h0, Finset.sum_congr rfl hrow]

/-- A wrap keeps `2·squares + circles − 1 − totalIndex`. -/
private theorem twiceExponent_wrap (σ : FramedShape) :
    GeometricWord.twiceExponent σ.wrap.toShape = GeometricWord.twiceExponent σ.toShape := by
  unfold GeometricWord.twiceExponent
  rw [totalIndex_wrap]
  show 2 * ((σ.squares + 1 : ℕ) : ℤ) + ((σ.interior + 2 + 2 : ℕ) : ℤ) - 1 -
      ((GeometricWord.totalIndex σ.toShape + 4 : ℕ) : ℤ) =
    2 * (σ.squares : ℤ) + ((σ.interior + 2 : ℕ) : ℤ) - 1 - (GeometricWord.totalIndex σ.toShape : ℤ)
  push_cast
  ring

/-- Stems keep the exponent. -/
theorem twiceExponent_stem (k : ℕ) (τ : FramedShape) :
    GeometricWord.twiceExponent (stem k τ).toShape = GeometricWord.twiceExponent τ.toShape := by
  induction k with
  | zero => rfl
  | succ k ih => exact (twiceExponent_wrap (stem k τ)).trans ih

/-- The Hermite weight of a framed shape as a double product over ranges. -/
private theorem hermiteFactorialWeight_eq_prod_range (σ : FramedShape) :
    GeometricWord.hermiteFactorialWeight σ.toShape =
      ∏ s ∈ Finset.range σ.squares, ∏ c ∈ Finset.range (σ.interior + 2),
        (σ.edge s c).factorial := by
  unfold GeometricWord.hermiteFactorialWeight
  rw [← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl
    (fun s _ => Fin.prod_univ_eq_prod_range (fun c => (σ.edge s.val c).factorial) _)

/-- A wrap keeps `∏ index!` (the new edges have `1! = 1`). -/
private theorem hermiteFactorialWeight_wrap (σ : FramedShape) :
    GeometricWord.hermiteFactorialWeight σ.wrap.toShape =
      GeometricWord.hermiteFactorialWeight σ.toShape := by
  rw [hermiteFactorialWeight_eq_prod_range, hermiteFactorialWeight_eq_prod_range]
  show ∏ s ∈ Finset.range (σ.squares + 1), ∏ c ∈ Finset.range (σ.interior + 2 + 2),
      (σ.wrap.edge s c).factorial = _
  have hrow : ∀ s ∈ Finset.range σ.squares,
      ∏ c ∈ Finset.range (σ.interior + 2 + 2), (σ.wrap.edge (s + 1) c).factorial =
        ∏ c ∈ Finset.range (σ.interior + 2), (σ.edge s c).factorial := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [Finset.prod_range_succ', Finset.prod_range_succ',
      GeometricWord.Wrap.edge_low σ (Nat.add_one_ne_zero s) (show 0 < 2 by norm_num),
      GeometricWord.Wrap.edge_low σ (Nat.add_one_ne_zero s) (show 0 + 1 < 2 by norm_num),
      Nat.factorial_zero, mul_one, mul_one]
    exact Finset.prod_congr rfl (fun c hc =>
      congrArg Nat.factorial (GeometricWord.Wrap.edge_shift σ hs (Finset.mem_range.mp hc)))
  have h0 : ∏ c ∈ Finset.range (σ.interior + 2 + 2), (σ.wrap.edge 0 c).factorial = 1 := by
    apply Finset.prod_eq_one
    intro c _
    rw [GeometricWord.Wrap.edge_zero]
    split_ifs <;> rfl
  rw [Finset.prod_range_succ', h0, mul_one, Finset.prod_congr rfl hrow]

/-- Stems keep the Hermite weight `∏ index!`. -/
theorem hermiteFactorialWeight_stem (k : ℕ) (τ : FramedShape) :
    GeometricWord.hermiteFactorialWeight (stem k τ).toShape =
      GeometricWord.hermiteFactorialWeight τ.toShape := by
  induction k with
  | zero => rfl
  | succ k ih => exact (hermiteFactorialWeight_wrap (stem k τ)).trans ih

/-- A neighbor of an old vertex of a wrap is the new square or an old neighbor. -/
private theorem wrap_adjacent_shift_cases (σ : FramedShape) (v : σ.toShape.Vertex)
    (y : σ.wrap.toShape.Vertex) (h : σ.wrap.toShape.Adjacent (GeometricWord.Wrap.shift σ v) y) :
    y = .inl (GeometricWord.Wrap.sqZero σ) ∨
      ∃ u, y = GeometricWord.Wrap.shift σ u ∧ σ.toShape.Adjacent v u := by
  cases ho : GeometricWord.Wrap.old σ y with
  | none =>
    rcases y with t | e
    · exact Or.inl (congrArg Sum.inl (GeometricWord.Wrap.old_inl_eq_none σ ho))
    · exfalso
      have he := GeometricWord.Wrap.old_inr_eq_none σ ho
      rcases v with s | c
      · exact (h : σ.wrap.toShape.index (GeometricWord.Wrap.shiftSq σ s) e ≠ 0)
          (GeometricWord.Wrap.edge_low σ (s := s.val + 1) (Nat.add_one_ne_zero _) he)
      · exact (h : False)
  | some u =>
    have hy := GeometricWord.Wrap.eq_shift_of_old σ ho
    subst hy
    exact Or.inr ⟨u, rfl, (GeometricWord.Wrap.adjacent_shift σ v u).mp h⟩

/-- An old vertex gains at most the new square as a neighbor. -/
private theorem activeDegree_wrap_shift_le (σ : FramedShape) (v : σ.toShape.Vertex) :
    GeometricWord.activeDegree σ.wrap.toShape (GeometricWord.Wrap.shift σ v) ≤
      GeometricWord.activeDegree σ.toShape v + 1 := by
  unfold GeometricWord.activeDegree
  have hsub : Finset.univ.filter
      (fun y => σ.wrap.toShape.Adjacent (GeometricWord.Wrap.shift σ v) y) ⊆
      insert (Sum.inl (GeometricWord.Wrap.sqZero σ) : σ.wrap.toShape.Vertex)
        ((Finset.univ.filter (fun u => σ.toShape.Adjacent v u)).image
          (GeometricWord.Wrap.shift σ)) := by
    intro y hy
    rcases wrap_adjacent_shift_cases σ v y (Finset.mem_filter.mp hy).2 with h | ⟨u, rfl, hu⟩
    · rw [h]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le _))

/-- An old vertex not joined to the new square has at most its old degree. -/
private theorem activeDegree_wrap_shift_le_of_not_adj (σ : FramedShape)
    (v : σ.toShape.Vertex)
    (hv : ¬σ.wrap.toShape.Adjacent (GeometricWord.Wrap.shift σ v)
      (.inl (GeometricWord.Wrap.sqZero σ))) :
    GeometricWord.activeDegree σ.wrap.toShape (GeometricWord.Wrap.shift σ v) ≤
      GeometricWord.activeDegree σ.toShape v := by
  unfold GeometricWord.activeDegree
  have hsub : Finset.univ.filter
      (fun y => σ.wrap.toShape.Adjacent (GeometricWord.Wrap.shift σ v) y) ⊆
      (Finset.univ.filter (fun u => σ.toShape.Adjacent v u)).image
        (GeometricWord.Wrap.shift σ) := by
    intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    rcases wrap_adjacent_shift_cases σ v y hy' with h | ⟨u, rfl, hu⟩
    · rw [h] at hy'
      exact absurd hy' hv
    · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- The new square of a wrap has degree `≤ 4`. -/
private theorem activeDegree_wrap_sqZero_le (σ : FramedShape) :
    GeometricWord.activeDegree σ.wrap.toShape (.inl (GeometricWord.Wrap.sqZero σ)) ≤ 4 := by
  unfold GeometricWord.activeDegree
  refine GeometricWord.card_le_of_forall_inr_lt (by change 4 ≤ σ.interior + 2 + 2; omega) _ ?_
  rintro (t | c) hy
  · exact ((Finset.mem_filter.mp hy).2 : False).elim
  · have hadj : σ.wrap.edge 0 c.val ≠ 0 := (Finset.mem_filter.mp hy).2
    rw [GeometricWord.Wrap.edge_zero] at hadj
    refine ⟨c, rfl, ?_⟩
    by_contra h
    rw [ite_eq_right h] at hadj
    exact hadj rfl

/-- The new boundary circles of a wrap have degree `≤ 1`. -/
private theorem activeDegree_wrap_low_le (σ : FramedShape) (c : Fin σ.wrap.toShape.circles)
    (hc : c.val < 2) : GeometricWord.activeDegree σ.wrap.toShape (.inr c) ≤ 1 := by
  unfold GeometricWord.activeDegree
  have hsub : Finset.univ.filter (fun y => σ.wrap.toShape.Adjacent (.inr c) y) ⊆
      {.inl (GeometricWord.Wrap.sqZero σ)} := by
    rintro (s | e) hy
    · have hadj : σ.wrap.toShape.index s c ≠ 0 := (Finset.mem_filter.mp hy).2
      rw [Finset.mem_singleton]
      by_contra hne
      have hs : s.val ≠ 0 := fun h0 => hne (congrArg Sum.inl (Fin.ext h0))
      exact hadj (GeometricWord.Wrap.edge_low σ hs hc)
    · exact ((Finset.mem_filter.mp hy).2 : False).elim
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le

/-- One wrap step of the degree bound: every degree is `≤ M`, and the boundary circles have
degree `≤ M - 1` (they gain the next new square). -/
private theorem activeDegree_wrap_le (σ : FramedShape) {M : ℕ} (hM : 4 ≤ M)
    (h1 : ∀ x, GeometricWord.activeDegree σ.toShape x ≤ M)
    (h2 : ∀ c : Fin σ.toShape.circles, c.val < 2 →
      GeometricWord.activeDegree σ.toShape (.inr c) + 1 ≤ M) :
    (∀ x, GeometricWord.activeDegree σ.wrap.toShape x ≤ M) ∧
      ∀ c : Fin σ.wrap.toShape.circles, c.val < 2 →
        GeometricWord.activeDegree σ.wrap.toShape (.inr c) + 1 ≤ M := by
  refine ⟨fun x => ?_, fun c hc => ?_⟩
  · cases ho : GeometricWord.Wrap.old σ x with
    | none =>
      rcases x with s | c
      · rw [GeometricWord.Wrap.old_inl_eq_none σ ho]
        exact (activeDegree_wrap_sqZero_le σ).trans hM
      · exact (activeDegree_wrap_low_le σ c (GeometricWord.Wrap.old_inr_eq_none σ ho)).trans
          (by omega)
    | some v =>
      rw [GeometricWord.Wrap.eq_shift_of_old σ ho]
      rcases v with s | c
      · exact (activeDegree_wrap_shift_le_of_not_adj σ (.inl s) (fun h => h)).trans (h1 _)
      · by_cases hc : c.val < 2
        · exact (activeDegree_wrap_shift_le σ _).trans (h2 c hc)
        · refine (activeDegree_wrap_shift_le_of_not_adj σ _ ?_).trans (h1 _)
          intro hadj
          have h0 : σ.wrap.edge 0 (GeometricWord.Wrap.shiftCi σ c).val ≠ 0 := hadj
          have hci : (GeometricWord.Wrap.shiftCi σ c).val = c.val + 2 := rfl
          rw [GeometricWord.Wrap.edge_zero, ite_eq_right (by omega)] at h0
          exact h0 rfl
  · have h := activeDegree_wrap_low_le σ c hc
    omega

/-- Stems of a shape of degree `≤ Δ` have degree `≤ max (Δ + 1) 4`. -/
theorem activeDegree_stem_le (k : ℕ) (τ : FramedShape) {Δ : ℕ}
    (hΔ : ∀ x, GeometricWord.activeDegree τ.toShape x ≤ Δ) :
    ∀ x, GeometricWord.activeDegree (stem k τ).toShape x ≤ max (Δ + 1) 4 := by
  -- induct with the boundary circles one below the bound
  suffices h : (∀ x, GeometricWord.activeDegree (stem k τ).toShape x ≤ max (Δ + 1) 4) ∧
      ∀ c : Fin (stem k τ).toShape.circles, c.val < 2 →
        GeometricWord.activeDegree (stem k τ).toShape (.inr c) + 1 ≤ max (Δ + 1) 4 from h.1
  induction k with
  | zero =>
    refine ⟨fun x => (hΔ x).trans (by omega), fun c _ => ?_⟩
    have h : GeometricWord.activeDegree (stem 0 τ).toShape (.inr c) ≤ Δ := hΔ (.inr c)
    omega
  | succ k ih => exact activeDegree_wrap_le (stem k τ) (le_max_right _ _) ih.1 ih.2

/-- A wrap keeps an index bound `B ≥ 1` (the new indices are `1`). -/
private theorem index_wrap_le (σ : FramedShape) {B : ℕ} (hB : 1 ≤ B)
    (h : ∀ s c, σ.toShape.index s c ≤ B) : ∀ s c, σ.wrap.toShape.index s c ≤ B := by
  have hv : ∀ s c, σ.value s c ≤ B := by
    intro s c
    unfold FramedShape.value
    split_ifs with hlt
    · exact h ⟨s, hlt.1⟩ ⟨c, hlt.2⟩
    · exact Nat.zero_le _
  intro s c
  show σ.wrap.edge s.val c.val ≤ B
  simp only [FramedShape.wrap]
  split_ifs <;> first | omega | exact hv _ _

/-- Stems of a shape with indices `≤ I` have indices `≤ max I 1`. -/
theorem index_stem_le (k : ℕ) (τ : FramedShape) {I : ℕ}
    (hI : ∀ s c, τ.toShape.index s c ≤ I) : ∀ s c, (stem k τ).toShape.index s c ≤ max I 1 := by
  induction k with
  | zero => exact fun s c => (hI s c).trans (le_max_left _ _)
  | succ k ih => exact index_wrap_le (stem k τ) (le_max_right _ _) ih

/-- One wrap of an admissible framed shape is admissible: square `0` meets circles `0, …, 3`,
old squares and circles keep their old edges, and square `0` joins the new boundaries. -/
private theorem admissible_wrap {τ : FramedShape} (hτ : GeometricWord.Admissible τ.toShape) :
    GeometricWord.Admissible τ.wrap.toShape := by
  have h0 : ∀ c : Fin τ.wrap.toShape.circles, c.val < 4 →
      τ.wrap.toShape.index (GeometricWord.Wrap.sqZero τ) c ≠ 0 :=
    fun c hc => GeometricWord.Wrap.adj_sqZero τ c hc
  refine ⟨fun s => ?_, fun c => ?_, ?_⟩
  · by_cases hs : s.val = 0
    · have hs0 : s = GeometricWord.Wrap.sqZero τ := Fin.ext hs
      rw [hs0]
      exact ⟨⟨0, by change 0 < τ.interior + 2 + 2; omega⟩, h0 _ (by show (0 : ℕ) < 4; omega)⟩
    · have hlt : s.val - 1 < τ.toShape.squares := by
        have h := s.isLt
        change s.val < τ.squares + 1 at h
        change s.val - 1 < τ.squares
        omega
      obtain ⟨c, hc⟩ := hτ.square_active ⟨s.val - 1, hlt⟩
      have hs1 : s = GeometricWord.Wrap.shiftSq τ ⟨s.val - 1, hlt⟩ :=
        Fin.ext (show s.val = s.val - 1 + 1 by omega)
      refine ⟨GeometricWord.Wrap.shiftCi τ c, ?_⟩
      rw [hs1]
      show τ.wrap.edge (s.val - 1 + 1) (c.val + 2) ≠ 0
      rw [GeometricWord.Wrap.edge_shift τ hlt c.isLt]
      exact hc
  · by_cases hc : c.val < 4
    · exact ⟨GeometricWord.Wrap.sqZero τ, h0 c hc⟩
    · have hlt : c.val - 2 < τ.toShape.circles := by
        have h := c.isLt
        change c.val < τ.interior + 2 + 2 at h
        change c.val - 2 < τ.interior + 2
        omega
      obtain ⟨s, hs⟩ := hτ.circle_active ⟨c.val - 2, hlt⟩
      have hc2 : c = GeometricWord.Wrap.shiftCi τ ⟨c.val - 2, hlt⟩ :=
        Fin.ext (show c.val = c.val - 2 + 2 by omega)
      refine ⟨GeometricWord.Wrap.shiftSq τ s, ?_⟩
      rw [hc2]
      show τ.wrap.edge (s.val + 1) (c.val - 2 + 2) ≠ 0
      rw [GeometricWord.Wrap.edge_shift τ s.isLt hlt]
      exact hs
  · exact GeometricWord.Reach.step (GeometricWord.Wrap.sqZero τ) GeometricWord.Reach.base
      (Nat.pos_of_ne_zero (h0 _ (by show (0 : ℕ) < 4; omega)))
      (Nat.pos_of_ne_zero (h0 _ (by show (1 : ℕ) < 4; omega)))

/-- Wraps of an admissible framed shape are admissible (new squares carry four edges, the old
boundary hangs at the first new square, the new boundary is joined by square `0`). -/
theorem admissible_stem (k : ℕ) {τ : FramedShape} (hτ : GeometricWord.Admissible τ.toShape) :
    GeometricWord.Admissible (stem k τ).toShape := by
  induction k with
  | zero => exact hτ
  | succ k ih => exact admissible_wrap ih

/-- `w(wrap^k τ) = γ^{k/2} w(τ)` (`twiceExponent`, Hermite weight unchanged, `k` more squares). -/
theorem shapeWeight_stem (d k : ℕ) {γ : ℝ} (hγ : 0 < γ) (τ : FramedShape) :
    GeometricWord.shapeWeight d γ (stem k τ).toShape =
      γ ^ ((k : ℝ) / 2) * GeometricWord.shapeWeight d γ τ.toShape := by
  unfold GeometricWord.shapeWeight
  rw [twiceExponent_stem, hermiteFactorialWeight_stem]
  have hsq : ((stem k τ).toShape.squares : ℝ) / 2 =
      (k : ℝ) / 2 + (τ.toShape.squares : ℝ) / 2 := by
    rw [FramedShape.toShape_squares, FramedShape.toShape_squares, stem_squares]
    push_cast
    ring
  rw [hsq, Real.rpow_add hγ]
  ring

/-! ## The leaf and `M(a,b)` -/

/-- The leaf is admissible. -/
theorem leaf_admissible : GeometricWord.Admissible leaf.toShape := by
  have hidx : ∀ (s : Fin leaf.toShape.squares) (c : Fin leaf.toShape.circles),
      leaf.toShape.index s c ≠ 0 := by
    intro s c
    rw [GeometricWord.leaf_index_eq]
    split_ifs <;> omega
  refine ⟨fun s => ⟨⟨0, by decide⟩, hidx s _⟩, fun c => ⟨GeometricWord.leafSq, hidx _ c⟩, ?_⟩
  exact GeometricWord.Reach.step GeometricWord.leafSq GeometricWord.Reach.base
    (Nat.pos_of_ne_zero (hidx _ _)) (Nat.pos_of_ne_zero (hidx _ _))

/-- `M(a,b)` is admissible when `a, b ≠ 0`. -/
theorem oneSquare_admissible (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    GeometricWord.Admissible (GeometricWord.oneSquareFramed a b).toShape := by
  have hidx : ∀ (s : Fin (GeometricWord.oneSquareFramed a b).toShape.squares)
      (c : Fin (GeometricWord.oneSquareFramed a b).toShape.circles),
      (GeometricWord.oneSquareFramed a b).toShape.index s c ≠ 0 := by
    intro s c
    have hs : s.val = 0 := by
      have h : s.val < 1 := s.isLt
      omega
    have hc : c.val < 2 := c.isLt
    show (GeometricWord.oneSquareFramed a b).edge s.val c.val ≠ 0
    simp only [GeometricWord.oneSquareFramed, hs, ite_true]
    split_ifs <;> omega
  refine ⟨fun s => ⟨⟨0, by show 0 < 2; omega⟩, hidx s _⟩,
    fun c => ⟨⟨0, by show 0 < 1; omega⟩, hidx _ c⟩, ?_⟩
  exact GeometricWord.Reach.step ⟨0, by show 0 < 1; omega⟩ GeometricWord.Reach.base
    (Nat.pos_of_ne_zero (hidx _ _)) (Nat.pos_of_ne_zero (hidx _ _))

/-- The leaf has indices at most two. -/
theorem leaf_index_le (s : Fin leaf.toShape.squares) (c : Fin leaf.toShape.circles) :
    leaf.toShape.index s c ≤ 2 := by
  show leaf.edge s.val c.val ≤ 2
  simp only [leaf]
  split_ifs <;> omega

/-- The leaf has degree at most three. -/
theorem leaf_activeDegree_le (x : leaf.toShape.Vertex) :
    GeometricWord.activeDegree leaf.toShape x ≤ 3 := by
  exact (GeometricWord.activeDegree_le_size_sub_one _ x).trans
    (by show 1 + (1 + 2) - 1 ≤ 3; omega)

/-- The leaf has Hermite weight `∏ index! = 2`. -/
theorem leaf_hermiteFactorialWeight : GeometricWord.hermiteFactorialWeight leaf.toShape = 2 := by
  decide

/-- The leaf has exponent zero: `2·1 + 3 − 1 − 4 = 0`. -/
theorem leaf_twiceExponent : GeometricWord.twiceExponent leaf.toShape = 0 := by
  decide

/-- `M(a,b)` has indices at most `max a b`. -/
theorem oneSquare_index_le (a b : ℕ) (s : Fin (GeometricWord.oneSquareFramed a b).toShape.squares)
    (c : Fin (GeometricWord.oneSquareFramed a b).toShape.circles) :
    (GeometricWord.oneSquareFramed a b).toShape.index s c ≤ max a b := by
  show (GeometricWord.oneSquareFramed a b).edge s.val c.val ≤ max a b
  simp only [GeometricWord.oneSquareFramed]
  split_ifs <;> omega

/-- `M(a,b)` has degree at most two. -/
theorem oneSquare_activeDegree_le (a b : ℕ)
    (x : (GeometricWord.oneSquareFramed a b).toShape.Vertex) :
    GeometricWord.activeDegree (GeometricWord.oneSquareFramed a b).toShape x ≤ 2 := by
  exact (GeometricWord.activeDegree_le_size_sub_one _ x).trans
    (by show 1 + (0 + 2) - 1 ≤ 2; omega)

end FramedShape

end EllipsoidFitting.Graph



namespace EllipsoidFitting.Graph.GeometricWord
open scoped Classical

/-- The only changed vertices of a wrap that can be exceptional are the two old boundaries. -/
theorem wrap_changed_exceptional_card_le {τ : FramedShape} (T : Traversal τ.toShape) :
    ((Wrap.transfer τ).changed.filter T.wrap.IsExceptional).card≤2 := by
  have hsub : (Wrap.transfer τ).changed.filter T.wrap.IsExceptional ⊆
      {Wrap.shift τ (.inr τ.toShape.left),Wrap.shift τ (.inr τ.toShape.right)} := by
    intro w hw
    obtain ⟨hwc,hwe⟩ := Finset.mem_filter.mp hw
    rcases Wrap.mem_changed hwc with h0 | h1 | h2
    · exact absurd hwe (Wrap.not_isExceptional_of_old_eq_none T h0)
    · rw [h1]
      exact Finset.mem_insert_self _ _
    · rw [h2]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- After the first wrap the next wrap introduces no exceptional branching cost. -/
theorem wrap_changed_exceptional_eq_empty {τ : FramedShape} (T : Traversal τ.toShape)
    (hL : T.laterDegree (.inr τ.toShape.left)=0)
    (hR : T.laterDegree (.inr τ.toShape.right)=0) :
    (Wrap.transfer τ).changed.filter T.wrap.IsExceptional=∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro w hw
  exact Wrap.not_isExceptional_of_changed T ⟨hL,hR⟩ hw

/-- Both new boundaries lie after their neighbors in the wrapped traversal. -/
theorem wrap_boundary_laterDegree_eq_zero {τ : FramedShape} (T : Traversal τ.toShape) :
    T.wrap.laterDegree (.inr τ.wrap.toShape.left)=0 ∧
    T.wrap.laterDegree (.inr τ.wrap.toShape.right)=0 :=
  Wrap.boundaryLast_wrap T

end EllipsoidFitting.Graph.GeometricWord
