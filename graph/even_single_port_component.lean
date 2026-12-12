import graph.cycle_ownership
import graph.parent_pairs
import Mathlib.Algebra.CharP.Two

/-!
# Even single port component

This module collects the following parts, each in its own section:

- `owner_route`: Genuine owner-restricted routes through cactus squares
- `even_single_port_component`: Even weighted components with one past port per height
-/

/-! ## `owner_route` -/

section

/-!
# Genuine owner-restricted routes through cactus squares

Restricting to a nonexterior owner gives an even-degree weighted graph. The
owned row has degree two. The finite cut-parity lemma connects its two own
ports while avoiding that square, without a connected-cycle-fiber assumption.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BipartiteShape

/-- Counting Fourier slots selected by a predicate of their circle endpoint. -/
theorem card_rowSlots_where (τ : BipartiteShape) (a : Fin τ.squares)
    (P : Fin τ.circles → Prop) :
    Fintype.card {s : τ.RowSlot a // P s.1} = ∑ c, if P c then τ.index a c else 0 := by
  classical
  let e : {s : τ.RowSlot a // P s.1} ≃
      Σ c : Fin τ.circles, {j : Fin (τ.index a c) // P c} :=
    { toFun := fun s => ⟨s.val.1, ⟨s.val.2, s.property⟩⟩
      invFun := fun s => ⟨⟨s.1, s.2.val⟩, s.2.property⟩
      left_inv := by rintro ⟨⟨c, j⟩, hp⟩; rfl
      right_inv := by rintro ⟨c, j, hp⟩; rfl }
  calc
    _ = ∑ c, Fintype.card {j : Fin (τ.index a c) // P c} := by
      rw [Fintype.card_congr e, Fintype.card_sigma]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases hp : P c <;> simp [hp]

end EllipsoidFitting.Graph.BipartiteShape

namespace EllipsoidFitting.Graph.SquareTree

open BipartiteShape

/-- Keep exactly the actual Fourier incidences with a specified own-cycle label. -/
noncomputable def ownedShape (t : SquareTree) (a : Fin t.encode.toShape.squares) :
    BipartiteShape := by
  classical
  exact
    { squares := t.encode.toShape.squares
      circles := t.encode.toShape.circles
      index := fun b c => @ite ℕ (t.circleOwner c = some a)
        (Classical.propDecidable _) (t.encode.toShape.index b c) 0
      left := t.encode.toShape.left
      right := t.encode.toShape.right }

theorem ownedShape_row_sum (t : SquareTree) (a b : Fin t.encode.toShape.squares) :
    (∑ c, (t.ownedShape a).index b c) =
      Fintype.card {s : t.encode.toShape.RowSlot b // t.circleOwner s.1 = some a} := by
  classical
  dsimp only [ownedShape]
  convert (card_rowSlots_where t.encode.toShape b (fun c => t.circleOwner c = some a)).symm using 1 <;>
    congr!

theorem ownedShape_own_row_sum (t : SquareTree) (a : Fin t.encode.toShape.squares) :
    (∑ c, (t.ownedShape a).index a c) = 2 := by
  rw [ownedShape_row_sum]
  exact t.card_ownedRowSlot a

/-- A nonexterior owner selects either the own pair or one parent pair in
any other row, so every selected row has even weighted degree. -/
theorem ownedShape_rows_even (t : SquareTree) (a b : Fin t.encode.toShape.squares) :
    Even (∑ c, (t.ownedShape a).index b c) := by
  classical
  by_cases hba : b = a
  · subst b
    rw [ownedShape_own_row_sum]
    exact ⟨1, rfl⟩
  rw [ownedShape_row_sum]
  obtain ⟨parent, hp, hrow⟩ := (cycleOwnership t).row b
  have hne : some b ≠ some a := fun h => hba (Option.some.inj h)
  by_cases hparent : parent = some a
  · have hequiv (s : t.encode.toShape.RowSlot b) :
        (t.circleOwner s.1 = some a) ↔ t.encode.toShape.ExteriorVertex b (.inr s.1) := by
      have hn : t.encode.toShape.index b s.1 ≠ 0 := by have h := s.2.isLt; omega
      have heq := hrow s.1 hn
      change t.circleOwner s.1 = _ at heq
      rw [heq]
      by_cases hext : t.encode.toShape.ExteriorVertex b (.inr s.1)
      · rw [ite_eq_left hext]
        exact iff_of_true hparent hext
      · rw [ite_eq_right hext]
        exact iff_of_false hne hext
    have hcard : Fintype.card {s : t.encode.toShape.RowSlot b // t.circleOwner s.1 = some a} = 2 := by
      calc
        _ = Fintype.card (t.encode.toShape.ParentRowSlot b) :=
          Fintype.card_congr (Equiv.subtypeEquivRight hequiv)
        _ = 2 := (encode_rowSlot_partition t b).1
    rw [hcard]
    exact ⟨1, rfl⟩
  · have hnone (s : t.encode.toShape.RowSlot b) : t.circleOwner s.1 ≠ some a := by
      have hn : t.encode.toShape.index b s.1 ≠ 0 := by have h := s.2.isLt; omega
      have heq := hrow s.1 hn
      change t.circleOwner s.1 = _ at heq
      rw [heq]
      by_cases hext : t.encode.toShape.ExteriorVertex b (.inr s.1)
      · rw [ite_eq_left hext]
        exact hparent
      · rw [ite_eq_right hext]
        exact hne
    have hcard : Fintype.card {s : t.encode.toShape.RowSlot b // t.circleOwner s.1 = some a} = 0 := by
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun s => hnone s.val s.property⟩
    rw [hcard]
    exact ⟨0, rfl⟩

private theorem column_sum_two_of_owner_some (t : SquareTree)
    (a : Fin t.encode.toShape.squares) (c : Fin t.encode.toShape.circles)
    (howner : t.circleOwner c = some a) :
    (∑ b, t.encode.toShape.index b c) = 2 := by
  have hleft : c ≠ t.encode.toShape.left := by
    intro heq
    subst c
    rw [circleOwner_left] at howner
    cases howner
  have hright : c ≠ t.encode.toShape.right := by
    intro heq
    subst c
    rw [circleOwner_right] at howner
    cases howner
  have hc2 : 2 ≤ c.val := by
    by_contra hn
    have hcases : c.val = 0 ∨ c.val = 1 := by omega
    rcases hcases with h0 | h1
    · exact hleft (Fin.ext h0)
    · exact hright (Fin.ext h1)
  have hc : c.val < t.encode.interior + 2 := c.isLt
  have hcol := Cactus.encode_regularColumns t.compress c.val
  rw [encode_compress] at hcol
  calc
    _ = t.encode.column c.val := by
      unfold FramedShape.column
      apply Finset.sum_congr rfl
      intro b _
      have hb : b.val < t.encode.squares := b.isLt
      change t.encode.edge b c = _
      simp only [FramedShape.value, hb, hc, and_self, ite_true]
    _ = 2 := by rw [hcol]; simp only [not_lt_of_ge hc2, ite_false, hc, ite_true]

/-- Owned circle columns have degree two and the omitted columns have degree zero. -/
theorem ownedShape_columns_even (t : SquareTree) (a : Fin t.encode.toShape.squares)
    (c : Fin t.encode.toShape.circles) : Even (∑ b, (t.ownedShape a).index b c) := by
  classical
  by_cases howner : t.circleOwner c = some a
  · have heq : (∑ b, (t.ownedShape a).index b c) = 2 := by
      dsimp only [ownedShape]
      simp only [ite_eq_left howner]
      exact column_sum_two_of_owner_some t a c howner
    rw [heq]
    exact ⟨1, rfl⟩
  · have heq : (∑ b, (t.ownedShape a).index b c) = 0 := by
      dsimp only [ownedShape]
      simp only [ite_eq_right howner, Finset.sum_const_zero]
    rw [heq]
    exact ⟨0, rfl⟩

/-- The two actual own slots connect inside their owner-restricted subshape
while avoiding their square. No connected-fiber premise is required. -/
theorem own_slots_reachAvoid_ownedShape (t : SquareTree) (a : Fin t.encode.toShape.squares)
    (s u : t.encode.toShape.RowSlot a)
    (hs : t.rowSlotOwner a s = some a) (hu : t.rowSlotOwner a u = some a) :
    (t.ownedShape a).ReachAvoid (.inl a) (.inr s.1) (.inr u.1) := by
  classical
  change t.circleOwner s.1 = some a at hs
  change t.circleOwner u.1 = some a at hu
  apply reachAvoid_of_even_degrees (t.ownedShape a) a
    (t.ownedShape_rows_even a) (t.ownedShape_columns_even a) (t.ownedShape_own_row_sum a)
  · dsimp only [ownedShape]
    rw [ite_eq_left hs]
    exact Nat.pos_of_ne_zero (by have h := s.2.isLt; omega)
  · dsimp only [ownedShape]
    rw [ite_eq_left hu]
    exact Nat.pos_of_ne_zero (by have h := u.2.isLt; omega)

/-- A route in the actual owner restriction is also a route in the original graph. -/
theorem ownedShape_reachAvoid_map (t : SquareTree) (a : Fin t.encode.toShape.squares)
    {v x y : t.encode.toShape.Vertex} (h : (t.ownedShape a).ReachAvoid v x y) :
    t.encode.toShape.ReachAvoid v x y := by
  have hadj (z w : t.encode.toShape.Vertex) (he : (t.ownedShape a).Adjacent z w) :
      t.encode.toShape.Adjacent z w := by
    cases z with
    | inl b =>
      cases w with
      | inl b' => exact he.elim
      | inr c =>
        dsimp only [ownedShape, Adjacent] at he
        change t.encode.toShape.index b c ≠ 0
        intro hz
        exact he (by simp only [hz, ite_self])
    | inr c =>
      cases w with
      | inl b =>
        dsimp only [ownedShape, Adjacent] at he
        change t.encode.toShape.index b c ≠ 0
        intro hz
        exact he (by simp only [hz, ite_self])
      | inr c' => exact he.elim
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact ih.tail ⟨hstep.1, hstep.2.1, hadj _ _ hstep.2.2⟩

/-- In particular the actual own pair is connected after deleting its square. -/
theorem own_slots_reachAvoid (t : SquareTree) (a : Fin t.encode.toShape.squares)
    (s u : t.encode.toShape.RowSlot a)
    (hs : t.rowSlotOwner a s = some a) (hu : t.rowSlotOwner a u = some a) :
    t.encode.toShape.ReachAvoid (.inl a) (.inr s.1) (.inr u.1) :=
  t.ownedShape_reachAvoid_map a (t.own_slots_reachAvoid_ownedShape a s u hs hu)

end EllipsoidFitting.Graph.SquareTree

end

/-! ## `even_single_port_component` -/

section

/-!
# Even weighted components with one past port per height

A row and circle carry nonnegative heights, and circle heights never exceed
adjacent row heights. Suppose that, at each row height, at most one original
Fourier slot descends to an older circle. In an even-degree graph every
connected component has a single height. The proof takes its maximal row
height: its color boundary is even and has at most one Fourier slot.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BipartiteShape

abbrev LocalFourierSlot (τ : BipartiteShape) := Σ a : Fin τ.squares, τ.RowSlot a

abbrev ColorBoundarySlot (τ : BipartiteShape)
    (P : Fin τ.squares → Prop) (Q : Fin τ.circles → Prop) :=
  {x : LocalFourierSlot τ // ¬(P x.1 ↔ Q x.2.1)}

private theorem colorBoundarySlot_card (τ : BipartiteShape)
    (P : Fin τ.squares → Prop) (Q : Fin τ.circles → Prop) :
    Nat.card (ColorBoundarySlot τ P Q)=
      ∑ a, ∑ c, if ¬(P a ↔ Q c) then τ.index a c else 0 := by
  classical
  let : ∀ a : Fin τ.squares, Fintype (τ.RowSlot a) := fun a => inferInstance
  let : Fintype (LocalFourierSlot τ) := inferInstance
  let : Fintype (ColorBoundarySlot τ P Q) := inferInstance
  let e : ColorBoundarySlot τ P Q ≃
      Σ a : Fin τ.squares, {s : τ.RowSlot a // ¬(P a ↔ Q s.1)} :=
    { toFun := fun x => ⟨x.val.1,⟨x.val.2,x.property⟩⟩
      invFun := fun x => ⟨⟨x.1,x.2.val⟩,x.2.property⟩
      left_inv := by rintro ⟨⟨a,s⟩,h⟩; rfl
      right_inv := by rintro ⟨a,s,h⟩; rfl }
  rw [Nat.card_eq_fintype_card,Fintype.card_congr e,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a _
  convert card_rowSlots_where τ a (fun c => ¬(P a ↔ Q c)) using 1 <;> congr!

/-- Every two-color boundary of a finite even-degree weighted graph has an
 even number of original Fourier slots. -/
theorem colorBoundarySlot_even (τ : BipartiteShape)
    (hrow : ∀ a, Even (∑ c, τ.index a c))
    (hcol : ∀ c, Even (∑ a, τ.index a c))
    (P : Fin τ.squares → Prop) (Q : Fin τ.circles → Prop) :
    Even (Nat.card (ColorBoundarySlot τ P Q)) := by
  classical
  rw [colorBoundarySlot_card]
  apply ZMod.natCast_eq_zero_iff_even.mp
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  have hterm (a : Fin τ.squares) (c : Fin τ.circles) :
      (if ¬(P a ↔ Q c) then (τ.index a c : ZMod 2) else 0)=
        (if P a then (τ.index a c : ZMod 2) else 0)+
          (if Q c then (τ.index a c : ZMod 2) else 0) := by
    by_cases hp : P a <;> by_cases hq : Q c <;> simp [hp,hq,CharTwo.add_self_eq_zero]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib]
  have hr : (∑ a, ∑ c, if P a then (τ.index a c : ZMod 2) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro a _
    by_cases hp : P a
    · simp only [hp,ite_true]
      rw [← Nat.cast_sum]
      exact ZMod.natCast_eq_zero_iff_even.mpr (hrow a)
    · simp only [hp,ite_false,Finset.sum_const_zero]
  have hc : (∑ a, ∑ c, if Q c then (τ.index a c : ZMod 2) else 0)=0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hq : Q c
    · simp only [hq,ite_true]
      rw [← Nat.cast_sum]
      exact ZMod.natCast_eq_zero_iff_even.mpr (hcol c)
    · simp only [hq,ite_false,Finset.sum_const_zero]
  rw [hr,hc,add_zero]

/-- A single older-circle Fourier port per row height prevents a finite
 even-degree component from changing height. No cycle-fiber classification
 or connectedness assumption on the whole graph is needed. -/
theorem row_height_eq_of_even_single_past_port (τ : BipartiteShape)
    (hrow : ∀ a, Even (∑ c, τ.index a c))
    (hcol : ∀ c, Even (∑ a, τ.index a c))
    (rowHeight : Fin τ.squares → ℕ) (circleHeight : Fin τ.circles → ℕ)
    (hle : ∀ a c, τ.index a c≠0 → circleHeight c ≤ rowHeight a)
    (hport : ∀ x y : LocalFourierSlot τ,
      rowHeight x.1=rowHeight y.1 →
      circleHeight x.2.1 < rowHeight x.1 →
      circleHeight y.2.1 < rowHeight y.1 → x=y)
    (a b : Fin τ.squares)
    (hab : Relation.ReflTransGen τ.Adjacent (.inl a) (.inl b)) :
    rowHeight a=rowHeight b := by
  classical
  let R (v : τ.Vertex) := Relation.ReflTransGen τ.Adjacent (.inl a) v
  have heq (u : Fin τ.squares) (c : Fin τ.circles) (huc : τ.index u c≠0) :
      R (.inl u) ↔ R (.inr c) := by
    constructor
    · intro h
      exact h.tail huc
    · intro h
      exact h.tail huc
  let A := Finset.univ.filter (fun u : Fin τ.squares => R (.inl u))
  let H := A.image rowHeight
  have hH : H.Nonempty :=
    ⟨rowHeight a,Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl⟩,rfl⟩⟩
  let M := H.max' hH
  obtain ⟨u,hu,huM⟩ := Finset.mem_image.mp (Finset.max'_mem H hH)
  have huR : R (.inl u) := (Finset.mem_filter.mp hu).2
  have hmax (v : Fin τ.squares) (hv : R (.inl v)) : rowHeight v ≤ M :=
    Finset.le_max' H _ (Finset.mem_image.mpr
      ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩)
  let P (v : Fin τ.squares) := R (.inl v) ∧ rowHeight v=M
  let Q (c : Fin τ.circles) := R (.inr c) ∧ circleHeight c=M
  have hcross (x : ColorBoundarySlot τ P Q) :
      P x.val.1 ∧ circleHeight x.val.2.1 < rowHeight x.val.1 := by
    have hpos : τ.index x.val.1 x.val.2.1≠0 :=
      Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le x.val.2.2.val) x.val.2.2.isLt)
    have hne := x.property
    by_cases hp : P x.val.1
    · have hqr := (heq _ _ hpos).mp hp.1
      have hqn : ¬Q x.val.2.1 := by tauto
      have hval : circleHeight x.val.2.1≠M := fun hh => hqn ⟨hqr,hh⟩
      exact ⟨hp,lt_of_le_of_ne (hle _ _ hpos) (by rw [hp.2]; exact hval)⟩
    · have hq : Q x.val.2.1 := by tauto
      have hpr := (heq _ _ hpos).mpr hq.1
      have hlo := hle _ _ hpos
      have hhi := hmax _ hpr
      have hf : rowHeight x.val.1=M := le_antisymm hhi (hq.2 ▸ hlo)
      exact False.elim (hp ⟨hpr,hf⟩)
  have hsub : Subsingleton (ColorBoundarySlot τ P Q) := by
    constructor
    intro x y
    apply Subtype.ext
    exact hport x.val y.val ((hcross x).1.2.trans (hcross y).1.2.symm)
      (hcross x).2 (hcross y).2
  let : ∀ v : Fin τ.squares, Fintype (τ.RowSlot v) := fun v => inferInstance
  let : Fintype (LocalFourierSlot τ) := inferInstance
  let : Fintype (ColorBoundarySlot τ P Q) := inferInstance
  have hsmall : Nat.card (ColorBoundarySlot τ P Q) ≤ 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  have heven := colorBoundarySlot_even τ hrow hcol P Q
  have hzero : Nat.card (ColorBoundarySlot τ P Q)=0 := by
    obtain ⟨n,hn⟩ := heven
    omega
  have hcolor (v : Fin τ.squares) (c : Fin τ.circles) (hvc : τ.index v c≠0) : P v ↔ Q c := by
    by_contra hn
    have hx : Nonempty (ColorBoundarySlot τ P Q) :=
      ⟨⟨⟨v,c,⟨0,Nat.pos_of_ne_zero hvc⟩⟩,hn⟩⟩
    have hncard : 0 < Nat.card (ColorBoundarySlot τ P Q) := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr hx
    omega
  let Color : τ.Vertex → Prop := Sum.elim P Q
  have hpathColor {v w : τ.Vertex} (hpath : Relation.ReflTransGen τ.Adjacent v w) :
      Color v ↔ Color w := by
    induction hpath with
    | refl => rfl
    | @tail z w hp hzw ih =>
      apply ih.trans
      cases z with
      | inl v =>
        cases w with
        | inl v' => exact False.elim hzw
        | inr c => exact hcolor v c hzw
      | inr c =>
        cases w with
        | inl v => exact (hcolor v c hzw).symm
        | inr c' => exact False.elim hzw
  have haP : P a := (hpathColor huR).mpr ⟨huR,huM⟩
  have hbP : P b := (hpathColor hab).mp haP
  exact haP.2.trans hbP.2.symm

end EllipsoidFitting.Graph.BipartiteShape

end
