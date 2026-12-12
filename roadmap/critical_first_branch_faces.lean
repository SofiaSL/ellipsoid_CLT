import roadmap.critical_first_regular_ears

/-! # Common edges of first-collision branching circles

At a fixed copy, two distinct circles cannot cross the same clockwise gap.
Consequently distinct branching supports share at most a chord. When a
chord is shared, the two supports lie on opposite sides of it. -/

open scoped Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape

open private crosses_some_gap otherCopy_injective otherCopy_ne from roadmap.critical_first_regular_ears

private abbrev Copy := Fin 8
private abbrev Index := Fin 7

private def before (S : Finset Copy) (i : Copy) (a : Index) : Prop :=
  ∃ k : Index, k.val < a.val ∧ otherCopy i k ∈ S

private def after (S : Finset Copy) (i : Copy) (a : Index) : Prop :=
  ∃ k : Index, a.val < k.val ∧ otherCopy i k ∈ S

private theorem side_of_branch (S : Finset Copy) (i : Copy) (a : Index) (hi : i ∈ S)
    (hS : 2 < S.card) : before S i a ∨ after S i a := by
  obtain ⟨g,_,⟨u,hu,huS⟩,v,hv,hvS⟩ := crosses_some_gap S i hi hS
  by_cases h : u.val < a.val
  · exact .inl ⟨u,h,huS⟩
  · exact .inr ⟨v,by omega,hvS⟩

private theorem card_of_gap {S : Finset Copy} {i : Copy} {g : Fin 6} (h : crossesCopyGap S i g) :
    2 < S.card := by
  obtain ⟨hi,⟨a,ha,hA⟩,b,hb,hB⟩ := h
  have he : 1 < (S.erase i).card := Finset.one_lt_card.mpr
    ⟨_,Finset.mem_erase.mpr ⟨otherCopy_ne _ _,hA⟩,_,Finset.mem_erase.mpr ⟨otherCopy_ne _ _,hB⟩,
      fun eq => by have := congrArg Fin.val (otherCopy_injective i eq); omega⟩
  rw [Finset.card_erase_of_mem hi] at he
  omega

section Pattern
variable {f : DerivationTree →₀ ℝ} (w : Fin (2*4*(0+2)) → f.support)
  (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
  (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)

/-- The copies visited by a single circle class in the eight-copy trace. -/
noncomputable abbrev firstCircleCopies := classCopies p.circle (fun a => copyOf a.1)

include hp

/-- Three common copies identify a circle class uniquely. -/
theorem first_minimum_circle_intersection_le_two (x y : Quotient p.circle) (hne : x ≠ y) :
    ((classCopies p.circle (fun a => copyOf a.1) x) ∩
      (classCopies p.circle (fun a => copyOf a.1) y)).card ≤ 2 := by
  let S := firstCircleCopies w p x ∩ firstCircleCopies w p y
  by_contra! h
  change 2 < S.card at h
  obtain ⟨i,hi⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g,hg⟩ := crosses_some_gap S i hi h
  have lift (A : Finset Copy) (ha : S ⊆ A) : crossesCopyGap A i g := by
    obtain ⟨hI,⟨u,hu,hU⟩,v,hv,hV⟩ := hg
    exact ⟨ha hI,⟨u,hu,ha hU⟩,v,hv,ha hV⟩
  exact hne ((first_minimum_unique_gap_circle w p hp i g).unique
    (lift _ Finset.inter_subset_left) (lift _ Finset.inter_subset_right))

private theorem common_before {i : Copy} {a : Index} {x y : Quotient p.circle}
    (hix : i ∈ firstCircleCopies w p x) (hjx : otherCopy i a ∈ firstCircleCopies w p x)
    (hiy : i ∈ firstCircleCopies w p y) (hjy : otherCopy i a ∈ firstCircleCopies w p y)
    (hx : before (firstCircleCopies w p x) i a) (hy : before (firstCircleCopies w p y) i a) : x = y := by
  obtain ⟨u,hu,hU⟩ := hx
  obtain ⟨v,hv,hV⟩ := hy
  let g : Fin 6 := ⟨a.val-1,by omega⟩
  exact (first_minimum_unique_gap_circle w p hp i g).unique
    ⟨hix,⟨u,by dsimp [g]; omega,hU⟩,a,by dsimp [g]; omega,hjx⟩
    ⟨hiy,⟨v,by dsimp [g]; omega,hV⟩,a,by dsimp [g]; omega,hjy⟩

private theorem common_after {i : Copy} {a : Index} {x y : Quotient p.circle}
    (hix : i ∈ firstCircleCopies w p x) (hjx : otherCopy i a ∈ firstCircleCopies w p x)
    (hiy : i ∈ firstCircleCopies w p y) (hjy : otherCopy i a ∈ firstCircleCopies w p y)
    (hx : after (firstCircleCopies w p x) i a) (hy : after (firstCircleCopies w p y) i a) : x = y := by
  obtain ⟨u,hu,hU⟩ := hx
  obtain ⟨v,hv,hV⟩ := hy
  let g : Fin 6 := ⟨a.val,by omega⟩
  exact (first_minimum_unique_gap_circle w p hp i g).unique
    ⟨hix,⟨a,le_rfl,hjx⟩,u,hu,hU⟩ ⟨hiy,⟨a,le_rfl,hjy⟩,v,hv,hV⟩

/-- At a shared chord of distinct branching supports, all other vertices
of one support precede the opposite endpoint and all those of the other
follow it. In particular the shared copies are consecutive on each face. -/
theorem first_minimum_shared_chord_separates (i : Fin 8) (a : Fin 7) (x y : Quotient p.circle)
    (hne : x ≠ y) (hx : 2 < (firstCircleCopies w p x).card) (hy : 2 < (firstCircleCopies w p y).card)
    (hix : i ∈ firstCircleCopies w p x) (hjx : otherCopy i a ∈ firstCircleCopies w p x)
    (hiy : i ∈ firstCircleCopies w p y) (hjy : otherCopy i a ∈ firstCircleCopies w p y) :
    let separates := fun X Y : Finset (Fin 8) =>
      (∀ k : Fin 7, otherCopy i k ∈ X → k.val ≤ a.val) ∧
      (∀ k : Fin 7, otherCopy i k ∈ Y → a.val ≤ k.val)
    separates (firstCircleCopies w p x) (firstCircleCopies w p y) ∨ separates (firstCircleCopies w p y) (firstCircleCopies w p x) := by
  have hL := common_before w p hp hix hjx hiy hjy
  have hR := common_after w p hp hix hjx hiy hjy
  have boundL {S : Finset Copy} (h : ¬ after S i a) k (hk : otherCopy i k ∈ S) : k.val ≤ a.val :=
    le_of_not_gt fun h' => h ⟨k,h',hk⟩
  have boundR {S : Finset Copy} (h : ¬ before S i a) k (hk : otherCopy i k ∈ S) : a.val ≤ k.val :=
    le_of_not_gt fun h' => h ⟨k,h',hk⟩
  rcases side_of_branch _ i a hix hx with h | h
  · have hyl : ¬ before (firstCircleCopies w p y) i a := fun h' => hne (hL h h')
    have hyr := (side_of_branch _ i a hiy hy).resolve_left hyl
    exact .inl ⟨boundL (fun h' => hne (hR h' hyr)),boundR hyl⟩
  · have hyr : ¬ after (firstCircleCopies w p y) i a := fun h' => hne (hR h h')
    have hyl := (side_of_branch _ i a hiy hy).resolve_right hyr
    exact .inr ⟨boundL hyr,boundR (fun h' => hne (hL h' hyl))⟩

/-- Branching circles whose supports contain both endpoints of a prescribed chord. -/
noncomputable def firstChordBranchCircles (i : Fin 8) (a : Fin 7) : Finset (Quotient p.circle) :=
  Finset.univ.filter fun x => i ∈ firstCircleCopies w p x ∧ otherCopy i a ∈ firstCircleCopies w p x ∧ 2 < (firstCircleCopies w p x).card

/-- A fixed chord belongs to at most two branching circles. -/
theorem first_minimum_chord_incidence_le_two (i : Fin 8) (a : Fin 7) :
    (firstChordBranchCircles w p i a).card ≤ 2 := by
  let U := firstChordBranchCircles w p i a
  let L := U.filter fun x => before (firstCircleCopies w p x) i a
  let R := U.filter fun x => after (firstCircleCopies w p x) i a
  have ht x (h : x ∈ U) := (Finset.mem_filter.mp h).2
  have hl : L.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
    obtain ⟨hx,hX⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hY⟩ := Finset.mem_filter.mp hy
    exact common_before w p hp (ht _ hx).1 (ht _ hx).2.1 (ht _ hy).1 (ht _ hy).2.1 hX hY
  have hr : R.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
    obtain ⟨hx,hX⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hY⟩ := Finset.mem_filter.mp hy
    exact common_after w p hp (ht _ hx).1 (ht _ hx).2.1 (ht _ hy).1 (ht _ hy).2.1 hX hY
  have hsub : U ⊆ L ∪ R := by
    intro x hx
    rcases side_of_branch _ i a (ht _ hx).1 (ht _ hx).2.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,h⟩)
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  change U.card ≤ 2
  omega

/-- Each boundary edge belongs to exactly one branching circle. -/
theorem first_minimum_boundary_incidence (i : Fin 8) :
    (firstChordBranchCircles w p i 0).card = 1 := by
  obtain ⟨x,hx,hu⟩ := first_minimum_unique_gap_circle w p hp i 0
  have hm (y) : y ∈ firstChordBranchCircles w p i 0 ↔ crossesCopyGap (firstCircleCopies w p y) i 0 := by
    constructor
    · intro h
      obtain ⟨hi,hj,hc⟩ := (Finset.mem_filter.mp h).2
      rcases side_of_branch _ i 0 hi hc with ⟨k,hk,_⟩ | ⟨k,hk,hK⟩
      · exact False.elim (Nat.not_lt_zero _ hk)
      · exact ⟨hi,⟨0,le_rfl,hj⟩,k,hk,hK⟩
    · intro h
      have hc := card_of_gap h
      obtain ⟨hi,⟨a,ha,hA⟩,_⟩ := h
      have he : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero ha)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,he ▸ hA,hc⟩
  apply Finset.card_eq_one.mpr
  exact ⟨x,Finset.ext fun y => by
    rw [hm,Finset.mem_singleton]
    exact ⟨hu y,fun h => h ▸ hx⟩⟩

/-- The unique branching circle crossing a prescribed gap at a copy. -/
noncomputable def firstGapCircle (i : Fin 8) (g : Fin 6) : Quotient p.circle :=
  (first_minimum_unique_gap_circle w p hp i g).exists.choose

/-- For an interior chord, the two neighboring gaps determine whether it
is shared: it belongs to two branching circles exactly when their owners differ. -/
theorem first_minimum_interior_chord_incidence (i : Fin 8) (a : Fin 7) (h₀ : 0 < a.val) (h₆ : a.val < 6) :
    let l : Fin 6 := ⟨a.val-1,by omega⟩
    let r : Fin 6 := ⟨a.val,h₆⟩
    (firstChordBranchCircles w p i a).card = 2 ↔
      firstGapCircle w p hp i l ≠ firstGapCircle w p hp i r := by
  let l : Fin 6 := ⟨a.val-1,by omega⟩
  let r : Fin 6 := ⟨a.val,h₆⟩
  let x := firstGapCircle w p hp i l
  let y := firstGapCircle w p hp i r
  let U := firstChordBranchCircles w p i a
  have hx : crossesCopyGap (firstCircleCopies w p x) i l := (first_minimum_unique_gap_circle w p hp i l).exists.choose_spec
  have hy : crossesCopyGap (firstCircleCopies w p y) i r := (first_minimum_unique_gap_circle w p hp i r).exists.choose_spec
  have hl {u v : Quotient p.circle} (hu : crossesCopyGap (firstCircleCopies w p u) i l)
      (hv : crossesCopyGap (firstCircleCopies w p v) i l) := (first_minimum_unique_gap_circle w p hp i l).unique hu hv
  have hr {u v : Quotient p.circle} (hu : crossesCopyGap (firstCircleCopies w p u) i r)
      (hv : crossesCopyGap (firstCircleCopies w p v) i r) := (first_minimum_unique_gap_circle w p hp i r).unique hu hv
  have gapL : l.val = a.val-1 := rfl
  have gapR : r.val = a.val := rfl
  have locate (z) (hz : z ∈ U) : z = x ∨ z = y := by
    obtain ⟨hi,hj,hC⟩ := (Finset.mem_filter.mp hz).2
    rcases side_of_branch _ i a hi hC with ⟨u,hu,hU⟩ | ⟨v,hv,hV⟩
    · exact .inl (hl ⟨hi,⟨u,by omega,hU⟩,a,by omega,hj⟩ hx)
    · exact .inr (hr ⟨hi,⟨a,le_rfl,hj⟩,v,hv,hV⟩ hy)
  change U.card = 2 ↔ x ≠ y
  constructor
  · intro he hxy
    have hc : U.card ≤ 1 := Finset.card_le_one.mpr (fun u hu v hv => by
      have hu' := (locate u hu).elim id (·.trans hxy.symm)
      have hv' := (locate v hv).elim id (·.trans hxy.symm)
      exact hu'.trans hv'.symm)
    omega
  · intro hxy
    have hcx := card_of_gap hx
    have hcy := card_of_gap hy
    obtain ⟨hix,⟨u,hu,hU⟩,v,hv,hV⟩ := hx
    obtain ⟨hiy,⟨s,hs,hS⟩,t,ht,hT⟩ := hy
    have hv' : v.val = a.val := by
      by_contra he
      exact hxy (hr ⟨hix,⟨u,by omega,hU⟩,v,by omega,hV⟩ ⟨hiy,⟨s,hs,hS⟩,t,ht,hT⟩)
    have hs' : s.val = a.val := by
      by_contra he
      exact hxy (hl ⟨hix,⟨u,hu,hU⟩,v,hv,hV⟩ ⟨hiy,⟨s,by omega,hS⟩,t,by omega,hT⟩)
    have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hix,(Fin.ext hv' : v = a) ▸ hV,hcx⟩
    have hyU : y ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiy,(Fin.ext hs' : s = a) ▸ hS,hcy⟩
    have hn : 1 < U.card := Finset.one_lt_card.mpr ⟨x,hxU,y,hyU,hxy⟩
    exact Nat.le_antisymm (first_minimum_chord_incidence_le_two w p hp i a) hn

end Pattern
end EllipsoidFitting.Roadmap.ShortCollision
