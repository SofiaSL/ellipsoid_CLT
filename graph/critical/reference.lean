import graph.critical.boundary
import graph.critical.even_restriction_confinement
import graph.critical.E_only
import graph.core.global_owner_budget

/-!
# Reference

This module collects the following parts, each in its own section:

- `reference_past_ports`: All extra FIRST-row past ports are actual saved circle references
- `reference_confinement`: Even restriction confinement outside saved source/reference images
- `reference_owner_cut`: Actual owner cuts recovered from the saved reference lookup
- `reference_pair_partition`: Binary actual Wick stars outside the recovered reference cut
-/

/-! ## `reference_past_ports` -/

section

/-!
# All extra FIRST-row past ports are actual saved circle references

The only unsaved past port of a FIRST row is the literal left boundary.
Internal middle slots and a FIRST root's outgoing middle slot are saved.
This statement has no criticality or zero-middle-circle hypothesis.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- The first port remains a literal source slot; no mixed-row inference
is used for a middle circle. -/
theorem first_past_slot_left_or_reference {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (x : FourierSlotOccurrence (Shapes ts))
    (hf : squareFirst p (slotSquare ts x) = x.1.1)
    (hpast : circleFirst p (slotCircle ts x) < x.1.1) :
    x.1.2.2 = (Shapes ts x.1.1).left ∨ x ∈ criticalReferenceSlots p := by
  classical
  rcases first_row_past_circle_alternative ts d p h x.1.1 x.1.2.1 x.1.2.2
    (lt_of_le_of_lt (Nat.zero_le x.2.val) x.2.isLt) hf hpast with hF | ⟨hS,hm⟩
  · exact Or.inl hF.2
  by_cases hl : x.1.2.2 = (Shapes ts x.1.1).left
  · exact Or.inl hl
  right
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,hS,?_⟩
  by_cases hr : x.1.2.2 = (Shapes ts x.1.1).right
  · have hroot : x.1.2.1 = encodedRootRow ts x.1.1 := by
      have hidx := encoded_boundary_circle_index ts x.1.1 x.1.2.2 (Or.inr hr) x.1.2.1
      by_contra hn
      rw [ite_eq_right hn] at hidx
      have hh : x.2.val < 0 := lt_of_lt_of_le x.2.isLt hidx.le
      omega
    have hfroot : squareFirst p ⟨x.1.1,encodedRootRow ts x.1.1⟩ = x.1.1 := by
      simpa only [slotSquare,hroot] using hf
    obtain ⟨_,hd⟩ := first_root_outgoing_middle_double_boundary ts d p h x.1.1 hfroot
      (hr ▸ hm)
    apply Finset.mem_union.mpr
    right
    rw [criticalBoundaryCircles,ite_eq_left hd]
    rw [hr]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,hl,hr⟩))

/-- Two actual FIRST past ports at one block agree unless at least one is
in the actual saved subset. Repeated Hermite ordinals stay part of x/y. -/
theorem first_past_slots_eq_of_not_reference {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (x y : FourierSlotOccurrence (Shapes ts)) (hblock : x.1.1 = y.1.1)
    (hfx : squareFirst p (slotSquare ts x) = x.1.1)
    (hfy : squareFirst p (slotSquare ts y) = y.1.1)
    (hpx : circleFirst p (slotCircle ts x) < x.1.1)
    (hpy : circleFirst p (slotCircle ts y) < y.1.1)
    (hx : x ∉ criticalReferenceSlots p) (hy : y ∉ criticalReferenceSlots p) : x = y := by
  have hleftx := (first_past_slot_left_or_reference ts d p h x hfx hpx).resolve_right hx
  have hlefty := (first_past_slot_left_or_reference ts d p h y hfy hpy).resolve_right hy
  rcases x with ⟨⟨i,a,c⟩,n⟩
  rcases y with ⟨⟨j,b,e⟩,m⟩
  change i = j at hblock
  subst j
  change c = (Shapes ts i).left at hleftx
  change e = (Shapes ts i).left at hlefty
  subst c
  subst e
  have hroot (a : Fin (Shapes ts i).squares)
      (n : Fin ((Shapes ts i).index a (Shapes ts i).left)) :
      a = encodedRootRow ts i := by
    have hidx := encoded_boundary_circle_index ts i (Shapes ts i).left (Or.inl rfl) a
    by_contra hn
    rw [ite_eq_right hn] at hidx
    have hh : n.val < 0 := lt_of_lt_of_le n.isLt hidx.le
    omega
  have hab : a = b := (hroot a n).trans (hroot b m).symm
  cases hab
  have hidx := encoded_boundary_circle_index ts i (Shapes ts i).left (Or.inl rfl) a
  rw [ite_eq_left (hroot a n)] at hidx
  have hn : n.val < 1 := hidx ▸ n.isLt
  have hm : m.val < 1 := hidx ▸ m.isLt
  have hnm : n = m := Fin.ext (by omega)
  subst m
  rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `reference_confinement` -/

section

/-!
# Even restriction confinement outside saved source/reference images

Every extra past port of a FIRST row is an actual saved reference. An even
index restriction has no boundary incidences, because boundary columns
have total mass one. Excluding saved slots and their actual mate images
therefore restores the one-port parity argument without a C0 assumption.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open BipartiteShape

def referenceRestrictionSlot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (I : Fin (Shapes ts i).squares → Fin (Shapes ts i).circles → ℕ)
    (hI : ∀ a c, I a c ≤ (Shapes ts i).index a c)
    (x : LocalFourierSlot (evenIndexRestriction ts i I)) : FourierSlotOccurrence (Shapes ts) :=
  ⟨⟨i,x.1,x.2.1⟩,⟨x.2.2.val,lt_of_lt_of_le x.2.2.isLt (hI _ _)⟩⟩

theorem referenceRestrictionSlot_injective {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (I : Fin (Shapes ts i).squares → Fin (Shapes ts i).circles → ℕ)
    (hI : ∀ a c, I a c ≤ (Shapes ts i).index a c) :
    Function.Injective (referenceRestrictionSlot ts i I hI) := by
  rintro ⟨a,c,n⟩ ⟨b,e,m⟩ h
  have hab : a=b := Fin.ext (congrArg
    (fun x : FourierSlotOccurrence (Shapes ts) => x.1.2.1.val) h)
  subst b
  have hce : c=e := Fin.ext (congrArg
    (fun x : FourierSlotOccurrence (Shapes ts) => x.1.2.2.val) h)
  subst e
  have hnm : n=m := Fin.ext (congrArg
    (fun x : FourierSlotOccurrence (Shapes ts) => x.2.val) h)
  subst m
  rfl

private theorem even_reference_restriction_left_zero {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (I : Fin (Shapes ts i).squares → Fin (Shapes ts i).circles → ℕ)
    (hI : ∀ a c, I a c ≤ (Shapes ts i).index a c)
    (hcol : ∀ c, Even (∑ a, I a c)) (a : Fin (Shapes ts i).squares) :
    I a (Shapes ts i).left = 0 := by
  have hsle : (∑ b, I b (Shapes ts i).left) ≤ 1 := by
    calc
      _ ≤ ∑ b, (Shapes ts i).index b (Shapes ts i).left :=
        Finset.sum_le_sum (fun b _ => hI b _)
      _ = 1 := by
        rw [encoded_circle_column_sum,ite_eq_left (Or.inl rfl)]
  obtain ⟨n,hn⟩ := hcol (Shapes ts i).left
  have hs0 : (∑ b, I b (Shapes ts i).left) = 0 := by omega
  have ha := Finset.single_le_sum (fun b (_ : b ∈ Finset.univ) =>
    Nat.zero_le (I b (Shapes ts i).left)) (Finset.mem_univ a)
  omega

private theorem reference_past_first_height_is_mate_block {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (x : FourierSlotOccurrence (Shapes ts))
    (hx : RegularSquare ts p (slotSquare ts x))
    (hnotref : x ∉ criticalReferenceSlots p)
    (hnotleft : x.1.2.2 ≠ (Shapes ts x.1.1).left)
    (hpast : circleFirst p (slotCircle ts x) < squareFirst p (slotSquare ts x)) :
    squareFirst p (slotSquare ts x) = (W.mate x).1.1 := by
  rcases regular_slot_first_eq_current_or_mate ts W x hx with hf | hm
  · have hpast' := lt_of_lt_of_eq hpast hf
    exact False.elim (hnotleft
      ((first_past_slot_left_or_reference ts d p h x hf hpast').resolve_right hnotref))
  · exact hm

/-- The genuine original FIRST heights are constant on every connected
even regular restriction avoiding the actual references on both sides of
Wick mating. Neither C0, NoAdjacentFR nor a common target map is assumed. -/
theorem squareFirst_eq_on_even_reference_free_restriction {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i : Fin k)
    (I : Fin (Shapes ts i).squares → Fin (Shapes ts i).circles → ℕ)
    (hI : ∀ a c, I a c ≤ (Shapes ts i).index a c)
    (hrow : ∀ a, Even (∑ c, I a c)) (hcol : ∀ c, Even (∑ a, I a c))
    (hreg : ∀ a, (∃ c, I a c ≠ 0) → RegularSquare ts p ⟨i,a⟩)
    (havoid : ∀ x : LocalFourierSlot (evenIndexRestriction ts i I),
      referenceRestrictionSlot ts i I hI x ∉ criticalReferenceSlots p ∧
      W.mate (referenceRestrictionSlot ts i I hI x) ∉ criticalReferenceSlots p)
    (a b : Fin (Shapes ts i).squares)
    (hab : Relation.ReflTransGen (evenIndexRestriction ts i I).Adjacent (.inl a) (.inl b)) :
    squareFirst p ⟨i,a⟩ = squareFirst p ⟨i,b⟩ := by
  let f (u : Fin (Shapes ts i).squares) := (squareFirst p ⟨i,u⟩).val
  let g (c : Fin (Shapes ts i).circles) := (circleFirst p ⟨i,c⟩).val
  have hle (u : Fin (Shapes ts i).squares) (c : Fin (Shapes ts i).circles)
      (huc : I u c ≠ 0) : g c ≤ f u := by
    let x : FourierSlotOccurrence (Shapes ts) :=
      ⟨⟨i,u,c⟩,⟨0,lt_of_lt_of_le (Nat.pos_of_ne_zero huc) (hI u c)⟩⟩
    have hr : RegularSquare ts p (slotSquare ts x) := hreg u ⟨c,huc⟩
    rcases regular_slot_first_eq_current_or_mate ts W x hr with hf | hm
    · have hh := firstAppearance_le p.circle Sigma.fst ⟨i,c⟩
      change circleFirst p ⟨i,c⟩ ≤ i at hh
      change (circleFirst p ⟨i,c⟩).val ≤ (squareFirst p ⟨i,u⟩).val
      change squareFirst p ⟨i,u⟩ = i at hf
      rw [hf]
      exact hh
    · have hh := firstAppearance_le p.circle Sigma.fst (slotCircle ts (W.mate x))
      have he := congrArg (firstAppearance p.circle Sigma.fst) (W.mate_circle_class x)
      change circleFirst p (slotCircle ts (W.mate x)) = circleFirst p ⟨i,c⟩ at he
      change circleFirst p (slotCircle ts (W.mate x)) ≤ (W.mate x).1.1 at hh
      rw [he] at hh
      change (circleFirst p ⟨i,c⟩).val ≤ (squareFirst p ⟨i,u⟩).val
      change squareFirst p ⟨i,u⟩ = (W.mate x).1.1 at hm
      rw [hm]
      exact hh
  have hport (x y : LocalFourierSlot (evenIndexRestriction ts i I))
      (hxy : f x.1 = f y.1) (hx : g x.2.1 < f x.1) (hy : g y.2.1 < f y.1) : x = y := by
    let X := referenceRestrictionSlot ts i I hI x
    let Y := referenceRestrictionSlot ts i I hI y
    have hrX : RegularSquare ts p (slotSquare ts X) :=
      hreg x.1 ⟨x.2.1,Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le x.2.2.val) x.2.2.isLt)⟩
    have hrY : RegularSquare ts p (slotSquare ts Y) :=
      hreg y.1 ⟨y.2.1,Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le y.2.2.val) y.2.2.isLt)⟩
    have hnotleft (z : LocalFourierSlot (evenIndexRestriction ts i I)) :
        z.2.1 ≠ (Shapes ts i).left := by
      intro hh
      have hzero := even_reference_restriction_left_zero ts i I hI hcol z.1
      have hpos := z.2.2.isLt
      change z.2.2.val < I z.1 z.2.1 at hpos
      have hzero' : I z.1 z.2.1 = 0 := (congrArg (I z.1) hh).trans hzero
      exact Nat.not_lt_zero _ (lt_of_lt_of_eq hpos hzero')
    have hmX := reference_past_first_height_is_mate_block ts d h W X hrX
      (havoid x).1 (hnotleft x) hx
    have hmY := reference_past_first_height_is_mate_block ts d h W Y hrY
      (havoid y).1 (hnotleft y) hy
    have hb : (W.mate X).1.1 = (W.mate Y).1.1 :=
      hmX.symm.trans ((Fin.ext hxy).trans hmY)
    have hfX : squareFirst p (slotSquare ts (W.mate X)) = (W.mate X).1.1 :=
      (congrArg (firstAppearance p.square Sigma.fst) (W.mate_square_class X)).trans hmX
    have hfY : squareFirst p (slotSquare ts (W.mate Y)) = (W.mate Y).1.1 :=
      (congrArg (firstAppearance p.square Sigma.fst) (W.mate_square_class Y)).trans hmY
    have hpX : circleFirst p (slotCircle ts (W.mate X)) < (W.mate X).1.1 := by
      rw [show circleFirst p (slotCircle ts (W.mate X)) = circleFirst p (slotCircle ts X) from
        congrArg (firstAppearance p.circle Sigma.fst) (W.mate_circle_class X),← hmX]
      exact hx
    have hpY : circleFirst p (slotCircle ts (W.mate Y)) < (W.mate Y).1.1 := by
      rw [show circleFirst p (slotCircle ts (W.mate Y)) = circleFirst p (slotCircle ts Y) from
        congrArg (firstAppearance p.circle Sigma.fst) (W.mate_circle_class Y),← hmY]
      exact hy
    have he := first_past_slots_eq_of_not_reference ts d p h (W.mate X) (W.mate Y)
      hb hfX hfY hpX hpY (havoid x).2 (havoid y).2
    exact referenceRestrictionSlot_injective ts i I hI (W.mate.injective he)
  exact Fin.ext (row_height_eq_of_even_single_past_port (evenIndexRestriction ts i I)
    hrow hcol f g hle hport a b hab)

/-- A reached LAST row fixes the actual mate block of its entire connected
even regular reference-free restriction. -/
theorem squareMate_block_eq_on_even_reference_free_restriction {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i : Fin k)
    (I : Fin (Shapes ts i).squares → Fin (Shapes ts i).circles → ℕ)
    (hI : ∀ a c, I a c ≤ (Shapes ts i).index a c)
    (hrow : ∀ a, Even (∑ c, I a c)) (hcol : ∀ c, Even (∑ a, I a c))
    (hreg : ∀ a, (∃ c, I a c ≠ 0) → RegularSquare ts p ⟨i,a⟩)
    (havoid : ∀ x : LocalFourierSlot (evenIndexRestriction ts i I),
      referenceRestrictionSlot ts i I hI x ∉ criticalReferenceSlots p ∧
      W.mate (referenceRestrictionSlot ts i I hI x) ∉ criticalReferenceSlots p)
    (a b : Fin (Shapes ts i).squares)
    (ha : ∃ c, I a c ≠ 0) (hb : ∃ c, I b c ≠ 0)
    (hal : squareLast p ⟨i,a⟩ = i)
    (hab : Relation.ReflTransGen (evenIndexRestriction ts i I).Adjacent (.inl a) (.inl b)) :
    (squareMate ts W ⟨i,a⟩).1 = (squareMate ts W ⟨i,b⟩).1 := by
  have hfa := square_first_lt_last d p (fun j => Cactus.encode_index_le_two (ts j))
    (fun j => Cactus.encode_square_not_isolated (ts j)) h ⟨i,a⟩
  rw [hal] at hfa
  have hf := squareFirst_eq_on_even_reference_free_restriction ts d h W i I hI
    hrow hcol hreg havoid a b hab
  have hmA : squareFirst p ⟨i,a⟩ = (squareMate ts W ⟨i,a⟩).1 := by
    rcases regular_slot_first_eq_current_or_mate ts W (squareSeed ts ⟨i,a⟩)
      (hreg a ha) with hc | hm
    · exact False.elim (ne_of_lt hfa hc)
    · exact hm
  have hmB : squareFirst p ⟨i,b⟩ = (squareMate ts W ⟨i,b⟩).1 := by
    rcases regular_slot_first_eq_current_or_mate ts W (squareSeed ts ⟨i,b⟩)
      (hreg b hb) with hc | hm
    · exact False.elim (ne_of_lt hfa (hf.trans hc))
    · exact hm
  exact hmA.symm.trans (hf.trans hmB)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `reference_owner_cut` -/

section

/-!
# Actual owner cuts recovered from the saved reference lookup

The circle cut contains literal saved-source nodes and their actual mate
images. All its images are read in the saved reference packet, before any
row star. An uncut original owned restriction avoids saved slots on both
sides of Wick mating, so the even one-port theorem supplies its actual
single target block. No expanded mateVertexCuts equality is assumed.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open BipartiteShape

noncomputable def referenceCircleNodes {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) : Finset (CircleNode ts) :=
  (criticalReferenceSlots p).image (slotNode ts) ∪
    (criticalReferenceSlots p).image (fun x => slotNode ts (W.mate x))

noncomputable def referenceVertexCuts {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) : Finset (Vertex ts) :=
  Finset.univ.filter (fun v => match v with
    | .inl b => ¬RegularSquare ts p b
    | .inr c => c ∈ referenceCircleNodes ts W)

@[simp] theorem square_not_mem_referenceVertexCuts {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) :
    (Sum.inl b : Vertex ts) ∉ referenceVertexCuts ts W ↔ RegularSquare ts p b := by
  classical
  simp only [referenceVertexCuts,Finset.mem_filter,Finset.mem_univ,true_and,not_not]

@[simp] theorem circle_not_mem_referenceVertexCuts {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (c : CircleNode ts) :
    (Sum.inr c : Vertex ts) ∉ referenceVertexCuts ts W ↔ c ∉ referenceCircleNodes ts W := by
  classical
  simp only [referenceVertexCuts,Finset.mem_filter,Finset.mem_univ,true_and]

/-- No new images are read after the reference packet: equality of its
actual source subset and mate lookup reconstructs the complete owner cut. -/
theorem referenceVertexCuts_eq_of_reference_data {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hreg : ∀ b, RegularSquare ts p b ↔ RegularSquare ts q b)
    (hR : criticalReferenceSlots p = criticalReferenceSlots q)
    (hmate : ∀ x ∈ criticalReferenceSlots p, W.mate x = V.mate x) :
    referenceVertexCuts ts W = referenceVertexCuts ts V := by
  classical
  have hnodes : referenceCircleNodes ts W = referenceCircleNodes ts V := by
    unfold referenceCircleNodes
    rw [← hR]
    congr 1
    apply Finset.image_congr
    intro x hx
    exact congrArg (slotNode ts) (hmate x hx)
  ext v
  cases v with
  | inl b =>
    simp only [referenceVertexCuts,Finset.mem_filter,Finset.mem_univ,true_and]
    exact not_congr (hreg b)
  | inr c =>
    simp only [referenceVertexCuts,Finset.mem_filter,Finset.mem_univ,true_and,hnodes]

theorem referenceCircleNodes_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) :
    (referenceCircleNodes ts W).card ≤ 2*(criticalReferenceSlots p).card := by
  classical
  unfold referenceCircleNodes
  exact (Finset.card_union_le _ _).trans (by
    have h1 := Finset.card_image_le (s := criticalReferenceSlots p) (f := slotNode ts)
    have h2 := Finset.card_image_le (s := criticalReferenceSlots p)
      (f := fun x => slotNode ts (W.mate x))
    omega)

noncomputable def ReferenceOwnerUncut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) : Prop :=
  OriginalOwnerUncut (SquareTree.expand (ts b.1)) (Shapes ts b.1)
    (expandedShape_eq (ts b.1)) (sourceLocalVertexCut ts (referenceVertexCuts ts W) b.1) b.2

@[simp] theorem sourceRowOwnerUncut_reference {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) :
    sourceRowOwnerUncut ts (referenceVertexCuts ts W) b ↔ ReferenceOwnerUncut ts W b := Iff.rfl

private theorem referenceOwned_regular {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (i : Fin k) (a : Fin (Shapes ts i).squares)
    (hclean : ReferenceOwnerUncut ts W ⟨i,a⟩)
    (b : Fin (Shapes ts i).squares) (c : Fin (Shapes ts i).circles)
    (hbc : originalOwnedIndex (SquareTree.expand (ts i)) (Shapes ts i)
      (expandedShape_eq (ts i)) a b c ≠ 0) : RegularSquare ts p ⟨i,b⟩ := by
  have hh : (Sum.inl b : (Shapes ts i).Vertex) ∉
      sourceLocalVertexCut ts (referenceVertexCuts ts W) i :=
    (originalOwned_edge_not_cut (SquareTree.expand (ts i)) (Shapes ts i)
      (expandedShape_eq (ts i)) (sourceLocalVertexCut ts (referenceVertexCuts ts W) i)
      a hclean b c hbc).1
  have hcut : (Sum.inl ⟨i,b⟩ : Vertex ts) ∉ referenceVertexCuts ts W := by
    intro hc
    apply hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
  exact (square_not_mem_referenceVertexCuts ts W _).mp hcut

private theorem referenceOwned_avoids {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (i : Fin k) (a : Fin (Shapes ts i).squares)
    (hclean : ReferenceOwnerUncut ts W ⟨i,a⟩)
    (x : LocalFourierSlot (evenIndexRestriction ts i
      (originalOwnedIndex (SquareTree.expand (ts i)) (Shapes ts i) (expandedShape_eq (ts i)) a))) :
    let X := referenceRestrictionSlot ts i
      (originalOwnedIndex (SquareTree.expand (ts i)) (Shapes ts i) (expandedShape_eq (ts i)) a)
      (originalOwnedIndex_le (SquareTree.expand (ts i)) (Shapes ts i) (expandedShape_eq (ts i)) a) x
    X ∉ criticalReferenceSlots p ∧ W.mate X ∉ criticalReferenceSlots p := by
  classical
  let I := originalOwnedIndex (SquareTree.expand (ts i)) (Shapes ts i) (expandedShape_eq (ts i)) a
  let X := referenceRestrictionSlot ts i I
    (originalOwnedIndex_le (SquareTree.expand (ts i)) (Shapes ts i) (expandedShape_eq (ts i)) a) x
  have hbc : I x.1 x.2.1 ≠ 0 :=
    Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le x.2.2.val) x.2.2.isLt)
  have hh : (Sum.inr x.2.1 : (Shapes ts i).Vertex) ∉
      sourceLocalVertexCut ts (referenceVertexCuts ts W) i :=
    (originalOwned_edge_not_cut (SquareTree.expand (ts i)) (Shapes ts i)
      (expandedShape_eq (ts i)) (sourceLocalVertexCut ts (referenceVertexCuts ts W) i)
      a hclean x.1 x.2.1 hbc).2
  have hnot : slotNode ts X ∉ referenceCircleNodes ts W := by
    have hcut : (Sum.inr (slotNode ts X) : Vertex ts) ∉ referenceVertexCuts ts W := by
      intro hc
      apply hh
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,hc⟩
    exact (circle_not_mem_referenceVertexCuts ts W _).mp hcut
  constructor
  · intro href
    exact hnot (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨X,href,rfl⟩)))
  · intro href
    exact hnot (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨W.mate X,href,by rw [W.mate_involutive]⟩)))

/-- One actual uncut owner component has a single genuine target block;
reference-image cuts are established before this parity argument. -/
theorem reference_owned_component_mate_block {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (i : Fin k) (a b : Fin (Shapes ts i).squares)
    (hal : squareLast p ⟨i,a⟩ = i) (hclean : ReferenceOwnerUncut ts W ⟨i,a⟩)
    (hb : OriginalOwnedReach (SquareTree.expand (ts i)) (Shapes ts i)
      (expandedShape_eq (ts i)) a (.inl b)) :
    (squareMate ts W ⟨i,b⟩).1 = (squareMate ts W ⟨i,a⟩).1 := by
  let t := SquareTree.expand (ts i)
  let heq := expandedShape_eq (ts i)
  let I := originalOwnedIndex t (Shapes ts i) heq a
  have hreg (b : Fin (Shapes ts i).squares) (hb : ∃ c, I b c ≠ 0) :
      RegularSquare ts p ⟨i,b⟩ := by
    obtain ⟨c,hbc⟩ := hb
    exact referenceOwned_regular ts W i a hclean b c hbc
  exact (squareMate_block_eq_on_even_reference_free_restriction ts d h W i I
    (originalOwnedIndex_le t (Shapes ts i) heq a)
    (originalOwned_rows_even t (Shapes ts i) heq a)
    (originalOwned_columns_even t (Shapes ts i) heq a) hreg
    (referenceOwned_avoids ts W i a hclean) a b
    (originalOwned_root_active t (Shapes ts i) heq a)
    (originalOwned_reached_row_active t (Shapes ts i) heq a b hb) hal hb).symm

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `reference_pair_partition` -/

section

/-!
# Binary actual Wick stars outside the recovered reference cut

The original owned component is mapped into one actual mate block by the
reference-free even restriction theorem. Its actual Wick class map and
original own-port route then preserve the unordered two-pair partition.
The owner cut is recovered completely from the saved reference lookup.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open BipartiteShape

theorem reference_last_mateRowEquiv_partition_preserved {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (i : Fin k) (a : Fin (Shapes ts i).squares)
    (ha : RegularSquare ts p ⟨i,a⟩) (hal : squareLast p ⟨i,a⟩ = i)
    (hclean : ReferenceOwnerUncut ts W ⟨i,a⟩) :
    ∀ s q : RowFiber ts ⟨i,a⟩,
      ((Shapes ts (squareMate ts W ⟨i,a⟩).1).ExteriorVertex (squareMate ts W ⟨i,a⟩).2
          (.inr (mateRowEquiv ts W ⟨i,a⟩ ha s).1) ↔
        (Shapes ts (squareMate ts W ⟨i,a⟩).1).ExteriorVertex (squareMate ts W ⟨i,a⟩).2
          (.inr (mateRowEquiv ts W ⟨i,a⟩ ha q).1)) ↔
      ((Shapes ts i).ExteriorVertex a (.inr s.1) ↔
        (Shapes ts i).ExteriorVertex a (.inr q.1)) := by
  classical
  let t := SquareTree.expand (ts i)
  let heq := expandedShape_eq (ts i)
  let D := originalOwnedComponentCut t (Shapes ts i) heq a
  let f := mateRowEquiv ts W ⟨i,a⟩ ha
  have hregular (b : Fin (Shapes ts i).squares)
      (hb : (Sum.inl b : (Shapes ts i).Vertex) ∉ D) : RegularSquare ts p ⟨i,b⟩ := by
    have hh := originalOwned_reach_not_cut t (Shapes ts i) heq _ a hclean
      ((not_mem_originalOwnedComponentCut t (Shapes ts i) heq a _).mp hb)
    have hcut : (Sum.inl ⟨i,b⟩ : Vertex ts) ∉ referenceVertexCuts ts W := by
      intro hc
      apply hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
    exact (square_not_mem_referenceVertexCuts ts W _).mp hcut
  have htarget (b : Fin (Shapes ts i).squares)
      (hb : (Sum.inl b : (Shapes ts i).Vertex) ∉ D) :
      (squareMate ts W ⟨i,b⟩).1 = (squareMate ts W ⟨i,a⟩).1 :=
    reference_owned_component_mate_block ts d h W i a b hal hclean
      ((not_mem_originalOwnedComponentCut t (Shapes ts i) heq a _).mp hb)
  have hcircle (c : Fin (Shapes ts i).circles)
      (hc : (Sum.inr c : (Shapes ts i).Vertex) ∉ D) :
      ∃ b : Fin (Shapes ts i).squares,
        (Sum.inl b : (Shapes ts i).Vertex) ∉ D ∧ (Shapes ts i).index b c ≠ 0 := by
    obtain ⟨b,hb,hbc⟩ := originalOwned_circle_neighbor t (Shapes ts i) heq a c
      ((not_mem_originalOwnedComponentCut t (Shapes ts i) heq a _).mp hc)
    refine ⟨b,(not_mem_originalOwnedComponentCut t (Shapes ts i) heq a _).mpr hb,?_⟩
    exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hbc)
      (originalOwnedIndex_le t (Shapes ts i) heq a b c))
  obtain ⟨e,heA,heC⟩ := actual_cut_positive_map_of_mate_block ts W i
    (squareMate ts W ⟨i,a⟩).1 D hregular htarget hcircle
  have haD : (Sum.inl a : (Shapes ts i).Vertex) ∉ D :=
    (not_mem_originalOwnedComponentCut t (Shapes ts i) heq a _).mpr .refl
  let aD : {b : Fin (Shapes ts i).squares // (Sum.inl b : (Shapes ts i).Vertex) ∉ D} := ⟨a,haD⟩
  have heRoot : e.square aD = (squareMate ts W ⟨i,a⟩).2 := by
    apply p.square_injective (squareMate ts W ⟨i,a⟩).1
    exact Quotient.exact ((heA aD).trans (squareMate_class ts W ⟨i,a⟩).symm)
  have hconstant (s q : RowFiber ts ⟨i,a⟩)
      (hs : ¬(Shapes ts i).ExteriorVertex a (.inr s.1))
      (hq : ¬(Shapes ts i).ExteriorVertex a (.inr q.1)) :
      (Shapes ts (squareMate ts W ⟨i,a⟩).1).ExteriorVertex (squareMate ts W ⟨i,a⟩).2
          (.inr (f s).1) ↔
        (Shapes ts (squareMate ts W ⟨i,a⟩).1).ExteriorVertex (squareMate ts W ⟨i,a⟩).2
          (.inr (f q).1) := by
    let R := (originalOwnedShape t (Shapes ts i) heq a).AvoidStep (.inl a)
    have hdomain (v : (Shapes ts i).Vertex)
        (hv : Relation.ReflTransGen R (.inr s.1) v) : v ∉ D :=
      (not_mem_originalOwnedComponentCut t (Shapes ts i) heq a v).mpr
        (originalOwned_own_route_in_component t (Shapes ts i) heq a s hs hv)
    have hroute := originalOwned_own_route t (Shapes ts i) heq a s q hs hq
    have hmap := e.reachAvoid_map_of_domain aD R
      (fun _ _ hstep => ⟨hstep.1,hstep.2.1,
        originalOwned_adjacent_original t (Shapes ts i) heq a hstep.2.2⟩)
      (.inr s.1) hdomain hroute
    have hsD := hdomain (.inr s.1) .refl
    have hqD := hdomain (.inr q.1) hroute
    have hfs : (f s).1 = e.circle ⟨s.1,hsD⟩ := by
      apply p.circle_injective (squareMate ts W ⟨i,a⟩).1
      exact Quotient.exact ((mateRowEquiv_circle_class ts W ⟨i,a⟩ ha s).trans
        (heC ⟨s.1,hsD⟩).symm)
    have hfq : (f q).1 = e.circle ⟨q.1,hqD⟩ := by
      apply p.circle_injective (squareMate ts W ⟨i,a⟩).1
      exact Quotient.exact ((mateRowEquiv_circle_class ts W ⟨i,a⟩ ha q).trans
        (heC ⟨q.1,hqD⟩).symm)
    change (Shapes ts (squareMate ts W ⟨i,a⟩).1).ReachAvoid (.inl (e.square aD))
      (.inr (e.circle ⟨s.1,hsD⟩)) (.inr (e.circle ⟨q.1,hqD⟩)) at hmap
    rw [heRoot] at hmap
    rw [hfs,hfq]
    exact ⟨fun hx => hx.append hmap,fun hy => hy.append hmap.symm⟩
  have hp := preserves_pairs_of_one_side_constant f
    (fun s => ¬(Shapes ts i).ExteriorVertex a (.inr s.1))
    (fun s => (Shapes ts (squareMate ts W ⟨i,a⟩).1).ExteriorVertex
      (squareMate ts W ⟨i,a⟩).2 (.inr s.1))
    (by
      convert card_descendantRowSlot (Cactus.encode_parentPairs (ts i) a)
        (Cactus.encode_row_sum (ts i) a) using 1; congr!)
    (by
      convert card_parentRowSlot
        (Cactus.encode_parentPairs (ts (squareMate ts W ⟨i,a⟩).1) (squareMate ts W ⟨i,a⟩).2)
        using 1)
    (by
      convert card_descendantRowSlot
        (Cactus.encode_parentPairs (ts (squareMate ts W ⟨i,a⟩).1) (squareMate ts W ⟨i,a⟩).2)
        (Cactus.encode_row_sum (ts (squareMate ts W ⟨i,a⟩).1) (squareMate ts W ⟨i,a⟩).2)
        using 1) hconstant
  intro s q
  simpa only [not_iff_not] using hp s q

theorem reference_last_normalizedMateStar_preservesPairs {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (i : Fin k) (a : Fin (Shapes ts i).squares)
    (ha : RegularSquare ts p ⟨i,a⟩) (hal : squareLast p ⟨i,a⟩ = i)
    (hclean : ReferenceOwnerUncut ts W ⟨i,a⟩) :
    FourSlot.PreservesPairs
      (normalizedMateStar ts (globalPairRowCoordinates ts) W ⟨i,a⟩ ha) := by
  intro x y
  let coord := globalPairRowCoordinates ts
  let f := mateRowEquiv ts W ⟨i,a⟩ ha
  change (coord (squareMate ts W ⟨i,a⟩) (f ((coord ⟨i,a⟩).symm x))).1 =
      (coord (squareMate ts W ⟨i,a⟩) (f ((coord ⟨i,a⟩).symm y))).1 ↔ x.1 = y.1
  calc
    _ ↔ ((Shapes ts (squareMate ts W ⟨i,a⟩).1).ExteriorVertex (squareMate ts W ⟨i,a⟩).2
          (.inr (f ((coord ⟨i,a⟩).symm x)).1) ↔
        (Shapes ts (squareMate ts W ⟨i,a⟩).1).ExteriorVertex (squareMate ts W ⟨i,a⟩).2
          (.inr (f ((coord ⟨i,a⟩).symm y)).1)) :=
      globalPairRowCoordinates_fst_eq_iff ts (squareMate ts W ⟨i,a⟩) _ _
    _ ↔ ((Shapes ts i).ExteriorVertex a (.inr ((coord ⟨i,a⟩).symm x).1) ↔
        (Shapes ts i).ExteriorVertex a (.inr ((coord ⟨i,a⟩).symm y).1)) :=
      reference_last_mateRowEquiv_partition_preserved ts d h W i a ha hal hclean _ _
    _ ↔ (coord ⟨i,a⟩ ((coord ⟨i,a⟩).symm x)).1 =
        (coord ⟨i,a⟩ ((coord ⟨i,a⟩).symm y)).1 :=
      (globalPairRowCoordinates_fst_eq_iff ts ⟨i,a⟩ _ _).symm
    _ ↔ _ := by simp only [Equiv.apply_symm_apply]


end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
