import graph.critical.zero_circle_root
import graph.even_single_port_component
import graph.critical.R_incoming

/-!
# Even restriction confinement

This module collects the following parts, each in its own section:

- `first_row_ports`: Actual past-circle ports of FIRST rows in zero-circle words
- `even_restriction_confinement`: Actual mate-block confinement on an even regular index restriction
-/

/-! ## `first_row_ports` -/

section

/-!
# Actual past-circle ports of FIRST rows in zero-circle words

A positive edge of a FIRST row forces a future circle occurrence. If that
circle also has a past occurrence, it is a genuine middle circle. Therefore,
when all S blocks have zero middle circles, such an edge can occur only at
an F block's incoming left boundary and its literal root square. This is a
local articulation-port fact; it asserts no cycle-confinement decoder.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem first_row_past_circle_alternative {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p≠0)
    (i : Fin k) (b : Fin (Shapes ts i).squares) (c : Fin (Shapes ts i).circles)
    (hpos : 0 < (Shapes ts i).index b c) (hfirst : squareFirst p ⟨i,b⟩=i)
    (hpast : circleFirst p ⟨i,c⟩ < i) :
    (FirstBlockStep p i ∧ c=(Shapes ts i).left) ∨
      (MiddleBlockStep p i ∧ BlockMiddleCircle p i c) := by
  have hfuture := first_square_forces_circle_future d p
    (fun j => Cactus.encode_index_le_two (ts j)) h i b c hpos hfirst
  rcases blockStep_trichotomy p i with hF | hR | hS
  · left
    refine ⟨hF,?_⟩
    by_contra hc
    have hh := hF.2 c hc
    rw [hh] at hpast
    exact (lt_irrefl i) hpast
  · have hh := square_first_lt_last d p (fun j => Cactus.encode_index_le_two (ts j))
      (fun j => Cactus.encode_square_not_isolated (ts j)) h ⟨i,b⟩
    rw [hfirst,hR.1 b] at hh
    exact False.elim ((lt_irrefl i) hh)
  · exact Or.inr ⟨hS,hpast,hfuture⟩

/-- Under the actual C0 condition, the only past-circle port of a FIRST
row is the unique incoming circle of an F block. -/
theorem first_row_past_circle_is_F_left {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p≠0)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card=0)
    (i : Fin k) (b : Fin (Shapes ts i).squares) (c : Fin (Shapes ts i).circles)
    (hpos : 0 < (Shapes ts i).index b c) (hfirst : squareFirst p ⟨i,b⟩=i)
    (hpast : circleFirst p ⟨i,c⟩ < i) :
    FirstBlockStep p i ∧ c=(Shapes ts i).left := by
  rcases first_row_past_circle_alternative ts d p h i b c hpos hfirst hpast with hF | ⟨hS,hm⟩
  · exact hF
  · have hc : 0 < (middleCircles p i).card := Finset.card_pos.mpr
      ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
    rw [hC0 i hS] at hc
    omega

/-- The past port also determines the original row; there is no free
choice of a square at the incoming boundary. -/
theorem first_row_past_circle_is_root {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p≠0)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card=0)
    (i : Fin k) (b : Fin (Shapes ts i).squares) (c : Fin (Shapes ts i).circles)
    (hpos : 0 < (Shapes ts i).index b c) (hfirst : squareFirst p ⟨i,b⟩=i)
    (hpast : circleFirst p ⟨i,c⟩ < i) :
    FirstBlockStep p i ∧ c=(Shapes ts i).left ∧ b=encodedRootRow ts i := by
  obtain ⟨hF,hc⟩ := first_row_past_circle_is_F_left ts d p h hC0 i b c hpos hfirst hpast
  refine ⟨hF,hc,?_⟩
  have hidx := (Cactus.encode_rootedBoundary (ts i) b.val).1
  change (Shapes ts i).index b (Shapes ts i).left=
    if b.val=0 then 1 else 0 at hidx
  have hb0 : b.val=0 := by
    by_contra hn
    have hz : (Shapes ts i).index b c=0 := by rw [hc,hidx,ite_eq_right hn]
    omega
  apply Fin.ext
  change b.val=0
  exact hb0

/-- Sharing an actual circle with any earlier original block supplies the
past condition. The earlier row need not itself be FIRST. -/
theorem later_first_row_shared_circle_is_incoming {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p≠0)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card=0)
    (j i : Fin k) (hji : j < i)
    (e : Fin (Shapes ts j).circles) (b : Fin (Shapes ts i).squares)
    (c : Fin (Shapes ts i).circles)
    (hclass : Quotient.mk p.circle ⟨j,e⟩=Quotient.mk p.circle ⟨i,c⟩)
    (hpos : 0 < (Shapes ts i).index b c) (hfirst : squareFirst p ⟨i,b⟩=i) :
    FirstBlockStep p i ∧ c=(Shapes ts i).left ∧ b=encodedRootRow ts i := by
  have he : circleFirst p ⟨j,e⟩=circleFirst p ⟨i,c⟩ :=
    congrArg (firstAppearance p.circle Sigma.fst) hclass
  have hh := firstAppearance_le p.circle Sigma.fst ⟨j,e⟩
  change circleFirst p ⟨j,e⟩ ≤ j at hh
  rw [he] at hh
  exact first_row_past_circle_is_root ts d p h hC0 i b c hpos hfirst (hh.trans_lt hji)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `even_restriction_confinement` -/

section

/-!
# Actual mate-block confinement on an even regular index restriction

The restriction uses the original source vertex coordinates. Its active rows
are actual regular squares. Row height is the class's FIRST block, and circle
height is the class's FIRST block. A past port must map to the single incoming
Fourier slot of that FIRST block, so actual mate injectivity supplies the
single-port hypothesis of the even-component theorem. A component containing
a LAST row therefore has one actual mate block throughout.

The owned-shape application supplies the even restriction and regularity
from the literal exceptional-square cut. No target map or decoder is assumed.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open BipartiteShape

abbrev evenIndexRestriction {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (I : Fin (Shapes ts i).squares → Fin (Shapes ts i).circles → ℕ) : BipartiteShape :=
  { squares := (Shapes ts i).squares
    circles := (Shapes ts i).circles
    index := I
    left := (Shapes ts i).left
    right := (Shapes ts i).right }

theorem regular_slot_first_eq_current_or_mate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (x : FourierSlotOccurrence (Shapes ts))
    (hx : RegularSquare ts p (slotSquare ts x)) :
    squareFirst p (slotSquare ts x)=x.1.1 ∨
      squareFirst p (slotSquare ts x)=(W.mate x).1.1 := by
  have hm := Finset.min'_mem
    (appearanceBlocks p.square Sigma.fst (Quotient.mk p.square (slotSquare ts x)))
    (appearanceBlocks_nonempty _ _ _)
  obtain ⟨b,hb,hclass⟩ := (mem_appearanceBlocks_iff _ _ _ _).mp hm
  have hc := (W.regularSquare_class_eq_iff_occurrence_or_mate x
    (regularSquare_appearance_card_two ts W (slotSquare ts x) hx) b).mp hclass
  rcases hc with hc | hc
  · exact Or.inl (hb.symm.trans (congrArg Sigma.fst hc))
  · exact Or.inr (hb.symm.trans (congrArg Sigma.fst hc))

private theorem first_past_slots_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p≠0)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card=0)
    (x y : FourierSlotOccurrence (Shapes ts)) (hblock : x.1.1=y.1.1)
    (hfx : squareFirst p (slotSquare ts x)=x.1.1)
    (hfy : squareFirst p (slotSquare ts y)=y.1.1)
    (hpx : circleFirst p (slotCircle ts x) < x.1.1)
    (hpy : circleFirst p (slotCircle ts y) < y.1.1) : x=y := by
  rcases x with ⟨⟨i,a,c⟩,n⟩
  rcases y with ⟨⟨j,b,e⟩,m⟩
  change i=j at hblock
  subst j
  obtain ⟨_,hc,ha⟩ := first_row_past_circle_is_root ts d p h hC0 i a c
    (lt_of_le_of_lt (Nat.zero_le n.val) n.isLt) hfx hpx
  obtain ⟨_,he,hb⟩ := first_row_past_circle_is_root ts d p h hC0 i b e
    (lt_of_le_of_lt (Nat.zero_le m.val) m.isLt) hfy hpy
  have hab : a=b := ha.trans hb.symm
  cases hab
  subst c
  subst e
  have hidx := (Cactus.encode_rootedBoundary (ts i) a.val).1
  change (Shapes ts i).index a (Shapes ts i).left=
    if a.val=0 then 1 else 0 at hidx
  have ha0 : a.val=0 := congrArg Fin.val ha
  rw [ite_eq_left ha0] at hidx
  have hn : n.val < 1 := hidx ▸ n.isLt
  have hm : m.val < 1 := hidx ▸ m.isLt
  have hnm : n=m := Fin.ext (by omega)
  subst m
  rfl

private theorem past_first_height_is_mate_block {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p≠0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card=0)
    (x : FourierSlotOccurrence (Shapes ts)) (hNF : ¬FirstBlockStep p x.1.1)
    (hx : RegularSquare ts p (slotSquare ts x))
    (hpast : circleFirst p (slotCircle ts x) < squareFirst p (slotSquare ts x)) :
    squareFirst p (slotSquare ts x)=(W.mate x).1.1 := by
  rcases regular_slot_first_eq_current_or_mate ts W x hx with hf | hm
  · have hpast' : circleFirst p (slotCircle ts x) < x.1.1 := lt_of_lt_of_eq hpast hf
    have hh := first_row_past_circle_is_F_left ts d p h hC0 x.1.1 x.1.2.1 x.1.2.2
      (lt_of_le_of_lt (Nat.zero_le x.2.val) x.2.isLt) hf hpast'
    exact False.elim (hNF hh.1)
  · exact hm

private def restrictionOriginalSlot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (I : Fin (Shapes ts i).squares → Fin (Shapes ts i).circles → ℕ)
    (hI : ∀ a c, I a c ≤ (Shapes ts i).index a c)
    (x : LocalFourierSlot (evenIndexRestriction ts i I)) : FourierSlotOccurrence (Shapes ts) :=
  ⟨⟨i,x.1,x.2.1⟩,⟨x.2.2.val,lt_of_lt_of_le x.2.2.isLt (hI _ _)⟩⟩

private theorem restrictionOriginalSlot_injective {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (I : Fin (Shapes ts i).squares → Fin (Shapes ts i).circles → ℕ)
    (hI : ∀ a c, I a c ≤ (Shapes ts i).index a c) :
    Function.Injective (restrictionOriginalSlot ts i I hI) := by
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

/-- FIRST block heights are constant on every component of an actual even
regular restriction in a C0 S block. This is an exact finite statement about
its genuine original overlap and original Wick witness. -/
theorem squareFirst_eq_on_even_regular_restriction_of_not_first {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p≠0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ j, MiddleBlockStep p j → (middleCircles p j).card=0)
    (i : Fin k) (hNF : ¬FirstBlockStep p i)
    (I : Fin (Shapes ts i).squares → Fin (Shapes ts i).circles → ℕ)
    (hI : ∀ a c, I a c ≤ (Shapes ts i).index a c)
    (hrow : ∀ a, Even (∑ c, I a c)) (hcol : ∀ c, Even (∑ a, I a c))
    (hreg : ∀ a, (∃ c, I a c≠0) → RegularSquare ts p ⟨i,a⟩)
    (a b : Fin (Shapes ts i).squares)
    (hab : Relation.ReflTransGen (evenIndexRestriction ts i I).Adjacent (.inl a) (.inl b)) :
    squareFirst p ⟨i,a⟩=squareFirst p ⟨i,b⟩ := by
  let f (u : Fin (Shapes ts i).squares) := (squareFirst p ⟨i,u⟩).val
  let g (c : Fin (Shapes ts i).circles) := (circleFirst p ⟨i,c⟩).val
  have hle (u : Fin (Shapes ts i).squares) (c : Fin (Shapes ts i).circles)
      (huc : I u c≠0) : g c ≤ f u := by
    let x : FourierSlotOccurrence (Shapes ts) :=
      ⟨⟨i,u,c⟩,⟨0,lt_of_lt_of_le (Nat.pos_of_ne_zero huc) (hI u c)⟩⟩
    have hr : RegularSquare ts p (slotSquare ts x) := hreg u ⟨c,huc⟩
    rcases regular_slot_first_eq_current_or_mate ts W x hr with hf | hm
    · have hh := firstAppearance_le p.circle Sigma.fst ⟨i,c⟩
      change circleFirst p ⟨i,c⟩ ≤ i at hh
      change (circleFirst p ⟨i,c⟩).val ≤ (squareFirst p ⟨i,u⟩).val
      change squareFirst p ⟨i,u⟩=i at hf
      rw [hf]
      exact hh
    · have hh := firstAppearance_le p.circle Sigma.fst (slotCircle ts (W.mate x))
      have he := congrArg (firstAppearance p.circle Sigma.fst) (W.mate_circle_class x)
      change circleFirst p (slotCircle ts (W.mate x))=circleFirst p ⟨i,c⟩ at he
      change circleFirst p (slotCircle ts (W.mate x)) ≤ (W.mate x).1.1 at hh
      rw [he] at hh
      change (circleFirst p ⟨i,c⟩).val ≤ (squareFirst p ⟨i,u⟩).val
      change squareFirst p ⟨i,u⟩=(W.mate x).1.1 at hm
      rw [hm]
      exact hh
  have hport (x y : LocalFourierSlot (evenIndexRestriction ts i I))
      (hxy : f x.1=f y.1) (hx : g x.2.1 < f x.1) (hy : g y.2.1 < f y.1) : x=y := by
    let X := restrictionOriginalSlot ts i I hI x
    let Y := restrictionOriginalSlot ts i I hI y
    have hrX : RegularSquare ts p (slotSquare ts X) :=
      hreg x.1 ⟨x.2.1,Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le x.2.2.val) x.2.2.isLt)⟩
    have hrY : RegularSquare ts p (slotSquare ts Y) :=
      hreg y.1 ⟨y.2.1,Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le y.2.2.val) y.2.2.isLt)⟩
    have hmX := past_first_height_is_mate_block ts d h W hC0 X hNF hrX hx
    have hmY := past_first_height_is_mate_block ts d h W hC0 Y hNF hrY hy
    have hb : (W.mate X).1.1=(W.mate Y).1.1 :=
      hmX.symm.trans ((Fin.ext hxy).trans hmY)
    have hfX : squareFirst p (slotSquare ts (W.mate X))=(W.mate X).1.1 :=
      (congrArg (firstAppearance p.square Sigma.fst) (W.mate_square_class X)).trans hmX
    have hfY : squareFirst p (slotSquare ts (W.mate Y))=(W.mate Y).1.1 :=
      (congrArg (firstAppearance p.square Sigma.fst) (W.mate_square_class Y)).trans hmY
    have hpX : circleFirst p (slotCircle ts (W.mate X)) < (W.mate X).1.1 := by
      rw [show circleFirst p (slotCircle ts (W.mate X))=circleFirst p (slotCircle ts X) from
        congrArg (firstAppearance p.circle Sigma.fst) (W.mate_circle_class X),← hmX]
      exact hx
    have hpY : circleFirst p (slotCircle ts (W.mate Y)) < (W.mate Y).1.1 := by
      rw [show circleFirst p (slotCircle ts (W.mate Y))=circleFirst p (slotCircle ts Y) from
        congrArg (firstAppearance p.circle Sigma.fst) (W.mate_circle_class Y),← hmY]
      exact hy
    have he := first_past_slots_eq ts d p h hC0 (W.mate X) (W.mate Y) hb hfX hfY hpX hpY
    exact restrictionOriginalSlot_injective ts i I hI (W.mate.injective he)
  exact Fin.ext (row_height_eq_of_even_single_past_port (evenIndexRestriction ts i I)
    hrow hcol f g hle hport a b hab)

/-- If the root is LAST, the common FIRST height is its actual mate block;
all reached regular rows have that same actual mate block. -/
theorem squareMate_block_eq_on_even_regular_restriction_of_not_first {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p≠0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ j, MiddleBlockStep p j → (middleCircles p j).card=0)
    (i : Fin k) (hNF : ¬FirstBlockStep p i)
    (I : Fin (Shapes ts i).squares → Fin (Shapes ts i).circles → ℕ)
    (hI : ∀ a c, I a c ≤ (Shapes ts i).index a c)
    (hrow : ∀ a, Even (∑ c, I a c)) (hcol : ∀ c, Even (∑ a, I a c))
    (hreg : ∀ a, (∃ c, I a c≠0) → RegularSquare ts p ⟨i,a⟩)
    (a b : Fin (Shapes ts i).squares)
    (ha : ∃ c, I a c≠0) (hb : ∃ c, I b c≠0)
    (hal : squareLast p ⟨i,a⟩=i)
    (hab : Relation.ReflTransGen (evenIndexRestriction ts i I).Adjacent (.inl a) (.inl b)) :
    (squareMate ts W ⟨i,a⟩).1=(squareMate ts W ⟨i,b⟩).1 := by
  have hfa := square_first_lt_last d p (fun j => Cactus.encode_index_le_two (ts j))
    (fun j => Cactus.encode_square_not_isolated (ts j)) h ⟨i,a⟩
  rw [hal] at hfa
  have hf := squareFirst_eq_on_even_regular_restriction_of_not_first ts d h W hC0 i hNF I hI hrow hcol hreg a b hab
  have hmA : squareFirst p ⟨i,a⟩=(squareMate ts W ⟨i,a⟩).1 := by
    rcases regular_slot_first_eq_current_or_mate ts W (squareSeed ts ⟨i,a⟩) (hreg a ha) with hc | hm
    · exact False.elim (ne_of_lt hfa hc)
    · exact hm
  have hmB : squareFirst p ⟨i,b⟩=(squareMate ts W ⟨i,b⟩).1 := by
    rcases regular_slot_first_eq_current_or_mate ts W (squareSeed ts ⟨i,b⟩) (hreg b hb) with hc | hm
    · exact False.elim (ne_of_lt hfa (hf.trans hc))
    · exact hm
  exact hmA.symm.trans (hf.trans hmB)

/-- S-block specialization retaining the original confinement interface. -/
theorem squareFirst_eq_on_even_regular_restriction {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p≠0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ j, MiddleBlockStep p j → (middleCircles p j).card=0)
    (i : Fin k) (hS : MiddleBlockStep p i)
    (I : Fin (Shapes ts i).squares → Fin (Shapes ts i).circles → ℕ)
    (hI : ∀ a c, I a c ≤ (Shapes ts i).index a c)
    (hrow : ∀ a, Even (∑ c, I a c)) (hcol : ∀ c, Even (∑ a, I a c))
    (hreg : ∀ a, (∃ c, I a c≠0) → RegularSquare ts p ⟨i,a⟩)
    (a b : Fin (Shapes ts i).squares)
    (hab : Relation.ReflTransGen (evenIndexRestriction ts i I).Adjacent (.inl a) (.inl b)) :
    squareFirst p ⟨i,a⟩=squareFirst p ⟨i,b⟩ := by
  exact squareFirst_eq_on_even_regular_restriction_of_not_first ts d h W hC0 i hS.1
    I hI hrow hcol hreg a b hab

/-- S-block specialization retaining the original mate-block interface. -/
theorem squareMate_block_eq_on_even_regular_restriction {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p≠0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ j, MiddleBlockStep p j → (middleCircles p j).card=0)
    (i : Fin k) (hS : MiddleBlockStep p i)
    (I : Fin (Shapes ts i).squares → Fin (Shapes ts i).circles → ℕ)
    (hI : ∀ a c, I a c ≤ (Shapes ts i).index a c)
    (hrow : ∀ a, Even (∑ c, I a c)) (hcol : ∀ c, Even (∑ a, I a c))
    (hreg : ∀ a, (∃ c, I a c≠0) → RegularSquare ts p ⟨i,a⟩)
    (a b : Fin (Shapes ts i).squares)
    (ha : ∃ c, I a c≠0) (hb : ∃ c, I b c≠0)
    (hal : squareLast p ⟨i,a⟩=i)
    (hab : Relation.ReflTransGen (evenIndexRestriction ts i I).Adjacent (.inl a) (.inl b)) :
    (squareMate ts W ⟨i,a⟩).1=(squareMate ts W ⟨i,b⟩).1 := by
  exact squareMate_block_eq_on_even_regular_restriction_of_not_first ts d h W hC0 i hS.1
    I hI hrow hcol hreg a b ha hb hal hab

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
