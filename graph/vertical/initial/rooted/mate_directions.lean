import graph.vertical.initial.rooted.trace_count
import graph.block.appearances

/-!
# Mate directions

This module collects the following parts, each in its own section:

- `appearances`: Actual class appearances for rooted initial-collision patterns
- `circle_loss`: Exact within-copy circle loss
- `mate_directions`: Chronological directions of actual external mates
-/

/-! ## `appearances` -/

section

/-! # Actual class appearances for rooted initial-collision patterns

Each class is counted once in each chronological copy, even if the root or
an outer port coincides with an old source vertex in that copy.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof

noncomputable instance rootedAppearanceQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def sourceRowsAt {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (b : Fin K) :
    Finset (Quotient p.square) :=
  Finset.univ.image (fun u : Fin (τ b).squares => Quotient.mk p.square (Sum.inl ⟨b,u⟩))

noncomputable def squareAt {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (b : Fin K) :
    Finset (Quotient p.square) := insert (Quotient.mk p.square (Sum.inr b)) (sourceRowsAt p b)

noncomputable def sourceCirclesAt {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (b : Fin K) :
    Finset (Quotient p.circle) :=
  Finset.univ.image (fun u : Fin ((τ b).interior+2) => Quotient.mk p.circle (sourceCircle τ b u))

noncomputable def circleAt {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (b : Fin K) :
    Finset (Quotient p.circle) :=
  insert (Quotient.mk p.circle (outerCircle τ b 0))
    (insert (Quotient.mk p.circle (outerCircle τ b 1)) (sourceCirclesAt p b))

noncomputable def rowFirst {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (C : Quotient p.square) : Fin K := firstAppearance p.square (rowCopy τ) C
noncomputable def rowLast {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (C : Quotient p.square) : Fin K := lastAppearance p.square (rowCopy τ) C
noncomputable def rootedCircleFirst {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (C : Quotient p.circle) : Fin K := firstAppearance p.circle Sigma.fst C
noncomputable def rootedCircleLast {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (C : Quotient p.circle) : Fin K := lastAppearance p.circle Sigma.fst C

noncomputable def middleRowClasses {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (b : Fin K) : Finset (Quotient p.square) :=
  (squareAt p b).filter (fun C => rowFirst p C < b ∧ b < rowLast p C)
noncomputable def middleCircleClasses {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (b : Fin K) : Finset (Quotient p.circle) :=
  (circleAt p b).filter (fun C => rootedCircleFirst p C < b ∧ b < rootedCircleLast p C)
noncomputable def weightedMiddle {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (b : Fin K) : ℕ :=
  2*(middleRowClasses p b).card+(middleCircleClasses p b).card
noncomputable def circleLoss {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (b : Fin K) : ℕ :=
  ((τ b).interior+2+2)-(circleAt p b).card
noncomputable def singletonCirclesAt {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (b : Fin K) : Finset (Quotient p.circle) :=
  (circleAt p b).filter (fun C => rootedCircleFirst p C=b ∧ rootedCircleLast p C=b)
noncomputable def singletonCircles {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) :
    Finset (Quotient p.circle) :=
  Finset.univ.filter (fun C => rootedCircleFirst p C=rootedCircleLast p C)

def repeatIndicator {K : ℕ} (k : Fin K → Fin 5) (b : Fin K) : ℕ := if k b=0 then 1 else 0
noncomputable def localCharge {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (k : Fin K → Fin 5) (b : Fin K) : ℤ :=
  (weightedMiddle p b : ℤ)+2*(repeatIndicator k b : ℤ)+(circleLoss p b : ℤ)-
    ((singletonCirclesAt p b).card : ℤ)

theorem mem_squareAt_iff {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (b : Fin K)
    (C : Quotient p.square) :
    C∈squareAt p b ↔ ∃ x : RowOccurrence τ,rowCopy τ x=b ∧ Quotient.mk p.square x=C := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact ⟨Sum.inr b,rfl,h.symm⟩
    · obtain ⟨u,_,hu⟩ := Finset.mem_image.mp h
      exact ⟨Sum.inl ⟨b,u⟩,rfl,hu⟩
  · rintro ⟨x,hb,hx⟩
    cases x with
    | inl x =>
      rcases x with ⟨e,u⟩
      change e=b at hb
      subst e
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hx⟩)
    | inr e =>
      change e=b at hb
      subst e
      exact Finset.mem_insert.mpr (Or.inl hx.symm)

theorem mem_circleAt_iff {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (b : Fin K)
    (C : Quotient p.circle) :
    C∈circleAt p b ↔ ∃ x : CircleOccurrence τ,x.1=b ∧ Quotient.mk p.circle x=C := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact ⟨outerCircle τ b 0,rfl,h.symm⟩
    · rcases Finset.mem_insert.mp h with h | h
      · exact ⟨outerCircle τ b 1,rfl,h.symm⟩
      · obtain ⟨u,_,hu⟩ := Finset.mem_image.mp h
        exact ⟨sourceCircle τ b u,rfl,hu⟩
  · rintro ⟨⟨e,u⟩,hb,hx⟩
    change e=b at hb
    subst e
    cases u with
    | inl u =>
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hx⟩))
    | inr u =>
      fin_cases u
      · exact Finset.mem_insert.mpr (Or.inl hx.symm)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hx.symm))

theorem squareAt_mem_appearanceBlocks {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (C : Quotient p.square) :
    C∈squareAt p b ↔ b∈appearanceBlocks p.square (rowCopy τ) C := by
  simp only [appearanceBlocks,Finset.mem_filter,Finset.mem_univ,true_and,mem_squareAt_iff]

theorem circleAt_mem_appearanceBlocks {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (C : Quotient p.circle) :
    C∈circleAt p b ↔ b∈appearanceBlocks p.circle Sigma.fst C := by
  simp only [appearanceBlocks,Finset.mem_filter,Finset.mem_univ,true_and,mem_circleAt_iff]

theorem rowFirst_le_of_mem {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (C : Quotient p.square) (h : C∈squareAt p b) : rowFirst p C ≤ b := by
  obtain ⟨x,hb,hx⟩ := (mem_squareAt_iff p b C).mp h
  simpa only [rowFirst,hb,hx] using firstAppearance_le p.square (rowCopy τ) x

theorem row_le_last_of_mem {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (C : Quotient p.square) (h : C∈squareAt p b) : b ≤ rowLast p C := by
  obtain ⟨x,hb,hx⟩ := (mem_squareAt_iff p b C).mp h
  simpa only [rowLast,hb,hx] using le_lastAppearance p.square (rowCopy τ) x

theorem circleFirst_le_of_mem {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (C : Quotient p.circle) (h : C∈circleAt p b) : rootedCircleFirst p C ≤ b := by
  obtain ⟨x,hb,hx⟩ := (mem_circleAt_iff p b C).mp h
  simpa only [rootedCircleFirst,hb,hx] using firstAppearance_le p.circle Sigma.fst x

theorem circle_le_last_of_mem {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (C : Quotient p.circle) (h : C∈circleAt p b) : b ≤ rootedCircleLast p C := by
  obtain ⟨x,hb,hx⟩ := (mem_circleAt_iff p b C).mp h
  simpa only [rootedCircleLast,hb,hx] using le_lastAppearance p.circle Sigma.fst x

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `circle_loss` -/

section

/-! # Exact within-copy circle loss

Source circle labels are injective. The two distinct outer ports therefore
contribute exactly one lost vertex each when they hit an old source circle.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival

theorem sourceCirclesAt_card {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) : (sourceCirclesAt p b).card=(τ b).interior+2 := by
  rw [sourceCirclesAt,Finset.card_image_of_injective]
  · exact Finset.card_fin _
  · intro u v h
    exact p.source_circle_injective b u v (Quotient.exact h)

theorem outer_class_ne {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) :
    Quotient.mk p.circle (outerCircle τ b 0) ≠ Quotient.mk p.circle (outerCircle τ b 1) :=
  fun h => p.outer_distinct b (Quotient.exact h)

theorem outer_mem_sourceCirclesAt_iff {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (u : Fin 2) :
    Quotient.mk p.circle (outerCircle τ b u)∈sourceCirclesAt p b ↔
      ∃ v,p.circle.r (sourceCircle τ b v) (outerCircle τ b u) := by
  constructor
  · intro h
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp h
    exact ⟨v,Quotient.exact hv⟩
  · rintro ⟨v,hv⟩
    exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,Quotient.sound hv⟩

noncomputable def outerSourceIndicator {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (u : Fin 2) : ℕ :=
  if Quotient.mk p.circle (outerCircle τ b u)∈sourceCirclesAt p b then 1 else 0

theorem circleAt_card_add_indicators {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) :
    (circleAt p b).card+outerSourceIndicator p b 0+outerSourceIndicator p b 1=
      (τ b).interior+2+2 := by
  have hs := sourceCirclesAt_card p b
  have hn := outer_class_ne p b
  by_cases h0 : Quotient.mk p.circle (outerCircle τ b 0)∈sourceCirclesAt p b <;>
    by_cases h1 : Quotient.mk p.circle (outerCircle τ b 1)∈sourceCirclesAt p b <;>
    simp [circleAt,outerSourceIndicator,Finset.card_insert_of_notMem,h0,h1,hn,hs]

theorem circleLoss_eq_indicators {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) :
    circleLoss p b=outerSourceIndicator p b 0+outerSourceIndicator p b 1 := by
  have h := circleAt_card_add_indicators p b
  unfold circleLoss
  omega

theorem circleLoss_le_two {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) : circleLoss p b ≤ 2 := by
  rw [circleLoss_eq_indicators]
  unfold outerSourceIndicator
  split <;> split <;> omega

theorem circleLoss_eq_zero_iff {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) : circleLoss p b=0 ↔ ¬OuterSourceCollision p b := by
  rw [circleLoss_eq_indicators]
  simp [outerSourceIndicator,OuterSourceCollision,←outer_mem_sourceCirclesAt_iff]

theorem circleLoss_pos_of_collision {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (h : OuterSourceCollision p b) : 1 ≤ circleLoss p b := by
  have hn : circleLoss p b ≠ 0 := fun hz => (circleLoss_eq_zero_iff p b).mp hz h
  omega

theorem circleLoss_eq_two_of_boundaryMatch {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (h : SourceBoundaryMatch p b) : circleLoss p b=2 := by
  have h0 : Quotient.mk p.circle (outerCircle τ b 0)∈sourceCirclesAt p b := by
    apply (outer_mem_sourceCirclesAt_iff p b 0).mpr
    rcases h with h | h
    · exact ⟨_,h.1⟩
    · exact ⟨_,h.2⟩
  have h1 : Quotient.mk p.circle (outerCircle τ b 1)∈sourceCirclesAt p b := by
    apply (outer_mem_sourceCirclesAt_iff p b 1).mpr
    rcases h with h | h
    · exact ⟨_,h.2⟩
    · exact ⟨_,h.1⟩
  simp only [circleLoss_eq_indicators,outerSourceIndicator,ite_eq_left h0,ite_eq_left h1]

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `mate_directions` -/

section

/-! # Chronological directions of actual external mates

A first-appearance row can only mate forward; a last-appearance row can only
mate backward. Each external mate carries the same original circle class.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof

@[simp] theorem factorCircle_copy {K : ℕ} (τ : Fin K → FramedShape) (x : CopyFactor τ) :
    (factorCircle τ x).1=x.1 := by
  rcases x with ⟨b,x⟩
  cases x <;> rfl

theorem rowClass_first_or_last_of_no_middle {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (hz : middleRowClasses p b=∅)
    (C : Quotient p.square) (hC : C∈squareAt p b) :
    rowFirst p C=b ∨ rowLast p C=b := by
  have h0 := rowFirst_le_of_mem p b C hC
  have h1 := row_le_last_of_mem p b C hC
  by_contra h
  have hne0 : rowFirst p C ≠ b := fun he => h (Or.inl he)
  have hne1 : rowLast p C ≠ b := fun he => h (Or.inr he)
  have hm : C∈middleRowClasses p b := Finset.mem_filter.mpr
    ⟨hC,lt_of_le_of_ne h0 hne0,lt_of_le_of_ne h1 hne1.symm⟩
  simp [hz] at hm

theorem external_mate_circle_future_of_rowFirst {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (x : GlobalSlots (copyDegree τ k))
    (hext : (W.val.val x).1.1 ≠ x.1.1)
    (hf : rowFirst p (Quotient.mk p.square (factorRow τ x.1))=x.1.1) :
    x.1.1 < rootedCircleLast p (Quotient.mk p.circle (factorCircle τ x.1)) := by
  have hs := congrArg Prod.fst (W.property x)
  have hc := congrArg Prod.snd (W.property x)
  change Quotient.mk p.square (factorRow τ (W.val.val x).1)=
    Quotient.mk p.square (factorRow τ x.1) at hs
  change Quotient.mk p.circle (factorCircle τ (W.val.val x).1)=
    Quotient.mk p.circle (factorCircle τ x.1) at hc
  have hr := firstAppearance_le p.square (rowCopy τ) (factorRow τ (W.val.val x).1)
  change rowFirst p (Quotient.mk p.square (factorRow τ (W.val.val x).1)) ≤
    rowCopy τ (factorRow τ (W.val.val x).1) at hr
  rw [hs,factorRow_copy,hf] at hr
  have hforward : x.1.1 < (W.val.val x).1.1 := lt_of_le_of_ne hr hext.symm
  have hlast := le_lastAppearance p.circle Sigma.fst (factorCircle τ (W.val.val x).1)
  change (factorCircle τ (W.val.val x).1).1 ≤
    rootedCircleLast p (Quotient.mk p.circle (factorCircle τ (W.val.val x).1)) at hlast
  rw [factorCircle_copy,hc] at hlast
  exact lt_of_lt_of_le hforward hlast

theorem external_mate_circle_past_of_rowLast {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (x : GlobalSlots (copyDegree τ k))
    (hext : (W.val.val x).1.1 ≠ x.1.1)
    (hl : rowLast p (Quotient.mk p.square (factorRow τ x.1))=x.1.1) :
    rootedCircleFirst p (Quotient.mk p.circle (factorCircle τ x.1)) < x.1.1 := by
  have hs := congrArg Prod.fst (W.property x)
  have hc := congrArg Prod.snd (W.property x)
  change Quotient.mk p.square (factorRow τ (W.val.val x).1)=
    Quotient.mk p.square (factorRow τ x.1) at hs
  change Quotient.mk p.circle (factorCircle τ (W.val.val x).1)=
    Quotient.mk p.circle (factorCircle τ x.1) at hc
  have hr := le_lastAppearance p.square (rowCopy τ) (factorRow τ (W.val.val x).1)
  change rowCopy τ (factorRow τ (W.val.val x).1) ≤
    rowLast p (Quotient.mk p.square (factorRow τ (W.val.val x).1)) at hr
  rw [hs,factorRow_copy,hl] at hr
  have hbackward : (W.val.val x).1.1 < x.1.1 := lt_of_le_of_ne hr hext
  have hfirst := firstAppearance_le p.circle Sigma.fst (factorCircle τ (W.val.val x).1)
  change rootedCircleFirst p (Quotient.mk p.circle (factorCircle τ (W.val.val x).1)) ≤
    (factorCircle τ (W.val.val x).1).1 at hfirst
  rw [factorCircle_copy,hc] at hfirst
  exact lt_of_le_of_lt hfirst hbackward

theorem circle_class_mem_middle {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (z : CircleOccurrence τ) (hb : z.1=b)
    (hfirst : rootedCircleFirst p (Quotient.mk p.circle z) < b)
    (hlast : b < rootedCircleLast p (Quotient.mk p.circle z)) :
    Quotient.mk p.circle z∈middleCircleClasses p b := by
  exact Finset.mem_filter.mpr ⟨(mem_circleAt_iff p b _).mpr ⟨z,hb,rfl⟩,hfirst,hlast⟩

theorem weightedMiddle_pos_of_circle_middle {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (C : Quotient p.circle)
    (hC : C∈middleCircleClasses p b) : 1 ≤ weightedMiddle p b := by
  have hpos := Finset.card_pos.mpr (show (middleCircleClasses p b).Nonempty from ⟨C,hC⟩)
  unfold weightedMiddle
  omega

end EllipsoidFitting.Graph.InitialRootedWick

end
