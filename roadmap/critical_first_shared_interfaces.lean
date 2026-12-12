import roadmap.critical_first_copy_columns

/-! # External shared classes of one copy at the native minimum

Among classes present in both trees of a copy, remove those confined to
that copy. What remains is either one row class or two column classes.
Every copy with a shared row has an internal Wick mate for every witness.
-/

open scoped Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ProfileEscape
open private crossPairs copy_eq_iff from roadmap.critical_first_copy_columns

private abbrev Pos := Fin (2*4*(0+2))
private abbrev Occ (n : Pos → ℕ) := Σ k, Fin (n k)

/-- Quotient classes present in both trees of e and represented in at
least one tree of another copy. Applies to either kind of vertex. -/
noncomputable def firstExternalSharedClasses {n : Pos → ℕ} (r : Setoid (Occ n)) [Fintype (Quotient r)] (e : Fin 8) :=
  Finset.univ.filter fun x : Quotient r =>
    (∃ a : Fin (n (copyFirstTree e)), Quotient.mk r ⟨copyFirstTree e,a⟩ = x) ∧
    (∃ b : Fin (n (copySecondTree e)), Quotient.mk r ⟨copySecondTree e,b⟩ = x) ∧
    ∃ z : Occ n, Quotient.mk r z = x ∧ copyOf z.1 ≠ e

private theorem count_external {n : Pos → ℕ} (r : Setoid (Occ n)) [Fintype (Quotient r)]
    (inj : ∀ i a b, r.r ⟨i,a⟩ ⟨i,b⟩ → a=b)
    (repeats : ∀ (i : Pos) (a : Fin (n i)), ∃ j, j ≠ i ∧ ∃ b, r.r ⟨i,a⟩ ⟨j,b⟩) (e : Fin 8) :
    (firstExternalSharedClasses r e).card +
      (Finset.univ.filter fun x : Quotient r => ∀ z : Occ n, Quotient.mk r z = x → copyOf z.1 ∈ ({e}:Finset _)).card =
        (crossPairs r e).card := by
  let A := copyFirstTree e
  let B := copySecondTree e
  let shared := Finset.univ.filter fun x : Quotient r =>
    (∃ a : Fin (n A), Quotient.mk r ⟨A,a⟩ = x) ∧ (∃ b : Fin (n B), Quotient.mk r ⟨B,b⟩ = x)
  let confined := Finset.univ.filter fun x : Quotient r =>
    ∀ z : Occ n, Quotient.mk r z = x → copyOf z.1 ∈ ({e}:Finset _)
  let label (a : Fin (n A) × Fin (n B)) := Quotient.mk r ⟨A,a.1⟩
  have image : (crossPairs r e).image label = shared := by
    ext x
    simp only [crossPairs,shared,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨a,b⟩,hr,rfl⟩
      exact ⟨⟨a,rfl⟩,⟨b,(Quotient.sound hr).symm⟩⟩
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      exact ⟨⟨a,b⟩,Quotient.exact (ha.trans hb.symm),ha⟩
  have one : Set.InjOn label (↑(crossPairs r e)) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    have eq := inj A a c (Quotient.exact he)
    subst c
    exact Prod.ext rfl (inj B b d (r.trans (r.symm (Finset.mem_filter.mp hab).2) (Finset.mem_filter.mp hcd).2))
  have sub : confined ⊆ shared := by
    intro x hx
    have inside := (Finset.mem_filter.mp hx).2
    obtain ⟨⟨i,a⟩,ha⟩ := Quotient.exists_rep x
    obtain ⟨j,hji,b,hab⟩ := repeats i a
    have hb : Quotient.mk r ⟨j,b⟩ = x := (Quotient.sound hab).symm.trans ha
    have hi := (copy_eq_iff i e).mp (Finset.mem_singleton.mp (inside ⟨i,a⟩ ha))
    have hj := (copy_eq_iff j e).mp (Finset.mem_singleton.mp (inside ⟨j,b⟩ hb))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hji rfl).elim
    · exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    · exact ⟨⟨b,hb⟩,⟨a,ha⟩⟩
    · exact (hji rfl).elim
  have remaining : firstExternalSharedClasses r e = shared \ confined := by
    ext x
    simp only [firstExternalSharedClasses,shared,confined,Finset.mem_sdiff,Finset.mem_filter,
      Finset.mem_univ,true_and,Finset.mem_singleton,not_forall,exists_prop,and_assoc,A,B]
  change (firstExternalSharedClasses r e).card + confined.card = _
  rw [remaining,Finset.card_sdiff_add_card_eq_card sub,←image,Finset.card_image_of_injOn one]

variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev T := Shapes (fun i => (w i).val)
variable (p : TraceOverlapPattern (T w)) (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)

include hp in
/-- External shared rows have weight two and external shared columns
weight one. The total is exactly two at every copy. -/
theorem first_shared_interface_weight (e : Fin 8) :
    2*(firstExternalSharedClasses p.square e).card + (firstExternalSharedClasses p.circle e).card = 2 := by
  obtain ⟨W⟩ := (Finset.mem_filter.mp hp).2.2.2.2
  have live := overlapMoment_ne_zero_of_witness (fun i => (w i).val) (d:=1) (by decide) p W
  have rows := count_external p.square p.square_injective
    (square_occurrence_repeats 1 p (fun i => Cactus.encode_index_le_two (w i).val)
      (fun i => Cactus.encode_square_not_isolated (w i).val) live) e
  have cols := count_external p.circle p.circle_injective
    (circle_occurrence_repeats 1 p (fun i => Cactus.encode_index_le_two (w i).val)
      (fun i => Cactus.encode_circle_not_isolated (w i).val) live) e
  change (firstExternalSharedClasses p.square e).card + insideSquares p {e} = (firstCopyRowPairs p e).card at rows
  change (firstExternalSharedClasses p.circle e).card + insideCircles p {e} = (firstCopyColumnPairs p e).card at cols
  have total := first_minimum_copy_intersections w p hp e
  omega

include hp in
/-- Exactly one shared row reaches another copy, or exactly two shared
columns do. The other kind has no external shared class. -/
theorem first_shared_interface_dichotomy (e : Fin 8) :
    ((firstExternalSharedClasses p.square e).card = 1 ∧ (firstExternalSharedClasses p.circle e).card = 0) ∨
    ((firstExternalSharedClasses p.square e).card = 0 ∧ (firstExternalSharedClasses p.circle e).card = 2) := by
  have total := first_shared_interface_weight w p hp e
  omega

include hp in
/-- Every Wick witness pairs two slots within any copy with a shared row. -/
theorem first_row_sharing_internal_mate (W : OverlapWickWitness p) (e : Fin 8)
    (shared : (firstCopyRowPairs p e).Nonempty) :
    ∃ a : FourierSlotOccurrence (T w), copyOf a.1.1 = e ∧ copyOf (W.mate a).1.1 = e := by
  by_contra h
  have ext (a : FourierSlotOccurrence (T w)) (ha : copyOf a.1.1 = e) : copyOf (W.mate a).1.1 ≠ e :=
    fun he => h ⟨a,ha,he⟩
  exact shared.ne_empty (first_minimum_external_copy_columns w p hp W e ext).1

end EllipsoidFitting.Roadmap.ShortCollision
