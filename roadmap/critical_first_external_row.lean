import roadmap.critical_first_shared_interfaces
import roadmap.critical_first_joint_addresses
import graph.critical.R_incoming

/-! # The unique external shared row is the boundary root

When the two trees of a copy share a row represented elsewhere, their common
trace seam is confined to the copy. Its boundary slots pair to each other.
Their two outer boundary slots go to another copy, identifying the external
shared row with the roots of both original trees.
-/

open scoped Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ProfileEscape
open private copy_eq_iff seam_mem from roadmap.critical_first_copy_columns
open private incoming_boundary_slot_unique from graph.critical.R_incoming

private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
private abbrev Sl := FourierSlotOccurrence (T w)
variable (p : TraceOverlapPattern (T w)) (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
private abbrev col (a : Sl w) := Quotient.mk p.circle (slotCircle (ts w) a)
private abbrev row (a : Sl w) := Quotient.mk p.square (slotSquare (ts w) a)
private noncomputable abbrev rootAt (i : Pos) : SquareOccurrence (T w) := ⟨i,encodedRootRow (ts w) i⟩

private theorem first_prev : ∀ e : Fin 8, ∃ j : Pos, nextIndex j = copyFirstTree e ∧ copyOf j ≠ e := by decide
private theorem second_next : ∀ e : Fin 8, copyOf (nextIndex (copySecondTree e)) ≠ e := by decide

private theorem room {r : Setoid (CircleOccurrence (T w))} (e : Fin 8)
    {x : Quotient r} (none : x ∉ firstExternalSharedClasses r e)
    (a : Fin (T w (copyFirstTree e)).circles) (ha : Quotient.mk r ⟨copyFirstTree e,a⟩ = x)
    (b : Fin (T w (copySecondTree e)).circles) (hb : Quotient.mk r ⟨copySecondTree e,b⟩ = x)
    (c : CircleOccurrence (T w)) (hc : Quotient.mk r c = x) : copyOf c.1 = e := by
  by_contra hn
  have h : x ∈ firstExternalSharedClasses r e :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨a,ha⟩,⟨b,hb⟩,c,hc,hn⟩
  exact none h

/-- An outer boundary slot exits the copy when its column is not shared
by both trees and the exterior. -/
theorem first_boundary_mates_of_confined_column (W : OverlapWickWitness p) (e : Fin 8)
    : (col w p (criticalLeftBoundarySlot (ts w) (copyFirstTree e)) ∉ firstExternalSharedClasses p.circle e →
      copyOf (W.mate (criticalLeftBoundarySlot (ts w) (copyFirstTree e))).1.1 ≠ e) ∧
    (col w p (criticalRightBoundarySlot (ts w) (copySecondTree e)) ∉ firstExternalSharedClasses p.circle e →
      copyOf (W.mate (criticalRightBoundarySlot (ts w) (copySecondTree e))).1.1 ≠ e) := by
  let A := copyFirstTree e
  let B := copySecondTree e
  let a := criticalLeftBoundarySlot (ts w) A
  let b := criticalRightBoundarySlot (ts w) B
  have other {a' : Sl w} (h : copyOf (W.mate a').1.1 = e) :=
    (copy_eq_iff (W.mate a').1.1 e).mp h
  have rep (a' : Sl w) (j : Pos) (h : (W.mate a').1.1 = j) :
      ∃ d : Fin (T w j).circles, Quotient.mk p.circle ⟨j,d⟩ = col w p a' := by
    subst j
    exact ⟨_,W.mate_circle_class a'⟩
  constructor
  · intro none h
    obtain ⟨c,hc⟩ := rep a B ((other h).resolve_left (W.mate_block_ne a))
    obtain ⟨j,hj,hne⟩ := first_prev e
    have rel := p.trace_boundary j
    rw [show (⟨nextIndex j,(T w (nextIndex j)).left⟩ : CircleOccurrence (T w)) =
      ⟨A,(T w A).left⟩ from congrArg (fun t => (⟨t,(T w t).left⟩ : CircleOccurrence (T w))) hj] at rel
    exact hne (room w e none (x:=col w p a) _ rfl c hc ⟨j,(T w j).right⟩ (Quotient.sound rel))
  · intro none h
    obtain ⟨c,hc⟩ := rep b A ((other h).resolve_right (W.mate_block_ne b))
    exact second_next e (room w e none (x:=col w p b) c hc _ rfl ⟨nextIndex B,(T w (nextIndex B)).left⟩
      (Quotient.sound (p.circle.symm (p.trace_boundary B))))

private theorem outer_mates (W : OverlapWickWitness p) (e : Fin 8)
    (none : firstExternalSharedClasses p.circle e = ∅) :
    copyOf (W.mate (criticalLeftBoundarySlot (ts w) (copyFirstTree e))).1.1 ≠ e ∧
    copyOf (W.mate (criticalRightBoundarySlot (ts w) (copySecondTree e))).1.1 ≠ e := by
  have hm := first_boundary_mates_of_confined_column w p W e
  exact ⟨hm.1 (fun h => Finset.notMem_empty _ (none ▸ h)),hm.2 (fun h => Finset.notMem_empty _ (none ▸ h))⟩

/-- The two seam slots mate whenever their common column is confined to the copy. -/
theorem first_seam_mates_of_confined_column (W : OverlapWickWitness p) (e : Fin 8)
    (none : col w p (criticalRightBoundarySlot (ts w) (copyFirstTree e)) ∉ firstExternalSharedClasses p.circle e) :
    W.mate (criticalRightBoundarySlot (ts w) (copyFirstTree e)) =
      criticalLeftBoundarySlot (ts w) (copySecondTree e) := by
  let A := copyFirstTree e
  let B := copySecondTree e
  let a := criticalRightBoundarySlot (ts w) A
  let b := criticalLeftBoundarySlot (ts w) B
  have hab : col w p a = col w p b := Quotient.sound (Finset.mem_filter.mp (seam_mem p e)).2
  have hcopy := room w e none (x:=col w p a) _ rfl _ hab.symm _ (W.mate_circle_class a)
  have hblock : (W.mate a).1.1 = B :=
    ((copy_eq_iff _ e).mp hcopy).resolve_left (W.mate_block_ne a)
  apply incoming_boundary_slot_unique (ts w) B _ _ _ rfl
  have hname := (W.mate_circle_class a).trans hab
  generalize hc : slotCircle (ts w) (W.mate a) = u
  obtain ⟨j,c⟩ := u
  have hj : j = B := (congrArg Sigma.fst hc).symm.trans hblock
  subst j
  change Quotient.mk p.circle (slotCircle (ts w) (W.mate a)) = Quotient.mk p.circle ⟨B,(T w B).left⟩ at hname
  rw [hc] at hname
  exact congrArg (Sigma.mk B) (p.circle_injective _ _ _ (Quotient.exact hname))

private theorem seam_mates (W : OverlapWickWitness p) (e : Fin 8)
    (none : firstExternalSharedClasses p.circle e = ∅) :
    W.mate (criticalRightBoundarySlot (ts w) (copyFirstTree e)) =
      criticalLeftBoundarySlot (ts w) (copySecondTree e) := by
  exact first_seam_mates_of_confined_column w p W e (fun h => Finset.notMem_empty _ (none ▸ h))

include hp in
/-- The two seam slots pair to one another and both outside boundary slots
leave the copy whenever its external shared class is a row. -/
theorem first_external_row_boundary_mates (e : Fin 8)
    (hex : (firstExternalSharedClasses p.square e).Nonempty) (W : OverlapWickWitness p) :
    W.mate (criticalRightBoundarySlot (ts w) (copyFirstTree e)) =
        criticalLeftBoundarySlot (ts w) (copySecondTree e) ∧
      copyOf (W.mate (criticalLeftBoundarySlot (ts w) (copyFirstTree e))).1.1 ≠ e ∧
      copyOf (W.mate (criticalRightBoundarySlot (ts w) (copySecondTree e))).1.1 ≠ e := by
  have total := first_shared_interface_weight w p hp e
  have pos := Finset.card_pos.mpr hex
  have none : firstExternalSharedClasses p.circle e = ∅ := Finset.card_eq_zero.mp (by omega)
  exact ⟨seam_mates w p W e none,outer_mates w p W e none⟩

include hp in
/-- The externally shared row is exactly the root of each tree of the
copy. No row address in either tree is needed to specify it. -/
theorem first_external_shared_roots (e : Fin 8) (x : Quotient p.square)
    (hx : x ∈ firstExternalSharedClasses p.square e) :
    Quotient.mk p.square (rootAt w (copyFirstTree e)) = x ∧
      Quotient.mk p.square (rootAt w (copySecondTree e)) = x := by
  obtain ⟨W⟩ := (Finset.mem_filter.mp hp).2.2.2.2
  obtain ⟨hm,he,_⟩ := first_external_row_boundary_mates w p hp e ⟨x,hx⟩ W
  let A := copyFirstTree e
  let B := copySecondTree e
  let a := criticalRightBoundarySlot (ts w) A
  have hs := W.mate_square_class a
  change W.mate a = criticalLeftBoundarySlot (ts w) B at hm
  rw [hm] at hs
  change Quotient.mk p.square (rootAt w B) = Quotient.mk p.square (rootAt w A) at hs
  let ext := criticalLeftBoundarySlot (ts w) A
  have hin : Quotient.mk p.square (rootAt w A) ∈ firstExternalSharedClasses p.square e :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨_,rfl⟩,⟨_,hs⟩,_,W.mate_square_class ext,he⟩
  have size : (firstExternalSharedClasses p.square e).card ≤ 1 := by
    have ht := first_shared_interface_weight w p hp e
    omega
  have eq := (Finset.card_le_one.mp size) _ hin _ hx
  exact ⟨eq,hs.trans eq⟩

open private middle_row_copy_inj from roadmap.critical_first_joint_addresses
open private first_row_exists ends_mem from roadmap.critical_first_exceptional_rows

include hp in
/-- All occurrences of a shared row in its two-tree copy are roots if
that class is also represented in a different copy. -/
theorem first_external_shared_row_is_root (a b c : SquareOccurrence (T w))
    (ab : p.square.r a b) (ac : p.square.r a c)
    (same : copyOf a.1 = copyOf b.1) (ne : a.1 ≠ b.1) (other : copyOf c.1 ≠ copyOf a.1) :
    a.2 = encodedRootRow (ts w) a.1 := by
  let e := copyOf a.1
  let x := Quotient.mk p.square a
  have h₁ := (copy_eq_iff a.1 e).mp rfl
  have h₂ := (copy_eq_iff b.1 e).mp same.symm
  have rep (u : SquareOccurrence (T w)) (hu : Quotient.mk p.square u = x) (i : Pos) (h : u.1 = i) :
      ∃ v : Fin (T w i).squares, Quotient.mk p.square ⟨i,v⟩ = x := by
    subst i
    exact ⟨u.2,hu⟩
  have hmem : x ∈ firstExternalSharedClasses p.square e := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_,c,(Quotient.sound ac).symm,other⟩
    · rcases h₁ with ha | ha
      · exact rep a rfl _ ha
      · exact rep b (Quotient.sound ab).symm _ (h₂.resolve_right (fun hb => ne (ha.trans hb.symm)))
    · rcases h₁ with ha | ha
      · exact rep b (Quotient.sound ab).symm _ (h₂.resolve_left (fun hb => ne (ha.trans hb.symm)))
      · exact rep a rfl _ ha
  obtain ⟨hA,hB⟩ := first_external_shared_roots w p hp e x hmem
  have root : Quotient.mk p.square (rootAt w a.1) = x := by
    rcases h₁ with ha | ha
    · rwa [ha]
    · rwa [ha]
  exact p.square_injective _ _ _ (Quotient.exact root.symm)

include hp in
/-- Every endpoint previously requiring a free row address is the root of
its own tree. This holds before the six marked columns are chosen. -/
theorem first_free_row_endpoint_is_root (a : SquareOccurrence (T w))
    (ha : a ∈ firstFreeRowEndpoints p) : a.2 = encodedRootRow (ts w) a.1 := by
  obtain ⟨hf,b,hb,hcopy,hba⟩ := first_free_row_middle_partner w p hp ha
  have hne : a.1 ≠ b.1 := by
    have h := (Finset.mem_filter.mp hb).2.1
    change firstAppearance p.square Sigma.fst (Quotient.mk p.square b) < b.1 at h
    rw [hba,←hf] at h
    exact h.ne
  obtain ⟨x,hx,hxa⟩ := Finset.mem_image.mp ha
  have hax : Quotient.mk p.square a = x := hxa ▸ (ends_mem.mp (first_row_exists p x).choose_spec.1).1
  obtain ⟨c,hc,d,hd,hcd⟩ := Finset.one_lt_card.mp (Finset.mem_filter.mp hx).2
  obtain ⟨hc,hcx⟩ := Finset.mem_filter.mp hc
  obtain ⟨hd,hdx⟩ := Finset.mem_filter.mp hd
  have hdistinct : copyOf c.1 ≠ copyOf d.1 := fun he => hcd (middle_row_copy_inj w p hp hc hd he)
  rcases eq_or_ne (copyOf c.1) (copyOf a.1) with he | he
  · exact first_external_shared_row_is_root w p hp a b d (Quotient.exact hba.symm)
      (Quotient.exact (hax.trans hdx.symm)) hcopy.symm hne (fun h => hdistinct (he.trans h.symm))
  · exact first_external_shared_row_is_root w p hp a b c (Quotient.exact hba.symm)
      (Quotient.exact (hax.trans hcx.symm)) hcopy.symm hne he

/-- Every original row occurs in four Fourier slots of the full word. -/
theorem first_row_slot_card (b : SquareOccurrence (T w)) :
    (Finset.univ.filter fun s : Sl w => slotSquare (ts w) s = b).card = 4 := by
  let R := Finset.univ.filter fun s : Sl w => slotSquare (ts w) s = b
  have he : R = Finset.univ.image (rowFiberSlot (ts w) b) := by
    ext s
    simp only [R,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rcases b with ⟨j,r⟩
      rcases s with ⟨⟨k,u,c⟩,l⟩
      intro h
      change (⟨k,u⟩ : SquareOccurrence (T w)) = ⟨j,r⟩ at h
      cases h
      exact ⟨⟨c,l⟩,rfl⟩
    · rintro ⟨s,rfl⟩
      exact slotSquare_rowFiberSlot _ _ _
  have inj : Function.Injective (rowFiberSlot (ts w) b) := by
    rintro ⟨i,a⟩ ⟨j,c⟩ eqn
    have h := congrArg (fun s : Sl w => s.1.2.2.val) eqn
    change i.val = j.val at h
    obtain rfl := Fin.ext h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg (fun s : Sl w => s.2.val) eqn)))
  change R.card = _
  rw [he,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_congr (rowFiberNumbering (ts w) b),Fintype.card_fin]

end EllipsoidFitting.Roadmap.ShortCollision
