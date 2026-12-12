import roadmap.critical_first_surviving_branch
import roadmap.critical_first_sparse_copy_peeling
import roadmap.critical_first_four_pair_count

/-! # Pair layouts for all eight-copy native minima

Deleting two mutually paired copies preserves mate closure, even when their
seam slots stay within a copy. Iterating relative branch selection matches
the full original witness. The two copies in each pair also share an interior
mode whenever their two trees have a common row. -/

open scoped Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin ProfileEscape
open private layout_of_involution from roadmap.critical_first_four_pair_count
open private copy_eq_iff from roadmap.critical_first_copy_columns

private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev T := Shapes (fun i => (w i).val)
private abbrev Slot := FourierSlotOccurrence (T w)
variable (p : TraceOverlapPattern (T w)) (W : OverlapWickWitness p)
private noncomputable abbrev dst (a : Slot w) := copyOf (q:=4) (W.mate a).1.1

/-- All external slots of one copy go to the specified second copy. -/
def FirstExternalMatesTo (e v : Fin 8) : Prop :=
  ∀ a : Slot w, copyOf a.1.1 = e → dst w p W a ≠ e → dst w p W a = v

private abbrev partners (e v : Fin 8) := v ≠ e ∧ FirstExternalMatesTo w p W e v ∧ FirstExternalMatesTo w p W v e

/-- The interior columns of both trees share the specified bit, with the
corresponding number of exported slots on the common root row. -/
def FirstSharedInteriorMode (e : Fin 8) (b : Bool) : Prop :=
  (firstExternalSharedClasses p.square e).Nonempty ∧
  (∀ a : Slot w, copyOf a.1.1 = e →
    a.1.2.2 ≠ (T w a.1.1).left ∧ a.1.2.2 ≠ (T w a.1.1).right →
    (dst w p W a = e ↔ b = true)) ∧
  (firstExternalRootSlots w p W e).card = if b then 2 else 6

/-- Two partners either both have disjoint rows within their copy, or share
one common interior mode and the corresponding two or six root exports. -/
def FirstPairedCopyTypes (e v : Fin 8) : Prop :=
  (firstCopyRowPairs p e = ∅ ∧ firstCopyRowPairs p v = ∅) ∨
  ∃ b : Bool, FirstSharedInteriorMode w p W e b ∧ FirstSharedInteriorMode w p W v b

/-- Reciprocal external destinations suffice to erase a pair from any
mate-closed set. Internal mate pairs of the removed copies are allowed. -/
theorem first_survivors_erase_partners {U : Finset (Fin 8)} (closed : FirstSurvivingCopies w p W U)
    {e v : Fin 8} (send : FirstExternalMatesTo w p W e v) (back : FirstExternalMatesTo w p W v e) :
    FirstSurvivingCopies w p W ((U.erase e).erase v) := by
  intro a ha
  simp only [Finset.mem_erase] at ha ⊢
  have twice : dst w p W (W.mate a) = copyOf a.1.1 := by
    change copyOf (W.mate (W.mate a)).1.1 = _
    rw [W.mate_involutive]
  exact ⟨fun eq => ha.2.1 (twice.symm.trans (back (W.mate a) eq (twice ▸ ha.1))),
    fun eq => ha.1 (twice.symm.trans (send (W.mate a) eq (twice ▸ ha.2.1))), closed a ha.2.2⟩

private theorem all_have_partners
    (peel : ∀ U : Finset (Fin 8), U.Nonempty → FirstSurvivingCopies w p W U →
      ∃ e ∈ U, ∃ v ∈ U, partners w p W e v)
    (U : Finset (Fin 8)) (closed : FirstSurvivingCopies w p W U) :
    ∀ i ∈ U, ∃ j, partners w p W i j := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro i hi
    obtain ⟨e,he,v,hv,ne,send,back⟩ := peel U ⟨i,hi⟩ closed
    by_cases ie : i=e
    · exact ie ▸ ⟨v,ne,send,back⟩
    by_cases iv : i=v
    · exact iv ▸ ⟨e,ne.symm,back,send⟩
    have sub : (U.erase e).erase v ⊂ U :=
      Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset ..) (Finset.erase_ssubset he)
    exact ih _ sub (first_survivors_erase_partners w p W closed send back) i
      (Finset.mem_erase.mpr ⟨iv,Finset.mem_erase.mpr ⟨ie,hi⟩⟩)

variable (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)

include hp in
private theorem send_unique {e v u : Fin 8} (hv : FirstExternalMatesTo w p W e v)
    (hu : FirstExternalMatesTo w p W e u) : v=u := by
  have hk : copyOf (q:=4) (copyFirstTree e)=e := (copy_eq_iff _ _).mpr (.inl rfl)
  obtain ⟨a,ha,out⟩ := first_minimum_each_tree_exports w p hp W (copyFirstTree e)
  rw [hk] at out
  exact (hv a ((congrArg (copyOf (q:=4)) ha).trans hk) out).symm.trans
    (hu a ((congrArg (copyOf (q:=4)) ha).trans hk) out)

include hp in
private theorem shared_partner_mode {e v : Fin 8} (send : FirstExternalMatesTo w p W e v)
    (shared : (firstExternalSharedClasses p.square e).Nonempty) :
    ∃ b : Bool, FirstSharedInteriorMode w p W e b ∧ FirstSharedInteriorMode w p W v b := by
  obtain ⟨x,hx⟩ := shared
  obtain ⟨u,_,support,hxu,balance⟩ := first_shared_root_partner w p hp W hx
  have card := first_external_root_slots_card_two_or_six w p hp e ⟨x,hx⟩ W
  have pos : 0 < (firstExternalRootSlots w p W e).card := by omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp pos
  obtain ⟨ha,hr,out⟩ := (Finset.mem_filter.mp ha).2
  have dest := first_shared_root_export_to_partner w p W hp hx support a ha hr out
  have eq := dest.symm.trans (send a ha out)
  subst v
  obtain ⟨b,mode,bc⟩ := first_external_row_copy_interiors w p hp e ⟨x,hx⟩ W
  obtain ⟨c,mode',cc⟩ := first_external_row_copy_interiors w p hp u ⟨x,hxu⟩ W
  have bits : b=c := by
    have h := bc.symm.trans (balance.trans cc)
    cases b <;> cases c <;> simp_all
  subst c
  exact ⟨b,⟨⟨x,hx⟩,mode,bc⟩,⟨⟨x,hxu⟩,mode',cc⟩⟩

include hp in
theorem first_external_partners_same_type {e v : Fin 8}
    (send : FirstExternalMatesTo w p W e v) (back : FirstExternalMatesTo w p W v e) :
    FirstPairedCopyTypes w p W e v := by
  by_cases he : (firstExternalSharedClasses p.square e).Nonempty
  · exact .inr (shared_partner_mode w p W hp send he)
  have hv : ¬(firstExternalSharedClasses p.square v).Nonempty := by
    intro hv
    obtain ⟨_,_,h⟩ := shared_partner_mode w p W hp back hv
    exact he h.1
  have empty (i : Fin 8) (h : ¬(firstExternalSharedClasses p.square i).Nonempty) : firstCopyRowPairs p i = ∅ := by
    by_contra hn
    have hc := (first_row_sharing_forces_external_row w p hp i (Finset.nonempty_iff_ne_empty.mpr hn)).1
    exact h (Finset.card_pos.mp (by omega))
  exact .inl ⟨empty e he,empty v hv⟩

include hp in
private theorem full_layout_of_peel
    (peel : ∀ U : Finset (Fin 8), U.Nonempty → FirstSurvivingCopies w p W U →
      ∃ e ∈ U, ∃ v ∈ U, partners w p W e v) :
    ∃ l : FirstFourPairLayout,
      (∀ a : Slot w, dst w p W a ≠ copyOf a.1.1 → dst w p W a = firstOtherPairedCopy l (copyOf a.1.1)) ∧
      ∀ e, FirstPairedCopyTypes w p W e (firstOtherPairedCopy l e) := by
  have all (i : Fin 8) : ∃ j, partners w p W i j := all_have_partners w p W peel Finset.univ
    (fun _ _ => Finset.mem_univ _) i (Finset.mem_univ _)
  choose mate spec using all
  have invol : Function.Involutive mate := fun i => send_unique w p W hp (spec (mate i)).2.1 (spec i).2.2
  obtain ⟨layout,paired⟩ := layout_of_involution mate invol (fun i => (spec i).1)
  refine ⟨layout,fun a out => ?_,fun i => ?_⟩ <;> rw [paired]
  · exact (spec _).2.1 a rfl out
  · exact first_external_partners_same_type w p W hp (spec i).2.1 (spec i).2.2

/-- Every minimum pattern, for any choice of its original Wick witness, has
four reciprocal pairs of copies. Each pair has disjoint rows on both sides,
internal interiors on both sides with two root exports, or external interiors
on both sides with six root exports. -/
theorem first_minimum_pair_layout (w : Pos → f.support) (p : TraceOverlapPattern (T w))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) (W : OverlapWickWitness p) :
    ∃ l : FirstFourPairLayout,
      (∀ a : Slot w, dst w p W a ≠ copyOf a.1.1 → dst w p W a = firstOtherPairedCopy l (copyOf a.1.1)) ∧
      ∀ e, FirstPairedCopyTypes w p W e (firstOtherPairedCopy l e) := by
  apply full_layout_of_peel w p W hp
  intro U nonempty closed
  obtain ⟨e,he,x,branch⟩ := first_survivors_probe w p hp U nonempty
  obtain ⟨v,hv,ne,send,back⟩ := first_surviving_branch_partner w p W hp closed he branch
  exact ⟨e,he,v,hv,ne,send,back⟩

end EllipsoidFitting.Roadmap.ShortCollision
