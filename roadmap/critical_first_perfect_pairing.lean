import roadmap.critical_first_four_pair_count
import roadmap.critical_first_four_survivors
import roadmap.critical_first_small_ears

/-! # Successive reciprocal pairs on the original eight copies

A closed pair at the end of the trace has only one legal mate destination.
Reinserting a reciprocal pair preserves copywise constancy of the mate
destination. These statements concern the same Wick witness at every step. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape

private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev T := Shapes (fun i => (w i).val)
private abbrev Slot := FourierSlotOccurrence (T w)
variable (p : TraceOverlapPattern (T w)) (W : OverlapWickWitness p)

private noncomputable abbrev mateCopy (a : Slot w) := copyOf (W.mate a).1.1
private abbrev uniform (J : Finset (Fin 8)) :=
  ∀ a b : Slot w, copyOf a.1.1 ∈ J → copyOf a.1.1 = copyOf b.1.1 → mateCopy w p W a = mateCopy w p W b

private theorem add_pair {J : Finset (Fin 8)} {e v : Fin 8}
    (send : ∀ a : Slot w, copyOf a.1.1 = e → mateCopy w p W a = v)
    (back : ∀ a : Slot w, copyOf a.1.1 = v → mateCopy w p W a = e)
    (rest : uniform w p W ((J.erase e).erase v)) : uniform w p W J := by
  intro a b ha hab
  by_cases he : copyOf a.1.1 = e
  · exact (send a he).trans (send b (hab.symm.trans he)).symm
  by_cases hv : copyOf a.1.1 = v
  · exact (back a hv).trans (back b (hab.symm.trans hv)).symm
  exact rest a b (Finset.mem_erase.mpr ⟨hv,Finset.mem_erase.mpr ⟨he,ha⟩⟩) hab

private theorem erase_two_card {J : Finset (Fin 8)} {e v : Fin 8} (he : e ∈ J) (hv : v ∈ J) (hn : v ≠ e) :
    ((J.erase e).erase v).card + 2 = J.card := by
  have h₁ := Finset.card_erase_add_one he
  have h₂ := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hn,hv⟩ : v ∈ J.erase e)
  omega

private theorem four_uniform {J : Finset (Fin 8)} (hj : J.card = 4) (closed : FirstSurvivingCopies w p W J)
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (rows : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (branch : ∃ e ∈ J, ∃ x, FirstSurvivingBranch w p J e x) : uniform w p W J := by
  obtain ⟨e,he,x,hx⟩ := branch
  obtain ⟨v,hv,hne,send,back⟩ := first_surviving_branch_reciprocal w p W hp rows closed he hx
  apply add_pair w p W send back
  let J₂ := (J.erase e).erase v
  have size : J₂.card = 2 := by
    have := erase_two_card he hv hne
    dsimp [J₂]
    omega
  obtain ⟨s,t,_,hs,st,ts⟩ := first_last_two_reciprocal w p W size
    (first_survivors_erase_pair w p W closed send back) rows
  intro a b ha hab
  change copyOf a.1.1 ∈ J₂ at ha
  rw [hs,Finset.mem_insert,Finset.mem_singleton] at ha
  exact ha.elim (fun h => (st a h).trans (st b (hab.symm.trans h)).symm)
    (fun h => (ts a h).trans (ts b (hab.symm.trans h)).symm)

private theorem complete_layout {u v : Fin 8} (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (rows : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (send : ∀ a : Slot w, copyOf a.1.1 = u → mateCopy w p W a = v)
    (back : ∀ a : Slot w, copyOf a.1.1 = v → mateCopy w p W a = u)
    (rest : uniform w p W (firstSixSurvivors u v)) : ∃ l, p ∈ firstFourPairPatterns w l := by
  by_contra h
  obtain ⟨a,b,hab,hn⟩ := (first_outside_four_pair_iff_split w hp rows W).mp h
  apply hn
  apply add_pair w p W send back (J:=Finset.univ) _ a b (Finset.mem_univ _) hab
  have eq : ((Finset.univ : Finset (Fin 8)).erase u).erase v = firstSixSurvivors u v := by
    ext i
    simp only [Finset.mem_erase,Finset.mem_univ,firstSixSurvivors,Finset.mem_filter,true_and,and_comm]
  exact eq.symm ▸ rest

open private mate_position_eq from roadmap.critical_first_four_pair_count

/-- Every row-disjoint native minimum has a perfect matching of its eight copies.
A single layout realizes all slot mates of the specified original Wick witness. -/
theorem first_row_disjoint_has_layout
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (rows : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (W : OverlapWickWitness p) : ∃ l, FirstFourPairMatched w p l W := by
  obtain ⟨u,v,ear,uv,vu⟩ := first_separated_ear_for_witness w p W hp rows
  let w₆ := w ∘ firstRemainingPosition u v
  let p₆ := firstSixCopyPattern w p u v ear
  have hm := first_six_copy_minimum w ear
  obtain ⟨i,x,_,branch⟩ := small_minimum_single_branch (q:=3) w₆ p₆ hm (Or.inr rfl)
  obtain ⟨hi,z,hz⟩ := first_six_branch_lifts w p ear i x branch
  let J₆ := firstSixSurvivors u v
  have closed := first_six_survivors_closed w p W u v uv vu
  obtain ⟨j,hj,hne,ij,ji⟩ := first_surviving_branch_reciprocal w p W hp rows closed hi hz
  let J₄ := (J₆.erase (firstSurvivingCopy u v i)).erase j
  have size : J₄.card = 4 := by
    have h₆ := first_six_survivors_card u v ear.2.2.1
    have h₄ := erase_two_card hi hj hne
    dsimp only [J₄,J₆]
    omega
  have rest := four_uniform w p W size (first_survivors_erase_pair w p W closed ij ji) hp rows
    (first_four_survivors_probe w p hp J₄ size)
  obtain ⟨l,hl⟩ := complete_layout w p W hp rows uv vu (add_pair w p W ij ji rest)
  obtain ⟨_,_,V,hV⟩ := Finset.mem_filter.mp hl
  exact ⟨l,fun a => (congrArg copyOf (mate_position_eq w hp rows W V a)).trans (hV a)⟩

end EllipsoidFitting.Roadmap.ShortCollision
