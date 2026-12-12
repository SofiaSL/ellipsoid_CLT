import roadmap.critical_first_excess_root_rows
import roadmap.critical_first_copy_columns

/-! # Least native refinements at the first positive deficit

A nonbacktracking collision on each two-tree copy can be preserved with one
literal contact per copy. Keeping the original Wick mates, these contacts
and the trace seams generates a finer native pattern of deficit at least four.
At deficit five either it is a genuine minimum, or it reconstructs the whole
original pattern. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape MinimalMarkedWick HorizontalInterval
open private exists_sample_for_sector from roadmap.critical_remainder_first_centering

private abbrev Pos := Fin (2*4*(0+2))
private abbrev Trees := Pos → DerivationTree
private abbrev Pat (ts : Trees) := TraceOverlapPattern (Shapes ts)
private abbrev sector (ts : Trees) (p : Pat ts) :=
  recoveredPatternSector ts (fun _ : Fin (2*4) => false) (alternatingFlip 4) p

/-- The two equivalence relations of a finer pattern imply those of the coarser one. -/
def FirstPatternRefines {ts : Trees} (b p : Pat ts) : Prop := b.square ≤ p.square ∧ b.circle ≤ p.circle

theorem first_pattern_deficit_mono {ts : Trees} {b p : Pat ts} (h : FirstPatternRefines b p) :
    dimensionDeficit ts b ≤ dimensionDeficit ts p := by
  have hr := MinimalMarkedWick.quotient_card_antitone h.1
  have hc := MinimalMarkedWick.quotient_card_antitone h.2
  unfold dimensionDeficit
  omega

private theorem eq_of_same_card {α : Type*} [Finite α] {r s : Setoid α} (h : r ≤ s)
    (card : Nat.card (Quotient r)=Nat.card (Quotient s)) : r=s := by
  letI : Fintype (Quotient r) := Fintype.ofFinite _
  letI : Fintype (Quotient s) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card] at card
  have inj := ((Fintype.bijective_iff_surjective_and_card (quotientProjection h)).mpr
    ⟨quotientProjection_surjective h,card⟩).1
  exact le_antisymm h (fun _ _ hh => Quotient.exact (inj (Quotient.sound hh)))

/-- A strict refinement always lowers the integer dimension deficit. -/
theorem first_pattern_eq_of_refines_deficit {ts : Trees} {b p : Pat ts} (h : FirstPatternRefines b p)
    (he : dimensionDeficit ts p ≤ dimensionDeficit ts b) : b=p := by
  have hr := MinimalMarkedWick.quotient_card_antitone h.1
  have hc := MinimalMarkedWick.quotient_card_antitone h.2
  unfold dimensionDeficit at he
  exact traceOverlapPattern_ext (eq_of_same_card h.1 (by omega)) (eq_of_same_card h.2 (by omega))

/-- Inclusion-minimal members of any selected family of diagrams. -/
noncomputable def firstPrimitiveIn {ts : Trees} (F : Finset (Pat ts)) :=
  F.filter fun p => ∀ b ∈ F, FirstPatternRefines b p → b=p

theorem first_exists_primitive_refinement {ts : Trees} (F : Finset (Pat ts)) {p : Pat ts} (hp : p ∈ F) :
    ∃ b ∈ firstPrimitiveIn F, FirstPatternRefines b p := by
  let S := F.filter (fun b => FirstPatternRefines b p)
  have mem : p ∈ S := Finset.mem_filter.mpr ⟨hp,le_rfl,le_rfl⟩
  obtain ⟨b,hb,least⟩ := Finset.exists_min_image S (dimensionDeficit ts) ⟨p,mem⟩
  obtain ⟨hbF,hbp⟩ := Finset.mem_filter.mp hb
  refine ⟨b,Finset.mem_filter.mpr ⟨hbF,?_⟩,hbp⟩
  intro a ha hab
  exact first_pattern_eq_of_refines_deficit hab (least a (Finset.mem_filter.mpr
    ⟨ha,hab.1.trans hbp.1,hab.2.trans hbp.2⟩))

/-- The native sector and an actual Wick witness already give the four-unit
floor before sample labels or coefficient cutoffs are imposed. -/
theorem first_native_live_floor {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
    {p : Pat (fun i => (w i).val)} (sec : sector _ p) (W : OverlapWickWitness p) :
    4 ≤ dimensionDeficit _ p ∧ (dimensionDeficit _ p=4 → p ∈ minimumNativePatterns (q:=4) (n:=0) _) := by
  let X : SupportedOriginalWickInput f (2*4*(0+2)) := ⟨w,p,W⟩
  obtain ⟨d,m,hd,h⟩ := exists_sample_for_sector (fun _ : Fin (2*4) => false) X
    ⟨sec,by simp [uniformBlockMarks]⟩
  have lo := twice_order_le_survivor_middleStepCount hd _ X h
  have hi := middleStepCount_le_twice_deficit _ d p (overlapMoment_ne_zero_of_witness _ hd p W)
  change 2*4 ≤ middleStepCount p at lo
  refine ⟨by omega,fun eq => Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq,by omega,sec,⟨W⟩⟩⟩

private abbrev A := copyFirstTree
private abbrev B := copySecondTree
private theorem adj : ∀ e : Fin 8, A e < B e := by decide
private theorem lastBlock : ∀ (e : Fin 8) (r : Pos), A e < r → r ≤ B e → r=B e := by decide
private theorem inCopy : ∀ (e : Fin 8) (r : Pos), A e ≤ r → r ≤ B e → copyOf r=e := by decide

private theorem pair_iff_interval {ts : Trees} (p : Pat ts) (e : Fin 8) :
    PairNonfresh p (A e) (B e) ↔ IntervalNonfresh p (A e) (B e) (B e) := by
  constructor
  · intro h
    refine ⟨B e,adj e,le_rfl,?_⟩
    rcases h with h|⟨a,b,h,ne⟩
    · exact .inl h
    · exact .inr ⟨a,b,h,ne.imp_right Or.inr⟩
  · rintro ⟨r,hr,hr',h⟩
    obtain rfl := lastBlock e r hr hr'
    rcases h with h|⟨a,b,h,ne⟩
    · exact .inl h
    · exact .inr ⟨a,b,h,ne.imp_right (fun n => n.resolve_left (not_not.mpr rfl))⟩

private abbrev Marks (ts : Trees) := WithinCopyCollisionMarks (Shapes ts) (copyOf (q:=4))

/-- For any choice of one genuine contact per copy, the marked Wick quotient
still lies in the native uncentered nonbacktracking sector. -/
theorem first_marked_refinement_sector {ts : Trees} {p : Pat ts} (sec : sector ts p) (W : OverlapWickWitness p)
    (M : Marks ts) (hM : M.Realized p) (contacts : ∀ e, M.MarksInterval (A e) (B e) (B e)) :
    sector ts (MinimalMarkedWick.pattern W M hM) := by
  apply (recoveredPatternSector_iff_trace ..).mpr
  intro e
  have rel := (recoveredPatternSector_iff_trace ..).mp sec e
  change PairNonfresh p (A e) (B e) ∧ ¬PairBacktracks p (A e) (B e) at rel
  let b := MinimalMarkedWick.pattern W M hM
  have ref := pattern_le_original W M hM
  refine ⟨(pair_iff_interval b e).mpr (M.intervalNonfresh_of_realized (marks_realized_pattern W M hM) (contacts e)),?_⟩
  rintro ⟨E,rs,cs⟩
  exact rel.2 ⟨E,fun a => ref.1 (rs a),fun c => ref.2 (cs c)⟩

/-- The contacts can be chosen with at most eight pairs of original vertices
in total, one per copy. -/
theorem first_eight_contact_marks {ts : Trees} {p : Pat ts} (sec : sector ts p) :
    ∃ M : Marks ts, M.Realized p ∧ M.square.card+M.circle.card ≤ 8 ∧ ∀ e, M.MarksInterval (A e) (B e) (B e) := by
  have choices (e : Fin 8) : ∃ a, LiteralCollisionMark.RealizedIn a p (A e) (B e) (B e) := by
    have rel := (recoveredPatternSector_iff_trace ..).mp sec e
    exact exists_literal_mark_of_interval_nonfresh ((pair_iff_interval p e).mp rel.1)
  choose marks hm using choices
  let M := marksOfIntervals (copyOf (q:=4)) A B B marks hm inCopy
  exact ⟨M,marksOfIntervals_realized ..,marksOfIntervals_card_le ..,fun e => marksOfIntervals_marks_interval e⟩

/-- At deficit five, any native Wick-compatible marked refinement either
reconstructs the original pattern exactly or is a native minimum. -/
theorem first_deficit_five_marked_alternative {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
    {p : Pat (fun i => (w i).val)} (hp : dimensionDeficit _ p=5) (sec : sector _ p) (W : OverlapWickWitness p)
    (M : Marks _) (hM : M.Realized p) (contacts : ∀ e, M.MarksInterval (A e) (B e) (B e)) :
    MinimalMarkedWick.pattern W M hM = p ∨
      MinimalMarkedWick.pattern W M hM ∈ minimumNativePatterns (q:=4) (n:=0) _ := by
  let b := MinimalMarkedWick.pattern W M hM
  have sec' := first_marked_refinement_sector sec W M hM contacts
  have floor := first_native_live_floor w sec' (MinimalMarkedWick.witness W M hM)
  have ref : FirstPatternRefines b p := pattern_le_original W M hM
  by_cases strict : dimensionDeficit _ b < dimensionDeficit _ p
  · exact .inr (floor.2 (by dsimp only [b] at *; omega))
  · exact .inl (first_pattern_eq_of_refines_deficit ref (le_of_not_gt strict))

end EllipsoidFitting.Roadmap.ShortCollision
