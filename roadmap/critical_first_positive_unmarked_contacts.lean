import roadmap.critical_first_unmarked_ideal_mass

/-! # Copy contacts already forced by a positive unmarked quotient

For any witness on a live generator, the unmarked quotient inherits the
absence of backtracking. A copy already carrying a non-seam contact must
therefore contain a middle step. At forced deficit one this allows at most
two of the eight copies to collide before their contacts are marked. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ShortCollision MinimalMarkedWick HorizontalInterval
open private noMarks noMarks_realized from roadmap.critical_nonback_deficit_mass
open private pair_iff_interval from roadmap.critical_first_primitive_patterns

private abbrev Trees := Fin 16 → DerivationTree
private abbrev Pat (ts : Trees) := TraceOverlapPattern (Shapes ts)
private abbrev A := copyFirstTree
private abbrev B := copySecondTree

/-- Copies having a row contact or a column contact other than their trace seam. -/
noncomputable def firstUnmarkedContactCopies {ts : Trees} {p : Pat ts} (W : OverlapWickWitness p) :=
  Finset.univ.filter fun e : Fin 8 => PairNonfresh (firstUnmarkedWickQuotient W) (A e) (B e)

theorem first_unmarked_contact_copies_le {ts : Trees} {p : Pat ts}
    (live : p ∈ firstLivePatterns ts) (W : OverlapWickWitness p) :
    ((firstUnmarkedContactCopies W).card:ℤ) ≤ 2*dimensionDeficit ts (firstUnmarkedWickQuotient W) := by
  let q := firstUnmarkedWickQuotient W
  have V : OverlapWickWitness q := MinimalMarkedWick.witness W (noMarks ts) (noMarks_realized ts p)
  have ref : FirstPatternRefines q p := pattern_le_original ..
  have nonzero := overlapMoment_ne_zero_of_witness ts (by decide : 0<1) q V
  have next : ∀ e : Fin 8, (B e).val=(A e).val+1 := by decide
  have last : ∀ (e : Fin 8) (r : Fin 16), A e < r → r ≤ B e → r=B e := by decide
  have inCopy : ∀ (e : Fin 8) (r : Fin 16), A e ≤ r → r ≤ B e → copyOf (q:=4) r=e := by decide
  let E := firstUnmarkedContactCopies W
  have step (e : E) : ∃ s, A e.val ≤ s ∧ s ≤ B e.val ∧ MiddleBlockStep q s := by
    let i := A e.val
    let j := B e.val
    have hsec := ((recoveredPatternSector_iff_trace ..).mp (Finset.mem_filter.mp live).2.1 e.val).2
    change ¬PairBacktracks p i j at hsec
    apply nonfresh_supported_copy_has_S ts 1 q nonzero V i j j (next _) le_rfl
    · intro u r hu hu' hr hr' ne
      exact (ne ((last _ _ hu hu').trans (last _ _ hr hr').symm)).elim
    · intro r hr hr' b hh
      obtain rfl := last _ _ hr hr'
      exact ⟨rfl,(q.circle_injective _ _ _ hh).symm⟩
    · exact (pair_iff_interval q e.val).mp (Finset.mem_filter.mp e.property).2
    · apply Or.inl
      rintro ⟨I,hs,hc⟩
      exact hsec ⟨⟨I.square,I.circle,I.right,I.left,I.edge⟩,
        fun a => ref.1 (q.square.symm (Quotient.exact (hs a))),
        fun b => ref.2 (q.circle.symm (Quotient.exact (hc b)))⟩
  let pick (e : E) : {s : Fin 16 // MiddleBlockStep q s} := ⟨(step e).choose,(step e).choose_spec.2.2⟩
  have back (e : E) : copyOf (q:=4) (pick e).val = e.val :=
    inCopy _ _ (step e).choose_spec.1 (step e).choose_spec.2.1
  have inj : Function.Injective pick := fun e f eq => Subtype.ext ((back e).symm.trans
    ((congrArg (fun x : {s : Fin 16 // MiddleBlockStep q s} => copyOf (q:=4) x.val) eq).trans (back f)))
  have h := Fintype.card_le_of_injective pick inj
  rw [Fintype.card_coe,Fintype.card_subtype] at h
  have small : (E.card:ℤ) ≤ (middleStepCount q:ℤ) := by exact_mod_cast h
  exact small.trans (middleStepCount_le_twice_deficit ts 1 q nonzero)

/-- Every possible unmarked witness in the remaining selection has positive
deficit. At deficit one, at least six copies still need their collision. -/
theorem first_positive_unmarked_rank_one {ts : Trees} {p : Pat ts} (live : p ∈ firstLivePatterns ts)
    (noideal : ¬FirstAdmitsIdealWick p) (W : OverlapWickWitness p) :
    1 ≤ dimensionDeficit ts (firstUnmarkedWickQuotient W) ∧
    (dimensionDeficit ts (firstUnmarkedWickQuotient W)=1 → 6 ≤ (firstUnmarkedContactCopies W)ᶜ.card) := by
  let q := firstUnmarkedWickQuotient W
  have V : OverlapWickWitness q := MinimalMarkedWick.witness W (noMarks ts) (noMarks_realized ts p)
  have lo := dimensionDeficit_nonneg ts 1 q (overlapMoment_ne_zero_of_witness ts (by decide) q V)
  have ne : dimensionDeficit ts q ≠ 0 := fun eq => noideal ⟨W,eq⟩
  refine ⟨Int.add_one_le_iff.mpr (lt_of_le_of_ne lo ne.symm),?_⟩
  intro one
  have cnt := first_unmarked_contact_copies_le live W
  rw [one] at cnt
  rw [Finset.card_compl,Fintype.card_fin]
  omega

end EllipsoidFitting.Roadmap.ProfileEscape
