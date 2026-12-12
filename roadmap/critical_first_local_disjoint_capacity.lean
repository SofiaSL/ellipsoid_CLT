import roadmap.critical_first_four_pair_count

/-! # Capacity of a disjoint reciprocal pair inside a mixed minimum

The two copies determine their original mask and shape codes using only
the row disjointness of these two copies. The other six may have internal
mates. Taking both directions gives the same two-copy capacity as in the
fully row-disjoint sector.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ProfileEscape
open private copy_eq_iff from roadmap.critical_first_copy_columns
open private inside from roadmap.critical_first_pair_gluing
open private compatible_codes_eq from roadmap.critical_first_ear_contraction

private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
private abbrev Pat := TraceOverlapPattern (T w)
private abbrev Sl := FourierSlotOccurrence (T w)

theorem first_disjoint_rows_of_empty_pairs (p : Pat w) (e : Fin 8) (none : firstCopyRowPairs p e=∅) :
    FirstCopyDisjointRows p e := by
  rintro ⟨i,r⟩ ⟨j,s⟩ hab hi hj
  have bad {r s} (h : p.square.r ⟨copyFirstTree e,r⟩ ⟨copySecondTree e,s⟩) : False := by
    have mem : (r,s) ∈ firstCopyRowPairs p e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    exact Finset.notMem_empty _ (none ▸ mem)
  rcases (copy_eq_iff i e).mp hi with rfl|rfl <;> rcases (copy_eq_iff j e).mp hj with rfl|rfl
  · rfl
  · exact (bad hab).elim
  · exact (bad (p.square.symm hab)).elim
  · rfl

private theorem directed {A : Type} [Fintype A] (pat : A → Pat w) (e v : Fin 8)
    (props : ∀ a, FirstLocallyReciprocalCopies w (pat a) e v)
    (inj : ∀ a b, firstPatternRestriction (pat a) (inside e v)=firstPatternRestriction (pat b) (inside e v) → a=b) :
    Fintype.card A ≤ 4*firstDirectedCopyCapacity (firstSourceTrees w e) (firstSourceTrees w v) := by
  apply (first_local_reciprocal_restrictions_card w pat e v props inj).trans_eq
  rw [compatible_codes_eq]
  let C := (firstCopyCompatibleCodes (firstSourceTrees w e) (firstSourceTrees w v)).card
  let α := firstTreeAutCount (w (copyFirstTree v)).val
  let β := firstTreeAutCount (w (copySecondTree v)).val
  change C*(4*α*β)=4*(C*(α*β))
  ring

/-- The restriction count for a reciprocal disjoint pair depends only on
the four participating trees, uniformly over all exterior copies. -/
theorem first_disjoint_matched_restrictions_card {A : Type} [Fintype A] (pat : A → Pat w) (e v : Fin 8) (ne : v≠e)
    (mins : ∀ a, pat a ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (matched : ∀ a, ∃ W : OverlapWickWitness (pat a),
      (∀ s : Sl w, copyOf s.1.1=e → copyOf (W.mate s).1.1≠e → copyOf (W.mate s).1.1=v) ∧
      (∀ s : Sl w, copyOf s.1.1=v → copyOf (W.mate s).1.1≠v → copyOf (W.mate s).1.1=e) ∧
      firstCopyRowPairs (pat a) e=∅ ∧ firstCopyRowPairs (pat a) v=∅)
    (inj : ∀ a b, firstPatternRestriction (pat a) (inside e v)=firstPatternRestriction (pat b) (inside e v) → a=b) :
    Fintype.card A ≤ 4*firstReciprocalCapacity (firstSourceTrees w e) (firstSourceTrees w v) := by
  have prop (a) : FirstLocallyReciprocalCopies w (pat a) e v := by
    obtain ⟨W,fw,bw,de,dv⟩ := matched a
    have no (u) (nr : firstCopyRowPairs (pat a) u=∅) (s : Sl w) (hs : copyOf s.1.1=u) :
        copyOf (W.mate s).1.1≠u := fun he => W.mate_block_ne s
      (first_disjoint_rows_of_empty_pairs w _ u nr _ _ (Quotient.exact (W.mate_square_class s)) he hs)
    exact ⟨mins a,first_disjoint_rows_of_empty_pairs w _ e de,first_disjoint_rows_of_empty_pairs w _ v dv,ne,
      W,fun s hs => fw s hs (no e de s hs),fun s hs => bw s hs (no v dv s hs)⟩
  have reverse (a) : FirstLocallyReciprocalCopies w (pat a) v e := by
    obtain ⟨min,de,dv,_,W,fw,bw⟩ := prop a
    exact ⟨min,dv,de,Ne.symm ne,W,bw,fw⟩
  have swap : inside v e = inside e v := funext fun _ => propext or_comm
  have fwd := directed w pat e v prop inj
  have back := directed w pat v e reverse (fun a b h => inj a b (swap ▸ h))
  unfold firstReciprocalCapacity
  rcases le_total (firstDirectedCopyCapacity (firstSourceTrees w e) (firstSourceTrees w v))
    (firstDirectedCopyCapacity (firstSourceTrees w v) (firstSourceTrees w e)) with h|h
  · rw [min_eq_left h]; exact fwd
  · rw [min_eq_right h]; exact back

end EllipsoidFitting.Roadmap.ShortCollision

