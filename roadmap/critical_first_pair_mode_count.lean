import roadmap.critical_first_local_pair_mass
import roadmap.critical_first_sparse_pair_count

/-! # Separating the three local types in a four-tree restriction count

For each quartet, a local restriction comes from a reciprocal pair of
row-disjoint, dense, or sparse copies. Its count is bounded by the sum
of the three capacities, even when exterior copies have different types. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin ProfileEscape
open private inside from roadmap.critical_first_pair_gluing
open private pair_side from roadmap.critical_first_four_pair_count
private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
private abbrev Pat := TraceOverlapPattern (T w)

/-- A specified type for a reciprocal quartet. None designates disjoint
rows, true designates dense copies, and false designates sparse copies. -/
def FirstPairMode (p : Pat w) (e v : Fin 8) (b : Option Bool) :=
  ∃ W : OverlapWickWitness p, FirstExternalMatesTo w p W e v ∧ FirstExternalMatesTo w p W v e ∧
    match b with
    | none => firstCopyRowPairs p e = ∅ ∧ firstCopyRowPairs p v = ∅
    | some b => FirstSharedInteriorMode w p W e b ∧ FirstSharedInteriorMode w p W v b

private theorem modes (l : FirstFourPairLayout) (j : Fin 4) (p : Pat w)
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) (W : OverlapWickWitness p)
    (h : ∀ a : FourierSlotOccurrence (T w), copyOf (W.mate a).1.1 ≠ copyOf a.1.1 →
      copyOf (W.mate a).1.1 = firstOtherPairedCopy l (copyOf a.1.1)) :
    ∃ b, FirstPairMode w p (l (j,false)) (l (j,true)) b := by
  have sends (b : Bool) : FirstExternalMatesTo w p W (l (j,b)) (l (j,!b)) := by
    intro a he ne
    simpa [firstOtherPairedCopy,he] using h a (he ▸ ne)
  have fw := sends false
  have bw := sends true
  rcases first_external_partners_same_type w p W hp fw bw with disj | ⟨k,mode⟩
  · exact ⟨none,W,fw,bw,disj⟩
  · exact ⟨some k,W,fw,bw,mode⟩

/-- Convert separate uniform reconstruction counts for the three types
to a bound on the actual number of restrictions of an arbitrary selection. -/
theorem first_pair_restrictions_le_modes (F : Finset (Pat w))
    (mins : F ⊆ minimumNativePatterns (q:=4) (n:=0) _) (l : FirstFourPairLayout) (j : Fin 4)
    (N : Option Bool → ℕ)
    (bound : ∀ (b : Option Bool) (A : Type) [Fintype A] (pat : A → Pat w),
      (∀ a, pat a ∈ F) → (∀ a, FirstPairMode w (pat a) (l (j,false)) (l (j,true)) b) →
      (∀ a c, firstPatternRestriction (pat a) (inside (l (j,false)) (l (j,true))) =
        firstPatternRestriction (pat c) (inside (l (j,false)) (l (j,true))) → a=c) → Fintype.card A ≤ N b) :
    (firstMixedPairRestrictions w F l j).card ≤ N none + N (some true) + N (some false) := by
  let R := firstMixedPairRestrictions w F l j
  let res := fun p : Pat w => firstPatternRestriction p (fun i => firstFourPairGroup l i = j)
  have rep (a : R) : ∃ p ∈ firstMixedPairPatterns w F l, res p = a.val := Finset.mem_image.mp a.property
  choose pat ok eqn using rep
  have mem (a : R) := (Finset.mem_filter.mp (ok a)).1
  have localMode (a : R) : ∃ b, FirstPairMode w (pat a) (l (j,false)) (l (j,true)) b := by
    obtain ⟨_,W,h⟩ := Finset.mem_filter.mp (ok a)
    exact modes w l j _ (mins (mem a)) W h
  choose mode spec using localMode
  let B (b : Option Bool) := {a : R // mode a=b}
  have hb (b : Option Bool) : Fintype.card (B b) ≤ N b := by
    apply bound b _ (fun a : B b => pat a.val) (fun a => mem a.val) (fun a => (congrArg (fun k => FirstPairMode w (pat a.val) (l (j,false)) (l (j,true)) k) a.property).mp (spec a.val))
    intro a c h
    have sides : (fun i => firstFourPairGroup l i = j) = inside (l (j,false)) (l (j,true)) := pair_side l j false
    rw [←sides] at h
    exact Subtype.ext (Subtype.ext ((eqn a.val).symm.trans (h.trans (eqn c.val))))
  have total : Fintype.card R = ∑ b, Fintype.card (B b) := by
    rw [←Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv mode).symm
  change R.card ≤ _
  rw [←Fintype.card_coe,total]
  apply (Finset.sum_le_sum (fun b _ => hb b)).trans_eq
  rw [Fintype.sum_option,Fintype.sum_bool]
  omega

end EllipsoidFitting.Roadmap.ShortCollision
