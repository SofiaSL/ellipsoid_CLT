import roadmap.critical_first_root_partners
import roadmap.critical_first_four_pair_columns

/-! # Square locality for mixed reciprocal pairs

If a square class meets two copies, each occurrence has a Wick slot
whose mate reaches the other copy. An internal mate at the first chosen
slot forces an externally shared root, whose outer boundary slot exports.
Thus the four reciprocal groups contain every row equivalence completely.
-/

open scoped Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ProfileEscape
open private copy_eq_iff from roadmap.critical_first_copy_columns
open private mem_copies shared_of_three from roadmap.critical_first_root_partners
open private only_other from roadmap.critical_first_regular_ears

private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
private abbrev Row := SquareOccurrence (T w)
private abbrev Sl := FourierSlotOccurrence (T w)
variable (p : TraceOverlapPattern (T w)) (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) (W : OverlapWickWitness p)
include hp

/-- Every row occurrence spanning two copies has an actual slot matched
to the other copy, even when other slots of this row match internally. -/
theorem first_row_crossing_has_wick_mate (a b : Row w) (hab : p.square.r a b) (ne : copyOf b.1 ≠ copyOf a.1) :
    ∃ z : Sl w, slotSquare (ts w) z=a ∧ copyOf (W.mate z).1.1 = copyOf b.1 := by
  let x := Quotient.mk p.square a
  let e := copyOf (q:=4) a.1
  have hbx : Quotient.mk p.square b=x := (Quotient.sound hab).symm
  have reach (z : Sl w) (hz : slotSquare (ts w) z=a) (out : copyOf (W.mate z).1.1 ≠ e) :
      copyOf (W.mate z).1.1=copyOf b.1 :=
    only_other ((first_minimum_copy_budget w p hp).1 x) (mem_copies w p a rfl)
      (mem_copies w p (slotSquare (ts w) (W.mate z)) ((W.mate_square_class z).trans (congrArg _ hz)))
      (mem_copies w p b hbx) out ne
  obtain ⟨c,hc⟩ := Cactus.encode_square_not_isolated (ts w a.1) a.2
  let z : Sl w := ⟨⟨a.1,a.2,c⟩,⟨0,Nat.pos_of_ne_zero hc⟩⟩
  by_cases stays : copyOf (W.mate z).1.1=e
  · have hy : x ∈ firstExternalSharedClasses p.square e :=
      shared_of_three w p (a:=a) (b:=slotSquare (ts w) (W.mate z)) (c:=b) rfl (W.mate_square_class z) hbx
        stays (W.mate_block_ne z) ne
    have root := first_external_class_all_roots w p hp e x hy a rfl
    obtain ⟨_,exitA,exitB⟩ := first_external_row_boundary_mates w p hp e ⟨x,hy⟩ W
    have boundary (k : Pos) (h : k=a.1) (u : Sl w) (hu : slotSquare (ts w) u=⟨k,encodedRootRow (ts w) k⟩)
        (out : copyOf (W.mate u).1.1 ≠ e) : ∃ z : Sl w, slotSquare (ts w) z=a ∧ copyOf (W.mate z).1.1=copyOf b.1 := by
      subst k
      have hrow : slotSquare (ts w) u=a := hu.trans (congrArg (Sigma.mk a.1) root.symm)
      exact ⟨u,hrow,reach u hrow out⟩
    rcases (copy_eq_iff a.1 e).mp rfl with hi|hi
    · exact boundary _ hi.symm (criticalLeftBoundarySlot (ts w) (copyFirstTree e)) rfl exitA
    · exact boundary _ hi.symm (criticalRightBoundarySlot (ts w) (copySecondTree e)) rfl exitB
  · exact ⟨z,rfl,reach z rfl stays⟩

/-- The global square equivalence stays inside the four groups of any
layout confining all external mates to the partner. -/
theorem first_mixed_four_pair_rows_local (layout : FirstFourPairLayout) (W : OverlapWickWitness p)
    (paired : ∀ a : Sl w, copyOf (W.mate a).1.1 ≠ copyOf a.1.1 →
      copyOf (W.mate a).1.1 = firstOtherPairedCopy layout (copyOf a.1.1))
    (a b : Row w) (hab : p.square.r a b) :
    firstFourPairGroup layout a.1 = firstFourPairGroup layout b.1 := by
  by_cases he : copyOf b.1=copyOf a.1
  · exact congrArg (fun e => (layout.symm e).1) he.symm
  obtain ⟨z,hz,copy⟩ := first_row_crossing_has_wick_mate w p hp W a b hab he
  have block := congrArg Sigma.fst hz
  change z.1.1=a.1 at block
  have ext : copyOf (W.mate z).1.1 ≠ copyOf z.1.1 := by rw [copy,block]; exact he
  have dest := paired z ext
  rw [copy,block] at dest
  simp only [firstFourPairGroup,dest,firstOtherPairedCopy,Equiv.symm_apply_apply]

end EllipsoidFitting.Roadmap.ShortCollision

