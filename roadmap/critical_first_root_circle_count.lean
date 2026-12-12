import roadmap.critical_first_root_partners
import roadmap.critical_first_circle_count

/-! # A constant number of row extensions of every minimum column relation

All exceptional square occurrences are among the sixteen original roots.
The relation on these roots and the partner-tree records of the rows
supported on exceptional columns determine the entire overlap.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin ProfileEscape
private abbrev Pos := Fin (2*4*(0+2))
private abbrev T {f : DerivationTree →₀ ℝ} (w : Pos → f.support) := Shapes (fun i => (w i).val)

/-- Every minimum pattern above one prescribed column relation has only a
constant number of possible row relations. The bound is uniform in the trees. -/
theorem first_minimum_patterns_constant_row_extensions :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (w : Pos → f.support) (F : Finset (TraceOverlapPattern (T w))),
      (∀ p ∈ F, p ∈ minimumNativePatterns (q:=4) (n:=0) (fun i => (w i).val)) →
      F.card ≤ K*(F.image TraceOverlapPattern.circle).card := by
  let D : ℕ := 16
  refine ⟨2^(D*D)*16^33,?_⟩
  intro g u F hF
  let ts := fun i => (u i).val
  let C := F.image TraceOverlapPattern.circle
  have one (r) (hr : r ∈ C) :
      (F.filter fun p => p.circle = r).card ≤ 2^(D*D)*16^33 := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
    let U := rootRowSupport ts Finset.univ
    have size : U.card = D := by simp [U,D,rootRowSupport_card]
    apply (first_patterns_le_localized_row_codes u _ p.circle U _).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul size.le size.le)))
    intro q hq
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hq
    exact ⟨hF q h₁,h₂,first_exceptional_square_occurrences_are_roots u q (hF q h₁)⟩
  calc F.card = ∑ r ∈ C, (F.filter fun p => p.circle = r).card :=
        Finset.card_eq_sum_card_fiberwise fun p h => Finset.mem_image_of_mem _ h
       _ ≤ ∑ _ ∈ C, 2^(D*D)*16^33 := Finset.sum_le_sum one
       _ = _ := by simp [C,Nat.mul_comm]

end EllipsoidFitting.Roadmap.ShortCollision
