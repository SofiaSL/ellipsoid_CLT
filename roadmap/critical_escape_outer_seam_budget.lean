import roadmap.critical_escape_anchor_cover

/-! # Outer tail joins in the upper deficit-two incidence classes

Each exceptional join of two successive tails contributes two distinct
endpoint incidences, one from each tail. The old inner-join bound therefore
improves by two powers for each of the two exceptional outer joins. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof OriginalEstimatesProof.ActualMixedCollision
  OriginalEstimatesProof.CorePhysical HorizontalPins

/-- Number of exceptional tail–tail joins in the native alternating four-copy trace. -/
noncomputable def outerSeamCount {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree} (p : TraceOverlapPattern (Shapes ts)) : ℕ :=
  let pinned (i : Fin 4) := 3 ≤ (nativeColGroups (alternatingFlip 2) (tailOuterJoin p (alternatingFlip 2) i)).card
  (if pinned 0 then 1 else 0) + (if pinned 2 then 1 else 0)

/-- Compared with pricing only joins between the head and its tail, each
exceptional tail–tail join saves one additional power in both tails. -/
theorem multiTailAnchorExponent_eq_inner_sub_outer {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) :
    multiTailAnchorExponent p (alternatingFlip 2) =
      (profileIncidencesWithHeads 3 (nativePinMembership (p:=p) (alternatingFlip 2)) -
        (Finset.univ.filter (TailJoinPinned p (alternatingFlip 2))).card) - 2*outerSeamCount p := by
  let flip := alternatingFlip 2
  let I := (Finset.univ.filter (TailJoinPinned p flip)).card
  have h01 : tailOuterJoin p flip 0 = tailOuterJoin p flip 1 :=
    tailOuterJoin_next (flip:=flip) p 0 (by decide) (by decide)
  have h23 : tailOuterJoin p flip 2 = tailOuterJoin p flip 3 :=
    tailOuterJoin_next (flip:=flip) p 2 (by decide) (by decide)
  have hsum : ∑i, tailEndpointCount p flip i = I + 2*outerSeamCount p := by
    simp only [tailEndpointCount,Finset.sum_add_distrib]
    dsimp only [I]
    rw [Finset.card_filter]
    congr 1
    rw [Fin.sum_univ_four]
    simp only [outerSeamCount,←h01,←h23,flip]
    omega
  unfold multiTailAnchorExponent
  rw [hsum,Nat.sub_add_eq]

/-- The endpoint price saves two incidence powers for every exceptional outer join. -/
theorem live_multiTailAnchorExponent_add_outer {d m n z : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2))) (hlive : collisionFourthTerm d m C X ≠ 0)
    (hz : dimensionDeficit X.trees X.pattern = z) :
    multiTailAnchorExponent X.pattern (alternatingFlip 2) + 2*outerSeamCount X.pattern ≤ 6*z+10 := by
  let p := X.pattern
  let flip := alternatingFlip 2
  let I := (Finset.univ.filter (TailJoinPinned p flip)).card
  let E := profileIncidencesWithHeads 3 (nativePinMembership (p:=p) flip)
  have hI : E ≤ 6*z+10+I := live_incidence_bound_with_tail_anchors C X hlive hz
  rw [multiTailAnchorExponent_eq_inner_sub_outer]
  change E - I - 2*outerSeamCount p + 2*outerSeamCount p ≤ 6*z+10
  have hb : outerSeamCount p ≤ 2 := by simp only [outerSeamCount]; split <;> split <;> decide
  omega

/-- At deficit two, counts twenty-one and twenty-two require both tail–tail joins
to be regular. Counts nineteen and twenty require at least one regular join. -/
theorem upper_minimum_outer_seams {d m n : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2))) (hlive : collisionFourthTerm d m C X ≠ 0)
    (hz : dimensionDeficit X.trees X.pattern = 2) :
    let e := multiTailAnchorExponent X.pattern (alternatingFlip 2)
    (20 < e → outerSeamCount X.pattern=0) ∧ (18 < e → outerSeamCount X.pattern ≤ 1) := by
  have h := live_multiTailAnchorExponent_add_outer (z:=2) C X hlive (by simpa using hz)
  dsimp only
  constructor <;> omega

end EllipsoidFitting.Roadmap.ProfileEscape
