import roadmap.critical_escape_sparse_minimum
import roadmap.critical_escape_connected_pin

/-! # Exceptional incidences forced by the trace joins

Within each of the four oriented copies the head and tail share a trace
boundary. Each of those groups also meets another copy at its exterior
boundary. These two neighbors are distinct. Connectedness of the group then
forces it to contain an exceptional row or column. In particular the four
single-tree heads each contribute at least one incidence to the deduction
from the cubic cost moment. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical HorizontalPins
open private group_at from graph.polynomial.horizontal.chain_factorials

private theorem successor_last_copy (n : ℕ) (i : Fin 4) :
    nextIndex (finProdFinEquiv (i,Fin.last (n+1))) =
      finProdFinEquiv (nextIndex i,(0 : Fin (n+2))) := by
  apply Fin.ext
  change (n+1+(n+2)*i.val+1)%(4*(n+2)) = 0+(n+2)*((i.val+1)%4)
  rw [show n+1+(n+2)*i.val+1 = (i.val+1)*(n+2) by ring, Nat.mul_mod_mul_right,zero_add,Nat.mul_comm]

private abbrev traceJoin {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (a : Fin (4*(n+2))) : Quotient p.circle :=
  Quotient.mk p.circle ⟨a,(Shapes ts a).right⟩

private theorem traceJoin_neighbors {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (flip : Fin 4 → Bool) (a : Fin (4*(n+2))) :
    horizontalChainGroup flip a ∈ nativeColGroups flip (traceJoin p a) ∧
    horizontalChainGroup flip (nextIndex a) ∈ nativeColGroups flip (traceJoin p a) :=
  ⟨(mem_vertexGroups ..).mpr ⟨⟨a,(Shapes ts a).right⟩,rfl,rfl⟩,
   (mem_vertexGroups ..).mpr ⟨⟨nextIndex a,(Shapes ts (nextIndex a)).left⟩,
     (Quotient.sound (p.trace_boundary a)).symm,rfl⟩⟩

private theorem inner_traceJoin {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (flip : Fin 4 → Bool) (i : Fin 4) :
    ∃ x : Quotient p.circle, (i,false) ∈ nativeColGroups flip x ∧ (i,true) ∈ nativeColGroups flip x := by
  cases hi : flip i with
  | false =>
    let j : Fin (n+2) := 0
    have h := traceJoin_neighbors p flip (finProdFinEquiv (i,j))
    rw [successor_in_copy i j (by dsimp [j]; omega),group_at,group_at] at h
    exact ⟨_,by simpa [hi,j] using h.2,by simpa [hi,j] using h.1⟩
  | true =>
    let j : Fin (n+2) := ⟨n,by omega⟩
    have h := traceJoin_neighbors p flip (finProdFinEquiv (i,j))
    rw [successor_in_copy i j (by dsimp [j]; omega),group_at,group_at] at h
    exact ⟨_,by simpa [hi,j] using h.1,by simpa [hi,j] using h.2⟩

private theorem outer_traceJoin {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (flip : Fin 4 → Bool) (i : Fin 4) :
    ∃ y : Quotient p.circle, (i,flip i) ∈ nativeColGroups flip y ∧
      (nextIndex i,!flip (nextIndex i)) ∈ nativeColGroups flip y := by
  have h := traceJoin_neighbors p flip (finProdFinEquiv (i,Fin.last (n+1)))
  rw [successor_last_copy,group_at,group_at] at h
  refine ⟨traceJoin p (finProdFinEquiv (i,Fin.last (n+1))),?_,?_⟩
  · cases hi : flip i <;> simpa [hi] using h.1
  · cases hi : flip (nextIndex i) <;> simpa [hi] using h.2

/-- One boundary of a group touches the other group of its copy. Its other
boundary touches a group in a different copy of the trace. -/
theorem native_group_boundary_neighbors {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (flip : Fin 4 → Bool) (u : Fin 4 × Bool) :
    ∃ x y : ChainGroupVertex (p:=p) flip u, ∃ v w : Fin 4 × Bool,
      v ∈ chainVertexGroups flip x.val ∧ w ∈ chainVertexGroups flip y.val ∧
      u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  rcases u with ⟨i,b⟩
  obtain ⟨x,h0,h1⟩ := inner_traceJoin p flip i
  have own : (i,b) ∈ nativeColGroups flip x := by cases b <;> assumption
  have other : (i,!b) ∈ nativeColGroups flip x := by cases b <;> assumption
  have diff : (i,b) ≠ (i,!b) := by cases b <;> simp
  have step (j : Fin 4) : j ≠ nextIndex j := by fin_cases j <;> decide
  by_cases hb : b = flip i
  · obtain ⟨y,hy,hw⟩ := outer_traceJoin p flip i
    exact ⟨⟨.inr x,own⟩,⟨.inr y,hb ▸ hy⟩,(i,!b),_,other,hw,diff,
      fun he => step i (congrArg Prod.fst he),fun he => step i (congrArg Prod.fst he)⟩
  · let j : Fin 4 := i-1
    have hj : nextIndex j = i := by fin_cases i <;> decide
    obtain ⟨y,hw,hy⟩ := outer_traceJoin p flip j
    rw [hj] at hy
    have he : b = !flip i := by cases b <;> cases h : flip i <;> simp_all
    have hji : i ≠ j := fun h => step j (hj.trans h).symm
    exact ⟨⟨.inr x,own⟩,⟨.inr y,he ▸ hy⟩,(i,!b),_,other,hw,diff,
      fun h => hji (congrArg Prod.fst h),fun h => hji (congrArg Prod.fst h)⟩

/-- Every source and every tail in a surviving sector contains a pin. -/
theorem native_group_has_pin {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {flip C : Fin 4 → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p) (u : Fin 4 × Bool) :
    1 ≤ rowCount (nativePinMembership (p:=p) flip) u + colCount (nativePinMembership (p:=p) flip) u := by
  obtain ⟨x,y,v,w,hv,hw,huv,huw,hvw⟩ := native_group_boundary_neighbors p flip u
  exact chainGroup_has_pin_of_neighbors h W u x y v w hv hw huv huw hvw

end EllipsoidFitting.Graph.OriginalEstimatesProof

namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof OriginalEstimatesProof.ActualMixedCollision
  OriginalEstimatesProof.CorePhysical HorizontalPins

/-- Each of the four heads saves at least one pin power of every nonzero
native Wick term upon applying the three available cost moments. -/
theorem live_head_incidence_saving {d m n : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2))) (hlive : collisionFourthTerm d m C X ≠ 0) :
    4 + profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) ≤
      profileIncidences (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) := by
  let M := nativePinMembership (p:=X.pattern) (alternatingFlip 2)
  have hsect : recoveredPatternSector X.trees C (alternatingFlip 2) X.pattern := by
    by_contra h
    exact hlive (by simp [collisionFourthTerm,h])
  have hpoint (u : ProfileGroup) :
      (if u.2 then 1 else 0) + groupIncidencePower 3 u (rowCount M u + colCount M u) ≤
        rowCount M u + colCount M u := by
    have hp := native_group_has_pin hsect X.witness u
    change 1 ≤ rowCount M u + colCount M u at hp
    rcases u with ⟨i,b⟩
    cases b <;> simp [groupIncidencePower] at *; omega
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun u _ => hpoint u
  rw [Finset.sum_add_distrib] at hsum
  have hfour : ∑u : ProfileGroup, (if u.2 then 1 else 0 : ℕ) = 4 := by decide
  rw [hfour] at hsum
  exact hsum

/-- At every deficit, the four compulsory head pins reduce the uniform
incidence bound by four. -/
theorem live_effective_incidences_le {d m n z : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2))) (hlive : collisionFourthTerm d m C X ≠ 0)
    (hz : dimensionDeficit X.trees X.pattern = z) :
    profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) ≤ 6*z+14 := by
  have hsect : recoveredPatternSector X.trees C (alternatingFlip 2) X.pattern := by
    by_contra h
    exact hlive (by simp [collisionFourthTerm,h])
  have hsum := (native_inventory_bounds hsect X.witness z hz).2.1
  let M := nativePinMembership (p:=X.pattern) (alternatingFlip 2)
  change 2*(∑u,rowCount M u)+(∑u,colCount M u) ≤ 6*z+18 at hsum
  have h := live_head_incidence_saving C X hlive
  change 4+profileIncidencesWithHeads 3 M ≤ profileIncidences M at h
  rw [profileIncidences,Finset.sum_add_distrib] at h
  change profileIncidencesWithHeads 3 M ≤ _
  omega

end EllipsoidFitting.Roadmap.ProfileEscape
