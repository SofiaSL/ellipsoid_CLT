import roadmap.critical_escape_join_table

/-! # The shared left column of two consecutive oriented heads -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical HorizontalPins
  _root_.EllipsoidFitting.Graph.HorizontalJoin HorizontalChainMoments
open private orientedCircleEquiv_block orientedCircleEquiv_val sigma_fin_eq from graph.recovered
open private successor_last_copy from roadmap.critical_escape_boundary_incidence

variable {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree} {C flip : Fin 4 → Bool}
variable {p : TraceOverlapPattern (Shapes ts)}

private theorem source_left_chronological (h : recoveredPatternSector ts C flip p) (i : Fin 4) :
    horizontalSourceCircleClasses h i (horizontalSourceShape ts flip i).toShape.left =
      if flip i then Quotient.mk p.circle ⟨finProdFinEquiv (i,Fin.last (n+1)),(Shapes ts _).right⟩
      else Quotient.mk p.circle ⟨finProdFinEquiv (i,(0 : Fin (n+2))),(Shapes ts _).left⟩ := by
  let a : HorizontalCopyCircle ts flip i := ⟨0,(horizontalSourceShape ts flip i).toShape.left⟩
  have hb : (horizontalCopyCircleEquiv ts flip ⟨i,a⟩).1 = finProdFinEquiv (i,if flip i then Fin.last (n+1) else 0) := by
    change finProdFinEquiv (i,((orientedCircleEquiv _ (flip i)) a).1) = _
    rw [orientedCircleEquiv_block]
    cases hi : flip i <;> simp [a]
  have hv : (horizontalCopyCircleEquiv ts flip ⟨i,a⟩).2.val = if flip i then 1 else 0 := by
    change ((recoveredFactorIso ts flip i _).circle ((orientedCircleEquiv _ (flip i)) a).2).val = _
    rw [recoveredFactorIso_circle_val,orientedCircleEquiv_val]
    cases hi : flip i <;> rfl
  cases hi : flip i <;> simp only [hi,Bool.false_eq_true,ite_false,ite_true] at hb hv ⊢ <;>
    exact congrArg (Quotient.mk p.circle) (sigma_fin_eq hb hv)

theorem source_left_next (h : recoveredPatternSector ts C flip p) (i : Fin 4)
    (hi : flip i = true) (hj : flip (nextIndex i) = false) :
    horizontalSourceCircleClasses h i (horizontalSourceShape ts flip i).toShape.left =
      horizontalSourceCircleClasses h (nextIndex i) (horizontalSourceShape ts flip (nextIndex i)).toShape.left := by
  rw [source_left_chronological,source_left_chronological,hi,hj]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  let k := finProdFinEquiv (i,Fin.last (n+1))
  exact (Quotient.sound (p.trace_boundary k)).trans
    (congrArg (Quotient.mk p.circle) (sigma_fin_eq (successor_last_copy n i) rfl))

/-- Each head's oriented left column is the left column of the other head
at that head–head trace join. -/
theorem source_left_companion (h : recoveredPatternSector ts C (alternatingFlip 2) p) (i : Fin 4) :
    ∃ j, i ≠ j ∧
      horizontalSourceCircleClasses h i (horizontalSourceShape ts (alternatingFlip 2) i).toShape.left =
      horizontalSourceCircleClasses h j (horizontalSourceShape ts (alternatingFlip 2) j).toShape.left := by
  have h12 := source_left_next h 1 (by decide) (by decide)
  have h30 := source_left_next h 3 (by decide) (by decide)
  fin_cases i
  · exact ⟨3,by decide,h30.symm⟩
  · exact ⟨2,by decide,h12⟩
  · exact ⟨1,by decide,h12.symm⟩
  · exact ⟨0,by decide,h30⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof
