import graph.multi.walk.marked_gap_long_cap_base_room
import graph.vertical.root.pair.terminal.enumeration_resources
import graph.vertical.root.pair.geometry.join_slack

/-! Actual residual terminal deficit layers. The original quotient
palettes provide the genuine source witness; all continuation costs and
row/length resources refer to this SAME terminal. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport OriginalEstimatesProof RootPairTrace
open MultiWalkSource.RawCleanUnitState
variable {q n : ℕ}
variable (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
  (T : MarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n)

noncomputable def residualTerminalExcess : ℕ :=
  (classDeficitAt σ κ T.val.length nextIndex T.val.raw-(q : ℤ)).toNat

/-- The canonical ORIGINAL source labels are an actual witness; no
prescribed finite numerical palette or modified collision network is used. -/
theorem residualTerminal_dimension_gap (hσ : ∀b,ProperHorizontalShape (σ b))
    (hs : ResidualAdmissibleState σ κ nextIndex T.val) (hq : 0< q) :
    (q : ℤ) ≤ classDeficitAt σ κ T.val.length nextIndex T.val.raw := by
  let Q:=originalProfileRaw σ κ T.val.length hσ T.val.raw
  let Y:=originalProfileNumeric σ κ T.val.length hσ T.val.raw hs.1
  have hd:=sameRaw_stem_dimension_gap σ (sourceProfile T.val.length) hσ κ
    (gramProfile T.val.length) Q hq ⟨Y⟩
  rw [←classDeficitAt_eq_originalProfileRaw σ κ T.val.length hσ T.val.raw nextIndex] at hd
  exact hd

theorem residualTerminal_deficit_eq (hσ : ∀b,ProperHorizontalShape (σ b))
    (hs : ResidualAdmissibleState σ κ nextIndex T.val) (hq : 0< q) :
    classDeficitAt σ κ T.val.length nextIndex T.val.raw=
      (q : ℤ)+(residualTerminalExcess σ κ T : ℤ) := by
  have hd:=residualTerminal_dimension_gap σ κ T hσ hs hq
  have he:=Int.toNat_of_nonneg (show 0 ≤ classDeficitAt σ κ T.val.length nextIndex T.val.raw-
    (q : ℤ) by omega)
  change ((classDeficitAt σ κ T.val.length nextIndex T.val.raw-(q : ℤ)).toNat : ℤ)=_ at he
  unfold residualTerminalExcess
  omega

theorem residualTerminal_joint_continuation_le (hσ : ∀b,ProperHorizontalShape (σ b))
    (hs : ResidualAdmissibleState σ κ nextIndex T.val) (hq : 0< q) :
    2*(quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
      T.val.length T.val.raw) : ℤ)+
      (quotientContinuationCost (circleSetoidAt σ κ T.val.length nextIndex T.val.raw) : ℤ) ≤
      22*(residualTerminalExcess σ κ T : ℤ)+2*(q : ℤ)-2 := by
  have hc:=originalState_joint_continuation_le_excess σ κ hσ T.val hs.1 hs.2 hq
  rw [←classDeficitAt_eq_originalProfileRaw σ κ T.val.length hσ T.val.raw nextIndex] at hc
  rw [residualTerminal_deficit_eq σ κ T hσ hs hq] at hc
  omega

theorem residualTerminal_row_continuation_le (hσ : ∀b,ProperHorizontalShape (σ b))
    (hs : ResidualAdmissibleState σ κ nextIndex T.val) (hq : 0< q) :
    quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
      T.val.length T.val.raw) ≤ 11*residualTerminalExcess σ κ T+q-1 := by
  have hc:=residualTerminal_joint_continuation_le σ κ T hσ hs hq
  omega

theorem residualTerminal_twice_runs_le : 2*n ≤ ∑j,T.val.length j := by
  have hn:=cleanRunLabels_count (retainedDegree σ κ) (retainedAttachment σ)
    T.val.length T.val.raw T.val.labels
  have hc:=twice_cleanRunCount_le_original_length (retainedDegree σ κ) (retainedAttachment σ)
    T.val.length T.val.raw
  omega

theorem residualTerminal_length_le (hσ : ∀b,ProperHorizontalShape (σ b))
    (hs : ResidualAdmissibleState σ κ nextIndex T.val) (hq : 0< q) :
    (∑j,T.val.length j) ≤ 8*(∑b : Fin (2*q),(σ b).squares)+64*q+
      172*residualTerminalExcess σ κ T := by
  let A : TerminalEnumeration.TerminalLayer σ κ (residualTerminalExcess σ κ T) n:=
    ⟨T.val,T.property,hs,by rw [residualTerminal_deficit_eq σ κ T hσ hs hq]⟩
  have hb:=TerminalEnumeration.terminalLayer_length_le σ κ hσ
    (residualTerminalExcess σ κ T) hq A
  change (∑j,T.val.length j) ≤ TerminalEnumeration.lengthBudget σ (residualTerminalExcess σ κ T) at hb
  simpa only [TerminalEnumeration.lengthBudget,show 32*(2*q)=64*q by omega] using hb

/-- The actual bounded terminal itself supplies a finite deficit range.
No feasibility bound for an empty terminal/hit fiber is used here. -/
theorem residualTerminal_excess_le_of_bounded (M : ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (hs : ResidualAdmissibleState σ κ nextIndex T.val) (hq : 0< q)
    (hM : ∀j,T.val.length j ≤ M) :
    residualTerminalExcess σ κ T ≤ 2*((∑b : Fin (2*q),(σ b).squares)+6*q+4*q*M)+1 := by
  have hb : (∑j : Fin (2*q)⊕Fin (2*q),T.val.length j) ≤ 4*q*M := by
    calc
      _ ≤ ∑_j : Fin (2*q)⊕Fin (2*q),M:=Finset.sum_le_sum (fun j _=>hM j)
      _=_:=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_id]
        ring
  have he : edgeCountAt σ T.val.length ≤ (∑b : Fin (2*q),(σ b).squares)+6*q+4*q*M := by
    unfold edgeCountAt
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    omega
  have hd : classDeficitAt σ κ T.val.length nextIndex T.val.raw ≤
      2*(edgeCountAt σ T.val.length : ℤ)+1 := by
    unfold classDeficitAt
    omega
  have hz:=residualTerminal_deficit_eq σ κ T hσ hs hq
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
