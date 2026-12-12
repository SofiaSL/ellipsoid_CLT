import graph.vertical.root.pair.terminal.hit_mass_bound
import graph.vertical.root.pair.rank_metadata_dimension_room
import graph.terminal.raw_geometric_source_budget

/-! The literal whole raw-root-pair Gaussian mass is bounded by its true
finite deficit layers. Every terminal and hit profile is included; the
complete signed gap response precedes all absolute values. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource CompressedLiftGram HorizontalSpaceSupport OriginalEstimatesProof
open MultiWalkSource.RawCleanUnitState
variable {q n M : ℕ}
noncomputable local instance deficitMassTerminalFintype
    (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3) (n M : ℕ) :
    Fintype (BoundedMarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n M):=
  Fintype.ofFinite _

noncomputable def terminalExcessGeometricEnvelope (S q e d : ℕ) : ℝ :=
  8*coupledRawPrimitiveGeometricRadius^(2*q)*(7/2 : ℝ)^(4*S+32*q+86*e)*
    8^(11*e+q)*(d : ℝ)^((1 : ℤ)-(q : ℤ)-(e : ℤ))

theorem terminalExcessGeometricEnvelope_nonneg (S q e d : ℕ) :
    0 ≤ terminalExcessGeometricEnvelope S q e d := by
  unfold terminalExcessGeometricEnvelope coupledRawPrimitiveGeometricRadius
  apply mul_nonneg (by positivity) (zpow_nonneg (Nat.cast_nonneg d) _)

/-- The actual same-terminal deficit and continuation bounds pay its
entire run and row factors, with no cutoff in the source exponent. -/
theorem four_terminalHitRankPrefactor_le_excess_envelope
    (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (T : MarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0 < q)
    (hs : ResidualAdmissibleState σ κ nextIndex T.val) (d : ℕ) :
    4*terminalHitRankPrefactor σ κ nextIndex T d ≤
      terminalExcessGeometricEnvelope (∑b,(σ b).squares) q
        (residualTerminalExcess σ κ T) d := by
  have hn : n ≤ 4*(∑b,(σ b).squares)+32*q+86*residualTerminalExcess σ κ T := by
    have ha:=residualTerminal_twice_runs_le σ κ T
    have hb:=residualTerminal_length_le σ κ T hσ hs hq
    omega
  have hk : quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
      T.val.length T.val.raw) ≤ 11*residualTerminalExcess σ κ T+q :=
    (residualTerminal_row_continuation_le σ κ T hσ hs hq).trans (Nat.sub_le _ _)
  have hd:=residualTerminal_deficit_eq σ κ T hσ hs hq
  have hp : (d : ℝ)^(1-classDeficitAt σ κ T.val.length nextIndex T.val.raw)=
      (d : ℝ)^((1 : ℤ)-(q : ℤ)-(residualTerminalExcess σ κ T : ℤ)) := by
    rw [hd]
    congr 1
    omega
  unfold terminalHitRankPrefactor terminalExcessGeometricEnvelope
  rw [hp]
  calc
    _=8*coupledRawPrimitiveGeometricRadius^(2*q)*(7/2 : ℝ)^n*
      8^quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
        T.val.length T.val.raw)*
          (d : ℝ)^((1 : ℤ)-(q : ℤ)-(residualTerminalExcess σ κ T : ℤ)) := by ring
    _ ≤ _ := by
      gcongr <;> norm_num [coupledRawPrimitiveGeometricRadius]

/-- A fixed run slice, containing every actual bounded terminal, is
paid by exact residual/excess layer counts with the original denominator. -/
theorem sum_abs_terminalGaussianHitMass_le_excess_layers
    (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0 < q) (Dv : ℕ)
    (hDv : ∀b,(σ b).toShape.vertexCount ≤ Dv)
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hroom : 4*(2*q)*M ≤ d)
    (hsmall : 9800*(rankMetadataPool (2*q) n M Dv : ℝ)^3/(d : ℝ) ≤ 1/2) :
    (∑T : BoundedMarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n M,
      |terminalGaussianHitMass σ κ nextIndex T.val d m γ M|) ≤
    ∑e : Fin (2*((∑b,(σ b).squares)+6*q+4*q*M)+2),
      terminalExcessGeometricEnvelope (∑b,(σ b).squares) q e.val d*
        normalizedBoundedResidualTerminalCount σ κ M e.val n := by
  let E:=2*((∑b,(σ b).squares)+6*q+4*q*M)+1
  let B:=BoundedMarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n M
  let C:=fun e : ℕ=>terminalExcessGeometricEnvelope (∑b,(σ b).squares) q e d
  let den : ℝ:=((2^n*n.factorial : ℕ) : ℝ)
  let pred:=fun (e : ℕ) (T : B)=>ResidualAdmissibleState σ κ nextIndex T.val.val ∧
    residualTerminalExcess σ κ T.val=e
  have hden : 0 ≤ den:=by dsimp only [den];positivity
  have hpoint (T : B) : |terminalGaussianHitMass σ κ nextIndex T.val d m γ M| ≤
      ∑e : Fin (E+1),if pred e.val T then C e.val/den else 0 := by
    by_cases hs : ResidualAdmissibleState σ κ nextIndex T.val.val
    · have he:=residualTerminal_excess_le_of_bounded σ κ T.val M hσ hs hq T.property
      let e : Fin (E+1):=⟨residualTerminalExcess σ κ T.val,by dsimp only [E];omega⟩
      have hc:=terminalGaussianHitMass_abs_le_four_prefactor σ κ nextIndex T hσ Dv hDv
        hd hm hcal hγ hγ1 hroom hsmall
      rw [ite_eq_left hs] at hc
      have hce:=four_terminalHitRankPrefactor_le_excess_envelope σ κ T.val hσ hq hs d
      have hb : |terminalGaussianHitMass σ κ nextIndex T.val d m γ M| ≤ C e.val/den:=
        hc.trans (div_le_div_of_nonneg_right hce hden)
      apply hb.trans
      have hj:=Finset.single_le_sum (s:=Finset.univ)
        (f:=fun i : Fin (E+1)=>if pred i.val T then C i.val/den else 0)
        (fun i _=>ite_nonneg (div_nonneg (terminalExcessGeometricEnvelope_nonneg _ _ _ _) hden) (le_refl 0))
        (Finset.mem_univ e)
      have hpe : pred e.val T:=⟨hs,rfl⟩
      rw [ite_eq_left hpe] at hj
      exact hj
    · rw [terminalGaussianHitMass_eq_zero_of_not_residual σ κ nextIndex T.val d m γ M hs,abs_zero]
      apply Finset.sum_nonneg
      intro e _
      exact ite_nonneg (div_nonneg (terminalExcessGeometricEnvelope_nonneg _ _ _ _) hden) (le_refl 0)
  calc
    _ ≤ ∑T : B,∑e : Fin (E+1),if pred e.val T then C e.val/den else 0:=
      Finset.sum_le_sum (fun T _=>hpoint T)
    _=∑e : Fin (E+1),∑T : B,if pred e.val T then C e.val/den else 0:=Finset.sum_comm
    _=∑e : Fin (E+1),C e.val*normalizedBoundedResidualTerminalCount σ κ M e.val n := by
      apply Finset.sum_congr rfl
      intro e _
      rw [←Finset.sum_filter,Finset.sum_subtype _ (p:=pred e.val) (by simp)]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        normalizedBoundedResidualTerminalCount,Nat.card_eq_fintype_card]
      dsimp only [pred,den]
      ring
    _=_:=rfl

/-- Complete actual terminal sum bounded by the finite deficit/count
majorant. No classifier, counting estimate or independent-label premise
is supplied: the bounded residual layer bound is proved from the source. -/
theorem terminalHitResummedGaussianMass_abs_le_finite_excess_sum
    (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0 < q) (Dv : ℕ)
    (hDv : ∀b,(σ b).toShape.vertexCount ≤ Dv)
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hroom : 4*(2*q)*M ≤ d)
    (hsmall : ∀n ≤ 2*(2*q)*M,
      9800*(rankMetadataPool (2*q) n M Dv : ℝ)^3/(d : ℝ) ≤ 1/2) :
    |terminalHitResummedGaussianMass σ κ nextIndex d m γ M| ≤
      ∑e : Fin (2*((∑b,(σ b).squares)+6*q+4*q*M)+2),
        terminalExcessGeometricEnvelope (∑b,(σ b).squares) q e.val d*
          ((2 : ℝ)^(5*(∑b,(σ b).squares)+148*q+1902*e.val+93)*
            (TerminalEnumeration.terminalExcessPool (∑b,(σ b).squares) q e.val)^(3*q+292*e.val)) := by
  let E:=2*((∑b,(σ b).squares)+6*q+4*q*M)+1
  have he : terminalHitResummedGaussianMass σ κ nextIndex d m γ M=
      ∑n : Fin (2*(2*q)*M+1),
        ∑T : BoundedMarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n.val M,
          terminalGaussianHitMass σ κ nextIndex T.val d m γ M := rfl
  rw [he]
  calc
    _ ≤ ∑n : Fin (2*(2*q)*M+1),
        ∑T : BoundedMarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n.val M,
          |terminalGaussianHitMass σ κ nextIndex T.val d m γ M| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum (fun n _=>Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑n : Fin (2*(2*q)*M+1),∑e : Fin (E+1),
        terminalExcessGeometricEnvelope (∑b,(σ b).squares) q e.val d*
          normalizedBoundedResidualTerminalCount σ κ M e.val n.val := by
      apply Finset.sum_le_sum
      intro n _
      exact sum_abs_terminalGaussianHitMass_le_excess_layers σ κ hσ hq Dv hDv hd hm
        hcal hγ hγ1 hroom (hsmall n.val (by have hn:=n.isLt;omega))
    _=∑e : Fin (E+1),terminalExcessGeometricEnvelope (∑b,(σ b).squares) q e.val d*
        (∑n : Fin (2*(2*q)*M+1),normalizedBoundedResidualTerminalCount σ κ M e.val n.val) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro e _
      apply mul_le_mul_of_nonneg_left _ (terminalExcessGeometricEnvelope_nonneg _ _ _ _)
      have hh:=sum_fin_normalizedBoundedResidualTerminalCount_le_sourceWeighted σ κ hσ hq M e.val (2*(2*q)*M)
      convert hh using 1
      unfold TerminalEnumeration.envelopeSize TerminalEnumeration.slotBudget
        TerminalEnumeration.lengthBudget TerminalEnumeration.terminalExcessPool
      congr 2
      push_cast
      ring

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
