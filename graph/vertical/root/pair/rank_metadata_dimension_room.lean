import graph.vertical.root.pair.residual.terminal_layers
import graph.vertical.root.pair.terminal.source_count
import graph.vertical.root.pair.marked_gap_gaussian_moment
import graph.multi.walk.marked_gap_long_cap_base_room

/-!
# Rank metadata dimension room

This module collects the following parts, each in its own section:

- `bounded_residual_terminal_count`: Actual bounded residual terminals inject into the already counted original terminal excess layers. The same terminal supplies the structural, no-leading and deficit facts; no new counting premise is i
- `rank_metadata_dimension_room`: The actual finite rank metadata is polylogarithmic uniformly in the original source budget. Its cubic dimension ratio tends to zero before any use of a collision Code or a numerical label family.
-/

/-! ## `bounded_residual_terminal_count` -/

section

/-! Actual bounded residual terminals inject into the already counted
original terminal excess layers. The same terminal supplies the structural,
no-leading and deficit facts; no new counting premise is introduced. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport OriginalEstimatesProof
open MultiWalkSource.RawCleanUnitState
variable {q : ℕ}

abbrev BoundedResidualTerminalLayer (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (M e n : ℕ) :=
  {T : BoundedMarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n M //
    ResidualAdmissibleState σ κ nextIndex T.val.val ∧ residualTerminalExcess σ κ T.val=e}

/-- Forget only the ambient bound and replace exact excess by its
proved deficit inequality. All labels and the underlying raw State remain. -/
noncomputable def boundedResidualTerminalLayerToTerminalLayer
    (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0 < q) (M e n : ℕ)
    (T : BoundedResidualTerminalLayer σ κ M e n) : TerminalEnumeration.TerminalLayer σ κ e n :=
  ⟨T.val.val.val,T.val.val.property,T.property.1,by
    have hd:=residualTerminal_deficit_eq σ κ T.val.val hσ T.property.1 hq
    rw [T.property.2] at hd
    exact hd.le⟩

theorem boundedResidualTerminalLayerToTerminalLayer_injective
    (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0 < q) (M e n : ℕ) :
    Function.Injective (boundedResidualTerminalLayerToTerminalLayer σ κ hσ hq M e n) := by
  intro T U he
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun X : TerminalEnumeration.TerminalLayer σ κ e n=>X.val) he

theorem boundedResidualTerminalLayer_card_le
    (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0 < q) (M e n : ℕ) :
    Nat.card (BoundedResidualTerminalLayer σ κ M e n) ≤
      Nat.card (TerminalEnumeration.TerminalLayer σ κ e n) := by
  let : Finite (TerminalEnumeration.TerminalLayer σ κ e n):=
    TerminalEnumeration.terminalLayer_finite σ κ hσ e hq
  exact Nat.card_le_card_of_injective
    (boundedResidualTerminalLayerToTerminalLayer σ κ hσ hq M e n)
    (boundedResidualTerminalLayerToTerminalLayer_injective σ κ hσ hq M e n)

/-- The actual bounded terminal layer uses the SAME all-label
normalization2^n*n! as the original terminal enumeration. -/
noncomputable def normalizedBoundedResidualTerminalCount
    (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3) (M e n : ℕ) : ℝ :=
  (Nat.card (BoundedResidualTerminalLayer σ κ M e n) : ℝ)/((2^n*n.factorial : ℕ) : ℝ)

theorem normalizedBoundedResidualTerminalCount_nonneg
    (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3) (M e n : ℕ) :
    0 ≤ normalizedBoundedResidualTerminalCount σ κ M e n := by
  unfold normalizedBoundedResidualTerminalCount
  positivity

/-- Exact bounded/excess layers are bounded by the existing cumulative
terminal layer, without changing its normalization or raw predicates. -/
theorem normalizedBoundedResidualTerminalCount_le_normalizedTerminalCount
    (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0 < q) (M e n : ℕ) :
    normalizedBoundedResidualTerminalCount σ κ M e n ≤
      TerminalEnumeration.normalizedTerminalCount σ κ e n := by
  unfold normalizedBoundedResidualTerminalCount TerminalEnumeration.normalizedTerminalCount
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast boundedResidualTerminalLayer_card_le σ κ hσ hq M e n

/-- The existing source-weighted terminal estimate controls every
finite sum of actual bounded residual excess layers. -/
theorem sum_normalizedBoundedResidualTerminalCount_le_sourceWeighted
    (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0 < q) (M e : ℕ) (F : Finset ℕ) :
    (∑n∈F,normalizedBoundedResidualTerminalCount σ κ M e n) ≤
      (2 : ℝ)^(5*(∑b : Fin (2*q),(σ b).squares)+148*q+1902*e+93)*
        (TerminalEnumeration.envelopeSize σ e : ℝ)^(3*q+292*e) := by
  apply (Finset.sum_le_sum (fun n _=>
    normalizedBoundedResidualTerminalCount_le_normalizedTerminalCount σ κ hσ hq M e n)).trans
  exact TerminalEnumeration.sum_normalizedTerminalCount_le_sourceWeighted σ κ hσ e hq F

theorem sum_fin_normalizedBoundedResidualTerminalCount_le_sourceWeighted
    (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0 < q) (M e D : ℕ) :
    (∑n : Fin (D+1),normalizedBoundedResidualTerminalCount σ κ M e n.val) ≤
      (2 : ℝ)^(5*(∑b : Fin (2*q),(σ b).squares)+148*q+1902*e+93)*
        (TerminalEnumeration.envelopeSize σ e : ℝ)^(3*q+292*e) := by
  rw [Fin.sum_univ_eq_sum_range]
  exact sum_normalizedBoundedResidualTerminalCount_le_sourceWeighted σ κ hσ hq M e (Finset.range (D+1))

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `rank_metadata_dimension_room` -/

section

/-! The actual finite rank metadata is polylogarithmic uniformly in the
original source budget. Its cubic dimension ratio tends to zero before
any use of a collision Code or a numerical label family. -/
open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open EllipsoidFitting.Quantitative MPInverse

/-- One common pool for both true ambient pair-list lengths and the
hit/rank profile address factor. -/
def rankMetadataPool (K n M Dv : ℕ) : ℕ :=
  n+1+K*(2*Dv+2*(n+1)*M+5)^2

def rankMetadataLogConstant (C0 : ℝ) : ℝ :=
  4*C0+1+2*(7+2*C0*(4*C0+1))^2

theorem rankMetadata_row_bound_le_pool (K n M Dv : ℕ) :
    K*(Dv+(n+1)*M+2)^2 ≤ rankMetadataPool K n M Dv := by
  have hm : Dv+(n+1)*M+2 ≤ 2*Dv+2*(n+1)*M+5 := by
    rw [show 2*(n+1)*M=2*((n+1)*M) by ring]
    omega
  exact (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hm 2)).trans (by
    unfold rankMetadataPool
    omega)

theorem rankMetadata_circle_bound_le_pool (K n M Dv : ℕ) :
    K*(2*Dv+2*(n+1)*M+5)^2 ≤ rankMetadataPool K n M Dv := by
  unfold rankMetadataPool
  omega

/-- Explicit logarithmic growth, retaining the actual n<=2KM constraint. -/
theorem rankMetadataPool_le_log_power {L C0 : ℝ} (hL : 1 ≤ L) (hC0 : 0 ≤ C0)
    {K n M Dv : ℕ} (hK : (K : ℝ) ≤ 2*L^3) (hM : (M : ℝ) ≤ C0*L)
    (hn : n ≤ 2*K*M) (hDv : (Dv : ℝ) ≤ L) :
    (rankMetadataPool K n M Dv : ℝ) ≤ rankMetadataLogConstant C0*L^13 := by
  let A : ℝ:=4*C0+1
  let D : ℝ:=7+2*C0*A
  have hL0 : 0 ≤ L:=by linarith
  have hA0 : 0 ≤ A:=by dsimp only [A];positivity
  have hL4 : 1 ≤ L^4:=by simpa using pow_le_pow_right₀ hL (show 0 ≤ 4 by omega)
  have hL5 : 1 ≤ L^5:=by simpa using pow_le_pow_right₀ hL (show 0 ≤ 5 by omega)
  have hL15 : L ≤ L^5:=by simpa using pow_le_pow_right₀ hL (show 1 ≤ 5 by omega)
  have hkm:=mul_le_mul hK hM (Nat.cast_nonneg M) (by positivity : 0 ≤ 2*L^3)
  have hnR : (n : ℝ) ≤ 2*(K : ℝ)*(M : ℝ):=by exact_mod_cast hn
  have hnL : (n : ℝ) ≤ 4*C0*L^4 := by
    calc
      _ ≤ 2*((K : ℝ)*(M : ℝ)):=by nlinarith only [hnR]
      _ ≤ 2*((2*L^3)*(C0*L)):=mul_le_mul_of_nonneg_left hkm (by norm_num)
      _=4*C0*L^4:=by ring
  have hnp : (n : ℝ)+1 ≤ A*L^4 := by
    dsimp only [A]
    nlinarith only [hnL,hL4]
  have hnm:=mul_le_mul hnp hM (Nat.cast_nonneg M) (mul_nonneg hA0 (pow_nonneg hL0 4))
  have hmarker : ((2*Dv+2*(n+1)*M+5 : ℕ) : ℝ) ≤ D*L^5 := by
    calc
      _=2*(Dv : ℝ)+2*((n : ℝ)+1)*(M : ℝ)+5:=by push_cast;ring
      _ ≤ 2*L+2*(A*L^4*(C0*L))+5:=by nlinarith only [hDv,hnm]
      _=2*L+2*C0*A*L^5+5:=by ring
      _ ≤ D*L^5:=by dsimp only [D];nlinarith only [hL15,hL5]
  have hmarker2:=pow_le_pow_left₀ (Nat.cast_nonneg (2*Dv+2*(n+1)*M+5)) hmarker 2
  have hprod:=mul_le_mul hK hmarker2 (sq_nonneg (((2*Dv+2*(n+1)*M+5 : ℕ) : ℝ)))
    (by positivity : 0 ≤ 2*L^3)
  have hnp13 : (n : ℝ)+1 ≤ A*L^13:=hnp.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show 4 ≤ 13 by omega)) hA0)
  calc
    _=(n : ℝ)+1+(K : ℝ)*(((2*Dv+2*(n+1)*M+5 : ℕ) : ℝ))^2 := by
      unfold rankMetadataPool
      push_cast
      ring
    _ ≤ A*L^13+(2*L^3)*(D*L^5)^2:=add_le_add hnp13 hprod
    _=rankMetadataLogConstant C0*L^13:=by
      dsimp only [rankMetadataLogConstant,A,D]
      ring

/-- Both genuine row/circle rank ratios are paid by the same cubic pool.
The row ratio keeps its stronger d^-2 payment. -/
theorem rankMetadata_ratios_le_pool (K n M Dv P Q d : ℕ) (hd : 1 ≤ d)
    (hP : P ≤ rankMetadataPool K n M Dv) (hQ : Q ≤ rankMetadataPool K n M Dv) :
    (P : ℝ)*(n+2*P+2*Q : ℝ)^2*((392 : ℝ)*((d : ℝ)⁻¹)^2) ≤
        9800*(rankMetadataPool K n M Dv : ℝ)^3/(d : ℝ) ∧
    (Q : ℝ)*(n+2*P+2*Q : ℝ)^2*((49 : ℝ)*(d : ℝ)⁻¹) ≤
        9800*(rankMetadataPool K n M Dv : ℝ)^3/(d : ℝ) := by
  let B:=rankMetadataPool K n M Dv
  have hn : n ≤ B:=by dsimp only [B,rankMetadataPool];omega
  have hJ : (n+2*P+2*Q : ℝ) ≤ 5*(B : ℝ) := by exact_mod_cast (show n+2*P+2*Q ≤ 5*B by omega)
  have hJ0 : (0 : ℝ) ≤ n+2*P+2*Q:=by positivity
  have hJ2:=pow_le_pow_left₀ hJ0 hJ 2
  have hPR : (P : ℝ) ≤ B:=by exact_mod_cast hP
  have hQR : (Q : ℝ) ≤ B:=by exact_mod_cast hQ
  have hPB : (P : ℝ)*(n+2*P+2*Q : ℝ)^2 ≤ 25*(B : ℝ)^3 := by
    calc
      _ ≤ (B : ℝ)*(5*(B : ℝ))^2:=mul_le_mul hPR hJ2 (sq_nonneg _) (Nat.cast_nonneg B)
      _=25*(B : ℝ)^3:=by ring
  have hQB : (Q : ℝ)*(n+2*P+2*Q : ℝ)^2 ≤ 25*(B : ℝ)^3 := by
    calc
      _ ≤ (B : ℝ)*(5*(B : ℝ))^2:=mul_le_mul hQR hJ2 (sq_nonneg _) (Nat.cast_nonneg B)
      _=25*(B : ℝ)^3:=by ring
  have hdR : (1 : ℝ) ≤ d:=by exact_mod_cast hd
  have hi0 : 0 ≤ (d : ℝ)⁻¹:=inv_nonneg.mpr (Nat.cast_nonneg d)
  have hi1 : (d : ℝ)⁻¹ ≤ 1:=inv_le_one_of_one_le₀ hdR
  have hisq : ((d : ℝ)⁻¹)^2 ≤ (d : ℝ)⁻¹:=by nlinarith only [mul_nonneg hi0 (sub_nonneg.mpr hi1)]
  constructor
  · calc
      _ ≤ (25*(B : ℝ)^3)*((392 : ℝ)*(d : ℝ)⁻¹) :=
        mul_le_mul hPB (mul_le_mul_of_nonneg_left hisq (by norm_num))
          (by positivity) (by positivity)
      _=9800*(rankMetadataPool K n M Dv : ℝ)^3/(d : ℝ):=by dsimp only [B];rw [div_eq_mul_inv];ring
  · calc
      _ ≤ (25*(B : ℝ)^3)*((392 : ℝ)*(d : ℝ)⁻¹) :=
        mul_le_mul hQB (by nlinarith only [hi0]) (by positivity) (by positivity)
      _=9800*(rankMetadataPool K n M Dv : ℝ)^3/(d : ℝ):=by dsimp only [B];rw [div_eq_mul_inv];ring

/-- Uniform in ALL actual finite profile metadata under the original
logarithmic source budget and the proved trace/cap choices. -/
theorem eventually_rankMetadataPool_ratio_small (ε κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv K n : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ) ≤ Real.log (d : ℝ) →
      K ≤ 2*sharpenedTraceOrder ε d →
      n ≤ 2*K*mpLongInverseCap κ d N →
      9800*(rankMetadataPool K n (mpLongInverseCap κ d N) Dv : ℝ)^3/(d : ℝ) ≤ 1/2 := by
  let C0 : ℝ:=κ+2
  let C : ℝ:=rankMetadataLogConstant C0
  have hs:=(((Real.isLittleO_pow_log_id_atTop (n:=39)).const_mul_left
    (19600*C^3)).comp_tendsto tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop,1 ≤ Real.log (d : ℝ):=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hq:=(sharpenedTraceOrder_isLittleO_log_cube ε).def zero_lt_one
  filter_upwards [hs,hl,hq,eventually_ge_atTop (1 : ℕ)] with d hs hl hq hd N Dv K n hbudget hK hn
  have hdR : (0 : ℝ) ≤ d:=Nat.cast_nonneg d
  have hdpos : (0 : ℝ) < d:=by exact_mod_cast (show 0 < d by omega)
  have hlog0 : 0 ≤ Real.log (d : ℝ):=by linarith
  have hdim : 19600*C^3*Real.log (d : ℝ)^39 ≤ (d : ℝ):=
    (le_abs_self _).trans (by
      simpa only [Function.comp_def,id_eq,Real.norm_eq_abs,abs_of_nonneg hdR] using hs)
  have hqb : (sharpenedTraceOrder ε d : ℝ) ≤ Real.log (d : ℝ)^3:=by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg hlog0 3),one_mul] using hq
  have hKr : (K : ℝ) ≤ 2*(sharpenedTraceOrder ε d : ℝ):=by exact_mod_cast hK
  have hKlog : (K : ℝ) ≤ 2*Real.log (d : ℝ)^3:=by linarith only [hKr,hqb]
  have hMlog:=mpLongInverseCap_le_log_multiple_of_budget hκ hl hbudget
  have hDvlog : (Dv : ℝ) ≤ Real.log (d : ℝ):=by
    push_cast at hbudget
    linarith only [hbudget, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hpool:=rankMetadataPool_le_log_power (C0:=C0) hl (by dsimp only [C0];linarith)
    hKlog hMlog hn hDvlog
  have hcube:=pow_le_pow_left₀
    (Nat.cast_nonneg (rankMetadataPool K n (mpLongInverseCap κ d N) Dv)) hpool 3
  have hpaid : 19600*(rankMetadataPool K n (mpLongInverseCap κ d N) Dv : ℝ)^3 ≤ d := by
    calc
      _ ≤ 19600*(C*Real.log (d : ℝ)^13)^3:=mul_le_mul_of_nonneg_left hcube (by norm_num)
      _=19600*C^3*Real.log (d : ℝ)^39:=by ring
      _ ≤ d:=hdim
  apply (div_le_iff₀ hdpos).mpr
  nlinarith only [hpaid]

theorem eventually_rankMetadata_ratios_small (ε κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv K n P Q : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ) ≤ Real.log (d : ℝ) →
      K ≤ 2*sharpenedTraceOrder ε d →
      n ≤ 2*K*mpLongInverseCap κ d N →
      P ≤ rankMetadataPool K n (mpLongInverseCap κ d N) Dv →
      Q ≤ rankMetadataPool K n (mpLongInverseCap κ d N) Dv →
      (P : ℝ)*(n+2*P+2*Q : ℝ)^2*((392 : ℝ)*((d : ℝ)⁻¹)^2) ≤ 1/2 ∧
      (Q : ℝ)*(n+2*P+2*Q : ℝ)^2*((49 : ℝ)*(d : ℝ)⁻¹) ≤ 1/2 := by
  filter_upwards [eventually_rankMetadataPool_ratio_small ε κ hκ,eventually_ge_atTop (1 : ℕ)]
    with d hs hd N Dv K n P Q hbudget hK hn hP hQ
  have hr:=rankMetadata_ratios_le_pool K n (mpLongInverseCap κ d N) Dv P Q d hd hP hQ
  exact ⟨hr.1.trans (hs N Dv K n hbudget hK hn),hr.2.trans (hs N Dv K n hbudget hK hn)⟩

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
