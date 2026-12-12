import graph.terminal.raw_geometric_source_budget
import graph.vertical.root.pair.rank_metadata_dimension_room
import graph.finite.collision.varying_profile_rank_bound
import graph.finite.clean_endpoint_recovery
import graph.vertical.root.pair.normalized.geometric_code_bound
import graph.vertical.root.pair.marked_gap_gaussian_moment
import graph.vertical.root.pair.bounded_skeleton_gaussian_moment
import graph.multi.walk.marked_gap_long_cap_base_room
import graph.vertical.root.pair.residual.terminal_layers

/-!
# Hit mass bound

This module collects the following parts, each in its own section:

- `excess_dimension_room`: The actual finite terminal excess pool is polylogarithmic uniformly in the original source budget. The exponent is4*292=1168; no growing pool is extended to an unrestricted infinite excess domain.
- `hit_rank_majorant`: The actual canonical terminal/hit Gaussian family is bounded only AFTER its entire signed shared-gap response. Both collision ranks are then summed jointly with their genuine hit-profile constraint.
- `hit_resummed_gaussian_moment`: Exact terminal/hit resummation of the actual bounded Gaussian skeleton family. The complete signed source/response box is summed before any estimate; the same residual gate and original denominator re
- `hit_mass_bound`: Bounds for the literal complete signed hit response of one actual bounded terminal. The residual gate and original orientation denominator remain in their exact places.
-/

/-! ## `excess_dimension_room` -/

section

/-! The actual finite terminal excess pool is polylogarithmic uniformly
in the original source budget. The exponent is4*292=1168; no growing
pool is extended to an unrestricted infinite excess domain. -/
open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration
open EllipsoidFitting.Quantitative MPInverse

def terminalExcessLogConstant (C0 : ℝ) : ℝ := 12049+5504*C0

/-- Exact actual finite-excess cutoff and a uniform fourth-log-power
bound. The square budget and source/response caps are kept explicit. -/
theorem terminalExcessPool_le_log_power {L C0 : ℝ} (hL : 1 ≤ L) (_hC0 : 0 ≤ C0)
    {S q M Dv : ℕ} (hq : (q : ℝ) ≤ L^3) (hM : (M : ℝ) ≤ C0*L)
    (hDv : (Dv : ℝ) ≤ L) (hS : S ≤ 2*q*Dv) :
    terminalExcessPool S q (2*(S+6*q+4*q*M)+1) ≤ terminalExcessLogConstant C0*L^4 := by
  have hL0 : 0 ≤ L:=by linarith
  have hL4 : 1 ≤ L^4:=by simpa using pow_le_pow_right₀ hL (show 0 ≤ 4 by omega)
  have hq4 : (q : ℝ) ≤ L^4:=hq.trans (pow_le_pow_right₀ hL (by omega))
  have hqD:=mul_le_mul hq hDv (Nat.cast_nonneg Dv) (pow_nonneg hL0 3)
  have hSr : (S : ℝ) ≤ 2*(q : ℝ)*(Dv : ℝ):=by exact_mod_cast hS
  have hSlog : (S : ℝ) ≤ 2*L^4 := by
    calc
      _ ≤ 2*((q : ℝ)*(Dv : ℝ)):=by nlinarith only [hSr]
      _ ≤ 2*(L^3*L):=mul_le_mul_of_nonneg_left hqD (by norm_num)
      _=2*L^4:=by ring
  have hqM:=mul_le_mul hq hM (Nat.cast_nonneg M) (pow_nonneg hL0 3)
  have hqMlog : (q : ℝ)*(M : ℝ) ≤ C0*L^4 := by
    calc
      _ ≤ L^3*(C0*L):=hqM
      _=C0*L^4:=by ring
  let E:=2*(S+6*q+4*q*M)+1
  have hE : (E : ℝ) ≤ (17+8*C0)*L^4 := by
    dsimp only [E]
    push_cast
    nlinarith only [hSlog,hq4,hqMlog,hL4]
  change terminalExcessPool S q E ≤ _
  unfold terminalExcessPool terminalExcessLogConstant
  push_cast
  nlinarith only [hSlog,hq4,hE,hL4]

set_option exponentiation.threshold 4238 in
/-- Uniform smallness on the TRUE finite excess cutoff. It applies to
all original square totals allowed by the actual source vertex budget. -/
theorem eventually_terminalExcessPool_ratio_small (ε κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv S : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ) ≤ Real.log (d : ℝ) →
      S ≤ 2*sharpenedTraceOrder ε d*Dv →
      (2 : ℝ)^2119*(terminalExcessPool S (sharpenedTraceOrder ε d)
        (2*(S+6*sharpenedTraceOrder ε d+
          4*sharpenedTraceOrder ε d*mpLongInverseCap κ d N)+1))^292/(d : ℝ) ≤ 1/2 := by
  let C0 : ℝ:=κ+2
  let C : ℝ:=terminalExcessLogConstant C0
  have hs:=(((Real.isLittleO_pow_log_id_atTop (n:=1168)).const_mul_left
    (2*(2 : ℝ)^2119*C^292)).comp_tendsto tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop,1 ≤ Real.log (d : ℝ):=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hq:=(sharpenedTraceOrder_isLittleO_log_cube ε).def zero_lt_one
  filter_upwards [hs,hl,hq,eventually_ge_atTop (1 : ℕ)] with d hs hl hq hd N Dv S hbudget hS
  have hdR : (0 : ℝ) ≤ d:=Nat.cast_nonneg d
  have hdpos : (0 : ℝ) < d:=by exact_mod_cast (show 0 < d by omega)
  have hlog0 : 0 ≤ Real.log (d : ℝ):=by linarith
  have hdim : 2*(2 : ℝ)^2119*C^292*Real.log (d : ℝ)^1168 ≤ (d : ℝ):=
    (le_abs_self _).trans (by
      simpa only [Function.comp_def,id_eq,Real.norm_eq_abs,abs_of_nonneg hdR] using hs)
  have hqb : (sharpenedTraceOrder ε d : ℝ) ≤ Real.log (d : ℝ)^3:=by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg hlog0 3),one_mul] using hq
  have hMlog:=mpLongInverseCap_le_log_multiple_of_budget hκ hl hbudget
  have hDvlog : (Dv : ℝ) ≤ Real.log (d : ℝ):=by
    clear hdim hs
    push_cast at hbudget
    linarith only [hbudget, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hpool:=terminalExcessPool_le_log_power (C0:=C0) hl (by dsimp only [C0];linarith)
    hqb hMlog hDvlog hS
  have hp0 : 0 ≤ terminalExcessPool S (sharpenedTraceOrder ε d)
      (2*(S+6*sharpenedTraceOrder ε d+
        4*sharpenedTraceOrder ε d*mpLongInverseCap κ d N)+1):=by
    unfold terminalExcessPool
    positivity
  have hpow:=pow_le_pow_left₀ hp0 hpool 292
  have hpaid : 2*(2 : ℝ)^2119*(terminalExcessPool S (sharpenedTraceOrder ε d)
      (2*(S+6*sharpenedTraceOrder ε d+
        4*sharpenedTraceOrder ε d*mpLongInverseCap κ d N)+1))^292 ≤ d := by
    calc
      _ ≤ (2*(2 : ℝ)^2119)*(C*Real.log (d : ℝ)^4)^292:=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _=2*(2 : ℝ)^2119*C^292*Real.log (d : ℝ)^1168:=by ring
      _ ≤ d:=hdim
  apply (div_le_iff₀ hdpos).mpr
  nlinarith only [hpaid]

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

end

/-! ## `hit_rank_majorant` -/

section

/-! The actual canonical terminal/hit Gaussian family is bounded only
AFTER its entire signed shared-gap response. Both collision ranks are
then summed jointly with their genuine hit-profile constraint. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision CompressedLiftGram HorizontalSpaceSupport
open MultiWalkSource.RawCleanUnitState
variable {K n M : ℕ}

private theorem terminalRank_sum_instance
    {X : Type*} {FX GX : Fintype X} (f : X→ℝ) (C : ℝ)
    (h : (∑x∈@Finset.univ X FX,f x) ≤ C) :
    (∑x∈@Finset.univ X GX,f x) ≤ C := by
  have hx : FX=GX:=Subsingleton.elim _ _
  cases hx
  exact h

/-- The common fixed-terminal factor, retaining its signed deficit
power and its own actual row continuation cost. -/
noncomputable def terminalHitRankPrefactor (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)
    (next : Fin K→ Fin K)
    (T : MarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n) (d : ℕ) : ℝ :=
  2*coupledRawPrimitiveGeometricRadius^K*(7/2 : ℝ)^n*
    8^(quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
      T.val.length T.val.raw))*(d : ℝ)^(1-classDeficitAt σ κ T.val.length next T.val.raw)

theorem terminalHitRankPrefactor_nonneg (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)
    (next : Fin K→ Fin K)
    (T : MarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n) (d : ℕ) :
    0 ≤ terminalHitRankPrefactor σ κ next T d := by
  unfold terminalHitRankPrefactor
  apply mul_nonneg
  · unfold coupledRawPrimitiveGeometricRadius
    positivity
  · exact zpow_nonneg (Nat.cast_nonneg d) _

/-- A concrete finite rank/profile majorant, without an auxiliary
cutoff raised to the number of strands. -/
noncomputable def terminalHitRankMajorant (n P Q d : ℕ) : ℝ :=
  hitRankBinomialMajorant n P Q ((392 : ℝ)*((d : ℝ)⁻¹)^2) ((49 : ℝ)*(d : ℝ)⁻¹)

/-- The explicit scalar dimension ratios suffice to sum the whole
finite majorant, including rank zero and empty index carriers. -/
theorem terminalHitRankMajorant_le_four (n P Q d : ℕ)
    (hR : (P : ℝ)*(n+2*P+2*Q : ℝ)^2*((392 : ℝ)*((d : ℝ)⁻¹)^2) ≤ 1/2)
    (hC : (Q : ℝ)*(n+2*P+2*Q : ℝ)^2*((49 : ℝ)*(d : ℝ)⁻¹) ≤ 1/2) :
    terminalHitRankMajorant n P Q d ≤ 4 :=
  hitRankBinomialMajorant_le_four n P Q _ _ (by positivity) (by positivity) hR hC

private theorem rank_geometric_scalar_cap (x A : ℝ) (hx : 0 < x) (hA : 0 ≤ A)
    (δ : ℤ) (k H r s : ℕ) (hH : H ≤ 2*r+2*s) :
    x^(1-δ-2*(r : ℤ)-(s : ℤ))*(A*7^H*8^(k+r)) ≤
      (A*8^k*x^(1-δ))*((392 : ℝ)*(x⁻¹)^2)^r*((49 : ℝ)*x⁻¹)^s := by
  have h7 : (7 : ℝ)^H ≤ (49 : ℝ)^(r+s) := by
    calc
      _ ≤ (7 : ℝ)^(2*(r+s)):=pow_le_pow_right₀ (by norm_num) (by omega)
      _=_:=by rw [pow_mul];norm_num
  have h2 : 2*(r : ℤ)=((2*r : ℕ) : ℤ):=by omega
  have hz : x^(1-δ-2*(r : ℤ)-(s : ℤ))=
      x^(1-δ)*(x⁻¹)^(2*r)*(x⁻¹)^s := by
    rw [h2,zpow_sub₀ hx.ne',zpow_sub₀ hx.ne',zpow_natCast,zpow_natCast]
    simp only [div_eq_mul_inv,←inv_pow]
  have h392 : (392 : ℝ)^r=(49 : ℝ)^r*8^r := by rw [←mul_pow];norm_num
  have h2p : ((x⁻¹)^2)^r=(x⁻¹)^(2*r):=(pow_mul _ _ _).symm
  calc
    _ ≤ x^(1-δ-2*(r : ℤ)-(s : ℤ))*(A*49^(r+s)*8^(k+r)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hA) (by positivity))
        (zpow_nonneg hx.le _)
    _=_:=by
      rw [hz,pow_add (49 : ℝ) r s,pow_add (8 : ℝ) k r,
        mul_pow (392 : ℝ) ((x⁻¹)^2) r,mul_pow (49 : ℝ) (x⁻¹) s,h2p,h392]
      ring

/-- Per-Code cap with the same complete signed response and hit gate.
The hit factor is paid by BOTH actual collision ranks. -/
theorem normalizedGaussianCodeTerm_whole_response_rank_abs_le
    (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (next : Fin K→ Fin K)
    (T : MarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n)
    (h : Fin n→ℕ) (c : NormalizedRetainedRowCode σ κ T.val h)
    (e : NormalizedRetainedCircleCode σ κ next T.val h)
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (M : ℕ) (hroom : 4*K*M ≤ d) :
    |(2 : ℝ)^(∑i : Fin n,h i)*
      normalizedGaussianCodeTerm σ κ next T.val h d m (fun _ _=>1) c e*
        canonicalTerminalGapResponse σ κ T h d m γ M| ≤
      if (∑i : Fin n,h i) ≤ 2*rank c+2*rank e then
        terminalHitRankPrefactor σ κ next T d*
          ((392 : ℝ)*((d : ℝ)⁻¹)^2)^rank c*((49 : ℝ)*(d : ℝ)⁻¹)^rank e
      else 0 := by
  apply (normalizedGaussianCodeTerm_whole_response_geometric_abs_le σ κ T h next c e
    hd hm hcal hγ hγ1 M hroom).trans
  by_cases hh : (∑i : Fin n,h i) ≤ 2*rank c+2*rank e
  · rw [ite_eq_left hh,ite_eq_left hh]
    have hs:=rank_geometric_scalar_cap (d : ℝ)
      (2*coupledRawPrimitiveGeometricRadius^K*(7/2 : ℝ)^n)
      (by exact_mod_cast (show 0 < d by omega))
      (by unfold coupledRawPrimitiveGeometricRadius;positivity)
      (classDeficitAt σ κ T.val.length next T.val.raw)
      (quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
        T.val.length T.val.raw)) (∑i : Fin n,h i) (rank c) (rank e) hh
    simpa only [terminalHitRankPrefactor,mul_assoc,pow_add] using hs
  · simp only [ite_eq_right hh,le_refl]

/-- A fixed TRUE bounded terminal's complete canonical hit/Code mass
has a finite joint-rank majorant. Uniform ambient pair bounds cover ALL
h, including the empty actual response fibers. No residual gate is removed. -/
theorem sum_normalizedGaussianRetainedHitMass_whole_response_le_rank_majorant
    (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (next : Fin K→ Fin K)
    (T : BoundedMarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n M)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (Dv : ℕ)
    (hDv : ∀b,(σ b).toShape.vertexCount ≤ Dv)
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hroom : 4*K*M ≤ d) :
    (∑h : Fin n→ Fin (M+1),
      |(2 : ℝ)^(∑i : Fin n,(h i).val)*
        normalizedGaussianRetainedHitMass σ κ next T.val.val (fun i=>(h i).val) d m (fun _ _=>1)*
          canonicalTerminalGapResponse σ κ T.val (fun i=>(h i).val) d m γ M|) ≤
      terminalHitRankPrefactor σ κ next T.val d*
        terminalHitRankMajorant n (K*(Dv+(n+1)*M+2)^2) (K*(2*Dv+2*(n+1)*M+5)^2) d := by
  let P:=K*(Dv+(n+1)*M+2)^2
  let Q:=K*(2*Dv+2*(n+1)*M+5)^2
  let A : (Fin n→ Fin (M+1))→ Type:=fun h=>
    NormalizedRetainedRow σ κ T.val.val (fun i=>(h i).val)
  let B : (Fin n→ Fin (M+1))→ Type:=fun h=>
    NormalizedRetainedCircle σ κ next T.val.val (fun i=>(h i).val)
  let rs:=fun h : Fin n→ Fin (M+1)=>normalizedHitRowPairs σ κ T.val.val (fun i=>(h i).val)
  let cs:=fun h : Fin n→ Fin (M+1)=>normalizedHitCirclePairs σ κ next T.val.val (fun i=>(h i).val)
  let w : ℕ→ℕ→ℝ:=fun i j=>((392 : ℝ)*((d : ℝ)⁻¹)^2)^i*((49 : ℝ)*(d : ℝ)⁻¹)^j
  have hw (i j : ℕ) : 0 ≤ w i j:=by dsimp only [w];positivity
  have hpre:=terminalHitRankPrefactor_nonneg σ κ next T.val d
  have hcode (h : Fin n→ Fin (M+1)) :
      |(2 : ℝ)^(∑i : Fin n,(h i).val)*
        normalizedGaussianRetainedHitMass σ κ next T.val.val (fun i=>(h i).val) d m (fun _ _=>1)*
          canonicalTerminalGapResponse σ κ T.val (fun i=>(h i).val) d m γ M| ≤
      ∑c : Code (A h) ⊥ (rs h),∑e : Code (B h) ⊥ (cs h),
        if (∑i : Fin n,(h i).val) ≤ 2*rank c+2*rank e then
          terminalHitRankPrefactor σ κ next T.val d*w (rank c) (rank e) else 0 := by
    rw [normalizedGaussianRetainedHitMass_eq_code_sum]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro c _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro e _
    simpa only [w,mul_assoc] using
      normalizedGaussianCodeTerm_whole_response_rank_abs_le σ κ next T.val (fun i=>(h i).val)
        c e hd hm hcal hγ hγ1 M hroom
  have hmajor:=sum_varying_code_hit_profiles_le M P Q A B (fun _=>⊥) (fun _=>⊥) rs cs
    (fun h=>normalizedHitRowPairs_length_le_ambient σ κ T h hσ Dv hDv)
    (fun h=>normalizedHitCirclePairs_length_le_ambient σ κ T h next hσ Dv hDv) w hw
  calc
    _ ≤ ∑h : Fin n→ Fin (M+1),∑c : Code (A h) ⊥ (rs h),∑e : Code (B h) ⊥ (cs h),
        if (∑i : Fin n,(h i).val) ≤ 2*rank c+2*rank e then
          terminalHitRankPrefactor σ κ next T.val d*w (rank c) (rank e) else 0 :=
      Finset.sum_le_sum (fun h _=>hcode h)
    _=terminalHitRankPrefactor σ κ next T.val d*
        (∑h : Fin n→ Fin (M+1),∑c : Code (A h) ⊥ (rs h),∑e : Code (B h) ⊥ (cs h),
          if (∑i : Fin n,(h i).val) ≤ 2*rank c+2*rank e then w (rank c) (rank e) else 0) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp only [mul_zero]
    _ ≤ terminalHitRankPrefactor σ κ next T.val d*
        terminalHitRankMajorant n P Q d := by
      apply mul_le_mul_of_nonneg_left _ hpre
      apply terminalRank_sum_instance
      simpa only [terminalHitRankMajorant,hitRankBinomialMajorant,w,Fintype.card_fin,mul_assoc] using hmajor

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `hit_resummed_gaussian_moment` -/

section

/-! Exact terminal/hit resummation of the actual bounded Gaussian
skeleton family. The complete signed source/response box is summed before
any estimate; the same residual gate and original denominator remain. -/
open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource CompressedLiftGram MPInverse
open MultiWalkSource.RawCleanUnitState
variable {K : ℕ}
variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (next : Fin K→ Fin K)

noncomputable local instance resummedGaussianTerminalFintype (n M : ℕ) :
    Fintype (BoundedMarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n M):=
  Fintype.ofFinite _
noncomputable local instance resummedGaussianSkeletonFintype (n M : ℕ) :
    Fintype (BoundedMarkedGapSkeleton (retainedDegree σ κ) (retainedAttachment σ) n M):=
  Fintype.ofFinite _
noncomputable local instance resummedGaussianFiberFintype {n : ℕ}
    (T : MarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n)
    (h : Fin n→ℕ) (M : ℕ) : Fintype (BoundedTerminalHitSkeleton T h M):=Fintype.ofFinite _

/-- Genuine actual terminal and hit-profile factors times the complete
shared-coordinate signed response. The residual gate is inside the same
canonical Gaussian coefficient, rather than an altered terminal domain. -/
noncomputable def terminalHitResummedGaussianMass (d m : ℕ) (γ : ℝ) (N : ℕ) : ℝ :=
  ∑n : Fin (2*K*N+1),
    ∑T : BoundedMarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n.val N,
      ∑h : Fin n.val→ Fin (N+1),
        ((2 : ℝ)^(∑i : Fin n.val,(h i).val) *
          skeletonGaussianCoefficient σ κ next d m T.val (fun i=>(h i).val) /
            ((2^n.val*n.val.factorial : ℕ) : ℝ)) *
          ∑u : MarkedGapCoordinate (fun i=>(h i).val)→ Fin (N+1),
            (gramFiniteFeatureScale d*γ)^(∑z,(u z).val)*
              actualGapTupleResponseProduct T.val (fun i=>(h i).val) d m γ N
                (fun z=>(u z).val)

private theorem sum_actualFiberGaussian_eq_fullGapResponse
    (d m : ℕ) (γ : ℝ) (N n : ℕ)
    (T : BoundedMarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n N)
    (h : Fin n→ Fin (N+1)) :
    (∑s : BoundedTerminalHitSkeleton T.val (fun i=>(h i).val) N,
      boundedSkeletonGaussianSummand σ κ next d m γ N s.val.val)=
    ((2 : ℝ)^(∑i : Fin n,(h i).val) *
      skeletonGaussianCoefficient σ κ next d m T.val (fun i=>(h i).val) /
        ((2^n*n.factorial : ℕ) : ℝ)) *
      ∑u : MarkedGapCoordinate (fun i=>(h i).val)→ Fin (N+1),
        (gramFiniteFeatureScale d*γ)^(∑z,(u z).val)*
          actualGapTupleResponseProduct T.val (fun i=>(h i).val) d m γ N (fun z=>(u z).val) := by
  let coeff : ℝ := (2 : ℝ)^(∑i : Fin n,(h i).val)*
    skeletonGaussianCoefficient σ κ next d m T.val (fun i=>(h i).val) /
      ((2^n*n.factorial : ℕ) : ℝ)
  calc
    _=coeff * ∑s : BoundedTerminalHitSkeleton T.val (fun i=>(h i).val) N,
      (gramFiniteFeatureScale d*γ)^markedSkeletonFreshCount s.val.val *
        actualSkeletonResponseProduct d m γ N s.val.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have ht : s.val.val.1=T.val:=s.property.1
      have hh : markedSkeletonHitProfile s.val.val=(fun i=>(h i).val):=s.property.2
      have hc : markedSkeletonHitCount s.val.val=∑i : Fin n,(h i).val := by
        unfold markedSkeletonHitCount
        rw [hh]
      unfold boundedSkeletonGaussianSummand
      rw [hc,ht,hh]
      unfold coeff actualSkeletonResponseProduct
      ring
    _=_:=congrArg (fun z : ℝ=>coeff*z)
      (sum_boundedTerminalHitSkeleton_response_eq_fullBox T.val (fun i=>(h i).val)
        d m γ (gramFiniteFeatureScale d*γ) N)

/-- The complete bounded skeleton mass is the complete actual terminal,
hit and signed shared-gap response family. This is an equality only. -/
theorem boundedSkeletonGaussianMass_eq_terminalHitResummed
    (d m : ℕ) (γ : ℝ) (N : ℕ) :
    boundedSkeletonGaussianMass σ κ next d m γ N=
      terminalHitResummedGaussianMass σ κ next d m γ N := by
  unfold boundedSkeletonGaussianMass terminalHitResummedGaussianMass
  apply Finset.sum_congr rfl
  intro n _
  calc
    _=∑T : BoundedMarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n.val N,
      ∑h : Fin n.val→ Fin (N+1),
        ∑s : BoundedTerminalHitSkeleton T.val (fun i=>(h i).val) N,
          boundedSkeletonGaussianSummand σ κ next d m γ N s.val.val :=
      sum_boundedSkeleton_terminal_hit N (boundedSkeletonGaussianSummand σ κ next d m γ N)
    _=_:=by
      apply Finset.sum_congr rfl
      intro T _
      apply Finset.sum_congr rfl
      intro h _
      exact sum_actualFiberGaussian_eq_fullGapResponse σ κ next d m γ N n.val T h

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval
open InitialWrapHermite OriginalEstimatesProof CompressedLiftGram MPInverse FixedSourceWalk
open HorizontalMPEvolution

/-- Literal raw root-pair Gaussian trace with ALL original source and
response profiles resummed jointly on their actual terminal/hit fibers.
No estimate, absolute value or independent-source assertion is used. -/
theorem integral_rawRootPairSourceResponse_trace_eq_terminalHitResummed_gaussian
    {K d m : ℕ} (σ : Fin K→ FramedShape)
    (hσ : ∀b,HorizontalSpaceSupport.ProperHorizontalShape (σ b))
    (γ : ℝ) (N : ℕ) (hK : 0< K) (hd : 0< d)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∫v : Fin m→ Fin d→ℝ,
      (List.ofFn (fun b=>rawRootPairSourceResponse (σ b) γ N v)).prod.trace
        ∂gaussianSample d m)=
      ∑κ : Fin K→ Fin 3,terminalHitResummedGaussianMass σ κ nextIndex d m γ N := by
  have he:=integral_rawRootPairSourceResponse_trace_eq_boundedSkeleton_gaussian
    (d:=d) (m:=m) σ hσ γ N hK hd hcal
  refine he.trans ?_
  apply Finset.sum_congr rfl
  intro κ _
  exact boundedSkeletonGaussianMass_eq_terminalHitResummed σ κ nextIndex d m γ N

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval

end

/-! ## `hit_mass_bound` -/

section

/-! Bounds for the literal complete signed hit response of one actual
bounded terminal. The residual gate and original orientation denominator
remain in their exact places. -/
open scoped Classical BigOperators
open Filter Topology
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource CompressedLiftGram HorizontalSpaceSupport
open EllipsoidFitting.Quantitative MPInverse
open MultiWalkSource.RawCleanUnitState
variable {K n M : ℕ}

noncomputable def terminalGaussianHitMass (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)
    (next : Fin K→ Fin K)
    (T : MarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n)
    (d m : ℕ) (γ : ℝ) (M : ℕ) : ℝ :=
  ∑h : Fin n→ Fin (M+1),
    ((2 : ℝ)^(∑i : Fin n,(h i).val)*
      skeletonGaussianCoefficient σ κ next d m T (fun i=>(h i).val) /
        ((2^n*n.factorial : ℕ) : ℝ))*
      canonicalTerminalGapResponse σ κ T (fun i=>(h i).val) d m γ M

theorem terminalGaussianHitMass_eq_zero_of_not_residual
    (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (next : Fin K→ Fin K)
    (T : MarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n)
    (d m : ℕ) (γ : ℝ) (M : ℕ)
    (hs : ¬ResidualAdmissibleState σ κ next T.val) :
    terminalGaussianHitMass σ κ next T d m γ M=0 := by
  simp only [terminalGaussianHitMass,skeletonGaussianCoefficient,ite_eq_right hs,mul_zero,
    zero_div,zero_mul,Finset.sum_const_zero]

/-- All signed source/response profiles have already been resummed.
Only now is the canonical hit/Code majorant applied. -/
theorem terminalGaussianHitMass_abs_le_rank_majorant
    (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (next : Fin K→ Fin K)
    (T : BoundedMarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n M)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (Dv : ℕ)
    (hDv : ∀b,(σ b).toShape.vertexCount ≤ Dv)
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hroom : 4*K*M ≤ d) :
    |terminalGaussianHitMass σ κ next T.val d m γ M| ≤
      if ResidualAdmissibleState σ κ next T.val.val then
        terminalHitRankPrefactor σ κ next T.val d*
          terminalHitRankMajorant n (K*(Dv+(n+1)*M+2)^2)
            (K*(2*Dv+2*(n+1)*M+5)^2) d /
              ((2^n*n.factorial : ℕ) : ℝ)
      else 0 := by
  by_cases hs : ResidualAdmissibleState σ κ next T.val.val
  · rw [ite_eq_left hs]
    have hden : (0 : ℝ) < ((2^n*n.factorial : ℕ) : ℝ):=by positivity
    have he : terminalGaussianHitMass σ κ next T.val d m γ M=
        (∑h : Fin n→ Fin (M+1),
          (2 : ℝ)^(∑i : Fin n,(h i).val)*
            normalizedGaussianRetainedHitMass σ κ next T.val.val
              (fun i=>(h i).val) d m (fun _ _=>1)*
                canonicalTerminalGapResponse σ κ T.val (fun i=>(h i).val) d m γ M) /
          ((2^n*n.factorial : ℕ) : ℝ) := by
      simp only [terminalGaussianHitMass,skeletonGaussianCoefficient,ite_eq_left hs,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro h _
      ring
    rw [he,abs_div,abs_of_pos hden]
    apply div_le_div_of_nonneg_right _ hden.le
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (sum_normalizedGaussianRetainedHitMass_whole_response_le_rank_majorant σ κ next T
        hσ Dv hDv hd hm hcal hγ hγ1 hroom)
  · rw [ite_eq_right hs,terminalGaussianHitMass_eq_zero_of_not_residual σ κ next T.val d m γ M hs,abs_zero]

/-- The exact two finite rank ratios sum the complete hit family at
constant cost four. The residual gate is retained. -/
theorem terminalGaussianHitMass_abs_le_four_prefactor
    (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (next : Fin K→ Fin K)
    (T : BoundedMarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n M)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (Dv : ℕ)
    (hDv : ∀b,(σ b).toShape.vertexCount ≤ Dv)
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hroom : 4*K*M ≤ d)
    (hsmall : 9800*(rankMetadataPool K n M Dv : ℝ)^3/(d : ℝ) ≤ 1/2) :
    |terminalGaussianHitMass σ κ next T.val d m γ M| ≤
      if ResidualAdmissibleState σ κ next T.val.val then
        4*terminalHitRankPrefactor σ κ next T.val d /
          ((2^n*n.factorial : ℕ) : ℝ)
      else 0 := by
  apply (terminalGaussianHitMass_abs_le_rank_majorant σ κ next T hσ Dv hDv
    hd hm hcal hγ hγ1 hroom).trans
  split_ifs
  · have hr:=rankMetadata_ratios_le_pool K n M Dv
      (K*(Dv+(n+1)*M+2)^2) (K*(2*Dv+2*(n+1)*M+5)^2) d (by omega)
      (rankMetadata_row_bound_le_pool K n M Dv) (rankMetadata_circle_bound_le_pool K n M Dv)
    have hh:=terminalHitRankMajorant_le_four n _ _ d (hr.1.trans hsmall) (hr.2.trans hsmall)
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [mul_comm (4 : ℝ)] using mul_le_mul_of_nonneg_left hh
      (terminalHitRankPrefactor_nonneg σ κ next T.val d)
  · exact le_rfl

/-- Uniform actual long-cap bound under the original logarithmic source
budget. No auxiliary cap power depends on the number of source squares. -/
theorem eventually_terminalGaussianHitMass_abs_le_four_prefactor (ε k : ℝ) (hk : 0 ≤ k) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv K n : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ) ≤ Real.log (d : ℝ) →
      K ≤ 2*sharpenedTraceOrder ε d →
      n ≤ 2*K*mpLongInverseCap k d N →
      ∀ (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (next : Fin K→ Fin K)
        (T : BoundedMarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ)
          n (mpLongInverseCap k d N)),
      (∀b,ProperHorizontalShape (σ b)) →
      (∀b,(σ b).toShape.vertexCount ≤ Dv) →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4 ≤ γ → γ ≤ 3/4 →
      |terminalGaussianHitMass σ κ next T.val d m γ (mpLongInverseCap k d N)| ≤
        if ResidualAdmissibleState σ κ next T.val.val then
          4*terminalHitRankPrefactor σ κ next T.val d /
            ((2^n*n.factorial : ℕ) : ℝ)
        else 0 := by
  filter_upwards [eventually_rankMetadataPool_ratio_small ε k hk,
    eventually_trace_mpLongInverseCap_base_room ε k hk,eventually_ge_atTop (2000 : ℕ)]
    with d hs hb hd N Dv K n hbudget hK hn σ κ next T hσ hDv m γ hm hcal hγ hγ1
  have hbase:=hb N Dv hbudget
  have hroom : 4*K*mpLongInverseCap k d N ≤ d := by
    calc
      _ ≤ 4*(2*sharpenedTraceOrder ε d)*mpLongInverseCap k d N := by gcongr
      _=8*sharpenedTraceOrder ε d*mpLongInverseCap k d N:=by ring
      _ ≤ d:=hbase
  exact terminalGaussianHitMass_abs_le_four_prefactor σ κ next T hσ Dv hDv hd hm
    hcal hγ hγ1 hroom (hs N Dv K n hbudget hK hn)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
