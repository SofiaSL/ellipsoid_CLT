import graph.vertical.root.pair.terminal.deficit_mass
import graph.terminal.raw_geometric_source_budget
import graph.vertical.root.pair.terminal.hit_mass_bound
import graph.horizontal.source
import graph.vertical.root.pair.trace.euler_decomposition
import graph.vertical.initial.observable_endpoint_constraints
import graph.horizontal.mp_whole_terminal_bound

/-!
# Combination probability

This module collects the following parts, each in its own section:

- `gaussian_trace_bound`: A complete bound for the literal raw-root-pair source/response Gaussian trace. It retains the original proper sources and all physical sectors; it does not identify this branch with horizontalRawMPErr
- `trace_shorter_cap_bound`: Uniformity in every actual shorter raw primitive cutoff, including the clipped cap-2 argument of the padded inverse grouping. Only scalar pool monotonicity is used; no raw-network transport or continu
- `combination_probability`: Original source coefficients convert the literal root-pair mixed trace estimate to a genuine operator probability bound. This is only the root-pair response family; no full horizontal MP error is subs
-/

/-! ## `gaussian_trace_bound` -/

section

/-! A complete bound for the literal raw-root-pair source/response
Gaussian trace. It retains the original proper sources and all physical
sectors; it does not identify this branch with horizontalRawMPError. -/
open scoped Classical BigOperators
open Filter Topology MeasureTheory
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite CompressedLiftGram HorizontalSpaceSupport OriginalEstimatesProof
open EllipsoidFitting.Quantitative MPInverse TerminalEnumeration

/-- Universal radius for this literal raw-root-pair branch. -/
noncomputable def rawRootPairGaussianTraceRadius : ℝ :=
  3*coupledRawPrimitiveGeometricRadius*(2 : ℝ)^174

theorem rawRootPairGaussianTraceRadius_pos : 0 < rawRootPairGaussianTraceRadius := by
  unfold rawRootPairGaussianTraceRadius coupledRawPrimitiveGeometricRadius
  positivity

/-- The actual terminal deficit layers and their complete signed hit
response are paid by the ORIGINAL proper-source vertex budget. -/
theorem terminalHitResummedGaussianMass_abs_le_original_vertex_budget
    {q M d m : ℕ} (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0 < q) (Dv : ℕ)
    (hDv : ∀b,(σ b).toShape.vertexCount ≤ Dv)
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hroom : 4*(2*q)*M ≤ d)
    (hsmall : ∀n ≤ 2*(2*q)*M,
      9800*(rankMetadataPool (2*q) n M Dv : ℝ)^3/(d : ℝ) ≤ 1/2)
    (hexcess : (2 : ℝ)^2119*(terminalExcessPool (∑b,(σ b).squares) q
      (2*((∑b,(σ b).squares)+6*q+4*q*M)+1))^292/(d : ℝ) ≤ 1/2) :
    |terminalHitResummedGaussianMass σ κ nextIndex d m γ M| ≤
      (d : ℝ)^((1 : ℤ)-(q : ℤ))*
        (coupledRawPrimitiveGeometricRadius*(2 : ℝ)^174*3^(3*Dv)*
          ((q : ℝ)*(Dv : ℝ))^2)^(2*q) := by
  let S:=∑b,(σ b).squares
  let E:=2*(S+6*q+4*q*M)+1
  have hb : 3*S+2*q ≤ 2*q*Dv:=properHorizontalFamily_square_vertex_budget σ hσ Dv hDv
  have hmain:=terminalHitResummedGaussianMass_abs_le_finite_excess_sum σ κ hσ hq Dv hDv
    hd hm hcal hγ hγ1 hroom hsmall
  have hraw : |terminalHitResummedGaussianMass σ κ nextIndex d m γ M| ≤
      ∑e : Fin (E+1),rawTerminalScalarProduct S q e.val
        coupledRawPrimitiveGeometricRadius (d : ℝ) := by
    apply hmain.trans_eq
    apply Finset.sum_congr rfl
    intro e _
    unfold terminalExcessGeometricEnvelope rawTerminalScalarProduct
    ring
  exact hraw.trans (rawTerminalScalarProduct_finite_mass_le_original_scale S q Dv E hq
    coupledRawPrimitiveGeometricRadius (by exact_mod_cast (show 0 < d by omega)) hb hexcess)

/-- Sum all THREE genuine physical sectors per original copy only after
the complete finite signed source/response moment has been resummed. -/
theorem integral_rawRootPairSourceResponse_trace_abs_le_original_vertex_budget
    {q M d m : ℕ} (σ : Fin (2*q)→ FramedShape)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0 < q) (Dv : ℕ)
    (hDv : ∀b,(σ b).toShape.vertexCount ≤ Dv)
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hroom : 4*(2*q)*M ≤ d)
    (hsmall : ∀n ≤ 2*(2*q)*M,
      9800*(rankMetadataPool (2*q) n M Dv : ℝ)^3/(d : ℝ) ≤ 1/2)
    (hexcess : (2 : ℝ)^2119*(terminalExcessPool (∑b,(σ b).squares) q
      (2*((∑b,(σ b).squares)+6*q+4*q*M)+1))^292/(d : ℝ) ≤ 1/2) :
    |∫v : Fin m→ Fin d→ℝ,
      (List.ofFn (fun b=>FreeInterval.rawRootPairSourceResponse (σ b) γ M v)).prod.trace
        ∂gaussianSample d m| ≤
      (d : ℝ)^((1 : ℤ)-(q : ℤ))*
        (rawRootPairGaussianTraceRadius*3^(3*Dv)*((q : ℝ)*(Dv : ℝ))^2)^(2*q) := by
  rw [FreeInterval.integral_rawRootPairSourceResponse_trace_eq_terminalHitResummed_gaussian
    (d:=d) (m:=m) σ hσ γ M (by omega) (by omega) hcal]
  calc
    _ ≤ ∑κ : Fin (2*q)→ Fin 3,|terminalHitResummedGaussianMass σ κ nextIndex d m γ M| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_κ : Fin (2*q)→ Fin 3,
        (d : ℝ)^((1 : ℤ)-(q : ℤ))*
          (coupledRawPrimitiveGeometricRadius*(2 : ℝ)^174*3^(3*Dv)*
            ((q : ℝ)*(Dv : ℝ))^2)^(2*q) :=
      Finset.sum_le_sum (fun κ _=>terminalHitResummedGaussianMass_abs_le_original_vertex_budget
        σ κ hσ hq Dv hDv hd hm hcal hγ hγ1 hroom hsmall hexcess)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      unfold rawRootPairGaussianTraceRadius
      rw [show (3*coupledRawPrimitiveGeometricRadius*(2 : ℝ)^174*3^(3*Dv)*
          ((q : ℝ)*(Dv : ℝ))^2)=
        3*(coupledRawPrimitiveGeometricRadius*(2 : ℝ)^174*3^(3*Dv)*
          ((q : ℝ)*(Dv : ℝ))^2) by ring]
      rw [mul_pow (3 : ℝ)
        (coupledRawPrimitiveGeometricRadius*(2 : ℝ)^174*3^(3*Dv)*
          ((q : ℝ)*(Dv : ℝ))^2) (2*q)]
      ring

/-- Uniform in every original logarithmic source budget and every actual
Gaussian calibration in [1/4,3/4]. The radius is universal and independent
of the auxiliary inverse cutoff. This bounds only the literal raw branch. -/
theorem eventually_integral_rawRootPairSourceResponse_trace_abs_le_original_vertex_budget
    (ε k : ℝ) (hk : 0 ≤ k) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ) ≤ Real.log (d : ℝ) →
      ∀σ : Fin (2*sharpenedTraceOrder ε d)→ FramedShape,
      (∀b,ProperHorizontalShape (σ b)) →
      (∀b,(σ b).toShape.vertexCount ≤ Dv) →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4 ≤ γ → γ ≤ 3/4 →
      |∫v : Fin m→ Fin d→ℝ,
        (List.ofFn (fun b=>FreeInterval.rawRootPairSourceResponse (σ b) γ
          (mpLongInverseCap k d N) v)).prod.trace ∂gaussianSample d m| ≤
        (d : ℝ)^((1 : ℤ)-(sharpenedTraceOrder ε d : ℤ))*
          (rawRootPairGaussianTraceRadius*3^(3*Dv)*
            ((sharpenedTraceOrder ε d : ℝ)*(Dv : ℝ))^2)^(2*sharpenedTraceOrder ε d) := by
  filter_upwards [eventually_rankMetadataPool_ratio_small ε k hk,
    eventually_terminalExcessPool_ratio_small ε k hk,
    eventually_trace_mpLongInverseCap_base_room ε k hk,
    eventually_sharpenedTraceOrder ε,eventually_ge_atTop (2000 : ℕ)]
      with d hr he hb hq hd N Dv hbudget σ hσ hDv m γ hm hcal hγ hγ1
  have hsource:=properHorizontalFamily_square_vertex_budget σ hσ Dv hDv
  have hS : (∑b,(σ b).squares) ≤ 2*sharpenedTraceOrder ε d*Dv:=by omega
  have hroom : 4*(2*sharpenedTraceOrder ε d)*mpLongInverseCap k d N ≤ d := by
    calc
      _=8*sharpenedTraceOrder ε d*mpLongInverseCap k d N:=by ring
      _ ≤ d:=hb N Dv hbudget
  apply integral_rawRootPairSourceResponse_trace_abs_le_original_vertex_budget σ hσ hq.2.1 Dv hDv
    hd hm hcal hγ hγ1 hroom
  · intro n hn
    exact hr N Dv (2*sharpenedTraceOrder ε d) n hbudget le_rfl hn
  · exact he N Dv (∑b,(σ b).squares) hbudget hS

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `trace_shorter_cap_bound` -/

section

/-! Uniformity in every actual shorter raw primitive cutoff, including
the clipped cap-2 argument of the padded inverse grouping. Only scalar
pool monotonicity is used; no raw-network transport or continuation
invariance is asserted. The original universal radius is unchanged. -/
open scoped Classical BigOperators
open Filter Topology MeasureTheory
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite CompressedLiftGram HorizontalSpaceSupport OriginalEstimatesProof
open EllipsoidFitting.Quantitative MPInverse TerminalEnumeration

theorem rankMetadataPool_mono_cap (K n Dv : ℕ) {M M' : ℕ} (hM : M ≤ M') :
    rankMetadataPool K n M Dv ≤ rankMetadataPool K n M' Dv := by
  have hm : 2*Dv+2*(n+1)*M+5 ≤ 2*Dv+2*(n+1)*M'+5 := by gcongr
  unfold rankMetadataPool
  exact Nat.add_le_add_left (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hm 2)) (n+1)

theorem terminalExcessPool_mono_excess (S q : ℕ) {e e' : ℕ} (he : e ≤ e') :
    terminalExcessPool S q e ≤ terminalExcessPool S q e' := by
  unfold terminalExcessPool
  exact_mod_cast (show 1+36*S+280*q+688*e ≤ 1+36*S+280*q+688*e' by omega)

/-- The exact original raw trace bound holds simultaneously for ALL
M<=longCap under the original source budget, with one unchanged radius. -/
theorem eventually_integral_rawRootPairSourceResponse_trace_abs_le_le_longCap
    (ε k : ℝ) (hk : 0 ≤ k) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv M : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ) ≤ Real.log (d : ℝ) →
      M ≤ mpLongInverseCap k d N →
      ∀σ : Fin (2*sharpenedTraceOrder ε d)→ FramedShape,
      (∀b,ProperHorizontalShape (σ b)) →
      (∀b,(σ b).toShape.vertexCount ≤ Dv) →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4 ≤ γ → γ ≤ 3/4 →
      |∫v : Fin m→ Fin d→ℝ,
        (List.ofFn (fun b=>FreeInterval.rawRootPairSourceResponse (σ b) γ M v)).prod.trace
          ∂gaussianSample d m| ≤
        (d : ℝ)^((1 : ℤ)-(sharpenedTraceOrder ε d : ℤ))*
          (rawRootPairGaussianTraceRadius*3^(3*Dv)*
            ((sharpenedTraceOrder ε d : ℝ)*(Dv : ℝ))^2)^(2*sharpenedTraceOrder ε d) := by
  filter_upwards [eventually_rankMetadataPool_ratio_small ε k hk,
    eventually_terminalExcessPool_ratio_small ε k hk,
    eventually_trace_mpLongInverseCap_base_room ε k hk,
    eventually_sharpenedTraceOrder ε,eventually_ge_atTop (2000 : ℕ)]
      with d hr he hb hq hd N Dv M hbudget hM σ hσ hDv m γ hm hcal hγ hγ1
  have hsource:=properHorizontalFamily_square_vertex_budget σ hσ Dv hDv
  have hS : (∑b,(σ b).squares) ≤ 2*sharpenedTraceOrder ε d*Dv:=by omega
  have hroom : 4*(2*sharpenedTraceOrder ε d)*M ≤ d := by
    calc
      _ ≤ 4*(2*sharpenedTraceOrder ε d)*mpLongInverseCap k d N:=
        Nat.mul_le_mul_left _ hM
      _=8*sharpenedTraceOrder ε d*mpLongInverseCap k d N:=by ring
      _ ≤ d:=hb N Dv hbudget
  apply integral_rawRootPairSourceResponse_trace_abs_le_original_vertex_budget σ hσ hq.2.1 Dv hDv
    hd hm hcal hγ hγ1 hroom
  · intro n hn
    have hncap : n ≤ 2*(2*sharpenedTraceOrder ε d)*mpLongInverseCap k d N:=
      hn.trans (Nat.mul_le_mul_left _ hM)
    have hpool : (rankMetadataPool (2*sharpenedTraceOrder ε d) n M Dv : ℝ) ≤
        rankMetadataPool (2*sharpenedTraceOrder ε d) n (mpLongInverseCap k d N) Dv :=
      Nat.cast_le.mpr (rankMetadataPool_mono_cap _ n Dv hM)
    have hpow:=pow_le_pow_left₀
      (Nat.cast_nonneg (rankMetadataPool (2*sharpenedTraceOrder ε d) n M Dv)) hpool 3
    apply le_trans _ (hr N Dv (2*sharpenedTraceOrder ε d) n hbudget le_rfl hncap)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by norm_num)) (Nat.cast_nonneg d)
  · have hE : 2*((∑b,(σ b).squares)+6*sharpenedTraceOrder ε d+
        4*sharpenedTraceOrder ε d*M)+1 ≤
        2*((∑b,(σ b).squares)+6*sharpenedTraceOrder ε d+
          4*sharpenedTraceOrder ε d*mpLongInverseCap k d N)+1 := by gcongr
    have hpool:=terminalExcessPool_mono_excess (∑b,(σ b).squares) (sharpenedTraceOrder ε d) hE
    have hp0 : 0 ≤ terminalExcessPool (∑b,(σ b).squares) (sharpenedTraceOrder ε d)
        (2*((∑b,(σ b).squares)+6*sharpenedTraceOrder ε d+
          4*sharpenedTraceOrder ε d*M)+1) := by
      unfold terminalExcessPool
      positivity
    have hpow:=pow_le_pow_left₀ hp0 hpool 292
    apply le_trans _ (he N Dv (∑b,(σ b).squares) hbudget hS)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity)) (Nat.cast_nonneg d)

/-- The actual clipped cap-2 response occurring in the padded inverse
identity is covered directly, including the zero-cutoff case. -/
theorem eventually_integral_rawRootPairSourceResponse_trace_abs_le_cap_sub_two
    (ε k : ℝ) (hk : 0 ≤ k) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ) ≤ Real.log (d : ℝ) →
      ∀σ : Fin (2*sharpenedTraceOrder ε d)→ FramedShape,
      (∀b,ProperHorizontalShape (σ b)) →
      (∀b,(σ b).toShape.vertexCount ≤ Dv) →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4 ≤ γ → γ ≤ 3/4 →
      |∫v : Fin m→ Fin d→ℝ,
        (List.ofFn (fun b=>FreeInterval.rawRootPairSourceResponse (σ b) γ
          (mpLongInverseCap k d N-2) v)).prod.trace ∂gaussianSample d m| ≤
        (d : ℝ)^((1 : ℤ)-(sharpenedTraceOrder ε d : ℤ))*
          (rawRootPairGaussianTraceRadius*3^(3*Dv)*
            ((sharpenedTraceOrder ε d : ℝ)*(Dv : ℝ))^2)^(2*sharpenedTraceOrder ε d) := by
  filter_upwards [eventually_integral_rawRootPairSourceResponse_trace_abs_le_le_longCap ε k hk]
    with d hd N Dv hbudget σ hσ hDv m γ hm hcal hγ hγ1
  exact hd N Dv (mpLongInverseCap k d N-2) hbudget (Nat.sub_le _ _)
    σ hσ hDv m γ hm hcal hγ hγ1

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `combination_probability` -/

section

/-! Original source coefficients convert the literal root-pair mixed
trace estimate to a genuine operator probability bound. This is only the
root-pair response family; no full horizontal MP error is substituted. -/
open MeasureTheory Matrix Polynomial Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval
open InitialWrapHermite ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport
open HorizontalMPEvolution FixedSourceWalk Quantitative HorizontalChainMoments InitialRootedWick
variable {d m : ℕ}

theorem rawRootPairSourceResponse_isPolyFn_apply (τ : FramedShape) (γ : ℝ) (M : ℕ)
    (i j : Fin d) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>rawRootPairSourceResponse τ γ M v i j) := by
  simp_rw [rawRootPairSourceResponse_eq_sum_range]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply IsPolyFn.sum
  intro r _
  exact (offdiagLiftConstraint_aeval_isPolyFn
    (VerticalRootPairWick.rootPairRemainder_isPolyFn (FramedShape.stem r τ.wrap))
    (rawMPPrimitivePolynomial γ (M-r)) i j).smul ((-1 : ℝ)^r)

theorem rawRootPairSourceResponse_isSymm (τ : FramedShape) (γ : ℝ) (M : ℕ)
    (v : Fin m→ Fin d→ℝ) : (rawRootPairSourceResponse τ γ M v).IsSymm := by
  rw [rawRootPairSourceResponse_eq_sum_range]
  apply Matrix.IsSymm.ext
  intro i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [(offdiagLiftConstraint_aeval_isSymm_apply v
    (VerticalRootPairWick.rootPairRemainder_isSymm (FramedShape.stem r τ.wrap) v)
    (rawMPPrimitivePolynomial γ (M-r))).apply]

noncomputable def rawRootPairCombination (H : FramedCombination) (γ : ℝ) (M : ℕ)
    (v : Fin m→ Fin d→ℝ) : Mat d :=
  ∑τ∈H.support,H τ • rawRootPairSourceResponse τ γ M v

/-- The literal original target noise formula, available without importing
any of the unfinished comparison theorems. -/
noncomputable def rawRootPairOriginalNoise (d q N Dv : ℕ) (A : ℝ) : ℝ :=
  (d : ℝ)^(-1/2 : ℝ)*coefficientMomentFactor (rawCoefficientBudget N A)
    (q : ℝ) (rawVertexBudget N Dv)

theorem rawRootPairCombination_isPolyFn (H : FramedCombination) (γ : ℝ) (M : ℕ)
    (i j : Fin d) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>rawRootPairCombination H γ M v i j) := by
  simp only [rawRootPairCombination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum H.support (fun τ _=>(rawRootPairSourceResponse_isPolyFn_apply τ γ M i j).smul (H τ))

theorem rawRootPairCombination_isSymm (H : FramedCombination) (γ : ℝ) (M : ℕ)
    (v : Fin m→ Fin d→ℝ) : (rawRootPairCombination H γ M v).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [rawRootPairCombination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl (fun τ _=>congrArg (fun x : ℝ=>H τ*x)
    ((rawRootPairSourceResponse_isSymm τ γ M v).apply i j))

/-- All coefficients are paid at the original target N, never at the
auxiliary cutoff of the actual source response. -/
theorem rawRootPair_source_scale_le_target (N Dv q : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    A*3^(3*Dv)*((q : ℝ)*(Dv : ℝ))^2 ≤
      coefficientMomentFactor (rawCoefficientBudget N A) (q : ℝ) (rawVertexBudget N Dv) := by
  let B:=rawCoefficientBudget N A
  let V:=rawVertexBudget N Dv
  have hB1 : 1 ≤ B := by
    have hb0 : 0 ≤ 144*(N+1 : ℝ)*A:=by positivity
    dsimp only [B,rawCoefficientBudget]
    linarith
  have hAB : A ≤ B := by
    dsimp only [B,rawCoefficientBudget]
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N),mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hA]
  have h3 : (3 : ℝ) ≤ 3*B:=by linarith
  have hVB : 3*Dv+1 ≤ 3*V:=by dsimp only [V,rawVertexBudget];omega
  have hV : Dv ≤ V:=by dsimp only [V,rawVertexBudget];omega
  have hsource : A*3^(3*Dv) ≤ (3*B)^(3*V) := by
    calc
      _ ≤ (3*B)*(3*B)^(3*Dv) := mul_le_mul (hAB.trans (by linarith))
        (pow_le_pow_left₀ (by norm_num) h3 _) (by positivity) (by linarith)
      _=(3*B)^(3*Dv+1):=by rw [pow_succ];ring
      _ ≤ _:=pow_le_pow_right₀ (by linarith) hVB
  unfold coefficientMomentFactor
  apply mul_le_mul hsource
  · apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hV) (Nat.cast_nonneg q)
  · positivity
  · positivity

private theorem rawRootPair_dimension_scale (d q : ℕ) (hd : 0 < d) :
    (d : ℝ)^((1 : ℤ)-(q : ℤ))=
      (d : ℝ)*((d : ℝ)^(-1/2 : ℝ))^(2*q) := by
  have hdR : (0 : ℝ) < d:=by exact_mod_cast hd
  calc
    _=(d : ℝ)^((1 : ℝ)-(q : ℝ)):=by
      rw [←Real.rpow_intCast]
      congr 1
      push_cast
      ring
    _=(d : ℝ)^((1 : ℝ)+(-1/2 : ℝ)*((2*q : ℕ) : ℝ)):=by congr 1;push_cast;ring
    _=(d : ℝ)*(d : ℝ)^((-1/2 : ℝ)*((2*q : ℕ) : ℝ)):=by rw [Real.rpow_add hdR,Real.rpow_one]
    _=_:=by rw [Real.rpow_mul_natCast hdR.le]

/-- Genuine norm moment for the original coefficient sum, uniformly for
all shorter cutoffs. Absolute mixed traces justify arbitrary coefficient
signs, and an empty or zero source needs no special-radius division. -/
theorem eventually_rawRootPairCombination_norm_moment (ε k : ℝ) (hk : 0 ≤ k) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv M : ℕ) (A : ℝ),
      (H∈horizontalSpace ∧ (∀τ∈H.support,τ.toShape.vertexCount ≤ Dv) ∧ finiteCoefficientL1 H ≤ A) → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      M ≤ MPInverse.mpLongInverseCap k d N →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4 ≤ γ → γ ≤ 3/4 →
      (∫v : Fin m→ Fin d→ℝ,‖rawRootPairCombination H γ M v‖^(2*sharpenedTraceOrder ε d)
        ∂gaussianSample d m) ≤
        (d : ℝ)*(rawRootPairGaussianTraceRadius*
          rawRootPairOriginalNoise d (sharpenedTraceOrder ε d) N Dv A)^(2*sharpenedTraceOrder ε d) := by
  filter_upwards [eventually_integral_rawRootPairSourceResponse_trace_abs_le_le_longCap ε k hk,
    eventually_sharpenedTraceOrder ε,eventually_ge_atTop (1 : ℕ)]
    with d hs horder hd H N Dv M A hH hA hbudget hM m γ hm hcal hγ hγ1
  let q:=sharpenedTraceOrder ε d
  let R:=rawRootPairGaussianTraceRadius*3^(3*Dv)*((q : ℝ)*(Dv : ℝ))^2
  let D:=(d : ℝ)^((1 : ℤ)-(q : ℤ))
  have hq : 0 < q:=horder.2.1
  have hr0 : 0 ≤ rawRootPairGaussianTraceRadius:=rawRootPairGaussianTraceRadius_pos.le
  have hC : 0 ≤ D*R^(2*q):=mul_nonneg (zpow_nonneg (Nat.cast_nonneg d) _) (by dsimp only [R];positivity)
  have hword (word : Fin (2*q)→ H.support) :
      |∫v : Fin m→ Fin d→ℝ,
        (List.ofFn (fun b=>rawRootPairSourceResponse (word b).val γ M v)).prod.trace
          ∂gaussianSample d m| ≤ D*R^(2*q) :=
    hs N Dv M hbudget hM (fun b=>(word b).val)
      (fun b=>horizontalSpace_support hH.1 _ (word b).property)
      (fun b=>hH.2.1 _ (word b).property) m γ hm hcal hγ hγ1
  have he (v : Fin m→ Fin d→ℝ) : rawRootPairCombination H γ M v=
      ∑τ : H.support,H τ.val • rawRootPairSourceResponse τ.val γ M v :=
    (Finset.sum_coe_sort H.support (fun τ=>H τ • rawRootPairSourceResponse τ γ M v)).symm
  have habs : |∫v : Fin m→ Fin d→ℝ,(rawRootPairCombination H γ M v^(2*q)).trace
      ∂gaussianSample d m| ≤ (finiteCoefficientL1 H)^(2*q)*(D*R^(2*q)) := by
    simp_rw [he]
    rw [integral_finite_sum_trace_pow_eq_words (fun τ : H.support=>H τ.val)
      (fun τ v=>rawRootPairSourceResponse τ.val γ M v)
      (fun τ=>rawRootPairSourceResponse_isPolyFn_apply τ.val γ M) (2*q)]
    calc
      _ ≤ ∑word : Fin (2*q)→ H.support,|(∏b,H (word b).val)*
          ∫v : Fin m→ Fin d→ℝ,(List.ofFn (fun b=>rawRootPairSourceResponse (word b).val γ M v)).prod.trace
            ∂gaussianSample d m|:=Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑word : Fin (2*q)→ H.support,(∏b,|H (word b).val|)*(D*R^(2*q)) := by
        apply Finset.sum_le_sum
        intro word _
        rw [abs_mul,Finset.abs_prod]
        exact mul_le_mul_of_nonneg_left (hword word) (Finset.prod_nonneg (fun b _=>abs_nonneg _))
      _=_:=by rw [←Finset.sum_mul,sum_absolute_original_words_eq_L1_power]
  have hn : (∫v : Fin m→ Fin d→ℝ,‖rawRootPairCombination H γ M v‖^(2*q) ∂gaussianSample d m) ≤
      (∫v : Fin m→ Fin d→ℝ,(rawRootPairCombination H γ M v^(2*q)).trace ∂gaussianSample d m) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v=>pow_nonneg (norm_nonneg _) _))
      (IsPolyFn.trace_pow (rawRootPairCombination_isPolyFn H γ M) (2*q)).integrable
      (Filter.Eventually.of_forall (fun v=>norm_even_le_symmetric_trace
        (rawRootPairCombination_isSymm H γ M v) hq))
  have hcoef:=rawRootPair_source_scale_le_target N Dv q hA
  have hradius : 0 ≤ rawRootPairGaussianTraceRadius:=rawRootPairGaussianTraceRadius_pos.le
  calc
    _ ≤ (finiteCoefficientL1 H)^(2*q)*(D*R^(2*q)):=hn.trans ((le_abs_self _).trans habs)
    _ ≤ A^(2*q)*(D*R^(2*q)):=mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (finiteCoefficientL1_nonneg _) hH.2.2 _) hC
    _=D*(rawRootPairGaussianTraceRadius*(A*3^(3*Dv)*((q : ℝ)*(Dv : ℝ))^2))^(2*q):=by
      dsimp only [R]
      simp only [mul_pow]
      ring
    _ ≤ D*(rawRootPairGaussianTraceRadius*
        coefficientMomentFactor (rawCoefficientBudget N A) (q : ℝ) (rawVertexBudget N Dv))^(2*q) := by
      apply mul_le_mul_of_nonneg_left _ (zpow_nonneg (Nat.cast_nonneg d) _)
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_left hcoef hradius
    _=_:=by
      dsimp only [D,rawRootPairOriginalNoise]
      rw [rawRootPair_dimension_scale d q (by omega)]
      rw [show rawRootPairGaussianTraceRadius*((d : ℝ)^(-1/2 : ℝ)*
          coefficientMomentFactor (rawCoefficientBudget N A) (q : ℝ) (rawVertexBudget N Dv))=
        (d : ℝ)^(-1/2 : ℝ)*(rawRootPairGaussianTraceRadius*
          coefficientMomentFactor (rawCoefficientBudget N A) (q : ℝ) (rawVertexBudget N Dv)) by ring,mul_pow]
      ring

/-- The actual root-pair branch uses only one eighth of the inverse-square
failure budget, including zero source radius and the padded cap-2 case. -/
theorem eventually_rawRootPairCombination_failure_le (ε k : ℝ) (hk : 0 ≤ k) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv M : ℕ) (A : ℝ),
      (H∈horizontalSpace ∧ (∀τ∈H.support,τ.toShape.vertexCount ≤ Dv) ∧ finiteCoefficientL1 H ≤ A) → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      M ≤ MPInverse.mpLongInverseCap k d N →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | ¬QFBound (rawRootPairCombination H γ M v)
        ((4*rawRootPairGaussianTraceRadius)*rawRootPairOriginalNoise d (sharpenedTraceOrder ε d) N Dv A)} ≤
          ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
  filter_upwards [eventually_rawRootPairCombination_norm_moment ε k hk,
    HorizontalSourceMoments.eventually_sharpened_source_Markov_ratio ε,
    eventually_sharpenedTraceOrder ε]
    with d hs hr hq H N Dv M A hH hA hbudget hM m γ hm hcal hγ hγ1
  have hnoise : 0 ≤ rawRootPairOriginalNoise d (sharpenedTraceOrder ε d) N Dv A := by
    unfold rawRootPairOriginalNoise
    apply mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    exact coefficientMomentFactor_nonneg (by unfold rawCoefficientBudget;positivity) _
  have hp:=HorizontalSourceMoments.qfBound_failure_le_quarter_moment_radius
    (fun v : Fin m→ Fin d→ℝ=>rawRootPairCombination H γ M v)
    (rawRootPairCombination_isPolyFn H γ M) (rawRootPairCombination_isSymm H γ M)
    (show 0 < 2*sharpenedTraceOrder ε d by have hh:=hq.2.1;omega)
    (mul_nonneg rawRootPairGaussianTraceRadius_pos.le hnoise)
    (hs H N Dv M A hH hA hbudget hM m γ hm hcal hγ hγ1)
  simpa only [mul_assoc] using hp.trans (ENNReal.ofReal_le_ofReal hr)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval

end
