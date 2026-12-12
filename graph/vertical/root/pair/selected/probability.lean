import graph.vertical.root.pair.selected.response
import graph.offdiag.lift

open Matrix MeasureTheory Polynomial Filter Topology
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Selected
open InitialWrapHermite OriginalEstimatesProof CompressedLiftGram
open MPInverse FixedSourceWalk FreeInterval HorizontalMPEvolution
open HorizontalSpaceSupport EllipsoidFitting.Quantitative TerminalEnumeration
open ProperRecursion HorizontalChainMoments InitialRootedWick
variable {K d m : ℕ}

 theorem sectorSampleWeight_isPolyFn (τ : FramedShape) (k : Fin 3) (a : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => sectorSampleWeight τ k v a) := by
  simp only [sectorSampleWeight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply IsPolyFn.sum
  intro S _
  apply IsPolyFn.mul
  · exact IsPolyFn.sum Finset.univ (fun C _ =>
      (VerticalRootPairSampleWick.termProduct_isPolyFn τ k S C).smul _)
  · exact IsPolyFn.const _

 theorem sectorCollision_isPolyFn (τ : FramedShape) (k : Fin 3) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => sectorCollision τ k v i j) := by
  simp only [sectorCollision, offdiagLift_eq_sum, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, offdiagFeature, offdiagProjection_apply, SeedAlgebra.seedOffDiag,
    vecMulVec_apply]
  by_cases hij : i=j
  · simp only [hij, ite_true, mul_zero, Finset.sum_const_zero]
    exact IsPolyFn.const 0
  · simp only [ite_eq_right hij]
    exact IsPolyFn.sum Finset.univ (fun a _ =>
      (sectorSampleWeight_isPolyFn τ k a).mul ((IsPolyFn.coord a i).mul (IsPolyFn.coord a j)))

 theorem sectorCollision_isSymm (τ : FramedShape) (k : Fin 3)
    (v : Fin m → Fin d → ℝ) : (sectorCollision τ k v).IsSymm :=
  offdiagLift_isSymm v _

 theorem sectorRawResponse_isPolyFn (τ : FramedShape) (k : Fin 3) (γ : ℝ) (M : ℕ)
    (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => sectorRawResponse τ k γ M v i j) := by
  simp only [sectorRawResponse, sectorPolynomialResponse, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact IsPolyFn.sum Finset.univ (fun r _ =>
    (offdiagLiftConstraint_aeval_isPolyFn (sectorCollision_isPolyFn (FramedShape.stem r.val τ.wrap) k)
      (rawMPPrimitivePolynomial γ (M-r.val)) i j).smul _)

 theorem sectorRawResponse_isSymm (τ : FramedShape) (k : Fin 3) (γ : ℝ) (M : ℕ)
    (v : Fin m → Fin d → ℝ) : (sectorRawResponse τ k γ M v).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [sectorRawResponse, sectorPolynomialResponse, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [(offdiagLiftConstraint_aeval_isSymm_apply v
    (sectorCollision_isSymm (FramedShape.stem r.val τ.wrap) k v)
      (rawMPPrimitivePolynomial γ (M-r.val))).apply]

 theorem sectorRawResponse_trace_isPolyFn (σ : Fin K → FramedShape)
    (κ : Fin K → Fin 3) (γ : ℝ) (M : ℕ) (hK : 0 < K) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      (List.ofFn (fun b => sectorRawResponse (σ b) (κ b) γ M v)).prod.trace) := by
  have hh : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      ∑r : Fin K → Fin (M+1), (∏b, (-1 : ℝ)^(r b).val) *
        (List.ofFn (fun b => sectorPolynomialResponse (stemFamily σ (fun b => (r b).val) b)
          (κ b) (rawMPPrimitivePolynomial γ (M-(r b).val)) v)).prod.trace) :=
    IsPolyFn.sum Finset.univ (fun r _ =>
      (sectorPolynomial_trace_isPolyFn (stemFamily σ (fun b => (r b).val)) κ
        (fun b => rawMPPrimitivePolynomial γ (M-(r b).val)) hK).smul _)
  convert hh using 1
  funext v
  exact sectorRawResponse_trace_eq_sum σ κ γ M v

/-- An actual fixed selector, unchanged throughout the source-depth and
response-walk resummation. -/
noncomputable def selectedRawResponse (σ : FramedShape) (a : Fin 3 → ℝ) (γ : ℝ)
    (M : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑k : Fin 3, a k • sectorRawResponse σ k γ M v

 theorem selectedRawResponse_isPolyFn (σ : FramedShape) (a : Fin 3 → ℝ) (γ : ℝ)
    (M : ℕ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => selectedRawResponse σ a γ M v i j) := by
  simp only [selectedRawResponse, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact IsPolyFn.sum Finset.univ (fun k _ => (sectorRawResponse_isPolyFn σ k γ M i j).smul _)

 theorem selectedRawResponse_isSymm (σ : FramedShape) (a : Fin 3 → ℝ) (γ : ℝ)
    (M : ℕ) (v : Fin m → Fin d → ℝ) : (selectedRawResponse σ a γ M v).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [selectedRawResponse, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [(sectorRawResponse_isSymm σ k γ M v).apply]

/-- The selector multiplies only the original physical-sector address.
It does not change a numerical fiber, a path gate, or a Wick involution. -/
 theorem integral_selectedRawResponse_trace_eq_weightedTerminal
    (σ : Fin K → FramedShape) (a : Fin K → Fin 3 → ℝ)
    (hσ : ∀b, ProperHorizontalShape (σ b)) (γ : ℝ) (M : ℕ)
    (hK : 0 < K) (hd : 0 < d) (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∫v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => selectedRawResponse (σ b) (a b) γ M v)).prod.trace
        ∂gaussianSample d m) =
      ∑κ : Fin K → Fin 3, (∏b, a b (κ b)) *
        terminalHitResummedGaussianMass σ κ nextIndex d m γ M := by
  simp only [selectedRawResponse]
  simp_rw [matrixProduct_sum, Matrix.trace_sum, matrixProduct_smul, Matrix.trace_smul,
    smul_eq_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    apply Finset.sum_congr rfl
    intro κ _
    rw [integral_sectorRawResponse_trace_eq_terminalMass σ κ hσ γ M hK hd hcal]
  · intro κ _
    exact ((sectorRawResponse_trace_isPolyFn σ κ γ M hK).smul _).integrable

 theorem integral_selectedRawResponse_trace_abs_le
    {q M d m : ℕ} (σ : Fin (2*q) → FramedShape) (a : Fin (2*q) → Fin 3 → ℝ)
    (ha : ∀b k, |a b k| ≤ 1) (hσ : ∀b, ProperHorizontalShape (σ b))
    (hq : 0 < q) (Dv : ℕ) (hDv : ∀b, (σ b).toShape.vertexCount ≤ Dv)
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hroom : 4*(2*q)*M ≤ d)
    (hsmall : ∀n ≤ 2*(2*q)*M,
      9800*(rankMetadataPool (2*q) n M Dv : ℝ)^3/(d : ℝ) ≤ 1/2)
    (hexcess : (2 : ℝ)^2119*(terminalExcessPool (∑b, (σ b).squares) q
      (2*((∑b, (σ b).squares)+6*q+4*q*M)+1))^292/(d : ℝ) ≤ 1/2) :
    |∫v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => selectedRawResponse (σ b) (a b) γ M v)).prod.trace
        ∂gaussianSample d m| ≤
      (d : ℝ)^((1 : ℤ)-(q : ℤ)) *
        (rawRootPairGaussianTraceRadius*3^(3*Dv)*((q : ℝ)*(Dv : ℝ))^2)^(2*q) := by
  rw [integral_selectedRawResponse_trace_eq_weightedTerminal σ a hσ γ M (by omega)
    (by omega) hcal]
  calc
    _ ≤ ∑κ : Fin (2*q) → Fin 3,
        |(∏b, a b (κ b)) * terminalHitResummedGaussianMass σ κ nextIndex d m γ M| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑κ : Fin (2*q) → Fin 3,
        |terminalHitResummedGaussianMass σ κ nextIndex d m γ M| := by
      apply Finset.sum_le_sum
      intro κ _
      rw [abs_mul, Finset.abs_prod]
      have hp : (∏b, |a b (κ b)|) ≤ 1 :=
        Finset.prod_le_one₀ (fun b _ => abs_nonneg _) (fun b _ => ha b (κ b))
      exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans_eq (one_mul _)
    _ ≤ ∑_κ : Fin (2*q) → Fin 3,
        (d : ℝ)^((1 : ℤ)-(q : ℤ)) *
          (coupledRawPrimitiveGeometricRadius*(2 : ℝ)^174*3^(3*Dv)*
            ((q : ℝ)*(Dv : ℝ))^2)^(2*q) :=
      Finset.sum_le_sum (fun κ _ => terminalHitResummedGaussianMass_abs_le_original_vertex_budget
        σ κ hσ hq Dv hDv hd hm hcal hγ hγ1 hroom hsmall hexcess)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      unfold rawRootPairGaussianTraceRadius
      rw [show (3*coupledRawPrimitiveGeometricRadius*(2 : ℝ)^174*3^(3*Dv)*
          ((q : ℝ)*(Dv : ℝ))^2) =
        3*(coupledRawPrimitiveGeometricRadius*(2 : ℝ)^174*3^(3*Dv)*
          ((q : ℝ)*(Dv : ℝ))^2) by ring]
      rw [mul_pow (3 : ℝ)
        (coupledRawPrimitiveGeometricRadius*(2 : ℝ)^174*3^(3*Dv)*
          ((q : ℝ)*(Dv : ℝ))^2) (2*q)]
      ring

theorem eventually_integral_selectedRawResponse_trace_abs_le_le_longCap
    (ε k : ℝ) (hk : 0 ≤ k) (a : Fin 3 → ℝ) (ha : ∀k, |a k| ≤ 1) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv M : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ) ≤ Real.log (d : ℝ) →
      M ≤ mpLongInverseCap k d N →
      ∀σ : Fin (2*sharpenedTraceOrder ε d)→ FramedShape,
      (∀b,ProperHorizontalShape (σ b)) →
      (∀b,(σ b).toShape.vertexCount ≤ Dv) →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4 ≤ γ → γ ≤ 3/4 →
      |∫v : Fin m→ Fin d→ℝ,
        (List.ofFn (fun b=>selectedRawResponse (σ b) a γ M v)).prod.trace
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
  apply integral_selectedRawResponse_trace_abs_le σ (fun _ => a) (fun _ => ha) hσ hq.2.1 Dv hDv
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

noncomputable def selectedRawCombination (H : FramedCombination) (a : Fin 3 → ℝ)
    (γ : ℝ) (M : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑τ∈H.support, H τ • selectedRawResponse τ a γ M v

 theorem selectedRawCombination_isPolyFn (H : FramedCombination) (a : Fin 3 → ℝ)
    (γ : ℝ) (M : ℕ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => selectedRawCombination H a γ M v i j) := by
  simp only [selectedRawCombination, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact IsPolyFn.sum H.support (fun τ _ => (selectedRawResponse_isPolyFn τ a γ M i j).smul _)

 theorem selectedRawCombination_isSymm (H : FramedCombination) (a : Fin 3 → ℝ)
    (γ : ℝ) (M : ℕ) (v : Fin m → Fin d → ℝ) : (selectedRawCombination H a γ M v).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [selectedRawCombination, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun τ _ => congrArg (fun x : ℝ => H τ*x)
    ((selectedRawResponse_isSymm τ a γ M v).apply i j))

private theorem selected_dimension_scale (d q : ℕ) (hd : 0 < d) :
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
theorem eventually_selectedRawCombination_norm_moment_source (ε k : ℝ) (hk : 0 ≤ k) (a : Fin 3 → ℝ) (ha : ∀k, |a k| ≤ 1) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv M : ℕ) (A : ℝ),
      (H∈horizontalSpace ∧ (∀τ∈H.support,τ.toShape.vertexCount ≤ Dv) ∧ finiteCoefficientL1 H ≤ A) → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      M ≤ MPInverse.mpLongInverseCap k d N →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4 ≤ γ → γ ≤ 3/4 →
      (∫v : Fin m→ Fin d→ℝ,‖selectedRawCombination H a γ M v‖^(2*sharpenedTraceOrder ε d)
        ∂gaussianSample d m) ≤
        (d : ℝ)*(rawRootPairGaussianTraceRadius*
          ((d : ℝ)^(-1/2 : ℝ)*A*3^(3*Dv)*
            ((sharpenedTraceOrder ε d : ℝ)*(Dv : ℝ))^2))^(2*sharpenedTraceOrder ε d) := by
  filter_upwards [eventually_integral_selectedRawResponse_trace_abs_le_le_longCap ε k hk a ha,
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
        (List.ofFn (fun b=>selectedRawResponse (word b).val a γ M v)).prod.trace
          ∂gaussianSample d m| ≤ D*R^(2*q) :=
    hs N Dv M hbudget hM (fun b=>(word b).val)
      (fun b=>horizontalSpace_support hH.1 _ (word b).property)
      (fun b=>hH.2.1 _ (word b).property) m γ hm hcal hγ hγ1
  have he (v : Fin m→ Fin d→ℝ) : selectedRawCombination H a γ M v=
      ∑τ : H.support,H τ.val • selectedRawResponse τ.val a γ M v :=
    (Finset.sum_coe_sort H.support (fun τ=>H τ • selectedRawResponse τ a γ M v)).symm
  have habs : |∫v : Fin m→ Fin d→ℝ,(selectedRawCombination H a γ M v^(2*q)).trace
      ∂gaussianSample d m| ≤ (finiteCoefficientL1 H)^(2*q)*(D*R^(2*q)) := by
    simp_rw [he]
    rw [integral_finite_sum_trace_pow_eq_words (fun τ : H.support=>H τ.val)
      (fun τ v=>selectedRawResponse τ.val a γ M v)
      (fun τ=>selectedRawResponse_isPolyFn τ.val a γ M) (2*q)]
    calc
      _ ≤ ∑word : Fin (2*q)→ H.support,|(∏b,H (word b).val)*
          ∫v : Fin m→ Fin d→ℝ,(List.ofFn (fun b=>selectedRawResponse (word b).val a γ M v)).prod.trace
            ∂gaussianSample d m|:=Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑word : Fin (2*q)→ H.support,(∏b,|H (word b).val|)*(D*R^(2*q)) := by
        apply Finset.sum_le_sum
        intro word _
        rw [abs_mul,Finset.abs_prod]
        exact mul_le_mul_of_nonneg_left (hword word) (Finset.prod_nonneg (fun b _=>abs_nonneg _))
      _=_:=by rw [←Finset.sum_mul,sum_absolute_original_words_eq_L1_power]
  have hn : (∫v : Fin m→ Fin d→ℝ,‖selectedRawCombination H a γ M v‖^(2*q) ∂gaussianSample d m) ≤
      (∫v : Fin m→ Fin d→ℝ,(selectedRawCombination H a γ M v^(2*q)).trace ∂gaussianSample d m) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v=>pow_nonneg (norm_nonneg _) _))
      (IsPolyFn.trace_pow (selectedRawCombination_isPolyFn H a γ M) (2*q)).integrable
      (Filter.Eventually.of_forall (fun v=>norm_even_le_symmetric_trace
        (selectedRawCombination_isSymm H a γ M v) hq))
  calc
    _ ≤ (finiteCoefficientL1 H)^(2*q)*(D*R^(2*q)) := hn.trans ((le_abs_self _).trans habs)
    _ ≤ A^(2*q)*(D*R^(2*q)) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (finiteCoefficientL1_nonneg _) hH.2.2 _) hC
    _ = D*(rawRootPairGaussianTraceRadius*(A*3^(3*Dv)*((q : ℝ)*(Dv : ℝ))^2))^(2*q) := by
      dsimp only [R]
      simp only [mul_pow]
      ring
    _ = _ := by
      dsimp only [D]
      rw [selected_dimension_scale d q (by omega)]
      simp only [mul_pow]
      ring

theorem eventually_selectedRawCombination_norm_moment (ε k : ℝ) (hk : 0 ≤ k) (a : Fin 3 → ℝ) (ha : ∀k, |a k| ≤ 1) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv M : ℕ) (A : ℝ),
      (H∈horizontalSpace ∧ (∀τ∈H.support,τ.toShape.vertexCount ≤ Dv) ∧ finiteCoefficientL1 H ≤ A) → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      M ≤ MPInverse.mpLongInverseCap k d N →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4 ≤ γ → γ ≤ 3/4 →
      (∫v : Fin m→ Fin d→ℝ,‖selectedRawCombination H a γ M v‖^(2*sharpenedTraceOrder ε d)
        ∂gaussianSample d m) ≤
        (d : ℝ)*(rawRootPairGaussianTraceRadius*
          rawRootPairOriginalNoise d (sharpenedTraceOrder ε d) N Dv A)^(2*sharpenedTraceOrder ε d) := by
  filter_upwards [eventually_integral_selectedRawResponse_trace_abs_le_le_longCap ε k hk a ha,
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
        (List.ofFn (fun b=>selectedRawResponse (word b).val a γ M v)).prod.trace
          ∂gaussianSample d m| ≤ D*R^(2*q) :=
    hs N Dv M hbudget hM (fun b=>(word b).val)
      (fun b=>horizontalSpace_support hH.1 _ (word b).property)
      (fun b=>hH.2.1 _ (word b).property) m γ hm hcal hγ hγ1
  have he (v : Fin m→ Fin d→ℝ) : selectedRawCombination H a γ M v=
      ∑τ : H.support,H τ.val • selectedRawResponse τ.val a γ M v :=
    (Finset.sum_coe_sort H.support (fun τ=>H τ • selectedRawResponse τ a γ M v)).symm
  have habs : |∫v : Fin m→ Fin d→ℝ,(selectedRawCombination H a γ M v^(2*q)).trace
      ∂gaussianSample d m| ≤ (finiteCoefficientL1 H)^(2*q)*(D*R^(2*q)) := by
    simp_rw [he]
    rw [integral_finite_sum_trace_pow_eq_words (fun τ : H.support=>H τ.val)
      (fun τ v=>selectedRawResponse τ.val a γ M v)
      (fun τ=>selectedRawResponse_isPolyFn τ.val a γ M) (2*q)]
    calc
      _ ≤ ∑word : Fin (2*q)→ H.support,|(∏b,H (word b).val)*
          ∫v : Fin m→ Fin d→ℝ,(List.ofFn (fun b=>selectedRawResponse (word b).val a γ M v)).prod.trace
            ∂gaussianSample d m|:=Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑word : Fin (2*q)→ H.support,(∏b,|H (word b).val|)*(D*R^(2*q)) := by
        apply Finset.sum_le_sum
        intro word _
        rw [abs_mul,Finset.abs_prod]
        exact mul_le_mul_of_nonneg_left (hword word) (Finset.prod_nonneg (fun b _=>abs_nonneg _))
      _=_:=by rw [←Finset.sum_mul,sum_absolute_original_words_eq_L1_power]
  have hn : (∫v : Fin m→ Fin d→ℝ,‖selectedRawCombination H a γ M v‖^(2*q) ∂gaussianSample d m) ≤
      (∫v : Fin m→ Fin d→ℝ,(selectedRawCombination H a γ M v^(2*q)).trace ∂gaussianSample d m) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v=>pow_nonneg (norm_nonneg _) _))
      (IsPolyFn.trace_pow (selectedRawCombination_isPolyFn H a γ M) (2*q)).integrable
      (Filter.Eventually.of_forall (fun v=>norm_even_le_symmetric_trace
        (selectedRawCombination_isSymm H a γ M v) hq))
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
      rw [selected_dimension_scale d q (by omega)]
      rw [show rawRootPairGaussianTraceRadius*((d : ℝ)^(-1/2 : ℝ)*
          coefficientMomentFactor (rawCoefficientBudget N A) (q : ℝ) (rawVertexBudget N Dv))=
        (d : ℝ)^(-1/2 : ℝ)*(rawRootPairGaussianTraceRadius*
          coefficientMomentFactor (rawCoefficientBudget N A) (q : ℝ) (rawVertexBudget N Dv)) by ring,mul_pow]
      ring

/-- The actual root-pair branch uses only one eighth of the inverse-square
failure budget, including zero source radius and the padded cap-2 case. -/
theorem eventually_selectedRawCombination_failure_le (ε k : ℝ) (hk : 0 ≤ k) (a : Fin 3 → ℝ) (ha : ∀k, |a k| ≤ 1) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv M : ℕ) (A : ℝ),
      (H∈horizontalSpace ∧ (∀τ∈H.support,τ.toShape.vertexCount ≤ Dv) ∧ finiteCoefficientL1 H ≤ A) → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      M ≤ MPInverse.mpLongInverseCap k d N →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | ¬QFBound (selectedRawCombination H a γ M v)
        ((4*rawRootPairGaussianTraceRadius)*rawRootPairOriginalNoise d (sharpenedTraceOrder ε d) N Dv A)} ≤
          ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
  filter_upwards [eventually_selectedRawCombination_norm_moment ε k hk a ha,
    HorizontalSourceMoments.eventually_sharpened_source_Markov_ratio ε,
    eventually_sharpenedTraceOrder ε]
    with d hs hr hq H N Dv M A hH hA hbudget hM m γ hm hcal hγ hγ1
  have hnoise : 0 ≤ rawRootPairOriginalNoise d (sharpenedTraceOrder ε d) N Dv A := by
    unfold rawRootPairOriginalNoise
    apply mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    exact coefficientMomentFactor_nonneg (by unfold rawCoefficientBudget;positivity) _
  have hp:=HorizontalSourceMoments.qfBound_failure_le_quarter_moment_radius
    (fun v : Fin m→ Fin d→ℝ=>selectedRawCombination H a γ M v)
    (selectedRawCombination_isPolyFn H a γ M) (selectedRawCombination_isSymm H a γ M)
    (show 0 < 2*sharpenedTraceOrder ε d by have hh:=hq.2.1;omega)
    (mul_nonneg rawRootPairGaussianTraceRadius_pos.le hnoise)
    (hs H N Dv M A hH hA hbudget hM m γ hm hcal hγ hγ1)
  simpa only [mul_assoc] using hp.trans (ENNReal.ofReal_le_ofReal hr)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.Selected
