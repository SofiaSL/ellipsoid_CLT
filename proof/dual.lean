import proof.common
import proof.ridge.fourth_moment
import proof.ridge.dual_gap
import proof.mixed_seed
import proof.seed.energy
import graph.original.rates
import graph.seed.leaf_bridge
import graph.projected.identity_source_feedback_probability
import graph.wishart.projected_identity_event
import linalg.duality

/-!
# Remaining dual-side estimates

This file separates the negative-side input from the three MP comparison
obligations. `OriginalGraphEstimates` and its rate record are PARAMETERS here.

The scalar trace of `calR` is derived from the seed estimate below. The genuine
new operator-gap problem is the FULL matrix `traceFreeIdentity`, not its
coordinate diagonal. The existing rotation-invariant diagonal moments and an
O(1) Frobenius bound permit a rank-one spectral spike, so neither may be used
as a substitute for a shrinking operator-norm estimate.

All dual-side leaves in this module are proved. The graph estimate and rate
records remain parameters.
-/

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold
open Quantitative ProperRecursion VerticalRawEvaluation
open ProjectedIdentityRotation

variable {ε : ℝ} {slack margin : ℕ → ℝ}

noncomputable def calibratedDualHorizontal (P : CalibratedWitness ε slack margin) (d : ℕ)
    (v : Fin (P.samplePlus d) → Fin d → ℝ) : Mat d :=
  dualHorizontalMatrix v (P.coefficients d) (P.dualCoefficients d)
    (P.degree d) (P.arity d) (P.size d)

noncomputable def calibratedDualZ (P : CalibratedWitness ε slack margin) (d : ℕ)
    (v : Fin (P.samplePlus d) → Fin d → ℝ) : Mat d :=
  dualZ v (P.aspectPlus d) (P.constant d) (calibratedDualHorizontal P d v)





structure CalibratedDualBounds {ε : ℝ} (P : CalibratedWitness ε slack margin) where
  gapRadius : ℕ → ℝ
  gap_small : gapRadius =o[atTop] slack
  gap : Tendsto (fun d => gaussianSample d (P.samplePlus d)
    {v | ¬ QFBound (projPerp v 1) (gapRadius d)}) atTop (𝓝 0)
  objective : Tendsto (fun d => gaussianSample d (P.samplePlus d) {v | ¬ (
    (1 - slack d / 10000) * d / dualRatio (P.aspectPlus d) ≤
      frobInner (calR v) (calR v) ∧
    |(calR v).trace| ≤ slack d / 10000 * d ∧
    |(dualZ v (P.aspectPlus d) (P.constant d)
      (dualHorizontalMatrix v (P.coefficients d) (P.dualCoefficients d)
        (P.degree d) (P.arity d) (P.size d))).trace| ≤ slack d / 10000 * d ∧
    |frobInner (dualZ v (P.aspectPlus d) (P.constant d)
      (dualHorizontalMatrix v (P.coefficients d) (P.dualCoefficients d)
        (P.degree d) (P.arity d) (P.size d))) (calR v)| ≤ slack d / 10000 * d)})
    atTop (𝓝 0)

/-- The seed graph is exactly traceless. Hence the trace marginal of the
actual rational inverse seed follows from its WHOLE matrix approximation;
no additional independent concentration theorem is needed. -/
theorem scaffold_abs_trace_calR_le_seed_error {d m N : ℕ} {z r : ℝ}
    (v : Fin m → Fin d → ℝ)
    (h : QFBound (rawSeedLeading v z N-calR v) r) :
    |(calR v).trace| ≤ (d : ℝ)*r := by
  have hh:=MiddleTailSourceVariance.abs_trace_le_of_qfBound h
  simpa only [Matrix.trace_sub,SeedAlgebra.rawSeedLeading_trace_eq_zero,
    zero_sub,abs_neg] using hh

/-- Projection orthogonality identifies the trace of the actual projected
identity with its squared Frobenius norm. -/
theorem scaffold_projected_identity_trace_eq_frob {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (hM : IsUnit (gramMatrix v).det) :
    (projPerp v (1 : Mat d)).trace =
      frobInner (projPerp v (1 : Mat d)) (projPerp v (1 : Mat d)) := by
  have ho:=frobInner_projS_projPerp v hM (1 : Mat d) (1 : Mat d)
  have he:=congrArg (fun X : Mat d=>frobInner X (projPerp v (1 : Mat d)))
    (projS_add_projPerp v (1 : Mat d))
  rw [frobInner_add_left,ho,zero_add,frobInner_one_left] at he
  exact he.symm

/-- Restore the scalar identity component on the literal invariant gate.
Only that scalar is bounded by 4096/d; no operator contraction is assumed. -/
theorem scaffold_full_projection_qfBound_of_truncated {d m : ℕ}
    (hm : m≠0) (v : Fin m → Fin d → ℝ) (hg : identityTruncationGood v)
    {r : ℝ} (ht : QFBound (truncatedTraceFreeIdentity v) r) :
    QFBound (projPerp v (1 : Mat d)) (r+4096/(d : ℝ)) := by
  have htrace:=scaffold_projected_identity_trace_eq_frob v hg.1
  have htrace0 : 0 ≤ (projPerp v (1 : Mat d)).trace := by
    rw [htrace]
    exact frobInner_self_nonneg _
  have htraceBound : (projPerp v (1 : Mat d)).trace ≤ 4096 :=
    htrace.trans_le ((WishartProjection.frob_projected_identity_le_wishartStatistic
      hm v hg.1).trans hg.2)
  have hc : |(projPerp v (1 : Mat d)).trace/(d : ℝ)| ≤ 4096/(d : ℝ) := by
    rw [abs_of_nonneg (div_nonneg htrace0 (Nat.cast_nonneg d))]
    exact div_le_div_of_nonneg_right htraceBound (Nat.cast_nonneg d)
  have hscalar : QFBound
      (((projPerp v (1 : Mat d)).trace/(d : ℝ)) • (1 : Mat d)) (4096/(d : ℝ)) := by
    refine ⟨Matrix.isSymm_one.smul _,?_⟩
    intro x
    have hx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
    rw [smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul,abs_mul,abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right hc hx
  have ht' : QFBound (traceFreeIdentity v) r := by
    simpa only [truncatedTraceFreeIdentity_eq_of_good v hg] using ht
  simpa only [traceFreeIdentity,sub_add_cancel] using ht'.add hscalar


/-- D2: remove the invariant truncation and restore the scalar identity
with radius r+4096/d. The checked offdiagonal MP event supplies Gram
invertibility; its failure and the Wishart failure are both paid explicitly.
The truncation gate and the supplied operator-gap estimate stay unchanged. -/
theorem calibrated_projection_gap_at_scale (P : CalibratedWitness ε slack margin)
    (hdim : (fun d : ℕ => 1/(d : ℝ)) =o[atTop] slack)
    (r : ℕ→ℝ) (_hr : ∀ᶠ d : ℕ in atTop,0 ≤ r d)
    (hsmall : r =o[atTop] slack)
    (hfailure : Tendsto (fun d=>gaussianSample d (P.samplePlus d)
      {v | ¬QFBound (truncatedTraceFreeIdentity v) (r d)}) atTop (𝓝 0)) :
    ∃ Rgap : ℕ→ℝ,Rgap =o[atTop] slack ∧
      Tendsto (fun d=>gaussianSample d (P.samplePlus d)
        {v | ¬QFBound (projPerp v 1) (Rgap d)}) atTop (𝓝 0) := by
  let Rgap : ℕ→ℝ := fun d=>r d+4096/(d : ℝ)
  have hinc : (fun d : ℕ=>4096/(d : ℝ)) =o[atTop] slack := by
    simpa only [div_eq_mul_inv,one_mul] using
      hdim.const_mul_left (4096 : ℝ)
  refine ⟨Rgap,by simpa only [Rgap,Pi.add_apply] using hsmall.add hinc,?_⟩
  have hbase : Tendsto (fun d : ℕ=>1/(d : ℝ)^2) atTop (𝓝 0) :=
    (inverse_square_isLittleO_slack ε).trans_tendsto (tendsto_sharpenedSlack ε)
  have hzero : Tendsto (fun d : ℕ=>ENNReal.ofReal (1/(d : ℝ)^2)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hbase
  have hsum : Tendsto (fun d=>gaussianSample d (P.samplePlus d)
      {v | ¬QFBound (truncatedTraceFreeIdentity v) (r d)}+
        ENNReal.ofReal (1/(d : ℝ)^2)) atTop (𝓝 0) := by
    simpa only [add_zero] using hfailure.add hzero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall (fun _=>zero_le))
  filter_upwards [CompressedLiftGram.eventually_offdiagGram_window_failure_le,
    P.eventually_scalar_parameters,eventually_ge_atTop (1 : ℕ)] with d hwindow hs hd
  let s:=P.samplePlus d
  let γ:=P.aspectPlus d
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hγ0 : 1/4 ≤ γ := by
    have hh : 1/2 < γ := hs.2.2.1.1
    linarith only [hh]
  have hγ1 : γ ≤ 3/4 := hs.2.2.1.2
  have hcal : 2*((s : ℝ)/(d : ℝ)^2)=γ := by
    change 2*((P.samplePlus d : ℝ)/(d : ℝ)^2)=aspect d (P.samplePlus d)
    unfold aspect
    ring
  have hsample : (d : ℝ)^2/8 ≤ (s : ℝ) := by
    have hh : (1/8 : ℝ) ≤ (s : ℝ)/(d : ℝ)^2 := by linarith only [hcal,hγ0]
    have hl:=(le_div_iff₀ (sq_pos_of_ne_zero hdR.ne')).mp hh
    nlinarith only [hl]
  have hm : s≠0 := by
    have hp : (0 : ℝ)< s :=
      lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hdR.ne') (by norm_num)) hsample
    exact_mod_cast hp.ne'
  let F : Set (Fin s → Fin d → ℝ):={v | ¬QFBound (truncatedTraceFreeIdentity v) (r d)}
  let G : Set (Fin s → Fin d → ℝ):={v | ¬QFBound
    (CompressedLiftGram.offdiagGram v-(1+γ) • (1 : Mat s))
    (2*Real.sqrt γ*(1001/1000 : ℝ))}
  let W : Set (Fin s → Fin d → ℝ):={v | 4096 < WishartProjection.wishartStatistic v}
  have hsub : {v : Fin s → Fin d → ℝ | ¬QFBound (projPerp v 1) (Rgap d)} ⊆
      F ∪ (G ∪ W) := by
    intro v hv
    by_cases hF : QFBound (truncatedTraceFreeIdentity v) (r d)
    · by_cases hG : QFBound (CompressedLiftGram.offdiagGram v-(1+γ) • (1 : Mat s))
          (2*Real.sqrt γ*(1001/1000 : ℝ))
      · by_cases hW : WishartProjection.wishartStatistic v ≤ 4096
        · exact False.elim (hv (scaffold_full_projection_qfBound_of_truncated hm v
            ⟨(GramRankOne.gramMatrix_inverse_of_offdiag_window v hγ0 hγ1 hG).1,hW⟩ hF))
        · exact Or.inr (Or.inr (lt_of_not_ge hW))
      · exact Or.inr (Or.inl hG)
    · exact Or.inl hF
  have hGfail : gaussianSample d s G ≤ ENNReal.ofReal (1/(4*(d : ℝ)^2)) :=
    hwindow s γ hcal hγ0 hγ1
  have hWfail : gaussianSample d s W ≤ ENNReal.ofReal (1/(128*(d : ℝ)^2)) :=
    WishartProjection.wishartStatistic_tail_le hdpos hsample
  have hbudget : ENNReal.ofReal (1/(4*(d : ℝ)^2))+
      ENNReal.ofReal (1/(128*(d : ℝ)^2)) ≤ ENNReal.ofReal (1/(d : ℝ)^2) := by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (33/128 : ℝ)/(d : ℝ)^2 := by field_simp [hdR.ne']; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num : (33/128 : ℝ)≤1)
        (sq_nonneg (d : ℝ))
  calc
    _ ≤ gaussianSample d s F+(gaussianSample d s G+gaussianSample d s W) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add (le_refl _) (measure_union_le _ _)))
    _ ≤ gaussianSample d s F+(ENNReal.ofReal (1/(4*(d : ℝ)^2))+
        ENNReal.ofReal (1/(128*(d : ℝ)^2))) :=
      add_le_add (le_refl _) (add_le_add hGfail hWfail)
    _ ≤ _ := add_le_add (le_refl _) hbudget



/-- The actual horizontal matrix has a quadratic-degree operator radius
with vanishing failure probability. Taking the absolute horizon radius
allows the existing construction-control theorem to be used without a
sign assumption on its stored radius. -/
theorem calibrated_horizontal_of_control (P : CalibratedWitness ε slack margin)
    (CD : ConstructionControl ε P.samplePlus P.degree P.size P.aspectPlus P.dualCoefficients slack margin) :
    ∃ B : ℝ,1 ≤ B ∧ Tendsto (fun d=>gaussianSample d (P.samplePlus d)
      {v | ¬QFBound (calibratedDualHorizontal P d v) (B*(P.degree d : ℝ)^2)})
      atTop (𝓝 0) := by
  let e : ℕ→ℝ:=fun d=>|CD.horizonRadius d|
  have he : e =o[atTop] slack := by
    simpa only [Real.norm_eq_abs] using CD.horizon_small.norm_left
  have hH : Tendsto (fun d=>gaussianSample d (P.samplePlus d) {v | ¬QFBound
      (horizonErr (activationCoefficients (P.degree d) 0)
        (positiveLocalizedActivation (P.degree d))
        (evaluate v (retained (P.dualCoefficients d) (P.degree d)
          (12*P.degree d+2) (P.size d)))
        (calibratedDualHorizontal P d v)) (e d)}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds CD.horizon
      (Eventually.of_forall (fun _=>zero_le))
    exact Eventually.of_forall (fun d=>measure_mono (fun v hv hg=>
      hv (hg.mono (le_abs_self (CD.horizonRadius d)))))
  have hnorm:=activation_horizontalNorm_failure_tendsto_zero_at_margin margin P.samplePlus
    P.degree P.degree P.size P.defect e P.dualCoefficients
    (Eventually.of_forall P.defect_nonneg) P.eventually_comparison_parameters
    CD.spectral hH
  obtain ⟨B,hB,hcap⟩:=eventually_horizontalNormRadius_cap_of_tendsto P.degree e
    P.degree_tendsto (he.trans_tendsto P.slack_tendsto) (Eventually.of_forall (fun d=>abs_nonneg (CD.horizonRadius d)))
  refine ⟨B,hB,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm
    (Eventually.of_forall (fun _=>zero_le))
  filter_upwards [hcap] with d hd
  apply measure_mono
  intro v hv hg
  exact hv (hg.mono hd.2)



/-- A bounded projected-identity Frobenius energy controls the trace of a
projected traceless input. The bound retains the square-root dimension gain. -/
theorem scaffold_dualZ_trace_bound {d m : ℕ}
    (hd : 0 < d) (hm : m ≠ 0) (v : Fin m → Fin d → ℝ)
    (hM : IsUnit (gramMatrix v).det)
    (hW : WishartProjection.wishartStatistic v ≤ 4096)
    (H : Mat d) (htr : H.trace = 0)
    {r γ C : ℝ} (hH : QFBound H r) (hr : 0 ≤ r)
    (hγ : 1/2 ≤ γ) (hC : 1/2 ≤ C) :
    |(dualZ v γ C H).trace| ≤ 256*Real.sqrt (d : ℝ)*r := by
  have hdR : (0 : ℝ) ≤ d := by exact_mod_cast hd.le
  let E : Mat d:=projPerp v (1 : Mat d)
  have hnorm : ‖H‖ ≤ r := by
    have hs : IsSelfAdjoint H :=
      (Matrix.isHermitian_iff_isSymm.mpr hH.1).isSelfAdjoint
    rw [←cfc_id ℝ H hs]
    exact norm_cfc_le hr (fun x hx=>by
      simpa only [id_eq,Real.norm_eq_abs] using
        abs_le.mpr (spectrum_subset_Icc_of_QFBound hH hx))
  have hEf : frobInner E E ≤ 4096 :=
    (WishartProjection.frob_projected_identity_le_wishartStatistic hm v hM).trans hW
  have hHf : frobInner H H ≤ (d : ℝ)*r^2 :=
    (CompressedLiftGram.frobInner_self_le_dim_mul_opNorm_sq H).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg H) hnorm 2) hdR)
  have hpairSq : (frobInner E H)^2 ≤ 4096*((d : ℝ)*r^2) :=
    (CompressedLiftGram.frobInner_sq_le_self_mul_self E H).trans
      (mul_le_mul hEf hHf (frobInner_self_nonneg H) (by norm_num))
  have hpair : |frobInner E H| ≤ 64*Real.sqrt (d : ℝ)*r := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    calc
      _ ≤ 4096*((d : ℝ)*r^2) := hpairSq
      _ = (64*Real.sqrt (d : ℝ)*r)^2 := by
        rw [mul_pow,mul_pow,Real.sq_sqrt hdR]
        ring
  have htrace : (projS v H).trace = -frobInner E H := by
    have h:=congrArg (fun X : Mat d=>frobInner X H)
      (projS_add_projPerp v (1 : Mat d))
    simp only [frobInner_add_left,frobInner_projS_comm v hM,
      frobInner_one_left,htr] at h
    change (projS v H).trace+frobInner E H=0 at h
    linarith only [h]
  have hprod : (1/4 : ℝ) ≤ γ*C := by
    calc
      _ = (1/2 : ℝ)*(1/2) := by norm_num
      _ ≤ γ*C := mul_le_mul hγ hC (by norm_num) (by linarith)
  have hprodpos : 0 < γ*C := lt_of_lt_of_le (by norm_num) hprod
  have hscale : |(γ*C)⁻¹| ≤ 4 := by
    rw [abs_of_nonneg (inv_nonneg.mpr hprodpos.le),inv_eq_one_div]
    apply (div_le_iff₀ hprodpos).mpr
    nlinarith only [hprod]
  calc
    |(dualZ v γ C H).trace| = |(γ*C)⁻¹| * |frobInner E H| := by
      rw [dualZ,Matrix.trace_smul,smul_eq_mul,abs_mul,htrace,abs_neg]
    _ ≤ 4*(64*Real.sqrt (d : ℝ)*r) :=
      mul_le_mul hscale hpair (abs_nonneg _) (by norm_num)
    _ = 256*Real.sqrt (d : ℝ)*r := by ring

/-- D4: the actual framed horizontal construction is traceless. Projection
self-adjointness and Frobenius Cauchy--Schwarz bound its projected trace by
O(sqrt(d)*degree^2) on the Gram/Wishart gates. The dimension factor makes
this negligible relative to d*slack, without strengthening the supplied
gap rate. -/
theorem calibrated_Z_trace_of_control (P : CalibratedWitness ε slack margin)
    (hsq : (fun d => (P.degree d : ℝ)^2 / Real.sqrt (d : ℝ)) =o[atTop] slack)
    (CD : ConstructionControl ε P.samplePlus P.degree P.size P.aspectPlus P.dualCoefficients slack margin) :
    Tendsto (fun d=>gaussianSample d (P.samplePlus d)
      {v | ¬ |(calibratedDualZ P d v).trace| ≤
        slack d/10000*(d : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨B,hB,hH⟩:=calibrated_horizontal_of_control P CD
  have hrate:=hsq.const_mul_left (256*B)
  have he : ∀ᶠ d : ℕ in atTop,
      256*B*((P.degree d : ℝ)^2/Real.sqrt (d : ℝ)) ≤ slack d/10000 := by
    filter_upwards [hrate.bound (by norm_num : (0 : ℝ)<1/10000),
      P.slack_pos] with d hd hδ
    have hh : |256*B*((P.degree d : ℝ)^2/Real.sqrt (d : ℝ))| ≤
        (1/10000 : ℝ)*slack d := by
      simpa only [Real.norm_eq_abs,abs_of_pos hδ] using hd
    exact (le_abs_self _).trans (hh.trans_eq (by ring))
  have hbase : Tendsto (fun d : ℕ=>1/(d : ℝ)^2) atTop (𝓝 0) :=
    (inverse_square_isLittleO_slack ε).trans_tendsto (tendsto_sharpenedSlack ε)
  have hzero : Tendsto (fun d : ℕ=>ENNReal.ofReal (1/(d : ℝ)^2)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hbase
  have hsum : Tendsto (fun d=>gaussianSample d (P.samplePlus d)
      {v | ¬QFBound (calibratedDualHorizontal P d v) (B*(P.degree d : ℝ)^2)}+
        ENNReal.ofReal (1/(d : ℝ)^2)) atTop (𝓝 0) := by
    simpa only [add_zero] using hH.add hzero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall (fun _=>zero_le))
  filter_upwards [he,CompressedLiftGram.eventually_offdiagGram_window_failure_le,
    P.eventually_scalar_parameters,eventually_ge_atTop (1 : ℕ)] with d he_d hwindow hs hd
  let s:=P.samplePlus d
  let γ:=P.aspectPlus d
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hγhalf : 1/2 < γ := hs.2.2.1.1
  have hγ0 : 1/4 ≤ γ := by linarith only [hγhalf]
  have hγ1 : γ ≤ 3/4 := hs.2.2.1.2
  have hC : 1/2 ≤ P.constant d := hs.2.2.2.2.2.2.1
  have hcal : 2*((s : ℝ)/(d : ℝ)^2)=γ := by
    change 2*((P.samplePlus d : ℝ)/(d : ℝ)^2)=aspect d (P.samplePlus d)
    unfold aspect
    ring
  have hsample : (d : ℝ)^2/8 ≤ (s : ℝ) := by
    have hh : (1/8 : ℝ) ≤ (s : ℝ)/(d : ℝ)^2 := by linarith only [hcal,hγ0]
    have hl:=(le_div_iff₀ (sq_pos_of_ne_zero hdR.ne')).mp hh
    nlinarith only [hl]
  have hm : s≠0 := by
    have hp : (0 : ℝ)< s :=
      lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hdR.ne') (by norm_num)) hsample
    exact_mod_cast hp.ne'
  let F : Set (Fin s → Fin d → ℝ):={v | ¬QFBound
    (calibratedDualHorizontal P d v) (B*(P.degree d : ℝ)^2)}
  let G : Set (Fin s → Fin d → ℝ):={v | ¬QFBound
    (CompressedLiftGram.offdiagGram v-(1+γ) • (1 : Mat s))
    (2*Real.sqrt γ*(1001/1000 : ℝ))}
  let W : Set (Fin s → Fin d → ℝ):={v | 4096 < WishartProjection.wishartStatistic v}
  have hsub : {v : Fin s → Fin d → ℝ | ¬ |(calibratedDualZ P d v).trace| ≤
      slack d/10000*(d : ℝ)} ⊆ F ∪ (G ∪ W) := by
    intro v hv
    by_cases hF : QFBound (calibratedDualHorizontal P d v) (B*(P.degree d : ℝ)^2)
    · by_cases hG : QFBound (CompressedLiftGram.offdiagGram v-(1+γ) • (1 : Mat s))
          (2*Real.sqrt γ*(1001/1000 : ℝ))
      · by_cases hW : WishartProjection.wishartStatistic v ≤ 4096
        · apply False.elim
          apply hv
          have hM:=(GramRankOne.gramMatrix_inverse_of_offdiag_window v hγ0 hγ1 hG).1
          have htr : (calibratedDualHorizontal P d v).trace=0 :=
            VerticalMPCollision.evaluateFramed_trace_eq_zero v _
          have hb:=scaffold_dualZ_trace_bound hdpos hm v hM hW
            (calibratedDualHorizontal P d v) htr hF
            (mul_nonneg (by linarith : (0 : ℝ)≤ B) (sq_nonneg _)) hγhalf.le hC
          have hsqrt : Real.sqrt (d : ℝ)≠0 := (Real.sqrt_pos.mpr hdR).ne'
          calc
            _ ≤ 256*Real.sqrt (d : ℝ)*(B*(P.degree d : ℝ)^2) := hb
            _ = (256*B*((P.degree d : ℝ)^2/Real.sqrt (d : ℝ)))*(d : ℝ) := by
              calc
                _ = (256*B*(P.degree d : ℝ)^2)*Real.sqrt (d : ℝ) := by ring
                _ = (256*B*((P.degree d : ℝ)^2/Real.sqrt (d : ℝ)))*
                    (Real.sqrt (d : ℝ))^2 := by field_simp
                _ = _ := by rw [Real.sq_sqrt hdR.le]
            _ ≤ _ := mul_le_mul_of_nonneg_right he_d hdR.le
        · exact Or.inr (Or.inr (lt_of_not_ge hW))
      · exact Or.inr (Or.inl hG)
    · exact Or.inl hF
  have hGfail : gaussianSample d s G ≤ ENNReal.ofReal (1/(4*(d : ℝ)^2)) :=
    hwindow s γ hcal hγ0 hγ1
  have hWfail : gaussianSample d s W ≤ ENNReal.ofReal (1/(128*(d : ℝ)^2)) :=
    WishartProjection.wishartStatistic_tail_le hdpos hsample
  have hbudget : ENNReal.ofReal (1/(4*(d : ℝ)^2))+
      ENNReal.ofReal (1/(128*(d : ℝ)^2)) ≤ ENNReal.ofReal (1/(d : ℝ)^2) := by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (33/128 : ℝ)/(d : ℝ)^2 := by field_simp [hdR.ne']; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num : (33/128 : ℝ)≤1)
        (sq_nonneg (d : ℝ))
  calc
    _ ≤ gaussianSample d s F+(gaussianSample d s G+gaussianSample d s W) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add (le_refl _) (measure_union_le _ _)))
    _ ≤ gaussianSample d s F+(ENNReal.ofReal (1/(4*(d : ℝ)^2))+
        ENNReal.ofReal (1/(128*(d : ℝ)^2))) :=
      add_le_add (le_refl _) (add_le_add hGfail hWfail)
    _ ≤ _ := add_le_add (le_refl _) hbudget



/-- The ridge estimate controls the full projected identity for every calibrated
slack that dominates the ridge radius and inverse dimension. -/
theorem calibrated_projection_gap_of_ridge (P : CalibratedWitness ε slack margin)
    (hdim : (fun d : ℕ => 1/(d : ℝ)) =o[atTop] slack)
    (hridge : ridgeGapRadius =o[atTop] slack) :
    ∃ Rgap : ℕ → ℝ, Rgap =o[atTop] slack ∧
      Tendsto (fun d => gaussianSample d (P.samplePlus d)
        {v | ¬QFBound (projPerp v 1) (Rgap d)}) atTop (𝓝 0) := by
  have hfailure := traceFree_identity_gap_at_ridge_radius P.samplePlus
    (P.eventually_scalar_parameters.mono fun _ hd => hd.2.2.1) ((10 : ℝ)^34) (by positivity)
    (fun d m hd hm lam hlam hlam1 => integral_cappedRidgeResidual_fourth_le hd hm hlam hlam1)
  exact calibrated_projection_gap_at_scale P hdim ridgeGapRadius
    (Eventually.of_forall ridgeGapRadius_nonneg) hridge hfailure




end EllipsoidFitting.Graph.RemainingScaffold
