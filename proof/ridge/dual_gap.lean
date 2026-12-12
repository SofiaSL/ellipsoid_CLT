import proof.common
import quantitative.scalars
import proof.ridge.regularity
import proof.seed.middle
import graph.sharpened_truncation
import graph.unrestricted_wick_pairing_count
import quantitative.witness_geometry

/-!
# A polynomial ridge scale and the shrinking trace-free operator gap at the actual dual sample sizes.

Supporting estimates for the completed dual-side operator-gap proof.
-/

open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.RemainingScaffold
open Quantitative

theorem negative_power_isLittleO_sharpenedSlack_of_nonneg {ε p : ℝ} (hε : 0 ≤ ε)
    (hp : 0 < p) :
    (fun d : ℕ => (d : ℝ)^(-p)) =o[atTop] sharpenedSlack ε := by
  have hlog := (isLittleO_log_rpow_rpow_atTop (3/4 : ℝ) hp).comp_tendsto
    tendsto_natCast_atTop_atTop
  have hinv : (fun d : ℕ => ((d : ℝ)^p)⁻¹) =o[atTop]
      (fun d => (Real.log (d : ℝ)^(3/4 : ℝ))⁻¹) := by
    apply hlog.inv_rev
    filter_upwards [tendsto_log_dimension.eventually_gt_atTop 0] with d hd hzero
    exact False.elim ((Real.rpow_pos_of_pos hd (3/4 : ℝ)).ne' hzero)
  have hpower : (fun d : ℕ => (d : ℝ)^(-p)) =o[atTop]
      (fun d => (Real.log (d : ℝ)^(3/4 : ℝ))⁻¹) := by
    apply hinv.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    rw [Real.rpow_neg (Nat.cast_nonneg d)]
  apply hpower.trans_isBigO
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [tendsto_loglog_dimension.eventually_ge_atTop 1,
    tendsto_log_dimension.eventually_gt_atTop 0] with d hll hl
  have hllpow : 1 ≤ Real.log (Real.log (d : ℝ))^ε :=
    Real.one_le_rpow hll hε
  simp only [Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hl.le _))]
  unfold sharpenedSlack
  rw [←one_div]
  exact div_le_div_of_nonneg_right hllpow (Real.rpow_nonneg hl.le _)

theorem negative_power_isLittleO_sharpenedSlack {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    (fun d : ℕ => (d : ℝ)^(-p)) =o[atTop] sharpenedSlack ε :=
  negative_power_isLittleO_sharpenedSlack_of_nonneg hε.le hp

noncomputable def ridgeParameter (d : ℕ) : ℝ := (d : ℝ)^(-(1/7 : ℝ))
noncomputable def ridgeTestRadius (d : ℕ) : ℝ := (d : ℝ)^(-(1/14 : ℝ))
noncomputable def ridgeGapRadius (d : ℕ) : ℝ :=
  4*ridgeTestRadius d+1282*Real.sqrt (ridgeParameter d)

theorem ridgeGapRadius_nonneg (d : ℕ) : 0 ≤ ridgeGapRadius d := by
  unfold ridgeGapRadius ridgeTestRadius
  positivity

theorem ridgeGapRadius_isLittleO_of_powers {slack : ℕ → ℝ}
    (h₁ : (fun d : ℕ => (d : ℝ)^(-(1/14 : ℝ))) =o[atTop] slack)
    (h₂ : (fun d : ℕ => (d : ℝ)^(-(1/14 : ℝ))) =o[atTop] slack) :
    ridgeGapRadius =o[atTop] slack := by
  apply ((h₁.const_mul_left (4 : ℝ)).add (h₂.const_mul_left (1282 : ℝ))).congr' ?_ .rfl
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  have hdpos : (0 : ℝ)< d := by exact_mod_cast (show 0< d by omega)
  dsimp [ridgeGapRadius,ridgeTestRadius,ridgeParameter]
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul hdpos.le]
  norm_num

theorem ridgeGapRadius_isLittleO_slack_of_nonneg {ε : ℝ} (hε : 0 ≤ ε) :
    ridgeGapRadius =o[atTop] sharpenedSlack ε :=
  ridgeGapRadius_isLittleO_of_powers
    (negative_power_isLittleO_sharpenedSlack_of_nonneg hε (by norm_num))
    (negative_power_isLittleO_sharpenedSlack_of_nonneg hε (by norm_num))

theorem ridgeGapRadius_isLittleO_slack {ε : ℝ} (hε : 0 < ε) :
    ridgeGapRadius =o[atTop] sharpenedSlack ε := ridgeGapRadius_isLittleO_slack_of_nonneg hε.le

theorem ridgeParameter_bounds {d : ℕ} (hd : 0< d) :
    0< ridgeParameter d ∧ ridgeParameter d ≤ 1 := by
  have hd1 : (1 : ℝ)≤ d := by exact_mod_cast hd
  refine ⟨Real.rpow_pos_of_pos (by linarith) _,?_⟩
  exact Real.rpow_le_one_of_one_le_of_nonpos hd1 (by norm_num)

theorem ridgeFourthTail_tendsto_zero (C : ℝ) :
    Tendsto (fun d : ℕ => ENNReal.ofReal
      (C/(ridgeParameter d^4*(d : ℝ)*ridgeTestRadius d^4))) atTop (𝓝 0) := by
  have ht : Tendsto (fun d : ℕ => C*(d : ℝ)^(-(1/7 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<1/7)).comp
        tendsto_natCast_atTop_atTop)
  have he : (fun d : ℕ => C/(ridgeParameter d^4*(d : ℝ)*ridgeTestRadius d^4))
      =ᶠ[atTop] (fun d => C*(d : ℝ)^(-(1/7 : ℝ))) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    have hdpos : (0 : ℝ)< d := by exact_mod_cast (show 0< d by omega)
    dsimp [ridgeParameter,ridgeTestRadius]
    have hp4 : ((d : ℝ)^(-(1/7 : ℝ)))^4=(d : ℝ)^(-(4/7 : ℝ)) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hdpos.le]
      norm_num
    have hr4 : ((d : ℝ)^(-(1/14 : ℝ)))^4=(d : ℝ)^(-(2/7 : ℝ)) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hdpos.le]
      norm_num
    rw [hp4,hr4]
    have hden : (d : ℝ)^(-(4/7 : ℝ))*(d : ℝ)*(d : ℝ)^(-(2/7 : ℝ))=
        (d : ℝ)^(1/7 : ℝ) := by
      calc
        _=(d : ℝ)^(-(4/7 : ℝ))*(d : ℝ)^(1 : ℝ)*(d : ℝ)^(-(2/7 : ℝ)) := by
          rw [Real.rpow_one]
        _=_ := by rw [←Real.rpow_add hdpos,←Real.rpow_add hdpos];norm_num
    rw [hden]
    rw [div_eq_mul_inv,←Real.rpow_neg hdpos.le]
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (ht.congr' he.symm)

end EllipsoidFitting.Graph.RemainingScaffold

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open GramRankOne CompressedLiftGram ProjectedIdentityRotation MPInverse Quantitative

theorem traceFree_identity_gap_at_ridge_radius
    (m : ℕ → ℕ)
    (hwindow : ∀ᶠ d in atTop, aspect d (m d) ∈ Set.Ioc (1/2 : ℝ) (3/4)) (C : ℝ) (_hC : 0≤ C)
    (hmoment : ∀ (d m : ℕ),0< d → m≤ d^2 → ∀ (lam : ℝ),0< lam → lam≤1 →
      (∫v : Fin m → Fin d → ℝ,(cappedRidgeResidual v lam^4).trace
        ∂gaussianSample d m)≤ C/(lam^4*(d : ℝ))) :
    Tendsto (fun d=>gaussianSample d (m d)
      {v | ¬QFBound (truncatedTraceFreeIdentity v) (ridgeGapRadius d)}) atTop (𝓝 0) := by
  have hbase : Tendsto (fun d : ℕ=>1/(d : ℝ)^2) atTop (𝓝 0) :=
    (inverse_square_isLittleO_slack 0).trans_tendsto (tendsto_sharpenedSlack 0)
  have hgate : Tendsto (fun d : ℕ=>ENNReal.ofReal (1/(d : ℝ)^2)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hbase
  have hsum : Tendsto (fun d : ℕ=>
      ENNReal.ofReal (C/(ridgeParameter d^4*(d : ℝ)*ridgeTestRadius d^4))+
      ENNReal.ofReal (1/(d : ℝ)^2)) atTop (𝓝 0) := by
    simpa only [add_zero] using (ridgeFourthTail_tendsto_zero C).add hgate
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall (fun _=>zero_le))
  filter_upwards [eventually_traceFreeGram_window_failure_le,
    hwindow,eventually_ge_atTop (1 : ℕ)] with d hwindow hs hd
  let s:=m d
  let γ:=aspect d (m d)
  have hdpos : 0< d := by omega
  have hdR : (0 : ℝ)< d := by exact_mod_cast hdpos
  have hγhalf : 1/2<γ := hs.1
  have hγ0 : 1/4≤γ := by linarith only [hγhalf]
  have hγ1 : γ≤3/4 := hs.2
  have hcal : 2*((s : ℝ)/(d : ℝ)^2)=γ := by
    change 2*((m d : ℝ)/(d : ℝ)^2)=aspect d (m d)
    unfold aspect
    ring
  have hsample : (d : ℝ)^2/8≤(s : ℝ) := by
    have hh : (1/8 : ℝ)≤(s : ℝ)/(d : ℝ)^2 := by linarith only [hcal,hγ0]
    have hl:=(le_div_iff₀ (sq_pos_of_ne_zero hdR.ne')).mp hh
    nlinarith only [hl]
  have hsupperR : (s : ℝ)≤(d : ℝ)^2 := by
    have hh : (s : ℝ)/(d : ℝ)^2≤1 := by linarith only [hcal,hγ1]
    simpa only [one_mul] using (div_le_iff₀ (sq_pos_of_ne_zero hdR.ne')).mp hh
  have hsupper : s≤ d^2 := by exact_mod_cast hsupperR
  have hlam:=ridgeParameter_bounds hdpos
  have hr : 0< ridgeTestRadius d := Real.rpow_pos_of_pos hdR _
  let F : Set (Fin s → Fin d → ℝ):={v | ¬QFBound
    (cappedRidgeResidual v (ridgeParameter d)) (ridgeTestRadius d)}
  let G : Set (Fin s → Fin d → ℝ):={v | ¬QFBound
    (traceFreeGram v-(1+γ) • (1 : Mat s)) (2*Real.sqrt γ*(1001/1000 : ℝ))}
  let W : Set (Fin s → Fin d → ℝ):={v | 4096< WishartProjection.wishartStatistic v}
  have hsub : {v : Fin s → Fin d → ℝ | ¬QFBound
      (truncatedTraceFreeIdentity v) (ridgeGapRadius d)}⊆F ∪ (G ∪ W) := by
    intro v hv
    by_cases hf : QFBound (cappedRidgeResidual v (ridgeParameter d)) (ridgeTestRadius d)
    · by_cases hg : QFBound (traceFreeGram v-(1+γ) • (1 : Mat s))
          (2*Real.sqrt γ*(1001/1000 : ℝ))
      · by_cases hw : WishartProjection.wishartStatistic v≤4096
        · exact False.elim (hv (truncatedTraceFreeIdentity_qfBound_of_capped_ridge
            v hdpos hsample hw hγ0 hγ1 hg hlam.1 hlam.2 hr.le hf))
        · exact Or.inr (Or.inr (lt_of_not_ge hw))
      · exact Or.inr (Or.inl hg)
    · exact Or.inl hf
  have hF : gaussianSample d s F≤
      ENNReal.ofReal (C/(ridgeParameter d^4*(d : ℝ)*ridgeTestRadius d^4)) := by
    have hh:=cappedRidgeResidual_failure_le_trace_four (d:=d) (m:=s) hlam.1 hr
    apply hh.trans
    apply ENNReal.ofReal_le_ofReal
    have hmom:=hmoment d s hdpos hsupper (ridgeParameter d) hlam.1 hlam.2
    exact (div_le_div_of_nonneg_right hmom (pow_nonneg hr.le 4)).trans_eq (div_div _ _ _)
  have hG : gaussianSample d s G≤ ENNReal.ofReal (1/(16*(d : ℝ)^2)) :=
    hwindow s γ hcal hγ0 hγ1
  have hW : gaussianSample d s W≤ ENNReal.ofReal (1/(128*(d : ℝ)^2)) :=
    WishartProjection.wishartStatistic_tail_le hdpos hsample
  have hGW : gaussianSample d s G+gaussianSample d s W≤
      ENNReal.ofReal (1/(d : ℝ)^2) := by
    apply (add_le_add hG hW).trans
    rw [←ENNReal.ofReal_add (by positivity : (0 : ℝ)≤1/(16*(d : ℝ)^2)) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he : 1/(16*(d : ℝ)^2)+1/(128*(d : ℝ)^2)=(9/128 : ℝ)/(d : ℝ)^2 := by ring
    rw [he]
    exact div_le_div_of_nonneg_right (by norm_num : (9/128 : ℝ)≤1) (sq_nonneg _)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add le_rfl (measure_union_le _ _)).trans (add_le_add hF hGW)))

theorem traceFree_identity_gap_of_sample_window
    {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ → ℕ)
    (hwindow : ∀ᶠ d in atTop, aspect d (m d) ∈ Set.Ioc (1/2 : ℝ) (3/4)) (C : ℝ) (_hC : 0≤ C)
    (hmoment : ∀ (d m : ℕ),0< d → m≤ d^2 → ∀ (lam : ℝ),0< lam → lam≤1 →
      (∫v : Fin m → Fin d → ℝ,(cappedRidgeResidual v lam^4).trace
        ∂gaussianSample d m)≤ C/(lam^4*(d : ℝ))) :
    ∃ r : ℕ→ℝ,(∀ᶠ d : ℕ in atTop,0≤ r d) ∧
      r =o[atTop] sharpenedSlack ε ∧
      Tendsto (fun d=>gaussianSample d (m d)
        {v | ¬QFBound (truncatedTraceFreeIdentity v) (r d)}) atTop (𝓝 0) :=
  ⟨ridgeGapRadius, Eventually.of_forall ridgeGapRadius_nonneg, ridgeGapRadius_isLittleO_slack_of_nonneg hε,
    traceFree_identity_gap_at_ridge_radius m hwindow C _hC hmoment⟩

end EllipsoidFitting.Graph.RemainingScaffold
