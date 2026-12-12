import roadmap.critical_row_alignment
import roadmap.near_optimal_window

/-! # Nonlinear upper Gram deviations from rows of large conditional energy

After freezing the deleted sample, the alignment variance has its exact Hermite
expansion. The squared Frobenius increment on rows of bounded conditional energy
has a summable fourth-moment budget. Only the large-energy part of the clipped
increment is retained in the sufficient test for the upper calibrated witness. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ChainEnergy
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  RemainingScaffold.FreshQuadraticGate
open private deleted_poly delta_poly from roadmap.critical_mixed_leaf_covariance

/-- The fourth-power cost removed from the row-deletion test, on the original sample. -/
private noncomputable def smallRowFourth (d : ℕ) (f : DerivationTree →₀ ℝ) (K : ℕ) (U : ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 =>
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    ∑ r : Fin (m+1), ∫ w : Fin m → Fin d → ℝ,
      let e := fun x => let A := evaluateFramed (r.insertNth x w) H - evaluateFramed w H
                        frobInner A A
      (if (∫ x, e x ∂gaussianPoint d) ≤ U then ∫ x, (e x)^2 ∂gaussianPoint d else 0) ∂gaussianSample d m

/-- Sum of alignment squares and clipped self-increments restricted to large conditional energy.
The receiver and increment use the same sample throughout. -/
noncomputable def remainingRowCost (d : ℕ) (f : DerivationTree →₀ ℝ) (K : ℕ) (U : ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 =>
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    ∑ r : Fin (m+1), ∫ w : Fin m → Fin d → ℝ,
      let A := evaluateFramed w H
      let Δ := fun x => evaluateFramed (r.insertNth x w) H - A
      let e := fun x => frobInner (Δ x) (Δ x)
      let c := alignmentCoefficients r w f K A
      8*(∑ F ∈ c.support, (c F)^2 * fourierWeight F) +
        2*(if U < ∫ x, e x ∂gaussianPoint d then
          ∫ x, (min (e x) (32*d))^2 ∂gaussianPoint d else 0) ∂gaussianSample d m

private theorem split_gate_integrals {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (V B F E : Ω → ℝ) (U : ℝ) (hV : Integrable V μ) (hB : Integrable B μ)
    (hF : Integrable F μ) (hE : Measurable E) (hBF : ∀ᵐ w ∂μ, B w ≤ F w) :
    8*(∫ w,V w ∂μ)+2*(∫ w,B w ∂μ) ≤
      (∫ w,8*V w+2*(if U < E w then B w else 0) ∂μ) +
      2*(∫ w,if E w ≤ U then F w else 0 ∂μ) := by
  let G := {w | E w ≤ U}
  let H := {w | U < E w}
  have hg : Integrable (G.indicator F) μ := hF.indicator (measurableSet_le hE measurable_const)
  have hh : Integrable (H.indicator B) μ := hB.indicator (measurableSet_lt measurable_const hE)
  change _ ≤ (∫ w,8*V w+2*H.indicator B w ∂μ) + 2*(∫ w,G.indicator F w ∂μ)
  rw [integral_add (hV.const_mul 8) (hh.const_mul 2),integral_const_mul,integral_const_mul]
  have h := integral_mono_ae hB (hh.add hg) (by
    filter_upwards [hBF] with w hw
    change B w ≤ H.indicator B w + G.indicator F w
    by_cases hc : E w ≤ U
    · simpa [G,H,Set.indicator,hc,not_lt.mpr hc] using hw
    · simp [G,H,Set.indicator,hc,lt_of_not_ge hc])
  simp only [Pi.add_apply,integral_add hh hg] at h
  linarith only [h]

private theorem row_cost_split {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ) (U : ℝ) :
    deletedSquareCost d f K m ≤ remainingRowCost d f K U m + 2*smallRowFourth d f K U m := by
  cases m with
  | zero => simp [deletedSquareCost,remainingRowCost,smallRowFourth]
  | succ m =>
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let μ := gaussianSample d m
    let ν := gaussianPoint d
    let A (r : Fin (m+1)) (v : Fin (m+1) → Fin d → ℝ) := evaluateFramed (deleteRow r v) H
    let Δ (r : Fin (m+1)) (v : Fin (m+1) → Fin d → ℝ) := evaluateFramed v H - A r v
    let e r v := frobInner (Δ r v) (Δ r v)
    let a r v := frobInner (A r v) (Δ r v)
    let b r v := (min (e r v) (32*d))^2
    have hpE (r) : IsPolyFn (e r) ∧ IsPolyFn (a r) := by
      have hdA (i j : Fin d) := deleted_poly r (evaluateFramed_isPolyFn H i j)
      have hdΔ (i j : Fin d) := delta_poly r (evaluateFramed_isPolyFn H i j) (evaluateFramed_isPolyFn H i j)
      simp only [e,a,frobInner_eq_sum]
      exact ⟨IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => (hdΔ i j).mul (hdΔ i j),
        IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => (hdA i j).mul (hdΔ i j)⟩
    apply (deletedSquareCost_le_alignment f K).trans
    unfold remainingRowCost smallRowFourth
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    let ins := fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) => r.insertNth (α:=fun _ => Fin d → ℝ) p.1 p.2
    let mp := RemainingScaffold.ProductVariance.insertNth_measurePreserving (μ:=ν) r
    change MeasurePreserving ins (ν.prod μ) (gaussianSample d (m+1)) at mp
    let E := fun w => ∫ x, e r (r.insertNth x w) ∂ν
    let F := fun w => ∫ x, (e r (r.insertNth x w))^2 ∂ν
    let B := fun w => ∫ x, b r (r.insertNth x w) ∂ν
    let V := fun w => ∫ x, (a r (r.insertNth x w))^2 ∂ν
    have hdel (x : Fin d → ℝ) (w : Fin m → Fin d → ℝ) : deleteRow r (r.insertNth x w) = w := by
      funext i
      exact Fin.insertNth_apply_succAbove r _ _ i
    have hV (w) : V w = let c := alignmentCoefficients r w f K (evaluateFramed w H)
                         ∑ t ∈ c.support, (c t)^2 * fourierWeight t := by
      simp only [V,a,A,Δ,hdel]
      exact row_alignment_parseval r w f K _
    have hbme : Measurable (b r) := ((hpE r).1.continuous.measurable.min measurable_const).pow_const 2
    have hb : Integrable (b r) (gaussianSample d (m+1)) :=
      RemainingScaffold.ProductVariance.integrable_bounded (B:=(32*(d:ℝ))^2) hbme (fun v => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (le_min (frobInner_self_nonneg _) (by positivity)) (min_le_right ..) 2)
    have integrate (g : (Fin (m+1) → Fin d → ℝ) → ℝ) (hg : Integrable g (gaussianSample d (m+1))) :
        (∫ v,g v ∂gaussianSample d (m+1)) = ∫ w, ∫ x,g (r.insertNth x w) ∂ν ∂μ := by
      have hm := integral_map (μ:=ν.prod μ) mp.measurable.aemeasurable (mp.map_eq.symm ▸ hg.aestronglyMeasurable)
      rw [mp.map_eq] at hm
      exact hm.trans (integral_prod_symm _ (mp.integrable_comp_of_integrable hg))
    have hFi : Integrable F μ := (mp.integrable_comp_of_integrable ((hpE r).1.pow 2).integrable).integral_prod_right
    have hBi : Integrable B μ := (mp.integrable_comp_of_integrable hb).integral_prod_right
    have hVi : Integrable V μ := (mp.integrable_comp_of_integrable ((hpE r).2.pow 2).integrable).integral_prod_right
    have hEm : Measurable E := by
      exact (((hpE r).1.continuous.measurable.comp mp.measurable).stronglyMeasurable.integral_prod_left').measurable
    have hpoint : ∀ᵐ w ∂μ, B w ≤ F w := by
      filter_upwards [((mp.integrable_comp_of_integrable ((hpE r).1.pow 2).integrable).swap).prod_right_ae] with w hw
      apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hw
      filter_upwards with x
      exact pow_le_pow_left₀ (le_min (frobInner_self_nonneg _) (by positivity)) (min_le_left ..) 2
    change (∫ v, 8*(a r v)^2+2*(b r v) ∂gaussianSample d (m+1)) ≤ _
    calc
      _ = 8*(∫ w, V w ∂μ)+2*(∫ w, B w ∂μ) := by
        rw [integral_add (((hpE r).2.pow 2).integrable.const_mul 8) (hb.const_mul 2),
          integral_const_mul,integral_const_mul,integrate _ ((hpE r).2.pow 2).integrable,integrate _ hb]
      _ ≤ _ := by
        have h := split_gate_integrals μ V B F E U hVi hBi hFi hEm hpoint
        refine h.trans_eq ?_
        simp only [hV,B,F,E,b,e,Δ,A,hdel,μ,ν,H]


open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- On the upper calibrated sample only the alignment and the clipped contribution of rows
with conditional energy above `d^(ε/4)` need an estimate for the nonlinear Gram deviation. -/
theorem dual_nonlinear_upper_of_remaining_row_cost {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4)
    (hrows : let P := witness hε hu
      ∀ᶠ d : ℕ in atTop, remainingRowCost d (retainedWith ε P.dualCoefficients P.size d)
        (degree ε d) ((d:ℝ)^(ε/4)) (P.samplePlus d) ≤ (d:ℝ)^(1+ε/2)/2) :
    GaussianSampleGood (fun d v => dualGramScore hε hu .nonlinear d v ≤ (d:ℝ)^(1/2+ε/2)) := by
  let P := witness hε hu
  let C : ℝ := 16*9^4*300000000
  have hpow := (tendsto_rpow_atTop (show 0 < ε/4 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hf : IsCalibratedHorizontalFamily hε hu P.samplePlus P.dualCoefficients := Or.inr ⟨rfl,rfl⟩
  apply dual_nonlinear_upper_of_row_deletions hε hu hs
  filter_upwards [hrows,calibrated_backtrack_inputs hε hu hs hf,hpow.eventually_ge_atTop (4*C)] with d hr
    ⟨hd,hm,hc,_,hV,hM⟩ hlarge
  let f := retainedWith ε P.dualCoefficients P.size d
  let U := (d:ℝ)^(ε/4)
  let n := P.samplePlus d
  let γ := aspect d n
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hU : 0 ≤ U := Real.rpow_nonneg hd'.le _
  have hsmall : smallRowFourth d f (degree ε d) U n ≤ C*U*d := by
    obtain ⟨m,hm'⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from (hd.trans_le hm).ne')
    have hcal : ((m+1:ℕ):ℝ)/(d:ℝ)^2 = γ/2 := by simp only [γ,hm',aspect]; ring
    have h := deleted_fourth_on_small_energy hd hU (γ:=γ) (by dsimp [γ,aspect]; positivity) hcal
      (P.dualCoefficients d) (degree ε d) (12*degree ε d+2) (P.size d) (degree ε d) hc hV
    rw [hm']
    apply h.trans
    change 16*9^4*U*d*FiniteForcing.costMoment γ f ≤ C*U*d
    calc _ ≤ 16*9^4*U*d*300000000 := mul_le_mul_of_nonneg_left hM (by positivity)
         _ = _ := by dsimp only [C]; ring
  change 4*C ≤ U at hlarge
  have he : (d:ℝ)^(1+ε/2) = d * (U*U) := by
    rw [show 1+ε/2 = 1+(ε/4+ε/4) by ring,Real.rpow_add hd',Real.rpow_add hd',Real.rpow_one]
  apply (row_cost_split f (degree ε d) U).trans
  change remainingRowCost d f (degree ε d) U n ≤ (d:ℝ)^(1+ε/2)/2 at hr
  rw [he] at hr ⊢
  nlinarith only [hsmall,hr,mul_le_mul_of_nonneg_right hlarge (mul_nonneg hU hd'.le)]


end EllipsoidFitting.Roadmap.ChainEnergy
