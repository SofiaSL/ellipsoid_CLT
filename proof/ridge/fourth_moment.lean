import proof.ridge.row_moments
import proof.matrix_fourth_variance
import proof.bounded_product_integration
import proof.ridge.regularity

/-!
# The capped ridge fourth trace estimate, uniformly for sample counts at most dimension squared.

Supporting estimates for the completed dual-side operator-gap proof.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.RemainingScaffold
open ProductVariance

theorem integral_ridgeRowDelta_cross_le {d m : ℕ} (hd : 0< d)
    (v0 : Fin m → Fin d → ℝ) (i : Fin m) (hzero : v0 i=0)
    {lam : ℝ} (hlam : 0< lam) :
    (∫ z,(cappedRidgeResidual v0 lam^2 * ridgeRowDelta v0 i lam z^2).trace
      ∂gaussianPoint d) ≤ (10^20 : ℝ)/(lam^2*(d : ℝ)^3) := by
  let G := cappedRidgeResidual v0 lam
  let D := ridgeRowDelta v0 i lam
  have hup : Measurable (fun z : Fin d → ℝ => Function.update v0 i z) := by fun_prop
  have hm (a b : Fin d) : Measurable (fun z => D z a b) :=
    ((measurable_cappedRidgeResidual_entry lam a b).comp hup).sub measurable_const
  have hD (z : Fin d → ℝ) : (D z).IsSymm :=
    (cappedRidgeResidual_isSymm (Function.update v0 i z) lam).sub
      (cappedRidgeResidual_isSymm v0 lam)
  have hGb (a b : Fin d) : |G a b| ≤ (128 : ℝ) :=
    cappedRidgeResidual_entry_abs_le v0 hlam a b
  have hDb (z : Fin d → ℝ) (a b : Fin d) : |D z a b| ≤ (256 : ℝ) := by
    change |cappedRidgeResidual (Function.update v0 i z) lam a b-
      cappedRidgeResidual v0 lam a b| ≤ _
    exact (abs_sub _ _).trans ((add_le_add
      (cappedRidgeResidual_entry_abs_le (Function.update v0 i z) hlam a b)
      (cappedRidgeResidual_entry_abs_le v0 hlam a b)).trans_eq (by norm_num))
  have hcross := integral_cross_trace_le_of_directional
    (μ:=gaussianPoint d) G D (cappedRidgeResidual_isSymm v0 lam) hD hm
    128 256 (by norm_num) (by norm_num) hGb hDb
    ((10^16 : ℝ)/(lam^2*(d : ℝ)^3))
    (integral_ridgeRowDelta_directional_le hd v0 i hzero hlam)
  calc
    _ ≤ ((10^16 : ℝ)/(lam^2*(d : ℝ)^3))*frobInner G G := hcross
    _ ≤ ((10^16 : ℝ)/(lam^2*(d : ℝ)^3))*8192 :=
      mul_le_mul_of_nonneg_left (cappedRidgeResidual_frob_le v0 hlam) (by positivity)
    _ = (8192*(10^16 : ℝ))/(lam^2*(d : ℝ)^3) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)

end EllipsoidFitting.Graph.RemainingScaffold

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold
open ProductVariance

theorem cappedRidgeResidual_fourth_trace_le_of_conditional {d m : ℕ}
    (hd : 0< d) (hm : m≤ d^2) {lam C₁ C₂ : ℝ}
    (hlam : 0< lam) (hlam1 : lam≤1) (hC₁ : 0≤ C₁) (hC₂ : 0≤ C₂)
    (hcross : ∀(i : Fin m) (v : Fin m → Fin d → ℝ),
      (∫z : Fin d → ℝ,(cappedRidgeResidual (ridgeDeleteRow v i) lam^2*
        (cappedRidgeResidual (Function.update v i z) lam-
          cappedRidgeResidual (ridgeDeleteRow v i) lam)^2).trace ∂gaussianPoint d)≤
        C₁/(lam^2*(d : ℝ)^3))
    (hfour : ∀(i : Fin m) (v : Fin m → Fin d → ℝ),
      (∫z : Fin d → ℝ,((cappedRidgeResidual (Function.update v i z) lam-
        cappedRidgeResidual (ridgeDeleteRow v i) lam)^4).trace ∂gaussianPoint d)≤
        C₂/(lam^4*(d : ℝ)^4)) :
    (∫v : Fin m → Fin d → ℝ,(cappedRidgeResidual v lam^4).trace ∂gaussianSample d m)≤
      ((8192 : ℝ)^2+6*C₁+3*C₂)/(lam^4*(d : ℝ)) := by
  let F:=fun v : Fin m → Fin d → ℝ=>cappedRidgeResidual v lam
  let G:=fun i (v : Fin m → Fin d → ℝ)=>cappedRidgeResidual (ridgeDeleteRow v i) lam
  have hF (v : Fin m → Fin d → ℝ) : (F v).IsSymm := cappedRidgeResidual_isSymm v lam
  have hG (i : Fin m) (v : Fin m → Fin d → ℝ) : (G i v).IsSymm :=
    cappedRidgeResidual_isSymm _ lam
  have hFm (a b : Fin d) : Measurable (fun v=>F v a b) :=
    measurable_cappedRidgeResidual_entry lam a b
  have hdelete (i : Fin m) : Measurable (fun v : Fin m → Fin d → ℝ=>ridgeDeleteRow v i) := by
    unfold ridgeDeleteRow
    fun_prop
  have hGm (i : Fin m) (a b : Fin d) : Measurable (fun v=>G i v a b) :=
    (measurable_cappedRidgeResidual_entry lam a b).comp (hdelete i)
  have hFb (v : Fin m → Fin d → ℝ) (a b : Fin d) : |F v a b|≤128 :=
    cappedRidgeResidual_entry_abs_le v hlam a b
  have hGb (i : Fin m) (v : Fin m → Fin d → ℝ) (a b : Fin d) : |G i v a b|≤128 :=
    cappedRidgeResidual_entry_abs_le _ hlam a b
  have hdel (i : Fin m) (v : Fin m → Fin d → ℝ) (z : Fin d → ℝ) :
      G i (Function.update v i z)=G i v := by
    simp only [G,ridgeDeleteRow_update]
  obtain ⟨c,hiso⟩:=gaussian_mean_square_isotropic hd F hF hFm 128 (by norm_num) hFb
    (fun U v=>cappedRidgeResidual_rotate U v lam)
  have hsecond : (∫v,(F v^2).trace ∂gaussianSample d m)≤8192 := by
    have he (v : Fin m → Fin d → ℝ) : (F v^2).trace=frobInner (F v) (F v) := by
      rw [frobInner,(hF v).eq,pow_two]
    calc
      _≤∫_v : Fin m → Fin d → ℝ,(8192 : ℝ) ∂gaussianSample d m :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v=>by
          rw [he];exact frobInner_self_nonneg _)) (integrable_const _)
          (Filter.Eventually.of_forall (fun v=>by
            rw [he];exact cappedRidgeResidual_frob_le v hlam))
      _=_ := by simp
  have ht:=fourth_trace_le_of_conditional_moments (μ:=gaussianPoint d) hd F G hF hG hFm hGm
    128 (by norm_num) hFb hGb hdel c 8192 (by norm_num) hiso hsecond
    (C₁/(lam^2*(d : ℝ)^3)) (C₂/(lam^4*(d : ℝ)^4)) hcross hfour
  exact ht.trans (ridge_fourth_moment_numerical_bound hd (by exact_mod_cast hm)
    hlam hlam1 hC₁ hC₂)

end EllipsoidFitting.Graph.RemainingScaffold

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold
open ProductVariance

theorem integral_ridgeRowDelta_trace_four_le {d m : ℕ} (hd : 0< d)
    (v0 : Fin m → Fin d → ℝ) (i : Fin m) (hzero : v0 i=0)
    {lam : ℝ} (hlam : 0< lam) :
    (∫z : Fin d → ℝ,(ridgeRowDelta v0 i lam z^4).trace ∂gaussianPoint d)≤
      (10 : ℝ)^32/(lam^4*(d : ℝ)^4) := by
  have hup : Measurable (fun z : Fin d → ℝ=>Function.update v0 i z) := by fun_prop
  have hm (a b : Fin d) : Measurable (fun z=>ridgeRowDelta v0 i lam z a b) :=
    ((measurable_cappedRidgeResidual_entry lam a b).comp hup).sub measurable_const
  have hb (z : Fin d → ℝ) (a b : Fin d) : |ridgeRowDelta v0 i lam z a b|≤(256 : ℝ) := by
    change |cappedRidgeResidual (Function.update v0 i z) lam a b-
      cappedRidgeResidual v0 lam a b|≤_
    exact (abs_sub _ _).trans ((add_le_add
      (cappedRidgeResidual_entry_abs_le _ hlam a b)
      (cappedRidgeResidual_entry_abs_le _ hlam a b)).trans_eq (by norm_num))
  exact (integral_trace_four_le_frob_fourth (ridgeRowDelta v0 i lam)
    (ridgeRowDelta_isSymm v0 i lam) hm hb).trans
      (integral_ridgeRowDelta_frob_fourth_le hd v0 i hzero hlam)

/-- A fourth matrix trace bound for the globally bounded smooth trace cap. -/
theorem integral_cappedRidgeResidual_fourth_le {d m : ℕ} (hd : 0< d)
    (hm : m≤ d^2) {lam : ℝ} (hlam : 0< lam) (hlam1 : lam≤1) :
    (∫v : Fin m → Fin d → ℝ,(cappedRidgeResidual v lam^4).trace ∂gaussianSample d m)≤
      (10 : ℝ)^34/(lam^4*(d : ℝ)) := by
  have hbase:=cappedRidgeResidual_fourth_trace_le_of_conditional hd hm hlam hlam1
    (by positivity : (0 : ℝ)≤10^20) (by positivity : (0 : ℝ)≤10^32)
  have hcross (i : Fin m) (v : Fin m → Fin d → ℝ) :
      (∫z : Fin d → ℝ,(cappedRidgeResidual (ridgeDeleteRow v i) lam^2*
        (cappedRidgeResidual (Function.update v i z) lam-
          cappedRidgeResidual (ridgeDeleteRow v i) lam)^2).trace ∂gaussianPoint d)≤
        (10 : ℝ)^20/(lam^2*(d : ℝ)^3) := by
    have hzero : ridgeDeleteRow v i i=0 := by simp [ridgeDeleteRow]
    have he (z : Fin d → ℝ) : Function.update (ridgeDeleteRow v i) i z=Function.update v i z := by
      funext j
      by_cases hj : j=i
      · subst j;simp
      · simp [ridgeDeleteRow,hj]
    simpa only [ridgeRowDelta,he] using integral_ridgeRowDelta_cross_le hd
      (ridgeDeleteRow v i) i hzero hlam
  have hfour (i : Fin m) (v : Fin m → Fin d → ℝ) :
      (∫z : Fin d → ℝ,((cappedRidgeResidual (Function.update v i z) lam-
        cappedRidgeResidual (ridgeDeleteRow v i) lam)^4).trace ∂gaussianPoint d)≤
        (10 : ℝ)^32/(lam^4*(d : ℝ)^4) := by
    have hzero : ridgeDeleteRow v i i=0 := by simp [ridgeDeleteRow]
    have he (z : Fin d → ℝ) : Function.update (ridgeDeleteRow v i) i z=Function.update v i z := by
      funext j
      by_cases hj : j=i
      · subst j;simp
      · simp [ridgeDeleteRow,hj]
    simpa only [ridgeRowDelta,he] using integral_ridgeRowDelta_trace_four_le hd
      (ridgeDeleteRow v i) i hzero hlam
  exact (hbase hcross hfour).trans
    (div_le_div_of_nonneg_right (by norm_num : (8192 : ℝ)^2+6*10^20+3*10^32≤10^34)
      (by positivity))

end EllipsoidFitting.Graph.RemainingScaffold
