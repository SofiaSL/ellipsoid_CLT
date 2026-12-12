import roadmap.retained_third_cost
import roadmap.critical_fluctuation_level_upper

/-! # The third cost moment on the two calibrated tree families -/

open Filter Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.RetainedCost
open Quantitative Graph Graph.ProperRecursion
open private third_from_linear_tail from roadmap.retained_third_cost

private theorem coefficient_third_bound {D K : ℕ} (hD : D ≤ 12*K+2)
    (b : ℕ → ℝ) (hA : 0 < ∑ j : Fin (D+1), b j.val^2)
    {a : ℝ} (ha' : a ≤ ∑ j : Fin (D+1), b j.val^2)
    (coeff : ∀ j : Fin (D+1), 1 < j.val → b j.val^2 = a*(activationCoefficients K j.val)^2) :
    thirdOffspringMoment (OffspringLaw.ofSquaredCoefficients (fun j : Fin (D+1) => b j.val) hA) ≤
      (3*1025*(800000:ℝ)^3)*(1+Real.log D) := by
  apply third_from_linear_tail _ hD
  intro T ht hT
  let J := Finset.univ.filter (fun j : Fin (D+1) => T < j.val)
  let V := ∑ j ∈ J, (activationCoefficients K j.val)^2
  have ev : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (∑ j ∈ J,b j.val^2/(∑ i : Fin (D+1),b i.val^2)) ≤ _
  rw [←Finset.sum_div]
  have eq : (∑ j ∈ J, b j.val^2)=a*V := by
    rw [show V=∑ j ∈ J, (activationCoefficients K j.val)^2 from rfl,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => coeff j (ht.trans_lt (Finset.mem_filter.mp hj).2)
  rw [eq]
  apply le_trans _ (ShortCollision.activation_squares_tail_linear ht hT (D:=D))
  change a*V/(∑ i : Fin (D+1),b i.val^2) ≤ V
  apply (div_le_iff₀ hA).2
  simpa only [mul_comm V] using mul_le_mul_of_nonneg_right ha' ev

/-- The third cost moment of either signed calibrated expansion is bounded by
a constant times one plus the logarithm of its maximum arity. -/
theorem calibrated_third_cost {η : ℝ} {slack margin : ℕ → ℝ} (P : WitnessGeometry η slack margin) :
    ∀ᶠ d : ℕ in atTop,
      let C : ℝ := 1000000000000000*(1+(3*1025*(800000:ℝ)^3)*(1+Real.log (P.arity d)))
      (∑ t ∈ (P.primalExpansion d).support, (P.aspectMinus d)^t.cost*(P.primalExpansion d t)^2*(t.cost:ℝ)^3) ≤ C ∧
      (∑ t ∈ (P.dualExpansion d).support, (P.aspectPlus d)^t.cost*(P.dualExpansion d t)^2*(t.cost:ℝ)^3) ≤ C := by
  filter_upwards [P.eventually_primal_mass, P.eventually_dual_mass, P.eventually_dual_mass_eq,
    P.eventually_scalar_parameters,P.degree_tendsto.eventually positiveLocalizedOffspringLaw_moment_bounds] with d hm hp heq hpar hlaw
  let K := P.degree d
  let γ := P.aspectPlus d
  have hρ := hpar.2.2.2.1
  have hρ1 := hpar.2.2.2.2.1
  have hcrit := hpar.2.2.2.2.2.1
  have hA : dualRatio γ * (∑ j, positiveLocalizedOffspringCoefficients K j^2) ≤ 1 := by
    rw [positiveLocalizedOffspringCoefficients_mass]; exact hcrit
  have hC : positiveLocalizedOffspringCoefficients K 0 ≠ 0 := by
    have hc := hpar.2.2.2.2.2.2.1
    change 1/2 ≤ positiveLocalizedOffspringCoefficients K 0 at hc
    linarith only [hc]
  have enlarge {x y : ℝ} (h : x ≤ y) : 1000000000000000*(1+x) ≤ 1000000000000000*(1+y) := by linarith only [h]
  constructor
  · refine (retained_third_cost _ _ _ _ hm.1 hpar.1 (by linarith only [hpar.2.1]) hm.2 ?_ ?_).trans ?_
    · change (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) => primalActivationCoefficients K j.val) _).mean ≤ 8/9
      rw [primalActivationCoefficients_law]; exact hlaw.1
    · change (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) => primalActivationCoefficients K j.val) _).secondMoment ≤ 32
      rw [primalActivationCoefficients_law]; exact hlaw.2
    · apply enlarge
      apply coefficient_third_bound (K:=K) le_rfl _ _ (a:=1)
      · apply LE.le.trans_eq _ (P.primal_mass_eq d).symm
        change 1 ≤ activationMass (fun x => (positiveLocalizedActivation K).eval x)
        linarith only [positiveLocalizedActivation_gap_nonneg K]
      · intro j _
        change (-activationCoefficients K j.val)^2=1*(activationCoefficients K j.val)^2
        rw [neg_sq,one_mul]
  · refine (retained_third_cost _ _ _ _ hp.1 (by linarith only [hpar.2.2.1.1]) hpar.2.2.1.2 hp.2 ?_ ?_).trans ?_
    · change (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) => dualActivationCoefficients K (dualRatio γ) j.val) _).mean ≤ 8/9
      rw [dualActivationCoefficients_law K _ hρ hA hC]
      exact (dualOffspringLaw_mean_le _ _ hρ hA hC (positiveLocalizedOffspringCoefficients_mass_pos K)).trans hlaw.1
    · change (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) => dualActivationCoefficients K (dualRatio γ) j.val) _).secondMoment ≤ 32
      rw [dualActivationCoefficients_law K _ hρ hA hC]
      exact (dualOffspringLaw_secondMoment_le _ _ hρ hA hC (positiveLocalizedOffspringCoefficients_mass_pos K)).trans hlaw.2
    · apply enlarge
      apply coefficient_third_bound (K:=K) le_rfl _ _ (a:=(dualRatio γ)^2)
      · apply LE.le.trans_eq _ heq.symm
        calc (dualRatio γ)^2=(dualRatio γ)*(dualRatio γ) := pow_two _
             _ ≤ _ := mul_le_of_le_one_right hρ.le hρ1
      · intro j hj
        rw [P.dualCoefficients_positive_arity d j.val (by omega),mul_pow]
        rfl

end EllipsoidFitting.Roadmap.RetainedCost
