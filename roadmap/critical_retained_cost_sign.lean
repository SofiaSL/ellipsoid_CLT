import roadmap.near_optimal_window

/-! # Opposite signs at the same retained tree cost

On both calibrated families a single stem of length four and a zero-stem
root with four leaf children have cost five and opposite coefficient signs. -/

open Filter Topology
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion

private theorem retained_cost_five_pair (c : ℕ → ℝ) {K D S : ℕ} (hK : 4 ≤ K)
    (hD : 4 ≤ D) (hS : 5 ≤ S) :
    ∃ u v : DerivationTree, u.cost = 5 ∧ v.cost = 5 ∧
      retained c K D S u = c 0 ∧ retained c K D S v = c 4*(c 0)^4 := by
  let t := DerivationTree.node 0 []
  let u := DerivationTree.node 4 []
  let v := DerivationTree.node 0 [t,t,t,t]
  have hu : u.cost = 5 := by simp [u]
  have hv : v.cost = 5 := by simp [v,t]
  refine ⟨u,v,hu,hv,?_,?_⟩
  · change retainedCoefficient c K D S u = _
    norm_num [retainedCoefficient,hu,hS,u,fullCoefficient,hK]
  · change retainedCoefficient c K D S v = _
    norm_num [retainedCoefficient,hv,hS,v,t,fullCoefficient,hD]
    ring_nf
    simp

/-- Cost alone does not determine the sign of a retained coefficient, even
on either of the actual calibrated families at every sufficiently large dimension. -/
theorem calibrated_retained_opposite_signs_at_cost_five {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∃ u v : DerivationTree, u.cost = 5 ∧ v.cost = 5 ∧
      retainedWith ε c (witness hε hu).size d u * retainedWith ε c (witness hε hu).size d v < 0 := by
  let P := witness hε hu
  have h4 : chebCoeff outerF 4 < 0 := by
    change chebCoeff outerF (2*1+2) < 0
    rw [chebCoeff_outerF_even]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hmode := (degree_tendsto hu).eventually ((positiveLocalizedActivation_coefficient_tendsto 4).eventually_lt_const h4)
  filter_upwards [P.eventually_scalar_parameters,P.slack_pos,hmode,(degree_tendsto hu).eventually (eventually_ge_atTop 5)]
    with d hp hs h4 hk
  rcases hp with ⟨_,_,_,hr,_,_,hc,_,hf,_⟩
  have h0 : 0 < P.constant d := by linarith
  have hF : 0 < P.dualFactor d := lt_of_lt_of_le (mul_pos hr (by linarith)) hf
  have h4' : P.coefficients d 4 < 0 := by
    change activationCoefficients (degree ε d) 4 < 0
    simpa only [WitnessGeometry.coefficients,activationCoefficients, show (4:ℕ) ≠ 1 by decide,ite_false] using h4
  have hs5 : 5 ≤ P.size d := by
    change 5 ≤ ⌈witnessCutoff*(degree ε d:ℝ)⌉₊
    apply (Nat.cast_le (α:=ℝ)).mp
    apply le_trans _ (Nat.le_ceil _)
    norm_num [witnessCutoff]
    linarith only [show (5:ℝ) ≤ degree ε d by exact_mod_cast hk]
  obtain ⟨u,v,hu,hv,heu,hev⟩ := retained_cost_five_pair (c d) (K:=degree ε d) (D:=12*degree ε d+2)
    (by omega) (by omega) hs5
  refine ⟨u,v,hu,hv,?_⟩
  unfold retainedWith
  rw [heu,hev]
  rcases fam with ⟨_,hc'⟩ | ⟨_,hc'⟩
  · rw [hc']
    change -(P.constant d) * (-(P.coefficients d 4) * (-(P.constant d))^4) < 0
    apply mul_neg_of_neg_of_pos (neg_neg_of_pos h0)
    exact mul_pos (neg_pos.mpr h4') (by rw [show (4:ℕ)=2*2 by decide, pow_mul]; exact sq_pos_of_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr h0.ne')))
  · rw [hc',P.toWitnessGeometry.dualCoefficients_zero,P.toWitnessGeometry.dualCoefficients_positive_arity d 4 (by decide)]
    apply mul_neg_of_pos_of_neg (mul_pos h0 hF)
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr h4') (by positivity)

end EllipsoidFitting.Roadmap
