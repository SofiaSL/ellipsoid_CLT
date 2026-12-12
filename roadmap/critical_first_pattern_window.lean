import roadmap.critical_first_capped_window
import roadmap.critical_first_excess_bound
import roadmap.critical_first_minimum_taylor
import roadmap.critical_first_matching_taylor

/-! # The seven-fourths window from first-location pattern estimates

On the calibrated samples for any fixed moment exponent above two, control
the minimum polynomial and its unsigned Taylor remainder, and count the
discounted positive-excess patterns. These estimates supply the first
activation location with the same decay exponent as the later locations. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape
open private sevenFourthsMomentSlack_bounds from roadmap.critical_first_capped_window

/-- On the capped first input the degree-four minimum polynomial and the
absolute mass controlling its remainder have different growth allowances.
The positive-excess count retains the discount for each deficit above five. -/
def CappedActivationPatternEstimates (p ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop,
    let f := retainedWith ε c S d
    let g := f.filter (HorizontalTasks.cappedTree ε d)
    let T := firstMomentTreeCutoff d
    let x := 4*((m d:ℝ)/(d:ℝ)^2)-1
    firstMinimumTaylor ε d T g x ≤ C*(d:ℝ)^(3-p) ∧
      firstCriticalMinimumMass ε d T g ≤ C*(d:ℝ)^(3-p+62/75) ∧
      firstUnpaidExcessCount ε d T g ≤ C*(d:ℝ)^(4-p) ∧
      LaterActivationWordsAt p C ε d (m d) f

private theorem minimum_power_of_taylor {d p v t m C E : ℝ} (hd : 0 < d) (hE : 0 ≤ E)
    (he : |d^3*v-t| ≤ E*d^(-(62/75:ℝ))*m)
    (ht : t ≤ C*d^(3-p)) (hm : m ≤ C*d^(3-p+62/75)) :
    v ≤ (1+E)*C*d^(-p) := by
  have hb := (abs_le.mp he).2.trans (mul_le_mul_of_nonneg_left hm
    (mul_nonneg hE (Real.rpow_nonneg hd.le _)))
  have hx : E*d^(-(62/75:ℝ))*(C*d^(3-p+62/75)) = E*C*d^(3-p) := by
    calc _ = E*C*(d^(-(62/75:ℝ))*d^(3-p+62/75)) := by ring
         _ = _ := by rw [←Real.rpow_add hd,show -(62/75:ℝ)+(3-p+62/75)=3-p by ring]
  rw [hx] at hb
  have hnum : d^3*v ≤ (1+E)*C*d^(3-p) := by linarith only [hb,ht]
  rw [sub_eq_add_neg,Real.rpow_add hd,Real.rpow_ofNat] at hnum
  apply (mul_le_mul_iff_right₀ (pow_pos hd 3)).mp
  exact hnum.trans_eq (by ring)

private theorem excess_power_of_count {d p v m C K : ℝ} (hd : 0 < d) (hK : 0 ≤ K)
    (he : |v| ≤ (K/d^4)*m) (hm : m ≤ C*d^(4-p)) : v ≤ K*C*d^(-p) := by
  apply (le_abs_self v).trans (he.trans ((mul_le_mul_of_nonneg_left hm (div_nonneg hK (by positivity))).trans_eq ?_))
  rw [sub_eq_add_neg,Real.rpow_add hd,Real.rpow_ofNat]
  field_simp [hd.ne']

private theorem add_pattern_scales (E K C t : ℝ) : (1+E)*C*t + K*C*t = (1+E+K)*C*t := by ring

/-- For any p>2 the three pattern estimates at the first location, the
later activation estimates, and the two vertical estimates on the same
calibrated sample families suffice for the exact 7/4 window. -/
theorem seven_fourths_of_first_pattern_estimates {p : ℝ} (hp : 2 < p)
    (patterns : OnSevenFourthsMomentFamilies hp (CappedActivationPatternEstimates p))
    (base : OnSevenFourthsMomentFamilies hp VerticalPolynomial.TransverseBaseTask)
    (pairing : OnSevenFourthsMomentFamilies hp (VerticalPolynomial.ReferencePairingPower (1/5))) :
    CriticalWindow (1/4) := by
  apply seven_fourths_of_capped_eighth_above_two hp _ base pairing
  intro m c fam
  let τ := sevenFourthsMomentSlack p
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds hp
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hu : τ < 1/2 := by dsimp [τ]; linarith
  let K := (2:ℝ)^330*Real.exp 1
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg (by norm_num) _) (Real.exp_pos _).le
  obtain ⟨C,hC,hW⟩ := patterns fam
  obtain ⟨E,hE,happrox⟩ := calibrated_first_minimum_taylor hτ hu hlo hhi.le fam
  have hgrowth : C ≤ (1+E+K)*C :=
    (one_mul C).symm.le.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hE).trans (le_add_of_nonneg_right hK)) hC)
  refine ⟨(1+E+K)*C,hC.trans hgrowth,?_⟩
  filter_upwards [hW,happrox,calibrated_first_unpaid_excess_count hτ hu fam,
    eventually_gt_atTop (0:ℕ)] with d hW happrox hexcess hd
  let f := retainedWith τ c (witness hτ hu).size d
  let g := f.filter (HorizontalTasks.cappedTree τ d)
  let T := firstMomentTreeCutoff d
  have hsub : g.support ⊆ f.support := Finset.filter_subset _ _
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  constructor
  · have hmin := minimum_power_of_taylor hd' hE (happrox g hsub T) hW.1 hW.2.1
    have hexc := excess_power_of_count hd' hK (hexcess g hsub T) hW.2.2.1
    change firstUnpaidEighthWords τ d (m d) T g ≤ _
    rw [firstUnpaidEighthWords_eq_minimum_add_excess hd]
    exact (add_le_add hmin hexc).trans_eq (add_pattern_scales E K C _)
  · intro n hn hD
    exact (hW.2.2.2 n hn hD).imp
      (fun h => h.trans (mul_le_mul_of_nonneg_right hgrowth (Real.rpow_nonneg hd'.le _)))
      (fun h => h.trans (mul_le_mul_of_nonneg_right hgrowth (Real.rpow_nonneg hd'.le _)))

/-- The two minimum estimates use the patterns left after paying the isomorphism
budget over pairings of the sixteen trees. -/
def CappedActivationMatchingEstimates (p ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop,
    let f := retainedWith ε c S d
    let g := f.filter (HorizontalTasks.cappedTree ε d)
    let T := firstMomentTreeCutoff d
    firstMatchingTaylor p ε d (m d) T g ≤ C*(d:ℝ)^(3-p) ∧
      firstMatchingMass p ε d T g ≤ C*(d:ℝ)^(3-p+62/75) ∧
      firstUnpaidExcessCount ε d T g ≤ C*(d:ℝ)^(4-p) ∧
      LaterActivationWordsAt p C ε d (m d) f

private theorem minimum_power_of_matching {d p v t m C E : ℝ} (hd : 0 < d) (hE : 0 ≤ E)
    (he : d^3*v ≤ t + E*d^(-(62/75:ℝ))*m + E*d^(3-p))
    (ht : t ≤ C*d^(3-p)) (hm : m ≤ C*d^(3-p+62/75)) :
    v ≤ ((1+E)*C+E)*d^(-p) := by
  have hm' := mul_le_mul_of_nonneg_left hm (mul_nonneg hE (Real.rpow_nonneg hd.le (-(62/75:ℝ))))
  have hcost : E*d^(-(62/75:ℝ))*(C*d^(3-p+62/75)) = E*C*d^(3-p) := by
    rw [show E*d^(-(62/75:ℝ))*(C*d^(3-p+62/75))=E*C*(d^(-(62/75:ℝ))*d^(3-p+62/75)) by ring,
      ←Real.rpow_add hd,show -(62/75:ℝ)+(3-p+62/75)=3-p by ring]
  rw [hcost] at hm'
  have hnum : d^3*v ≤ ((1+E)*C+E)*d^(3-p) := by linarith only [he,ht,hm']
  rw [sub_eq_add_neg,Real.rpow_add hd,Real.rpow_ofNat] at hnum
  exact (mul_le_mul_iff_right₀ (pow_pos hd 3)).mp (hnum.trans_eq (by ring))

private theorem add_matching_scales (E K C t : ℝ) :
    ((1+E)*C+E)*t + K*C*t = ((1+E+K)*C+E)*t := by ring

/-- The seven-fourths window from the matching-restricted minimum polynomial,
its unsigned remainder mass, and the weighted excess count. -/
theorem seven_fourths_of_first_matching_estimates {p : ℝ} (hp : 2 < p)
    (patterns : OnSevenFourthsMomentFamilies hp (CappedActivationMatchingEstimates p))
    (base : OnSevenFourthsMomentFamilies hp VerticalPolynomial.TransverseBaseTask)
    (pairing : OnSevenFourthsMomentFamilies hp (VerticalPolynomial.ReferencePairingPower (1/5))) :
    CriticalWindow (1/4) := by
  apply seven_fourths_of_capped_eighth_above_two hp _ base pairing
  intro m c fam
  let τ := sevenFourthsMomentSlack p
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds hp
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hu : τ < 1/2 := by dsimp [τ]; linarith
  let K := (2:ℝ)^330*Real.exp 1
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg (by norm_num) _) (Real.exp_pos _).le
  obtain ⟨C,hC,hW⟩ := patterns fam
  obtain ⟨E,hE,happrox⟩ := calibrated_first_matching_taylor hτ hu hlo hhi.le fam p
  have hgrowth : C ≤ (1+E+K)*C+E :=
    ((one_mul C).symm.le.trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right hE).trans (le_add_of_nonneg_right hK)) hC)).trans (le_add_of_nonneg_right hE)
  refine ⟨(1+E+K)*C+E,hC.trans hgrowth,?_⟩
  filter_upwards [hW,happrox,calibrated_first_unpaid_excess_count hτ hu fam,
    eventually_gt_atTop (0:ℕ)] with d hW happrox hexcess hd
  let f := retainedWith τ c (witness hτ hu).size d
  let g := f.filter (HorizontalTasks.cappedTree τ d)
  let T := firstMomentTreeCutoff d
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  constructor
  · have hmin := minimum_power_of_matching hd' hE (happrox (HorizontalTasks.cappedTree τ d) T) hW.1 hW.2.1
    have hexc := excess_power_of_count hd' hK (hexcess g (Finset.filter_subset _ _) T) hW.2.2.1
    change firstUnpaidEighthWords τ d (m d) T g ≤ _
    rw [firstUnpaidEighthWords_eq_minimum_add_excess hd]
    exact (add_le_add hmin hexc).trans_eq (add_matching_scales E K C _)
  · intro n hn hD
    exact (hW.2.2.2 n hn hD).imp
      (fun h => h.trans (mul_le_mul_of_nonneg_right hgrowth (Real.rpow_nonneg hd'.le _)))
      (fun h => h.trans (mul_le_mul_of_nonneg_right hgrowth (Real.rpow_nonneg hd'.le _)))

end EllipsoidFitting.Roadmap
