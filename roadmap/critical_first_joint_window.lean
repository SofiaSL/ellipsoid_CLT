import roadmap.critical_first_joint_addresses
import roadmap.critical_first_excess_circle_series
import roadmap.critical_vertical_native_band

/-! # The minimum circle estimate with all address costs paid

The second tree-cost moment pays for a joint choice of free row addresses and
marked columns. Consequently the normalized matrix counting distinct column
relations has the full dimension allowance d^(3-p). -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape
open private costFactor calibrated_cost_rows from roadmap.critical_first_branch_moments

/-- All row extensions and the six marked column addresses together cost a
dimension-independent constant in the calibrated selected minimum moment. -/
theorem calibrated_first_joint_circle_kernel :
    CalibratedFirstKernel (fun {_} => firstSelectedCircleKernel) := by
  intro ε hε hu m c fam
  obtain ⟨K,hK⟩ := first_selected_patterns_le_joint_circle_count
  let G : FirstLocationCountKernel := fun {_} ε d T P x y => (K:ℝ)*firstSelectedCircleKernel ε d T P x y
  have hG {f : DerivationTree →₀ ℝ} (d T : ℕ) (P : FirstPatternSelector) (x y : FirstHalfWord f) :
      0 ≤ G ε d T P x y := by
    dsimp only [G,firstSelectedCircleKernel]
    split <;> positivity
  have entry {f : DerivationTree →₀ ℝ} (d T : ℕ) (P : FirstPatternSelector)
      (hP : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) (x y : FirstHalfWord f) :
      firstMinimumKernel ε d T P x y ≤ costFactor x*costFactor y*G ε d T P x y := by
    let ts := firstJoinedTrees x y
    have hr : ((P ts).card:ℝ) ≤ (K:ℝ)*(∏ i, (2*((ts i).cost:ℝ)+2))*firstSelectedCircleCompletions P ts := by
      exact_mod_cast hK (Fin.append x y) P hP
    have hprod : (∏ i, (2*((ts i).cost:ℝ)+2)) = costFactor x*costFactor y := by
      simp only [ts,firstJoinedTrees,Fin.prod_univ_add (a:=8) (b:=8),Fin.append_left,Fin.append_right,costFactor]
    rw [hprod] at hr
    unfold firstMinimumKernel G firstSelectedCircleKernel
    change (if activationCopiesFit ε d (some T) ts then _ else _) ≤
      _*((K:ℝ)*(if activationCopiesFit ε d (some T) ts then _ else _))
    split_ifs
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr (by positivity)) (by positivity)).trans_eq (by ring)
    · simp
  obtain ⟨B,hB,hbound⟩ := calibrated_cost_rows hε hu fam G hG entry
  refine ⟨B*K,mul_nonneg hB (Nat.cast_nonneg _),?_⟩
  filter_upwards [hbound] with d hb f₀ keep _ f T P hP p C hC row col
  have hk := Nat.cast_nonneg (α:=ℝ) K
  apply (hb keep T P hP p (K*C) (mul_nonneg hk hC) _ _).trans_eq
  · ring
  · intro x
    dsimp only [G]
    rw [←Finset.mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left (row x) hk
  · intro y
    dsimp only [G]
    rw [←Finset.mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left (col y) hk

/-- The circle matrix needs row and column sums O(d^(3-p)) for any chosen p>2. -/
theorem seven_fourths_of_joint_circle_estimates {p : ℝ} (hp : 2 < p)
    (patterns : OnSevenFourthsMomentFamilies hp
      (CappedActivationKernelEstimates (fun {_} => firstSelectedCircleKernel) p))
    (base : OnSevenFourthsMomentFamilies hp VerticalPolynomial.TransverseBaseTask)
    (pairing : OnSevenFourthsMomentFamilies hp (VerticalPolynomial.ReferencePairingPower (1/5))) :
    CriticalWindow (1/4) :=
  seven_fourths_of_first_kernel_estimates hp _ calibrated_first_joint_circle_kernel patterns base pairing

open private sevenFourthsMomentSlack_bounds from roadmap.critical_first_capped_window

/-- The signed vertical test can use just the native tree and stem polynomial. -/
theorem seven_fourths_of_joint_circles_and_native_path {p : ℝ} (hp : 2 < p)
    (circles : OnSevenFourthsMomentFamilies hp (CappedActivationAllCircleEstimatesAt (3-p) p))
    (base : OnSevenFourthsMomentFamilies hp VerticalPolynomial.TransverseBaseTask)
    (path : OnSevenFourthsMomentFamilies hp (VerticalPolynomial.NativePathPower (1/5))) :
    CriticalWindow (1/4) := by
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds hp
  have hτ : 0 < sevenFourthsMomentSlack p := by linarith
  have hu : sevenFourthsMomentSlack p < 1/2 := by linarith
  refine seven_fourths_of_joint_circle_estimates hp ?_ base ?_
  · intro m c fam
    exact first_circle_of_all_circles hτ hu fam (circles fam)
  · intro m c fam
    exact VerticalPolynomial.reference_pairing_of_native_path hτ hu hhi.le (by norm_num) fam (path fam)

/-- The native polynomial needs only the signed cross moments within the
overlapping range of row counts. At beta=1/5, any power below 12/5 for their
unnormalized sum suffices. -/
theorem seven_fourths_of_joint_circles_and_native_band {p : ℝ} (hp : 2 < p)
    (circles : OnSevenFourthsMomentFamilies hp (CappedActivationAllCircleEstimatesAt (3-p) p))
    (base : OnSevenFourthsMomentFamilies hp VerticalPolynomial.TransverseBaseTask)
    (band : OnSevenFourthsMomentFamilies hp (VerticalPolynomial.NativeBandPower (1/5))) :
    CriticalWindow (1/4) := by
  apply seven_fourths_of_joint_circles_and_native_path hp circles base
  intro m c fam
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds hp
  have hτ : 0 < sevenFourthsMomentSlack p := by linarith
  have hu : sevenFourthsMomentSlack p < 1/2 := by linarith
  exact VerticalPolynomial.native_path_of_band_power hτ hu hhi.le fam (band fam)

end EllipsoidFitting.Roadmap
