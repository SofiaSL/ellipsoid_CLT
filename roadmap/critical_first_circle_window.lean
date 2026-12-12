import roadmap.critical_first_completion_window
import roadmap.critical_first_circle_count

/-! # The seven-fourths criterion using circle relations

At each prescribed list of branch addresses, retain only the distinct circle
relations that extend to a selected minimum pattern. A polynomial bound on
row extensions then converts circle-kernel estimates to the fixed-address
completion estimates at the first location.
-/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  OriginalEstimatesProof.CorePhysical OriginalEstimatesProof.ActualMixedCollision
  HorizontalJoin ProfileEscape ShortCollision
open private sevenFourthsMomentSlack_bounds from roadmap.critical_first_capped_window

private abbrev Positions := Fin (2*4*(0+2))

/-- A universal fourth-degree cost factor bounds the whole fixed-address kernel
by the kernel of distinct circle relations at every pair of supported half words. -/
theorem first_selected_branch_kernel_le_circle :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ) (P : FirstPatternSelector),
      (∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) → ∀ x y : FirstHalfWord f,
        let ts := firstJoinedTrees x y
        firstSelectedBranchKernel ε d T P x y ≤
          K*(1+∑ i, ((ts i).cost:ℝ))^4*firstSelectedCircleKernel ε d T P x y := by
  obtain ⟨K,hK⟩ := first_minimum_patterns_le_circle_count
  refine ⟨K,?_⟩
  intro f ε d T P hP x y
  let ts := firstJoinedTrees x y
  have hmax : firstSelectedPatternCompletions P ts ≤
      K*(1+∑ i, (ts i).cost)^4*firstSelectedCircleCompletions P ts := by
    apply Finset.sup_le
    intro A hA
    let F := (P ts).filter fun p => realizesBranchAddresses ts p A
    have he := hK (Fin.append x y) F (fun p hp => hP ts (Finset.mem_filter.mp hp).1)
    apply he.trans
    exact Nat.mul_le_mul_left _ (Finset.le_sup (s:=Finset.univ)
      (f:=fun A => (((P ts).filter fun p => realizesBranchAddresses ts p A).image TraceOverlapPattern.circle).card) hA)
  have hr : (firstSelectedPatternCompletions P ts:ℝ) ≤
      K*(1+∑ i, ((ts i).cost:ℝ))^4*firstSelectedCircleCompletions P ts := by exact_mod_cast hmax
  unfold firstSelectedBranchKernel firstSelectedCircleKernel
  change (if activationCopiesFit ε d (some T) ts then _ else _) ≤
    _*(if activationCopiesFit ε d (some T) ts then _ else _)
  split_ifs
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr (by positivity)) (by positivity)).trans_eq (by ring)
  · simp

private theorem scheduled_cost (r : ℕ) {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ ts : Positions → DerivationTree, (∀ i, ts i ∈ f.support) →
        (1+∑ i, ((ts i).cost:ℝ))^r ≤ B*(d:ℝ)^((r:ℝ)*exponent ε) := by
  let L := 1+32*(witnessCutoff+1)
  have hw := witnessCutoff_pos.le
  have hL : 0 ≤ L := by dsimp [L]; linarith
  refine ⟨L^r,pow_nonneg hL _,?_⟩
  filter_upwards [calibrated_profile_inputs hε hu fam] with d hd f ts hts
  let S := (witness hε hu).size d
  have hS := (witness_size_le hε hu d).trans <| mul_le_mul_of_nonneg_left (degree_bounds hu hd.1).2 (by linarith)
  have hcost : (∑ i, ((ts i).cost:ℝ)) ≤ 16*(S:ℝ) := by
    calc _ ≤ ∑ _ : Positions, (S:ℝ) := Finset.sum_le_sum fun i _ => by
              exact_mod_cast hd.2.2.2.2.1 (ts i) (hts i)
         _ = _ := by simp [Positions]
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd.1
  have hκ := Real.one_le_rpow hd1 (exponent_pos hu).le
  have hb : 1+∑ i, ((ts i).cost:ℝ) ≤ L*(d:ℝ)^(exponent ε) := by
    dsimp only [S] at hcost
    dsimp only [L]
    linarith only [hS,hκ,hcost]
  apply (pow_le_pow_left₀ (by positivity) hb r).trans_eq
  rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg d),mul_comm (exponent ε)]

/-- The circle relations extending a fixed list of branch addresses enter the
minimum Schur tests. Four powers of the tree cutoff cover the row extensions. -/
def CappedActivationCircleEstimates (p ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop,
    let f := retainedWith ε c S d
    let g := f.filter (HorizontalTasks.cappedTree ε d)
    let T := firstMomentTreeCutoff d
    let b := ⌊(d:ℝ)^(3-p)⌋₊
    let P := firstBalancedStemResidualAt d b
    (∀ x : FirstHalfWord g, ∑ y, firstSelectedCircleKernel ε d T P x y ≤ C*(d:ℝ)^(3-p-4*exponent ε)) ∧
    (∀ y : FirstHalfWord g, ∑ x, firstSelectedCircleKernel ε d T P x y ≤ C*(d:ℝ)^(3-p-4*exponent ε)) ∧
    firstSelectedExcessCount d g (firstExcessOrbitResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊) ≤ C*(d:ℝ)^(4-p) ∧
    LaterActivationWordsAt p C ε d (m d) f

/-- On each calibrated family the circle-only tests imply the full completion
requirements on every capped first-location sample. -/
theorem completion_estimates_of_circle_estimates {p ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c)
    (h : CappedActivationCircleEstimates p ε m c (witness hε hu).size) :
    CappedActivationCompletionEstimates p ε m c (witness hε hu).size := by
  obtain ⟨K,hK⟩ := first_selected_branch_kernel_le_circle
  obtain ⟨B,hB,hcost⟩ := scheduled_cost 4 hε hu fam
  obtain ⟨C,hC,hh⟩ := h
  let L := (K:ℝ)*B
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) hB
  have hg : C ≤ (1+L)*C := by nlinarith only [mul_nonneg hL hC]
  refine ⟨(1+L)*C,hC.trans hg,?_⟩
  filter_upwards [hcost,hh,eventually_gt_atTop (0:ℕ)] with d hc hw hd
  let f := retainedWith ε c (witness hε hu).size d
  let g := f.filter (HorizontalTasks.cappedTree ε d)
  let T := firstMomentTreeCutoff d
  let b := ⌊(d:ℝ)^(3-p)⌋₊
  let P := firstBalancedStemResidualAt d b
  let κ := (4:ℝ)*exponent ε
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hsub : g.support ⊆ f.support := Finset.filter_subset _ _
  have hP ts : P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts :=
    (firstBalancedStemResidualAt_subset d b ts).trans (Finset.filter_subset _ _)
  have hentry (x y : FirstHalfWord g) :
      firstSelectedBranchKernel ε d T P x y ≤ (L*(d:ℝ)^κ)*firstSelectedCircleKernel ε d T P x y := by
    let ts := firstJoinedTrees x y
    have hk : 0 ≤ firstSelectedCircleKernel ε d T P x y := by
      dsimp only [firstSelectedCircleKernel]
      split <;> positivity
    have hbound := hc ts (fun i => hsub (Fin.append x y i).property)
    apply (hK ε d T P hP x y).trans
    apply mul_le_mul_of_nonneg_right _ hk
    exact (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg K)).trans_eq (mul_assoc ..).symm
  have close {s : ℝ} (he : s ≤ C*(d:ℝ)^(3-p-κ)) :
      (L*(d:ℝ)^κ)*s ≤ (1+L)*C*(d:ℝ)^(3-p) := by
    apply (mul_le_mul_of_nonneg_left he (mul_nonneg hL (Real.rpow_nonneg hd'.le _))).trans
    have hpow : (d:ℝ)^κ*(d:ℝ)^(3-p-κ) = (d:ℝ)^(3-p) := by rw [←Real.rpow_add hd']; congr 1; ring
    calc _ = L*C*((d:ℝ)^κ*(d:ℝ)^(3-p-κ)) := by ring
         _ ≤ _ := by rw [hpow]; exact mul_le_mul_of_nonneg_right (by nlinarith only [hC]) (Real.rpow_nonneg hd'.le _)
  obtain ⟨hrow,hcol,hex,hlater⟩ := hw
  refine ⟨fun x => ?_,fun y => ?_,hex.trans (mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hd'.le _)),?_⟩
  · apply (Finset.sum_le_sum (fun y _ => hentry x y)).trans
    rw [←Finset.mul_sum]
    exact close (hrow x)
  · apply (Finset.sum_le_sum (fun x _ => hentry x y)).trans
    rw [←Finset.mul_sum]
    exact close (hcol y)
  · intro n hn hD
    exact (hlater n hn hD).imp (fun h => h.trans (mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hd'.le _)))
      (fun h => h.trans (mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hd'.le _)))

/-- The seven-fourths window follows from the fixed-address circle row and
column estimates and the remaining excess, later-location and vertical estimates. -/
theorem seven_fourths_of_first_circle_estimates {p : ℝ} (hp : 2 < p)
    (circles : OnSevenFourthsMomentFamilies hp (CappedActivationCircleEstimates p))
    (base : OnSevenFourthsMomentFamilies hp VerticalPolynomial.TransverseBaseTask)
    (pairing : OnSevenFourthsMomentFamilies hp (VerticalPolynomial.ReferencePairingPower (1/5))) :
    CriticalWindow (1/4) := by
  apply seven_fourths_of_first_completion_estimates hp _ base pairing
  intro m c fam
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds hp
  have hτ : 0 < sevenFourthsMomentSlack p := by linarith
  have hu : sevenFourthsMomentSlack p < 1/2 := by linarith
  exact completion_estimates_of_circle_estimates hτ hu fam (circles fam)

/-- The exact exponent of the circle-kernel test at eighth-moment power 2.01. -/
theorem first_circle_power_at_201_100 :
    3-(201/100:ℝ)-4*exponent (sevenFourthsMomentSlack (201/100)) = 787/1200 := by
  norm_num [sevenFourthsMomentSlack,exponent,min_def]

end EllipsoidFitting.Roadmap
