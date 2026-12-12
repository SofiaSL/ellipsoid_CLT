import roadmap.critical_first_balanced_fibers
import roadmap.critical_first_excess_matchings
import roadmap.critical_first_pattern_window

/-! # The seven-fourths window from fixed-address completion counts

The first-location estimates concern the largest surviving six-address
completion fibers and the discounted positive-excess count. The cost moment
pays for choosing all six addresses. Full-shape and root-stripped matchings
supply independent capacities for removing patterns at both deficits. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape
open private sevenFourthsMomentSlack_bounds from roadmap.critical_first_capped_window
open private excess_power_of_count from roadmap.critical_first_pattern_window

/-- A matrix indexed by two halves of the first-location tree word. -/
abbrev FirstLocationCountKernel := {f : DerivationTree →₀ ℝ} → ℝ → ℕ → ℕ →
  FirstPatternSelector → FirstHalfWord f → FirstHalfWord f → ℝ

/-- The row and column tests for a minimum-pattern matrix, alongside the
positive-excess count and the later-location estimates. -/
def CappedActivationKernelEstimatesAt (G : FirstLocationCountKernel) (r p ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop,
    let f := retainedWith ε c S d
    let g := f.filter (HorizontalTasks.cappedTree ε d)
    let T := firstMomentTreeCutoff d
    let b := ⌊(d:ℝ)^(3-p)⌋₊
    let P := firstBalancedStemResidualAt d b
    (∀ x : FirstHalfWord g, ∑ y, G ε d T P x y ≤ C*(d:ℝ)^r) ∧
    (∀ y : FirstHalfWord g, ∑ x, G ε d T P x y ≤ C*(d:ℝ)^r) ∧
    firstSelectedExcessCount d g (firstExcessOrbitResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊) ≤ C*(d:ℝ)^(4-p) ∧
    LaterActivationWordsAt p C ε d (m d) f

/-- The calibrated minimum moment allows matrix growth of order d^(3-p). -/
abbrev CappedActivationKernelEstimates (G : FirstLocationCountKernel) (p : ℝ) :=
  CappedActivationKernelEstimatesAt G (3-p) p

/-- The fixed-address completion tests use the number of full overlap patterns. -/
abbrev CappedActivationCompletionEstimates :=
  CappedActivationKernelEstimates (fun {_} => firstSelectedBranchKernel)

/-- A calibrated bound converts matrix row and column sums into the first
minimum moment, uniformly on filters of the retained tree family. -/
def CalibratedFirstKernel (G : FirstLocationCountKernel) : Prop :=
  ∀ {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ},
    IsCalibratedHorizontalFamily hε hu m c →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstPatternSelector), (∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) →
      ∀ (p C : ℝ), 0 ≤ C →
        (∀ x : FirstHalfWord f, ∑ y, G ε d T P x y ≤ C*(d:ℝ)^(3-p)) →
        (∀ y : FirstHalfWord f, ∑ x, G ε d T P x y ≤ C*(d:ℝ)^(3-p)) →
        |firstSelectedMinimum ε d (m d) T f P| ≤ B*C*(d:ℝ)^(-p)

private theorem add_residual_bounds {u u' v v' m a e b r : ℝ}
    (hu : u-u' ≤ m*r) (hu' : u' ≤ a*r) (hv : v-v' ≤ e*r) (hv' : v' ≤ b*r) :
    u+v ≤ (m+a+e+b)*r := by
  linarith only [hu,hu',hv,hv']

/-- Assemble independently bounded signed minimum, excess count, and later locations. -/
theorem capped_unpaid_of_selected_residuals {τ p : ℝ} (hτ : 0 < τ) (hu : τ < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hτ hu m c)
    {D X C : ℝ} (hC : 0 ≤ C)
    (bounds : ∀ᶠ d : ℕ in atTop, let f := retainedWith τ c (witness hτ hu).size d
      let g := f.filter (HorizontalTasks.cappedTree τ d)
      let T := firstMomentTreeCutoff d
      firstSelectedMinimum τ d (m d) T g (firstBalancedStemResidualAt d ⌊(d:ℝ)^(3-p)⌋₊) ≤ D*(d:ℝ)^(-p) ∧
        firstSelectedExcessCount d g (firstExcessOrbitResidual τ d T ⌊(d:ℝ)^(4-p)⌋₊) ≤ X*(d:ℝ)^(4-p) ∧
        LaterActivationWordsAt p C τ d (m d) f) :
    CappedUnpaidActivationWordsAt p τ m c (witness hτ hu).size := by
  let M := (4:ℝ)^8*(Nat.factorial 16:ℝ)*(1+(8:ℝ)^8)
  let E := (2:ℝ)^341*(Nat.factorial 16:ℝ)*(1+(8:ℝ)^8)
  let K := (2:ℝ)^330*Real.exp 1
  let A := M+D+E+K*X
  let bound := max A C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨bound,hC.trans (le_max_right ..),?_⟩
  filter_upwards [bounds,calibrated_first_minimum_sub_stem_selection hτ hu fam p,
    calibrated_first_excess_sub_orbitResidual_power hτ hu fam p,calibrated_first_selected_excess_count hτ hu fam,
    eventually_gt_atTop (0:ℕ)] with d hw hm he hcount hd
  let f := retainedWith τ c (witness hτ hu).size d
  let keep := HorizontalTasks.cappedTree τ d
  let g := f.filter keep
  let T := firstMomentTreeCutoff d
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hr : 0 ≤ (d:ℝ)^(-p) := Real.rpow_nonneg hd'.le _
  let b := ⌊(d:ℝ)^(3-p)⌋₊
  let P := firstBalancedStemResidualAt d b
  have hP := firstBalancedStemResidualAt_subset d b
  have hbudget := firstBalancedStemResidualAt_budget d b
  obtain ⟨hsel,hex,hother⟩ := hw
  constructor
  · have hmin := (abs_le.mp (hm keep T P hP hbudget)).2
    let Q : FirstExcessSelector g := firstExcessOrbitResidual τ d T ⌊(d:ℝ)^(4-p)⌋₊
    have hexc := (abs_le.mp (he keep T)).2
    have hselE := excess_power_of_count hd' hK (hcount g (Finset.filter_subset _ _) T Q (fun _ => Finset.sdiff_subset)) hex
    change firstUnpaidMinimumPatterns τ d (m d) T g - firstSelectedMinimum τ d (m d) T g P ≤ M*(d:ℝ)^(-p) at hmin
    change firstSelectedMinimum τ d (m d) T g P ≤ D*(d:ℝ)^(-p) at hsel
    change firstUnpaidExcessEighthWords τ d (m d) T g - firstSelectedExcess τ d (m d) T g Q ≤ E*(d:ℝ)^(-p) at hexc
    change firstSelectedExcess τ d (m d) T g Q ≤ K*X*(d:ℝ)^(-p) at hselE
    change firstUnpaidEighthWords τ d (m d) T g ≤ bound*(d:ℝ)^(-p)
    rw [firstUnpaidEighthWords_eq_minimum_add_excess hd]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left A C) hr)
    exact add_residual_bounds hmin hsel hexc hselE
  · intro n hn hD
    exact (hother n hn hD).imp
      (fun h => h.trans (mul_le_mul_of_nonneg_right (le_max_right A C) hr))
      (fun h => h.trans (mul_le_mul_of_nonneg_right (le_max_right A C) (Real.rpow_nonneg hd'.le _)))

/-- A calibrated minimum kernel can be substituted in the seven-fourths criterion. -/
theorem seven_fourths_of_first_kernel_estimates {p : ℝ} (hp : 2 < p)
    (G : FirstLocationCountKernel) (hG : CalibratedFirstKernel G)
    (patterns : OnSevenFourthsMomentFamilies hp (CappedActivationKernelEstimates G p))
    (base : OnSevenFourthsMomentFamilies hp VerticalPolynomial.TransverseBaseTask)
    (pairing : OnSevenFourthsMomentFamilies hp (VerticalPolynomial.ReferencePairingPower (1/5))) :
    CriticalWindow (1/4) := by
  apply seven_fourths_of_capped_eighth_above_two hp _ base pairing
  intro m c fam
  let τ := sevenFourthsMomentSlack p
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds hp
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hu : τ < 1/2 := by dsimp [τ]; linarith
  obtain ⟨C,hC,hpatterns⟩ := patterns fam
  obtain ⟨B,hB,hbranches⟩ := hG hτ hu fam
  apply capped_unpaid_of_selected_residuals hτ hu fam (D:=B*C) (X:=C) hC
  filter_upwards [hpatterns,hbranches] with d hw hb
  let keep := HorizontalTasks.cappedTree τ d
  let T := firstMomentTreeCutoff d
  let b := ⌊(d:ℝ)^(3-p)⌋₊
  let P := firstBalancedStemResidualAt d b
  have hP := firstBalancedStemResidualAt_subset d b
  obtain ⟨hrow,hcol,hex,hother⟩ := hw
  exact ⟨(abs_le.mp (hb keep T P (fun ts => (hP ts).trans (Finset.filter_subset _ _)) p C hC hrow hcol)).2,hex,hother⟩

/-- For any p>2, the completion and excess estimates at the first location
give the seven-fourths window together with the later and vertical estimates. -/
theorem seven_fourths_of_first_completion_estimates {p : ℝ} (hp : 2 < p)
    (patterns : OnSevenFourthsMomentFamilies hp (CappedActivationCompletionEstimates p))
    (base : OnSevenFourthsMomentFamilies hp VerticalPolynomial.TransverseBaseTask)
    (pairing : OnSevenFourthsMomentFamilies hp (VerticalPolynomial.ReferencePairingPower (1/5))) :
    CriticalWindow (1/4) := by
  exact seven_fourths_of_first_kernel_estimates hp _ (by
    intro ε hε hu m c fam
    exact calibrated_first_selected_of_branch_rows hε hu fam) patterns base pairing

end EllipsoidFitting.Roadmap
