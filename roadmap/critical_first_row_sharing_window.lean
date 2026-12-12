import roadmap.critical_first_perfect_pairing
import roadmap.critical_first_four_pair_mass
import roadmap.critical_first_excess_column_tiers
import roadmap.critical_vertical_unit_path

/-! # A seven-fourths criterion on the row-sharing minimum

Every row-disjoint native minimum admits a layout of four reciprocal pairs.
The remaining signed minimum test sees only words with a row shared by
the two trees of at least one copy.
Positive excess uses the adaptive column allowance. The vertical scalar
uses a unit terminal vector and inverse degree at most the ceiling of log d.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ShortCollision

/-- Patterns with no shared row between the two trees of any copy. -/
noncomputable def firstRowDisjointMinimum (P : FirstPatternSelector) : FirstPatternSelector :=
  fun ts => (P ts).filter (fun p => ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)

/-- The complementary patterns have a shared row in at least one copy. -/
noncomputable def firstRowSharingMinimum (P : FirstPatternSelector) : FirstPatternSelector :=
  fun ts => P ts \ firstRowDisjointMinimum P ts

/-- On any bare word, the row-disjoint minima are exactly the minima with
four reciprocal pairs. The classification depends only on the overlap,
so one may use the indicator of the word as its coefficient support. -/
theorem first_row_disjoint_minimum_eq_four_mutual (P : FirstPatternSelector)
    (hP : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) (ts : Fin 16 → DerivationTree) :
    firstRowDisjointMinimum P ts = P ts ∩ firstFourMutualMinimum ts := by
  ext p
  constructor
  · intro hp
    obtain ⟨hp,hrow⟩ := Finset.mem_filter.mp hp
    have hmin := hP ts hp
    let U := Finset.univ.image ts
    let f : DerivationTree →₀ ℝ := Finsupp.indicator U (fun _ _ => 1)
    have hs (i : Fin 16) : ts i ∈ f.support := by
      apply Finsupp.mem_support_iff.mpr
      change Finsupp.indicator U _ (ts i) ≠ 0
      rw [Finsupp.indicator_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩ : ts i ∈ U)]
      exact one_ne_zero
    let w := fun i => (⟨ts i, hs i⟩ : f.support)
    obtain ⟨W⟩ := (Finset.mem_filter.mp hmin).2.2.2.2
    obtain ⟨layout,hl⟩ := first_row_disjoint_has_layout w p hmin hrow W
    exact Finset.mem_inter.mpr ⟨hp,Finset.mem_filter.mpr ⟨hmin,hrow,layout,W,hl⟩⟩
  · intro hp
    obtain ⟨hin,hmut⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_filter.mpr ⟨hin,(Finset.mem_filter.mp hmut).2.1⟩

/-- All row-disjoint minimum patterns, including every subfamily of a
word-dependent selector, have a uniform O(d⁻³) signed bound. -/
theorem calibrated_first_row_disjoint_minimum {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstPatternSelector), (∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) →
        |firstSelectedMinimum ε d (m d) T f (firstRowDisjointMinimum P)| ≤ ((4:ℝ)^8/(d:ℝ)^3)*
          (40320*4^4*(468*(300000000:ℝ)^2)^4) := by
  filter_upwards [calibrated_first_four_mutual_minimum hε hu fam] with d h f₀ keep _ f T P hp
  apply h keep T
  intro ts
  rw [first_row_disjoint_minimum_eq_four_mutual P hp ts]
  exact Finset.inter_subset_right

/-- The cost of dropping all row-disjoint minima is eventually an arbitrary
positive fraction of the d^(-11/5) budget. -/
theorem calibrated_first_minimum_remove_row_disjoint {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstPatternSelector), (∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) →
        |firstSelectedMinimum ε d (m d) T f P - firstSelectedMinimum ε d (m d) T f (firstRowSharingMinimum P)| ≤
          δ*(d:ℝ)^(-(11/5:ℝ)) := by
  filter_upwards [calibrated_minimum_remove_four_mutual hε hu fam δ hδ] with d h f₀ keep _ f T P hp
  have he : firstRowSharingMinimum P = fun ts => P ts \ firstFourMutualMinimum ts := by
    funext ts
    ext p
    simp only [firstRowSharingMinimum,first_row_disjoint_minimum_eq_four_mutual P hp ts,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [he]
  exact h keep T P

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape
open private sevenFourthsMomentSlack_bounds from roadmap.critical_first_capped_window

private noncomputable abbrev power : ℝ := 201/100

/-- The horizontal tests after summing all row-disjoint minima and applying
the positive-excess column allowance at the actual dimension deficit. -/
def RowSharingHorizontalEstimates (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop,
    let f := retainedWith ε c S d
    let g := f.filter (HorizontalTasks.cappedTree ε d)
    let T := firstMomentTreeCutoff d
    let P := firstBalancedStemResidualAt d ⌊(d:ℝ)^(3-power)⌋₊
    firstSelectedMinimum ε d (m d) T g (firstRowSharingMinimum P) ≤ C*(d:ℝ)^(-power) ∧
      firstSelectedExcessCircleCount d g (firstAdaptiveColumnsResidual power ε d T) ≤ C*(d:ℝ)^(7547/4800:ℝ) ∧
      LaterActivationWordsAt power C ε d (m d) f

/-- High-probability estimate on the signed unit-terminal polynomial. -/
def VerticalPolynomial.UnitPrefixPower (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
    |VerticalPolynomial.unitPrefixScalar v (aspect d (m d)) (source ε c S d)| ≤ M*(d:ℝ)^(1/5:ℝ))

/-- The signed row-sharing minimum estimate and the remaining
excess, later, and vertical tests suffice
on the fitting and refutation samples. -/
theorem seven_fourths_of_row_sharing_minimum
    (horiz : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) RowSharingHorizontalEstimates)
    (base : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.TransverseBaseTask)
    (unit : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.UnitPrefixPower) :
    CriticalWindow (1/4) := by
  have hp : 2 < power := by norm_num [power]
  let τ := sevenFourthsMomentSlack power
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds hp
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hu : τ < 1/2 := by dsimp [τ]; linarith
  apply seven_fourths_of_capped_eighth_above_two hp _ base
  · intro m c fam
    obtain ⟨M,hM,hh⟩ := unit fam
    exact VerticalPolynomial.reference_pairing_of_native_path hτ hu hhi.le (by norm_num) fam
      (VerticalPolynomial.native_path_of_unit_prefix hτ hu hhi.le fam hM hh)
  · intro m c fam
    obtain ⟨C,hC,hh⟩ := horiz fam
    obtain ⟨A,hA,hcount⟩ := calibrated_first_adaptive_matching_columns hτ hu fam
    apply capped_unpaid_of_selected_residuals hτ hu fam (D:=1+C) (X:=A*C) hC
    filter_upwards [hh,hcount,calibrated_first_minimum_remove_row_disjoint hτ hu fam 1 (by norm_num),
      eventually_ge_atTop (1:ℕ)] with d h hx hm hd
    let f := retainedWith τ c (witness hτ hu).size d
    let keep := HorizontalTasks.cappedTree τ d
    let g := f.filter keep
    let T := firstMomentTreeCutoff d
    let b := ⌊(d:ℝ)^(3-power)⌋₊
    let P := firstBalancedStemResidualAt d b
    have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    obtain ⟨hs,hx',hl⟩ := h
    refine ⟨?_,?_,hl⟩
    · have hrem := (abs_le.mp (hm keep T P
        (fun ts => (firstBalancedStemResidualAt_subset d b ts).trans (Finset.filter_subset _ _)))).2
      have small : (d:ℝ)^(-(11/5:ℝ)) ≤ (d:ℝ)^(-power) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num [power])
      change firstSelectedMinimum τ d (m d) T g (firstRowSharingMinimum P) ≤ C*(d:ℝ)^(-power) at hs
      change firstSelectedMinimum τ d (m d) T g P ≤ (1+C)*(d:ℝ)^(-power)
      linarith only [hrem,hs,small]
    · apply (hx g (Finset.filter_subset _ _) T).trans
      apply (mul_le_mul_of_nonneg_left hx' (mul_nonneg hA (Real.rpow_nonneg hd'.le _))).trans_eq
      calc A*(d:ℝ)^(5*exponent τ)*(C*(d:ℝ)^(7547/4800:ℝ)) =
           A*C*((d:ℝ)^(5*exponent τ)*(d:ℝ)^(7547/4800:ℝ)) := by ring
           _ = _ := by
             rw [←Real.rpow_add hd']
             have eqn := first_root_row_excess_powers_at_201_100.1
             have ha : 5*exponent τ+(7547/4800:ℝ) = 4-power := by dsimp only [τ,power]; linarith
             rw [ha]

end EllipsoidFitting.Roadmap


namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical

/-- After paying for row-disjoint minima, any calibrated minimum kernel
only has to be estimated on the row-sharing selector. -/
theorem calibrated_first_minimum_of_row_sharing_kernel (G : FirstLocationCountKernel) (hG : CalibratedFirstKernel G) {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstPatternSelector), (∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) →
      ∀ (C : ℝ), 0 ≤ C →
        (∀ x : FirstHalfWord f, ∑ y, G ε d T (firstRowSharingMinimum P) x y ≤ C*(d:ℝ)^(99/100:ℝ)) →
        (∀ y : FirstHalfWord f, ∑ x, G ε d T (firstRowSharingMinimum P) x y ≤ C*(d:ℝ)^(99/100:ℝ)) →
        |firstSelectedMinimum ε d (m d) T f P| ≤ (1+B*C)*(d:ℝ)^(-(201/100:ℝ)) := by
  obtain ⟨B,hB,kernel⟩ := hG hε hu fam
  refine ⟨B,hB,?_⟩
  filter_upwards [kernel,calibrated_first_minimum_remove_row_disjoint hε hu fam 1 (by norm_num),
    eventually_ge_atTop (1:ℕ)] with d hk hdj hd f₀ keep _ f T P hp C hC hrow hcol
  let Q := firstRowSharingMinimum P
  have hQ (ts) : Q ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts := (Finset.sdiff_subset).trans (hp ts)
  have he : (3:ℝ)-201/100 = 99/100 := by norm_num
  have sharing := hk keep T Q hQ (201/100) C hC (he.symm ▸ hrow) (he.symm ▸ hcol)
  have paid := hdj keep T P hp
  have pow : (d:ℝ)^(-(11/5:ℝ)) ≤ (d:ℝ)^(-(201/100:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)
  have triangle := abs_add_le (firstSelectedMinimum ε d (m d) T f P - firstSelectedMinimum ε d (m d) T f Q)
    (firstSelectedMinimum ε d (m d) T f Q)
  rw [sub_add_cancel] at triangle
  change |firstSelectedMinimum ε d (m d) T f P - firstSelectedMinimum ε d (m d) T f Q| ≤ _ at paid
  linarith only [triangle,paid,sharing,pow]

/-- Row and column sums of the circle kernel restricted to shared-row patterns
at power 99/100 suffice to bound the signed sum over the entire selected
minimum at power −201/100, uniformly in the tree filter and cutoff. -/
theorem calibrated_first_minimum_of_row_sharing_circle_sums {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstPatternSelector), (∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) →
      ∀ (C : ℝ), 0 ≤ C →
        (∀ x : FirstHalfWord f, ∑ y, firstSelectedCircleKernel ε d T (firstRowSharingMinimum P) x y ≤ C*(d:ℝ)^(99/100:ℝ)) →
        (∀ y : FirstHalfWord f, ∑ x, firstSelectedCircleKernel ε d T (firstRowSharingMinimum P) x y ≤ C*(d:ℝ)^(99/100:ℝ)) →
        |firstSelectedMinimum ε d (m d) T f P| ≤ (1+B*C)*(d:ℝ)^(-(201/100:ℝ)) :=
  calibrated_first_minimum_of_row_sharing_kernel (fun {_} => firstSelectedCircleKernel)
    calibrated_first_joint_circle_kernel hε hu fam

end EllipsoidFitting.Roadmap.ProfileEscape
