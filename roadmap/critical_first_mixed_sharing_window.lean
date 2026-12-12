import roadmap.critical_first_column_cost_discount
import roadmap.critical_first_dense_copy_mass

/-! # The seven-fourths window after summing the two paid minimum sectors

The first minimum tests count columns only on row-sharing patterns outside
the sector with all eight copies aligned along their interiors. They retain
the ten tree-cost factors available after naming the six branching columns.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion
open private firstMinimum_sdiff from roadmap.critical_first_minimum_orbits

/-- The selected row-sharing patterns remaining after the all-aligned
dense sector has been removed. -/
noncomputable def firstMixedSharingResidual (P : FirstPatternSelector) : FirstPatternSelector := fun ts =>
  firstRowSharingMinimum P ts \ firstDenseAlignedMinimum ts

/-- For any selection, replacing it by the mixed row-sharing residual
costs a constant times d⁻³ on both calibrated samples. -/
theorem calibrated_first_minimum_sub_mixed_sharing {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstPatternSelector), (∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) →
        |firstSelectedMinimum ε d (m d) T f P - firstSelectedMinimum ε d (m d) T f (firstMixedSharingResidual P)| ≤
          A/(d:ℝ)^3 := by
  let B := (40320:ℝ)*4^4*(468*(300000000:ℝ)^2)^4
  let C := ((2^512:ℕ):ℝ)*(Nat.factorial 16:ℝ)
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨4^8*(B+C),mul_nonneg (by norm_num) (add_nonneg (by dsimp [B]; positivity) hC),?_⟩
  filter_upwards [calibrated_first_row_disjoint_minimum hε hu fam,calibrated_minimum_remove_dense_aligned hε hu fam]
    with d h₁ h₂ f₀ keep _ f T P hp
  let M := firstSelectedMinimum ε d (m d) T f
  have hdis : |M P-M (firstRowSharingMinimum P)| ≤ (4:ℝ)^8/(d:ℝ)^3*B := by
    change |M P-M (fun ts => P ts \ firstRowDisjointMinimum P ts)| ≤ _
    rw [show M P-M (fun ts => P ts \ firstRowDisjointMinimum P ts) = M (firstRowDisjointMinimum P) from
      firstMinimum_sdiff (show ∀ ts, firstRowDisjointMinimum P ts ⊆ P ts from fun _ => Finset.filter_subset _ _) ε d (m d) T f]
    exact h₁ keep T P hp
  have hdense : |M (firstRowSharingMinimum P)-M (firstMixedSharingResidual P)| ≤ (4:ℝ)^8/(d:ℝ)^3*C :=
    h₂ keep T (firstRowSharingMinimum P)
  exact (abs_sub_le (M P) (M (firstRowSharingMinimum P)) (M (firstMixedSharingResidual P))).trans
    ((add_le_add hdis hdense).trans_eq (by ring))

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape
open private sevenFourthsMomentSlack_bounds from roadmap.critical_first_capped_window
private noncomputable abbrev power : ℝ := 201/100

/-- Both half-word tests on the mixed residual, and the previous positive
excess and later activation estimates. -/
def MixedSharingHorizontalEstimates (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c S d
    let g := f.filter (HorizontalTasks.cappedTree ε d)
    let T := firstMomentTreeCutoff d
    let P := firstBalancedStemResidualAt d ⌊(d:ℝ)^(3-power)⌋₊
    let G := firstCostDiscountedColumns ε d T (firstMixedSharingResidual P) (f:=g)
    (∀ x, ∑ y, G x y ≤ C*(d:ℝ)^(99/100:ℝ)) ∧ (∀ y, ∑ x, G x y ≤ C*(d:ℝ)^(99/100:ℝ)) ∧
      firstSelectedExcessCircleCount d g (firstAdaptiveColumnsResidual power ε d T) ≤ C*(d:ℝ)^(7547/4800:ℝ) ∧
      LaterActivationWordsAt power C ε d (m d) f

/-- In the exact seven-fourths criterion it suffices to count the remaining
mixed patterns with their unused tree-cost factors. -/
theorem seven_fourths_of_mixed_sharing_columns
    (horiz : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) MixedSharingHorizontalEstimates)
    (base : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.TransverseBaseTask)
    (unit : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.UnitPrefixPower) :
    CriticalWindow (1/4) := by
  have hp : 2 < power := by norm_num [power]
  let τ := sevenFourthsMomentSlack power
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds hp
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hu : τ < 1/2 := by dsimp [τ]; linarith
  apply seven_fourths_of_row_sharing_minimum _ base unit
  intro m c fam
  obtain ⟨C,hC,hh⟩ := horiz fam
  obtain ⟨B,hB,cols⟩ := calibrated_first_discounted_column_kernel hτ hu fam
  let A := (4:ℝ)^8*(((2^512:ℕ):ℝ)*(Nat.factorial 16:ℝ))
  let K := max C (A+B*C)
  have hK : C ≤ K := le_max_left ..
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine ⟨K,hC.trans hK,?_⟩
  filter_upwards [cols,hh,calibrated_minimum_remove_dense_aligned hτ hu fam,eventually_ge_atTop (1:ℕ)]
    with d hk hh hdense hd
  let f := retainedWith τ c (witness hτ hu).size d
  let keep := HorizontalTasks.cappedTree τ d
  let g := f.filter keep
  let T := firstMomentTreeCutoff d
  let b := ⌊(d:ℝ)^(3-power)⌋₊
  let P := firstBalancedStemResidualAt d b
  let Q := firstMixedSharingResidual P
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hz : (0:ℝ) < d := lt_of_lt_of_le zero_lt_one hd'
  obtain ⟨row,col,hexc,hl⟩ := hh
  refine ⟨?_,hexc.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hz.le _)),?_⟩
  · have hq (ts) : Q ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts :=
      Finset.sdiff_subset.trans (Finset.sdiff_subset.trans ((firstBalancedStemResidualAt_subset d b ts).trans (Finset.filter_subset _ _)))
    have ep : (3:ℝ)-power=99/100 := by norm_num [power]
    have est := (abs_le.mp (hk keep T Q hq power C hC (ep.symm ▸ row) (ep.symm ▸ col))).2
    let M := firstSelectedMinimum τ d (m d) T g
    have del := (abs_le.mp (hdense keep T (firstRowSharingMinimum P))).2
    have cost : (4:ℝ)^8/(d:ℝ)^3*(((2^512:ℕ):ℝ)*(Nat.factorial 16:ℝ)) ≤ A*(d:ℝ)^(-power) := calc
      _ = A*(d:ℝ)^(-(3:ℝ)) := by rw [Real.rpow_neg hz.le,Real.rpow_ofNat]; dsimp only [A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd' (by norm_num [power])) hA
    change M (firstRowSharingMinimum P)-M Q ≤ _ at del
    change M Q ≤ _ at est
    change M (firstRowSharingMinimum P) ≤ K*(d:ℝ)^(-power)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right C (A+B*C)) (Real.rpow_nonneg hz.le _))
    linarith only [del,cost,est]
  · intro n hn hD
    exact (hl n hn hD).imp
      (fun h => h.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hz.le _)))
      (fun h => h.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hz.le _)))

end EllipsoidFitting.Roadmap
