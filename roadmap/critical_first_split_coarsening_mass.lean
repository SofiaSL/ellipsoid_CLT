import roadmap.critical_first_excess_coarsening_mass
import roadmap.critical_first_split_coarsenings

/-! # The positive-excess mass within bounded splits of a minimum

The first-location excess can discard every pattern obtained by an affordable
row and column refinement of a native minimum followed by arbitrary additional
identifications. The bound is uniform in the surviving Wick witnesses, the
tree cutoff, and the selected bare-pattern subfamily. -/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical ActualMixedCollision
  ShortCollision HorizontalJoin
open private scale from roadmap.critical_first_excess_coarsening_mass

/-- Uniform positive-excess mass for an additional split address price r. -/
theorem calibrated_first_excess_split_coarsenings (r : ℕ) {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstExcessSelector f), (∀ w, P w ⊆ firstUnpaidExcessPatterns ε d T w) →
      (∀ w, P w ⊆ firstAffordableSplitCoarsenings (fun i => (w i).val) r) →
      |firstSelectedExcess ε d (m d) T f P| ≤ B*(d:ℝ)^(((2+r:ℕ):ℝ)*exponent ε-4) := by
  obtain ⟨K,hK⟩ := first_excess_affordable_split_coarsenings_card r
  obtain ⟨B,hB,h⟩ := calibrated_first_excess_of_merge_counts r K hε hu fam
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with d h f₀ keep _ f T P live paid
  apply h keep T P live
  intro w j ts
  exact (Finset.card_le_card (Finset.filter_subset_filter _ (paid w))).trans (hK ts j)

private noncomputable abbrev power : ℝ := 201/100
private noncomputable abbrev slack := sevenFourthsMomentSlack power

/-- The single union of all split configurations of price at most 21 can
be removed at eighth-moment exponent 201/100 on both samples. -/
theorem calibrated_first_excess_paid_splits {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstExcessSelector f), (∀ w, P w ⊆ firstUnpaidExcessPatterns slack d T w) →
      (∀ w, P w ⊆ firstAffordableSplitCoarsenings (fun i => (w i).val) 21) →
      |firstSelectedExcess slack d (m d) T f P| ≤ B*(d:ℝ)^(-power) := by
  obtain ⟨B,hB,h⟩ := calibrated_first_excess_split_coarsenings 21 hε hu fam
  refine ⟨B,hB,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with d h hd f₀ keep _ f T P live paid
  apply (h keep T P live paid).trans
  apply mul_le_mul_of_nonneg_left _ hB
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by exact_mod_cast first_merge_cost_powers_at_201_100.2.1.le)


/-- Additional split address allowance at each physical dimension deficit. -/
def firstGrowingSplitAllowance (z : ℤ) : ℕ := 21+9*(z.toNat-5)

/-- One selector for the full excess series, with a larger neighborhood
of the minima at each additional deficit. -/
noncomputable def firstGrowingSplitCoarsenings (ts : Fin 16 → DerivationTree) :=
  Finset.univ.filter fun p : TraceOverlapPattern (Shapes ts) =>
    p ∈ firstAffordableSplitCoarsenings ts (firstGrowingSplitAllowance (dimensionDeficit ts p))

/-- The expanding split neighborhoods cost 23 powers of tree size at
deficit five and eleven powers per additional deficit, uniformly over the
whole positive-excess tail. -/
theorem first_growing_split_coarsenings_card :
    ∃ K D : ℕ, ∀ (ts : Fin 16 → DerivationTree) (j : ℕ),
      ((firstGrowingSplitCoarsenings ts).filter (fun p => dimensionDeficit ts p ≤ (5+j : ℕ))).card ≤
      (K*(scale ts)^23*(minimumNativePatterns (q:=4) (n:=0) ts).card)*(D*(scale ts)^11)^j := by
  obtain ⟨H,_,hh⟩ := first_excess_affordable_split_coarsenings_uniform
  refine ⟨H^22,H^9,?_⟩
  intro ts j
  let k := 21+9*j
  have sub : (firstGrowingSplitCoarsenings ts).filter (fun p => dimensionDeficit ts p ≤ (5+j : ℕ)) ⊆
      (firstAffordableSplitCoarsenings ts k).filter (fun p => dimensionDeficit ts p ≤ (5+j : ℕ)) := by
    intro p hp
    obtain ⟨hg,hz⟩ := Finset.mem_filter.mp hp
    have rank : firstGrowingSplitAllowance (dimensionDeficit ts p) ≤ k := by
      dsimp only [firstGrowingSplitAllowance,k]; omega
    exact Finset.mem_filter.mpr ⟨firstAffordableSplitCoarsenings_mono ts rank (Finset.mem_filter.mp hg).2,hz⟩
  apply ((Finset.card_le_card sub).trans (hh k ts j)).trans_eq
  let N := (minimumNativePatterns (q:=4) (n:=0) ts).card
  change (H^(k+1)*(scale ts)^k*N)*(scale ts)^(2*(1+j)) =
    (H^22*(scale ts)^23*N)*(H^9*(scale ts)^11)^j
  rw [show k+1=22+9*j by dsimp only [k]; omega,pow_add H 22,pow_mul H 9]
  rw [show k=21+9*j by rfl,pow_add (scale ts) 21,pow_mul (scale ts) 9,
    show 2*(1+j)=2+2*j by omega,pow_add (scale ts) 2,pow_mul (scale ts) 2,mul_pow]
  rw [show (scale ts)^11=(scale ts)^9*(scale ts)^2 by rw [←pow_add],mul_pow]
  ring

/-- All patterns whose split address price at deficit 5+j is at most
21+9j are paid simultaneously at order d^(-9977/4800). -/
theorem calibrated_first_excess_growing_splits {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstExcessSelector f), (∀ w, P w ⊆ firstUnpaidExcessPatterns slack d T w) →
      (∀ w, P w ⊆ firstGrowingSplitCoarsenings (fun i => (w i).val)) →
      |firstSelectedExcess slack d (m d) T f P| ≤ B*(d:ℝ)^(-(9977/4800:ℝ)) := by
  obtain ⟨K,D,hh⟩ := first_growing_split_coarsenings_card
  have ratio : (11:ℝ)*exponent slack < 1 := by norm_num [slack,power,exponent,sevenFourthsMomentSlack,min_def]
  obtain ⟨B,hB,h⟩ := calibrated_first_excess_of_linear_prices 23 11 K D hε hu fam (by simpa using ratio)
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with d h f₀ keep _ f T P live paid
  apply (h keep T P live ?_).trans_eq
  · congr 2; norm_num [slack,power,exponent,sevenFourthsMomentSlack,min_def]
  · intro w j ts
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (paid w))).trans (hh ts j)


end EllipsoidFitting.Roadmap.ProfileEscape
