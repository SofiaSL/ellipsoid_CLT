import roadmap.critical_first_branch_moments
import roadmap.critical_first_stem_matchings

/-! # Spending the matching budget on the largest branch fibers

For each word, minimize the largest surviving fixed-address fiber among subsets
of the unpaid patterns of the affordable residual cardinality. A sufficient
test for any proposed cap sums the excess over the cap in the original fibers.
Different address tuples can name the same pattern.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  OriginalEstimatesProof.ActualMixedCollision ShortCollision

private abbrev Positions := Fin (2*4*(0+2))
private abbrev Patterns (ts : Positions → DerivationTree) := Finset (TraceOverlapPattern (Shapes ts))
private abbrev Addresses (ts : Positions → DerivationTree) := Fin 6 → CircleOccurrence (Shapes ts)

/-- Patterns of a single word compatible with a given tuple of branch addresses. -/
noncomputable def firstBranchAddressFiber (ts : Positions → DerivationTree) (U : Patterns ts) (a : Addresses ts) :=
  U.filter fun p => realizesBranchAddresses ts p a

private noncomputable def maxFiber (ts : Positions → DerivationTree) (U : Patterns ts) :=
  Finset.univ.sup fun a : Addresses ts => (firstBranchAddressFiber ts U a).card

private theorem maxFiber_mono {ts : Positions → DerivationTree} {R V : Patterns ts} (h : R ⊆ V) :
    maxFiber ts R ≤ maxFiber ts V :=
  Finset.sup_le fun _ ha => Finset.le_sup_of_le ha (Finset.card_le_card (Finset.filter_subset_filter _ h))

private noncomputable def capacity (b : ℕ) (ts : Positions → DerivationTree) :=
  b*(firstMatchingBudget ts + firstStemMatchingBudget ts)

private theorem feasible (d b : ℕ) (ts : Positions → DerivationTree) :
    ∃ h : ℕ, ∃ R : Patterns ts, R ⊆ firstUnpaidBarePatterns d ts ∧
      R.card = (firstUnpaidBarePatterns d ts).card-capacity b ts ∧ maxFiber ts R = h :=
  ⟨_,firstStemResidualAt d b ts,firstStemResidualAt_subset d b ts,firstStemResidualAt_card d b ts,rfl⟩

/-- A full-budget residual minimizing the largest surviving address fiber per word. -/
noncomputable def firstBalancedStemResidualAt (d b : ℕ) : FirstPatternSelector :=
  fun ts => (Nat.find_spec (feasible d b ts)).choose

theorem firstBalancedStemResidualAt_subset (d b : ℕ) (ts : Positions → DerivationTree) :
    firstBalancedStemResidualAt d b ts ⊆ firstUnpaidBarePatterns d ts :=
  (Nat.find_spec (feasible d b ts)).choose_spec.1

theorem firstBalancedStemResidualAt_card (d b : ℕ) (ts : Positions → DerivationTree) :
    (firstBalancedStemResidualAt d b ts).card = (firstUnpaidBarePatterns d ts).card -
      b*(firstMatchingBudget ts + firstStemMatchingBudget ts) :=
  (Nat.find_spec (feasible d b ts)).choose_spec.2.1

theorem firstBalancedStemResidualAt_budget (d b : ℕ) (ts : Positions → DerivationTree) :
    (firstUnpaidBarePatterns d ts \ firstBalancedStemResidualAt d b ts).card ≤
      b*(firstMatchingBudget ts + firstStemMatchingBudget ts) := by
  rw [Finset.card_sdiff_of_subset (firstBalancedStemResidualAt_subset d b ts),
    firstBalancedStemResidualAt_card]
  omega

private theorem balanced_le {d b : ℕ} {ts : Positions → DerivationTree} {R : Patterns ts}
    (hsub : R ⊆ firstUnpaidBarePatterns d ts)
    (hpaid : (firstUnpaidBarePatterns d ts \ R).card ≤ capacity b ts) :
    firstSelectedPatternCompletions (firstBalancedStemResidualAt d b) ts ≤ maxFiber ts R := by
  let U := firstUnpaidBarePatterns d ts
  have hc : U.card-capacity b ts ≤ R.card := by
    rw [Finset.card_sdiff_of_subset hsub] at hpaid
    dsimp only [U]
    omega
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq hc
  have hm := Nat.find_min' (feasible d b ts) (m:=maxFiber ts S)
    ⟨S,hS.trans hsub,hcard,rfl⟩
  exact (Nat.find_spec (feasible d b ts)).choose_spec.2.2.le.trans (hm.trans (maxFiber_mono hS))

/-- No other affordable deletion improves the largest fixed-address fiber of this residual. -/
theorem firstBalancedStemResidualAt_optimal (d b : ℕ) (P : FirstPatternSelector)
    (ts : Positions → DerivationTree) (hsub : P ts ⊆ firstUnpaidBarePatterns d ts)
    (hpaid : (firstUnpaidBarePatterns d ts \ P ts).card ≤ b*(firstMatchingBudget ts+firstStemMatchingBudget ts)) :
    firstSelectedPatternCompletions (firstBalancedStemResidualAt d b) ts ≤
      firstSelectedPatternCompletions P ts :=
  balanced_le hsub hpaid

/-- Total number of deletions needed if each overloaded address fiber is trimmed
separately. Deliberately counts a deletion again when two trimmed fibers share it. -/
noncomputable def firstBranchFiberOverflow (d H : ℕ) (ts : Positions → DerivationTree) : ℕ :=
  ∑ a : Addresses ts, ((firstBranchAddressFiber ts (firstUnpaidBarePatterns d ts) a).card - H)

/-- Paying the summed excess over a proposed cap bounds the actual largest remaining
fiber. The optimizing residual is the same for every proposed cap. -/
theorem firstBalancedStemResidualAt_of_overflow (d b H : ℕ) (ts : Positions → DerivationTree)
    (h : firstBranchFiberOverflow d H ts ≤ b*(firstMatchingBudget ts+firstStemMatchingBudget ts)) :
    firstSelectedPatternCompletions (firstBalancedStemResidualAt d b) ts ≤ H := by
  let U := firstUnpaidBarePatterns d ts
  let F := firstBranchAddressFiber ts U
  have cut (a : Addresses ts) : ∃ V ⊆ F a, V.card = (F a).card-H :=
    Finset.exists_subset_card_eq (Nat.sub_le _ _)
  choose D hsub hcard using cut
  let W := Finset.univ.biUnion D
  have hW : W.card ≤ capacity b ts := by
    apply Finset.card_biUnion_le.trans
    simp only [hcard]
    exact h
  have hdel : (U \ (U \ W)).card ≤ capacity b ts := by
    apply (Finset.card_le_card ?_).trans hW
    intro p hp
    exact not_not.mp (fun hn => (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1,hn⟩))
  apply (balanced_le (R:=U \ W) Finset.sdiff_subset hdel).trans
  apply Finset.sup_le
  intro a _
  have hs : firstBranchAddressFiber ts (U \ W) a ⊆ F a \ D a := by
    intro p hp
    obtain ⟨hu,ha⟩ := Finset.mem_filter.mp hp
    obtain ⟨hU,hn⟩ := Finset.mem_sdiff.mp hu
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hU,ha⟩,
      fun hd => hn (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hd⟩)⟩
  apply (Finset.card_le_card hs).trans
  rw [Finset.card_sdiff_of_subset (hsub a),hcard]
  omega

private theorem fiber_sdiff_card {ts : Positions → DerivationTree} {U D : Patterns ts}
    (hD : D ⊆ U) (a : Addresses ts) :
    (firstBranchAddressFiber ts (U \ D) a).card =
      (firstBranchAddressFiber ts U a).card - (firstBranchAddressFiber ts D a).card := by
  have he : firstBranchAddressFiber ts (U \ D) a =
      firstBranchAddressFiber ts U a \ firstBranchAddressFiber ts D a := by
    ext p
    simp only [firstBranchAddressFiber,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [he]
  exact Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hD)

/-- A proposed cap is achievable exactly when a single affordable deletion meets
every overloaded address fiber in at least its excess. A deletion shared by
several overloaded fibers contributes to all of those requirements. -/
theorem firstBalancedStemResidualAt_le_iff_cover (d b H : ℕ) (ts : Positions → DerivationTree) :
    firstSelectedPatternCompletions (firstBalancedStemResidualAt d b) ts ≤ H ↔
      ∃ D ⊆ firstUnpaidBarePatterns d ts, D.card ≤ b*(firstMatchingBudget ts+firstStemMatchingBudget ts) ∧
        ∀ a, (firstBranchAddressFiber ts (firstUnpaidBarePatterns d ts) a).card-H ≤
          (firstBranchAddressFiber ts D a).card := by
  let U := firstUnpaidBarePatterns d ts
  let R := firstBalancedStemResidualAt d b ts
  have hR : R ⊆ U := firstBalancedStemResidualAt_subset d b ts
  constructor
  · intro h
    refine ⟨U \ R,Finset.sdiff_subset,firstBalancedStemResidualAt_budget d b ts,?_⟩
    intro a
    have he := fiber_sdiff_card hR a
    have hcap : (firstBranchAddressFiber ts R a).card ≤ H :=
      (Finset.le_sup (s:=Finset.univ) (f:=fun a => (firstBranchAddressFiber ts R a).card)
        (Finset.mem_univ a)).trans h
    change (firstBranchAddressFiber ts U a).card-H ≤ _
    omega
  · rintro ⟨D,hD,hpaid,hh⟩
    have hD' : D ⊆ U := hD
    apply (balanced_le (R:=U \ D) Finset.sdiff_subset (by
      rwa [Finset.sdiff_sdiff_eq_self hD'])).trans
    apply Finset.sup_le
    intro a _
    rw [fiber_sdiff_card hD' a]
    have ha := hh a
    change (firstBranchAddressFiber ts U a).card-H ≤ _ at ha
    omega

end EllipsoidFitting.Roadmap.ProfileEscape
