import roadmap.critical_escape_three_anchored
import roadmap.critical_minimum_centered_vanishing

/-! # Centering restrictions in the three signed escape deficits

At trace order four a nonzero Wick term of deficit `z` has at most
`2(z-2)` centered copies. The deficits two, three, and four therefore
retain one, eleven, and sixteen centering sectors, respectively. -/

open Filter Topology
open scoped BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins

/-- Fourth-trace centering sectors allowed by a given dimension deficit. -/
def fourthCenteredSectors (z : ℕ) : Finset (Fin 4 → Bool) :=
  Finset.univ.filter fun C => (Finset.univ.filter (fun i => C i = true)).card ≤ 2*(z-2)

theorem fourthCenteredSectors_two : fourthCenteredSectors 2 = {fun _ => false} := by decide

theorem fourthCenteredSectors_three_card : (fourthCenteredSectors 3).card = 11 := by decide

theorem fourthCenteredSectors_four : fourthCenteredSectors 4 = Finset.univ := by decide

open scoped Classical

/-- Removing the excluded centering sectors from any mask supported at
one deficit preserves the entire signed fourth trace on that mask. -/
theorem fourth_masked_eq_centered_sectors {z n d m : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (P : SupportedOriginalWickInput f (4*(n+2)) → Prop) [DecidablePred P]
    (hP : ∀ X, P X → (dimensionDeficit X.trees X.pattern).toNat = z) :
    (∑ C : Fin 4 → Bool, ∑ X, if P X then collisionFourthTerm d m C X else 0) =
      ∑ C ∈ fourthCenteredSectors z, ∑ X, if P X then collisionFourthTerm d m C X else 0 := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro C _ hC
  apply Finset.sum_eq_zero
  intro X _
  split_ifs with h
  · by_contra hne
    have hc := ShortCollision.centered_count_le_twice_excess (q:=2) hd C X hne
    have hz := hP X h
    apply hC
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,(Nat.cast_le (α:=ℤ)).mp (?_ : _ ≤ ((2*(z-2):ℕ):ℤ))⟩
    exact hc.trans (by omega)
  · rfl

/-- The original tail-adjusted power mask, with the centering sectors filtered
at the outset. Each allowed sector keeps its signed contributions. -/
noncomputable def sectorAnchoredDenseStratum (z T : ℕ) (ε : ℝ) (d m n : ℕ)
    (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C ∈ fourthCenteredSectors z, ∑ X : SupportedOriginalWickInput f (4*((n+1)+2)),
    let e := multiTailAnchorExponent X.pattern (alternatingFlip 2)
    if (dimensionDeficit X.trees X.pattern).toNat=z ∧
      (everySuffixFits ε d (alternatingFlip 2) X.trees ∧ EveryCopyLong T (alternatingFlip 2) X.trees) ∧
      (z:ℝ)-1 ≤ (4+(e:ℝ)/2)*exponent ε then collisionFourthTerm d m C X else 0

theorem anchoredDenseStratum_eq_centered_sectors {d : ℕ} (hd : 0 < d)
    (z T : ℕ) (ε : ℝ) (m n : ℕ) (f : DerivationTree →₀ ℝ) :
    anchoredDenseStratum z T ε d m n f = sectorAnchoredDenseStratum z T ε d m n f := by
  unfold anchoredDenseStratum sectorAnchoredDenseStratum
  dsimp only
  apply fourth_masked_eq_centered_sectors hd
  exact fun _ h => h.1

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape

/-- A summable fourth-root bound at each physical deficit for its allowed
centering sectors on the suffix-localized, four-long-copy mask. -/
def ThreeSectorAnchoredDeficits (T : ℕ → ℕ) (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∀z∈Finset.Ico 2 5, ∃b : ℕ → ℕ → ℝ,
    (∀ᶠ d : ℕ in atTop, ∀s∈Finset.Ico 2 (levels ε d), 0 ≤ b d s ∧
      sectorAnchoredDenseStratum z (T d) ε d (m d) (s-2) (retainedWith ε c S d) ≤ (b d s)^4) ∧
    Tendsto (fun d => ∑s∈Finset.Ico 2 (levels ε d), b d s) atTop (𝓝 0)

theorem threeSectorAnchoredDeficits_iff (T : ℕ → ℕ) (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (S : ℕ → ℕ) : ThreeSectorAnchoredDeficits T ε m c S ↔ ThreeAnchoredDeficits T ε m c S := by
  unfold ThreeSectorAnchoredDeficits ThreeAnchoredDeficits
  apply forall_congr'
  intro z
  apply forall_congr'
  intro _
  apply exists_congr
  intro b
  apply and_congr_left
  intro _
  apply Filter.eventually_congr
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  simp only [anchoredDenseStratum_eq_centered_sectors hd]

/-- The critical window at every positive epsilon follows from the three
sector-filtered signed tasks and the existing low-level and vertical estimates. -/
theorem criticalWindow_of_three_sector_anchored_deficits {α : ℝ} (hα : 0 ≤ α) (hpow : 57*α < 1)
    (low : OnCalibratedFamilies HorizontalTasks.SimultaneousLowGood)
    (escape : OnCalibratedFamilies (ThreeSectorAnchoredDeficits (fun d : ℕ => ⌊(d:ℝ)^α⌋₊)))
    (base : OnCalibratedFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnCalibratedFamilies VerticalPolynomial.ReferencePairingTask) :
    ∀ ε : ℝ, 0 < ε → CriticalWindow ε := by
  apply criticalWindow_of_three_anchored_deficits hα hpow low _ base pairing
  intro ε hε hu hs m c fam
  exact (threeSectorAnchoredDeficits_iff ..).mp (escape hε hu hs fam)

end EllipsoidFitting.Roadmap
