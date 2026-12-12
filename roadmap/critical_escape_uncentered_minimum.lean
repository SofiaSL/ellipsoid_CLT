import roadmap.critical_escape_quarter_anchored_late
import roadmap.critical_minimum_centered_vanishing

/-! # The uncentered sector at minimum fourth-trace deficit

At deficit two, the late escape estimate only uses the one sector in which
all four heads are uncentered. The tail restrictions and the signs of the
original tree coefficients are preserved. -/

open Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins

/-- The all-uncentered summand contains only its recovered-sector condition,
the tree coefficients, and the finite-sample label factor. -/
theorem collisionFourthTerm_uncentered {n d m : ℕ} {f : DerivationTree →₀ ℝ}
    (X : SupportedOriginalWickInput f (4*(n+2))) :
    collisionFourthTerm d m (fun _ => false) X =
      if recoveredPatternSector X.trees (fun _ => false) (alternatingFlip 2) X.pattern
      then (∏ i, f (X.trees i))*actualWickLabelFactor X.trees d m X.pattern else 0 := by
  simp [collisionFourthTerm,uniformBlockMarks]

/-- A mask supported at deficit two can be summed in just the all-uncentered
sector, including masks that depend on word cost, location, or pin count. -/
theorem minimum_fourth_masked_eq_uncentered {n d m : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (P : SupportedOriginalWickInput f (4*(n+2)) → Prop) [DecidablePred P]
    (hP : ∀ X, P X → (dimensionDeficit X.trees X.pattern).toNat = 2) :
    (∑ C : Fin 4 → Bool, ∑ X, if P X then collisionFourthTerm d m C X else 0) =
      ∑ X, if P X then collisionFourthTerm d m (fun _ => false) X else 0 := by
  apply Finset.sum_eq_single (fun _ : Fin 4 => false)
  · intro C _ hC
    apply Finset.sum_eq_zero
    intro X _
    split_ifs with h
    · by_contra hne
      have hz := hP X h
      exact hC (ShortCollision.minimum_sector_eq_false (q:=2) hd C X hne (by omega))
    · rfl
  · simp

/-- The signed term left on the quarter schedule, displayed with its
seven possible tail-adjusted counts and its unique centering sector. -/
noncomputable def uncenteredQuarterStratum (T d m n : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ X : SupportedOriginalWickInput f (4*((n+1)+2)),
    let e := multiTailAnchorExponent X.pattern (alternatingFlip 2)
    if (dimensionDeficit X.trees X.pattern).toNat=2 ∧
      (everySuffixFits (1/4) d (alternatingFlip 2) X.trees ∧ EveryCopyLong T (alternatingFlip 2) X.trees) ∧
      e ∈ Finset.Icc 16 22 then collisionFourthTerm d m (fun _ => false) X else 0

theorem anchoredDenseStratum_quarter_eq_uncentered {d : ℕ} (hd : 0 < d) (T m n : ℕ)
    (f : DerivationTree →₀ ℝ) :
    anchoredDenseStratum 2 T (1/4) d m n f = uncenteredQuarterStratum T d m n f := by
  unfold anchoredDenseStratum uncenteredQuarterStratum
  dsimp only
  let P (X : SupportedOriginalWickInput f (4*((n+1)+2))) :=
    (dimensionDeficit X.trees X.pattern).toNat=2 ∧
    (everySuffixFits (1/4) d (alternatingFlip 2) X.trees ∧ EveryCopyLong T (alternatingFlip 2) X.trees) ∧
    ((2:ℕ):ℝ)-1 ≤ (4+(multiTailAnchorExponent X.pattern (alternatingFlip 2):ℝ)/2)*exponent (1/4)
  let : DecidablePred P := fun X => by dsimp [P]; infer_instance
  apply (minimum_fourth_masked_eq_uncentered (m:=m) hd P (fun _ h => h.1)).trans
  dsimp only [P]
  apply Finset.sum_congr rfl
  intro X _
  by_cases hv : collisionFourthTerm d m (fun _ => false) X = 0
  · simp [hv]
  by_cases hz : (dimensionDeficit X.trees X.pattern).toNat = 2
  · have he := live_multiTailAnchorExponent_le (fun _ => false) X hv (z:=2) (by omega)
    have hb := quarter_anchor_budget_iff (by decide : 2≤2) (by decide : 2≤4) he
    split_ifs with h h' h'
    · rfl
    · exact (h' ⟨hz,h.2.1, Finset.mem_Icc.mpr (hb.mp h.2.2).2⟩).elim
    · exact (h ⟨hz,h'.2.1, hb.mpr ⟨rfl,Finset.mem_Icc.mp h'.2.2⟩⟩).elim
    · rfl
  · simp [hz]

/-- Full physical escape follows from a vanishing late fourth-root budget
for the single uncentered minimum-deficit sum. -/
theorem calibrated_quarter_escape_of_late_uncentered_minimum {α β : ℝ} (hα : 0 ≤ α) (hpow : 57*α < 1)
    (hβ : 0 ≤ β) (hβ' : β < 1/28) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c)
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d), 0 ≤ b d s ∧
      uncenteredQuarterStratum ⌊(d:ℝ)^α⌋₊ d (m d) (s-2)
        (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) ≤ (b d s)^4)
    (hlim : Tendsto (fun d : ℕ => ∑s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d),b d s) atTop (𝓝 0)) :
    RandomEscapeGood (1/4) m c (witness (ε:=1/4) (by norm_num) (by norm_num)).size := by
  apply calibrated_quarter_escape_of_late_anchored_minimum hα hpow hβ hβ' fam b _ hlim
  filter_upwards [hb,eventually_ge_atTop (1:ℕ)] with d hb hd s hs
  rw [anchoredDenseStratum_quarter_eq_uncentered (by omega)]
  exact hb s hs

end EllipsoidFitting.Roadmap.ProfileEscape
