import roadmap.critical_filtered_eighth_words
import roadmap.critical_first_capped_nonback

/-! # A capped first eighth moment for the seven-fourths window

Only the first nonbacktracking word sum uses the height and stem restrictions.
At this location a high-probability comparison on the original Gaussian sample
suffices before applying the harmonic estimate to all later locations. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape

/-- The first signed estimate on capped trees and the later estimates on the
original retained trees, with a uniform constant over the locations. -/
def CappedUnpaidActivationWordsAt (p ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop,
    let f := retainedWith ε c S d
    let g := f.filter (HorizontalTasks.cappedTree ε d)
    firstUnpaidEighthWords ε d (m d) (firstMomentTreeCutoff d) g ≤ C*(d:ℝ)^(-p) ∧
      LaterActivationWordsAt p C ε d (m d) f

/-- At any fixed internal slack in [6/25, 1/4), the needed eighth power is
strictly above eight times the inverse-cube decay exponent. -/
theorem seven_fourths_of_capped_unpaid_eighth_at {τ p : ℝ} (hτ : 0 < τ) (hu : τ < 1/2)
    (hlo : 6/25 ≤ τ) (hhi : τ < 1/4) (hp : 8*(1/2-τ) < p)
    (words : OnWindowFamiliesAt hτ hu (CappedUnpaidActivationWordsAt p))
    (base : OnWindowFamiliesAt hτ hu VerticalPolynomial.TransverseBaseTask)
    (pairing : OnWindowFamiliesAt hτ hu (VerticalPolynomial.ReferencePairingPower (1/5))) :
    CriticalWindow (1/4) := by
  let r := min p (11/5)
  have hr : 8*(1/2-τ) < r := lt_min hp (by linarith)
  have hrp : r ≤ p := min_le_left _ _
  have hrc : r ≤ 11/5 := min_le_right _ _
  let t := ((1/2-τ)+r/8)/2
  have hgt : (1/2-τ) < t := by dsimp [t]; linarith
  have htr : 8*t < r := by dsimp [t]; linarith
  have htc : t ≤ 11/40 := by linarith
  let b := ((1/2-τ)+t)/2
  have hgb : (1/2-τ) < b := by dsimp [b]; linarith
  have hbt : b < t := by dsimp [b]; linarith
  let a := ((1/2-τ)+b)/2
  have hga : (1/2-τ) < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a]; linarith
  apply seven_fourths_of_controls_at hτ hu hlo hhi _ base pairing
  intro m c fam
  let f := retainedWith τ c (witness hτ hu).size
  let T := ShortCollision.markedTreeCutoff (1/32)
  let A := fun d s => markedActivationLocation (m:=m d) (d:=d) τ (T d) (f d) s
  obtain ⟨C,hC,hW⟩ := words fam
  have hN : ∀ᶠ d : ℕ in atTop, let g := (f d).filter (HorizontalTasks.cappedTree τ d)
      firstNonbackWickWords τ d (m d) (firstMomentTreeCutoff d) g ≤ (C+6)*(d:ℝ)^(-r) := by
    filter_upwards [hW,calibrated_first_nonback_sub_unpaid_filter hτ hu fam,eventually_ge_atTop (1:ℕ)]
      with d hW htrim hd
    let g := (f d).filter (HorizontalTasks.cappedTree τ d)
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hU := hW.1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (neg_le_neg hrp)) hC)
    have he := (abs_le.mp (htrim (HorizontalTasks.cappedTree τ d) (firstMomentTreeCutoff d))).2
    change firstUnpaidEighthWords τ d (m d) (firstMomentTreeCutoff d) g ≤ _ at hU
    change firstNonbackWickWords τ d (m d) (firstMomentTreeCutoff d) g -
      firstUnpaidEighthWords τ d (m d) (firstMomentTreeCutoff d) g ≤ _ at he
    change firstNonbackWickWords τ d (m d) (firstMomentTreeCutoff d) g ≤ _
    have hs := Real.rpow_le_rpow_of_exponent_le hd1 (show -(3:ℝ) ≤ -r by linarith)
    have hl := Real.rpow_le_rpow_of_exponent_le hd1 (show -(9/4:ℝ) ≤ -r by linarith)
    linarith only [hU,he,hs,hl]
  apply horizontal_control_of_weighted_marked_localized (a:=a) (η:=1/32) hτ hu hhi.le
    (by unfold exponent; linarith) (by norm_num) (by norm_num) (by linarith) (by unfold exponent; linarith) fam
  apply activation_weighted_of_first_good hτ hu hab hbt A
  · exact fun d s i j => markedActivationLocation_poly _ _ _ s i j
  · have hfirst := calibrated_first_good_of_capped_eighth hτ hu hhi.le fam
        (C:=C+6) (x:=b) (p:=r) (by linarith) (by linarith) (by linarith) hN
    simpa only [A, markedActivationLocation, gramLocalizedCollision, ite_true] using hfirst
  · filter_upwards [calibrated_activation_location_moment_at hτ hu hlo hhi.le htc fam,hW,
      absorb_rpow_constant (p:=p) (q:=8*t) (by linarith) C,
      absorb_rpow_constant (p:=p/2) (q:=4*t) (by linarith) C] with d hM hW h8 h4 s hs
    obtain ⟨hs,hD⟩ := Finset.mem_Ico.mp hs
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    exact hM n hD ((hW.2 n (by omega) hD).imp (fun h => h.trans h8) (fun h => h.trans h4))

/-- For the unit-prefactor window it suffices to test capped trees in the
first signed sum, at any power strictly above 52/25. -/
theorem seven_fourths_of_capped_unpaid_eighth {p : ℝ} (hp : 52/25 < p)
    (words : OnSevenFourthsFamilies (CappedUnpaidActivationWordsAt p))
    (base : OnSevenFourthsFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnSevenFourthsFamilies (VerticalPolynomial.ReferencePairingPower (1/5))) :
    CriticalWindow (1/4) := by
  apply seven_fourths_of_capped_unpaid_eighth_at (τ:=6/25) (by norm_num) (by norm_num) le_rfl
    (by norm_num) _ words base pairing
  linarith

/-- Choose the internal sample slack from the available eighth-moment power. -/
noncomputable def sevenFourthsMomentSlack (p : ℝ) : ℝ := 1/4 - min (1/100) ((p-2)/16)

private theorem sevenFourthsMomentSlack_bounds {p : ℝ} (hp : 2 < p) :
    6/25 ≤ sevenFourthsMomentSlack p ∧ sevenFourthsMomentSlack p < 1/4 ∧
    8*(1/2-sevenFourthsMomentSlack p) < p := by
  have hl : (0:ℝ) < min (1/100) ((p-2)/16) := lt_min (by norm_num) (by linarith)
  have hu := min_le_left (1/100:ℝ) ((p-2)/16)
  have hr := min_le_right (1/100:ℝ) ((p-2)/16)
  unfold sevenFourthsMomentSlack
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The two calibrated sample families selected by the available moment power. -/
def OnSevenFourthsMomentFamilies {p : ℝ} (hp : 2 < p) :=
  let τ := sevenFourthsMomentSlack p
  let h := sevenFourthsMomentSlack_bounds hp
  OnWindowFamiliesAt (τ:=τ) (by dsimp only [τ]; linarith [h.1])
    (by dsimp only [τ]; linarith [h.2.1])

/-- For any one-sided signed eighth rate strictly faster than d^(-2),
one explicit pair of calibrated families suffices for the exact 7/4 window.
The constants may depend on the chosen power and on the family. -/
theorem seven_fourths_of_capped_eighth_above_two {p : ℝ} (hp : 2 < p)
    (words : OnSevenFourthsMomentFamilies hp (CappedUnpaidActivationWordsAt p))
    (base : OnSevenFourthsMomentFamilies hp VerticalPolynomial.TransverseBaseTask)
    (pairing : OnSevenFourthsMomentFamilies hp (VerticalPolynomial.ReferencePairingPower (1/5))) :
    CriticalWindow (1/4) := by
  obtain ⟨hlo,hhi,hp'⟩ := sevenFourthsMomentSlack_bounds hp
  have hτ : 0 < sevenFourthsMomentSlack p := by linarith
  have hu : sevenFourthsMomentSlack p < 1/2 := by linarith
  exact seven_fourths_of_capped_unpaid_eighth_at hτ hu hlo hhi hp' words base pairing

end EllipsoidFitting.Roadmap
