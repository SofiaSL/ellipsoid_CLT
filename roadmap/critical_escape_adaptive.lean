import roadmap.critical_escape_marked_window

/-! # Signed escape terms at a fixed degree exponent

For deficit `z` and effective incidence count `E`, the absolute estimate
pays the term whenever `(4+E/2)κ < z-1`. Applying this test at each actual
degree exponent leaves a signed fourth moment on its exact complementary
support. A common exponent just above `κ` works for every paid integer
incidence count in the finitely many low deficits. -/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
open private headDenseFourth_eq_wick from roadmap.critical_escape_four_deficits

/-- Largest effective incidence count within the native ceiling that can be
paid at degree exponent `κ` and deficit `z`. -/
noncomputable def paidIncidenceCutoff (κ : ℝ) (z : ℕ) : ℕ :=
  Nat.findGreatest (fun k : ℕ => (4+(k:ℝ)/2)*κ < (z:ℝ)-1) (6*z+12)

private theorem cutoff_fits {κ : ℝ} (hk : κ < 1/6) {z : ℕ} (hz : 2 ≤ z) :
    (4+(paidIncidenceCutoff κ z:ℝ)/2)*κ < (z:ℝ)-1 := by
  apply Nat.findGreatest_spec (P:=fun k : ℕ => (4+(k:ℝ)/2)*κ < (z:ℝ)-1) (Nat.zero_le (6*z+12))
  have hzr : (2:ℝ) ≤ z := by exact_mod_cast hz
  norm_num
  linarith

/-- For the native incidence counts, the omitted integers are exactly those
failing the strict power estimate, including equality at a threshold. -/
theorem above_paidIncidenceCutoff_iff {κ : ℝ} (hk0 : 0 ≤ κ) (hk : κ < 1/6)
    {z E : ℕ} (hz : 2 ≤ z) (hE : E ≤ 6*z+12) :
    paidIncidenceCutoff κ z < E ↔ (z:ℝ)-1 ≤ (4+(E:ℝ)/2)*κ := by
  constructor
  · intro h
    exact le_of_not_gt fun hf => (Nat.not_le_of_gt h) (Nat.le_findGreatest hE hf)
  · intro h
    by_contra! hle
    have hle' : (E:ℝ) ≤ paidIncidenceCutoff κ z := by exact_mod_cast hle
    have hmul := mul_le_mul_of_nonneg_right
      (show (4:ℝ)+E/2 ≤ 4+(paidIncidenceCutoff κ z:ℝ)/2 by linarith only [hle']) hk0
    exact (not_lt_of_ge h) (hmul.trans_lt (cutoff_fits hk hz))

/-- The signed fourth mass on those native words whose effective incidence
count exceeds the summable range at the given schedule. -/
noncomputable def unpaidMarkedSuffixFourth (T : ℕ) (ε : ℝ) (d m n : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*((n+1)+2)),
    let z := (dimensionDeficit X.trees X.pattern).toNat
    let E := profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2))
    if (everySuffixFits ε d (alternatingFlip 2) X.trees ∧ EveryCopyLong T (alternatingFlip 2) X.trees) ∧
      2 ≤ z ∧ z < 6 ∧ (z:ℝ)-1 ≤ (4+(E:ℝ)/2)*exponent ε then collisionFourthTerm d m C X else 0

private theorem adaptive_fourth_eq {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (T d m n : ℕ) (f : DerivationTree →₀ ℝ) :
    headDenseFourth 6 T (paidIncidenceCutoff (exponent ε)) ε d m n f =
      unpaidMarkedSuffixFourth T ε d m n f := by
  rw [headDenseFourth_eq_wick, unpaidMarkedSuffixFourth]
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro X _
  by_cases hzero : collisionFourthTerm d m C X = 0
  · simp [hzero]
  let z := (dimensionDeficit X.trees X.pattern).toNat
  by_cases hz : 2 ≤ z
  · have he : dimensionDeficit X.trees X.pattern = (z:ℕ) := by dsimp [z] at *; omega
    have hi := above_paidIncidenceCutoff_iff (exponent_pos hu).le
      (show exponent ε < 1/6 by unfold exponent; linarith) hz (live_paired_effective_incidences_le C X hzero he)
    exact if_congr (and_congr_right' (and_congr_right' (and_congr_right' hi))) rfl rfl
  · simp only [show ¬2 ≤ (dimensionDeficit X.trees X.pattern).toNat from hz, false_and, and_false, ite_false]

private theorem common_budget_exponent {κ : ℝ} (hk : κ < 1/6) :
    ∃ p : ℝ, κ < p ∧ p < 1 ∧ ∀ z ∈ Finset.Icc 2 6,
      (4+(headIncidenceBudget 6 (paidIncidenceCutoff κ) z:ℝ)/2)*p < (z:ℝ)-1 := by
  let v (z : ℕ) := 4+(headIncidenceBudget 6 (paidIncidenceCutoff κ) z:ℝ)/2
  let t (z : ℕ) := ((z:ℝ)-1)/v z
  let Z := Finset.Icc 2 6
  have hZ : Z.Nonempty := Finset.nonempty_Icc.mpr (by decide)
  have hv (z) : 0 < v z := by dsimp only [v]; positivity
  have ht (z) (hz : z ∈ Z) : κ < t z := by
    apply (lt_div_iff₀' (hv z)).mpr
    obtain ⟨hz2,hz6⟩ := Finset.mem_Icc.mp hz
    by_cases h : z < 6
    · simpa only [v, headIncidenceBudget, ite_eq_left h] using cutoff_fits hk hz2
    · obtain rfl : z=6 := by omega
      norm_num [v, headIncidenceBudget]
      linarith
  have hmin := lt_min (show κ < 1 by linarith) ((Finset.lt_inf'_iff hZ).mpr ht)
  obtain ⟨p,hlo,hhi⟩ := exists_between hmin
  obtain ⟨hp,hZp⟩ := lt_min_iff.mp hhi
  exact ⟨p,hlo,hp,fun z hz => (lt_div_iff₀' (hv z)).mp (hZp.trans_le (Finset.inf'_le t hz))⟩

/-- At deficit five the native ceiling is 42. The last two incidence counts
enter the signed task at the two indicated thresholds. -/
theorem unpaid_at_deficit_five {κ : ℝ} (hk0 : 0 ≤ κ) (hk : κ < 1/6) {E : ℕ} (hE : E ≤ 42) :
    (4:ℝ) ≤ (4+(E:ℝ)/2)*κ ↔ (E=41 ∧ 8/49 ≤ κ) ∨ (E=42 ∧ 4/25 ≤ κ) := by
  by_cases h41 : E=41
  · subst E; norm_num; constructor <;> intro h <;> linarith
  by_cases h42 : E=42
  · subst E; norm_num; constructor <;> intro h <;> linarith
  have he : (E:ℝ) ≤ 40 := by exact_mod_cast (show E ≤ 40 by omega)
  have hmul := mul_le_mul_of_nonneg_right (show (4:ℝ)+E/2 ≤ 24 by linarith) hk0
  simp [h41,h42]
  linarith

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape

/-- Fourth-root budgets for the signed mass left by the actual schedule. -/
def AdaptiveMarkedDeficits (T : ℕ → ℕ) (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ b : ℕ → ℕ → ℝ, (∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico 2 (levels ε d), 0 ≤ b d s ∧
    unpaidMarkedSuffixFourth (T d) ε d (m d) (s-2) (retainedWith ε c S d) ≤ (b d s)^4) ∧
    Tendsto (fun d => ∑ s ∈ Finset.Ico 2 (levels ε d), b d s) atTop (𝓝 0)

/-- A summable budget on precisely the marked words failing the incidence
power test bounds the cumulative random collision on a calibrated sample. -/
theorem calibrated_escape_of_adaptive_marked_deficits {ε α : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hα : 0 ≤ α) (hpow : 57*α < 1)
    (H : AdaptiveMarkedDeficits (fun d : ℕ => ⌊(d:ℝ)^α⌋₊) ε m c (witness hε hu).size) :
    RandomEscapeGood ε m c (witness hε hu).size := by
  obtain ⟨p,hκ,hp,hbud⟩ := common_budget_exponent (κ:=exponent ε) (by unfold exponent; linarith)
  obtain ⟨b,hb,hlim⟩ := H
  apply calibrated_escape_of_small_marked_suffix hε hu hs fam hα hpow
  apply suffix_task_of_head_budget (q:=6) (by decide) (paidIncidenceCutoff (exponent ε))
    hε hu fam hκ hp hbud _ b _ hlim
  simpa only [adaptive_fourth_eq hε hu] using hb

/-- The adaptive signed escape task, simultaneous low estimate, and two
vertical estimates imply the unit-prefactor critical window at every slack. -/
theorem criticalWindow_of_adaptive_marked_deficits {α : ℝ} (hα : 0 ≤ α) (hpow : 57*α < 1)
    (low : OnCalibratedFamilies HorizontalTasks.SimultaneousLowGood)
    (escape : OnCalibratedFamilies (AdaptiveMarkedDeficits (fun d : ℕ => ⌊(d:ℝ)^α⌋₊)))
    (base : OnCalibratedFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnCalibratedFamilies VerticalPolynomial.ReferencePairingTask) :
    ∀ ε : ℝ, 0 < ε → CriticalWindow ε := by
  apply criticalWindow_of_random_escape_tasks low _ base pairing
  intro τ hτ hu hs m c fam
  exact calibrated_escape_of_adaptive_marked_deficits hτ hu hs fam hα hpow (escape hτ hu hs fam)

end EllipsoidFitting.Roadmap
