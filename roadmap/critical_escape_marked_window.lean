import roadmap.critical_escape_marked_random
import roadmap.critical_escape_window

/-! # The critical window from four signed, marked escape strata

At deficit `z`, the remaining signed terms have more than `12*z-20`
effective incidences. Each copy fits the suffix budget and contains a
tree exceeding the short-input cutoff. Deficit six is controlled absolutely
at every internal schedule used by the endpoint. -/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape

/-- At a fixed degree exponent, only deficits below `q` need a signed estimate. -/
theorem calibrated_escape_of_remaining_head_deficits {q : ℕ} (hq : 2 ≤ q) (hq6 : q ≤ 6)
    {ε α : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hα : 0 ≤ α) (hpow : 57*α < 1) (hκ : (3*(q:ℝ)+10)*exponent ε < (q:ℝ)-1)
    (H : RemainingHeadDeficits q (fun d : ℕ => ⌊(d:ℝ)^α⌋₊) ε m c (witness hε hu).size) :
    RandomEscapeGood ε m c (witness hε hu).size :=
  calibrated_escape_of_small_marked_suffix hε hu hs fam hα hpow
    (suffix_task_of_remaining_head_deficits hq hq6 hε hu fam hκ _ H)

/-- On both calibrated samples, four dense signed escape strata, the low-level
estimate and both vertical estimates imply the unit-prefactor critical window. -/
theorem criticalWindow_of_four_head_deficits {α : ℝ} (hα : 0 ≤ α) (hpow : 57*α < 1)
    (low : OnCalibratedFamilies HorizontalTasks.SimultaneousLowGood)
    (escape : OnCalibratedFamilies (RemainingHeadDeficits 6 (fun d : ℕ => ⌊(d:ℝ)^α⌋₊)))
    (base : OnCalibratedFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnCalibratedFamilies VerticalPolynomial.ReferencePairingTask) :
    ∀ ε : ℝ, 0 < ε → CriticalWindow ε := by
  apply criticalWindow_of_random_escape_tasks low _ base pairing
  intro τ hτ hu hs m c fam
  apply calibrated_escape_of_remaining_head_deficits (q:=6) (by decide) (by decide) hτ hu hs fam
    hα hpow _ (escape hτ hu hs fam)
  unfold exponent
  norm_num
  linarith

end EllipsoidFitting.Roadmap
