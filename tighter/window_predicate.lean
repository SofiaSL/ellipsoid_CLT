import tighter.rounding
import model.monotone

/-!
# The relative-window goal predicate (worker A05)

`RelativeWindow f` (handoff `lean_inventory_and_interfaces.proposed_new_goal_predicate`): for every
deterministic `n : ℕ → ℕ`, eventually `n(d) ≤ (1 - f(d)) μ_d` implies `fitProb d (n d) → 1`, and
eventually `(1 + f(d)) μ_d ≤ n(d)` implies `fitProb d (n d) → 0`, where `μ_d = d(d+1)/4`.

Proved here, with no hypotheses beyond scalar ones:

* `RelativeWindow.mono`: a window for a smaller `f` is a window for a larger `f`;
* `relativeWindow_of_endpoints` / `RelativeWindow.endpoints`: the window is equivalent to the two
  limits at `m₋ = ⌊(1-f)μ⌋`, `m₊ = ⌈(1+f)μ⌉` (sample monotonicity `fitProb_antitone`);
* center conversion to the square center `d^2/4` (`SquareCenterWindow`) and back, with slack `2f`;
* `RelativeWindow (f_K)` implies `RelativeWindow (d^(-c))` for every fixed `c < 1/14`, in
  particular `c = 1/15`, by log-versus-power domination (not via the old fixed-ε theorem);
-/

open Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

/-- A two-sided window with center `c(d)` and relative slack `f(d)`. -/
def CenteredWindow (c f : ℕ → ℝ) : Prop :=
  ∀ m : ℕ → ℕ,
    ((∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤ (1 - f d) * c d) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1)) ∧
    ((∀ᶠ d : ℕ in atTop, (1 + f d) * c d ≤ m d) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0))

/-- The goal predicate: center `μ_d = d(d+1)/4`, relative slack `f`. Unfolds to
`∀ m, ((∀ᶠ d, m d ≤ (1 - f d) * center d) → fitProb → 1) ∧
((∀ᶠ d, (1 + f d) * center d ≤ m d) → fitProb → 0)`. -/
def RelativeWindow (f : ℕ → ℝ) : Prop := CenteredWindow center f

/-- The same predicate with the square center `d^2/4`. -/
def SquareCenterWindow (f : ℕ → ℝ) : Prop := CenteredWindow (fun d => (d : ℝ) ^ 2 / 4) f

/-- General transfer: shrinking the two thresholds' complements preserves a window. -/
theorem CenteredWindow.of_le {c c' f g : ℕ → ℝ} (h : CenteredWindow c f)
    (hlo : ∀ᶠ d : ℕ in atTop, (1 - g d) * c' d ≤ (1 - f d) * c d)
    (hhi : ∀ᶠ d : ℕ in atTop, (1 + f d) * c d ≤ (1 + g d) * c' d) :
    CenteredWindow c' g := by
  intro m
  refine ⟨fun hm => (h m).1 ?_, fun hm => (h m).2 ?_⟩
  · filter_upwards [hm, hlo] with d h1 h2 using h1.trans h2
  · filter_upwards [hm, hhi] with d h1 h2 using h2.trans h1

/-- Monotonicity in the slack (for any nonnegative center). -/
theorem CenteredWindow.mono {c f g : ℕ → ℝ} (h : CenteredWindow c f) (hc : ∀ d, 0 ≤ c d)
    (hfg : ∀ᶠ d : ℕ in atTop, f d ≤ g d) : CenteredWindow c g :=
  h.of_le (hfg.mono fun d hd => mul_le_mul_of_nonneg_right (by linarith) (hc d))
    (hfg.mono fun d hd => mul_le_mul_of_nonneg_right (by linarith) (hc d))

/-- `RelativeWindow` is monotone: a window for a smaller `f` is a window for a larger `g`. -/
theorem RelativeWindow.mono {f g : ℕ → ℝ} (h : RelativeWindow f)
    (hfg : ∀ᶠ d : ℕ in atTop, f d ≤ g d) : RelativeWindow g :=
  CenteredWindow.mono h center_nonneg hfg

theorem SquareCenterWindow.mono {f g : ℕ → ℝ} (h : SquareCenterWindow f)
    (hfg : ∀ᶠ d : ℕ in atTop, f d ≤ g d) : SquareCenterWindow g :=
  CenteredWindow.mono h (fun d => by positivity) hfg

/-! ## Endpoints and sample monotonicity -/

/-- The two endpoint limits at `m₋ = ⌊(1-f)μ⌋` and `m₊ = ⌈(1+f)μ⌉` give the whole window, by
sample monotonicity of `fitProb`. -/
theorem relativeWindow_of_endpoints {f : ℕ → ℝ}
    (hminus : Tendsto (fun d => fitProb d (mMinus f d)) atTop (𝓝 1))
    (hplus : Tendsto (fun d => fitProb d (mPlus f d)) atTop (𝓝 0)) : RelativeWindow f := by
  intro m
  constructor
  · intro hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hminus tendsto_const_nhds ?_
      (Eventually.of_forall fun d => fitProb_le_one d (m d))
    filter_upwards [hm] with d hd
    exact fitProb_antitone d (le_mMinus_of_le hd)
  · intro hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hplus
      (Eventually.of_forall fun d => zero_le) ?_
    filter_upwards [hm] with d hd
    exact fitProb_antitone d (mPlus_le_of_le hd)

/-- Conversely a window gives the endpoint limits (when `f ≤ 1` eventually). -/
theorem RelativeWindow.endpoints {f : ℕ → ℝ} (h : RelativeWindow f)
    (hf : ∀ᶠ d : ℕ in atTop, f d ≤ 1) :
    Tendsto (fun d => fitProb d (mMinus f d)) atTop (𝓝 1) ∧
      Tendsto (fun d => fitProb d (mPlus f d)) atTop (𝓝 0) :=
  ⟨(h (mMinus f)).1 (hf.mono fun _ hd => mMinus_le hd),
    (h (mPlus f)).2 (Eventually.of_forall fun _ => le_mPlus)⟩

theorem relativeWindow_iff_endpoints {f : ℕ → ℝ} (hf : ∀ᶠ d : ℕ in atTop, f d ≤ 1) :
    RelativeWindow f ↔ Tendsto (fun d => fitProb d (mMinus f d)) atTop (𝓝 1) ∧
      Tendsto (fun d => fitProb d (mPlus f d)) atTop (𝓝 0) :=
  ⟨fun h => h.endpoints hf, fun h => relativeWindow_of_endpoints h.1 h.2⟩

/-! ## Center conversion -/

/-- From center `d(d+1)/4` to center `d^2/4`, doubling the slack. -/
theorem squareCenterWindow_of_relativeWindow {f : ℕ → ℝ} (h : RelativeWindow f)
    (hconv : ∀ᶠ d : ℕ in atTop, 0 ≤ f d ∧ 1 + f d ≤ f d * d) :
    SquareCenterWindow (fun d => 2 * f d) :=
  CenteredWindow.of_le h (hconv.mono fun _ hd => sq_lower_le_center_lower hd.1)
    (hconv.mono fun _ hd => center_upper_le_sq_upper hd.2)

/-- From center `d^2/4` to center `d(d+1)/4`, doubling the slack. -/
theorem relativeWindow_of_squareCenterWindow {f : ℕ → ℝ} (h : SquareCenterWindow f)
    (hconv : ∀ᶠ d : ℕ in atTop, 0 ≤ f d ∧ 1 + f d ≤ f d * d) :
    RelativeWindow (fun d => 2 * f d) :=
  CenteredWindow.of_le h (hconv.mono fun _ hd => center_lower_le_sq_lower hd.1 hd.2)
    (hconv.mono fun _ hd => sq_upper_le_center_upper hd.1)

/-! ## Pure-power corollaries of the logarithmic window -/

/-- `RelativeWindow (f_K)` implies `RelativeWindow (d^(-c))` for every fixed `c < 1/14`
(in particular every `0 < c < 1/14`), by log-versus-power domination. -/
theorem relativeWindow_rpow_of_fK {K c : ℝ} (h : RelativeWindow (fK K)) (hc : c < 1 / 14) :
    RelativeWindow (fun d => (d : ℝ) ^ (-c)) :=
  h.mono (eventually_fK_le_rpow K hc)

/-- The endpoint `c = 1/15`. -/
theorem relativeWindow_one_fifteenth_of_fK {K : ℝ} (h : RelativeWindow (fK K)) :
    RelativeWindow (fun d => (d : ℝ) ^ (-(1 / 15 : ℝ))) :=
  relativeWindow_rpow_of_fK h (by norm_num)

theorem two_mul_fK (K : ℝ) (d : ℕ) : 2 * fK K d = fK (2 * K) d := by
  unfold fK slack; ring

/-- Square-center version of the logarithmic window: `SquareCenterWindow (f_{2K})`. -/
theorem squareCenterWindow_fK {K : ℝ} (hK : 0 < K) (h : RelativeWindow (fK K)) :
    SquareCenterWindow (fK (2 * K)) := by
  have := squareCenterWindow_of_relativeWindow h (eventually_fK_conversion hK)
  simpa only [two_mul_fK] using this

/-- Square-center pure powers: `SquareCenterWindow (d^(-c))` for every fixed `c < 1/14`. -/
theorem squareCenterWindow_rpow_of_fK {K c : ℝ} (hK : 0 < K) (h : RelativeWindow (fK K))
    (hc : c < 1 / 14) : SquareCenterWindow (fun d => (d : ℝ) ^ (-c)) :=
  (squareCenterWindow_fK hK h).mono (eventually_fK_le_rpow (2 * K) hc)

end EllipsoidFitting.TighterWindow
