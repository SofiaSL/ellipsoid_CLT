import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! # Summable cost bounds for the horizontal escape test

For total cost (R), combine the geometric count (2⁻ᴿ) with the raw
fourth-trace bound at fixed cost. The cost of four copies of a level-(s)
word is at least (4s), leaving a geometric factor after taking a fourth
root and summing over every location.
-/

open Filter Topology MeasureTheory
open scoped BigOperators ENNReal
namespace EllipsoidFitting.Roadmap.ShortCollision.PaidEscape

noncomputable def costBound (R : ℕ) : ℝ := (240+4*(R : ℝ))^(9*R)

private noncomputable def costTerm (d R : ℕ) : ℝ :=
  min ((3/4:ℝ)^R) ((3/2:ℝ)^R*costBound R/d)

noncomputable def envelope (d : ℕ) : ℝ := ∑' R : ℕ, costTerm d R

private theorem costTerm_nonneg (d R : ℕ) : 0≤ costTerm d R := by
  unfold costTerm costBound
  positivity

private theorem summable_terms (d : ℕ) : Summable (costTerm d) :=
  Summable.of_nonneg_of_le (costTerm_nonneg d) (fun _ => min_le_left ..)
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤3/4) (by norm_num))

theorem envelope_nonneg (d : ℕ) : 0≤ envelope d := tsum_nonneg (costTerm_nonneg d)

theorem envelope_tendsto_zero : Tendsto envelope atTop (𝓝 0) := by
  have hterm (R : ℕ) : Tendsto (fun d => costTerm d R) atTop (𝓝 0) := by
    have ht := tendsto_const_div_atTop_nhds_zero_nat ((3/2:ℝ)^R*costBound R)
    have hh := (tendsto_const_nhds (x:=(3/4:ℝ)^R)).min ht
    simpa [costTerm,min_eq_right (show 0≤(3/4:ℝ)^R by positivity)] using hh
  have h := tendsto_tsum_of_dominated_convergence
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)) hterm
    (.of_forall fun d R => (Real.norm_of_nonneg (costTerm_nonneg d R)).le.trans (min_le_left ..))
  change Tendsto (fun d => ∑' R : ℕ, costTerm d R) atTop (𝓝 0)
  simpa using h

/-- The zero-cost term provides a convenient comparison for exponentially
small errors from a growing tree cutoff. -/
theorem inv_dimension_le_envelope {d : ℕ} (hd : 0< d) : 1/(d:ℝ)≤ envelope d := by
  have h := (summable_terms d).sum_le_tsum ({0} : Finset ℕ) (fun R _ => costTerm_nonneg d R)
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hterm : costTerm d 0≤ envelope d := by simpa only [envelope,Finset.sum_singleton] using h
  apply le_trans _ hterm
  unfold costTerm costBound
  simp only [Nat.mul_zero,pow_zero,one_mul]
  exact le_min ((div_le_one (Nat.cast_pos.mpr hd : (0:ℝ)< d)).2 hd1) le_rfl

/-- Each surviving cost fiber obeys both estimates; summing them keeps a
geometric factor in the location and a common scalar tending to zero. -/
theorem sum_cost_fibers (d s : ℕ) (I : Finset ℕ) (p : ℕ → ℝ)
    (h : ∀ R∈I, 4*s≤ R ∧ p R≤(1/2:ℝ)^R ∧ p R≤ costBound R/d) :
    ∑ R∈I, p R ≤ ((2/3:ℝ)^s)^4*envelope d := by
  have hterm (R : ℕ) (hR : R∈I) : p R≤((2/3:ℝ)^s)^4*costTerm d R := by
    obtain ⟨hlen,h₁,h₂⟩ := h R hR
    have he : p R≤(2/3:ℝ)^R*costTerm d R := by
      rw [costTerm,mul_min_of_nonneg _ _ (by positivity : 0≤(2/3:ℝ)^R)]
      apply le_min
      · simpa only [←mul_pow,show (2/3:ℝ)*(3/4)=1/2 by norm_num] using h₁
      · rw [mul_div_assoc',←mul_assoc,←mul_pow,show (2/3:ℝ)*(3/2)=1 by norm_num,one_pow,one_mul]
        exact h₂
    apply he.trans (mul_le_mul_of_nonneg_right _ (costTerm_nonneg d R))
    rw [←pow_mul,Nat.mul_comm s 4]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
  apply (Finset.sum_le_sum hterm).trans
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((summable_terms d).sum_le_tsum I (fun i _ => costTerm_nonneg d i)) (by positivity)

/-- A positive deterministic budget for each trace fourth moment controls
the probability of the sum of norms with a single Markov bound. -/
theorem tail_of_fourth_budgets {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : Finset ι) (A Z : ι → Ω → ℝ) (b : ι → ℝ) {r : ℝ} (hr : 0< r)
    (hb : ∀ s∈I, 0< b s) (hB : 2*(∑ s∈I,b s)≤ r)
    (ha : ∀ s∈I, ∀ x, 0≤ A s x ∧ (A s x)^4≤ Z s x)
    (hi : ∀ s∈I, Integrable (Z s) μ) (hz : ∀ s∈I, ∫ x, Z s x ∂μ ≤ (b s)^4) :
    μ {x | r < ∑ s∈I, A s x} ≤ ENNReal.ofReal (2*(∑ s∈I,b s)/r) := by
  classical
  let Y (x : Ω) := ∑ s∈I, Z s x/(b s)^3
  have hZn (s : ι) (hs : s∈I) (x : Ω) : 0≤ Z s x := (pow_nonneg (ha s hs x).1 4).trans (ha s hs x).2
  have hyi : Integrable Y μ := integrable_finsetSum _ (fun s hs => (hi s hs).div_const _)
  have hyn (x : Ω) : 0≤ Y x := Finset.sum_nonneg (fun s hs => div_nonneg (hZn s hs x) (pow_nonneg (hb s hs).le _))
  have hyE : ∫ x, Y x ∂μ ≤ ∑ s∈I,b s := by
    unfold Y
    rw [integral_finsetSum _ (fun s hs => (hi s hs).div_const _)]
    apply Finset.sum_le_sum
    intro s hs
    rw [integral_div,div_le_iff₀ (pow_pos (hb s hs) _)]
    exact (hz s hs).trans_eq (by ring)
  have hyA (x : Ω) : (∑ s∈I, A s x) ≤ (∑ s∈I,b s)+Y x := by
    dsimp only [Y]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s hs
    by_cases h : A s x≤ b s
    · exact h.trans (le_add_of_nonneg_right (div_nonneg (hZn s hs x) (pow_nonneg (hb s hs).le _)))
    · have hh : A s x ≤ Z s x/(b s)^3 := by
        apply (le_div_iff₀ (pow_pos (hb s hs) _)).2
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb s hs).le (le_of_not_ge h) 3) (ha s hs x).1).trans
          ((show A s x*(A s x)^3=(A s x)^4 by ring).le.trans (ha s hs x).2)
      exact hh.trans (le_add_of_nonneg_left (hb s hs).le)
  apply (measure_mono (t:={x | r/2≤ Y x}) (fun x hx => by
    change r < ∑ s∈I,A s x at hx
    change r/2≤ Y x
    linarith only [hx,hB,hyA x])).trans
  rw [←ofReal_measureReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  have h := (mul_meas_ge_le_integral_of_nonneg (.of_forall hyn) hyi (r/2)).trans hyE
  apply (le_div_iff₀ hr).2
  linarith only [h]

end EllipsoidFitting.Roadmap.ShortCollision.PaidEscape
