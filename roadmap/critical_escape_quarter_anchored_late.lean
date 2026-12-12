import roadmap.critical_escape_three_anchored
import roadmap.critical_escape_quarter_minimum

/-! # Quarter-schedule escape from late, tail-anchored terms at deficit two

On either calibrated sample, escape follows from a summable signed estimate
at locations above a polynomial cutoff. The surviving terms fit the suffix
budget and have a long tree in each copy, with between sixteen and twenty-two
incidences after accounting for the tail endpoints. The absolute estimate
for the full second stratum supplies the fourth-root budget at earlier levels. -/

open Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins

open private remaining_head_of_three_anchored from roadmap.critical_escape_three_anchored
open private split_weight_sum from roadmap.critical_escape_quarter_minimum

/-- The quartic signed task vanishes identically at deficits three and four
on the quarter schedule. -/
theorem quarter_higher_anchored_dense_eq_zero {z : ℕ} (hz : 3 ≤ z) (hz' : z ≤ 4)
    (T d m n : ℕ) (f : DerivationTree →₀ ℝ) : anchoredDenseStratum z T (1/4) d m n f = 0 := by
  unfold anchoredDenseStratum
  apply Finset.sum_eq_zero
  intro C _
  apply Finset.sum_eq_zero
  intro X _
  dsimp only
  split_ifs with h
  · by_contra hne
    have he := live_multiTailAnchorExponent_le C X hne (z:=z) (by have := h.1; omega)
    have hkeep := (quarter_anchor_budget_iff (by omega : 2 ≤ z) hz' he).mp h.2.2
    omega
  · rfl

private theorem quarter_dense_le_minimum_absolute (T d m n : ℕ) (f : DerivationTree →₀ ℝ) :
    anchoredDenseStratum 2 T (1/4) d m n f ≤
      ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*((n+1)+2)),
        if (dimensionDeficit X.trees X.pattern).toNat=2 then |collisionFourthTerm d m C X| else 0 := by
  unfold anchoredDenseStratum
  apply Finset.sum_le_sum
  intro C _
  apply Finset.sum_le_sum
  intro X _
  dsimp only
  split_ifs with h h' h'
  · exact le_abs_self _
  · exact (h' h.1).elim
  · exact abs_nonneg _
  · rfl

/-- A late fourth-root budget for the four-copy, suffix-localized, signed
second stratum implies the complete quarter-schedule escape estimate. -/
theorem calibrated_quarter_escape_of_late_anchored_minimum {α β : ℝ} (hα : 0 ≤ α) (hpow : 57*α < 1)
    (hβ : 0 ≤ β) (hβ' : β < 1/28) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c)
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d), 0 ≤ b d s ∧
      anchoredDenseStratum 2 ⌊(d:ℝ)^α⌋₊ (1/4) d (m d) (s-2)
        (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) ≤ (b d s)^4)
    (hlim : Tendsto (fun d : ℕ => ∑s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d),b d s) atTop (𝓝 0)) :
    RandomEscapeGood (1/4) m c (witness (ε:=1/4) (by norm_num) (by norm_num)).size := by
  let S := (witness (ε:=1/4) (by norm_num) (by norm_num)).size
  let j (d : ℕ) := ⌊(d:ℝ)^β⌋₊
  let T (d : ℕ) := ⌊(d:ℝ)^α⌋₊
  let f := retainedWith (1/4) c S
  apply calibrated_escape_of_remaining_anchored_deficits (q:=5) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) fam hα hpow (by norm_num [exponent])
  apply remaining_head_of_three_anchored (by norm_num) (by norm_num) fam T
  intro z hz
  obtain ⟨hz2,hz5⟩ := Finset.mem_Ico.mp hz
  by_cases htwo : z=2
  · subst z
    obtain ⟨v,hv,hmin⟩ := calibrated_quarter_early_pinned_minimum hβ hβ' fam
    let w (d s : ℕ) := if s < j d then (d:ℝ)^(-v) else b d s
    have hw : ∀ᶠ d : ℕ in atTop, ∀s∈Finset.Ico 2 (levels (1/4) d), 0 ≤ w d s ∧
        anchoredDenseStratum 2 (T d) (1/4) d (m d) (s-2) (f d) ≤ (w d s)^4 := by
      filter_upwards [hb,hmin] with d hl he s hs
      obtain ⟨hs2,hsJ⟩ := Finset.mem_Ico.mp hs
      by_cases h : s < j d
      · simp only [w,ite_eq_left h]
        refine ⟨by positivity,(quarter_dense_le_minimum_absolute _ _ _ _ _).trans ?_⟩
        apply (he (s-2+1) (show s-2+1+1 ≤ j d by omega)).trans_eq
        rw [←Real.rpow_mul_natCast (Nat.cast_nonneg d)]
        congr 1
        ring
      · simpa only [w,ite_eq_right h] using hl s (Finset.mem_Ico.mpr ⟨max_le hs2 (le_of_not_gt h),hsJ⟩)
    refine ⟨w,hw,?_⟩
    have hdecay := (tendsto_rpow_neg_atTop (sub_pos.mpr hv)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    have hup : Tendsto (fun d : ℕ => (d:ℝ)^(-(v-β)) +
        ∑s∈Finset.Ico (max 2 (j d)) (levels (1/4) d), b d s) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, j, add_zero] using hdecay.add hlim
    apply squeeze_zero' (hw.mono fun _ h => Finset.sum_nonneg fun s hs => (h s hs).1) _ hup
    filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    apply (split_weight_sum (j d) (levels (1/4) d) (by positivity : 0 ≤ (d:ℝ)^(-v)) (b d)).trans
    apply add_le_add_left
    apply (mul_le_mul_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hd'.le β)) (Real.rpow_nonneg hd'.le (-v))).trans_eq
    rw [←Real.rpow_add hd']
    congr 1
    ring
  · refine ⟨fun _ _ => 0,.of_forall (fun d s _ => ⟨le_rfl,?_⟩),?_⟩
    · rw [quarter_higher_anchored_dense_eq_zero (by omega) (by omega)]
      norm_num
    · simp

end EllipsoidFitting.Roadmap.ProfileEscape
