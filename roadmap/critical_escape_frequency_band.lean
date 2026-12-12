import roadmap.critical_escape_remainder_levels
import roadmap.critical_escape_discarded_mass
import roadmap.critical_fluctuation_profile

/-! # Frequency of long trees in the signed escape remainder

The cumulative collision through the full escape depth can be restricted to
words with an explicit range of counts of long trees. At late locations where
the short-tree mass gap is effective, both edges of this range involve the
inverse cube of the tree cutoff, with a logarithmic factor in the upper bound.
The omitted operator norms sum to at most three over the dimension squared
with probability tending to one. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  VerticalTailVariance ShortCollision HorizontalTasks
open private cost_marked_mass from roadmap.critical_escape_remainder_levels

/-- Keep words below the upper frequency threshold. When the lower tail
of the count is small enough to omit, keep only words strictly above it. -/
def escapeFrequencyBand {f : DerivationTree →₀ ℝ} (d K T j : ℕ) (w : Fin j → f.support) : Prop :=
  let n := letterCount (fun t : f.support => T < t.val.cost) w
  n < 2*(thirdCostBound K/((T:ℝ)+1)^3)*j+23*Real.log d ∧
    ((10000*(T+1) ≤ K ∧ 92*Real.log d ≤ frequencyGap T*j) → frequencyGap T*j/4 < n)

/-- The total product mass outside the count range at one word length is
at most two inverse twenty-third powers of the dimension. -/
private theorem outside_band_mass {d K T j : ℕ} (hd : 0 < d) {γ : ℝ} (hg : 0 ≤ γ)
    (f : DerivationTree →₀ ℝ) (hm : orderedMass γ f ≤ 1)
    (htail : orderedMass γ f - orderedMass γ (shortInput T f) ≤ thirdCostBound K/((T:ℝ)+1)^3)
    (hshort : 10000*(T+1) ≤ K → orderedMass γ (shortInput T f) ≤ 1-frequencyGap T) :
    (∑ w : Fin j → f.support, if ¬escapeFrequencyBand d K T j w then
      ∏i,γ^(w i).val.cost*(f (w i).val)^2 else 0) ≤ 2/(d:ℝ)^23 := by
  let p := fun t : f.support => γ^t.val.cost*(f t.val)^2
  let P := fun t : f.support => T< t.val.cost
  let a := thirdCostBound K/((T:ℝ)+1)^3
  let high := fun w : Fin j → f.support => 2*a*j+23*Real.log d ≤ letterCount P w
  let low := fun w : Fin j → f.support =>
    (10000*(T+1) ≤ K ∧ 92*Real.log d ≤ frequencyGap T*j) ∧ fewLong T (frequencyGap T) w
  let W := fun w : Fin j → f.support => ∏i,p (w i)
  have hp (t) : 0 ≤ p t := mul_nonneg (pow_nonneg hg _) (sq_nonneg _)
  have hW (w) : 0 ≤ W w := Finset.prod_nonneg (fun i _ => hp (w i))
  have hm' : (∑t,p t) ≤ 1 := (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)).le.trans hm
  have hmark : (∑t,if P t then p t else 0) ≤ a := (cost_marked_mass (γ:=γ) f T).le.trans htail
  have hmark' : (∑t,@ite ℝ (P t) (Classical.propDecidable _) (p t) 0) ≤ a := by
    apply le_trans _ hmark
    apply Finset.sum_le_sum
    intro t _
    by_cases h : P t <;> simp only [h,ite_true,ite_false,le_refl]
  have hh : (∑ w,if high w then W w else 0) ≤ 1/(d:ℝ)^23 := many_letters_mass p P hp hm' hmark' hd j 23
  have hl : (∑ w,if low w then W w else 0) ≤ 1/(d:ℝ)^23 := by
    by_cases h : 10000*(T+1) ≤ K ∧ 92*Real.log d ≤ frequencyGap T*j
    · simpa only [low,h,true_and,W,p] using
        few_long_mass (j:=j) (N:=23) hd hg f hm (hshort h.1) (by norm_num; exact h.2)
    · simp only [low,h,false_and,ite_false,Finset.sum_const_zero]; positivity
  calc
    _ ≤ ∑ w : Fin j → f.support, ((if high w then W w else 0)+(if low w then W w else 0)) := by
      apply Finset.sum_le_sum
      intro w _
      change (if ¬escapeFrequencyBand d K T j w then W w else 0) ≤ _
      have iff_bad : ¬escapeFrequencyBand d K T j w ↔ high w ∨ low w := by
        simp only [escapeFrequencyBand,high,low,fewLong,P,a,not_and_or,not_lt,Classical.not_imp]
      by_cases hh : high w <;> by_cases hl : low w <;> simp [iff_bad,hh,hl,hW w]
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact (add_le_add hh hl).trans_eq (by ring)

/-- For any deterministic cost cutoff, the same sample event gives the
operator approximation at every collision location along the escape schedule. -/
theorem calibrated_escape_frequency_band_levels {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (T : ℕ → ℕ) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      ∀ s ∈ Finset.Ico 2 (levels ε d),
        ‖randomCollisionPart f s v-wordFilteredCollision f (aspect d (m d))
          (escapeFrequencyBand d (degree ε d) (T d)) s v‖ ≤ 3/(d:ℝ)^3) := by
  apply calibrated_word_filter_approximation hε hu fam (levels ε) _
    ((levels_le_dimension hε hu).mono (fun _ h => by exact_mod_cast h))
  filter_upwards [calibrated_profile_inputs hε hu fam,calibrated_discarded_mass_inverse_cube hε hu fam,
    calibrated_short_mass_gap_linear hε hu fam,eventually_ge_atTop (2:ℕ)] with d hf ht hs hd j _ _
  apply (outside_band_mass hf.1 (by dsimp [aspect]; positivity) _ hf.2.2.2.2.2.1 (ht (T d)) (hs (T d))).trans
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h3 := pow_le_pow_right₀ hd1 (by decide : 1 ≤ 3)
  rw [div_le_div_iff₀ (by positivity) (by positivity),show (d:ℝ)^23=(d:ℝ)^3*(d:ℝ)^20 by ring]
  exact (mul_le_mul_of_nonneg_right (hd2.trans (by simpa using h3)) (by positivity)).trans_eq (one_mul _).symm

/-- The cumulative norm of the omitted operators is at most `3/d²` on the
full escape schedule, for either sample and any deterministic cutoff. -/
theorem calibrated_escape_frequency_band_sum {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (T : ℕ → ℕ) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      (∑ s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart f s v -
        wordFilteredCollision f (aspect d (m d)) (escapeFrequencyBand d (degree ε d) (T d)) s v‖) ≤ 3/(d:ℝ)^2) := by
  apply (calibrated_escape_frequency_band_levels hε hu fam T).mono
  filter_upwards [levels_le_dimension hε hu,eventually_gt_atTop (0:ℕ)] with d hJ hd v h
  have hcard : ((Finset.Ico 2 (levels ε d)).card:ℝ) ≤ d := by
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hJ
  have hsum := Finset.sum_le_sum h
  rw [Finset.sum_const,nsmul_eq_mul] at hsum
  exact hsum.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by field_simp))

/-- The high-degree escape test follows if the signed frequency-restricted
collision minus its original short-tree part fits the unused fixed radius.
The cost of omitting the exterior frequencies is explicit. -/
theorem calibrated_escape_of_frequency_band_remainder {ε α : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hα : 0 ≤ α) (hpow : 57*α < 1)
    (hrem : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      let T := ⌊(d:ℝ)^α⌋₊
      (∑ s ∈ Finset.Ico 2 (levels ε d), ‖wordFilteredCollision f (aspect d (m d))
        (escapeFrequencyBand d (degree ε d) T) s v - randomCollisionPart (shortInput T f) s v‖) ≤
          1/16-3/(d:ℝ)^2)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ 1/8) := by
  let T := fun d : ℕ => ⌊(d:ℝ)^α⌋₊
  apply calibrated_escape_of_polynomial_remainder hε hu fam hα hpow
  apply ((calibrated_escape_frequency_band_sum hε hu fam T).and hrem).mono
  apply Eventually.of_forall
  intro d v ⟨h₁,h₂⟩
  let f := retainedWith ε c (witness hε hu).size d
  let X := fun s => randomCollisionPart f s v
  let Y := fun s => wordFilteredCollision f (aspect d (m d)) (escapeFrequencyBand d (degree ε d) (T d)) s v
  let Z := fun s => randomCollisionPart (shortInput (T d) f) s v
  have htriangle (s : ℕ) : ‖X s-Z s‖ ≤ ‖X s-Y s‖+‖Y s-Z s‖ := by
    simpa only [dist_eq_norm] using dist_triangle (X s) (Y s) (Z s)
  have h := Finset.sum_le_sum (s:=Finset.Ico 2 (levels ε d)) (fun s _ => htriangle s)
  rw [Finset.sum_add_distrib] at h
  exact h.trans ((add_le_add h₁ h₂).trans_eq (by ring))

end EllipsoidFitting.Roadmap.ProfileEscape
