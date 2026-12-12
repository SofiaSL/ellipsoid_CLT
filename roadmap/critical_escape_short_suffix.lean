import roadmap.critical_escape_late_cost

/-! # Suffix localization after truncating the tree cost

The omitted squared word mass decreases when the tree alphabet is truncated.
Consequently the same suffix budget localizes the short-input collision
throughout the calibrated escape schedule. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  VerticalTailVariance ShortCollision HorizontalTasks
open private short_word_sum from roadmap.critical_escape_marked_words
open private outside_suffix_mass eventually_calibrated_linear_zero from roadmap.critical_escape_late_cost

private theorem short_suffix_mass_le {γ : ℝ} (hγ : 0 ≤ γ) (ε : ℝ) (d s j T : ℕ)
    (f : DerivationTree →₀ ℝ) :
    (∑ w : Fin j → (shortInput T f).support, if ¬fitsCollisionCost ε d s j w then
      ∏ i, γ^(w i).val.cost*(shortInput T f (w i).val)^2 else 0) ≤
    ∑ w : Fin j → f.support, if ¬fitsCollisionCost ε d s j w then
      ∏ i, γ^(w i).val.cost*(f (w i).val)^2 else 0 := by
  let F (w : Fin j → DerivationTree) : ℝ :=
    if ¬ ((∑ i,if j-(s-1) ≤ i.val then (w i).cost else 0 : ℕ):ℝ) ≤ wordCostBudget ε d (max j (s+1))
      then ∏ i,γ^(w i).cost*(f (w i))^2 else 0
  have hnonneg (w) : 0 ≤ F w := by
    dsimp only [F]
    split_ifs
    · rfl
    · exact Finset.prod_nonneg fun i _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)
  calc
    _ = ∑ w : Fin j → (shortInput T f).support, F (fun i => (w i).val) := by
      apply Finset.sum_congr rfl
      intro w _
      change (if ¬fitsCollisionCost ε d s j w then _ else 0) =
        if ¬fitsCollisionCost ε d s j w then ∏ i,γ^(w i).val.cost*(f (w i).val)^2 else 0
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp only [shortInput,Finsupp.filter_apply,ite_eq_left (Finset.mem_filter.mp (w i).property).2]
    _ ≤ _ := by
      rw [short_word_sum T f F]
      apply Finset.sum_le_sum
      intro w _
      change (if _ then F (fun i => (w i).val) else 0) ≤ F (fun i => (w i).val)
      split_ifs
      · rfl
      · exact hnonneg _

/-- An arbitrary deterministic upper cutoff on individual tree costs preserves
the cumulative suffix localization error throughout the original horizon. -/
theorem calibrated_short_suffix_cost_sum {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (T : ℕ → ℕ) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let g := shortInput (T d) (retainedWith ε c (witness hε hu).size d)
      (∑ s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart g s v -
        suffixCostCollision ε g (s-2) v‖) ≤ 3/(d:ℝ)^2) := by
  let F := fun d => shortInput (T d) (retainedWith ε c (witness hε hu).size d)
  have hout := (outside_suffix_mass hε hu hs fam).mono fun d hm s j =>
    (short_suffix_mass_le (by unfold aspect; positivity) ε d s j (T d) _).trans (hm s j)
  have hlevels := suffix_cost_levels_of_mass F (ε:=ε) (m:=m) (by
    filter_upwards [calibrated_profile_inputs hε hu fam,eventually_calibrated_linear_zero hε hu fam,
      levels_le_dimension hε hu] with d ⟨hd,_,hm,hf,_,hM,_⟩ hc hJ
    let f := retainedWith ε c (witness hε hu).size d
    let γ := aspect d (m d)
    have hγ : 0 ≤ γ := by dsimp [γ,aspect]; positivity
    have hshort : orderedMass γ (shortInput (T d) f) ≤ 1 := by
      rw [orderedMass_shortInput]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun t _ _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg (f t)))) hM
    refine ⟨hd,hm,hJ,(fun t ht => hf t (Finset.mem_filter.mp ht).1),hshort,?_⟩
    change leadingVariance γ (shortInput (T d) f) ≤ 1
    unfold f retainedWith at hshort ⊢
    rw [shortInput_retained] at hshort ⊢
    rw [retained_leadingVariance_eq _ _ _ _ hc]
    exact hshort) hout
  apply hlevels.mono
  filter_upwards [calibrated_profile_inputs hε hu fam,levels_le_dimension hε hu] with d hF hJ v hv
  exact suffix_cost_sum_le_of_levels hF.1 hF.2.2.1 hJ _ v hv

/-- Below the exponent one fifty-seventh, the suffix-localized collision on
the tree-truncated input has cumulative norm at most one thirty-second. -/
theorem calibrated_short_suffix_escape {ε α : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hα : 0 ≤ α) (hpow : 57*α < 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let g := shortInput ⌊(d:ℝ)^α⌋₊ (retainedWith ε c (witness hε hu).size d)
      (∑ s ∈ Finset.Ico 2 (levels ε d), ‖suffixCostCollision ε g (s-2) v‖) ≤ 1/32) := by
  have hshort := calibrated_truncated_full_escape_at (by norm_num : (0:ℝ)<1/64) hε hu fam hα hpow
  have herr := calibrated_short_suffix_cost_sum hε hu hs fam (fun d => ⌊(d:ℝ)^α⌋₊)
  apply (hshort.and herr).mono
  filter_upwards [eventually_ge_atTop (16:ℕ)] with d hd v hv
  let g := shortInput ⌊(d:ℝ)^α⌋₊ (retainedWith ε c (witness hε hu).size d)
  have hfit : 3/(d:ℝ)^2 ≤ 1/64 := by
    have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hd' 2
    apply (div_le_iff₀ (by positivity : 0 < (d:ℝ)^2)).mpr
    linarith
  have hsum := Finset.sum_le_sum (s:=Finset.Ico 2 (levels ε d)) (fun s _ =>
    norm_le_norm_sub_add (suffixCostCollision ε g (s-2) v) (randomCollisionPart g s v))
  simp only [norm_sub_rev (suffixCostCollision ε g _ v),Finset.sum_add_distrib] at hsum
  exact hsum.trans ((add_le_add (hv.2.trans hfit) hv.1).trans (by norm_num))

end EllipsoidFitting.Roadmap.ProfileEscape
