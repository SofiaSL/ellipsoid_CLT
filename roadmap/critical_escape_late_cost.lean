import roadmap.critical_escape_marked_cover
import roadmap.critical_escape_remainder_levels
import roadmap.critical_remainder_word_mass

/-! # A common suffix cost cutoff for both random collision sectors

At location `s ≥ 2` both contraction partners precede the same suffix of
length `s-1`. Filtering only this suffix preserves fresh joins and the exact
finite-label contraction. Its linear cost cutoff works simultaneously through
the calibrated escape horizon. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  VerticalTailVariance ShortCollision HorizontalTasks

/-- Sum of costs in the final `k` positions of a supported word. -/
def suffixCost {f : DerivationTree →₀ ℝ} {j : ℕ} (k : ℕ) (w : Fin j → f.support) : ℕ :=
  ∑ i, if j-k ≤ i.val then (w i).val.cost else 0

private theorem suffixCost_cons {f : DerivationTree →₀ ℝ} {j k : ℕ} (hk : k ≤ j)
    (t : f.support) (w : Fin j → f.support) : suffixCost k (Fin.cons t w) = suffixCost k w := by
  rw [suffixCost,Fin.sum_univ_succ,suffixCost]
  simp only [Fin.val_zero,Fin.val_succ,Fin.cons_succ,Fin.cons_zero]
  rw [ite_eq_right (show ¬ j+1-k ≤ 0 by omega),zero_add]
  apply Finset.sum_congr rfl
  intro i _
  simp only [show j+1-k ≤ (i:ℕ)+1 ↔ j-k ≤ i by omega]

private theorem suffixCost_self {f : DerivationTree →₀ ℝ} {j : ℕ} (w : Fin j → f.support) :
    suffixCost j w = ∑i,(w i).val.cost := by simp [suffixCost]

private theorem suffixCost_le {f : DerivationTree →₀ ℝ} {j : ℕ} (k : ℕ) (w : Fin j → f.support) :
    suffixCost k w ≤ ∑i,(w i).val.cost :=
  Finset.sum_le_sum fun i _ => by split_ifs <;> omega

/-- Test the same suffix at every word length in a collision at location `s`.
The threshold uses its forward length, so it dominates each of the three
ordinary linear budgets. -/
def fitsCollisionCost {f : DerivationTree →₀ ℝ} (ε : ℝ) (d s j : ℕ) (w : Fin j → f.support) : Prop :=
  (suffixCost (s-1) w : ℝ) ≤ wordCostBudget ε d (max j (s+1))

private theorem budget_mono (ε : ℝ) (d : ℕ) : Monotone (wordCostBudget ε d) := by
  intro i j h
  unfold wordCostBudget
  gcongr

private theorem suffix_omitted_le {f : DerivationTree →₀ ℝ} (ε : ℝ) (d s j : ℕ)
    (W : (Fin j → f.support) → ℝ) (hW : ∀w, 0 ≤ W w) :
    (∑w, if ¬fitsCollisionCost ε d s j w then W w else 0) ≤
    ∑w, if wordCostBudget ε d j < ∑i, ((w i).val.cost:ℝ) then W w else 0 := by
  apply Finset.sum_le_sum
  intro w _
  split_ifs with h h' h'
  · exact hW _
  · rfl
  · rfl
  · exfalso
    apply h
    apply (Nat.cast_le.mpr (suffixCost_le (s-1) w)).trans
    rw [Nat.cast_sum]
    exact (le_of_not_gt h').trans (budget_mono ε d (le_max_left ..))

private theorem outside_suffix_mass_of_degree {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hκ : 1/16 ≤ exponent ε)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ s j : ℕ,
      let f := retainedWith ε c (witness hε hu).size d
      (∑ w : Fin j → f.support, if ¬fitsCollisionCost ε d s j w then
        ∏ i, (aspect d (m d))^(w i).val.cost*(f (w i).val)^2 else 0) ≤ 1/(d:ℝ)^20 := by
  have hword := word_mass_of_degree_and_moments hε hu hκ ((calibrated_profile_inputs hε hu fam).mono
    (fun _ h => h.2.2.2.2.2))
  filter_upwards [hword,eventually_ge_atTop (1:ℕ)] with d hm hd s j
  dsimp only
  let f := retainedWith ε c (witness hε hu).size d
  let W (w : Fin j → f.support) := ∏ i,(aspect d (m d))^(w i).val.cost*(f (w i).val)^2
  have hW (w) : 0 ≤ W w := Finset.prod_nonneg (fun i _ => mul_nonneg
    (pow_nonneg (by unfold aspect; positivity) _) (sq_nonneg _))
  apply (suffix_omitted_le ε d s j W hW).trans ((hm j).trans ?_)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.rpow_neg (zero_le_one.trans hd1),show (d:ℝ)^(80:ℝ)=(d:ℝ)^80 by exact Real.rpow_natCast ..,one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hd1 (by decide : 20 ≤ 80))

private theorem outside_suffix_mass {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ s j : ℕ,
      let f := retainedWith ε c (witness hε hu).size d
      (∑ w : Fin j → f.support, if ¬fitsCollisionCost ε d s j w then
        ∏ i, (aspect d (m d))^(w i).val.cost*(f (w i).val)^2 else 0) ≤ 1/(d:ℝ)^20 :=
  outside_suffix_mass_of_degree hε hu (by unfold exponent; linarith) fam

open private finite_filter_failure from roadmap.critical_escape_remainder_levels

/-- An omitted squared word mass of at most `d⁻²⁰` controls all suffix-filtered
levels simultaneously for any proper input of bounded ordered mass and variance. -/
theorem suffix_cost_levels_of_mass {ε : ℝ} {m : ℕ → ℕ} (F : ℕ → DerivationTree →₀ ℝ)
    (hbase : ∀ᶠ d : ℕ in atTop, let γ := aspect d (m d); let f := F d
      0 < d ∧ d ≤ m d ∧ (levels ε d:ℝ) ≤ d ∧ (∀ t∈f.support,Cactus.Proper t) ∧
      orderedMass γ f ≤ 1 ∧ leadingVariance γ f ≤ 1)
    (hout : ∀ᶠ d : ℕ in atTop, ∀ s j : ℕ, let f := F d
      (∑ w : Fin j → f.support, if ¬fitsCollisionCost ε d s j w then
        ∏ i, (aspect d (m d))^(w i).val.cost*(f (w i).val)^2 else 0) ≤ 1/(d:ℝ)^20) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := F d
      ∀ s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart f s v -
        wordFilteredCollision f (aspect d (m d)) (fitsCollisionCost ε d s) s v‖ ≤ 3/(d:ℝ)^3) := by
  have hz : Tendsto (fun d : ℕ => ENNReal.ofReal (6*((d:ℝ)⁻¹)^2)) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).pow 2).const_mul 6
    simpa using ENNReal.tendsto_ofReal h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz (.of_forall fun _ => zero_le)
  filter_upwards [hbase,hout] with d ⟨hd,hm,hJ,hf,hM,hv⟩ hmass
  let f := F d
  let γ := aspect d (m d)
  let I := Finset.Ico 2 (levels ε d)
  let B (s : ℕ) := {v : Fin (m d) → Fin d → ℝ | ¬ ∀ l ∈ I, ‖randomCollisionPart f l v -
      wordFilteredCollision f γ (fitsCollisionCost ε d s) l v‖ ≤ 3/(d:ℝ)^3}
  have hB (s : ℕ) : gaussianSample d (m d) (B s) ≤ ENNReal.ofReal (6/(d:ℝ)^3) :=
    finite_filter_failure hd hm (by exact_mod_cast hJ) (by dsimp [γ,aspect]; positivity) (by dsimp [γ,aspect]; ring)
      f hf hM hv _ (fun j _ _ => hmass s j)
  have hsub : {v : Fin (m d) → Fin d → ℝ | ¬ ∀ s ∈ I, ‖randomCollisionPart f s v -
      wordFilteredCollision f γ (fitsCollisionCost ε d s) s v‖ ≤ 3/(d:ℝ)^3} ⊆ ⋃ s ∈ I, B s := by
    intro v hv
    obtain ⟨s,hi⟩ := not_forall.mp hv
    by_cases hmem : s ∈ I
    · exact Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨hmem,fun hfull => hi (fun _ => hfull s hmem)⟩⟩
    · exact False.elim (hi (fun h' => (hmem h').elim))
  apply (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun s _ => hB s).trans ?_))
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  have hcard : (I.card:ℝ) ≤ d := (by exact_mod_cast (show I.card ≤ levels ε d by simp [I]) : (I.card:ℝ) ≤ levels ε d).trans hJ
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by field_simp)

private theorem eventually_calibrated_linear_zero {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) : ∀ᶠ d : ℕ in atTop,c d 1=0 := by
    rcases fam with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (witness hε hu).eventually_primal_coefficients.mono fun _ h => h.1
    · exact (witness hε hu).eventually_dual_coefficients.mono fun _ h => h.1

/-- The true random collision is approximated at all locations by three
words cut on the same suffix. The operator error is at most `3/d³` per level. -/
theorem calibrated_suffix_cost_levels_of_degree {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hκ : 1/16 ≤ exponent ε)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      ∀ s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart f s v -
        wordFilteredCollision f (aspect d (m d)) (fitsCollisionCost ε d s) s v‖ ≤ 3/(d:ℝ)^3) := by
  apply suffix_cost_levels_of_mass _ _ (outside_suffix_mass_of_degree hε hu hκ fam)
  filter_upwards [calibrated_profile_inputs hε hu fam,eventually_calibrated_linear_zero hε hu fam,
    levels_le_dimension hε hu] with d ⟨hd,_,hm,hf,_,hM,_⟩ hc hJ
  refine ⟨hd,hm,hJ,hf,hM,?_⟩
  unfold retainedWith
  rw [retained_leadingVariance_eq _ _ _ _ hc]
  exact hM

/-- Per-location suffix approximation on the internal endpoint schedules. -/
theorem calibrated_suffix_cost_levels {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      ∀ s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart f s v -
        wordFilteredCollision f (aspect d (m d)) (fitsCollisionCost ε d s) s v‖ ≤ 3/(d:ℝ)^3) :=
  calibrated_suffix_cost_levels_of_degree hε hu (by unfold exponent; linarith) fam

private abbrev shapeOf {f : DerivationTree →₀ ℝ} {j : ℕ} (w : Fin j → f.support) :=
  FramedShape.chain (List.ofFn (fun i => Cactus.encode (w i).val))

private theorem sum_cons_words {ι A : Type*} [Fintype ι] [AddCommMonoid A] {j : ℕ}
    (F : (Fin (j+1) → ι) → A) : ∑ w,F w = ∑ t,∑ w,F (Fin.cons t w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => ι))]
  simp only [Fintype.sum_prod_type,Fin.consEquiv_apply]

private theorem fits_cons {f : DerivationTree →₀ ℝ} (ε : ℝ) (d s j : ℕ)
    (hj : s-1 ≤ j) (hu : j ≤ s) (t : f.support) (w : Fin j → f.support) :
    fitsCollisionCost ε d s (j+1) (Fin.cons t w) ↔ fitsCollisionCost ε d s j w := by
  simp only [fitsCollisionCost,suffixCost_cons hj,max_eq_right (by omega : j+1 ≤ s+1),
    max_eq_right (by omega : j ≤ s+1)]

private theorem head_word {d m : ℕ} (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    weightedHorizontalWord f (fun _ => 1) 1 v =
      ∑ t : f.support,f t.val • (Cactus.encode t.val).toShape.matrix v := by
  rw [weightedHorizontalWord_eq_sum]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) f.support)
  intro w
  simp [List.ofFn_succ,FramedShape.chain,Equiv.funUnique,Equiv.piUnique]

private theorem selected_forward {d m s : ℕ} (hs : 0 < s) (f : DerivationTree →₀ ℝ)
    (ε : ℝ) (v : Fin m → Fin d → ℝ) :
    selectedWeighted f (fitsCollisionCost ε d s (s+1)) (fun _ => 1) v =
      ∑ t : f.support,∑ w : Fin s → f.support,
        (if fitsCollisionCost ε d s s w then f t.val * ∏ i,f (w i).val else 0) •
          ((Cactus.encode t.val).join (shapeOf w)).toShape.matrix v := by
  rw [selectedWeighted,sum_cons_words]
  simp only [fits_cons ε d s s (Nat.sub_le ..) le_rfl,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    mul_one,chain_cons_supported hs,shapeOf]

private theorem selected_product_sub_forward {d m s : ℕ} (hs : 0 < s) (f : DerivationTree →₀ ℝ)
    (ε : ℝ) (v : Fin m → Fin d → ℝ) :
    weightedHorizontalWord f (fun _ => 1) 1 v *
      selectedWeighted f (fitsCollisionCost ε d s s) (fun _ => 1) v -
      selectedWeighted f (fitsCollisionCost ε d s (s+1)) (fun _ => 1) v =
      ∑ t : f.support,∑ w : Fin s → f.support,
        (if fitsCollisionCost ε d s s w then f t.val * ∏ i,f (w i).val else 0) •
          collisionMatrix (Cactus.encode t.val) (shapeOf w) v := by
  apply sub_eq_iff_eq_add'.mpr
  rw [head_word,selected_forward hs,selectedWeighted]
  simp_rw [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [matrix_product_eq_join_add_collision]
  by_cases h : fitsCollisionCost ε d s s w <;> simp [h,smul_add,shapeOf]

/-- Literal nonfresh and centered-backtrack terms with both original head
trees unrestricted. The event is determined by their common suffix alone. -/
noncomputable def suffixCostCollision {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (n : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ t : f.support, ∑ u : f.support, ∑ w : Fin (n+1) → f.support,
    (if fitsCollisionCost ε d (n+2) (n+1) w then f t.val*f u.val*∏i,f (w i).val else 0) •
      (nonbacktrackFirstCollisionMatrix (Cactus.encode t.val) (Cactus.encode u.val) (shapeOf w) v +
        centeredBacktrackFirstMatrix (Cactus.encode t.val) (Cactus.encode u.val) (shapeOf w) v)

private theorem filtered_norm_tail {d m n : ℕ} {γ : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    selectedWeighted f (fitsCollisionCost ε d (n+2) (n+1)) (fun z => normTailCoefficient γ f z d m) v =
      ∑ t : f.support,∑ u : f.support,∑ w : Fin (n+1) → f.support,
        (if fitsCollisionCost ε d (n+2) (n+1) w then f t.val*f u.val*∏i,f (w i).val else 0) •
          normBacktrackFirstMatrix (Cactus.encode t.val) (Cactus.encode u.val) (shapeOf w) v := by
  rw [selectedWeighted]
  let A (t u : f.support) (w : Fin (n+1) → f.support) :=
    (if fitsCollisionCost ε d (n+2) (n+1) w then f t.val*f u.val*∏i,f (w i).val else 0) •
      normBacktrackFirstMatrix (Cactus.encode t.val) (Cactus.encode u.val) (shapeOf w) v
  have horder : ∑t,∑u,∑w,A t u w = ∑w,∑t,∑u,A t u w := by
    calc ∑t,∑u,∑w,A t u w = ∑t,∑w,∑u,A t u w := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
         _ = _ := Finset.sum_comm
  rw [show (∑t,∑u,∑w,_) = ∑w,∑t,∑u,A t u w from horder]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : fitsCollisionCost ε d (n+2) (n+1) w
  · simp only [h,ite_true,A,normBacktrackFirstMatrix_encode _ _ _ hd hm hcal,smul_smul,
      ←Finset.sum_smul,normTailCoefficient_supported,Finset.mul_sum,shapeOf]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro u _
    ring
  · simp [A,h]

/-- The three filtered chains are exactly the restricted native random
sectors. In particular the finite-label covariance subtraction is preserved
for every suffix that passes the cutoff. -/
theorem filtered_eq_suffixCostCollision {d m n : ℕ} {γ : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    wordFilteredCollision f γ (fitsCollisionCost ε d (n+2)) (n+2) v = suffixCostCollision ε f n v := by
  rw [wordFilteredCollision,selected_product_sub_forward (by omega : 0< n+2),
    show n+2-1=n+1 by omega,filtered_norm_tail hd hm hcal,suffixCostCollision]
  apply sub_eq_iff_eq_add.mpr
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_cons_words,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  simp only [fits_cons ε d (n+2) (n+1) (by omega) (by omega),Fin.prod_univ_succ,Fin.cons_zero,
    Fin.cons_succ,shapeOf,chain_cons_supported (by omega : 0< n+1)]
  rw [collisionMatrix_eq_compensated_first _ _ _ (by rw [Cactus.encode_squares]; exact t.val.cost_pos)]
  by_cases h : fitsCollisionCost ε d (n+2) (n+1) w <;> simp [h,smul_add,mul_assoc]

/-- Convert the per-level word-filter estimate to the cumulative error for
the physical suffix operator by its exact native collision identity. -/
theorem suffix_cost_sum_le_of_levels {ε : ℝ} {d m J : ℕ} (hd : 0 < d) (hm : d ≤ m)
    (hJ : (J:ℝ) ≤ d) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ)
    (hv : ∀ s ∈ Finset.Ico 2 J, ‖randomCollisionPart f s v -
      wordFilteredCollision f (aspect d m) (fitsCollisionCost ε d s) s v‖ ≤ 3/(d:ℝ)^3) :
    (∑ s ∈ Finset.Ico 2 J, ‖randomCollisionPart f s v - suffixCostCollision ε f (s-2) v‖) ≤ 3/(d:ℝ)^2 := by
  have he (s : ℕ) (hl : s ∈ Finset.Ico 2 J) :
      wordFilteredCollision f (aspect d m) (fitsCollisionCost ε d s) s v =
        suffixCostCollision ε f (s-2) v := by
    have hh := (Finset.mem_Ico.mp hl).1
    obtain ⟨n,rfl⟩ : ∃n,s=n+2 := ⟨s-2,by omega⟩
    exact filtered_eq_suffixCostCollision hd (hd.trans_le hm) (by unfold aspect; ring) ε f v
  have hsum' := Finset.sum_le_sum (s:=Finset.Ico 2 J) (fun s hl => (he s hl) ▸ hv s hl)
  rw [Finset.sum_const,nsmul_eq_mul] at hsum'
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hcard : ((Finset.Ico 2 J).card:ℝ) ≤ d :=
    (by exact_mod_cast (show (Finset.Ico 2 J).card ≤ J by simp) :
      ((Finset.Ico 2 J).card:ℝ) ≤ J).trans hJ
  exact hsum'.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by field_simp))

/-- The sum of the discarded native operators is at most `3/d²` through the
full escape horizon, on a single event of probability tending to one. -/
theorem calibrated_suffix_cost_sum_of_degree {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hκ : 1/16 ≤ exponent ε)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      (∑ s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart f s v -
        suffixCostCollision ε f (s-2) v‖) ≤ 3/(d:ℝ)^2) := by
  apply (calibrated_suffix_cost_levels_of_degree hε hu hκ fam).mono
  filter_upwards [calibrated_profile_inputs hε hu fam,levels_le_dimension hε hu] with d hF hJ v hv
  exact suffix_cost_sum_le_of_levels hF.1 hF.2.2.1 hJ _ v hv

/-- Cumulative suffix error on the internal endpoint schedules. -/
theorem calibrated_suffix_cost_sum {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      (∑ s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart f s v -
        suffixCostCollision ε f (s-2) v‖) ≤ 3/(d:ℝ)^2) :=
  calibrated_suffix_cost_sum_of_degree hε hu (by unfold exponent; linarith) fam

/-- Uniform cap for the number of circle or square labels in any retained
copy. Two unrestricted trees each cost at most the physical input cutoff. -/
noncomputable def suffixVolumeCap (ε : ℝ) (d S : ℕ) : ℕ :=
  ⌈2*(2*(S:ℝ)+wordCostBudget ε d (levels ε d))+1⌉₊

theorem retained_suffix_volume {f : DerivationTree →₀ ℝ} {ε : ℝ} {n d S : ℕ}
    (hcut : ∀t∈f.support,t.cost ≤ S) (hn : n+2 < levels ε d)
    (t u : f.support) (w : Fin (n+1) → f.support)
    (hw : fitsCollisionCost ε d (n+2) (n+1) w) :
    2*(t.val.cost + u.val.cost + ∑i,(w i).val.cost)+1 ≤ suffixVolumeCap ε d S := by
  have h : ((∑i,(w i).val.cost:ℕ):ℝ) ≤ wordCostBudget ε d (n+3) := by
    simpa only [fitsCollisionCost,show n+2-1=n+1 by omega,suffixCost_self,
      max_eq_right (show n+1≤ n+2+1 by omega)] using hw
  have hc := h.trans (budget_mono ε d (by omega : n+3 ≤ levels ε d))
  have he := Nat.le_ceil (2*(2*(S:ℝ)+wordCostBudget ε d (levels ε d))+1)
  have ht' := Nat.cast_le (α:=ℝ).mpr (hcut t.val t.property)
  have hu' := Nat.cast_le (α:=ℝ).mpr (hcut u.val u.property)
  apply Nat.cast_le (α:=ℝ).mp
  push_cast
  dsimp only [suffixVolumeCap]
  push_cast at hc
  linarith only [he,ht',hu',hc]

private theorem volume_le_length (ε : ℝ) (d S : ℕ) :
    (suffixVolumeCap ε d S : ℝ) ≤ (1200000010+7680*(witnessCutoff+1)) *
      ((max S (levels ε d+1):ℕ):ℝ) := by
  let H : ℝ := ((max S (levels ε d+1):ℕ):ℝ)
  have hs : (S:ℝ) ≤ H  := by dsimp [H]; exact_mod_cast le_max_left S (levels ε d+1)
  have hl : (levels ε d:ℝ)+1 ≤ H  := by dsimp [H]; exact_mod_cast le_max_right S (levels ε d+1)
  have hK : (degree ε d:ℝ) ≤ levels ε d := by
    have h := polynomialEscapeLength_ge (degree ε) d
    change 12*degree ε d+2 ≤ levels ε d at h
    exact_mod_cast (show degree ε d ≤ levels ε d by omega)
  have hK' := mul_le_mul_of_nonneg_left (hK.trans (by linarith : (levels ε d:ℝ) ≤ H))
    (show 0 ≤ (7680:ℝ)*(witnessCutoff+1) by positivity [witnessCutoff_pos])
  have hL := (Nat.ceil_lt_add_one (a:=2*(2*(S:ℝ)+wordCostBudget ε d (levels ε d))+1)
    (by unfold wordCostBudget; positivity [witnessCutoff_pos])).le
  change (suffixVolumeCap ε d S:ℝ) ≤ _ * H
  apply hL.trans
  unfold wordCostBudget
  change 2*(2*(S:ℝ)+(2*300000000*(levels ε d:ℝ)+3840*(witnessCutoff+1)*(degree ε d:ℝ)))+1+1 ≤ _
  linarith only [hs,hl,hK',Nat.cast_nonneg (α:=ℝ) (levels ε d)]

/-- Every fixed multiple of the eighth power of the localized physical
volume fits in the dimension on all schedules with degree exponent below
`1/8`, including the quarter schedule. -/
theorem calibrated_suffix_volume_cap {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : 8*exponent ε < 1) (D : ℝ) :
    ∀ᶠ d : ℕ in atTop, D*(suffixVolumeCap ε d ((witness hε hu).size d):ℝ)^8 ≤ d := by
  obtain ⟨α,hα,hα'⟩ := exists_between (show exponent ε < 1/8 by linarith only [hκ])
  let B : ℝ := 1200000010+7680*(witnessCutoff+1)
  have hB : 0 ≤ B := by dsimp only [B]; positivity [witnessCutoff_pos]
  have hgap : 0 < 1-α*(8:ℕ) := by norm_num at *; linarith only [hα']
  have hbig := ((tendsto_rpow_atTop hgap).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    ((max 0 D)*B^8)
  filter_upwards [calibrated_escape_schedule_bounds hε hu hα,hbig,eventually_ge_atTop (1:ℕ)] with d hcap hbig hd
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  let N := suffixVolumeCap ε d ((witness hε hu).size d)
  have hN : (N:ℝ) ≤ B*(d:ℝ)^α :=
    (volume_le_length ε d _).trans (mul_le_mul_of_nonneg_left hcap.1 hB)
  calc
    D*(N:ℝ)^8 ≤ max 0 D*(B*(d:ℝ)^α)^8 := mul_le_mul (le_max_right ..) (pow_le_pow_left₀ (Nat.cast_nonneg _) hN _) (by positivity) (le_max_left ..)
    _ = ((max 0 D)*B^8)*(d:ℝ)^(α*(8:ℕ)) := by rw [mul_pow,Real.rpow_mul_natCast hd0.le]; ring
    _ ≤ (d:ℝ)^(1-α*(8:ℕ))*(d:ℝ)^(α*(8:ℕ)) := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = d := by rw [←Real.rpow_add hd0,sub_add_cancel,Real.rpow_one]

open HorizontalPins OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical
  HorizontalChainMoments BipartiteShape
open private sectorGroup sectorGroup_table word_deficit_le_native from roadmap.critical_escape_marked_cover
open private counts_of_range from graph.polynomial.horizontal.native_moment
open private univ_eq from graph.polynomial.horizontal.profile_asymptotics

/-- The actual source and tail each fit the physical volume cap. -/
def groupVolumeMask {f : DerivationTree →₀ ℝ} {n : ℕ} (N : ℕ) : GroupMask f n :=
  fun _ w => 2*(∑i,(w i).val.cost)+1 ≤ N

/-- Every oriented copy in the trace word has bounded source and tail volume. -/
def everyGroupVolume {n : ℕ} (N : ℕ) (flip : Fin 4 → Bool)
    (w : Fin (4*(n+2)) → DerivationTree) : Prop :=
  ∀ i, 2*(unflattenOriented flip w i 0).cost+1 ≤ N ∧
    2*(∑j : Fin (n+1),(unflattenOriented flip w i j.succ).cost)+1 ≤ N

private theorem sectorVolume_iff {d m n N : ℕ} {f : DerivationTree →₀ ℝ} {C flip : Fin 4 → Bool}
    (l : HorizontalLabeledSector (n:=n) f C flip d m) :
    everyGroupVolume N flip (fun a => (l.1 a).val) ↔ sectorAcceptsMask (groupVolumeMask N) l := by
  have src (i : Fin 4) : groupVolumeMask (n:=n) N (i,true) (sectorGroup l (i,true)).1 ↔
      2*(unflattenOriented flip (fun a => (l.1 a).val) i 0).cost+1 ≤ N := by
    change 2*(∑ _j : Fin 1,(unflattenOriented flip l.1 i 0).val.cost)+1 ≤ N ↔ _
    simp
    rfl
  constructor
  · intro h
    rintro ⟨i,b⟩
    cases b
    · exact (h i).2
    · exact (src i).mpr (h i).1
  · intro h i
    exact ⟨(src i).mp (h (i,true)),h (i,false)⟩

private theorem pin_counts_of_volume {j a b d m N : ℕ} {f : DerivationTree →₀ ℝ} (hj : 0< j)
    (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) (w : HorizontalLabeledWord f j d m)
    (hcap : 2*(∑i,(w.1 i).val.cost)+1 ≤ N) (h : UsesPins P Q (labeledWordTable hj w)) : a ≤ N ∧ b ≤ N := by
  let τ := wordShape w.1
  have ht := TerminalChain.word_fourier_geometry hj w.1
  have hr : a ≤ τ.squares := counts_of_range P w.2.1 (by
    intro i
    obtain ⟨k,hk⟩ := h.1 i
    by_contra hn
    exact hk (τ.placedIndex_eq_zero_of_not_mem_squareRange ht.1 w.2.1 w.2.2 hn k))
  have hc : b ≤ τ.circles := counts_of_range Q w.2.2 (by
    intro i
    obtain ⟨k,hk⟩ := h.2 i
    by_contra hn
    exact hk (τ.placedIndex_eq_zero_of_not_mem_circleRange ht.1 w.2.1 w.2.2 k hn))
  exact ⟨hr.trans (ht.2.2.2.1.trans_le (by omega)),hc.trans (ht.2.2.2.2.trans_le hcap)⟩

private theorem shrink_profile_volume {d m n z T N : ℕ} {f : DerivationTree →₀ ℝ} {C flip : Fin 4 → Bool}
    (l : HorizontalLabeledSector (n:=n) f C flip d m) (Q : SortedSharedProfile z m d)
    (hP : ProfileFits T Q.toProfile (recoveredSectorTables l)) (hV : sectorAcceptsMask (groupVolumeMask N) l) :
    ProfileFits N Q.toProfile (recoveredSectorTables l) := by
  obtain ⟨hv,X,hX⟩ := hP
  refine ⟨?_,X,hX⟩
  have small (u) := pin_counts_of_volume (groupLength_pos n u) _ _ (sectorGroup l u) (hV u)
    ((sectorGroup_table l u).symm ▸ (hX u).1)
  exact ⟨fun u => (small u).1,fun u => (small u).2,hv.surplus,hv.incidences,hv.pins⟩

/-- In a volume-filtered stratum the physical pins admit a shared sorted
profile at the actual volume, regardless of the worst possible word length
times the largest allowed tree. -/
theorem volume_sector_le_sorted {d m n z N S : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (hs : ∀t∈f.support,t.cost ≤ S) (C : Fin 4 → Bool) :
    (∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if everyGroupVolume N (alternatingFlip 2) (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l
      then sectorWeight l else 0) ≤
      ∑ Q : SortedSharedProfile z m d,sortedMaskedProfileMass N f n (groupVolumeMask N) Q := by
  let L := HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m
  let Good := fun l : L => everyGroupVolume N (alternatingFlip 2) (fun a => (l.1 a).val) ∧
    nativeSectorDeficit l=z ∧ NativeSectorLive l
  let Cover := fun (Q : SortedSharedProfile z m d) (l : L) =>
    (TriplePins Q.2.2.1 ∧ ProfileFits N Q.toProfile (recoveredSectorTables l)) ∧ sectorAcceptsMask (groupVolumeMask N) l
  apply le_trans (le_of_eq ?_) ((sum_le_cover Good Cover sectorWeight sectorWeight_nonneg ?_).trans ?_)
  · apply Finset.sum_congr (univ_eq _ _)
    intro l _
    split_ifs <;> rfl
  · intro l hl
    obtain ⟨W,hw⟩ := hl.2.2.witness
    have hdef := collisionFourthTerm_deficit hd C ⟨l.1,l.2.val.pattern,W⟩ hw
    change 2 ≤ dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern at hdef
    have hz : dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern=z := by
      have h := hl.2.1
      change (dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern).toNat=z at h
      omega
    obtain ⟨Q,ht,hQ⟩ := native_sector_sorted_shared_cover_triple l W z hz hs le_rfl
    have hV := (sectorVolume_iff l).mp hl.1
    exact ⟨Q,⟨ht,shrink_profile_volume l Q hQ hV⟩,hV⟩
  · apply Finset.sum_le_sum
    intro Q _
    let M := Q.2.2.1
    let good := fun F => TriplePins M ∧ ProfileFits N Q.toProfile F
    refine le_trans (le_of_eq ?_) ((masked_sector_mass_by_tables (n:=n) f C (alternatingFlip 2) (groupVolumeMask N) good).trans ?_)
    · apply Finset.sum_congr (univ_eq _ _)
      intro l _
      dsimp only [Cover,good,M]
      split_ifs <;> rfl
    · by_cases hp : Valid M N z ∧ TriplePins M
      · unfold sortedMaskedProfileMass
        rw [ite_eq_left hp]
        unfold profileMass
        apply le_of_eq
        apply Finset.sum_congr (univ_eq _ _)
        intro F _
        dsimp only [good,ProfileFits,SortedSharedProfile.toProfile]
        simp only [hp.2,show Valid Q.2.2.1 N z from hp.1,true_and]
        split <;> rfl
      · have no F : ¬good F := fun h => hp ⟨h.2.1,h.1⟩
        simp only [no,ite_false,Finset.sum_const_zero,sortedMaskedProfileMass]
        rw [ite_eq_right hp]

/-- The original absolute Wick sum at fixed deficit is bounded by the
masked sorted profiles at the same physical volume. -/
theorem volume_wick_stratum_le_sorted {d m n z N S : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (hs : ∀t∈f.support,t.cost ≤ S) (C : Fin 4 → Bool) :
    (∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if everyGroupVolume N (alternatingFlip 2) X.trees ∧ (dimensionDeficit X.trees X.pattern).toNat=z
      then |collisionFourthTerm d m C X| else 0) ≤
      16^(12*z+36)*(∑ Q : SortedSharedProfile z m d,sortedMaskedProfileMass N f n (groupVolumeMask N) Q) := by
  let P := fun (w : Fin (4*(n+2)) → f.support) (z' : ℕ) =>
    everyGroupVolume N (alternatingFlip 2) (fun a => (w a).val) ∧ z'=z
  have hw := word_deficit_le_native (d:=d) (m:=m) hd C P
  apply le_trans (le_of_eq ?_) (hw.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (volume_sector_le_sorted (m:=m) (n:=n) (z:=z) hd f hs C) (by positivity : 0 ≤ (16:ℝ)^(12*z+36)))))
  · apply Finset.sum_congr (univ_eq _ _)
    intro X _
    split_ifs <;> rfl
  · rw [Finset.mul_sum]
    apply Finset.sum_congr (univ_eq _ _)
    intro l _
    dsimp only [P]
    by_cases h : everyGroupVolume N (alternatingFlip 2) (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l
    · simp only [h.1,h.2.1,h.2.2,nativeSectorMass,sectorWeight,and_self,ite_true]
    · have h' : ¬((everyGroupVolume N (alternatingFlip 2) (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z) ∧ NativeSectorLive l) := by
        simpa only [and_assoc] using h
      simp only [ite_eq_right h,ite_eq_right h',mul_zero]

/-- The common-suffix volume has the same polynomial exponent as the degree,
with any strictly positive slack absorbing the escape logarithm. -/
theorem calibrated_suffix_volume_le_rpow {ε a : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (ha : exponent ε < a) :
    ∀ᶠ d : ℕ in atTop,(suffixVolumeCap ε d ((witness hε hu).size d):ℝ) ≤ (d:ℝ)^a := by
  obtain ⟨α,hα,hα'⟩ := exists_between ha
  let B : ℝ := 1200000010+7680*(witnessCutoff+1)
  have hB : 0 ≤ B := by dsimp only [B]; positivity [witnessCutoff_pos]
  have hbig := ((tendsto_rpow_atTop (sub_pos.mpr hα')).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop B
  filter_upwards [calibrated_escape_schedule_bounds hε hu hα,hbig,eventually_gt_atTop (0:ℕ)] with d hcap hbig hd
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  apply (volume_le_length ε d _).trans
  calc
    B * _ ≤ B*(d:ℝ)^α := mul_le_mul_of_nonneg_left hcap.1 hB
    _ ≤ (d:ℝ)^(a-α)*(d:ℝ)^α := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = _ := by rw [←Real.rpow_add hd0,sub_add_cancel]

/-- On a single copy at location `n+2`, test the suffix following both
contracting trees, in the original tree indexing. -/
def copySuffixFits {n : ℕ} (ε : ℝ) (d : ℕ) (w : Fin ((n+1)+2) → DerivationTree) : Prop :=
  (∑j : Fin (n+1), ((w j.succ.succ).cost:ℝ)) ≤ wordCostBudget ε d (n+3)

/-- All four copies pass the original suffix cutoff in their own orientations. -/
def everySuffixFits {c n : ℕ} (ε : ℝ) (d : ℕ) (flip : Fin c → Bool)
    (w : Fin (c*((n+1)+2)) → DerivationTree) : Prop :=
  ∀ i, copySuffixFits ε d (unflattenOriented flip w i)

theorem everySuffixFits_volume {f : DerivationTree →₀ ℝ} {n d S : ℕ} {ε : ℝ}
    (hcut : ∀t∈f.support,t.cost ≤ S) (hn : n+2 < levels ε d) (flip : Fin 4 → Bool)
    (w : Fin (4*((n+1)+2)) → f.support) (h : everySuffixFits ε d flip (fun a => (w a).val)) :
    everyGroupVolume (suffixVolumeCap ε d S) flip (fun a => (w a).val) := by
  intro i
  let u := unflattenOriented flip w i
  let tail := fun j : Fin (n+1) => u j.succ.succ
  have htail : fitsCollisionCost ε d (n+2) (n+1) tail := by
    simp only [fitsCollisionCost,show n+2-1=n+1 by omega,suffixCost_self,Nat.cast_sum,
      max_eq_right (show n+1≤ n+2+1 by omega)]
    exact h i
  have hc := retained_suffix_volume hcut hn (u 0) (u (0:Fin (n+2)).succ) tail htail
  change 2*(u 0).val.cost+1 ≤ _ ∧ 2*(∑j : Fin (n+2),(u j.succ).val.cost)+1 ≤ _
  rw [Fin.sum_univ_succ]
  dsimp only [tail] at hc
  constructor <;> omega

open private treeSector from roadmap.critical_escape_marked_words

private noncomputable def keptAmplitude {n : ℕ} (P : (Fin (n+2) → DerivationTree) → Prop)
    (f : DerivationTree →₀ ℝ) (w : Fin (n+2) → f.support) : ℝ :=
  if P (fun i => (w i).val) then ∏i,f (w i).val else 0

private noncomputable def keptSector {n d m : ℕ} (P : (Fin (n+2) → DerivationTree) → Prop)
    (f : DerivationTree →₀ ℝ) (b : Bool) (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑w : Fin (n+2) → f.support, keptAmplitude P f w • treeSector (fun i => (w i).val) b v

private theorem keptSector_poly {n d m : ℕ} (P : (Fin (n+2) → DerivationTree) → Prop)
    (f : DerivationTree →₀ ℝ) (b : Bool) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => keptSector P f b v i j) := by
  simp only [keptSector,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ (fun w _ => (encoded_headCollisionSectorMatrix_isPolyFn _ _ _ _ _).smul _)

private theorem suffix_eq_sum_kept {n d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    suffixCostCollision ε f n v = ∑b : Bool,keptSector (copySuffixFits (n:=n) ε d) f b v := by
  rw [suffixCostCollision,Fintype.sum_bool]
  simp only [keptSector,←Finset.sum_add_distrib]
  rw [sum_cons_words]
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_cons_words]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro tail _
  have he : (fun a => Cactus.encode ((Fin.cons u tail : Fin (n+2) → f.support) a).val) =
      Fin.cons (Cactus.encode u.val) (fun a => Cactus.encode (tail a).val) := by
    funext a; exact Fin.cases rfl (fun _ => rfl) a
  simp only [treeSector,keptAmplitude,copySuffixFits,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    fitsCollisionCost,show n+2-1=n+1 by omega,suffixCost_self,Nat.cast_sum,
    max_eq_right (show n+1≤ n+2+1 by omega),he,headCollisionSectorMatrix_first,Bool.false_eq_true,
    ite_true,ite_false,mul_assoc,smul_add,shapeOf]
  abel

theorem suffixCostCollision_isPolyFn {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (n : ℕ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => suffixCostCollision ε f n v i j) := by
  simp only [suffix_eq_sum_kept,Matrix.sum_apply]
  exact IsPolyFn.sum _ (fun _ _ => keptSector_poly ..)

private def everyKept {c n : ℕ} (P : (Fin (n+2) → DerivationTree) → Prop) (flip : Fin c → Bool)
    (w : Fin (c*(n+2)) → DerivationTree) : Prop := ∀i,P (unflattenOriented flip w i)

private theorem trace_kept_words {c n d m : ℕ} (P : (Fin (n+2) → DerivationTree) → Prop) (f : DerivationTree →₀ ℝ)
    (C flip : Fin c → Bool) :
    (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i : Fin c => orientedMatrix
      (keptSector P f (C i) v)
        (flip i))).prod.trace ∂gaussianSample d m) =
    ∑ w : Fin (c*(n+2)) → f.support,
      if everyKept P flip (fun i => (w i).val) then (∏ i,f (w i).val) *
        (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i : Fin c => orientedMatrix
          (headCollisionSectorMatrix (Cactus.encode (recoveredSource (fun a => (w a).val) flip i))
            (fun a => Cactus.encode (recoveredTail (fun a => (w a).val) flip i a)) (C i) v)
            (flip i))).prod.trace ∂gaussianSample d m) else 0 := by
  let A := fun (w : Fin c → Fin (n+2) → f.support) (v : Fin m → Fin d → ℝ) =>
    (List.ofFn (fun i : Fin c => orientedMatrix (treeSector (fun j => (w i j).val) (C i) v) (flip i))).prod.trace
  have hpoint (v : Fin m → Fin d → ℝ) :
      (List.ofFn (fun i : Fin c => orientedMatrix
        (keptSector P f (C i) v) (flip i))).prod.trace =
      ∑ w : Fin c → Fin (n+2) → f.support, (∏ i,keptAmplitude P f (w i))*A w v := by
    simp_rw [keptSector,orientedMatrix_sum,orientedMatrix_smul]
    rw [matrixProduct_sum,Matrix.trace_sum]
    simp only [matrixProduct_smul,Matrix.trace_smul,smul_eq_mul]
    rfl
  simp_rw [hpoint]
  rw [integral_finsetSum]
  · apply Fintype.sum_equiv (orientedWordEquiv flip)
    intro w
    let z := flattenOriented flip w
    have hrec (i : Fin c) (j : Fin (n+2)) :
        unflattenOriented flip (fun a => (z a).val) i j=(w i j).val := by
      change (flattenOriented flip w (finProdFinEquiv (i,if flip i then j.rev else j))).val=_
      rw [flattenOriented_place]
      cases h : flip i <;> simp
    have hlong : everyKept P flip (fun i => (z i).val) ↔
        ∀ i, P (fun j => (w i j).val) := by
      apply forall_congr'
      intro i
      exact iff_of_eq (congrArg P (funext (hrec i)))
    change _ = if everyKept P flip (fun i => (z i).val) then _ else _
    rw [integral_const_mul,hlong]
    simp only [keptAmplitude,Fintype.prod_ite_zero]
    split_ifs
    · change _ = (∏ a, f (flattenOriented flip w a).val)*_
      rw [prod_flattenOriented flip w (fun t => f t.val)]
      congr 1
      change _ = ∫ v : Fin m → Fin d → ℝ,
        (List.ofFn (fun i : Fin c => orientedMatrix
          (headCollisionSectorMatrix (Cactus.encode (recoveredSource (fun a => (z a).val) flip i))
            (fun a => Cactus.encode (recoveredTail (fun a => (z a).val) flip i a)) (C i) v)
            (flip i))).prod.trace ∂gaussianSample d m
      simp only [A,treeSector,recoveredSource,recoveredTail,hrec]
    · rw [zero_mul]
  · intro w _
    exact ((matrixProduct_trace_isPolyFn _
      (native_oriented_sector_isPolyFn (fun i j => (w i j).val) C flip)).integrable).const_mul _

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

private theorem kept_sector_wick {n d m : ℕ} (P : (Fin (n+2) → DerivationTree) → Prop) (f : DerivationTree →₀ ℝ) (C : Fin 4 → Bool) :
    (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i : Fin 4 => orientedMatrix
      (keptSector P f (C i) v)
        (alternatingFlip 2 i))).prod.trace ∂gaussianSample d m) =
    ∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if everyKept P (alternatingFlip 2) X.trees then collisionFourthTerm d m C X else 0 := by
  rw [trace_kept_words,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : everyKept P (alternatingFlip 2) (fun i => (w i).val)
  · simp only [hw,ite_true]
    rw [integral_trace_recovered_mixed_sectors _ _ _ (by omega),Fintype.sum_sigma,
      Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [collisionFourthTerm]
    by_cases hp : recoveredPatternSector (fun i => (w i).val) C (alternatingFlip 2) p
    · rw [ite_eq_left hp,partiallyCenteredOverlapWeight_eq_actual_surviving_wicks,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro W _
      simp only [SupportedOriginalWickInput.trees,SupportedOriginalWickInput.pattern,SupportedOriginalWickInput.witness]
      split_ifs <;> simp_all
    · simp [hp,SupportedOriginalWickInput.pattern]
  · simp [hw]

private theorem kept_fourth_eq_wick {d m n : ℕ} (P : (Fin (n+2) → DerivationTree) → Prop)
    (f : DerivationTree →₀ ℝ) (R : (Fin m → Fin d → ℝ) → Mat d)
    (hR : ∀ v, R v = ∑ b : Bool, keptSector P f b v) :
    (∫ v, ((R v*(R v).transpose)^2).trace ∂gaussianSample d m) =
    ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if everyKept P (alternatingFlip 2) X.trees then collisionFourthTerm d m C X else 0 := by
  let flip := alternatingFlip 2
  let B := fun b (v : Fin m → Fin d → ℝ) => keptSector P f b v
  have he (v : Fin m → Fin d → ℝ) : ((R v*(R v).transpose)^2).trace =
      ∑ C : Fin 4 → Bool, (List.ofFn (fun i => orientedMatrix (B (C i) v) (flip i))).prod.trace := by
    rw [←product_alternatingMatrix]
    have hadd (i : Fin 4) : orientedMatrix (R v) (flip i) =
        ∑ b : Bool, orientedMatrix (B b v) (flip i) := by
      rw [←orientedMatrix_sum]
      exact congrArg (fun A => orientedMatrix A (flip i)) (hR v)
    change (List.ofFn (fun i : Fin 4 => orientedMatrix (R v) (flip i))).prod.trace = _
    simp_rw [hadd]
    rw [matrixProduct_sum,Matrix.trace_sum]
  change (∫ v, ((R v*(R v).transpose)^2).trace ∂gaussianSample d m) = _
  simp_rw [he]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun C _ => kept_sector_wick P f C
  · intro C _
    apply (matrixProduct_trace_isPolyFn _ (fun i j k => ?_)).integrable
    cases flip i <;> simp only [orientedMatrix,Bool.false_eq_true,ite_false,ite_true,Matrix.transpose_apply,B] <;>
      exact keptSector_poly ..

/-- Exact fourth trace of the localized collision. The cutoff is imposed on
each copy before the signed native Wick terms are summed. -/
theorem suffix_fourth_eq_wick {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (n : ℕ) :
    (∫ v : Fin m → Fin d → ℝ,
      let A := suffixCostCollision ε f n v
      ((A*A.transpose)^2).trace ∂gaussianSample d m) =
    ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*((n+1)+2)),
      if everySuffixFits ε d (alternatingFlip 2) X.trees then collisionFourthTerm d m C X else 0 :=
  kept_fourth_eq_wick _ f _ (suffix_eq_sum_kept ε f)

end EllipsoidFitting.Roadmap.ProfileEscape
