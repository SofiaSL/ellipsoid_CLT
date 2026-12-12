import roadmap.critical_remainder_word_mass

/-!
# Critical remainder

This module collects the following parts, each in its own section:

- `critical_remainder_word_operator`: The high-total-cost portion of the signed low-level remainder
- `critical_remainder_matched_join`: Fresh joins with the same tail-word budget as the product
- `critical_remainder_matched_tail`: Tail estimate with exact cancellation of fresh concatenations
-/

/-! ## `critical_remainder_word_operator` -/

section

/-! # The high-total-cost portion of the signed low-level remainder

Word selection is performed inside each signed horizontal sum. Squared
coefficient mass bounds its Gaussian Frobenius energy even when the words
are dependent. A common event also bounds the head factor of the recurrence.
-/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator

namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortTrees OriginalEstimatesProof
  VerticalTailVariance ShortCollision
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

private abbrev Word (f : DerivationTree →₀ ℝ) (j : ℕ) := Fin j → f.support

/-- Original signed horizontal words satisfying a specified condition. -/
noncomputable def selectedWords {d m j : ℕ} (f : DerivationTree →₀ ℝ) (P : Word f j → Prop)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ w : Word f j, (if P w then ∏ i,f (w i).val else 0) •
    (FramedShape.chain (List.ofFn fun i => Cactus.encode (w i).val)).toShape.matrix v

theorem selected_failure {d m j : ℕ} {γ : ℝ} (hd : 0< d) (hj : 0< j) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (f : DerivationTree →₀ ℝ) (proper : ∀ t∈f.support,Cactus.Proper t)
    (P : Word f j → Prop) {M : ℝ}
    (hM : (∑ w : Word f j, if P w then ∏ i,γ^(w i).val.cost*(f (w i).val)^2 else 0) ≤ M)
    {r : ℝ} (hr : 0< r) :
    gaussianSample d m {v | r < ‖selectedWords f P v‖} ≤ ENNReal.ofReal (2*d*M/r^2) := by
  let X := selectedWords (d:=d) (m:=m) f P
  let coeff := fun w : Word f j => if P w then ∏ i,f (w i).val else 0
  let μ := gaussianSample d m
  have poly (i l : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => X v i l) := by
    simp only [X,selectedWords,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ (fun w _ => (BipartiteShape.matrix_isPolyFn _ i l).smul _)
  have hint : Integrable (fun v => frobInner (X v) (X v)) μ := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ((poly i k).pow 2).integrable
  have henergy : (∫ v,frobInner (X v) (X v) ∂μ) ≤ 2*d*M := by
    have hsum : (∫ v,frobInner (X v) (X v) ∂μ) = ∑ i,∑ k, ∫ v,(X v i k)^2 ∂μ := by
      simp only [frobInner_eq_sum,←sq]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => ((poly i k).pow 2).integrable))]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun k _ => ((poly i k).pow 2).integrable)
    have h := TerminalChain.arbitrary_word_second_moment hd hg hcal f proper hj coeff
    have hw (w : Word f j) : (coeff w)^2*(2*γ^(∑ i,(w i).val.cost)) =
        2*(if P w then ∏ i,γ^(w i).val.cost*(f (w i).val)^2 else 0) := by
      dsimp only [coeff]
      split_ifs
      · simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow]; ring
      · ring
    simp_rw [hw,←Finset.mul_sum] at h
    rw [hsum]
    simp only [X,selectedWords,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    have hd0 : (0:ℝ)< d := by exact_mod_cast hd
    exact ((div_le_iff₀ hd0).mp (h.trans (mul_le_mul_of_nonneg_left hM (by norm_num)))).trans_eq (by ring)
  have hm := (hint.div_const (r^2)).measure_le_integral (Filter.Eventually.of_forall fun v =>
    div_nonneg (frobInner_self_nonneg _) (sq_nonneg _)) (s:={v | r < ‖X v‖}) (fun v hv => by
      apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
      rw [one_mul]
      exact (pow_le_pow_left₀ hr.le (show r<‖X v‖ from hv).le 2).trans (opNorm_sq_le_frobInner _))
  rw [integral_div] at hm
  exact hm.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right henergy (sq_nonneg _)))

def cappedWord {f : DerivationTree →₀ ℝ} {j : ℕ} (ε : ℝ) (d : ℕ) (w : Word f j) : Prop :=
  ∀ i,cappedTree ε d (w i).val

def overBudget {f : DerivationTree →₀ ℝ} {j : ℕ} (ε : ℝ) (d : ℕ) (w : Word f j) : Prop :=
  wordCostBudget ε d j < ∑ i,((w i).val.cost:ℝ)

/-- The selected signed chain with both the tree geometry and total cost
restricted. At level zero the recurrence uses the identity. -/
noncomputable def linearCostLevel {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (j : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  if j = 0 then 1 else selectedWords f (fun w : Word f j => cappedWord ε d w ∧ ¬overBudget ε d w) v

noncomputable def discardedCostLevel {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (j : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  if j = 0 then 0 else selectedWords f (fun w : Word f j => cappedWord ε d w ∧ overBudget ε d w) v

theorem cost_partition {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (j : ℕ) (v : Fin m → Fin d → ℝ) :
    shortLevel f (cappedTree ε d) j v = linearCostLevel ε f j v + discardedCostLevel ε f j v := by
  by_cases hj : j=0
  · simp [shortLevel,linearCostLevel,discardedCostLevel,hj]
  simp only [shortLevel,linearCostLevel,discardedCostLevel,selectedWords,hj,ite_false,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : cappedWord ε d w <;> by_cases h' : overBudget ε d w <;> simp_all [cappedWord]

/-- The original remainder with the three chain levels restricted to linear
total cost. The single head already has the witness tree-size bound. -/
noncomputable def linearCostRemainder {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  shortLevel f (cappedTree ε d) 1 v * linearCostLevel ε f s v -
    linearCostLevel ε f (s+1) v - linearCostLevel ε f (s-1) v -
    if (s:ℝ)+2≤(d:ℝ)^((ε/16)/100)
    then randomCollisionPart (shortInput (markedTreeCutoff (ε/16) d) f) s v else 0

/-- Exact signed difference before any probability bound. The previously
removed short random sector cancels on each sample. -/
theorem remaining_sub_linear_cost {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) :
    remainingLowCollision ε f s v - linearCostRemainder ε f s v =
      shortLevel f (cappedTree ε d) 1 v * discardedCostLevel ε f s v -
        discardedCostLevel ε f (s+1) v - discardedCostLevel ε f (s-1) v := by
  unfold remainingLowCollision linearCostRemainder shortCollision
  rw [sub_sub_sub_cancel_right, cost_partition ε f s v,cost_partition ε f (s+1) v,cost_partition ε f (s-1) v]
  noncomm_ring

/-- At every positive location the discarded signed chain has norm at most
d^(-20) outside probability 2/d^39, with uniform dimension threshold. -/
theorem calibrated_discarded_cost {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, ∀ j : ℕ, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | 1/(d:ℝ)^20 < ‖discardedCostLevel ε f j v‖} ≤
        ENNReal.ofReal (2/(d:ℝ)^39) := by
  filter_upwards [calibrated_word_mass hε hu hs fam,calibrated_backtrack_inputs hε hu hs fam]
    with d hmass ⟨hd,_,hc,_,_,_⟩ j
  let f := retainedWith ε b (witness hε hu).size d
  let γ := aspect d (m d)
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  by_cases hj : j=0
  · simp [discardedCostLevel,hj,not_lt_of_ge (pow_nonneg hd0.le 20)]
  let P := fun w : Word f j => cappedWord ε d w ∧ overBudget ε d w
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hm : (∑ w : Word f j, if P w then ∏ i,γ^(w i).val.cost*(f (w i).val)^2 else 0) ≤
      (d:ℝ)^(-(80:ℝ)) := by
    apply le_trans _ (hmass j)
    apply Finset.sum_le_sum
    intro w _
    split_ifs with h h' h'
    · exact le_rfl
    · exact False.elim (h' h.2)
    · positivity
    · exact le_rfl
  have hcal : (m d:ℝ)/(d:ℝ)^2≤γ/2 := by dsimp [γ,aspect]; exact le_of_eq (by ring)
  have h := selected_failure (m:=m d) hd (Nat.pos_of_ne_zero hj) hg hcal
    f (retained_support_proper _ _ _ _ hc) P (M:=(d:ℝ)^(-(80:ℝ))) (by
      convert hm using 1
      congr 1
      funext w
      by_cases hw : P w <;> simp [hw]) (r:=1/(d:ℝ)^20) (by positivity)
  simp only [discardedCostLevel,hj,ite_false]
  apply h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [Real.rpow_neg hd0.le,show (80:ℝ)=(80:ℕ) by norm_num,Real.rpow_natCast]
  field_simp

private theorem head_failure {d m : ℕ} {γ : ℝ} (hd : 0< d) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (proper : ∀ t∈f.support,Cactus.Proper t) (Q : DerivationTree → Prop)
    (hmass : orderedMass γ f ≤ 1) {r : ℝ} (hr : 0< r) :
    gaussianSample d m {v | r < ‖shortLevel f Q 1 v‖} ≤ ENNReal.ofReal (2*d/r^2) := by
  let p := fun t : f.support => γ^t.val.cost*(f t.val)^2
  let P := fun w : Word f 1 => ∀ i, Q (w i).val
  have hp (t) : 0≤ p t := mul_nonneg (pow_nonneg hg _) (sq_nonneg _)
  have hsum : ∑ t,p t ≤ 1 := by
    rw [Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)]
    exact hmass
  have hsel : (∑ w : Word f 1, @ite ℝ (P w) (Classical.propDecidable _) (∏ i,p (w i)) 0) ≤ 1 := by
    calc _ ≤ ∑ w : Fin 1 → f.support, ∏ i,p (w i) := Finset.sum_le_sum (fun w _ => by
               split_ifs <;> first | exact le_rfl | exact Finset.prod_nonneg fun _ _ => hp _)
         _ = _ := (Fintype.sum_pow p 1).symm
         _ ≤ _ := by simpa using hsum
  have he (v : Fin m → Fin d → ℝ) : shortLevel f Q 1 v = selectedWords f P v := by
    simp only [shortLevel,selectedWords,one_ne_zero,ite_false]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : P w <;> simp_all [P]
  simp_rw [he]
  simpa only [mul_one] using selected_failure hd (by decide : 0<1) hg hcal f proper P (M:=1) hsel hr

private theorem capped_head_failure {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | (d:ℝ)^8 < ‖shortLevel f (cappedTree ε d) 1 v‖} ≤
        ENNReal.ofReal (2/(d:ℝ)^15) := by
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam] with d ⟨hd,_,hc,_,hv,_⟩
  let f := retainedWith ε b (witness hε hu).size d
  let γ := aspect d (m d)
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hmass : orderedMass γ f ≤ 1 := by
    simpa only [orderedMass,f,γ,retainedWith,retained_leadingVariance_eq _ _ _ _ hc] using hv
  have hcal : (m d:ℝ)/(d:ℝ)^2≤γ/2 := by dsimp [γ,aspect]; exact le_of_eq (by ring)
  have h := head_failure hd hg hcal f (retained_support_proper _ _ _ _ hc) (cappedTree ε d)
    hmass (r:=(d:ℝ)^8) (by positivity)
  exact h.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp)))

/-- The high-total-cost portion of the explicit signed remainder meets a
stronger bound simultaneously at all locations below dimension. On both
critical witnesses the retained words have total cost O(s+K). -/
theorem calibrated_remainder_cost_tail {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 d, 3/(d:ℝ)^12 <
        ‖remainingLowCollision ε f s v - linearCostRemainder ε f s v‖} ≤
          ENNReal.ofReal (6/(d:ℝ)^15) := by
  filter_upwards [calibrated_discarded_cost hε hu hs fam,capped_head_failure hε hu hs fam,
    eventually_ge_atTop (1:ℕ)] with d htail hhead hd
  let f := retainedWith ε b (witness hε hu).size d
  let μ := gaussianSample d (m d)
  let H := {v : Fin (m d) → Fin d → ℝ | (d:ℝ)^8 < ‖shortLevel f (cappedTree ε d) 1 v‖}
  let E := fun j => {v : Fin (m d) → Fin d → ℝ | 1/(d:ℝ)^20 < ‖discardedCostLevel ε f j v‖}
  let I := Finset.range (d+1)
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hI : μ (⋃ j∈I,E j) ≤ ENNReal.ofReal (4/(d:ℝ)^38) := by
    apply (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (fun j (_ : j∈I) => htail j)).trans ?_)
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    have hcard : (I.card:ℝ)≤2*d := by simp only [I,Finset.card_range,Nat.cast_add,Nat.cast_one]; linarith
    calc _ ≤ (2*d)*(2/(d:ℝ)^39) := mul_le_mul_of_nonneg_right hcard (by positivity)
         _ = _ := by field_simp; ring
  have hsub : {v | ∃ s ∈ Finset.Ico 1 d, 3/(d:ℝ)^12 <
      ‖remainingLowCollision ε f s v - linearCostRemainder ε f s v‖} ⊆ H ∪ ⋃ j∈I,E j := by
    rintro v ⟨s,hmem,hfail⟩
    by_contra hn
    have hh : ‖shortLevel f (cappedTree ε d) 1 v‖ ≤ (d:ℝ)^8 := le_of_not_gt (fun h => hn (Or.inl h))
    have ht (j) (hj : j≤ d) : ‖discardedCostLevel ε f j v‖ ≤ 1/(d:ℝ)^20 :=
      le_of_not_gt fun h => hn (Or.inr (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr
        ⟨Finset.mem_range.mpr (by omega),h⟩⟩))
    have hsd := (Finset.mem_Ico.mp hmem).2
    have hprod := (norm_mul_le _ _).trans (mul_le_mul hh (ht s hsd.le) (norm_nonneg _) (by positivity))
    have hcost := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add hprod (ht (s+1) (by omega)))) (ht (s-1) (by omega)))
    rw [remaining_sub_linear_cost] at hfail
    apply hfail.not_ge (hcost.trans ?_)
    have heq : (d:ℝ)^8*(1/(d:ℝ)^20)=1/(d:ℝ)^12 := by field_simp
    have hle := one_div_le_one_div_of_le (by positivity : 0<(d:ℝ)^12)
      (pow_le_pow_right₀ hd1 (by decide : 12≤20))
    rw [heq]
    linarith only [hle,show 1/(d:ℝ)^12+1/(d:ℝ)^12+1/(d:ℝ)^12=3/(d:ℝ)^12 by ring]
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hhead hI).trans ?_))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hle := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by positivity : 0<(d:ℝ)^15)
    (pow_le_pow_right₀ hd1 (by decide : 15≤38))
  linarith only [hle,show 2/(d:ℝ)^15+4/(d:ℝ)^15=6/(d:ℝ)^15 by ring]

/-- A uniformly negligible perturbation of the explicit signed remainder
can be absorbed in the original per-location radius and probability. -/
theorem lowLevelTail_of_remainder_approximation {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (X : (d s : ℕ) → (Fin (m d) → Fin d → ℝ) → Mat d) (radiusFactor failureFactor : ℕ)
    (herror : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 d, (radiusFactor:ℝ)/(d:ℝ)^12 <
        ‖remainingLowCollision ε f s v - X d s v‖} ≤ ENNReal.ofReal ((failureFactor:ℝ)/(d:ℝ)^15))
    (hlinear : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Icc 1 (2*(12*degree ε d+2)),
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/64 < ‖X d s v‖} ≤
        ENNReal.ofReal (1/(8*(d:ℝ)^2))) :
    LowLevelTail ε m b (witness hε hu).size := by
  apply lowLevelTail_of_remaining hε hu hs fam
  filter_upwards [herror,low_horizon_lt_dimension hε hu,
    hlinear,eventually_ge_atTop (max (max (64*radiusFactor) (8*failureFactor)) 1)] with d htail hJ hlin hd s hsmem
  let f := retainedWith ε b (witness hε hu).size d
  let r := (d:ℝ)^(-(1/2:ℝ)+ε/8)/64
  let B := {v : Fin (m d) → Fin d → ℝ | ∃ j ∈ Finset.Ico 1 d,
    (radiusFactor:ℝ)/(d:ℝ)^12 < ‖remainingLowCollision ε f j v - X d j v‖}
  have hdR : 64*(radiusFactor:ℝ)≤ d := by exact_mod_cast ((le_max_left _ _).trans ((le_max_left _ _).trans hd) : 64*radiusFactor≤ d)
  have hdP : 8*(failureFactor:ℝ)≤ d := by exact_mod_cast ((le_max_right _ _).trans ((le_max_left _ _).trans hd) : 8*failureFactor≤ d)
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast ((le_max_right _ _).trans hd : 1≤ d)
  have hd0 := zero_lt_one.trans_le hd1
  have hi : s ∈ Finset.Ico 1 d :=
    Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hsmem).1,((Finset.mem_Icc.mp hsmem).2).trans_lt hJ⟩
  have hrad : (radiusFactor:ℝ)/(d:ℝ)^12 ≤ r := by
    have h11 := hdR.trans (le_self_pow₀ hd1 (by decide : 11≠0))
    calc (radiusFactor:ℝ)/(d:ℝ)^12 ≤ (d:ℝ)⁻¹/64 := by
           rw [←one_div,div_div]
           apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
           rw [show 12=11+1 by decide,pow_succ]
           linarith only [mul_le_mul_of_nonneg_right h11 hd0.le]
         _ ≤ r := by
           dsimp [r]
           rw [←Real.rpow_neg_one]
           exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)) (by norm_num)
  have hsub : {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/32 < ‖remainingLowCollision ε f s v‖} ⊆
      B ∪ {v | r < ‖X d s v‖} := by
    intro v (hv : (d:ℝ)^(-(1/2:ℝ)+ε/8)/32 < ‖remainingLowCollision ε f s v‖)
    by_contra h
    have hdiff : ‖remainingLowCollision ε f s v - X d s v‖ ≤ (radiusFactor:ℝ)/(d:ℝ)^12 :=
      le_of_not_gt fun hh => h (Or.inl ⟨s,hi,hh⟩)
    have hlow : ‖X d s v‖ ≤ r := le_of_not_gt fun hh => h (Or.inr hh)
    have hnorm := (norm_add_le (remainingLowCollision ε f s v-X d s v)
      (X d s v)).trans (add_le_add (hdiff.trans hrad) hlow)
    rw [sub_add_cancel] at hnorm
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge (hnorm.trans_eq (by dsimp [r]; ring))
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add htail (hlin s hsmem)).trans ?_))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hsmall : (failureFactor:ℝ)/(d:ℝ)^15 ≤ 1/(8*(d:ℝ)^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h13 := hdP.trans (le_self_pow₀ hd1 (by decide : 13≠0))
    rw [show 15=13+2 by decide,pow_add]
    linarith only [mul_le_mul_of_nonneg_right h13 (sq_nonneg (d:ℝ)),sq_nonneg (d:ℝ)]
  linarith only [hsmall,show 1/(8*(d:ℝ)^2)+1/(8*(d:ℝ)^2)=1/(4*(d:ℝ)^2) by ring]

/-- It suffices to estimate the explicitly cost-restricted matrix at every
witness location. The common discarded event fits inside the tail budget. -/
theorem lowLevelTail_of_linear_cost {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hlinear : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Icc 1 (2*(12*degree ε d+2)),
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/64 <
        ‖linearCostRemainder ε (retainedWith ε b (witness hε hu).size d) s v‖} ≤
          ENNReal.ofReal (1/(8*(d:ℝ)^2))) :
    LowLevelTail ε m b (witness hε hu).size := by
  exact lowLevelTail_of_remainder_approximation hε hu hs fam _ 3 6
    (calibrated_remainder_cost_tail hε hu hs fam) hlinear

end EllipsoidFitting.Roadmap.HorizontalTasks

end

/-! ## `critical_remainder_matched_join` -/

section

/-! # Fresh joins with the same tail-word budget as the product

The location-s product first selects a capped cactus and a capped tail of
length s meeting its cost budget. Selecting the forward word using that same
tail gives an exact samplewise cancellation of every fresh join. -/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortTrees OriginalEstimatesProof
open EllipsoidFitting.Roadmap.HorizontalTasks (cappedWord overBudget)

/-- All letters meet the tree cap and the tail of the forward word meets
the cost budget at its own length. -/
def matchedForwardWord {f : DerivationTree →₀ ℝ} {s : ℕ} (ε : ℝ) (d : ℕ)
    (w : Fin (s+1) → f.support) : Prop :=
  (∀ i, cappedTree ε d (w i).val) ∧
    (∑ i : Fin s, ((w i.succ).val.cost:ℝ)) ≤ wordCostBudget ε d s

/-- Forward chain selected by the exact conditions used in the product
of the capped level one with the linear-cost tail. -/
noncomputable def matchedForward {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  selectedWords f (matchedForwardWord (s:=s) ε d) v

theorem matchedForwardWord_cons {f : DerivationTree →₀ ℝ} {s : ℕ} (ε : ℝ) (d : ℕ)
    (t : f.support) (w : Fin s → f.support) :
    matchedForwardWord ε d (Fin.cons t w) ↔
      cappedTree ε d t.val ∧ (∀ i, cappedTree ε d (w i).val) ∧
        (∑ i : Fin s, ((w i).val.cost:ℝ)) ≤ wordCostBudget ε d s := by
  simp only [matchedForwardWord,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,and_assoc]

/-- Signed sum of the literal nonfresh labeling products over the same
head and tail inputs. -/
noncomputable def matchedJoinCollision {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ t : f.support, ∑ w : Fin s → f.support,
    (if matchedForwardWord ε d (Fin.cons t w) then f t.val * ∏ i, f (w i).val else 0) •
      collisionMatrix (Cactus.encode t.val)
        (FramedShape.chain (List.ofFn (fun i => Cactus.encode (w i).val))) v

private theorem shortLevel_one_sum {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    shortLevel f (cappedTree ε d) 1 v = ∑ t : f.support,
      (if cappedTree ε d t.val then f t.val else 0) • (Cactus.encode t.val).toShape.matrix v := by
  simp only [shortLevel,one_ne_zero,ite_false]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) f.support)
  intro w
  simp [List.ofFn_succ,FramedShape.chain,Equiv.funUnique,Equiv.piUnique,Fin.forall_fin_succ]
  by_cases h : cappedTree ε d (w 0).val <;> simp [h]

private theorem matched_forward_join {d m s : ℕ} (hs : 0< s) (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    matchedForward ε f s v =
      ∑ t : f.support, ∑ w : Fin s → f.support,
        (if matchedForwardWord ε d (Fin.cons t w) then f t.val * ∏ i, f (w i).val else 0) •
          ((Cactus.encode t.val).join
            (FramedShape.chain (List.ofFn (fun i => Cactus.encode (w i).val)))).toShape.matrix v := by
  rw [matchedForward,selectedWords,←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s+1) => f.support))]
  simp only [Fintype.sum_prod_type,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro w _
  rw [chain_cons_supported hs]

/-- Only nonfresh collision terms survive after subtracting the matched
forward chain. The identity holds before taking any moments or norms. -/
theorem product_sub_matchedForward {d m s : ℕ} (hs : 0< s) (ε : ℝ)
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    shortLevel f (cappedTree ε d) 1 v * linearCostLevel ε f s v - matchedForward ε f s v =
      matchedJoinCollision ε f s v := by
  apply sub_eq_iff_eq_add'.mpr
  rw [shortLevel_one_sum,linearCostLevel,ite_eq_right hs.ne',selectedWords,matched_forward_join hs,
    matchedJoinCollision]
  simp_rw [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [matrix_product_eq_join_add_collision,matchedForwardWord_cons ε d t w]
  simp only [cappedWord,overBudget,not_lt]
  split_ifs <;> simp_all [smul_add]

/-- The only discrepancy between the linear-cost recurrence and the
explicit nonfresh sum with its backtracking subtraction is the difference
of the two forward selection rules. -/
theorem matched_remainder_identity {d m s : ℕ} (hs : 0< s) (ε : ℝ)
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    linearCostRemainder ε f s v =
      matchedJoinCollision ε f s v - linearCostLevel ε f (s-1) v -
        (if (s:ℝ)+2 ≤ (d:ℝ)^((ε/16)/100) then
          randomCollisionPart (ShortCollision.shortInput (ShortCollision.markedTreeCutoff (ε/16) d) f) s v else 0) +
        (matchedForward ε f s v - linearCostLevel ε f (s+1) v) := by
  rw [←product_sub_matchedForward hs,linearCostRemainder]
  abel

end EllipsoidFitting.Roadmap.HorizontalTasks

end

/-! ## `critical_remainder_matched_tail` -/

section

/-! # Tail estimate with exact cancellation of fresh concatenations

The outgoing chain is cut at the total cost of its tail, using precisely the
same words as the product. The omitted outgoing words have one unrestricted
head and a high-cost tail under the product law of squared coefficients. -/

open MeasureTheory Filter Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator

namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof ProperRecursion HorizontalJoin ShortTrees
  VerticalTailVariance ShortCollision
open EllipsoidFitting.Roadmap.HorizontalTasks (selected_failure discardedCostLevel cost_partition)
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

private abbrev W (f : DerivationTree →₀ ℝ) (n : ℕ) := Fin n → f.support

private def tailHigh {f : DerivationTree →₀ ℝ} {s : ℕ} (ε : ℝ) (d : ℕ) (w : W f (s+1)) : Prop :=
  (∀ i, cappedTree ε d (w i).val) ∧ wordCostBudget ε d s < ∑ i : Fin s,((w i.succ).val.cost:ℝ)

private theorem matched_partition {d m s : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    shortLevel f (cappedTree ε d) (s+1) v = matchedForward ε f s v + selectedWords f (tailHigh (s:=s) ε d) v := by
  simp only [shortLevel, Nat.succ_ne_zero,ite_false,matchedForward,selectedWords,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : ∀ i,cappedTree ε d (w i).val <;>
    by_cases h' : (∑ i : Fin s,((w i.succ).val.cost:ℝ)) ≤ wordCostBudget ε d s <;>
    simp only [matchedForwardWord,tailHigh,←not_le,h,h'] <;> simp

private theorem tail_mass_cons {α : Type*} [Fintype α] (p c : α → ℝ) (s : ℕ) (B : ℝ) :
    (∑ w : Fin (s+1) → α, if B < ∑ i : Fin s,c (w i.succ) then ∏ i,p (w i) else 0) =
      (∑ t,p t) * ∑ w : Fin s → α, if B < ∑ i,c (w i) then ∏ i,p (w i) else 0 := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s+1) => α))]
  simp only [Fintype.sum_prod_type,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp

private theorem calibrated_forward_high {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℕ, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | 1/(d:ℝ)^20 < ‖selectedWords f (tailHigh (s:=s) ε d) v‖} ≤
        ENNReal.ofReal (2/(d:ℝ)^39) := by
  filter_upwards [calibrated_word_mass hε hu hs fam,calibrated_backtrack_inputs hε hu hs fam]
    with d hword ⟨hd,_,hc,_,hv,_⟩ s
  let f := retainedWith ε b (witness hε hu).size d
  let γ := aspect d (m d)
  let p := fun t : f.support => γ^t.val.cost*(f t.val)^2
  let C := fun t : f.support => (t.val.cost:ℝ)
  let B := wordCostBudget ε d s
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hp (t) : 0 ≤ p t := mul_nonneg (pow_nonneg hg _) (sq_nonneg _)
  have hmass : ∑ t,p t ≤ 1 := by
    rw [Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)]
    simpa only [f,γ,retainedWith,retained_leadingVariance_eq _ _ _ _ hc] using hv
  have hcal : (m d:ℝ)/(d:ℝ)^2 ≤ γ/2 := by dsimp [γ,aspect]; exact le_of_eq (by ring)
  have h := selected_failure hd (Nat.succ_pos s) hg hcal f (retained_support_proper _ _ _ _ hc)
    (tailHigh ε d) (M:=(d:ℝ)^(-(80:ℝ))) (by
      calc
        _ ≤ ∑ w : W f (s+1), if B < ∑ i : Fin s,C (w i.succ) then ∏ i,p (w i) else 0 := by
          apply Finset.sum_le_sum
          intro w _
          split_ifs with hw hb hb
          · exact le_rfl
          · exact False.elim (hb hw.2)
          · exact Finset.prod_nonneg (fun i _ => hp _)
          · exact le_rfl
        _ = _ := tail_mass_cons p C s B
        _ ≤ 1 * (d:ℝ)^(-(80:ℝ)) := mul_le_mul hmass (hword s)
          (Finset.sum_nonneg (fun w _ => by split_ifs <;> first | exact le_rfl | exact Finset.prod_nonneg (fun i _ => hp _)))
          zero_le_one
        _ = _ := one_mul _) (r:=1/(d:ℝ)^20) (by positivity)
  apply h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [Real.rpow_neg hd0.le,show (80:ℝ)=(80:ℕ) by norm_num,Real.rpow_natCast]
  field_simp

/-- Every nonfresh word retained at a witness location has total cost
linear in the witness degree, including its head. -/
theorem matched_word_cost_le {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) {s d : ℕ} (hd : 1≤ d)
    (b : ℕ → ℕ → ℝ) (hs : s≤2*(12*degree ε d+2))
    (w : Fin (s+1) → (retainedWith ε b (witness hε hu).size d).support)
    (hw : matchedForwardWord ε d w) :
    (∑ i,((w i).val.cost:ℝ)) ≤ (56*300000000+3841*(witnessCutoff+1))*(degree ε d:ℝ) := by
  let K := degree ε d
  let C := witnessCutoff+1
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hk : (1:ℝ) ≤ K := (Real.one_le_rpow hd1 (exponent_pos hu).le).trans (degree_bounds hu hd).1
  have hs' : (s:ℝ) ≤ 28*(K:ℝ) := by
    have h : (s:ℝ)≤2*(12*(K:ℝ)+2) := by exact_mod_cast hs
    linarith
  have hhead : ((w 0).val.cost:ℝ) ≤ C*(K:ℝ) :=
    (by exact_mod_cast retained_support_cost _ _ _ _ _ (w 0).property :
      ((w 0).val.cost:ℝ) ≤ ((witness hε hu).size d:ℝ)).trans (witness_size_le hε hu d)
  have htail := hw.2
  change (∑ i : Fin s,((w i.succ).val.cost:ℝ)) ≤ 2*300000000*(s:ℝ)+3840*C*(K:ℝ) at htail
  rw [Fin.sum_univ_succ]
  change _ ≤ (56*300000000+3841*C)*(K:ℝ)
  linarith only [hhead,htail,hs']

/-- The remainder with identical tail-word selection on both sides of the
forward cancellation, and the original short random sector subtracted. -/
noncomputable def matchedRemainder {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  shortLevel f (cappedTree ε d) 1 v * linearCostLevel ε f s v -
    matchedForward ε f s v - linearCostLevel ε f (s-1) v -
    if (s:ℝ)+2 ≤ (d:ℝ)^((ε/16)/100)
    then randomCollisionPart (shortInput (markedTreeCutoff (ε/16) d) f) s v else 0

private theorem linear_sub_matched {d m s : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    linearCostRemainder ε f s v - matchedRemainder ε f s v =
      discardedCostLevel ε f (s+1) v - selectedWords f (tailHigh (s:=s) ε d) v := by
  have he := (cost_partition ε f (s+1) v).symm.trans (matched_partition (s:=s) ε f v)
  unfold linearCostRemainder matchedRemainder
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  linear_combination (norm := abel) -he

/-- Exact matrix still to control after canceling all fresh labelings. -/
theorem matchedRemainder_eq_collision {d m s : ℕ} (hs : 0< s) (ε : ℝ)
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    matchedRemainder ε f s v = matchedJoinCollision ε f s v - linearCostLevel ε f (s-1) v -
      if (s:ℝ)+2 ≤ (d:ℝ)^((ε/16)/100)
      then randomCollisionPart (shortInput (markedTreeCutoff (ε/16) d) f) s v else 0 := by
  rw [matchedRemainder,product_sub_matchedForward hs]

/-- The extra cost of matching forward tails holds on the same sample at
every location below dimension. -/
private theorem calibrated_matched_adjustment {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 d, 2/(d:ℝ)^20 <
        ‖linearCostRemainder ε f s v - matchedRemainder ε f s v‖} ≤
          ENNReal.ofReal (4/(d:ℝ)^38) := by
  filter_upwards [calibrated_forward_high hε hu hs fam,calibrated_discarded_cost hε hu hs fam,
    eventually_gt_atTop (0:ℕ)] with d hhigh htail hd
  let f := retainedWith ε b (witness hε hu).size d
  let μ := gaussianSample d (m d)
  let X := fun s => {v : Fin (m d) → Fin d → ℝ | 1/(d:ℝ)^20 < ‖discardedCostLevel ε f (s+1) v‖}
  let Y := fun s => {v : Fin (m d) → Fin d → ℝ | 1/(d:ℝ)^20 < ‖selectedWords f (tailHigh (s:=s) ε d) v‖}
  have he (s : ℕ) : μ (X s ∪ Y s) ≤ ENNReal.ofReal (4/(d:ℝ)^39) := by
    apply (measure_union_le _ _).trans ((add_le_add (htail (s+1)) (hhigh s)).trans ?_)
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by ring)
  apply (measure_mono (t:=⋃ s∈Finset.range d,X s ∪ Y s) ?_).trans ((measure_biUnion_finset_le _ _).trans ?_)
  · rintro v ⟨s,hmem,hfail⟩
    apply Set.mem_iUnion.mpr
    refine ⟨s,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hmem).2,?_⟩⟩
    by_contra hn
    have h1 : ‖discardedCostLevel ε f (s+1) v‖ ≤ 1/(d:ℝ)^20 := le_of_not_gt (fun h => hn (Or.inl h))
    have h2 : ‖selectedWords f (tailHigh (s:=s) ε d) v‖ ≤ 1/(d:ℝ)^20 := le_of_not_gt (fun h => hn (Or.inr h))
    rw [linear_sub_matched] at hfail
    exact hfail.not_ge ((norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))
  · apply (Finset.sum_le_sum (fun s _ => he s)).trans
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    have hd0 : (0:ℝ)< d := by exact_mod_cast hd
    exact le_of_eq (by field_simp)

/-- Throughout the full witness range, the signed remainder equals the
explicit nonfresh sum with its backtrack and short-random subtractions up to
5/d¹² outside one event of probability at most 10/d¹⁵. -/
theorem calibrated_matched_remainder {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 d, 5/(d:ℝ)^12 <
        ‖remainingLowCollision ε f s v - matchedRemainder ε f s v‖} ≤
          ENNReal.ofReal (10/(d:ℝ)^15) := by
  filter_upwards [calibrated_remainder_cost_tail hε hu hs fam,calibrated_matched_adjustment hε hu hs fam,
    eventually_ge_atTop (1:ℕ)] with d hlin hmatch hd
  let f := retainedWith ε b (witness hε hu).size d
  let A := {v : Fin (m d) → Fin d → ℝ | ∃ s ∈ Finset.Ico 1 d, 3/(d:ℝ)^12 <
    ‖remainingLowCollision ε f s v-linearCostRemainder ε f s v‖}
  let B := {v : Fin (m d) → Fin d → ℝ | ∃ s ∈ Finset.Ico 1 d, 2/(d:ℝ)^20 <
    ‖linearCostRemainder ε f s v-matchedRemainder ε f s v‖}
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  apply (measure_mono (t:=A ∪ B) ?_).trans ((measure_union_le _ _).trans ((add_le_add hlin hmatch).trans ?_))
  · rintro v ⟨s,hs',hfail⟩
    by_contra hn
    have ha : ‖remainingLowCollision ε f s v-linearCostRemainder ε f s v‖ ≤ 3/(d:ℝ)^12 :=
      le_of_not_gt (fun h => hn (Or.inl ⟨s,hs',h⟩))
    have hb : ‖linearCostRemainder ε f s v-matchedRemainder ε f s v‖ ≤ 2/(d:ℝ)^20 :=
      le_of_not_gt (fun h => hn (Or.inr ⟨s,hs',h⟩))
    have hrad := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0<(d:ℝ)^12)
      (pow_le_pow_right₀ hd1 (by decide : 12≤20))
    apply hfail.not_ge
    exact (norm_sub_le_norm_sub_add_norm_sub _ (linearCostRemainder ε f s v) _).trans
      ((add_le_add ha (hb.trans hrad)).trans_eq (by ring))
  · rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hbudget := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by positivity : 0<(d:ℝ)^15)
      (pow_le_pow_right₀ hd1 (by decide : 15≤38))
    linarith only [hbudget,show 6/(d:ℝ)^15+4/(d:ℝ)^15=10/(d:ℝ)^15 by ring]

/-- One signed nonfresh concentration estimate on each witness location
implies the original low-level operator-tail task. -/
theorem lowLevelTail_of_matched_remainder {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hmat : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Icc 1 (2*(12*degree ε d+2)),
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/64 <
        ‖matchedRemainder ε (retainedWith ε b (witness hε hu).size d) s v‖} ≤
          ENNReal.ofReal (1/(8*(d:ℝ)^2))) :
    LowLevelTail ε m b (witness hε hu).size := by
  exact lowLevelTail_of_remainder_approximation hε hu hs fam _ 5 10
    (calibrated_matched_remainder hε hu hs fam) hmat

end EllipsoidFitting.Roadmap.HorizontalTasks

end
