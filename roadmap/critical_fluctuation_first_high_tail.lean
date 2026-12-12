import roadmap.critical_remainder
import roadmap.critical_remainder_first_mean
import roadmap.critical_fluctuation_first
import roadmap.critical_nonback_geometry_asymmetric_count
import graph.vertical.gaussian.pair_collision_probability

/-!
# Critical fluctuation first high tail

This module collects the following parts, each in its own section:

- `critical_fluctuation_frequency`: Signed chains with few above-cutoff letters
- `critical_remainder_first_matched`: Exact agreement of the two remainders at the first locations
- `critical_fluctuation_first_operator`: Operator estimate for the first centered backtracking sector
- `critical_fluctuation_first_high_tail`: Twelfth moments at the calibrated first-collision operator scale
-/

/-! ## `critical_fluctuation_frequency` -/

section

/-! # Signed chains with few above-cutoff letters

A lower tail estimate for the product of the squared coefficient weights
applies to arbitrary deterministic restrictions on the ordered words. The
head of the chain may be unrestricted. -/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortTrees OriginalEstimatesProof
  VerticalTailVariance ShortCollision
open EllipsoidFitting.Roadmap.HorizontalTasks (selected_failure)

/-- Number of designated letters, cast to the reals for the frequency bound. -/
noncomputable def letterCount {α : Type*} {j : ℕ} (P : α → Prop) (w : Fin j → α) : ℝ :=
  ∑ i, if P (w i) then (1:ℝ) else 0

/-- A one-sided exponential bound for the subprobability law. It also
covers the case when the total squared mass itself is below one. -/
theorem few_letters_mass {α : Type*} [Fintype α] (p : α → ℝ) (P : α → Prop)
    {δ : ℝ} (hp : ∀ t, 0≤ p t) (hm : ∑ t,p t ≤ 1)
    (hshort : (∑ t, if P t then 0 else p t) ≤ 1-δ) (j : ℕ) :
    (∑ w : Fin j → α, if letterCount P w ≤ δ*j/4 then ∏ i,p (w i) else 0) ≤
      Real.exp (-(δ*j/4)) := by
  let u := fun t => if P t then (1:ℝ) else 0
  have he : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  have hmg : ∑ t,p t*Real.exp (-u t) ≤ Real.exp (-δ/2) := by
    calc _ ≤ ∑ t,(p t+(if P t then 0 else p t))/2 := by
           apply Finset.sum_le_sum
           intro t _
           by_cases h : P t
           · simp only [u,h,ite_true,add_zero]
             exact (mul_le_mul_of_nonneg_left he (hp t)).trans_eq (by ring)
           · simp [u,h]
         _ ≤ 1-δ/2 := by
           rw [←Finset.sum_div,Finset.sum_add_distrib]
           linarith only [hm,hshort]
         _ ≤ _ := by linarith only [Real.add_one_le_exp (-δ/2)]
  have hword (w : Fin j → α) : ∏ i,(p (w i)*Real.exp (-u (w i))) =
      (∏ i,p (w i))*Real.exp (-letterCount P w) := by
    rw [Finset.prod_mul_distrib,←Real.exp_sum,Finset.sum_neg_distrib]
    rfl
  have htilt := calc
    (∑ w : Fin j → α, if letterCount P w ≤ δ*j/4 then ∏ i,p (w i) else 0)*Real.exp (-(δ*j/4))
        ≤ ∑ w : Fin j → α, ∏ i,(p (w i)*Real.exp (-u (w i))) := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro w _
          rw [hword]
          split_ifs with hw
          · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hw))
              (Finset.prod_nonneg fun i _ => hp _)
          · simp only [zero_mul]; exact mul_nonneg (Finset.prod_nonneg fun i _ => hp _) (Real.exp_pos _).le
    _ = (∑ t,p t*Real.exp (-u t))^j := (Fintype.sum_pow (fun t => p t*Real.exp (-u t)) j).symm
    _ ≤ (Real.exp (-δ/2))^j := pow_le_pow_left₀
      (Finset.sum_nonneg fun t _ => mul_nonneg (hp t) (Real.exp_pos _).le) hmg j
  apply (le_div_iff₀ (Real.exp_pos _)).mpr htilt |>.trans_eq
  rw [←Real.exp_nat_mul,←Real.exp_sub]
  congr 1
  ring

/-- The upper count tail for any designated letters, at any polynomial
failure exponent. The reference mass may be any upper bound on their
unnormalized squared coefficient mass. -/
theorem many_letters_mass {α : Type*} [Fintype α] (p : α → ℝ) (P : α → Prop)
    {z : ℝ} (hp : ∀ t, 0≤ p t) (hm : ∑ t,p t ≤ 1)
    (hmark : (∑ t, if P t then p t else 0) ≤ z) {d : ℕ} (hd : 0< d) (j N : ℕ) :
    (∑ w : Fin j → α, if 2*z*j+(N:ℝ)*Real.log d ≤ letterCount P w then ∏ i,p (w i) else 0) ≤
      1/(d:ℝ)^N := by
  let u := fun t => if P t then (1:ℝ) else 0
  let b := 2*z*j+(N:ℝ)*Real.log d
  have hmg : ∑ t,p t*Real.exp (u t) ≤ Real.exp (2*z) := by
    calc _ ≤ ∑ t,(p t + 2*(if P t then p t else 0)) := by
           apply Finset.sum_le_sum
           intro t _
           by_cases h : P t
           · simp only [u,h,ite_true]
             exact (mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (hp t)).trans_eq (by ring)
           · simp [u,h]
         _ ≤ 1+2*z := by
           rw [Finset.sum_add_distrib,←Finset.mul_sum]
           linarith only [hm,hmark]
         _ ≤ _ := by linarith only [Real.add_one_le_exp (2*z)]
  have hprod (w : Fin j → α) : ∏ i,(p (w i)*Real.exp (u (w i))) =
      (∏ i,p (w i))*Real.exp (letterCount P w) := by rw [Finset.prod_mul_distrib,←Real.exp_sum]; rfl
  have htilt := calc
    (∑ w : Fin j → α, if b ≤ letterCount P w then ∏ i,p (w i) else 0)*Real.exp b
        ≤ ∑ w : Fin j → α, ∏ i,(p (w i)*Real.exp (u (w i))) := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro w _
          rw [hprod]
          split_ifs with hw
          · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw) (Finset.prod_nonneg fun i _ => hp _)
          · simp only [zero_mul]; exact mul_nonneg (Finset.prod_nonneg fun i _ => hp _) (Real.exp_pos _).le
    _ = (∑ t,p t*Real.exp (u t))^j := (Fintype.sum_pow (fun t => p t*Real.exp (u t)) j).symm
    _ ≤ (Real.exp (2*z))^j := pow_le_pow_left₀
      (Finset.sum_nonneg fun t _ => mul_nonneg (hp t) (Real.exp_pos _).le) hmg j
  apply (le_div_iff₀ (Real.exp_pos _)).mpr htilt |>.trans_eq
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  rw [←Real.exp_nat_mul,←Real.exp_sub,show (j:ℝ)*(2*z)-b=Real.log d*(-(N:ℝ)) by dsimp [b]; ring,
    ←Real.rpow_def_of_pos hd0,Real.rpow_neg hd0.le,Real.rpow_natCast,one_div]

private abbrev Word (f : DerivationTree →₀ ℝ) (j : ℕ) := Fin j → f.support

/-- The signed low-frequency component keeps tails with at most a quarter
of the guaranteed above-cutoff frequency. -/
def fewLong {f : DerivationTree →₀ ℝ} {j : ℕ} (T : ℕ) (δ : ℝ) (w : Word f j) : Prop :=
  letterCount (fun t : f.support => T< t.val.cost) w ≤ δ*j/4

private theorem short_mass_eq (γ : ℝ) (f : DerivationTree →₀ ℝ) (T : ℕ) :
    (∑ t : f.support, if T< t.val.cost then 0 else γ^t.val.cost*(f t.val)^2) =
      orderedMass γ (shortInput T f) := by
  rw [Finset.sum_coe_sort f.support (fun t => if T< t.cost then 0 else γ^t.cost*(f t)^2)]
  simp only [orderedMass,shortInput,Finsupp.support_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t.cost≤ T <;> simp_all

private theorem mass_prepend {α : Type*} [Fintype α] (p : α → ℝ) {j : ℕ}
    (P : (Fin j → α) → Prop) :
    (∑ w : Fin (j+1) → α, if P (fun i => w i.succ) then ∏ i,p (w i) else 0) =
      (∑ t,p t)*(∑ w : Fin j → α, if P w then ∏ i,p (w i) else 0) := by
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => α))]
  simp only [Fintype.sum_prod_type,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp

private theorem mass_mono {α : Type*} [Fintype α] {P Q : α → Prop} (w : α → ℝ)
    (hw : ∀ x,0≤ w x) (hPQ : ∀ x,P x → Q x) :
    (∑ x, if P x then w x else 0) ≤ ∑ x, if Q x then w x else 0 := by
  apply Finset.sum_le_sum
  intro x _
  by_cases h : P x
  · simp only [h,hPQ x h,ite_true,le_refl]
  · by_cases h' : Q x <;> simp [h,h',hw]

/-- Finite-dimensional mass estimate at any prescribed polynomial rate. -/
theorem few_long_mass {d j T N : ℕ} (hd : 0< d) {γ δ : ℝ} (hg : 0≤γ)
    (f : DerivationTree →₀ ℝ) (hV : orderedMass γ f ≤ 1)
    (hgap : orderedMass γ (shortInput T f) ≤ 1-δ) (hsize : 4*(N:ℝ)*Real.log d ≤ δ*j) :
    (∑ w : Word f j, if fewLong T δ w then ∏ i,γ^(w i).val.cost*(f (w i).val)^2 else 0) ≤ 1/(d:ℝ)^N := by
  let p := fun t : f.support => γ^t.val.cost*(f t.val)^2
  let L := fun t : f.support => T< t.val.cost
  have hp (t) : 0≤ p t := mul_nonneg (pow_nonneg hg _) (sq_nonneg _)
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hm : ∑ t,p t ≤ 1 := (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)).le.trans hV
  have hg' : (∑ t, @ite ℝ (L t) (Classical.propDecidable _) 0 (p t)) ≤ 1-δ := by
    apply le_trans _ ((short_mass_eq γ f T).le.trans hgap)
    apply Finset.sum_le_sum
    intro t _
    by_cases h : T< t.val.cost <;> simp [L,p,h]
  apply (few_letters_mass p L hp hm hg' j).trans
  calc _ ≤ Real.exp (Real.log d * (-(N:ℝ))) := Real.exp_le_exp.mpr (by linarith only [hsize])
       _ = _ := by rw [←Real.rpow_def_of_pos hd0,Real.rpow_neg hd0.le,Real.rpow_natCast,one_div]

/-- A rare selection of tail words remains rare when an extra, unrestricted
head is attached. Both operator bounds allow further deterministic selection. -/
theorem selected_tail_failure {d m j : ℕ} (hd : 0< d) (hj : 0< j) {γ : ℝ} (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (proper : ∀ t ∈ f.support,Cactus.Proper t) (hV : orderedMass γ f ≤ 1)
    (L P : Word f j → Prop) (Q : Word f (j+1) → Prop)
    (hE : (∑ w : Word f j, if L w then ∏ i,γ^(w i).val.cost*(f (w i).val)^2 else 0) ≤ 1/(d:ℝ)^80)
    (hP : ∀ w,P w → L w) (hQ : ∀ w,Q w → L (fun i => w i.succ)) :
    let μ := gaussianSample d m
    μ {v | 1/(d:ℝ)^20 < ‖selectedWords f P v‖} ≤ ENNReal.ofReal (2/(d:ℝ)^39) ∧
    μ {v | 1/(d:ℝ)^20 < ‖selectedWords f Q v‖} ≤ ENNReal.ofReal (2/(d:ℝ)^39) := by
  let p := fun t : f.support => γ^t.val.cost*(f t.val)^2
  have hp (t) : 0≤ p t := mul_nonneg (pow_nonneg hg _) (sq_nonneg _)
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hm : ∑ t,p t ≤ 1 := (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)).le.trans hV
  have hb (n : ℕ) (hn : 0< n) (F : Word f n → Prop)
      (hmass : (∑ w : Word f n, if F w then ∏ i,p (w i) else 0) ≤ 1/(d:ℝ)^80) :
      gaussianSample d m {v | 1/(d:ℝ)^20 < ‖selectedWords f F v‖} ≤ ENNReal.ofReal (2/(d:ℝ)^39) := by
    apply (selected_failure hd hn hg hcal f proper F hmass (r:=1/(d:ℝ)^20) (by positivity)).trans
    apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by field_simp)
  constructor
  · apply hb _ hj
    exact (mass_mono _ (fun w => Finset.prod_nonneg (fun i _ => hp (w i))) hP).trans hE
  · apply hb _ (Nat.succ_pos j)
    apply (mass_mono _ (fun w => Finset.prod_nonneg (fun i _ => hp (w i))) hQ).trans
    rw [mass_prepend p L]
    exact (mul_le_mul hm hE (Finset.sum_nonneg (fun w _ => by split_ifs <;>
      first | exact le_rfl | exact Finset.prod_nonneg fun i _ => hp _)) zero_le_one).trans_eq (one_mul _)

end EllipsoidFitting.Roadmap.HorizontalTasks

end

/-! ## `critical_remainder_first_matched` -/

section

/-! # Exact agreement of the two remainders at the first locations

Every supported letter costs at most the retained size cutoff. Up to 3840
letters its full cost fits the additive part of the matched tail budget.
-/

open Filter Topology Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortTrees OriginalEstimatesProof

open EllipsoidFitting.Roadmap.HorizontalTasks (cappedWord overBudget)
open private secondCostBound from roadmap.critical_remainder_word_mass

/-- At the first 3840 locations the matched and original signed remainders
agree sample by sample for either witness coefficient schedule. -/
theorem matchedRemainder_eq_remaining_initial {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (b : ℕ → ℕ → ℝ) {s : ℕ} (hs : s ≤ 3840) {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    let f := retainedWith ε b (witness hε hu).size d
    matchedRemainder ε f s v = remainingLowCollision ε f s v := by
  intro f
  let K := degree ε d
  let B := (witnessCutoff+1)*(K:ℝ)
  have hb : 0 ≤ B := mul_nonneg (by linarith only [witnessCutoff_pos]) (Nat.cast_nonneg _)
  have hletter (t : f.support) : (t.val.cost : ℝ) ≤ B :=
    (Nat.cast_le.mpr (retained_support_cost _ _ _ _ _ t.property)).trans (witness_size_le hε hu d)
  have hfit {j : ℕ} (hj : j ≤ 3840) (w : Fin j → f.support) :
      (∑ i, ((w i).val.cost:ℝ)) ≤ wordCostBudget ε d j := by
    have hsum := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hletter (w i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    have hc : (j:ℝ) ≤ 3840 := by exact_mod_cast hj
    apply hsum.trans ((mul_le_mul_of_nonneg_right hc hb).trans ?_)
    unfold wordCostBudget
    rw [mul_assoc (3840:ℝ)]
    exact le_add_of_nonneg_left (by unfold secondCostBound; positivity)
  have hlin {j : ℕ} (hj : j ≤ 3840) :
      linearCostLevel ε f j v = shortLevel f (cappedTree ε d) j v := by
    by_cases h : j=0
    · simp [linearCostLevel,shortLevel,h]
    simp only [linearCostLevel,shortLevel,h,ite_false,selectedWords]
    apply Finset.sum_congr rfl
    intro w _
    simp [cappedWord,overBudget,not_lt_of_ge (hfit hj w)]
  have hforward : matchedForward ε f s v = shortLevel f (cappedTree ε d) (s+1) v := by
    simp only [matchedForward,shortLevel,Nat.succ_ne_zero,ite_false,selectedWords]
    apply Finset.sum_congr rfl
    intro w _
    simp [matchedForwardWord,hfit hs (fun i => w i.succ)]
  unfold matchedRemainder remainingLowCollision shortCollision
  rw [hlin hs,hforward,hlin (by omega : s-1 ≤ 3840)]

/-- The actual entrywise mean of the matched first remainder on the original
sample is the matrix controlled by the calibrated inverse-dimension bound. -/
theorem matchedRemainder_first_mean {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (b : ℕ → ℕ → ℝ) (d m : ℕ) :
    let f := retainedWith ε b (witness hε hu).size d
    (Matrix.of fun i j => ∫ v : Fin m → Fin d → ℝ, matchedRemainder ε f 1 v i j ∂gaussianSample d m) =
      firstRemainderMean ε f d m := by
  intro f
  ext i j
  exact integral_congr_ae (Eventually.of_forall fun v => congrFun (congrFun
    (matchedRemainder_eq_remaining_initial hε hu b (by decide : 1 ≤ 3840) v) i) j)

/-- The deterministic part of the matched first remainder fits the centered
tail radius on both calibrated schedules. -/
theorem calibrated_matched_first_mean_fits {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b S d
      ‖(Matrix.of fun i j => ∫ v : Fin (m d) → Fin d → ℝ,
        matchedRemainder ε f 1 v i j ∂gaussianSample d (m d))‖ ≤ (d:ℝ)^(-(1/2:ℝ)+ε/8)/128 := by
  intro S
  filter_upwards [calibrated_first_remainder_mean_fits_fixed hε hu hs fam 128 (by norm_num)] with d h
  exact (congrArg (fun A : Mat d => ‖A‖) (matchedRemainder_first_mean hε hu b d (m d))).le.trans h

end EllipsoidFitting.Roadmap.HorizontalTasks

end

/-! ## `critical_fluctuation_first_operator` -/

section

/-! # Operator estimate for the first centered backtracking sector

The genuine centered backtracks are diagonal. The calibrated second-moment
bound on each entry therefore yields an inverse-dimension squared operator
estimate for their capped-minus-short difference on the original sample.
-/

open Filter Topology Matrix MeasureTheory
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Graph.HorizontalJoin Graph.HorizontalJoin.ShortTrees
  Graph.OriginalEstimatesProof Graph.OriginalEstimatesProof.ActualMixedCollision
  Graph.ProperRecursion HorizontalTasks Quantitative Quantitative.polynomialWitness

/-- The random backtracking part of the matched first fluctuation on the
locations where the short-sector subtraction is active. -/
noncomputable def backtrackDifference {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  centeredBacktrackLevel (f.filter (cappedTree ε d)) 1 v -
    centeredBacktrackLevel (ShortCollision.shortInput (ShortCollision.markedTreeCutoff (ε/16) d) f) 1 v

theorem backtrack_off {d m : ℕ} (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ)
    {i j : Fin d} (hij : i≠j) : centeredBacktrackLevel f 1 v i j = 0 := by
  simp only [centeredBacktrackLevel,terminalWordSum,Matrix.sum_apply,Matrix.smul_apply,
    centeredBacktrackMatrix_entry,hij,ite_false,smul_zero,Finset.sum_const_zero]

theorem backtrack_poly {d m : ℕ} (f : DerivationTree →₀ ℝ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredBacktrackLevel f 1 v i j) :=
  randomCollisionLevel_isPolyFn (n:=0) f true i j

private theorem diagonal_energy {d m : ℕ} (A : (Fin m → Fin d → ℝ) → Mat d)
    (ho : ∀ v i j, i≠j → A v i j=0) (hp : ∀ i j, IsPolyFn (fun v => A v i j)) :
    (∫ v, frobInner (A v) (A v) ∂gaussianSample d m) =
      ∑ i, ∫ v,(A v i i)^2 ∂gaussianSample d m := by
  have he (v) : frobInner (A v) (A v) = ∑ i,(A v i i)^2 := by
    rw [frobInner_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ hji; rw [ho v i j (Ne.symm hji),mul_zero]
    · simp
  simp_rw [he]
  exact integral_finsetSum _ (fun i _ => ((hp i i).pow 2).integrable)

private theorem difference_poly {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => backtrackDifference ε f v i j) := by
  let g := f.filter (cappedTree ε d)
  let h := ShortCollision.shortInput (ShortCollision.markedTreeCutoff (ε/16) d) f
  simpa only [backtrackDifference,g,h,Matrix.sub_apply,neg_one_mul,sub_eq_add_neg] using
    (backtrack_poly (m:=m) g i j).add ((backtrack_poly h i j).smul (-1))

private theorem difference_off {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i≠j) : backtrackDifference ε f v i j=0 := by
  simp only [backtrackDifference,Matrix.sub_apply,backtrack_off _ _ hij,sub_self]

/-- Full-size signed centered backtracks have squared Frobenius energy
O(d/m). This includes exactly the two filters in the first remainder. -/
theorem calibrated_backtrack_difference_energy {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, let A := @backtrackDifference d (m d) ε (retainedWith ε b S d)
      (∫ v, frobInner (A v) (A v) ∂gaussianSample d (m d)) ≤ (4*1248*300000000)*d/(m d:ℝ) := by
  intro S
  filter_upwards [calibrated_filtered_backtrack_second hε hu hs fam] with d h
  let f := retainedWith ε b S d
  let P := cappedTree ε d
  let Q := fun t : DerivationTree => t.cost ≤ ShortCollision.markedTreeCutoff (ε/16) d
  let B := fun (T : DerivationTree → Prop) (v : Fin (m d) → Fin d → ℝ) => centeredBacktrackLevel (f.filter T) 1 v
  let A := @backtrackDifference d (m d) ε f
  let M := (1248*300000000)/(m d:ℝ)
  have hcap (v : Fin (m d) → Fin d → ℝ) :
      centeredBacktrackLevel (f.filter (cappedTree ε d)) 1 v = B P v := by
    congr 2
  have hfilt : ShortCollision.shortInput (ShortCollision.markedTreeCutoff (ε/16) d) f = f.filter Q := by
    ext t
    by_cases h : Q t <;> simp [ShortCollision.shortInput,Q] at h ⊢
  have hshort (v : Fin (m d) → Fin d → ℝ) :
      centeredBacktrackLevel (ShortCollision.shortInput (ShortCollision.markedTreeCutoff (ε/16) d) f) 1 v = B Q v := by
    unfold B
    congr 2
    convert hfilt using 1
    ext t; by_cases h : Q t <;> simp [h]
  have hv (i : Fin d) : (∫ v, (A v i i)^2 ∂gaussianSample d (m d)) ≤ 4*M := by
    have hi (T) := ((backtrack_poly (m:=m d) (f.filter T) i i).pow 2).integrable
    calc _ ≤ ∫ v, 2*((B P v i i)^2+(B Q v i i)^2) ∂gaussianSample d (m d) :=
           integral_mono (((difference_poly ε f i i).pow 2).integrable) (((hi P).fun_add (hi Q)).const_mul 2) fun v => by
             rw [backtrackDifference,Matrix.sub_apply,hshort,hcap]
             change (B P v i i - B Q v i i)^2 ≤ _
             nlinarith only [sq_nonneg (B P v i i + B Q v i i)]
         _ ≤ _ := by
           rw [integral_const_mul,integral_add (hi P) (hi Q)]
           have hP : (∫ v,(B P v i i)^2 ∂gaussianSample d (m d)) ≤ M := h P i
           have hQ : (∫ v,(B Q v i i)^2 ∂gaussianSample d (m d)) ≤ M := h Q i
           linarith only [hP,hQ]
  change (∫ v, frobInner (A v) (A v) ∂gaussianSample d (m d)) ≤ _
  rw [diagonal_energy A (difference_off ε f) (difference_poly ε f)]
  apply (Finset.sum_le_sum fun i _ => hv i).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,M]
  ring

/-- The difference of the actual centered backtracks clears the critical
operator scale in probability for every positive slack. -/
theorem calibrated_backtrack_difference_tail {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (η : ℝ) (H : ℝ) (hH : 0 < H) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, let A := @backtrackDifference d (m d) ε (retainedWith ε b S d)
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/H < ‖A v‖} ≤
        ENNReal.ofReal ((32*1248*300000000)*H^2*(d:ℝ)^(-2*η)) := by
  intro S
  have hadm : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  filter_upwards [calibrated_backtrack_difference_energy hε hu hs fam,feedback_dimensions hadm,
      eventually_ge_atTop (1:ℕ)] with d hE hdims hd
  let f := retainedWith ε b S d
  let A := @backtrackDifference d (m d) ε f
  let r := (d:ℝ)^(-(1/2:ℝ)+η)/H
  let μ := gaussianSample d (m d)
  have hμ : Integrable (fun v => frobInner (A v) (A v)) μ := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ((difference_poly ε f i j).pow 2).integrable)
  have hpos : (0:ℝ) < d := by exact_mod_cast hd
  have hm : (0:ℝ) < m d := by exact_mod_cast hdims.2.2
  have hr : 0 < r := div_pos (Real.rpow_pos_of_pos hpos _) hH
  have hh := (hμ.div_const (r^2)).measure_le_integral (Eventually.of_forall fun v =>
    div_nonneg (frobInner_self_nonneg _) (sq_nonneg _)) (s:={v | r < ‖A v‖}) (fun v hv => by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    rw [one_mul]
    exact (pow_le_pow_left₀ hr.le hv.le 2).trans (opNorm_sq_le_frobInner _))
  rw [integral_div] at hh
  apply hh.trans (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hE (sq_nonneg r)).trans ?_))
  have hbound : (4*1248*300000000:ℝ)*d/(m d:ℝ) ≤ (32*1248*300000000:ℝ)/d := by
    rw [div_le_div_iff₀ hm hpos]
    nlinarith only [hdims.1]
  apply (div_le_div_of_nonneg_right hbound (sq_nonneg r)).trans_eq
  have hpow : (d:ℝ)^(-2*η) * ((d:ℝ)^(-(1/2:ℝ)+η))^2 * (d:ℝ) = 1 := by
    rw [←Real.rpow_mul_natCast hpos.le,←Real.rpow_add hpos,
      show (-2*η)+(-(1/2:ℝ)+η)*↑(2:ℕ) = -1 by push_cast; ring,Real.rpow_neg_one,
      inv_mul_cancel₀ hpos.ne']
  have hx := Real.rpow_pos_of_pos hpos (-(1/2:ℝ)+η)
  let x := (d:ℝ)^(-(1/2:ℝ)+η)
  let y := (d:ℝ)^(-2*η)
  change y * x^2 * (d:ℝ)=1 at hpow
  change (32*1248*300000000:ℝ)/d/(x/H)^2 = (32*1248*300000000:ℝ)*H^2*y
  rw [div_pow,div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
  apply (div_eq_iff (ne_of_gt (mul_pos hpos (sq_pos_of_pos hx)))).2
  linear_combination -(32*1248*300000000)*H^2*hpow

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_fluctuation_first_high_tail` -/

section

/-! # Twelfth moments at the calibrated first-collision operator scale

The centered backtrack at location one is diagonal. The union over physical
endpoints costs one dimension. The tree cutoff grows at most as the sixth
root of dimension, and the number of sampled Gaussian rows is quadratic.
Retaining the exact degree exponent gives an inverse-square tail even at
radius proportional to the inverse seven-twelfths power of dimension.
-/

open Filter Topology Matrix MeasureTheory
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Graph.HorizontalJoin Graph.HorizontalJoin.ShortTrees
  Graph.OriginalEstimatesProof Graph.ProperRecursion HorizontalTasks Quantitative Quantitative.polynomialWitness
open EllipsoidFitting.Roadmap.FirstFluctuation (backtrack_off backtrack_poly)

/-- A twelfth moment on each diagonal controls the full first-location
centered backtrack, for any signed input and every positive radius. -/
theorem filtered_backtrack_operator_twelfth {d m : ℕ} (f : DerivationTree →₀ ℝ)
    {U r : ℝ} (hU : 0≤ U) (hr : 0< r)
    (h : ∀ i : Fin d, (∫ v : Fin m → Fin d → ℝ,
      (centeredBacktrackLevel f 1 v i i)^12 ∂gaussianSample d m) ≤ U) :
    gaussianSample d m {v | r < ‖centeredBacktrackLevel f 1 v‖} ≤ ENNReal.ofReal ((d:ℝ)*U/r^12) := by
  let μ := gaussianSample d m
  let F := centeredBacktrackLevel (d:=d) (m:=m) f 1
  let E (i : Fin d) := {v | r < |F v i i|}
  have hdiag (v) : F v = Matrix.diagonal (fun i => F v i i) := by
    ext i j
    by_cases hij : i=j
    · subst j; simp
    · simp [Matrix.diagonal_apply_ne _ hij, F, backtrack_off f v hij]
  have he (i : Fin d) : μ (E i) ≤ ENNReal.ofReal (U/r^12) := by
    apply GaussianPairCollisionProbability.nonnegative_moment_tail_le μ (fun v => |F v i i|)
      (fun _ => abs_nonneg _) 12 _ r U hr _
    · simpa only [Even.pow_abs (by decide : Even 12)] using ((backtrack_poly f i i).pow 12).integrable
    · simpa only [Even.pow_abs (by decide : Even 12)] using h i
  apply (measure_mono (t:=⋃ i ∈ (Finset.univ : Finset (Fin d)), E i) ?_).trans
    ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (fun i _ => he i)).trans ?_))
  · intro v hv
    by_contra hn
    have hd (i : Fin d) : |F v i i| ≤ r := le_of_not_gt fun h =>
      hn (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨Finset.mem_univ _,h⟩⟩)
    have hn' := (pi_norm_le_iff_of_nonneg (x:=fun i => F v i i) hr.le).mpr
      (fun i => by simpa only [Real.norm_eq_abs] using hd i)
    change r < ‖F v‖ at hv
    rw [hdiag,Matrix.l2_opNorm_diagonal] at hv
    exact hv.not_ge hn'
  · rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => div_nonneg hU (by positivity)),
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by ring)

private theorem calibrated_twelfth_budget {ε C : ℝ} (hε : 0<ε) (hu : ε<1/2) (hC : 0≤ C)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let S := (witness hε hu).size d
      (d:ℝ)*(C*((S:ℝ)^2/(m d:ℝ))^6)/((d:ℝ)^(-(7/12:ℝ))/256)^12 ≤ 1/(32*(d:ℝ)^2) := by
  let B := 2*(witnessCutoff+1)
  let U := C*(8*B^2)^6*256^12
  have hB : 0≤ B := by dsimp [B]; linarith only [witnessCutoff_pos]
  have hadm : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hpow := (tendsto_rpow_atTop (show 0<4*ε by positivity)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [feedback_dimensions hadm,hpow.eventually_ge_atTop (32*U),
    eventually_ge_atTop (1:ℕ)] with d hdims hconst hd
  let S := (witness hε hu).size d
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hm : (0:ℝ) < m d := by exact_mod_cast hdims.2.2
  have hs : (S:ℝ) ≤ B*(d:ℝ)^exponent ε := by
    have hW : 0≤ witnessCutoff+1 := by linarith only [witnessCutoff_pos]
    apply (witness_size_le hε hu d).trans
    exact (mul_le_mul_of_nonneg_left (degree_bounds hu hd).2 hW).trans_eq (by dsimp [B]; ring)
  have hratio : (S:ℝ)^2 / (m d:ℝ) ≤ (8*B^2)*(d:ℝ)^(exponent ε*(2:ℕ)-2) := by
    calc _ ≤ (B*(d:ℝ)^exponent ε)^2/((d:ℝ)^2/8) :=
             div_le_div₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) hs _) (by positivity) hdims.1
         _ = _ := by
             rw [mul_pow,←Real.rpow_mul_natCast hd0.le,
               Real.rpow_sub hd0,Real.rpow_ofNat]
             ring
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 6) hC) hd0.le)
    (by positivity)).trans
  calc _ = U*(d:ℝ)^(-(2:ℝ)-4*ε) := by
          rw [div_pow,div_div_eq_mul_div,mul_pow,← Real.rpow_mul_natCast hd0.le,
            ← Real.rpow_mul_natCast hd0.le]
          have he : (d:ℝ)^(-(2:ℝ)-4*ε) = (d:ℝ)*((d:ℝ)^((exponent ε*(2:ℕ)-2)*(6:ℕ)))/((d:ℝ)^((-(7/12:ℝ))*(12:ℕ))) := by
            nth_rw 2 [←Real.rpow_one (d:ℝ)]
            rw [←Real.rpow_add hd0,←Real.rpow_sub hd0]
            congr 1
            unfold exponent
            push_cast
            ring
          rw [he]
          dsimp only [U]
          ring
       _ ≤ _ := by
          change 32*U≤(d:ℝ)^(4*ε) at hconst
          rw [Real.rpow_sub hd0,Real.rpow_neg hd0.le,Real.rpow_ofNat,←one_div]
          have hpos := Real.rpow_pos_of_pos hd0 (4*ε)
          rw [div_div,mul_div_assoc',mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
          exact (show U*(32*(d:ℝ)^2) = (32*U)*(d:ℝ)^2 by ring).le.trans
            ((mul_le_mul_of_nonneg_right hconst (sq_nonneg _)).trans_eq (by ring))

private theorem difference_event {Ω X : Type*} [SeminormedAddCommGroup X] (A B : Ω → X)
    {r t : ℝ} (ht : r+r ≤ t) :
    {v | t<‖A v-B v‖} ⊆ {v | r<‖A v‖} ∪ {v | r<‖B v‖} := by
  intro v hv
  by_contra hn
  have ha : ‖A v‖≤ r := le_of_not_gt fun h => hn (Or.inl h)
  have hb : ‖B v‖≤ r := le_of_not_gt fun h => hn (Or.inr h)
  try simp only [Set.mem_ofPred_eq] at hv
  exact hv.not_ge ((norm_sub_le _ _).trans ((add_le_add ha hb).trans ht))

private theorem backtrack_difference_bound {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    {r u t : ℝ} (ht : r+r ≤ t) (hu : 0≤ u)
    (h : ∀ P : DerivationTree → Prop, gaussianSample d m
      {v | r < ‖centeredBacktrackLevel (f.filter P) 1 v‖} ≤ ENNReal.ofReal u) :
    gaussianSample d m {v | t < ‖backtrackDifference ε f v‖} ≤ ENNReal.ofReal (u+u) := by
  let P := cappedTree ε d
  let Q := fun t : DerivationTree => t.cost ≤ ShortCollision.markedTreeCutoff (ε/16) d
  let X : (DerivationTree → Prop) → (Fin m → Fin d → ℝ) → Mat d :=
    fun R => centeredBacktrackLevel (f.filter R) 1
  have hQ : ShortCollision.shortInput (ShortCollision.markedTreeCutoff (ε/16) d) f = f.filter Q := by
    ext t
    simp only [ShortCollision.shortInput,Finsupp.filter_apply,Q]
  have hr (v : Fin m → Fin d → ℝ) : backtrackDifference ε f v = X P v - X Q v := by
    rw [backtrackDifference,hQ]
    dsimp only [X,P]
    congr 2
    ext t
    by_cases h : Q t <;> simp [h]
  simp_rw [hr]
  apply (measure_mono (difference_event (X P) (X Q) ht)).trans
    ((measure_union_le _ _).trans ((add_le_add (h P) (h Q)).trans_eq (ENNReal.ofReal_add hu hu).symm))

/-- On each calibrated family a uniform twelfth moment for filtered
diagonals gives the required inverse-square operator tail for the
capped-minus-short difference at the seven-twelfths radius. -/
theorem calibrated_backtrack_seven_twelfths_of_twelfth {ε C : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hC : 0≤ C) {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hmom : ∀ᶠ d : ℕ in atTop, ∀ (P : DerivationTree → Prop) (i : Fin d),
      (∫ v : Fin (m d) → Fin d → ℝ, (centeredBacktrackLevel
        ((retainedWith ε b (witness hε hu).size d).filter P) 1 v i i)^12 ∂gaussianSample d (m d)) ≤
          C*(((witness hε hu).size d:ℝ)^2/(m d:ℝ))^6) :
    ∀ᶠ d : ℕ in atTop, gaussianSample d (m d) {v | (d:ℝ)^(-(7/12:ℝ))/128 <
      ‖backtrackDifference ε (retainedWith ε b (witness hε hu).size d) v‖} ≤ ENNReal.ofReal (1/(16*(d:ℝ)^2)) := by
  filter_upwards [hmom,calibrated_twelfth_budget hε hu hC fam,eventually_ge_atTop (1:ℕ)] with d hm hbud hd
  let f := retainedWith ε b (witness hε hu).size d
  let S := (witness hε hu).size d
  let μ := gaussianSample d (m d)
  let r := (d:ℝ)^(-(7/12:ℝ))/256
  let E (P : DerivationTree → Prop) := {v : Fin (m d) → Fin d → ℝ | r < ‖centeredBacktrackLevel (f.filter P) 1 v‖}
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have he (P : DerivationTree → Prop) : μ (E P) ≤ ENNReal.ofReal (1/(32*(d:ℝ)^2)) := by
    apply (filtered_backtrack_operator_twelfth (f.filter P) (mul_nonneg hC (by positivity))
      (by dsimp [r]; positivity : 0< r) (hm P)).trans (ENNReal.ofReal_le_ofReal hbud)
  have hrad : r+r ≤ (d:ℝ)^(-(7/12:ℝ))/128 := by
    dsimp only [r]
    exact le_of_eq (by ring)
  apply (backtrack_difference_bound ε f hrad (by positivity : 0≤1/(32*(d:ℝ)^2)) he).trans
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

/-- On each calibrated family a uniform twelfth moment for filtered
diagonals gives the required inverse-square operator tail for the
capped-minus-short difference. This also covers zero exponent slack. -/
theorem calibrated_backtrack_high_tail_of_twelfth {ε η C : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hη : 0≤η) (hC : 0≤ C) {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hmom : ∀ᶠ d : ℕ in atTop, ∀ (P : DerivationTree → Prop) (i : Fin d),
      (∫ v : Fin (m d) → Fin d → ℝ, (centeredBacktrackLevel
        ((retainedWith ε b (witness hε hu).size d).filter P) 1 v i i)^12 ∂gaussianSample d (m d)) ≤
          C*(((witness hε hu).size d:ℝ)^2/(m d:ℝ))^6) :
    ∀ᶠ d : ℕ in atTop, gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/128 <
      ‖backtrackDifference ε (retainedWith ε b (witness hε hu).size d) v‖} ≤ ENNReal.ofReal (1/(16*(d:ℝ)^2)) := by
  filter_upwards [calibrated_backtrack_seven_twelfths_of_twelfth hε hu hC fam hmom,
    eventually_ge_atTop (1:ℕ)] with d hh hd
  apply le_trans _ hh
  apply measure_mono
  intro v hv
  have h := Real.rpow_le_rpow_of_exponent_le (show 1≤(d:ℝ) by exact_mod_cast hd)
    (show -(7/12:ℝ)≤ -(1/2:ℝ)+η by linarith)
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤128)).trans_lt hv

/-- The actual centered first-location backtracks on the two witness
schedules satisfy an inverse-square exceptional probability at radius
`d^(-7/12)/128`, with their full tree-size budget. -/
theorem calibrated_backtrack_seven_twelfths {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, gaussianSample d (m d) {v | (d:ℝ)^(-(7/12:ℝ))/128 <
      ‖backtrackDifference ε (retainedWith ε b (witness hε hu).size d) v‖} ≤
        ENNReal.ofReal (1/(16*(d:ℝ)^2)) := by
  obtain ⟨C,hC,ht⟩ := rootedSquare_twelfth
  exact calibrated_backtrack_seven_twelfths_of_twelfth hε hu hC.le fam
    (calibrated_filtered_twelfth_of_root hε hu hs fam hC.le ht)

/-- The centered backtracks clear the first collision's critical budget
for any nonnegative exponent slack. -/
theorem calibrated_backtrack_high_tail {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4) (hη : 0≤η)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/128 <
      ‖backtrackDifference ε (retainedWith ε b (witness hε hu).size d) v‖} ≤
        ENNReal.ofReal (1/(16*(d:ℝ)^2)) := by
  obtain ⟨C,hC,ht⟩ := rootedSquare_twelfth
  exact calibrated_backtrack_high_tail_of_twelfth hε hu hη hC.le fam
    (calibrated_filtered_twelfth_of_root hε hu hs fam hC.le ht)

/-- A size-independent diagonal moment reaches the inverse three-quarters
operator radius, up to one fixed constant. The bound is uniform in both
filters and uses no independence between them. -/
theorem calibrated_backtrack_three_quarters_of_twelfth {ε C : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hC : 0≤ C) {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hmom : ∀ᶠ d : ℕ in atTop, ∀ (P : DerivationTree → Prop) (i : Fin d),
      (∫ v : Fin (m d) → Fin d → ℝ, (centeredBacktrackLevel
        ((retainedWith ε b (witness hε hu).size d).filter P) 1 v i i)^12 ∂gaussianSample d (m d)) ≤
          C/(m d:ℝ)^6) :
    ∃ B : ℝ, 0< B ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | B*(d:ℝ)^(-(3/4:ℝ)) <
        ‖backtrackDifference ε (retainedWith ε b (witness hε hu).size d) v‖} ≤
          ENNReal.ofReal (1/(16*(d:ℝ)^2)) := by
  let K := 1+32*C*8^6
  have hK : 1≤ K := by dsimp [K]; linarith
  have hK0 := zero_lt_one.trans_le hK
  have hadm : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [hmom,feedback_dimensions hadm,eventually_ge_atTop (1:ℕ)] with d h hdims hd
  let f := retainedWith ε b (witness hε hu).size d
  let r := K*(d:ℝ)^(-(3/4:ℝ))
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hm : (0:ℝ) < m d := by exact_mod_cast hdims.2.2
  have hr : 0< r := by dsimp [r]; positivity
  have hpow : ((d:ℝ)^(-(3/4:ℝ)))^12 = 1/(d:ℝ)^9 := by
    rw [←Real.rpow_mul_natCast hd0.le,show -(3/4:ℝ)*(12:ℕ) = -(9:ℝ) by norm_num,
      Real.rpow_neg hd0.le,Real.rpow_ofNat,one_div]
  have hsmall : 32*(C*8^6) ≤ K^12 := by
    apply le_trans _ (le_self_pow₀ hK (by decide : 12≠0))
    dsimp [K]
    linarith
  have hbudget : (d:ℝ)*(C/(m d:ℝ)^6)/r^12 ≤ 1/(32*(d:ℝ)^2) := by
    have hM := div_le_div_of_nonneg_left hC (by positivity : 0<((d:ℝ)^2/8)^6)
      (pow_le_pow_left₀ (by positivity) hdims.1 6)
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM hd0.le) (pow_nonneg hr.le 12)).trans
    calc _ = (C*8^6/K^12)/(d:ℝ)^2 := by
             dsimp only [r]
             rw [mul_pow,hpow]
             field_simp
         _ ≤ _ := by
             have hle := (div_le_div_iff₀ (pow_pos hK0 12) (by norm_num : (0:ℝ)<32)).mpr
               (show C*8^6*32≤1*K^12 by linarith only [hsmall])
             exact (div_le_div_of_nonneg_right hle (sq_nonneg _)).trans_eq (by ring)
  have hb (P : DerivationTree → Prop) : gaussianSample d (m d)
      {v | r<‖centeredBacktrackLevel (f.filter P) 1 v‖} ≤ ENNReal.ofReal (1/(32*(d:ℝ)^2)) :=
    (filtered_backtrack_operator_twelfth (f.filter P) (div_nonneg hC (by positivity)) hr (h P)).trans
      (ENNReal.ofReal_le_ofReal hbudget)
  apply (backtrack_difference_bound ε f (show r+r ≤ 2*K*(d:ℝ)^(-(3/4:ℝ)) by dsimp only [r]; linarith)
    (by positivity : 0≤1/(32*(d:ℝ)^2)) hb).trans
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

/-- The full-tree centered backtracks themselves have inverse-square
exceptional probability at the inverse three-quarters radius on either
calibrated witness. The constant is independent of dimension. -/
theorem calibrated_backtrack_three_quarters {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ B : ℝ, 0< B ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | B*(d:ℝ)^(-(3/4:ℝ)) <
        ‖backtrackDifference ε (retainedWith ε b (witness hε hu).size d) v‖} ≤
          ENNReal.ofReal (1/(16*(d:ℝ)^2)) := by
  obtain ⟨C,hC,ht⟩ := rootedSquare_twelfth
  exact calibrated_backtrack_three_quarters_of_twelfth hε hu (by positivity : 0≤(300000000:ℝ)^12*C) fam
    (calibrated_cost_weighted_twelfth_of_root hε hu hs fam hC.le ht)

end EllipsoidFitting.Roadmap.FirstFluctuation

end
