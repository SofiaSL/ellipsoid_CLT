import roadmap.critical_first_excess_circle_count
import roadmap.critical_first_circle_window

/-! # Discounted column counts for the positive first excess

The ten square addresses at deficit five and nine additional powers of
total cost per unit of higher deficit suffice uniformly in the dimension.
Consequently the entire unsigned positive-excess test can be taken over
distinct column relations at each deficit. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape

private abbrev Positions := Fin (2*4*(0+2))

private theorem extensions_of_fixed_deficit (a : ℕ)
    (P : ∀ {ts : Positions → DerivationTree}, TraceOverlapPattern (Shapes ts) → Prop)
    (hW : ∀ {ts : Positions → DerivationTree} (p : TraceOverlapPattern (Shapes ts)), P p → Nonempty (OverlapWickWitness p))
    (hsmall : ∀ j : ℕ, ∃ H : ℕ, ∀ {f : DerivationTree →₀ ℝ} (w : Positions → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      (∀ p ∈ F, P p ∧ dimensionDeficit (fun i => (w i).val) p ≤ (5+j : ℕ)) →
      F.card ≤ H*(1+∑ i, (w i).val.cost)^(a+2*j)*(F.image TraceOverlapPattern.circle).card) :
    ∃ K : ℕ, ∀ (j : ℕ) {f : DerivationTree →₀ ℝ} (w : Positions → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      (∀ p ∈ F, P p ∧ dimensionDeficit (fun i => (w i).val) p ≤ (5+j : ℕ)) →
      let X := 1+∑ i, (w i).val.cost
      F.card ≤ K*X^a*(16^3*X^9)^j*(F.image TraceOverlapPattern.circle).card := by
  let k (j : ℕ) := (hsmall j).choose
  let K := max (16^36) ((Finset.range 40).sup k)
  refine ⟨K,?_⟩
  intro j f w F hF
  let X := 1+∑ i, (w i).val.cost
  have hX : 0 < X := Nat.add_pos_left (by decide) _
  change F.card ≤ K*X^a*(16^3*X^9)^j*_
  by_cases hj : j < 40
  · have h := (hsmall j).choose_spec w F hF
    change _ ≤ k j*X^(a+2*j)*_ at h
    apply h.trans
    apply Nat.mul_le_mul_right
    have hk : k j ≤ K := (Finset.le_sup (f:=k) (Finset.mem_range.mpr hj)).trans (le_max_right ..)
    calc
      _ ≤ K*X^(a+9*j) := Nat.mul_le_mul hk (Nat.pow_le_pow_right hX (by omega))
      _ = K*X^a*(X^9)^j := by rw [pow_add,pow_mul,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _)
  · have h := first_excess_patterns_le_uniform_circle_count (5+j) w F (fun p hp => ⟨hW p (hF p hp).1,(hF p hp).2⟩)
    change _ ≤ 16^(3*(5+j+7))*X^(8*(5+j))*_ at h
    apply h.trans (Nat.mul_le_mul_right _ ?_)
    have hpow := Nat.pow_le_pow_right hX (show 8*(5+j) ≤ a+9*j by omega)
    calc
      _ ≤ 16^(3*(5+j+7))*X^(a+9*j) := Nat.mul_le_mul_left _ hpow
      _ = 16^36*X^a*(16^3*X^9)^j := by
        rw [show 3*(5+j+7)=36+3*j by omega,pow_add,pow_mul,pow_add,pow_mul,mul_pow]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left ..))

/-- A single constant controls all strata. The geometric discount can pay
the nine powers of 1+R charged for each unit of deficit beyond five. -/
theorem first_excess_extensions_per_deficit :
    ∃ K : ℕ, ∀ (j : ℕ) {f : DerivationTree →₀ ℝ} (w : Positions → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      (∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ dimensionDeficit (fun i => (w i).val) p ≤ (5+j : ℕ)) →
      let X := 1+∑ i, (w i).val.cost
      F.card ≤ K*X^10*(16^3*X^9)^j*(F.image TraceOverlapPattern.circle).card := by
  apply extensions_of_fixed_deficit 10 (fun p => Nonempty (OverlapWickWitness p)) (fun _ h => h)
  intro j
  simpa only [Nat.mul_add] using first_excess_patterns_le_circle_count (5+j)

end EllipsoidFitting.Roadmap.ShortCollision

namespace EllipsoidFitting.Roadmap.ProfileEscape
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  ShortCollision HorizontalJoin ProperRecursion

private abbrev Positions := Fin (2*4*(0+2))

private noncomputable def excessGap (ts : Positions → DerivationTree) (p : TraceOverlapPattern (Shapes ts)) :=
  (dimensionDeficit ts p).toNat - 5

/-- The geometric factor on distinct column relations within one word. -/
noncomputable def firstExcessCircleRatio (d : ℕ) (ts : Positions → DerivationTree) : ℝ :=
  (2:ℝ)^78/d*(1+∑ i, ((ts i).cost:ℝ))^9

/-- Sum column relations separately by deficit, with the discount left after
paying for their possible row extensions. -/
noncomputable def firstExcessWordCircles (d : ℕ) (ts : Positions → DerivationTree)
    (F : Finset (TraceOverlapPattern (Shapes ts))) : ℝ :=
  ∑ j ∈ F.image (excessGap ts), (firstExcessCircleRatio d ts)^j *
    (((F.filter (fun p => excessGap ts p = j)).image TraceOverlapPattern.circle).card : ℝ)

private theorem word_count (P : ∀ {ts : Positions → DerivationTree}, TraceOverlapPattern (Shapes ts) → Prop) {a K : ℕ} (hK : ∀ (j : ℕ) {f : DerivationTree →₀ ℝ} (w : Positions → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      (∀ p ∈ F, P p ∧ dimensionDeficit (fun i => (w i).val) p ≤ (5+j : ℕ)) →
      let X := 1+∑ i, (w i).val.cost
      F.card ≤ K*X^a*(16^3*X^9)^j*(F.image TraceOverlapPattern.circle).card)
    {f : DerivationTree →₀ ℝ} (d : ℕ) (w : Positions → f.support)
    (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val))))
    (hF : ∀ p ∈ F, P p) :
    let ts := fun i => (w i).val
    ∑ p ∈ F, ((2:ℝ)^66/d)^(excessGap ts p) ≤
      K*(1+∑ i, ((ts i).cost:ℝ))^a*firstExcessWordCircles d ts F := by
  let ts := fun i => (w i).val
  let q := (2:ℝ)^66/d
  let X := 1+∑ i, ((ts i).cost:ℝ)
  have hm := Finset.sum_fiberwise_of_maps_to (s:=F) (t:=F.image (excessGap ts)) (g:=excessGap ts)
    (fun p hp => Finset.mem_image_of_mem _ hp) (fun p => q^(excessGap ts p))
  dsimp only
  rw [←hm,firstExcessWordCircles,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let G := F.filter (fun p => excessGap ts p = j)
  have hcount := hK j w G (fun p hp => by
    obtain ⟨hF',hg⟩ := Finset.mem_filter.mp hp
    exact ⟨hF p hF',by dsimp [excessGap] at hg; change dimensionDeficit ts p ≤ _; omega⟩)
  have hcast : (G.card:ℝ) ≤ K*X^a*((16:ℝ)^3*X^9)^j*(G.image TraceOverlapPattern.circle).card := by
    dsimp [X,ts]
    exact_mod_cast hcount
  change (∑ p ∈ G, q^(excessGap ts p)) ≤ K*X^a*(firstExcessCircleRatio d ts ^ j*(G.image TraceOverlapPattern.circle).card)
  calc
    _ = q^j*G.card := by
      calc _ = ∑ _ ∈ G, q^j := Finset.sum_congr rfl fun p hp => congrArg (q^·) (Finset.mem_filter.mp hp).2
           _ = _ := by simp [mul_comm]
    _ ≤ q^j*(K*X^a*((16:ℝ)^3*X^9)^j*(G.image TraceOverlapPattern.circle).card) :=
      mul_le_mul_of_nonneg_left hcast (by dsimp [q]; positivity)
    _ = _ := by
      have hr : firstExcessCircleRatio d ts = q*((16:ℝ)^3*X^9) := by
        change (2:ℝ)^78/d*X^9 = (2:ℝ)^66/d*(16^3*X^9)
        norm_num
        ring
      rw [hr,mul_pow]
      ring

/-- The residual positive-excess orbit weight with one entry for each column
relation at each deficit of the original word. -/
noncomputable def firstSelectedExcessCircleCount (d : ℕ) (f : DerivationTree →₀ ℝ)
    (P : FirstExcessSelector f) : ℝ :=
  ∑ w, let ts := fun i => (w i).val
       |∏ i, f (ts i)| / ((∏ i, (supportedIsoCount f (ts i):ℝ)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2)) *
         firstExcessWordCircles d ts (P w)

open private scheduled_cost from roadmap.critical_first_circle_window

private theorem calibrated_transfer_of_row_extensions (P : ∀ {ts : Positions → DerivationTree}, TraceOverlapPattern (Shapes ts) → Prop) (a : ℕ)
    (hExt : ∃ K : ℕ, ∀ (j : ℕ) {f : DerivationTree →₀ ℝ} (w : Positions → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      (∀ p ∈ F, P p ∧ dimensionDeficit (fun i => (w i).val) p ≤ (5+j : ℕ)) →
      let X := 1+∑ i, (w i).val.cost
      F.card ≤ K*X^a*(16^3*X^9)^j*(F.image TraceOverlapPattern.circle).card) {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ S : FirstExcessSelector f,
        (∀ w p, p ∈ S w → P p) →
        firstSelectedExcessCount d f S ≤ A*(d:ℝ)^((a:ℝ)*exponent ε)*firstSelectedExcessCircleCount d f S := by
  obtain ⟨K,hK⟩ := hExt
  obtain ⟨B,hB,hcost⟩ := scheduled_cost a hε hu fam
  refine ⟨K*B,mul_nonneg (Nat.cast_nonneg _) hB,?_⟩
  filter_upwards [hcost] with d hc f₀ f hf S hS
  unfold firstSelectedExcessCount firstSelectedExcessCircleCount
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  let ts := fun i => (w i).val
  let den := ((∏ i, (supportedIsoCount f (ts i):ℝ)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2))
  let coeff := |∏ i, f (ts i)| / den
  let G := firstExcessWordCircles d ts (S w)
  have ha : 0 ≤ coeff := by dsimp [coeff,den]; positivity
  have hG : 0 ≤ G := by
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg _ (Nat.cast_nonneg _)
    exact pow_nonneg (by dsimp [firstExcessCircleRatio]; positivity) _
  have hword := word_count P hK d w (S w) (hS w)
  have hbound := hc ts (fun i => hf (w i).property)
  change (1+∑ i, ((ts i).cost:ℝ))^a ≤ B*(d:ℝ)^((a:ℝ)*exponent ε) at hbound
  change coeff*_ ≤ (K*B*(d:ℝ)^((a:ℝ)*exponent ε))*(coeff*G)
  apply (mul_le_mul_of_nonneg_left hword ha).trans
  change coeff*(K*(1+∑ i, ((ts i).cost:ℝ))^a*G) ≤ _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg K)) hG) ha).trans_eq
  ring

/-- Uniformly on either calibrated sample, the positive-excess row extensions
cost at most ten powers of the actual tree scale, for every Wick-live selector. -/
theorem calibrated_first_excess_circle_transfer {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ P : FirstExcessSelector f,
        (∀ w p, p ∈ P w → Nonempty (OverlapWickWitness p)) →
        firstSelectedExcessCount d f P ≤ A*(d:ℝ)^(10*exponent ε)*firstSelectedExcessCircleCount d f P :=
  calibrated_transfer_of_row_extensions (fun p => Nonempty (OverlapWickWitness p)) 10
    first_excess_extensions_per_deficit hε hu fam

/-- On the whole retained support the remaining ratio is O(d^(9κ−1)).
This gives decay at every seven-fourths schedule. -/
theorem calibrated_first_excess_circle_ratio {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ ts : Positions → DerivationTree, (∀ i, ts i ∈ f.support) →
        firstExcessCircleRatio d ts ≤ A*(d:ℝ)^(9*exponent ε-1) := by
  obtain ⟨B,hB,hcost⟩ := scheduled_cost 9 hε hu fam
  refine ⟨2^78*B,mul_nonneg (by positivity) hB,?_⟩
  filter_upwards [hcost,eventually_gt_atTop (0:ℕ)] with d hc hd f ts hts
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h := mul_le_mul_of_nonneg_left (hc ts hts) (by positivity : 0 ≤ (2:ℝ)^78/d)
  apply h.trans_eq
  rw [Real.rpow_sub hd',Real.rpow_one]
  push_cast
  ring

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap
open EllipsoidFitting.Graph Quantitative ProperRecursion ProfileEscape
open private sevenFourthsMomentSlack_bounds from roadmap.critical_first_capped_window

abbrev FirstExcessCircleSelection := ∀ {f : DerivationTree →₀ ℝ}, ℝ → ℕ → ℕ → FirstExcessSelector f

/-- Both first-location tests use only distinct circle relations, and the
positive-excess test keeps a discount for each additional deficit. -/
def CappedActivationCircleEstimatesWithRowCost (a : ℝ) (Q : FirstExcessCircleSelection) (r p ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop,
    let f := retainedWith ε c S d
    let g := f.filter (HorizontalTasks.cappedTree ε d)
    let T := firstMomentTreeCutoff d
    let P := firstBalancedStemResidualAt d ⌊(d:ℝ)^(3-p)⌋₊
    (∀ x : FirstHalfWord g, ∑ y, firstSelectedCircleKernel ε d T P x y ≤ C*(d:ℝ)^r) ∧
    (∀ y : FirstHalfWord g, ∑ x, firstSelectedCircleKernel ε d T P x y ≤ C*(d:ℝ)^r) ∧
    firstSelectedExcessCircleCount d g (Q ε d T) ≤
      C*(d:ℝ)^(4-p-a*exponent ε) ∧ LaterActivationWordsAt p C ε d (m d) f

abbrev CappedActivationSelectedCircleEstimatesAt := CappedActivationCircleEstimatesWithRowCost 10

abbrev CappedActivationAllCircleEstimatesAt (r p : ℝ) :=
  CappedActivationSelectedCircleEstimatesAt (fun {_} ε d T => firstExcessOrbitResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊) r p

abbrev CappedActivationAllCircleEstimates (p ε : ℝ) :=
  CappedActivationAllCircleEstimatesAt (3-p-4*exponent ε) p ε

/-- Convert a circle estimate on any selector whose weighted count covers the
optimized excess term, preserving the minimum and later tests. -/
theorem first_kernel_of_selected_circles_with_row_cost (a : ℝ) (Q : FirstExcessCircleSelection) {r ε p : ℝ}
    (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (transfer : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ T : ℕ,
      firstSelectedExcessCount d f (firstExcessOrbitResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊) ≤
        A*(d:ℝ)^(a*exponent ε)*firstSelectedExcessCircleCount d f (Q ε d T))
    (h : CappedActivationCircleEstimatesWithRowCost a Q r p ε m c (witness hε hu).size) :
    CappedActivationKernelEstimatesAt (fun {_} => firstSelectedCircleKernel) r p ε m c (witness hε hu).size := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨A,hA,hrows⟩ := transfer
  let M := max C (A*C)
  have hle : C ≤ M := le_max_left ..
  refine ⟨M,hC.trans hle,?_⟩
  filter_upwards [h,hrows,eventually_gt_atTop (0:ℕ)] with d hw hr hd
  let f := retainedWith ε c (witness hε hu).size d
  let g := f.filter (HorizontalTasks.cappedTree ε d)
  let T := firstMomentTreeCutoff d
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨hrow,hcol,hex,hlater⟩ := hw
  refine ⟨fun x => (hrow x).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hd'.le _)),
    fun y => (hcol y).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hd'.le _)),?_,?_⟩
  · have he := hr g (Finset.filter_subset _ _) T
    apply he.trans ((mul_le_mul_of_nonneg_left hex (mul_nonneg hA (Real.rpow_nonneg hd'.le _))).trans _)
    calc _ = A*C*((d:ℝ)^(a*exponent ε)*(d:ℝ)^(4-p-a*exponent ε)) := by ring
         _ = A*C*(d:ℝ)^(4-p) := by rw [←Real.rpow_add hd',show a*exponent ε+(4-p-a*exponent ε)=4-p by ring]
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right C (A*C)) (Real.rpow_nonneg hd'.le _)
  · intro n hn hD
    exact (hlater n hn hD).imp
      (fun h => h.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hd'.le _)))
      (fun h => h.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hd'.le _)))

theorem first_kernel_of_selected_circles (Q : FirstExcessCircleSelection) {r ε p : ℝ}
    (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (transfer : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ T : ℕ,
      firstSelectedExcessCount d f (firstExcessOrbitResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊) ≤
        A*(d:ℝ)^(10*exponent ε)*firstSelectedExcessCircleCount d f (Q ε d T))
    (h : CappedActivationSelectedCircleEstimatesAt Q r p ε m c (witness hε hu).size) :
    CappedActivationKernelEstimatesAt (fun {_} => firstSelectedCircleKernel) r p ε m c (witness hε hu).size :=
  first_kernel_of_selected_circles_with_row_cost 10 Q hε hu transfer h

theorem first_circle_of_all_circles {r ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (h : CappedActivationAllCircleEstimatesAt r p ε m c (witness hε hu).size) :
    CappedActivationKernelEstimatesAt (fun {_} => firstSelectedCircleKernel) r p ε m c (witness hε hu).size := by
  apply first_kernel_of_selected_circles _ hε hu _ h
  obtain ⟨A,hA,ht⟩ := calibrated_first_excess_circle_transfer hε hu fam
  refine ⟨A,hA,?_⟩
  filter_upwards [ht] with d ht f₀ f hf T
  apply ht f hf _
  intro w a ha
  have hs : a ∈ firstUnpaidExcessPatterns ε d T w := Finset.sdiff_subset ha
  simp only [firstUnpaidExcessPatterns,Finset.mem_filter,Finset.mem_univ,true_and] at hs
  obtain ⟨_,W,_⟩ := hs
  exact ⟨W⟩

theorem seven_fourths_of_all_circle_estimates {p : ℝ} (hp : 2 < p)
    (circles : OnSevenFourthsMomentFamilies hp (CappedActivationAllCircleEstimates p))
    (base : OnSevenFourthsMomentFamilies hp VerticalPolynomial.TransverseBaseTask)
    (pairing : OnSevenFourthsMomentFamilies hp (VerticalPolynomial.ReferencePairingPower (1/5))) :
    CriticalWindow (1/4) := by
  apply seven_fourths_of_first_circle_estimates hp _ base pairing
  intro m c fam
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds hp
  have hτ : 0 < sevenFourthsMomentSlack p := by linarith
  have hu : sevenFourthsMomentSlack p < 1/2 := by linarith
  exact first_circle_of_all_circles hτ hu fam (circles fam)

theorem first_excess_circle_powers_at_201_100 :
    4-(201/100:ℝ)-10*exponent (sevenFourthsMomentSlack (201/100)) = 2771/2400 ∧
      9*exponent (sevenFourthsMomentSlack (201/100))-1 = -(397/1600:ℝ) := by
  norm_num [sevenFourthsMomentSlack,exponent,min_def]

end EllipsoidFitting.Roadmap
