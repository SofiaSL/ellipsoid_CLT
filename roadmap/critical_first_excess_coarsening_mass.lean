import roadmap.critical_first_complete_minimum
import roadmap.critical_first_minimum_coarsenings
import roadmap.critical_first_excess_column_tiers

/-! # Summing positive-excess coarsenings of native minima

Starting from a native minimum, each additional deficit can spend two
word addresses on identifications. The actual Wick price then gives a
geometric series with ratio of order (1+R)²/d for total tree cost R.
The first merge costs two powers of the tree cutoff, while the sum over
base minima has bounded four-pair mass.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ShortCollision
open private symmetricWeight from roadmap.critical_first_minimum_matchings
open private excessFiber word_price from roadmap.critical_first_excess_matchings
open private excess_fiber_le from roadmap.critical_first_excess_bound
open private geom from roadmap.critical_first_ordered_columns
open private scheduled_cost from roadmap.critical_first_circle_window
open private entry from roadmap.critical_first_local_pair_mass
open private normTree from roadmap.critical_first_reciprocal_kernel

private abbrev Trees := Fin 16 → DerivationTree
private noncomputable abbrev minima (ts : Trees) := minimumNativePatterns (q:=4) (n:=0) ts
private def scale (ts : Trees) : ℕ := 64*(1+∑ i, (ts i).cost)
private noncomputable abbrev gap (ts : Trees) (p : TraceOverlapPattern (Shapes ts)) := (dimensionDeficit ts p).toNat-5

/-- An envelope with a constant multiplicative price per additional deficit
sums over every gap when its discounted ratio is at most one half. -/
theorem first_excess_geometric_word_price (d : ℕ) (ts : Trees) (base ratio : ℕ)
    (F : Finset (TraceOverlapPattern (Shapes ts))) (pos : ∀ p ∈ F, 4 < dimensionDeficit ts p)
    (count : ∀ j : ℕ, (F.filter fun p => dimensionDeficit ts p ≤ (5+j : ℕ)).card ≤ base*ratio^j)
    (small : ((2:ℝ)^68/d)*ratio ≤ 1/2) :
    (∑ p ∈ F, firstExcessMatchingWeight d ts p) ≤ 2*base := by
  let q := (2:ℝ)^68/d
  let S := F.image (gap ts)
  let G (j : ℕ) := F.filter fun p => gap ts p=j
  let M : ℝ := base
  have nonneg : 0 ≤ M := Nat.cast_nonneg _
  have bound (j : ℕ) : (∑ p ∈ G j, firstExcessMatchingWeight d ts p) ≤ M*(1/2:ℝ)^j := by
    have sub : G j ⊆ F.filter (fun p => dimensionDeficit ts p ≤ (5+j : ℕ)) := by
      intro p hp
      obtain ⟨hm,hj⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨hm,?_⟩
      have := pos p hm
      change (dimensionDeficit ts p).toNat-5=j at hj
      omega
    have hc : ((G j).card:ℝ) ≤ base*(ratio:ℝ)^j := by
      exact_mod_cast (Finset.card_le_card sub).trans (count j)
    calc _ = ∑ _p ∈ G j, q^j := Finset.sum_congr rfl (fun p hp => congrArg (q^·) (Finset.mem_filter.mp hp).2)
         _ = (G j).card*q^j := by simp
         _ ≤ (base*(ratio:ℝ)^j)*q^j :=
           mul_le_mul_of_nonneg_right hc (pow_nonneg (by dsimp [q]; positivity) _)
         _ = M*(q*(ratio:ℝ))^j := by rw [mul_pow]; dsimp only [M]; ring
         _ ≤ M*(1/2:ℝ)^j := mul_le_mul_of_nonneg_left
           (pow_le_pow_left₀ (by positivity) small _) nonneg
  have hsum := Finset.sum_fiberwise_of_maps_to (s:=F) (t:=S) (g:=gap ts)
    (fun p hp => Finset.mem_image_of_mem _ hp) (firstExcessMatchingWeight d ts)
  rw [←hsum]
  calc _ ≤ ∑ j ∈ S, M*(1/2:ℝ)^j := Finset.sum_le_sum fun j _ => bound j
       _ ≤ M*2 := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (geom S) nonneg
       _ = _ := by dsimp only [M]; ring

/-- Summing across all positive deficits costs twice the price of the
first merge as soon as the ratio for the next merge is at most a half. -/
theorem first_excess_geometric_merge_price (d : ℕ) (ts : Trees) (base : ℕ) (F : Finset (TraceOverlapPattern (Shapes ts)))
    (pos : ∀ p ∈ F, 4 < dimensionDeficit ts p)
    (count : ∀ j : ℕ, (F.filter fun p => dimensionDeficit ts p ≤ (5+j : ℕ)).card ≤
      base*(scale ts)^(2*(1+j)))
    (small : ((2:ℝ)^68/d)*(scale ts:ℝ)^2 ≤ 1/2) :
    (∑ p ∈ F, firstExcessMatchingWeight d ts p) ≤ 2*(scale ts:ℝ)^2*base := by
  have count' (j : ℕ) : (F.filter fun p => dimensionDeficit ts p ≤ (5+j : ℕ)).card ≤
      (base*(scale ts)^2)*((scale ts)^2)^j := by
    simpa only [pow_mul,pow_add,pow_one,Nat.mul_assoc] using count j
  have h := first_excess_geometric_word_price d ts _ _ F pos count' (by simpa only [Nat.cast_pow] using small)
  apply h.trans_eq
  simp only [Nat.cast_mul,Nat.cast_pow]
  ring

/-- The physical excess is bounded by the positive sixteen-tree amplitude
sum and the original discounted pattern prices. -/
theorem first_selected_excess_le_word_weight {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) (P : FirstExcessSelector f)
    (unpaid : ∀ w, P w ⊆ firstUnpaidExcessPatterns ε d T w) :
    |firstSelectedExcess ε d m T f P| ≤ ((2:ℝ)^341/d^4)*
      ∑ w, symmetricWeight (aspect d m) w*∑ p ∈ P w, firstExcessMatchingWeight d (fun i => (w i).val) p := by
  let H := (2:ℝ)^341/d^4
  let γ := aspect d m
  have hH : 0 ≤ H := by dsimp [H]; positivity
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  let A := symmetricWeight γ w
  have hA : 0 ≤ A := by dsimp [A,symmetricWeight]; positivity
  change _ ≤ H*(A*_)
  rw [←mul_assoc]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hp' := unpaid w hp
  have hF := excess_fiber_le ε d m T f w p
  dsimp only at hF
  rw [ite_eq_left hp'] at hF
  simp only [firstUnpaidExcessPatterns,Finset.mem_filter,Finset.mem_univ,true_and] at hp'
  obtain ⟨_,W,hW⟩ := hp'
  have hz : 4 < dimensionDeficit (fun i => (w i).val) p := hW.2.1
  exact hF.trans (word_price hd hm w W (by omega))

/-- An excess family whose discounted wordwise count fits a multiple of
the entire native minimum can use the same four-tree mass estimate. -/
theorem first_excess_of_minimum_word_budget {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) (P : FirstExcessSelector f)
    (unpaid : ∀ w, P w ⊆ firstUnpaidExcessPatterns ε d T w)
    (b : ℝ) (hb : 0 ≤ b)
    (cover : ∀ w, ∑ p ∈ P w, firstExcessMatchingWeight d (fun i => (w i).val) p ≤
      b*(minima (fun i => (w i).val)).card) :
    |firstSelectedExcess ε d m T f P| ≤ ((2:ℝ)^341/d^4)*b*(40320*(firstLocalPairMass (aspect d m) f minima)^4) := by
  let H := (2:ℝ)^341/d^4
  let γ := aspect d m
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hγ : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have summable := first_minimum_word_weight_le_local_pair_mass hγ f minima (fun _ => Finset.Subset.rfl)
  apply (first_selected_excess_le_word_weight hd hm ε T f P unpaid).trans
  rw [mul_assoc H b]
  apply mul_le_mul_of_nonneg_left _ hH
  apply le_trans _ (mul_le_mul_of_nonneg_left summable hb)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  have nn : 0 ≤ symmetricWeight γ w := by dsimp [symmetricWeight]; positivity
  exact (mul_le_mul_of_nonneg_left (cover w) nn).trans_eq (mul_left_comm ..)


private theorem calibrated_merge_scale (r : ℕ) {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ ts : Trees, (∀ i, ts i ∈ f₀.support) →
      (scale ts:ℝ)^r ≤ B*(d:ℝ)^((r:ℝ)*exponent ε) := by
  obtain ⟨B,hB,h⟩ := scheduled_cost r hε hu fam
  refine ⟨64^r*B,mul_nonneg (by positivity) hB,?_⟩
  filter_upwards [h] with d h f₀ ts hts
  have price := mul_le_mul_of_nonneg_left (h ts hts) (show (0:ℝ) ≤ 64^r by positivity)
  simpa only [scale,Nat.cast_mul,Nat.cast_add,Nat.cast_sum,Nat.cast_one,Nat.cast_ofNat,mul_pow,mul_assoc] using price

private theorem calibrated_merge_ratio (t D : ℕ) {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (ht : (t:ℝ)*exponent ε < 1) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ ts : Trees, (∀ i, ts i ∈ f₀.support) → ((2:ℝ)^68/d)*(D*(scale ts:ℝ)^t) ≤ 1/2 := by
  obtain ⟨B,hB,h⟩ := calibrated_merge_scale t hε hu fam
  have hk := sub_pos.mpr ht
  have large := ((tendsto_rpow_atTop hk).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2*((2:ℝ)^68)*D*B)
  filter_upwards [h,large,eventually_gt_atTop (0:ℕ)] with d h large hd f₀ ts hts
  have pos : (0:ℝ) < d := by exact_mod_cast hd
  have hscale := h ts hts
  change (scale ts:ℝ)^t ≤ B*(d:ℝ)^((t:ℝ)*exponent ε) at hscale
  change 2*((2:ℝ)^68)*D*B ≤ (d:ℝ)^(1-(t:ℝ)*exponent ε) at large
  have bound := mul_le_mul_of_nonneg_right large (Real.rpow_nonneg pos.le ((t:ℝ)*exponent ε))
  rw [←Real.rpow_add pos,sub_add_cancel,Real.rpow_one] at bound
  rw [div_mul_eq_mul_div,(div_le_iff₀ pos)]
  linarith only [bound,mul_le_mul_of_nonneg_left hscale (show (0:ℝ) ≤ 2^68*D by positivity)]

/-- A wordwise count with a base cost of a tree addresses and t further
addresses per extra deficit gives a signed bound O(d^(aκ−4)) whenever
tκ < 1, uniformly over the entire positive-excess series. -/
theorem calibrated_first_excess_of_linear_prices (a t K D : ℕ) {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (ht : (t:ℝ)*exponent ε < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstExcessSelector f), (∀ w, P w ⊆ firstUnpaidExcessPatterns ε d T w) →
      (∀ w (j : ℕ), let ts := fun i => (w i).val
        ((P w).filter fun p => dimensionDeficit ts p ≤ (5+j : ℕ)).card ≤
          (K*(scale ts)^a*(minima ts).card)*(D*(scale ts)^t)^j) →
      |firstSelectedExcess ε d (m d) T f P| ≤ B*(d:ℝ)^((a:ℝ)*exponent ε-4) := by
  obtain ⟨A,hA,ha⟩ := calibrated_merge_scale a hε hu fam
  obtain ⟨C,hC,hc⟩ := calibrated_first_complete_local_mass hε hu fam
  let M : ℝ := 40320*C^4
  let B : ℝ := 2^341*(2*K*A)*M
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  filter_upwards [ha,hc,calibrated_merge_ratio t D hε hu fam ht,calibrated_profile_inputs hε hu fam] with d
    ha hc ratio hd f₀ keep _ f T P unpaid count
  let γ := aspect d (m d)
  let α := (a:ℝ)*exponent ε
  let b := 2*(K:ℝ)*A*(d:ℝ)^α
  have pos : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have cover (w : Fin 16 → f.support) :
      (∑ p ∈ P w, firstExcessMatchingWeight d (fun i => (w i).val) p) ≤ b*(minima (fun i => (w i).val)).card := by
    let ts := fun i => (w i).val
    have hts (i) : ts i ∈ f₀.support := (Finset.mem_filter.mp (w i).property).1
    have hpos (p) (hp : p ∈ P w) : 4 < dimensionDeficit ts p := by
      have hu := unpaid w hp
      simp only [firstUnpaidExcessPatterns,Finset.mem_filter,Finset.mem_univ,true_and] at hu
      obtain ⟨_,W,hW⟩ := hu
      exact hW.2.1
    have sm : ((2:ℝ)^68/d)*(↑(D*(scale ts)^t):ℝ) ≤ 1/2 := by
      simpa only [Nat.cast_mul,Nat.cast_pow] using ratio ts hts
    have h := first_excess_geometric_word_price d ts _ _ (P w) hpos (count w) sm
    apply h.trans
    simp only [Nat.cast_mul,Nat.cast_pow]
    have expense := ha ts hts
    calc 2*(K*(scale ts:ℝ)^a*(minima ts).card) =
          2*(K:ℝ)*(scale ts:ℝ)^a*(minima ts).card := by ring
         _ ≤ b*(minima ts).card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact (mul_le_mul_of_nonneg_left expense (by positivity)).trans_eq (by dsimp only [b,α]; ring)
  have nonneg : 0 ≤ firstLocalPairMass γ f minima := by
    unfold firstLocalPairMass
    exact Finset.sum_nonneg (fun _ _ => by dsimp only [entry,firstTreeAmplitude,normTree]; positivity)
  have hl : 40320*(firstLocalPairMass γ f minima)^4 ≤ M :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg (hc keep minima (fun _ => Finset.Subset.rfl)) _) (by norm_num)
  apply (first_excess_of_minimum_word_budget hd.1 hd.2.1 ε T f P unpaid b hb cover).trans
  apply (mul_le_mul_of_nonneg_left hl (mul_nonneg (by positivity) hb)).trans_eq
  change ((2:ℝ)^341/(d:ℝ)^4)*b*M = B*(d:ℝ)^(α-4)
  rw [Real.rpow_sub pos,Real.rpow_ofNat]
  dsimp only [b,B]
  ring



/-- If the base minimum can be chosen with at most r additional address
choices, the entire geometric series costs O(d^((r+2)κ-4)). This holds
uniformly for every original physical subselection. -/
theorem calibrated_first_excess_of_merge_counts (r K : ℕ) {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstExcessSelector f), (∀ w, P w ⊆ firstUnpaidExcessPatterns ε d T w) →
      (∀ w (j : ℕ), let ts := fun i => (w i).val
        ((P w).filter fun p => dimensionDeficit ts p ≤ (5+j : ℕ)).card ≤
          (K*(scale ts)^r*(minima ts).card)*(scale ts)^(2*(1+j))) →
      |firstSelectedExcess ε d (m d) T f P| ≤ B*(d:ℝ)^(((2+r:ℕ):ℝ)*exponent ε-4) := by
  have ht : (2:ℝ)*exponent ε < 1 := by dsimp [exponent]; linarith only [hε]
  obtain ⟨B,hB,h⟩ := calibrated_first_excess_of_linear_prices (2+r) 2 K 1 hε hu fam (by simpa using ht)
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with d h f₀ keep _ f T P live count
  apply h keep T P live
  intro w j ts
  apply (count w j).trans_eq
  rw [one_mul,pow_mul,pow_add,pow_one,pow_add]
  ring

/-- On either calibrated sample, sum every positive-excess coarsening of
any native minimum, or any selected subfamily. The bound is uniform in
the number of additional identifications. -/
theorem calibrated_first_excess_minimum_coarsenings {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstExcessSelector f), (∀ w, P w ⊆ firstUnpaidExcessPatterns ε d T w) →
      (∀ w, P w ⊆ firstMinimumCoarsenings (fun i => (w i).val)) →
      |firstSelectedExcess ε d (m d) T f P| ≤ B*(d:ℝ)^(2*exponent ε-4) := by
  obtain ⟨B,hB,h⟩ := calibrated_first_excess_of_merge_counts 0 1 hε hu fam
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with d h f₀ keep _ f T P live base
  apply (h keep T P live ?_).trans_eq
  · simp
  · intro w j ts
    rw [pow_zero,one_mul,one_mul]
    apply (Finset.card_le_card (Finset.filter_subset_filter _ (base w))).trans
    exact first_excess_minimum_coarsenings_card ts j

/-- At the seven-fourths calibration, 21 extra word addresses still fit
the horizontal budget. An exact coarsening has the sharper exponent
-9199/2400. -/
theorem first_merge_cost_powers_at_201_100 :
    2*exponent (sevenFourthsMomentSlack (201/100))-4 = -(9199/2400:ℝ) ∧
    (2+21)*exponent (sevenFourthsMomentSlack (201/100))-4 < -(201/100:ℝ) ∧
    -(201/100:ℝ) < (2+22)*exponent (sevenFourthsMomentSlack (201/100))-4 := by
  norm_num [exponent,sevenFourthsMomentSlack,min_def]


end EllipsoidFitting.Roadmap.ProfileEscape
