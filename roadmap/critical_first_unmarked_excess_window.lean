import roadmap.critical_first_unmarked_excess_count

/-! # The seven-fourths window from matching counts of unmarked Wick quotients

The cost-weighted matching allowance pays for the copy contacts that
reconstruct each primitive refinement. Summing every positive descendant
of these refinements then pays the full signed first-location excess. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ShortCollision
open private calibrated_duplicate_ratio excess_split from roadmap.critical_first_primitive_excess_count
open private tierCovered from roadmap.critical_first_excess_column_tiers
open private symmetricWeight from roadmap.critical_first_minimum_matchings
open private costMoment_filter_le from roadmap.critical_first_branch_moments
open private calibrated_merge_ratio calibrated_merge_scale scale from roadmap.critical_first_excess_coarsening_mass
open private geom from roadmap.critical_first_ordered_columns
open private excess_all from roadmap.critical_first_excess_matchings

private abbrev Pos := Fin 16
private noncomputable abbrev power : ℝ := 201/100
private noncomputable abbrev slack := sevenFourthsMomentSlack power

/-- Every surviving pattern outside the combined removal has an intrinsically
minimal positive generator counted in the unmarked reduction. -/
theorem first_excess_outside_costed_has_generator {f : DerivationTree →₀ ℝ} {ε : ℝ} {d T : ℕ}
    {w : Pos → f.support} {p : TraceOverlapPattern (Shapes fun i => (w i).val)}
    (hp : p ∈ firstUnpaidExcessPatterns ε d T w \ firstSplitCostedExcessRemoval ε d T w) :
    ∃ b ∈ firstGeneratedExcessResidual ε d T w, FirstPatternRefines b p := by
  obtain ⟨a,ha,ref⟩ := first_exists_primitive_refinement _ hp
  obtain ⟨live,miss⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1
  have outside : a ∈ firstAdaptiveColumnsResidual power ε d T w :=
    Finset.mem_sdiff.mpr ⟨live,fun h => miss (first_costed_fixed_columns_removed ε d T w (Finset.mem_union_left _ h))⟩
  obtain ⟨b,hb,pre⟩ := first_generated_excess_cover (Finset.mem_inter.mpr ⟨ha,outside⟩)
  exact ⟨b,hb,pre.1.trans ref.1,pre.2.trans ref.2⟩

/-- Paying the bare generators on each word pays the full physical excess
uniformly over all coefficient filters and tree cutoffs. -/
theorem calibrated_first_excess_of_generated_matching_weight {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ T : ℕ, (∀ w : Pos → f.support, let ts := fun i => (w i).val
        (∑ b ∈ firstGeneratedExcessResidual slack d T w, firstExcessMatchingWeight d ts b) ≤
          C*(d:ℝ)^(4-power)*firstCostedExcessMatchingBudget ts) →
          |firstUnpaidExcessEighthWords slack d (m d) T f| ≤ B*(d:ℝ)^(-power) := by
  obtain ⟨A,hA,paid⟩ := calibrated_first_split_costed_removal hε hu fam
  obtain ⟨B,hB,matchPrice⟩ := calibrated_first_excess_costed_matching_budget hε hu fam power (2*C)
    (mul_nonneg (by norm_num) hC)
  refine ⟨B+A,add_nonneg hB hA,?_⟩
  filter_upwards [paid,matchPrice,calibrated_duplicate_ratio hε hu fam] with d paid matchPrice ratio f₀ keep _ f T count
  let U := firstUnpaidExcessPatterns (f:=f) slack d T
  let D := firstSplitCostedExcessRemoval (f:=f) slack d T
  let F : FirstExcessSelector f := fun w => U w ∩ D w
  let R : FirstExcessSelector f := fun w => U w \ F w
  have red (w) : R w ⊆ U w \ D w := by
    intro p h
    obtain ⟨hU,hF⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨hU,fun h => hF (Finset.mem_inter.mpr ⟨hU,h⟩)⟩
  have cost := paid keep T F (fun _ => Finset.inter_subset_left) (fun _ => Finset.inter_subset_right)
  have live (w) : R w ⊆ U w := Finset.sdiff_subset
  have price := matchPrice keep T R live (by
    intro w
    let ts := fun i => (w i).val
    let G := firstGeneratedExcessResidual (f:=f) slack d T w
    have disc := first_positive_descendants_weight ts G (R w) (fun _ h => (first_generated_excess_structure h).1)
      (fun _ h => first_excess_outside_costed_has_generator (red w h)) ((2:ℝ)^68/d) (by positivity)
      (ratio ts (fun i => (Finset.mem_filter.mp (w i).property).1))
    exact disc.trans ((mul_le_mul_of_nonneg_left (count w) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)))
  rw [excess_all,excess_split slack d (m d) T U F (fun _ => Finset.inter_subset_left)]
  exact (abs_add_le ..).trans ((add_le_add price cost).trans_eq (by ring))

/-- Coefficient-weighted payment of the generator count also suffices,
including when a word has zero matching capacity. -/
theorem calibrated_first_excess_of_generated_total {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ), ((∑ w, symmetricWeight (aspect d (m d)) w *
        ∑ b ∈ firstGeneratedExcessResidual (f:=f) slack d T w,
          firstExcessMatchingWeight d (fun i => (w i).val) b) ≤ C*(d:ℝ)^(4-power)) →
        |firstUnpaidExcessEighthWords slack d (m d) T f| ≤ B*(d:ℝ)^(-power) := by
  obtain ⟨A,hA,paid⟩ := calibrated_first_split_costed_removal hε hu fam
  let H := (2:ℝ)^341
  have hH : 0 ≤ H := pow_nonneg (by norm_num) _
  refine ⟨H*(2*C)+A,add_nonneg (mul_nonneg hH (mul_nonneg (by norm_num) hC)) hA,?_⟩
  filter_upwards [paid,calibrated_duplicate_ratio hε hu fam,calibrated_profile_inputs hε hu fam] with d paid ratio hd f₀ keep _ f T count
  let U := firstUnpaidExcessPatterns (f:=f) slack d T
  let D := firstSplitCostedExcessRemoval (f:=f) slack d T
  let F : FirstExcessSelector f := fun w => U w ∩ D w
  let R : FirstExcessSelector f := fun w => U w \ F w
  let G := firstGeneratedExcessResidual (f:=f) slack d T
  let γ := aspect d (m d)
  have hz : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have red (w) : R w ⊆ U w \ D w := by
    intro p h
    obtain ⟨hU,hF⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨hU,fun h => hF (Finset.mem_inter.mpr ⟨hU,h⟩)⟩
  have cost := paid keep T F (fun _ => Finset.inter_subset_left) (fun _ => Finset.inter_subset_right)
  let wt w := firstExcessMatchingWeight d (fun i => ((w : Pos → f.support) i).val)
  have total : (∑ w, symmetricWeight γ w * ∑ p ∈ R w, wt w p) ≤ 2*(C*(d:ℝ)^(4-power)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left count (by norm_num))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    rw [mul_left_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by unfold symmetricWeight; positivity)
    exact first_positive_descendants_weight _ (G w) (R w) (fun _ h => (first_generated_excess_structure h).1)
      (fun _ h => first_excess_outside_costed_has_generator (red w h)) ((2:ℝ)^68/d) (by positivity)
      (ratio _ (fun i => (Finset.mem_filter.mp (w i).property).1))
  have raw := first_selected_excess_le_word_weight hd.1 hd.2.1 slack T f R (fun _ => Finset.sdiff_subset)
  have ex : |firstSelectedExcess slack d (m d) T f R| ≤ H*(2*C)*(d:ℝ)^(-power) := by
    apply raw.trans ((mul_le_mul_of_nonneg_left total (div_nonneg hH (by positivity))).trans_eq ?_)
    rw [Real.rpow_sub hz,Real.rpow_ofNat,Real.rpow_neg hz.le]
    field_simp [hz.ne', (Real.rpow_pos_of_pos hz power).ne']
  rw [excess_all,excess_split slack d (m d) T U F (fun _ => Finset.inter_subset_left)]
  exact (abs_add_le ..).trans ((add_le_add ex cost).trans_eq (by ring))

/-- Sum the unmarked quotient weights with the original coefficient and
leaf factors and the address cost of the eight collision choices. -/
noncomputable def firstUnmarkedExcessTotal (ε : ℝ) (d m T : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ w : Pos → f.support, symmetricWeight (aspect d m) w *
    (∏ i, ((w i).val.cost:ℝ))*firstUnmarkedExcessWeight ε d T w

/-- A bound of order d^(4-p) on the coefficient-weighted unmarked sum
pays every signed first-location excess diagram at order d^(-p). -/
theorem calibrated_first_excess_of_unmarked_total {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ T : ℕ, firstUnmarkedExcessTotal slack d (m d) T f ≤ C*(d:ℝ)^(4-power) →
        |firstUnpaidExcessEighthWords slack d (m d) T f| ≤ B*(d:ℝ)^(-power) := by
  let A := ((10^8:ℕ):ℝ)
  have hA : 0 ≤ A := Nat.cast_nonneg _
  obtain ⟨B,hB,pay⟩ := calibrated_first_excess_of_generated_total hε hu fam (A*C) (mul_nonneg hA hC)
  refine ⟨B,hB,?_⟩
  filter_upwards [pay] with d pay f₀ keep _ f T count
  apply pay keep T
  apply le_trans _ ((mul_le_mul_of_nonneg_left count hA).trans_eq (mul_assoc ..).symm)
  unfold firstUnmarkedExcessTotal
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  have h := first_generated_excess_weight_le_unmarked slack d T w
  exact (mul_le_mul_of_nonneg_left h (by unfold symmetricWeight; positivity)).trans_eq (by dsimp only [A]; ring)

/-- Per-word full and stem matching control implies the aggregate unmarked
bound by the retained second cost moment, with no cutoff loss. -/
theorem calibrated_first_unmarked_total_of_matchings {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ T : ℕ, (∀ w : Pos → f.support, let ts := fun i => (w i).val
        firstUnmarkedExcessWeight slack d T w ≤ C*(d:ℝ)^(4-power)*(firstMatchingBudget ts+firstStemMatchingBudget ts:ℕ)) →
        firstUnmarkedExcessTotal slack d (m d) T f ≤ B*(d:ℝ)^(4-power) := by
  let M := (Nat.factorial 16:ℝ)*(1+(8:ℝ)^8)*(300000000:ℝ)^8
  refine ⟨C*M,mul_nonneg hC (by dsimp only [M]; positivity),?_⟩
  filter_upwards [calibrated_profile_inputs hε hu fam] with d hd f₀ keep _ f T count
  let γ := aspect d (m d)
  have hγ : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have proper (t) (ht : t ∈ f.support) := hd.2.2.2.1 t (Finset.mem_filter.mp ht).1
  have cost := (costMoment_filter_le hγ f₀ keep).trans hd.2.2.2.2.2.2
  have c0 : 0 ≤ FiniteForcing.costMoment γ f := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)) (sq_nonneg _)
  have summable : (∑ w : Pos → f.support, symmetricWeight γ w * firstCostedExcessMatchingBudget (fun i => (w i).val)) ≤ M :=
    (first_costed_excess_matching_mass γ hγ proper).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c0 cost 8) (by positivity))
  apply le_trans _ ((mul_le_mul_of_nonneg_left summable (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg d) (4-power)))).trans_eq (by ring))
  unfold firstUnmarkedExcessTotal
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  calc _ ≤ (symmetricWeight γ w*(∏ i, ((w i).val.cost:ℝ)))*(C*(d:ℝ)^(4-power)*
      (firstMatchingBudget (fun i => (w i).val)+firstStemMatchingBudget (fun i => (w i).val):ℕ)) :=
      mul_le_mul_of_nonneg_left (count w) (mul_nonneg (by unfold symmetricWeight; positivity) (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)))
       _ = _ := by simp only [firstCostedExcessMatchingBudget,Nat.cast_mul,Nat.cast_prod]; ring

/-- A uniform finite encoding target. At stratum 5+j, twenty-three
word addresses and eleven per extra deficit are available in addition to a
full or root-stripped matching. Each stratum may optimize its witness choices. -/
def FirstUnmarkedAddressCount (K D : ℕ) : Prop :=
  ∀ {f : DerivationTree →₀ ℝ} (d T : ℕ) (w : Pos → f.support),
    (∀ i, Cactus.Proper (w i).val) → ∀ j : ℕ, let ts := fun i => (w i).val
    let X := 64*(1+∑ i, (ts i).cost)
    firstUnmarkedCoverCount ((firstGeneratedExcessResidual slack d T w).filter fun b =>
      (dimensionDeficit ts b).toNat-5=j) ≤
        (K*X^23*(firstMatchingBudget ts+firstStemMatchingBudget ts))*(D*X^11)^j

/-- The address encoding target yields the wordwise d^(199/100) matching
allowance by summing a geometric series. -/
theorem calibrated_first_unmarked_of_address_counts (K D : ℕ) (count : FirstUnmarkedAddressCount K D)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (w : Pos → f.support), let ts := fun i => (w i).val
        firstUnmarkedExcessWeight slack d T w ≤ B*(d:ℝ)^(4-power)*(firstMatchingBudget ts+firstStemMatchingBudget ts:ℕ) := by
  obtain ⟨B,hB,size⟩ := calibrated_merge_scale 23 hε hu fam
  have ratio := calibrated_merge_ratio 11 D hε hu fam (by norm_num [slack,power,exponent,sevenFourthsMomentSlack,min_def])
  refine ⟨2*K*B,by positivity,?_⟩
  filter_upwards [size,ratio,calibrated_profile_inputs hε hu fam,eventually_ge_atTop (1:ℕ)] with d size ratio hd hd1 f₀ keep _ f T w ts
  let X := scale ts
  let cap := firstMatchingBudget ts+firstStemMatchingBudget ts
  let I := (firstGeneratedExcessResidual slack d T w).image (fun b => (dimensionDeficit ts b).toNat-5)
  let N (j : ℕ) := firstUnmarkedCoverCount ((firstGeneratedExcessResidual slack d T w).filter fun b =>
    (dimensionDeficit ts b).toNat-5=j)
  let q := (2:ℝ)^68/d
  let B₀ := (K:ℝ)*(X:ℝ)^23*(cap:ℝ)
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hts (i : Pos) : ts i ∈ f₀.support := (Finset.mem_filter.mp (w i).property).1
  have hproper (i : Pos) := hd.2.2.2.1 (ts i) (hts i)
  have small := ratio ts hts
  have one (j : ℕ) : q^j*(N j:ℝ) ≤ B₀*(1/2:ℝ)^j := by
    have raw : N j ≤ (K*X^23*cap)*(D*X^11)^j := count d T w hproper j
    have hc : (N j:ℝ) ≤ B₀*((D:ℝ)*(X:ℝ)^11)^j := by dsimp only [B₀]; exact_mod_cast raw
    calc _ ≤ q^j*(B₀*((D:ℝ)*(X:ℝ)^11)^j) := mul_le_mul_of_nonneg_left hc (pow_nonneg q0 _)
         _ = B₀*(q*((D:ℝ)*(X:ℝ)^11))^j := by rw [mul_pow]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small j) hB₀
  have hscale : (X:ℝ)^23 ≤ B*(d:ℝ)^(4-power) := (size ts hts).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd1)
      (by norm_num [slack,power,exponent,sevenFourthsMomentSlack,min_def])) hB)
  change (∑ j ∈ I, q^j*(N j:ℝ)) ≤ _
  calc _ ≤ ∑ j ∈ I, B₀*(1/2:ℝ)^j := Finset.sum_le_sum (fun j _ => one j)
       _ ≤ B₀*2 := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (geom I) hB₀
       _ = ((2*K:ℝ)*(cap:ℝ))*(X:ℝ)^23 := by dsimp only [B₀]; ring
       _ ≤ ((2*K:ℝ)*(cap:ℝ))*(B*(d:ℝ)^(4-power)) := mul_le_mul_of_nonneg_left hscale (by positivity)
       _ = _ := by dsimp only [cap]; ring

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape
open private sevenFourthsMomentSlack_bounds from roadmap.critical_first_capped_window
private noncomputable abbrev power : ℝ := 201/100

/-- Aggregate unmarked quotient estimate and the later activation estimates on one sample family. -/
def UnmarkedExcessAndLaterEstimates (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c S d
    let g := f.filter (HorizontalTasks.cappedTree ε d)
    let T := firstMomentTreeCutoff d
    firstUnmarkedExcessTotal ε d (m d) T g ≤ C*(d:ℝ)^(4-power) ∧
      LaterActivationWordsAt power C ε d (m d) f

/-- Only the integrated unmarked quotient count is required at the first location. -/
theorem seven_fourths_of_unmarked_excess_total
    (horiz : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) UnmarkedExcessAndLaterEstimates)
    (base : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.TransverseBaseTask)
    (unit : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.UnitPrefixPower) :
    CriticalWindow (1/4) := by
  have hp : 2 < power := by norm_num [power]
  let τ := sevenFourthsMomentSlack power
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds hp
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hu : τ < 1/2 := by dsimp [τ]; linarith
  apply seven_fourths_of_capped_eighth_above_two hp _ base
  · intro m c fam
    obtain ⟨M,hM,hh⟩ := unit fam
    exact VerticalPolynomial.reference_pairing_of_native_path hτ hu hhi.le (by norm_num) fam
      (VerticalPolynomial.native_path_of_unit_prefix hτ hu hhi.le fam hM hh)
  intro m c fam
  obtain ⟨C,hC,hh⟩ := horiz fam
  obtain ⟨M,hM,hm⟩ := calibrated_first_complete_minimum hτ hu fam
  obtain ⟨B,hB,hb⟩ := calibrated_first_excess_of_unmarked_total hτ hu fam C hC
  let K := max C (M+B)
  have hCK : C ≤ K := le_max_left ..
  refine ⟨K,hC.trans hCK,?_⟩
  filter_upwards [hh,hm,hb,eventually_ge_atTop (1:ℕ)] with d hh hm hb hd
  let f := retainedWith τ c (witness hτ hu).size d
  let keep := HorizontalTasks.cappedTree τ d
  let g := f.filter keep
  let T := firstMomentTreeCutoff d
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hz : (0:ℝ) < d := zero_lt_one.trans_le h1
  obtain ⟨quotients,later⟩ := hh
  constructor
  · change firstUnpaidEighthWords τ d (m d) T g ≤ K*(d:ℝ)^(-power)
    rw [firstUnpaidEighthWords_eq_minimum_add_excess (show 0< d by omega),firstUnpaidMinimumPatterns_eq_half]
    have small := (abs_le.mp (hm keep T (firstUnpaidBarePatterns d) (fun _ => Finset.filter_subset _ _))).2
    have decay : M/(d:ℝ)^3 ≤ M*(d:ℝ)^(-power) := by
      rw [div_eq_mul_inv,←Real.rpow_ofNat (d:ℝ) 3,←Real.rpow_neg hz.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [power])) hM
    have ex := (abs_le.mp (hb keep T quotients)).2
    apply ((add_le_add (small.trans decay) ex).trans_eq (add_mul ..).symm).trans
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hz.le _)
  · intro n hn hD
    exact (later n hn hD).imp
      (fun h => h.trans (mul_le_mul_of_nonneg_right hCK (Real.rpow_nonneg hz.le _)))
      (fun h => h.trans (mul_le_mul_of_nonneg_right hCK (Real.rpow_nonneg hz.le _)))

/-- Wordwise full and root-stripped matching bounds for the unmarked
quotients, together with later activation on the same sample. -/
def UnmarkedMatchingAndLaterEstimates (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c S d
    let g := f.filter (HorizontalTasks.cappedTree ε d)
    let T := firstMomentTreeCutoff d
    (∀ w : Fin 16 → g.support, let ts := fun i => (w i).val
      firstUnmarkedExcessWeight ε d T w ≤ C*(d:ℝ)^(4-power)*(firstMatchingBudget ts+firstStemMatchingBudget ts:ℕ)) ∧
      LaterActivationWordsAt power C ε d (m d) f

/-- The pointwise matching test for the unmarked quotients suffices for
the two-sided seven-fourths window with the two vertical estimates. -/
theorem seven_fourths_of_unmarked_excess_matchings
    (horiz : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) UnmarkedMatchingAndLaterEstimates)
    (base : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.TransverseBaseTask)
    (unit : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.UnitPrefixPower) :
    CriticalWindow (1/4) := by
  apply seven_fourths_of_unmarked_excess_total _ base unit
  intro m c fam
  let τ := sevenFourthsMomentSlack power
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds (by norm_num : 2 < power)
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hu : τ < 1/2 := by dsimp [τ]; linarith
  obtain ⟨C,hC,hh⟩ := horiz fam
  obtain ⟨B,hB,hb⟩ := calibrated_first_unmarked_total_of_matchings hτ hu fam C hC
  let K := max C B
  have hCK : C ≤ K := le_max_left ..
  refine ⟨K,hC.trans hCK,?_⟩
  filter_upwards [hh,hb] with d h hb
  obtain ⟨hm,later⟩ := h
  refine ⟨(hb (HorizontalTasks.cappedTree τ d) (firstMomentTreeCutoff d) hm).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _)),?_⟩
  intro n hn hD
  exact (later n hn hD).imp
    (fun h => h.trans (mul_le_mul_of_nonneg_right hCK (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    (fun h => h.trans (mul_le_mul_of_nonneg_right hCK (Real.rpow_nonneg (Nat.cast_nonneg _) _)))

/-- Together with the later and vertical estimates, a finite per-stratum
encoding with twenty-three initial and eleven subsequent word addresses
proves the two-sided window. -/
theorem seven_fourths_of_unmarked_address_counts
    (counts : ∃ K D : ℕ, FirstUnmarkedAddressCount K D)
    (later : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) (fun ε m c S =>
      ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ d : ℕ in atTop, LaterActivationWordsAt power L ε d (m d) (retainedWith ε c S d)))
    (base : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.TransverseBaseTask)
    (unit : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.UnitPrefixPower) :
    CriticalWindow (1/4) := by
  obtain ⟨K,D,count⟩ := counts
  apply seven_fourths_of_unmarked_excess_matchings _ base unit
  intro m c fam
  let τ := sevenFourthsMomentSlack power
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds (by norm_num : 2 < power)
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hu : τ < 1/2 := by dsimp [τ]; linarith
  obtain ⟨B,hB,hb⟩ := calibrated_first_unmarked_of_address_counts K D count hτ hu fam
  obtain ⟨L,hL,hl⟩ := later fam
  let C := max B L
  have hBC : B ≤ C := le_max_left ..
  have hLC : L ≤ C := le_max_right ..
  refine ⟨C,hB.trans hBC,?_⟩
  filter_upwards [hb,hl] with d hb hl
  constructor
  · intro w
    exact (hb (HorizontalTasks.cappedTree τ d) (firstMomentTreeCutoff d) w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _))
  · intro n hn hD
    exact (hl n hn hD).imp
      (fun h => h.trans (mul_le_mul_of_nonneg_right hLC (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
      (fun h => h.trans (mul_le_mul_of_nonneg_right hLC (Real.rpow_nonneg (Nat.cast_nonneg _) _)))

end EllipsoidFitting.Roadmap
