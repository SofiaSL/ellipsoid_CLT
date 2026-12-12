import roadmap.critical_first_excess_descendants
import roadmap.critical_first_excess_coarsening_mass

/-! # Counting only inclusion-minimal positive-excess patterns

First remove a specified physically bounded family. In the complement the
coarsenings of every affordable column matching are themselves affordable.
Every remaining diagram refines to an inclusion-minimal member of the
complement, and the orbit weight of all its coarsenings is at most twice
its own weight. Only distinct column relations of these minimal members
enter the resulting estimate. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ShortCollision VerticalTailVariance
open private calibrated_merge_ratio scale from roadmap.critical_first_excess_coarsening_mass
open private calibrated_tier_affordable adaptive_feasible tierCovered from roadmap.critical_first_excess_column_tiers
open private excess_all excessFiber from roadmap.critical_first_excess_matchings
open private orderedMass_filter_le from roadmap.critical_filtered_eighth_words
open private excess_power_of_count from roadmap.critical_first_pattern_window

private noncomputable abbrev power : ℝ := 201/100
private noncomputable abbrev slack := sevenFourthsMomentSlack power
private abbrev Pos := Fin 16
private abbrev Trees := Pos → DerivationTree
private abbrev Pat (ts : Trees) := TraceOverlapPattern (Shapes ts)
private noncomputable abbrev selection {f : DerivationTree →₀ ℝ} (D : FirstExcessSelector f) (ε : ℝ) (d T : ℕ) (w : Pos → f.support) :=
  firstUnpaidExcessPatterns ε d T w \ D w

/-- After the specified paid diagrams have been removed, keep only minimal
members of that complement which the adaptive matching allowance does not cover. -/
noncomputable def firstPrimitiveExcessResidual {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ)
    (D : FirstExcessSelector f) : FirstExcessSelector f := fun w =>
  firstPrimitiveIn (selection D ε d T w) ∩ firstAdaptiveColumnsResidual power ε d T w

private noncomputable abbrev covered {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ) (w : Pos → f.support) :=
  tierCovered (firstAffordableColumnTier power ε d T w) ε d T w

private noncomputable abbrev upper {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ)
    (D : FirstExcessSelector f) : FirstExcessSelector f := fun w =>
  (selection D ε d T w).filter (fun p => ∃ b ∈ covered ε d T w, FirstPatternRefines b p)

private theorem calibrated_duplicate_ratio {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith slack c (witness hε hu).size d
      ∀ ts : Trees, (∀ i, ts i ∈ f.support) →
        (2:ℝ)^68/d*((64*(1+∑ i, (ts i).cost):ℕ):ℝ)^2 ≤ 1/2 := by
  have h := calibrated_merge_ratio 2 1 hε hu fam (by norm_num [slack,power,exponent,sevenFourthsMomentSlack,min_def])
  simpa only [Nat.cast_one,one_mul,scale] using h

private theorem pos {f : DerivationTree →₀ ℝ} {w : Pos → f.support} {ε : ℝ} {d T : ℕ}
    {p : Pat (fun i => (w i).val)} (hp : p ∈ firstUnpaidExcessPatterns ε d T w) :
    5 ≤ dimensionDeficit _ p := by
  simp only [firstUnpaidExcessPatterns,Finset.mem_filter,Finset.mem_univ,true_and] at hp
  obtain ⟨_,W,hW⟩ := hp
  have h : 4 < dimensionDeficit _ p := hW.2.1
  omega

private theorem primitive_cover {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ)
    (D : FirstExcessSelector f) (w : Pos → f.support) (p : Pat (fun i => (w i).val))
    (hp : p ∈ selection D ε d T w \ upper ε d T D w) :
    ∃ b ∈ firstPrimitiveExcessResidual ε d T D w, FirstPatternRefines b p := by
  obtain ⟨hp,miss⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨b,hb,ref⟩ := first_exists_primitive_refinement _ hp
  have hU := Finset.sdiff_subset (Finset.mem_filter.mp hb).1
  have hcov : b ∉ covered ε d T w := fun h => miss (Finset.mem_filter.mpr ⟨hp,b,h,ref⟩)
  exact ⟨b,Finset.mem_inter.mpr ⟨hb,Finset.mem_sdiff.mpr ⟨hU,hcov⟩⟩,ref⟩

private theorem excess_split {f : DerivationTree →₀ ℝ} (ε : ℝ) (d m T : ℕ) (F V : FirstExcessSelector f)
    (sub : ∀ w, V w ⊆ F w) :
    firstSelectedExcess ε d m T f F =
      firstSelectedExcess ε d m T f (fun w => F w \ V w) + firstSelectedExcess ε d m T f V := by
  unfold firstSelectedExcess
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun w _ => (Finset.sum_sdiff (sub w)).symm)

/-- Every positive descendant of an adaptively paid pattern can be included
in its physical removal, regardless of the column relation of the descendant. -/
theorem calibrated_first_adaptive_descendants {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstExcessSelector f), (∀ w, P w ⊆ firstUnpaidExcessPatterns slack d T w) →
        (∀ w p, p ∈ P w → ∃ b ∈ covered slack d T w, FirstPatternRefines b p) →
        |firstSelectedExcess slack d (m d) T f P| ≤ E*(d:ℝ)^(-power) := by
  let M : ℝ := (Nat.factorial 16:ℝ)*(1+(8:ℝ)^8)
  let H : ℝ := 2^341
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hH : 0 ≤ H := pow_nonneg (by norm_num) _
  refine ⟨H*(2*M),mul_nonneg hH (mul_nonneg (by norm_num) hM),?_⟩
  have small := calibrated_duplicate_ratio hε hu fam
  have hκ := first_root_row_excess_powers_at_201_100.2.2
  have afford := calibrated_tier_affordable 0 hε hu fam hκ (by norm_num : 0 < 4-power)
    (fun j _ => (first_excess_column_allowance_iff j _).mp le_rfl)
  filter_upwards [small,afford,calibrated_profile_inputs hε hu fam] with d ratio aff hd f₀ keep _ f T P sub parents
  let γ := aspect d (m d)
  let b := ⌊(d:ℝ)^(4-power)⌋₊
  have hf := fun (t : DerivationTree) (ht : t ∈ f.support) => hd.2.2.2.1 t (Finset.mem_filter.mp ht).1
  have hγ : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have horder := (orderedMass_filter_le γ hγ f₀ keep).trans hd.2.2.2.2.2.1
  have h8 : (orderedMass γ f)^8 ≤ 1 := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg _))) horder
  have budget (w : Pos → f.support) := adaptive_feasible power slack d T w (aff f (Finset.filter_subset _ _) T w)
  have disc (w : Pos → f.support) := first_positive_descendants_weight _ (covered slack d T w) (P w)
    (fun _ h => pos (Finset.mem_filter.mp h).1) (parents w) ((2:ℝ)^68/d) (by positivity)
    (ratio _ (fun i => (Finset.mem_filter.mp (w i).property).1))
  have paid := firstSelectedExcess_le_matchings hd.1 hd.2.1 slack T f hf P sub (2*b) (by positivity)
    (fun w => (disc w).trans ((mul_le_mul_of_nonneg_left (budget w) (by norm_num)).trans_eq (mul_assoc ..).symm))
  have hz : (0:ℝ) < d := by exact_mod_cast hd.1
  have hb : (b:ℝ) ≤ (d:ℝ)^(4-power) := Nat.floor_le (Real.rpow_nonneg hz.le _)
  have hb' := mul_le_mul_of_nonneg_left hb (show (0:ℝ)≤2 by norm_num)
  have mass := mul_le_of_le_one_right hM h8
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hb' (div_nonneg hH (by positivity : (0:ℝ)≤ d^4)))
    mass (by dsimp [M]; unfold orderedMass; positivity) (by positivity)
  apply paid.trans (h.trans_eq ?_)
  rw [Real.rpow_sub hz,Real.rpow_ofNat,Real.rpow_neg hz.le]
  field_simp [hz.ne', (Real.rpow_pos_of_pos hz power).ne']

/-- Uniformly over all removals, the signed first excess is bounded by
their physical cost plus a fixed matching cost and the distinct columns
of the inclusion-minimal residual. -/
theorem calibrated_first_excess_of_generator_columns {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (D Q : FirstExcessSelector f) (C : ℝ),
        (∀ w b, b ∈ Q w → 5 ≤ dimensionDeficit _ b ∧ Nonempty (OverlapWickWitness b)) →
        (∀ w p, p ∈ firstPrimitiveExcessResidual slack d T D w → ∃ b ∈ Q w, FirstPatternRefines b p) →
        firstSelectedExcessCircleCount d f Q ≤ C*(d:ℝ)^(7547/4800:ℝ) →
        firstUnpaidExcessEighthWords slack d (m d) T f ≤
          |firstSelectedExcess slack d (m d) T f (fun w => firstUnpaidExcessPatterns slack d T w ∩ D w)| +
          B*(1+C)*(d:ℝ)^(-power) := by
  obtain ⟨E,hE,had⟩ := calibrated_first_adaptive_descendants hε hu fam
  obtain ⟨A,hA,rows⟩ := calibrated_first_excess_root_pair_circle_transfer hε hu fam
  let K : ℝ := 2^330*Real.exp 1
  let B := E+2*K*A
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg (by norm_num) _) (Real.exp_pos _).le
  have hb : 0 ≤ 2*K*A := mul_nonneg (mul_nonneg (by norm_num) hK) hA
  refine ⟨B,add_nonneg hE hb,?_⟩
  filter_upwards [had,rows,calibrated_duplicate_ratio hε hu fam,calibrated_first_selected_excess_count hε hu fam,
    eventually_gt_atTop (0:ℕ)] with d paid hrows ratio physical hd f₀ keep _ f T D Q C valid cover test
  let U := firstUnpaidExcessPatterns (f:=f) slack d T
  let F := selection D slack d T
  let V := upper slack d T D
  let R : FirstExcessSelector f := fun w => F w \ V w
  let X := firstSelectedExcess slack d (m d) T f
  have hz : (0:ℝ) < d := by exact_mod_cast hd
  have h66 (w : Pos → f.support) := (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (show (2:ℝ)^66 ≤ 2^68 from pow_le_pow_right₀ (by norm_num) (by decide)) hz.le)
    (sq_nonneg _)).trans (ratio _ (fun i => (Finset.mem_filter.mp (w i).property).1))
  have sub (w) : R w ⊆ U w := Finset.sdiff_subset.trans Finset.sdiff_subset
  have count : firstSelectedExcessCount d f R ≤ 2*firstSelectedExcessCount d f Q := by
    unfold firstSelectedExcessCount
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    rw [mul_left_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply first_positive_descendants_weight _ (Q w) (R w) (fun b h => (valid w b h).1) _ _ (by positivity) (h66 w)
    intro p hp
    obtain ⟨a,ha,ref⟩ := primitive_cover slack d T D w p hp
    obtain ⟨b,hb,pre⟩ := cover w a ha
    exact ⟨b,hb,pre.1.trans ref.1,pre.2.trans ref.2⟩
  have row := hrows f (Finset.filter_subset _ _) Q (fun w p h => (valid w p h).2)
  have cpp := first_root_row_excess_powers_at_201_100.1
  have scale : (d:ℝ)^(5*exponent slack)*(d:ℝ)^(7547/4800:ℝ) = (d:ℝ)^(4-power) := by
    rw [←Real.rpow_add hz]; congr 1; dsimp only [slack,power]; linarith only [cpp]
  have size : firstSelectedExcessCount d f R ≤ (2*A*C)*(d:ℝ)^(4-power) := by
    apply count.trans
    have h := row.trans (mul_le_mul_of_nonneg_left test (mul_nonneg hA (Real.rpow_nonneg hz.le _)))
    apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)).trans_eq
    rw [←scale]; ring
  have est := excess_power_of_count hz hK (physical f (Finset.filter_subset _ _) T R sub) size
  have hV := (abs_le.mp (paid keep T V (fun _ => (Finset.filter_subset _ _).trans Finset.sdiff_subset)
    (fun _ _ h => (Finset.mem_filter.mp h).2))).2
  have split1 : firstUnpaidExcessEighthWords slack d (m d) T f = X F + X (fun w => U w ∩ D w) := by
    rw [excess_all,excess_split slack d (m d) T U (fun w => U w ∩ D w) (fun _ => Finset.inter_subset_left)]
    congr 2; funext w; ext p; simp [F,U,selection]
  have split2 := excess_split slack d (m d) T F V (fun _ => Finset.filter_subset _ _)
  have hc : 0 ≤ C := by
    have hn : 0 ≤ firstSelectedExcessCircleCount d f Q := by
      unfold firstSelectedExcessCircleCount
      apply Finset.sum_nonneg
      intro w _
      apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg (by unfold firstExcessCircleRatio; positivity) _) (Nat.cast_nonneg _))
    exact nonneg_of_mul_nonneg_left (hn.trans test) (Real.rpow_pos_of_pos hz _)
  have pospow := Real.rpow_nonneg hz.le (-power)
  have slackC := mul_nonneg (mul_nonneg hE hc) pospow
  have slackA := mul_nonneg hb pospow
  change X F = X R + X V at split2
  rw [split1,split2]
  change X R+X V+X _ ≤ _
  change X R ≤ _ at est
  change X V ≤ E*(d:ℝ)^(-power) at hV
  change _ ≤ |X (fun w => U w ∩ D w)| + B*(1+C)*(d:ℝ)^(-power)
  dsimp only [B]
  linarith only [est,hV,le_abs_self (X (fun w => U w ∩ D w)),slackC,slackA]

/-- Uniformly over all removals, the signed first excess is bounded by
their physical cost plus a fixed matching cost and the distinct columns
of the inclusion-minimal residual. -/
theorem calibrated_first_excess_of_primitive_columns {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (D : FirstExcessSelector f) (C : ℝ),
        firstSelectedExcessCircleCount d f (firstPrimitiveExcessResidual slack d T D) ≤ C*(d:ℝ)^(7547/4800:ℝ) →
        firstUnpaidExcessEighthWords slack d (m d) T f ≤
          |firstSelectedExcess slack d (m d) T f (fun w => firstUnpaidExcessPatterns slack d T w ∩ D w)| +
          B*(1+C)*(d:ℝ)^(-power) := by
  obtain ⟨B,hB,h⟩ := calibrated_first_excess_of_generator_columns hε hu fam
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with d hd f₀ keep _ f T D C test
  let P := firstPrimitiveExcessResidual slack d T D
  have sub (w) : P w ⊆ firstUnpaidExcessPatterns slack d T w := Finset.inter_subset_right.trans Finset.sdiff_subset
  exact hd keep T D P C (fun w b h => ⟨pos (sub w h),(first_unpaid_excess_middle (sub w h)).1⟩)
    (fun _ p hp => ⟨p,hp,le_rfl,le_rfl⟩) test

end EllipsoidFitting.Roadmap.ProfileEscape
