import roadmap.critical_first_costed_column_tier
import roadmap.critical_first_split_coarsening_mass
import roadmap.critical_first_primitive_excess_count

/-! # Paying for positive-excess matchings with every tree cost

Weight each coefficient by its tree's cost before applying the matched-tree
Schur bound. Its ordered mass is exactly the retained second cost moment.
This multiplies the available full-tree and stem matching budget of every
word by the product of all sixteen original tree costs.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical ActualMixedCollision
  ShortCollision HorizontalJoin VerticalTailVariance
open private symmetricWeight from roadmap.critical_first_minimum_matchings
open private stem_all_pair_mass from roadmap.critical_first_stem_matchings
open private costMoment_filter_le from roadmap.critical_first_branch_moments
open private weighted_capacity from roadmap.critical_first_excess_matchings

open private calibrated_duplicate_ratio pos excess_split from roadmap.critical_first_primitive_excess_count
open private tierCovered calibrated_tier_affordable adaptive_feasible from roadmap.critical_first_excess_column_tiers

private abbrev Pos := Fin 16
private abbrev Trees := Pos → DerivationTree
private noncomputable abbrev old (ts : Trees) := firstMatchingBudget ts+firstStemMatchingBudget ts

/-- The optional number of choices of one address in each of the sixteen
trees multiplies the original full and stem matching capacity. -/
noncomputable def firstCostedExcessMatchingBudget (ts : Trees) : ℕ :=
  (∏ i, (ts i).cost)*old ts

private noncomputable abbrev costWeighted (f : DerivationTree →₀ ℝ) : DerivationTree →₀ ℝ where
  support := f.support
  toFun t := (t.cost:ℝ)*f t
  mem_support_toFun t := by simp [Finsupp.mem_support_iff,(Nat.cast_ne_zero.mpr t.cost_pos.ne' : (t.cost:ℝ) ≠ 0)]

private theorem ordered_cost (γ : ℝ) (f : DerivationTree →₀ ℝ) :
    orderedMass γ (costWeighted f) = FiniteForcing.costMoment γ f := by
  apply Finset.sum_congr rfl
  intro t _
  change γ^t.cost*((t.cost:ℝ)*f t)^2 = _
  ring

/-- The actual sixteen-word tree measure pays the enlarged budget from the
second moment, for every finitely supported proper family. -/
theorem first_costed_excess_matching_mass {f : DerivationTree →₀ ℝ} (γ : ℝ) (hγ : 0 ≤ γ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) :
    (∑ w : Pos → f.support, symmetricWeight γ w * firstCostedExcessMatchingBudget (fun i => (w i).val)) ≤
      (Nat.factorial 16:ℝ)*(1+(8:ℝ)^8)*(FiniteForcing.costMoment γ f)^8 := by
  let g := costWeighted f
  have h := stem_all_pair_mass (f:=g) γ hγ hf
  rw [ordered_cost] at h
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro w _
  let w' : Pos → g.support := w
  let ts := fun i => (w i).val
  have factor : symmetricWeight (f:=g) γ w' = symmetricWeight γ w*(∏ i, ((ts i).cost:ℝ)) := by
    unfold symmetricWeight
    dsimp only
    change (Real.sqrt γ)^_*|∏ i, (ts i).cost*(f (ts i))| * _ = _
    rw [Finset.prod_mul_distrib,abs_mul,abs_of_nonneg (show 0 ≤ ∏ i, ((ts i).cost:ℝ) from
      Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))]
    ring
  change symmetricWeight γ w*(firstCostedExcessMatchingBudget ts:ℝ) ≤ symmetricWeight (f:=g) γ w'*(old ts:ℝ)
  rw [factor,firstCostedExcessMatchingBudget,Nat.cast_mul,Nat.cast_prod,mul_assoc]

/-- This is an unbounded enlargement even on words whose old matching
budget is already positive. A constant word of growing bare stems witnesses
each prescribed improvement factor. -/
theorem first_costed_excess_matching_strict (N : ℕ) :
    ∃ ts : Trees, 0 < old ts ∧ N*old ts < firstCostedExcessMatchingBudget ts := by
  let t : DerivationTree := .node N []
  let ts : Trees := fun _ => t
  have ht : t.cost=N+1 := by simp [t,DerivationTree.cost_node,Nat.add_comm]
  have full : 0 < firstMatchingBudget ts := (firstMatchingBudget_pos_iff _).mpr
    ⟨Equiv.refl _,fun i => ⟨BipartiteShape.Iso.refl _⟩⟩
  have ho : 0 < old ts := full.trans_le (Nat.le_add_right ..)
  refine ⟨ts,ho,?_⟩
  apply Nat.mul_lt_mul_of_pos_right _ ho
  change N < ∏ _ : Pos, t.cost
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ht]
  exact (Nat.lt_succ_self N).trans_le (Nat.le_pow (by decide : 0 < 16))

/-- An arbitrary chosen excess pattern family may spend a multiple of
d^(4-p) times the enlarged matching capacity on each word. -/
theorem calibrated_first_excess_costed_matching_budget {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (p C : ℝ) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstExcessSelector f), (∀ w, P w ⊆ firstUnpaidExcessPatterns ε d T w) →
      (∀ w, (∑ a ∈ P w, firstExcessMatchingWeight d (fun i => (w i).val) a) ≤
        C*(d:ℝ)^(4-p)*firstCostedExcessMatchingBudget (fun i => (w i).val)) →
      |firstSelectedExcess ε d (m d) T f P| ≤ B*(d:ℝ)^(-p) := by
  let M := (Nat.factorial 16:ℝ)*(1+(8:ℝ)^8)*(300000000:ℝ)^8
  refine ⟨2^341*C*M,by dsimp [M]; positivity,?_⟩
  filter_upwards [calibrated_profile_inputs hε hu fam] with d hd f₀ keep _ f T P live price
  let γ := aspect d (m d)
  have pos : (0:ℝ) < d := by exact_mod_cast hd.1
  have hγ : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have proper (t) (ht : t ∈ f.support) := hd.2.2.2.1 t (Finset.mem_filter.mp ht).1
  have cost := (costMoment_filter_le hγ f₀ keep).trans hd.2.2.2.2.2.2
  have c0 : 0 ≤ FiniteForcing.costMoment γ f := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)) (sq_nonneg _)
  have summable : (∑ w : Pos → f.support, symmetricWeight γ w * firstCostedExcessMatchingBudget (fun i => (w i).val)) ≤ M :=
    (first_costed_excess_matching_mass γ hγ proper).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c0 cost 8) (by positivity))
  let b := C*(d:ℝ)^(4-p)
  have hb : 0 ≤ b := mul_nonneg hC (Real.rpow_nonneg pos.le _)
  have total : (∑ w, symmetricWeight γ w*∑ a ∈ P w, firstExcessMatchingWeight d (fun i => (w i).val) a) ≤ b*M := by
    apply le_trans _ (mul_le_mul_of_nonneg_left summable hb)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    have nonneg : 0 ≤ symmetricWeight γ w := by dsimp [symmetricWeight]; positivity
    exact (mul_le_mul_of_nonneg_left (price w) nonneg).trans_eq (mul_left_comm ..)
  apply (first_selected_excess_le_word_weight hd.1 hd.2.1 ε T f P live).trans
  apply (mul_le_mul_of_nonneg_left total (by positivity)).trans_eq
  dsimp only [b]
  rw [Real.rpow_sub pos,Real.rpow_ofNat,Real.rpow_neg pos.le]
  field_simp [pos.ne', (Real.rpow_pos_of_pos pos p).ne']

/-- The best affordable part of any incoming residual maximizes the
discounted orbit mass removed. Its use of the budget is a finite choice
on the given word. -/
noncomputable def firstCostedExcessCovered {f : DerivationTree →₀ ℝ} (p : ℝ) (d : ℕ) (P : FirstExcessSelector f) :
    FirstExcessSelector f := fun w =>
  (weighted_capacity (P w) (firstExcessMatchingWeight d (fun i => (w i).val)) (firstExcessOrbitMass d w)
    ((d:ℝ)^(4-p)*firstCostedExcessMatchingBudget (fun i => (w i).val)) (by positivity)).choose

theorem first_costed_excess_covered_spec {f : DerivationTree →₀ ℝ} (p : ℝ) (d : ℕ) (P : FirstExcessSelector f)
    (w : Pos → f.support) :
    let ts := fun i => (w i).val
    let U := firstCostedExcessCovered p d P w
    U ⊆ P w ∧ (∑ a ∈ U, firstExcessMatchingWeight d ts a) ≤ (d:ℝ)^(4-p)*firstCostedExcessMatchingBudget ts ∧
    ∀ V ⊆ P w, (∑ a ∈ V, firstExcessMatchingWeight d ts a) ≤ (d:ℝ)^(4-p)*firstCostedExcessMatchingBudget ts →
      firstExcessOrbitMass d w V ≤ firstExcessOrbitMass d w U :=
  (weighted_capacity (P w) (firstExcessMatchingWeight d (fun i => (w i).val)) (firstExcessOrbitMass d w)
    ((d:ℝ)^(4-p)*firstCostedExcessMatchingBudget (fun i => (w i).val)) (by positivity)).choose_spec

private noncomputable abbrev power : ℝ := 201/100
private noncomputable abbrev slack := sevenFourthsMomentSlack power

private noncomputable abbrev adaptive {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ)
    (w : Pos → f.support) := tierCovered (firstAffordableColumnTier power ε d T w) ε d T w

private noncomputable abbrev fixedColumns {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ)
    (w : Pos → f.support) := adaptive ε d T w ∪ firstCostedColumnSector ε d T w

/-- Candidates for the additional matching allocation left over after the
specified removal and every coarsening of an adaptively matched base. -/
noncomputable def firstCostedMatchingCandidates {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ)
    (D : FirstExcessSelector f) : FirstExcessSelector f := fun w =>
  (firstUnpaidExcessPatterns ε d T w \ D w).filter (fun p => ¬∃ b ∈ fixedColumns ε d T w, FirstPatternRefines b p)

/-- Retain the earlier matched tiers and the explicit nineteen-to-thirty-four address
sector outside the removal, and spend a fresh
cost-weighted allowance on an orbit-maximizing subset of the candidates. -/
noncomputable def firstCostedMatchingBases {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ)
    (D : FirstExcessSelector f) : FirstExcessSelector f := fun w =>
  (fixedColumns ε d T w \ D w) ∪ firstCostedExcessCovered power d (firstCostedMatchingCandidates ε d T D) w

private theorem costed_base_subset {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ) (D : FirstExcessSelector f)
    (w : Pos → f.support) : firstCostedMatchingBases ε d T D w ⊆ firstUnpaidExcessPatterns ε d T w \ D w := by
  intro p hp
  rcases Finset.mem_union.mp hp with h|h
  · obtain ⟨h,miss⟩ := Finset.mem_sdiff.mp h
    rcases Finset.mem_union.mp h with h|h <;> exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h).1,miss⟩
  · exact (Finset.mem_filter.mp ((first_costed_excess_covered_spec ..).1 h)).1

/-- Coarsenings of any base in the augmented matching allocation. -/
noncomputable def firstCostedMatchingDescendants {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ)
    (D : FirstExcessSelector f) : FirstExcessSelector f := fun w =>
  (firstUnpaidExcessPatterns ε d T w).filter (fun p => ∃ b ∈ firstCostedMatchingBases ε d T D w, FirstPatternRefines b p)

private theorem old_le_costed (ts : Trees) : old ts ≤ firstCostedExcessMatchingBudget ts := by
  have ht : 0 < ∏ i, (ts i).cost := Finset.prod_pos (fun i _ => (ts i).cost_pos)
  exact Nat.le_mul_of_pos_left _ ht

/-- All positive descendants of all selected bases are paid at the target
power, uniformly over the part already removed from the word. -/
theorem calibrated_first_costed_matching_descendants {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (D P : FirstExcessSelector f), (∀ w, P w ⊆ firstCostedMatchingDescendants slack d T D w) →
        |firstSelectedExcess slack d (m d) T f P| ≤ B*(d:ℝ)^(-power) := by
  obtain ⟨B,hB,pay⟩ := calibrated_first_excess_costed_matching_budget hε hu fam power 6 (by norm_num)
  refine ⟨B,hB,?_⟩
  have afford := calibrated_tier_affordable 0 hε hu fam first_root_row_excess_powers_at_201_100.2.2
    (by norm_num : 0 < 4-power) (fun j _ => (first_excess_column_allowance_iff j _).mp le_rfl)
  filter_upwards [pay,afford,calibrated_duplicate_ratio hε hu fam,calibrated_first_costed_column_sector hε hu fam] with d pay aff ratio column f₀ keep _ f T D P sub
  apply pay keep T P (fun w => (sub w).trans (Finset.filter_subset _ _))
  intro w
  let ts := fun i => (w i).val
  let price := firstExcessMatchingWeight d ts
  let A := adaptive slack d T w
  let Q := firstCostedMatchingCandidates slack d T D
  let V := firstCostedExcessCovered power d Q w
  let K := (d:ℝ)^(4-power)*(firstCostedExcessMatchingBudget ts:ℝ)
  have hp (a) : 0 ≤ price a := by dsimp [price,firstExcessMatchingWeight]; positivity
  have hA := adaptive_feasible power slack d T w (aff f (Finset.filter_subset _ _) T w)
  have hK : (∑ a ∈ A, price a) ≤ K := hA.trans (mul_le_mul (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (show (old ts:ℝ) ≤ firstCostedExcessMatchingBudget ts by exact_mod_cast old_le_costed ts)
    (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hc : (∑ a ∈ firstCostedColumnSector slack d T w, price a) ≤ K := column f (Finset.filter_subset _ _) T w
  have hF : (∑ a ∈ fixedColumns slack d T w, price a) ≤ K+K := by
    have eq := Finset.sum_union_inter (s₁:=A) (s₂:=firstCostedColumnSector slack d T w) (f:=price)
    have nn : 0 ≤ ∑ a ∈ A ∩ firstCostedColumnSector slack d T w, price a := Finset.sum_nonneg (fun a _ => hp a)
    change (∑ a ∈ A ∪ firstCostedColumnSector slack d T w, price a) ≤ K+K
    linarith only [eq,nn,hK,hc]
  have hV : (∑ a ∈ V, price a) ≤ K := (first_costed_excess_covered_spec power d Q w).2.1
  have hU : (∑ a ∈ firstCostedMatchingBases slack d T D w, price a) ≤ (K+K)+K := by
    let S := fixedColumns slack d T w \ D w
    have hs : (∑ a ∈ S, price a) ≤ K+K :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun a _ _ => hp a)).trans hF
    have hunion := Finset.sum_union_inter (s₁:=S) (s₂:=V) (f:=price)
    have hint : 0 ≤ ∑ a ∈ S ∩ V, price a := Finset.sum_nonneg (fun a _ => hp a)
    change (∑ a ∈ S ∪ V, price a) ≤ (K+K)+K
    linarith only [hunion,hint,hs,hV]
  have desc := first_positive_descendants_weight ts (firstCostedMatchingBases slack d T D w) (P w)
    (fun _ h => pos (Finset.sdiff_subset (costed_base_subset slack d T D w h)))
    (fun _ h => (Finset.mem_filter.mp (sub w h)).2) ((2:ℝ)^68/d) (by positivity)
    (ratio ts (fun i => (Finset.mem_filter.mp (w i).property).1))
  apply desc.trans ((mul_le_mul_of_nonneg_left hU (by norm_num : (0:ℝ)≤2)).trans_eq ?_)
  dsimp only [K]; ring

/-- The full paid selector consists of the growing split neighborhood and
all descendants of the cost-weighted matching allocation outside it. -/
noncomputable def firstSplitCostedExcessRemoval {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ) :
    FirstExcessSelector f := fun w => firstGrowingSplitCoarsenings (fun i => (w i).val) ∪
      firstCostedMatchingDescendants ε d T (fun v => firstGrowingSplitCoarsenings (fun i => (v i).val)) w

/-- Every base of the old adaptive tiers and of the explicitly cost-weighted
column sector is included in the combined removal. -/
theorem first_costed_fixed_columns_removed {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ) (w : Pos → f.support) :
    fixedColumns ε d T w ⊆ firstSplitCostedExcessRemoval ε d T w := by
  intro a ha
  by_cases hg : a ∈ firstGrowingSplitCoarsenings (fun i => (w i).val)
  · exact Finset.mem_union_left _ hg
  · apply Finset.mem_union_right
    have live : a ∈ firstUnpaidExcessPatterns ε d T w := by
      rcases Finset.mem_union.mp ha with h|h <;> exact (Finset.mem_filter.mp h).1
    exact Finset.mem_filter.mpr ⟨live,a,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,hg⟩),le_rfl,le_rfl⟩

/-- Physical payment of any subfamily of the combined growing-split and
cost-weighted matching selector on either calibrated sample. -/
theorem calibrated_first_split_costed_removal {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstExcessSelector f), (∀ w, P w ⊆ firstUnpaidExcessPatterns slack d T w) →
        (∀ w, P w ⊆ firstSplitCostedExcessRemoval slack d T w) →
        |firstSelectedExcess slack d (m d) T f P| ≤ B*(d:ℝ)^(-power) := by
  obtain ⟨A,hA,split⟩ := calibrated_first_excess_growing_splits hε hu fam
  obtain ⟨B,hB,bases⟩ := calibrated_first_costed_matching_descendants hε hu fam
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [split,bases,eventually_ge_atTop (1:ℕ)] with d split bases hd f₀ keep _ f T P sub paid
  let D : FirstExcessSelector f := fun w => firstGrowingSplitCoarsenings (fun i => (w i).val)
  let F : FirstExcessSelector f := fun w => P w ∩ D w
  have hF (w) : F w ⊆ P w := Finset.inter_subset_left
  have red (w) : P w \ F w ⊆ firstCostedMatchingDescendants slack d T D w := by
    intro p hp
    obtain ⟨hp,miss⟩ := Finset.mem_sdiff.mp hp
    exact (Finset.mem_union.mp (paid w hp)).resolve_left (fun h => miss (Finset.mem_inter.mpr ⟨hp,h⟩))
  have h1 := split keep T F (fun w => (hF w).trans (sub w)) (fun _ => Finset.inter_subset_right)
  have h2 := bases keep T D (fun w => P w \ F w) red
  have hdec := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1:ℝ) ≤ d)
    (by norm_num [power] : -(9977/4800:ℝ) ≤ -power)) hA
  rw [excess_split slack d (m d) T P F hF]
  exact (abs_add_le ..).trans ((add_le_add h2 (h1.trans hdec)).trans_eq (by ring))

end EllipsoidFitting.Roadmap.ProfileEscape
