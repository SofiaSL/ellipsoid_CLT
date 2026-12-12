import roadmap.critical_first_unmarked_excess_window
import roadmap.critical_first_unmarked_ideal_count

/-! # Summing all positive generators with a zero-deficit Wick quotient

A single witness whose unmarked quotient has deficit zero puts the generator
in the ideal-overlap count. Eight local contacts then recover that generator.
The cost-weighted matching moment sums these generators together with every
positive descendant on both calibrated samples at order d to the minus four. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ShortCollision VerticalTailVariance MinimalMarkedWick
open private noMarks noMarks_realized from roadmap.critical_nonback_deficit_mass
open private calibrated_duplicate_ratio from roadmap.critical_first_primitive_excess_count
open private geom from roadmap.critical_first_ordered_columns

private abbrev Trees := Fin 16 → DerivationTree
private abbrev Pat (ts : Trees) := TraceOverlapPattern (Shapes ts)
private noncomputable abbrev gap (ts : Trees) (p : Pat ts) := (dimensionDeficit ts p).toNat-5
private noncomputable abbrev power : ℝ := 201/100
private noncomputable abbrev slack := sevenFourthsMomentSlack power

/-- Existence of a witness that generates an ideal overlap before the eight copy contacts. -/
def FirstAdmitsIdealWick {ts : Trees} (p : Pat ts) : Prop :=
  ∃ W : OverlapWickWitness p, dimensionDeficit ts (firstUnmarkedWickQuotient W) = 0

private noncomputable def ideals (ts : Trees) := Finset.univ.filter (fun p : Pat ts =>
  overlapMoment 1 p ≠ 0 ∧ dimensionDeficit ts p=0)

private theorem ideals_card (ts : Trees) : (ideals ts).card ≤ 2^16*firstMatchingBudget ts := by
  let ev (p : ideals ts) : IdealOverlap ts 1 := ⟨p.val,(Finset.mem_filter.mp p.property).2⟩
  have h := Nat.card_le_card_of_injective ev (fun _ _ he => Subtype.ext (congrArg (fun z : IdealOverlap ts 1 => z.val) he))
  rw [Nat.card_eq_finsetCard] at h
  exact h.trans (first_ideal_wick_quotients_card ts)

private theorem ideal_cover {ts : Trees} {p : Pat ts} (h : FirstAdmitsIdealWick p) :
    ∃ W : OverlapWickWitness p, firstUnmarkedWickQuotient W ∈ ideals ts := by
  obtain ⟨W,hw⟩ := h
  have V : OverlapWickWitness (firstUnmarkedWickQuotient W) := MinimalMarkedWick.witness W (noMarks ts) (noMarks_realized ts p)
  exact ⟨W,Finset.mem_filter.mpr ⟨Finset.mem_univ _,overlapMoment_ne_zero_of_witness ts (by decide) _ V,hw⟩⟩

private theorem attainable {ts : Trees} (F : Finset (Pat ts)) (live : F ⊆ firstLivePatterns ts) :
    ∃ I, FirstUnmarkedWickCover F I ∧ I.card=firstUnmarkedCoverCount F := by
  have h : ∃ n : ℕ, ∃ I, FirstUnmarkedWickCover F I ∧ I.card=n := by
    refine ⟨_,Finset.univ,?_,rfl⟩
    intro p hp
    obtain ⟨W⟩ := (Finset.mem_filter.mp (live hp)).2.2
    exact ⟨W,Finset.mem_univ _⟩
  rw [firstUnmarkedCoverCount,dite_eq_left h]
  exact Nat.find_spec h

/-- Zero-deficit quotients add at most the cardinality of the ideal overlap
family, uniformly over the original positive deficit. -/
theorem first_unmarked_cover_count_le_positive (ts : Trees) (F : Finset (Pat ts)) (live : F ⊆ firstLivePatterns ts) :
    firstUnmarkedCoverCount F ≤ firstUnmarkedCoverCount (F.filter (fun p => ¬FirstAdmitsIdealWick p)) +
      2^16*firstMatchingBudget ts := by
  let G := F.filter (fun p => ¬FirstAdmitsIdealWick p)
  obtain ⟨I,cover,card⟩ := attainable G ((Finset.filter_subset _ _).trans live)
  have both : FirstUnmarkedWickCover F (I ∪ ideals ts) := by
    intro p hp
    by_cases h : FirstAdmitsIdealWick p
    · obtain ⟨W,hw⟩ := ideal_cover h
      exact ⟨W,Finset.mem_union_right _ hw⟩
    · obtain ⟨W,hw⟩ := cover p (Finset.mem_filter.mpr ⟨hp,h⟩)
      exact ⟨W,Finset.mem_union_left _ hw⟩
  exact (first_unmarked_cover_count_le both).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add card.le (ideals_card ts)))

/-- The discounted unmarked count after removing every generator with an
ideal witness, retaining the original deficit of each surviving generator. -/
noncomputable def firstPositiveUnmarkedExcessWeight {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ)
    (w : Fin 16 → f.support) : ℝ :=
  let ts := fun i => (w i).val
  let F := firstGeneratedExcessResidual ε d T w
  ∑ j ∈ F.image (gap ts), ((2:ℝ)^68/d)^j *
    (firstUnmarkedCoverCount ((F.filter (fun p => gap ts p=j)).filter (fun p => ¬FirstAdmitsIdealWick p)):ℝ)

theorem first_unmarked_weight_le_positive (ε : ℝ) (d T : ℕ) {f : DerivationTree →₀ ℝ}
    (w : Fin 16 → f.support) (hd : (2:ℝ)^68/d ≤ 1/2) :
    firstUnmarkedExcessWeight ε d T w ≤ firstPositiveUnmarkedExcessWeight ε d T w +
      2*((2^16:ℕ):ℝ)*(firstMatchingBudget (fun i => (w i).val):ℝ) := by
  let ts := fun i => (w i).val
  let F := firstGeneratedExcessResidual ε d T w
  let J := F.image (gap ts)
  let G (j : ℕ) := F.filter (fun p => gap ts p=j)
  let N := ((2^16:ℕ):ℝ)*(firstMatchingBudget ts:ℝ)
  let α := (2:ℝ)^68/d
  have ha : 0 ≤ α := by dsimp [α]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have h (j : ℕ) : (firstUnmarkedCoverCount (G j):ℝ) ≤
      (firstUnmarkedCoverCount ((G j).filter (fun p => ¬FirstAdmitsIdealWick p)):ℝ)+N := by
    have c := first_unmarked_cover_count_le_positive ts (G j) (fun _ hp =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)
    change (firstUnmarkedCoverCount (G j):ℝ) ≤ (((firstUnmarkedCoverCount ((G j).filter (fun p => ¬FirstAdmitsIdealWick p))):ℕ):ℝ) + ((2^16:ℕ):ℝ)*(firstMatchingBudget ts:ℝ)
    rw [←Nat.cast_mul,←Nat.cast_add]
    exact Nat.cast_le.mpr c
  have geom' : (∑ j ∈ J, α^j) ≤ 2 :=
    (Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ ha hd j)).trans (geom J)
  change (∑ j ∈ J, α^j*(firstUnmarkedCoverCount (G j):ℝ)) ≤ _ + _
  calc
    _ ≤ ∑ j ∈ J, α^j*((firstUnmarkedCoverCount ((G j).filter (fun p => ¬FirstAdmitsIdealWick p)):ℝ)+N) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (pow_nonneg ha j))
    _ = firstPositiveUnmarkedExcessWeight ε d T w + (∑ j ∈ J, α^j)*N := by
      simp_rw [mul_add]; rw [Finset.sum_add_distrib,Finset.sum_mul]; rfl
    _ ≤ _ := add_le_add_right ((mul_le_mul_of_nonneg_right geom' hN).trans_eq (mul_assoc ..).symm) _

/-- The intrinsic positive generators that admit at least one ideal witness. -/
noncomputable def firstIdealWickGenerators (ts : Trees) :=
  (firstPrimitiveIn (firstLivePatterns ts)).filter (fun b => 5 ≤ dimensionDeficit ts b ∧ FirstAdmitsIdealWick b)

theorem first_ideal_wick_generators_card (ts : Trees) :
    (firstIdealWickGenerators ts).card ≤ (10^8*2^16)*firstCostedExcessMatchingBudget ts := by
  let G := firstIdealWickGenerators ts
  have card := first_unmarked_generator_card ts G (Finset.filter_subset _ _)
  have cov : FirstUnmarkedWickCover G (ideals ts) := fun _ h => ideal_cover (Finset.mem_filter.mp h).2.2
  apply (card.trans (Nat.mul_le_mul_left _ ((first_unmarked_cover_count_le cov).trans (ideals_card ts)))).trans
  calc (10^8*∏ i, (ts i).cost)*(2^16*firstMatchingBudget ts) =
         (10^8*2^16)*((∏ i, (ts i).cost)*firstMatchingBudget ts) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right ..))

/-- All positive physical descendants of these generators, at all deficits,
have total absolute signed contribution of order d to the minus four. -/
theorem calibrated_first_excess_ideal_wick_descendants {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstExcessSelector f), (∀ w, P w ⊆ firstUnpaidExcessPatterns slack d T w) →
      (∀ w p, p ∈ P w → ∃ b ∈ firstIdealWickGenerators (fun i => (w i).val), FirstPatternRefines b p) →
      |firstSelectedExcess slack d (m d) T f P| ≤ B*(d:ℝ)^(-(4:ℝ)) := by
  let K : ℕ := 10^8*2^16
  obtain ⟨B,hB,est⟩ := calibrated_first_excess_costed_matching_budget hε hu fam 4 (2*(K:ℝ)) (by positivity)
  refine ⟨B,hB,?_⟩
  filter_upwards [est,calibrated_duplicate_ratio hε hu fam] with d h small f₀ keep _ f T P live cover
  apply h keep T P live
  intro w
  let ts := fun i => (w i).val
  let G := firstIdealWickGenerators ts
  let α := (2:ℝ)^68/d
  have ha : 0 ≤ α := by dsimp [α]; positivity
  have ratio := small ts (fun i => (Finset.mem_filter.mp (w i).property).1)
  have h1 : α ≤ 1 := by
    have ge : (1:ℝ) ≤ ((64*(1+∑ i, (ts i).cost):ℕ):ℝ) := by exact_mod_cast (show 1≤64*(1+∑ i, (ts i).cost) by omega)
    exact ((le_mul_of_one_le_right ha (one_le_pow₀ ge)).trans ratio).trans (by norm_num)
  have desc := first_positive_descendants_weight ts G (P w) (fun b hb => (Finset.mem_filter.mp hb).2.1)
    (cover w) α ha ratio
  have hG : (∑ b ∈ G, α^(gap ts b)) ≤ (G.card:ℝ) := by
    simpa using Finset.sum_le_sum (s:=G) (fun b _ => (pow_le_one₀ ha h1 : α^(gap ts b) ≤ 1))
  have hc : (G.card:ℝ) ≤ (K:ℝ)*(firstCostedExcessMatchingBudget ts:ℝ) := by exact_mod_cast first_ideal_wick_generators_card ts
  exact desc.trans ((mul_le_mul_of_nonneg_left (hG.trans hc) (by norm_num : (0:ℝ)≤2)).trans_eq (by rw [sub_self,Real.rpow_zero,mul_one,mul_assoc]))

end EllipsoidFitting.Roadmap.ProfileEscape
