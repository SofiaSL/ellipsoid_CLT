import roadmap.critical_first_dense_copy_count
import roadmap.critical_first_confined_rows
import roadmap.critical_first_minimum_matchings

/-! # First-minimum mass when every copy exports only its outer boundaries

The physical selection uses the original Wick witness. Every such word
admits eight reversed tree isomorphisms and an externally shared root in
each copy. The matching budget sums these isomorphisms over all sixteen
tree amplitudes on both calibrated samples.
-/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ShortCollision

open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ProfileEscape
open private copy_eq_iff copy_trees_ne from roadmap.critical_first_copy_columns
open private left_ne_right from roadmap.critical_confined_block_reversal
private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
variable (p : TraceOverlapPattern (T w)) (W : OverlapWickWitness p)

/-- The inward seam slot of the first dense tree meets a row of the other
tree. Hence the unique externally shared class of this copy is a row. -/
theorem first_dense_copy_external_root (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e : Fin 8) (dense : FirstDenseCopy w p W e) :
    (firstExternalSharedClasses p.square e).Nonempty := by
  let i := copyFirstTree e
  let j := copySecondTree e
  let a := criticalRightBoundarySlot (ts w) i
  have he : copyOf (q:=4) (W.mate a).1.1 = e :=
    dense.1 _ _ _ (left_ne_right _).symm
  have hj : (W.mate a).1.1 = j := ((copy_eq_iff _ _).mp he).resolve_left (W.mate_block_ne a)
  have hr := W.mate_square_class a
  generalize eqn : W.mate a = z at hr hj
  rcases z with ⟨⟨k,r,c⟩,n⟩
  change k=j at hj
  subst k
  have share : (firstCopyRowPairs p e).Nonempty :=
    ⟨⟨encodedRootRow (ts w) i,r⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.exact hr.symm⟩⟩
  exact Finset.card_pos.mp ((first_row_sharing_forces_external_row w p hp e share).1.symm ▸ Nat.zero_lt_one)

/-- One global Wick witness suffices to put each copy in the aligned
isomorphism sector, without an extra shared-root hypothesis. -/
theorem first_dense_word_alignments (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (dense : ∀ e, FirstDenseCopy w p W e) :
    ∀ e, (firstExternalSharedClasses p.square e).Nonempty ∧ ∃ E, FirstDenseAlignment (ts w) p e E := by
  intro e
  have hex := first_dense_copy_external_root w p W hp e (dense e)
  exact ⟨hex,first_dense_copy_alignment w p W hp e hex (dense e)⟩

end EllipsoidFitting.Roadmap.ShortCollision

namespace EllipsoidFitting.Roadmap.ProfileEscape
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof CorePhysical ShortCollision VerticalTailVariance
open private orderedMass_filter_le from roadmap.critical_filtered_eighth_words
open private firstMinimum_sdiff from roadmap.critical_first_minimum_orbits

/-- The full row-sharing sector with a witness exporting only the outer
boundary slots in each of the eight copies. -/
noncomputable def firstBoundaryOnlyMinimum : FirstPatternSelector := fun ts =>
  (minimumNativePatterns (q:=4) (n:=0) ts).filter (fun p => ∃ W : OverlapWickWitness p, ∀ e, FirstDenseCopyOn ts p W e)

/-- Every selected boundary-only pattern belongs to the eight-copy
alignment sector on its bare word. -/
theorem first_boundary_only_alignments (ts : Fin 16 → DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (hp : p ∈ firstBoundaryOnlyMinimum ts) :
    ∀ e, (firstExternalSharedClasses p.square e).Nonempty ∧ ∃ E, FirstDenseAlignment ts p e E := by
  obtain ⟨hmin,W,hd⟩ := Finset.mem_filter.mp hp
  let U := Finset.univ.image ts
  let f : DerivationTree →₀ ℝ := Finsupp.indicator U (fun _ _ => 1)
  have hs (i : Fin 16) : ts i ∈ f.support := by
    apply Finsupp.mem_support_iff.mpr
    change Finsupp.indicator U _ (ts i) ≠ 0
    rw [Finsupp.indicator_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩ : ts i ∈ U)]
    exact one_ne_zero
  let w := fun i => (⟨ts i, hs i⟩ : f.support)
  exact first_dense_word_alignments w p W hmin hd

/-- All native minima with eight aligned tree pairs and eight shared external
roots. This wordwise selector also covers geometric alignments without
fixing the same witness in every copy. -/
noncomputable def firstDenseAlignedMinimum : FirstPatternSelector := fun ts =>
  (minimumNativePatterns (q:=4) (n:=0) ts).filter (fun p =>
    ∀ e, (firstExternalSharedClasses p.square e).Nonempty ∧ ∃ E, FirstDenseAlignment ts p e E)

theorem first_boundary_only_subset_aligned (ts : Fin 16 → DerivationTree) :
    firstBoundaryOnlyMinimum ts ⊆ firstDenseAlignedMinimum ts := by
  intro p hp
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,first_boundary_only_alignments ts p hp⟩

/-- The whole aligned row-sharing sector and all of its subfamilies cost
O(d⁻³) with the original signed amplitudes. -/
theorem calibrated_first_dense_aligned_minimum {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstPatternSelector), (∀ ts, P ts ⊆ firstDenseAlignedMinimum ts) →
        |firstSelectedMinimum ε d (m d) T f P| ≤ ((4:ℝ)^8/(d:ℝ)^3)*(((2^512:ℕ):ℝ)*(Nat.factorial 16:ℝ)) := by
  filter_upwards [calibrated_profile_inputs hε hu fam] with d hh f₀ keep _ f T P hp
  have hprop (t) (ht : t ∈ f.support) := hh.2.2.2.1 t (Finset.mem_filter.mp ht).1
  have hm := (orderedMass_filter_le (aspect d (m d)) (by unfold aspect; positivity) f₀ keep).trans hh.2.2.2.2.2.1
  have hM : (orderedMass (aspect d (m d)) f)^8 ≤ 1 := pow_le_one₀ (Finset.sum_nonneg
    (fun _ _ => mul_nonneg (pow_nonneg (by unfold aspect; positivity) _) (sq_nonneg _))) hm
  have budget (ts) : (firstDenseAlignedMinimum ts).card ≤ 2^512*firstMatchingBudget ts :=
    first_dense_copies_bare_count ts _ (fun _ h => (Finset.mem_filter.mp h).1) (fun _ h => (Finset.mem_filter.mp h).2)
  apply (firstSelectedMinimum_le_all_pairings hh.1 hh.2.1 ε T f hprop P
    (fun ts => (hp ts).trans (Finset.filter_subset _ _)) (2^512)
    (fun ts => (Finset.card_le_card (hp ts)).trans (budget ts))).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hM) (Nat.cast_nonneg _)) (by positivity)

/-- Removing all aligned row-sharing words from any chosen signed minimum
costs the same dimension-independent constant times d⁻³. -/
theorem calibrated_minimum_remove_dense_aligned {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstPatternSelector),
        |firstSelectedMinimum ε d (m d) T f P - firstSelectedMinimum ε d (m d) T f
          (fun ts => P ts \ firstDenseAlignedMinimum ts)| ≤
          ((4:ℝ)^8/(d:ℝ)^3)*(((2^512:ℕ):ℝ)*(Nat.factorial 16:ℝ)) := by
  filter_upwards [calibrated_first_dense_aligned_minimum hε hu fam] with d h f₀ keep _ f T P
  let Q : FirstPatternSelector := fun ts => P ts ∩ firstDenseAlignedMinimum ts
  have eqn : (fun ts => P ts \ firstDenseAlignedMinimum ts) = (fun ts => P ts \ Q ts) := by
    funext ts
    ext p
    simp only [Q,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [eqn,firstMinimum_sdiff (show ∀ ts, Q ts ⊆ P ts from fun ts => Finset.inter_subset_left)]
  exact h keep T Q (fun _ => Finset.inter_subset_right)

end EllipsoidFitting.Roadmap.ProfileEscape
