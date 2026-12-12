import roadmap.critical_first_row_partners
import roadmap.critical_first_branch_moments

/-! # Counting square completions of a fixed circle relation

In a minimum pattern the circle relation forces the destination of an ordinary
row as soon as it touches a circle appearing in just two original trees. Only
33 rows can be supported entirely on exceptional circles. Recording their
partner trees and the restricted relation on a prescribed pool of exceptional
squares determines the entire pattern. In the row-disjoint stratum this gives
a uniform factor of 16^33 for the weighted half-word matrix.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape
open private footprint_mem row_eq_of_block_footprint from roadmap.critical_first_row_partners

private abbrev Positions := Fin (2*4*(0+2))

/-- Within each copy, the two tree factors have disjoint square rows. -/
def firstCopyRowsDisjoint {ts : Positions → DerivationTree} (p : TraceOverlapPattern (Shapes ts)) : Prop :=
  ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1

/-- Rows whose entire footprint consists of circles appearing in at least
three original trees. This set depends only on the given circle relation. -/
noncomputable def firstTreeBranchRows {ts : Positions → DerivationTree}
    (r : Setoid (CircleOccurrence (Shapes ts))) : Finset (SquareOccurrence (Shapes ts)) :=
  Finset.univ.filter fun a => firstRowFootprint r a ⊆ exceptionalClasses r Sigma.fst

private theorem footprint_appearance {ts : Positions → DerivationTree} (r : Setoid (CircleOccurrence (Shapes ts)))
    (a : SquareOccurrence (Shapes ts)) (z : Quotient r) (hz : z ∈ firstRowFootprint r a) :
    a.1 ∈ appearanceBlocks r Sigma.fst z := by
  obtain ⟨c,_,hc⟩ := (footprint_mem ..).mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨a.1,c⟩,rfl,hc⟩

/-- Once the exceptional square occurrences have been localized to U, record
their restricted relation and the partner tree of each row wholly supported
on exceptional circles. All remaining square data are forced. -/
private theorem wick_row_record_count {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support)
    (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val))))
    (r : Setoid (CircleOccurrence (Shapes (fun i => (w i).val))))
    (U : Finset (SquareOccurrence (Shapes (fun i => (w i).val))))
    (hF : ∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ p.circle = r ∧ exceptionalSquareOccurrences p ⊆ U) (β : Type) [Fintype β] (record : F → β)
    (read : ∀ u v, record u = record v → ∀ a ∈ U, ∀ b ∈ U, u.val.square.r a b ↔ v.val.square.r a b) :
    F.card ≤ Fintype.card β * 16^(firstTreeBranchRows r).card := by
  let ts := fun i => (w i).val
  let Rows := SquareOccurrence (Shapes ts)
  have hp (u : F) := hF u.val u.property
  let W (u : F) : OverlapWickWitness u.val := (hp u).1.some
  let mate (u : F) (a : Rows) := squareMate ts (W u) a
  have reg (u : F) (a : Rows) (ha : a ∉ U) : RegularSquare ts u.val a :=
    (regularSquare_iff_not_exceptionalOccurrence ts u.val a).2 (fun hm => ha ((hp u).2.2 hm))
  have footprint (u : F) (a : Rows) (ha : a ∉ U) :
      firstRowFootprint r a = firstRowFootprint r (mate u a) := by
    rw [←(hp u).2.1]
    apply first_row_footprint_of_two_blocks ts u.val (W u) _ _ (Quotient.exact (squareMate_class ts (W u) a).symm)
    exact (regularSquare_appearance_card_two ts (W u) a (reg u a ha)).le
  let code (u : F) : β × (firstTreeBranchRows r → Positions) :=
    (record u,fun a => (mate u a.val).1)
  have hinj : Function.Injective code := by
    intro u v huv
    have hm (a : Rows) (ha : a ∉ U) : mate u a = mate v a := by
      apply row_eq_of_block_footprint u.val
      · by_cases hx : a ∈ firstTreeBranchRows r
        · exact congrFun (congrArg Prod.snd huv) ⟨a,hx⟩
        have hns : ¬ firstRowFootprint r a ⊆ exceptionalClasses r Sigma.fst :=
          fun hs => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)
        obtain ⟨z,hz,hsmall⟩ := Finset.not_subset.mp hns
        let B := appearanceBlocks r Sigma.fst z
        have hB : B.card ≤ 2 := by
          by_contra! hb
          exact hsmall (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
        have hu := footprint_appearance r (mate u a) z (footprint u a ha ▸ hz)
        have hv := footprint_appearance r (mate v a) z (footprint v a ha ▸ hz)
        by_contra hne
        exact (Nat.not_lt_of_ge hB) (Finset.two_lt_card_iff.mpr ⟨a.1,(mate u a).1,(mate v a).1,
          footprint_appearance r a z hz,hu,hv,(squareMate_block_ne ts (W u) a).symm,
          (squareMate_block_ne ts (W v) a).symm,hne⟩)
      · rw [(hp u).2.1]
        exact (footprint u a ha).symm.trans (footprint v a ha)
    have hrel (a b : Rows) (ha : a ∉ U) : u.val.square.r b a ↔ v.val.square.r b a := by
      have eqr (s : F) : s.val.square.r b a ↔ b = a ∨ b = mate s a :=
        (show s.val.square.r b a ↔ Quotient.mk s.val.square b = Quotient.mk s.val.square a from
          ⟨Quotient.sound,Quotient.exact⟩).trans (regularSquare_class_eq_iff ts (W s) a (reg s a ha) b)
      rw [eqr u,eqr v,hm a ha]
    apply Subtype.ext
    apply traceOverlapPattern_ext _ ((hp u).2.1.trans (hp v).2.1.symm)
    apply Setoid.ext
    intro a b
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · exact read u v (congrArg Prod.fst huv) a ha b hb
      · exact hrel _ _ hb
    · exact ⟨fun h => v.val.square.symm ((hrel _ _ ha).mp (u.val.square.symm h)),
        fun h => u.val.square.symm ((hrel _ _ ha).mpr (v.val.square.symm h))⟩
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    using Fintype.card_le_of_injective code hinj

private theorem wick_localized_row_record_count {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support)
    (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val))))
    (r : Setoid (CircleOccurrence (Shapes (fun i => (w i).val))))
    (U : Finset (SquareOccurrence (Shapes (fun i => (w i).val))))
    (hF : ∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ p.circle = r ∧ exceptionalSquareOccurrences p ⊆ U) :
    F.card ≤ 2^(U.card*U.card) * 16^(firstTreeBranchRows r).card := by
  have h := wick_row_record_count w F r U hF (U × U → Bool)
    (fun p xy => decide (p.val.square.r xy.1.val xy.2.val)) (fun u v h a ha b hb =>
      decide_eq_decide.mp (congrFun h (⟨a,ha⟩,⟨b,hb⟩)))
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_prod,Fintype.card_coe] using h

private theorem localized_row_record_count {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support)
    (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val))))
    (r : Setoid (CircleOccurrence (Shapes (fun i => (w i).val))))
    (U : Finset (SquareOccurrence (Shapes (fun i => (w i).val))))
    (hF : ∀ p ∈ F, p ∈ minimumNativePatterns (q:=4) (n:=0) _ ∧ p.circle = r ∧ exceptionalSquareOccurrences p ⊆ U) :
    F.card ≤ 2^(U.card*U.card) * 16^(firstTreeBranchRows r).card := by
  exact wick_localized_row_record_count w F r U fun p hp =>
    ⟨(Finset.mem_filter.mp (hF p hp).1).2.2.2.2,(hF p hp).2⟩

/-- A fixed circle relation and a common pool of exceptional square
occurrences suffice for all minimum patterns, including shared-row copies. -/
theorem first_patterns_le_localized_row_codes {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support)
    (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val))))
    (r : Setoid (CircleOccurrence (Shapes (fun i => (w i).val))))
    (U : Finset (SquareOccurrence (Shapes (fun i => (w i).val))))
    (hF : ∀ p ∈ F, p ∈ minimumNativePatterns (q:=4) (n:=0) _ ∧ p.circle = r ∧ exceptionalSquareOccurrences p ⊆ U) :
    F.card ≤ 2^(U.card*U.card) * 16^33 := by
  obtain hempty | ⟨p,hp⟩ := F.eq_empty_or_nonempty
  · simp [hempty]
  obtain ⟨hmin,hc,_⟩ := hF p hp
  have he : (firstTreeBranchRows r).card ≤ 33 := hc ▸ first_minimum_tree_branch_only_rows_card w p hmin
  exact (localized_row_record_count w F r U hF).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he))

/-- In a fixed-circle family it suffices to record the partner tree of each
row supported entirely on exceptional circles. -/
theorem first_row_patterns_le_branch_row_codes {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support)
    (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val))))
    (r : Setoid (CircleOccurrence (Shapes (fun i => (w i).val))))
    (hF : ∀ p ∈ F, p ∈ minimumNativePatterns (q:=4) (n:=0) _ ∧ firstCopyRowsDisjoint p ∧ p.circle = r) :
    F.card ≤ 16^(firstTreeBranchRows r).card := by
  classical
  have empty (p) (hp : p ∈ F) : exceptionalSquareOccurrences p ⊆ ∅ := by
    obtain ⟨hmin,hdj,_⟩ := hF p hp
    intro a ha
    obtain ⟨b,hb,huniq⟩ := first_minimum_row_partner w p hmin hdj a
    have hsub : appearanceBlocks p.square Sigma.fst (Quotient.mk p.square a) ⊆ {a.1,b.1} := by
      intro k hk
      obtain ⟨c,rfl,hc⟩ := (mem_appearanceBlocks_iff ..).mp hk
      by_cases h : c = a
      · exact h ▸ Finset.mem_insert_self ..
      · have he := huniq c ⟨h,Quotient.exact hc.symm⟩
        exact he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
    have hge : 3 ≤ (appearanceBlocks p.square Sigma.fst (Quotient.mk p.square a)).card :=
      (Finset.mem_filter.mp ((Finset.mem_filter.mp ha).2)).2
    omega
  simpa only [Finset.card_empty,Nat.zero_mul,pow_zero,one_mul] using
    localized_row_record_count w F r ∅ (fun p hp => ⟨(hF p hp).1,(hF p hp).2.2,empty p hp⟩)


/-- The circle relation has at most a constant number of square completions
in the row-disjoint minimum stratum, independently of the tree sizes. -/
theorem first_row_disjoint_circle_fiber_count {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support)
    (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val))))
    (r : Setoid (CircleOccurrence (Shapes (fun i => (w i).val))))
    (hF : ∀ p ∈ F, p ∈ minimumNativePatterns (q:=4) (n:=0) _ ∧ firstCopyRowsDisjoint p ∧ p.circle = r) :
    F.card ≤ 16^33 := by
  obtain hempty | ⟨p,hp⟩ := F.eq_empty_or_nonempty
  · simp [hempty]
  obtain ⟨hmin,_,hc⟩ := hF p hp
  have he : (firstTreeBranchRows r).card ≤ 33 := hc ▸ first_minimum_tree_branch_only_rows_card w p hmin
  exact (first_row_patterns_le_branch_row_codes w F r hF).trans (Nat.pow_le_pow_right (by decide) he)

/-- For any selection, including a prescribed branch-address fiber, it
suffices to count the distinct circle relations in the row-disjoint part. -/
theorem first_row_disjoint_patterns_le_circle_image {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support) (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val))))
    (hF : ∀ p ∈ F, p ∈ minimumNativePatterns (q:=4) (n:=0) _ ∧ firstCopyRowsDisjoint p) :
    F.card ≤ 16^33 * (F.image TraceOverlapPattern.circle).card := by
  let C := F.image TraceOverlapPattern.circle
  have cover : ∀ p ∈ F, p.circle ∈ C := fun _ h => Finset.mem_image_of_mem _ h
  calc F.card = ∑ r ∈ C, (F.filter fun p => p.circle = r).card := Finset.card_eq_sum_card_fiberwise cover
       _ ≤ ∑ _ ∈ C, 16^33 := Finset.sum_le_sum fun r _ => first_row_disjoint_circle_fiber_count w _ r
              (fun p hp => let h := Finset.mem_filter.mp hp; ⟨(hF p h.1).1,(hF p h.1).2,h.2⟩)
       _ = 16^33*C.card := by simp [Nat.mul_comm]

end EllipsoidFitting.Roadmap.ShortCollision

namespace EllipsoidFitting.Roadmap.ProfileEscape
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ShortCollision ActualMixedCollision
  HorizontalJoin

private abbrev Positions := Fin (2*4*(0+2))

/-- Largest number of distinct circle relations in a selected six-address fiber. -/
noncomputable def firstSelectedCircleCompletions (P : FirstPatternSelector)
    (ts : Positions → DerivationTree) : ℕ :=
  Finset.univ.sup fun A : Fin 6 → CircleOccurrence (Shapes ts) =>
    (((P ts).filter fun p => realizesBranchAddresses ts p A).image TraceOverlapPattern.circle).card

/-- Prescribing the circle partitions pays for all row-disjoint square
completions at a fixed multiplicative cost. -/
theorem first_selected_completions_le_circle_completions {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support) (P : FirstPatternSelector)
    (hP : ∀ ts p, p ∈ P ts → p ∈ minimumNativePatterns (q:=4) (n:=0) ts ∧ firstCopyRowsDisjoint p) :
    let ts := fun i => (w i).val
    firstSelectedPatternCompletions P ts ≤ 16^33 * firstSelectedCircleCompletions P ts := by
  let ts := fun i => (w i).val
  apply Finset.sup_le
  intro A _
  have h := first_row_disjoint_patterns_le_circle_image w ((P ts).filter fun p => realizesBranchAddresses ts p A)
    (fun p hp => hP ts p (Finset.mem_filter.mp hp).1)
  exact h.trans (Nat.mul_le_mul_left _ (Finset.le_sup (f := fun B : Fin 6 → CircleOccurrence (Shapes ts) =>
    (((P ts).filter fun p => realizesBranchAddresses ts p B).image TraceOverlapPattern.circle).card) (Finset.mem_univ A)))

/-- The weighted half-word matrix obtained by counting only circle relations
after the branch addresses are fixed. -/
noncomputable def firstSelectedCircleKernel {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ)
    (P : FirstPatternSelector) (x y : FirstHalfWord f) : ℝ :=
  let ts := firstJoinedTrees x y
  if activationCopiesFit ε d (some T) ts then
    firstSelectedCircleCompletions P ts * (2:ℝ)^((∑ i, (ts i).leafCount)/2) /
      (Real.sqrt 2)^(∑ i, (ts i).cost)
  else 0

/-- In the row-disjoint minimum half-word matrix the entire square
summation costs a universal factor; the Fourier and cost weights are exact. -/
theorem first_selected_branch_kernel_le_circle_kernel {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ)
    (P : FirstPatternSelector)
    (hP : ∀ ts p, p ∈ P ts → p ∈ minimumNativePatterns (q:=4) (n:=0) ts ∧ firstCopyRowsDisjoint p)
    (x y : FirstHalfWord f) :
    firstSelectedBranchKernel ε d T P x y ≤ (16:ℝ)^33 * firstSelectedCircleKernel ε d T P x y := by
  let w : Positions → f.support := Fin.append x y
  have h := first_selected_completions_le_circle_completions w P hP
  change firstSelectedPatternCompletions P (firstJoinedTrees x y) ≤
    16^33 * firstSelectedCircleCompletions P (firstJoinedTrees x y) at h
  simp only [firstSelectedBranchKernel,firstSelectedCircleKernel]
  split
  · rw [←mul_div_assoc,←mul_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast h
  · simp

end EllipsoidFitting.Roadmap.ProfileEscape
