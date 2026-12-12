import roadmap.critical_first_primitive_excess_window
import roadmap.critical_first_costed_excess_matchings

/-! # The seven-fourths window from columns of intrinsically minimal live patterns

The physical removal includes the growing split neighborhood of all native
minima and the descendants of the cost-weighted matching allocation. Each
remaining diagram has an intrinsically minimal positive refinement on the
same tree word. Every Wick witness and every choice of one collision per copy
generate both equivalence relations of this refinement. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ShortCollision MinimalMarkedWick HorizontalInterval

private abbrev Trees := Fin 16 → DerivationTree
private abbrev Pat (ts : Trees) := TraceOverlapPattern (Shapes ts)
private noncomputable abbrev residual {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ) :=
  firstPrimitiveExcessResidual (f:=f) ε d T (firstSplitCostedExcessRemoval ε d T)

/-- Intrinsically minimal live patterns of positive deficit under the remaining
physical selection. Only distinct column relations of these generators are counted. -/
noncomputable def firstGeneratedExcessResidual {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ) :
    FirstExcessSelector f := fun w =>
  (firstPrimitiveIn (firstLivePatterns (fun i => (w i).val))).filter (fun b =>
    5 ≤ dimensionDeficit _ b ∧ ∃ p ∈ residual ε d T w, FirstPatternRefines b p)

private theorem remainder_mem {f : DerivationTree →₀ ℝ} {ε : ℝ} {d T : ℕ} {w : Fin 16 → f.support}
    {p : Pat (fun i => (w i).val)} (hp : p ∈ residual ε d T w) :
    p ∈ firstUnpaidExcessPatterns ε d T w ∧ p ∉ firstSplitCostedExcessRemoval ε d T w :=
  Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1

private theorem outside_minimum {f : DerivationTree →₀ ℝ} {ε : ℝ} {d T : ℕ} {w : Fin 16 → f.support}
    {p : Pat (fun i => (w i).val)} (hp : p ∈ residual ε d T w) : p ∉ firstMinimumCoarsenings _ := by
  intro h
  exact (remainder_mem hp).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,firstMinimumCoarsenings_subset_affordableSplit _ _ h⟩))

private theorem remainder_live {f : DerivationTree →₀ ℝ} {ε : ℝ} {d T : ℕ} {w : Fin 16 → f.support}
    {p : Pat (fun i => (w i).val)} (hp : p ∈ residual ε d T w) : p ∈ firstLivePatterns _ := by
  have h := (remainder_mem hp).1
  simp only [firstUnpaidExcessPatterns,Finset.mem_filter,Finset.mem_univ,true_and] at h
  obtain ⟨sec,W,_⟩ := h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sec,⟨W⟩⟩

theorem first_generated_excess_cover {f : DerivationTree →₀ ℝ} {ε : ℝ} {d T : ℕ} {w : Fin 16 → f.support}
    {p : Pat (fun i => (w i).val)} (hp : p ∈ residual ε d T w) :
    ∃ b ∈ firstGeneratedExcessResidual ε d T w, FirstPatternRefines b p := by
  obtain ⟨b,hb,lo,ref⟩ := first_live_positive_primitive_cover w (remainder_live hp) (outside_minimum hp)
  exact ⟨b,Finset.mem_filter.mpr ⟨hb,lo,p,hp,ref⟩,ref⟩

/-- Each counted pattern is outside the combined physical removal, has a Wick
witness, and is reconstructed by any witness and any realized eight copy contacts. -/
theorem first_generated_excess_structure {f : DerivationTree →₀ ℝ} {ε : ℝ} {d T : ℕ} {w : Fin 16 → f.support}
    {b : Pat (fun i => (w i).val)} (hb : b ∈ firstGeneratedExcessResidual ε d T w) :
    5 ≤ dimensionDeficit _ b ∧ Nonempty (OverlapWickWitness b) ∧ b ∉ firstSplitCostedExcessRemoval ε d T w ∧
    ∀ (W : OverlapWickWitness b) (M : WithinCopyCollisionMarks _ (copyOf (q:=4))) (hM : M.Realized b),
      (∀ e, M.MarksInterval (copyFirstTree e) (copySecondTree e) (copySecondTree e)) →
      MinimalMarkedWick.pattern W M hM = b := by
  obtain ⟨minimal,rank,p,hp,ref⟩ := Finset.mem_filter.mp hb
  have live := (Finset.mem_filter.mp minimal).1
  refine ⟨rank,(Finset.mem_filter.mp live).2.2,?_,fun W M hM hh => first_live_primitive_generated minimal W M hM hh⟩
  intro pay
  apply (remainder_mem hp).2
  rcases Finset.mem_union.mp pay with split|matched
  · apply Finset.mem_union_left
    have mono := first_pattern_deficit_mono ref
    have h := firstAffordableSplitCoarsenings_of_refines (Finset.mem_filter.mp split).2 ref.1 ref.2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,firstAffordableSplitCoarsenings_mono _ ?_ h⟩
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 9 (Nat.sub_le_sub_right (Int.toNat_le_toNat mono) 5)) 21
  · obtain ⟨a,ha,pre⟩ := (Finset.mem_filter.mp matched).2
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨(remainder_mem hp).1,a,ha,pre.1.trans ref.1,pre.2.trans ref.2⟩)

/-- At rank five the physical residual itself consists of generators. -/
theorem first_generated_excess_at_five {f : DerivationTree →₀ ℝ} {ε : ℝ} {d T : ℕ} {w : Fin 16 → f.support}
    {p : Pat (fun i => (w i).val)} (hp : p ∈ residual ε d T w) (hz : dimensionDeficit _ p = 5) :
    p ∈ firstGeneratedExcessResidual ε d T w := by
  exact Finset.mem_filter.mpr ⟨first_deficit_five_live_primitive w (remainder_live hp) hz (outside_minimum hp),
    hz.ge,p,hp,le_rfl,le_rfl⟩

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape
open private sevenFourthsMomentSlack_bounds from roadmap.critical_first_capped_window

/-- The only first-location count required here is on distinct columns of
positive live generators after the growing-split and matching removals. -/
theorem seven_fourths_of_generated_excess_columns
    (horiz : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num)
      (GeneratorExcessAndLaterEstimates (fun {_} => firstGeneratedExcessResidual)))
    (base : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.TransverseBaseTask)
    (unit : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.UnitPrefixPower) :
    CriticalWindow (1/4) := by
  apply seven_fourths_of_excess_generator_cover (fun {_} => firstSplitCostedExcessRemoval)
    (fun {_} => firstGeneratedExcessResidual) _ _ _ horiz base unit
  · intro f ε d T w b hb
    have h := first_generated_excess_structure hb
    exact ⟨h.1,h.2.1⟩
  · exact fun _ _ _ _ _ h => first_generated_excess_cover h
  · intro m c fam
    let τ := sevenFourthsMomentSlack (201/100)
    obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds (by norm_num : (2:ℝ)<201/100)
    have hτ : 0 < τ := by dsimp only [τ]; linarith
    have hu : τ < 1/2 := by dsimp only [τ]; linarith
    obtain ⟨B,hB,h⟩ := calibrated_first_split_costed_removal hτ hu fam
    refine ⟨B,hB,?_⟩
    filter_upwards [h] with d hh
    exact hh (HorizontalTasks.cappedTree τ d) (firstMomentTreeCutoff d) _
      (fun _ => Finset.inter_subset_left) (fun _ => Finset.inter_subset_right)

end EllipsoidFitting.Roadmap
