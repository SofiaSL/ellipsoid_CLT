import roadmap.critical_first_primitive_patterns
import roadmap.critical_first_minimum_coarsenings
import roadmap.critical_first_excess_column_tiers

/-! # Discounted counts above a positive-deficit refinement

Above any native base pattern, the number of identifications at additional
deficit j is at most the square of the word address count to the power j.
On the retained trees its dimensional discount makes this a geometric series.
Thus an entire family of positive descendants costs at most twice the
weight of its bases, even with arbitrary overlaps between the families. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin ProfileEscape
open MinimalMarkedWick HorizontalInterval
open private geom from roadmap.critical_first_ordered_columns

private abbrev Trees := Fin 16 → DerivationTree
private abbrev Pat (ts : Trees) := TraceOverlapPattern (Shapes ts)
private def addr (ts : Trees) := 64*(1+∑ i, (ts i).cost)
private noncomputable abbrev gap (ts : Trees) (p : Pat ts) := (dimensionDeficit ts p).toNat-5

/-- The native sector on a fixed word, before any witness-dependent physical removals. -/
noncomputable def firstLivePatterns (ts : Trees) :=
  Finset.univ.filter fun p : Pat ts =>
    recoveredPatternSector (c:=8) (n:=0) ts (fun _ : Fin (2*4) => false) (alternatingFlip 4) p ∧ Nonempty (OverlapWickWitness p)

/-- Every choice of mates and eight realized copy contacts reconstructs an
inclusion-minimal live pattern exactly, at any deficit. -/
theorem first_live_primitive_generated {ts : Trees} {p : Pat ts} (hp : p ∈ firstPrimitiveIn (firstLivePatterns ts))
    (W : OverlapWickWitness p) (M : WithinCopyCollisionMarks (Shapes ts) (copyOf (q:=4)))
    (hM : M.Realized p) (contacts : ∀ e, M.MarksInterval (copyFirstTree e) (copySecondTree e) (copySecondTree e)) :
    MinimalMarkedWick.pattern W M hM = p := by
  obtain ⟨live,least⟩ := Finset.mem_filter.mp hp
  have hsec := first_marked_refinement_sector (Finset.mem_filter.mp live).2.1 W M hM contacts
  exact least _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsec,⟨MinimalMarkedWick.witness W M hM⟩⟩)
    (pattern_le_original W M hM)

/-- Every live pattern outside the coarsenings of the native minimum extends
an intrinsically minimal live pattern of positive excess on that same word. -/
theorem first_live_positive_primitive_cover {f : DerivationTree →₀ ℝ} (w : Fin 16 → f.support)
    {p : Pat (fun i => (w i).val)} (hp : p ∈ firstLivePatterns _) (outside : p ∉ firstMinimumCoarsenings _) :
    ∃ b ∈ firstPrimitiveIn (firstLivePatterns _), 5 ≤ dimensionDeficit _ b ∧ FirstPatternRefines b p := by
  obtain ⟨b,hb,ref⟩ := first_exists_primitive_refinement _ hp
  obtain ⟨sec,⟨W⟩⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
  have floor := first_native_live_floor w sec W
  have bigger : dimensionDeficit _ b ≠ 4 := fun eq =>
    outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,floor.2 eq,ref⟩)
  exact ⟨b,hb,Int.add_one_le_iff.mpr (lt_of_le_of_ne floor.1 bigger.symm),ref⟩

/-- At deficit five, the original pattern itself is intrinsically minimal when
it has no native minimum refinement. The reconstruction applies to every witness. -/
theorem first_deficit_five_live_primitive {f : DerivationTree →₀ ℝ} (w : Fin 16 → f.support)
    {p : Pat (fun i => (w i).val)} (hp : p ∈ firstLivePatterns _) (hz : dimensionDeficit _ p=5)
    (outside : p ∉ firstMinimumCoarsenings _) : p ∈ firstPrimitiveIn (firstLivePatterns _) := by
  obtain ⟨b,hb,lo,ref⟩ := first_live_positive_primitive_cover w hp outside
  exact first_pattern_eq_of_refines_deficit ref (hz.trans_le lo) ▸ hb

private theorem above_one (ts : Trees) (b : Pat ts) (F : Finset (Pat ts)) (pos : 5 ≤ dimensionDeficit ts b)
    (hf : ∀ p ∈ F, FirstPatternRefines b p) (r : ℝ) (hr : 0 ≤ r) (small : r*(addr ts : ℝ)^2 ≤ 1/2) :
    ∑ p ∈ F, r^(gap ts p) ≤ 2*r^(gap ts b) := by
  let loss (p : Pat ts) := (dimensionDeficit ts p-dimensionDeficit ts b).toNat
  let J := F.image loss
  let G (j : ℕ) := F.filter (fun p => loss p=j)
  have one (j : ℕ) : (∑ p ∈ G j, r^(gap ts p)) ≤ r^(gap ts b)*(1/2:ℝ)^j := by
    have card := first_pattern_coarsenings_card ts b j
    have sub : G j ⊆ Finset.univ.filter (fun p : Pat ts =>
        b.square ≤ p.square ∧ b.circle ≤ p.circle ∧ dimensionDeficit ts p ≤ dimensionDeficit ts b+(j:ℤ)) := by
      intro p hp
      obtain ⟨hp,hj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hs,hc⟩ := hf p hp
      dsimp only [loss] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,hc,by omega⟩
    have hc : ((G j).card : ℝ) ≤ (addr ts:ℝ)^(2*j) := by exact_mod_cast (Finset.card_le_card sub).trans card
    have eqn (p) (hp : p ∈ G j) : gap ts p = gap ts b+j := by
      obtain ⟨hp,hj⟩ := Finset.mem_filter.mp hp
      have mono := first_pattern_deficit_mono (hf p hp)
      dsimp only [gap,loss] at *
      omega
    calc
      _ = ((G j).card:ℝ)*r^(gap ts b+j) := by
        rw [Finset.sum_congr rfl (fun p hp => congrArg (r^·) (eqn p hp)),Finset.sum_const,nsmul_eq_mul]
      _ ≤ (addr ts:ℝ)^(2*j)*r^(gap ts b+j) := mul_le_mul_of_nonneg_right hc (pow_nonneg hr _)
      _ = r^(gap ts b)*(r*(addr ts:ℝ)^2)^j := by rw [pow_add,pow_mul,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hr (sq_nonneg _)) small j) (pow_nonneg hr _)
  rw [←Finset.sum_fiberwise_of_maps_to (s:=F) (t:=J) (g:=loss) (fun p hp => Finset.mem_image_of_mem _ hp)]
  change (∑ j ∈ J, ∑ p ∈ G j, r^(gap ts p)) ≤ _
  apply (Finset.sum_le_sum (fun j _ => one j)).trans
  rw [←Finset.mul_sum,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (geom J) (pow_nonneg hr _)

/-- Distinct descendants of any collection of positive bases fit in twice
the discounted mass of those bases. -/
theorem first_positive_descendants_weight (ts : Trees) (B F : Finset (Pat ts))
    (pos : ∀ b ∈ B, 5 ≤ dimensionDeficit ts b) (cover : ∀ p ∈ F, ∃ b ∈ B, FirstPatternRefines b p)
    (r : ℝ) (hr : 0 ≤ r) (small : r*(addr ts:ℝ)^2 ≤ 1/2) :
    ∑ p ∈ F, r^(gap ts p) ≤ 2*∑ b ∈ B, r^(gap ts b) := by
  let S (b : Pat ts) := F.filter (FirstPatternRefines b)
  have count : (∑ p ∈ F, r^(gap ts p)) ≤ ∑ b ∈ B, ∑ p ∈ S b, r^(gap ts p) := by
    simp only [S,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨b,hb,ref⟩ := cover p hp
    have h := Finset.single_le_sum (f:=fun b => if FirstPatternRefines b p then r^(gap ts p) else 0)
      (fun i _ => by split_ifs <;> first | exact pow_nonneg hr _ | exact le_rfl) hb
    simpa only [ite_eq_left ref] using h
  apply count.trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun b hb => above_one ts b (S b) (pos b hb) (fun _ h => (Finset.mem_filter.mp h).2) r hr small)

end EllipsoidFitting.Roadmap.ShortCollision
