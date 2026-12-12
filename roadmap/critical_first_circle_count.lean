import roadmap.critical_first_row_count
import roadmap.critical_first_exceptional_rows

/-! # Counting first minimum patterns after fixing the column relation

All middle rows are root rows. A bounded list of additional row addresses
localizes the remaining exceptional square classes. On a word of total cost R,
the number of possible lists of at most k addresses is at most (1+R)^k.
Each free row uses two square separators, and every internal middle circle
uses a distinct one of the eight middle blocks. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape

private abbrev Positions := Fin (2*4*(0+2))

/-- Cover a fixed column fiber by the possible sets of free square addresses.
A pattern may be compatible with several address sets. -/
private theorem count_square_addresses {f : DerivationTree →₀ ℝ} (w : Positions → f.support)
    (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))) (k H : ℕ)
    (compatible : TraceOverlapPattern (Shapes (fun i => (w i).val)) →
      BoundedExceptionalSubset (SquareOccurrence (Shapes (fun i => (w i).val))) k → Prop)
    (cover : ∀ p ∈ F, ∃ E, compatible p E)
    (perFiber : ∀ (r : Setoid (CircleOccurrence (Shapes (fun i => (w i).val)))),
      r ∈ F.image TraceOverlapPattern.circle → ∀ E,
        (F.filter fun p => p.circle = r ∧ compatible p E).card ≤ H) :
    F.card ≤ H*(1+∑ i, (w i).val.cost)^k*(F.image TraceOverlapPattern.circle).card := by
  let ts := fun i => (w i).val
  let Code := BoundedExceptionalSubset (SquareOccurrence (Shapes ts)) k
  let C := F.image TraceOverlapPattern.circle
  have hcodes : Fintype.card Code ≤ (1+∑ i, (w i).val.cost)^k := by
    have h := card_boundedExceptionalSubset_le (α:=SquareOccurrence (Shapes ts)) k
    rw [←Nat.card_eq_fintype_card (α:=SquareOccurrence (Shapes ts)),square_occurrence_card_eq_total_cost] at h
    rw [←Nat.card_eq_fintype_card (α:=Code),Nat.add_comm 1]
    exact h
  have one (r) (hr : r ∈ C) : (F.filter fun p => p.circle = r).card ≤ H*(1+∑ i, (w i).val.cost)^k := by
    let V := fun E : Code => F.filter (fun p => p.circle = r ∧ compatible p E)
    have sub : (F.filter fun p => p.circle = r) ⊆ Finset.univ.biUnion V := by
      intro p hp
      obtain ⟨hF,hp⟩ := Finset.mem_filter.mp hp
      obtain ⟨E,hE⟩ := cover p hF
      exact Finset.mem_biUnion.mpr ⟨E,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hF,hp,hE⟩⟩
    calc _ ≤ ∑ E, (V E).card := (Finset.card_le_card sub).trans Finset.card_biUnion_le
         _ ≤ ∑ _ : Code, H := Finset.sum_le_sum fun E _ => perFiber r hr E
         _ = H*Fintype.card Code := by simp [Nat.mul_comm]
         _ ≤ _ := Nat.mul_le_mul_left _ hcodes
  calc F.card = ∑ r ∈ C, (F.filter fun p => p.circle = r).card :=
        Finset.card_eq_sum_card_fiberwise fun _ h => Finset.mem_image_of_mem _ h
       _ ≤ ∑ _ ∈ C, H*(1+∑ i, (w i).val.cost)^k := Finset.sum_le_sum one
       _ = _ := by simp [C,Nat.mul_comm]

private theorem count_localized_rows {f : DerivationTree →₀ ℝ} (w : Positions → f.support)
    (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))) (k D : ℕ)
    (hF : ∀ p ∈ F, p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (U : Setoid (CircleOccurrence (Shapes (fun i => (w i).val))) →
      Finset (SquareOccurrence (Shapes (fun i => (w i).val))) → Finset (SquareOccurrence (Shapes (fun i => (w i).val))))
    (size : ∀ p ∈ F, ∀ E, E.card ≤ k → (U p.circle E).card ≤ D)
    (loc : ∀ p ∈ F, ∃ E, E.card ≤ k ∧ exceptionalSquareOccurrences p ⊆ U p.circle E) :
    F.card ≤ (2^(D*D)*16^33)*(1+∑ i, (w i).val.cost)^k*(F.image TraceOverlapPattern.circle).card := by
  apply count_square_addresses w F k _ (fun p E => exceptionalSquareOccurrences p ⊆ U p.circle E.val)
  · intro p hp
    obtain ⟨E,he,hs⟩ := loc p hp
    exact ⟨⟨E,he⟩,hs⟩
  · intro r hr E
    obtain ⟨p₀,h₀,rfl⟩ := Finset.mem_image.mp hr
    have hc := size p₀ h₀ E.val E.property
    apply le_trans _ (Nat.mul_le_mul_right (16^33) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul hc hc)))
    apply first_patterns_le_localized_row_codes w _ p₀.circle (U p₀.circle E.val)
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨h₁,h₂,h₃⟩ := hp
    exact ⟨hF p h₁,h₂,h₂ ▸ h₃⟩

/-- A selection with at most s square separators costs the floor of s/2
powers of one plus total tree cost. The same constant works for every s. -/
theorem first_minimum_patterns_le_circle_count_by_separators :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (w : Positions → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))) (s : ℕ), s ≤ 8 →
      (∀ p ∈ F, p ∈ minimumNativePatterns (q:=4) (n:=0) (fun i => (w i).val)) →
      (∀ p ∈ F, (squareSeparatorBlocks p).card ≤ s) →
      F.card ≤ K*(1+∑ i, (w i).val.cost)^(s/2)*(F.image TraceOverlapPattern.circle).card := by
  let D : ℕ := 129^2*(16+4)
  refine ⟨2^(D*D)*16^33,?_⟩
  intro f w F s hs hF hsep
  let ts := fun i => (w i).val
  apply count_localized_rows w F (s/2) D hF (firstExceptionalRowPool ts)
  · intro p _ E hE
    exact (firstExceptionalRowPool_card ts p E).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega : E.card ≤ 4) 16))
  · intro p hp
    have hmin := hF p hp
    obtain ⟨E,hE,hpool⟩ := first_minimum_exceptional_rows_middle_bound w p hmin
    obtain ⟨hz,hm,_,⟨W⟩⟩ := (Finset.mem_filter.mp hmin).2
    have hw := overlapMoment_ne_zero_of_witness ts (by decide : 0 < 1) p W
    have hcrit : (middleStepCount p : ℤ) = 2 * dimensionDeficit ts p := by rw [hm,hz]; norm_num
    rw [middle_rows_eq_separator_roots ts p hw hcrit,rootRowSupport_card] at hE
    have h := hsep p hp
    exact ⟨E,by omega,hpool⟩

/-- For a fixed word, extending a column relation to a full minimum overlap
costs at most a universal constant times the fourth power of one plus total
tree cost. This holds for any selection of native minimum patterns. -/
theorem first_minimum_patterns_le_circle_count :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (w : Positions → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      (∀ p ∈ F, p ∈ minimumNativePatterns (q:=4) (n:=0) (fun i => (w i).val)) →
      F.card ≤ K*(1+∑ i, (w i).val.cost)^4*(F.image TraceOverlapPattern.circle).card := by
  obtain ⟨K,hK⟩ := first_minimum_patterns_le_circle_count_by_separators
  refine ⟨K,?_⟩
  intro f w F hF
  apply hK w F 8 le_rfl hF
  intro p hp
  calc (squareSeparatorBlocks p).card ≤ middleStepCount p := Finset.card_le_card
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi).2.1⟩)
       _ = 8 := (Finset.mem_filter.mp (hF p hp)).2.2.1

end EllipsoidFitting.Roadmap.ShortCollision
