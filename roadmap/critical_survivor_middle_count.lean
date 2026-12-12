import roadmap.critical_minimum_deficit

/-! # A middle step in every copy of a surviving original diagram

Passing from the marked quotient to the original diagram can only enlarge
each vertex's occurrence class. Hence a block which already has an earlier
reuse and a later reuse remains middle. Every surviving signed term has a
middle step in each of its copies, at every dimension deficit. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical
  ActualMixedCollision ActualOrientedIntervals MinimalMarkedWick HorizontalChainMoments
open private firstAppearance_eq_iff_minimal lastAppearance_eq_iff_maximal from graph.adjacent.deletion
open private deficit_of_nonzero from roadmap.critical_minimum_deficit

private theorem first_of_refinement {ι : Type*} [Fintype ι] {k : ℕ} {r s : Setoid ι}
    (href : r ≤ s) (block : ι → Fin k) (a : ι)
    (h : firstAppearance s block (Quotient.mk s a) = block a) :
    firstAppearance r block (Quotient.mk r a) = block a :=
  (firstAppearance_eq_iff_minimal ..).mpr fun b hb =>
    (firstAppearance_eq_iff_minimal ..).mp h b (href hb)

private theorem last_of_refinement {ι : Type*} [Fintype ι] {k : ℕ} {r s : Setoid ι}
    (href : r ≤ s) (block : ι → Fin k) (a : ι)
    (h : lastAppearance s block (Quotient.mk s a) = block a) :
    lastAppearance r block (Quotient.mk r a) = block a :=
  (lastAppearance_eq_iff_maximal ..).mpr fun b hb =>
    (lastAppearance_eq_iff_maximal ..).mp h b (href hb)

/-- Further identifications preserve every middle block of the finer pattern. -/
theorem middleBlockStep_of_coarsening {k : ℕ} {τ : Fin k → BipartiteShape}
    {p p' : TraceOverlapPattern τ} (hr : p.square ≤ p'.square) (hc : p.circle ≤ p'.circle)
    {i : Fin k} (h : MiddleBlockStep p i) : MiddleBlockStep p' i := by
  constructor
  · intro H
    exact h.1 ⟨fun b => first_of_refinement hr Sigma.fst ⟨i,b⟩ (H.1 b),
      fun b hb => first_of_refinement hc Sigma.fst ⟨i,b⟩ (H.2 b hb)⟩
  · intro H
    exact h.2 ⟨fun b => last_of_refinement hr Sigma.fst ⟨i,b⟩ (H.1 b),
      fun b hb => last_of_refinement hc Sigma.fst ⟨i,b⟩ (H.2 b hb)⟩

/-- Each copy in a surviving signed diagram has an actual middle block, for any deficit. -/
theorem survivor_copy_middle {q n d m : ℕ} (hd : 0 < d)
    {f : DerivationTree →₀ ℝ} (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(n+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) (c : Fin (2*q)) :
    ∃ i, referenceRectangularCopy q n i = c ∧ MiddleBlockStep X.pattern i := by
  have hδ := deficit_of_nonzero hd f C X hterm
  dsimp only [signedCollisionTerm] at hterm
  split_ifs at hterm with hsector
  case neg => exact (hterm rfl).elim
  let Dv := ∑ i, (Shapes X.trees i).vertexCount
  have hp := recoveredPatternSector_survivor_property (q:=q) (δ:=(dimensionDeficit X.trees X.pattern).toNat)
    (Dv:=Dv) f hd X C (alternatingFlip q) hsector.1 hsector.2 (right_ne_zero_of_mul hterm) (by omega)
    (fun i => Finset.single_le_sum (f:=fun i => (Shapes X.trees i).vertexCount)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  obtain ⟨code,hM,hgap,_⟩ := hp.marked
  obtain ⟨i,hi,hs⟩ := hgap c
  exact ⟨i,hi,middleBlockStep_of_coarsening (squareSetoid_le X.witness _ hM)
    (circleSetoid_le X.witness _ hM) hs⟩

/-- At trace order `q`, at least `2*q` original blocks of a live signed term are middle. -/
theorem twice_order_le_survivor_middleStepCount {q n d m : ℕ} (hd : 0 < d)
    {f : DerivationTree →₀ ℝ} (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(n+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) : 2*q ≤ middleStepCount X.pattern := by
  simpa only [Fintype.card_fin] using card_copies_le_middleStepCount X.pattern
    (referenceRectangularCopy q n) (survivor_copy_middle hd C X hterm)

end EllipsoidFitting.Roadmap.ShortCollision
