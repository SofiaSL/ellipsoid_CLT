import graph.core.square

/-!
# First-block slots always mate into non-first blocks

The square class of an F-block slot has that block as its unique first
appearance. Another F block with the same class would have the same first
time, contradicting the actual Wick mate's different-block property.
Thus decoding all non-F slots determines the entire mate permutation by
involutivity. Cross-pattern uniqueness uses the F classification of the
source pattern alone, without an assumed shared classification word.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- No actual Wick edge joins two F blocks. This uses actual square-class
freshness and needs no overlap-moment or dimension hypothesis. -/
theorem first_source_mate_not_first {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p)
    (a : FourierSlotOccurrence τ) (hF : FirstBlockStep p a.1.1) :
    ¬FirstBlockStep p (W.mate a).1.1 := by
  intro hG
  have hfirst := congrArg (firstAppearance p.square Sigma.fst) (W.mate_square_class a)
  change squareFirst p ⟨(W.mate a).1.1,(W.mate a).1.2.1⟩ =
    squareFirst p ⟨a.1.1,a.1.2.1⟩ at hfirst
  rw [hG.1 _,hF.1 _] at hfirst
  exact W.mate_block_ne a hfirst

/-- Agreement on non-F source slots recovers all F-slot mates using their
already recovered non-F mates. The second pattern's F status is irrelevant. -/
theorem mates_eq_of_nonfirst_block_slots {k : ℕ} {τ : Fin k → BipartiteShape}
    {p q : TraceOverlapPattern τ} (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (h : ∀ a : FourierSlotOccurrence τ, ¬FirstBlockStep p a.1.1 → W.mate a = V.mate a) :
    W.mate = V.mate := by
  classical
  apply Equiv.ext
  intro a
  by_cases hF : FirstBlockStep p a.1.1
  · have hn := first_source_mate_not_first W a hF
    have hh := congrArg V.mate (h (W.mate a) hn)
    rw [W.mate_involutive a,V.mate_involutive (W.mate a)] at hh
    exact hh.symm
  · exact h a hF

/-- Within one pattern, the recovered global mate permutation also recovers
the entire original coordinate-wise Wick witness. -/
theorem wickWitness_eq_of_nonfirst_block_slots {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W V : OverlapWickWitness p)
    (h : ∀ a : FourierSlotOccurrence τ, ¬FirstBlockStep p a.1.1 → W.mate a = V.mate a) :
    W = V :=
  OverlapWickWitness.mate_injective (mates_eq_of_nonfirst_block_slots W V h)

namespace CorePhysical

/-- The actual seed-defined row mate of any F-block row lies in a non-F
block. No regularity premise or guessed receiver is needed. -/
theorem first_source_squareMate_not_first {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts))
    (hF : FirstBlockStep p b.1) : ¬FirstBlockStep p (squareMate ts W b).1 := by
  have hs : (squareSeed ts b).1.1 = b.1 :=
    congrArg Sigma.fst (slotSquare_squareSeed ts b)
  have hseed : FirstBlockStep p (squareSeed ts b).1.1 :=
    Eq.mpr (congrArg (FirstBlockStep p) hs) hF
  exact first_source_mate_not_first W (squareSeed ts b) hseed

/-- Recovering all complete rows in actual R/S blocks determines every
original Fourier mate, including every F row as the inverse partner. -/
theorem mates_eq_of_nonfirst_block_rows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (h : ∀ b : SquareOccurrence (Shapes ts), ¬FirstBlockStep p b.1 →
      ∀ s : RowFiber ts b, W.mate (rowFiberSlot ts b s) = V.mate (rowFiberSlot ts b s)) :
    W.mate = V.mate := by
  apply mates_eq_of_nonfirst_block_slots W V
  rintro ⟨⟨i,⟨b,c⟩⟩,r⟩ hi
  exact h ⟨i,b⟩ hi ⟨c,r⟩

end CorePhysical

end EllipsoidFitting.Graph.OriginalEstimatesProof
