import graph.cycle_ownership

/-!
# Local codes and forced continuation for component transports

A rooted full Fourier-star transport has a code in `Fin 2` when its two pairs
are preserved, and in `Fin 6` otherwise. The entering image is not part of
that code. Across a bridge between two distinct square rows, a target column
of total weight at most two forces the other row and its entering slot. These
closed local facts support a source-rooted global exploration.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.FourSlot

/-- A two-valued code for actual rooted pair-preserving slot transports. -/
noncomputable def rootedPairCodeEmbedding (s t : Slot) : RootedPair s t ↪ Fin 2 :=
  (Fintype.equivFin (RootedPair s t)).toEmbedding.trans
    (Fin.castLEEmb (card_rootedPair_le_two s t))

/-- A six-valued code for actual arbitrary rooted slot transports. -/
noncomputable def rootedCodeEmbedding (s t : Slot) : Rooted s t ↪ Fin 6 :=
  (Fintype.equivFin (Rooted s t)).toEmbedding.trans
    (Fin.castLEEmb (card_rooted_le_six s t))

/-- The entering image is a parameter of the codebook, rather than a second
piece of data recorded at each vertex. -/
noncomputable def rootedPairCode (s : Slot) (e : Slot ≃ Slot) (he : PreservesPairs e) : Fin 2 :=
  rootedPairCodeEmbedding s (e s) ⟨⟨e, rfl⟩, he⟩

noncomputable def rootedCode (s : Slot) (e : Slot ≃ Slot) : Fin 6 :=
  rootedCodeEmbedding s (e s) ⟨e, rfl⟩

/-- Once the entering image is forced by the preceding edge, the two-valued
code determines the entire good Fourier-star transport. -/
theorem rootedPairCode_determines (s : Slot) (e f : Slot ≃ Slot)
    (he : PreservesPairs e) (hf : PreservesPairs f)
    (henter : e s = f s) (hcode : rootedPairCode s e he = rootedPairCode s f hf) :
    e = f := by
  have hcode' : rootedPairCodeEmbedding s (f s) ⟨⟨e, henter⟩, he⟩ =
      rootedPairCodeEmbedding s (f s) ⟨⟨f, rfl⟩, hf⟩ := by
    have htransport (t : Slot) (ht : e s = t) :
        rootedPairCode s e he = rootedPairCodeEmbedding s t ⟨⟨e, ht⟩, he⟩ := by
      subst t
      rfl
    rw [htransport (f s) henter] at hcode
    simpa only [rootedPairCode] using hcode
  exact congrArg (fun z : RootedPair s (f s) => z.val.val)
    ((rootedPairCodeEmbedding s (f s)).injective hcode')

/-- The analogous bad-star code has only six choices once the incoming slot
image has been forced; it stores no new target slot. -/
theorem rootedCode_determines (s : Slot) (e f : Slot ≃ Slot)
    (henter : e s = f s) (hcode : rootedCode s e = rootedCode s f) : e = f := by
  have hcode' : rootedCodeEmbedding s (f s) ⟨e, henter⟩ =
      rootedCodeEmbedding s (f s) ⟨f, rfl⟩ := by
    have htransport (t : Slot) (ht : e s = t) :
        rootedCode s e = rootedCodeEmbedding s t ⟨e, ht⟩ := by
      subst t
      rfl
    rw [htransport (f s) henter] at hcode
    simpa only [rootedCode] using hcode
  exact congrArg (fun z : Rooted s (f s) => z.val)
    ((rootedCodeEmbedding s (f s)).injective hcode')

end EllipsoidFitting.Graph.FourSlot

namespace EllipsoidFitting.Graph.BipartiteShape

/-- A column of total weight at most two has at most one other positive row
after the current positive row is fixed. -/
theorem column_other_row_unique (τ : BipartiteShape) (c : Fin τ.circles)
    (hcol : (∑ a, τ.index a c) ≤ 2)
    (a b d : Fin τ.squares) (hba : b ≠ a) (hda : d ≠ a)
    (ha : 0 < τ.index a c) (hb : 0 < τ.index b c) (hd : 0 < τ.index d c) : b = d := by
  classical
  by_contra hbd
  have hsum : τ.index a c + τ.index b c + τ.index d c ≤ ∑ x, τ.index x c := by
    calc
      _ = ∑ x ∈ ({a, b, d} : Finset (Fin τ.squares)), τ.index x c := by
        simp [hbd, Ne.symm hba, Ne.symm hda, Nat.add_assoc]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

/-- Every bridge joining distinct square rows through a degree-two column
uses index one at both endpoints. Repeated `h₂` slots cannot form such a bridge. -/
theorem column_bridge_indices_one (τ : BipartiteShape) (c : Fin τ.circles)
    (hcol : (∑ a, τ.index a c) ≤ 2)
    (a b : Fin τ.squares) (hab : a ≠ b)
    (ha : 0 < τ.index a c) (hb : 0 < τ.index b c) :
    τ.index a c = 1 ∧ τ.index b c = 1 := by
  classical
  have hsum : τ.index a c + τ.index b c ≤ ∑ x, τ.index x c := by
    calc
      _ = ∑ x ∈ ({a, b} : Finset (Fin τ.squares)), τ.index x c := by
        simp [hab]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

/-- Once a bridge's target circle and its other square are forced, its target
Fourier slot is unique as well. It need not be recorded separately. -/
theorem rowSlot_eq_of_column_bridge (τ : BipartiteShape) (c : Fin τ.circles)
    (hcol : (∑ a, τ.index a c) ≤ 2) (a b : Fin τ.squares) (hab : a ≠ b)
    (ha : 0 < τ.index a c) (s q : τ.RowSlot b) (hs : s.1 = c) (hq : q.1 = c) : s = q := by
  rcases s with ⟨cs, j⟩
  rcases q with ⟨cq, l⟩
  change cs = c at hs
  change cq = c at hq
  subst cs
  subst cq
  have hb : 0 < τ.index b c := by
    have hh := j.isLt
    omega
  have hidx := (column_bridge_indices_one τ c hcol a b hab ha hb).2
  have hjl : j = l := by
    apply Fin.ext
    have hj := j.isLt
    have hl := l.isLt
    omega
  exact congrArg (fun z => (⟨c, z⟩ : τ.RowSlot b)) hjl

end EllipsoidFitting.Graph.BipartiteShape
