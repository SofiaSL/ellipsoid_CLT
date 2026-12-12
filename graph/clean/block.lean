import graph.clean.block_inverse_payload
import graph.receiver_path_continuation
import graph.clean.unpaired_budget
import graph.core.adaptive_pair_stream
import graph.core.exceptional_encoding
import graph.core.global_row_forest
import graph.core.circle

/-!
# Block

This module collects the following parts, each in its own section:

- `block_entering_orientation`: A known clean-block boundary mate fixes the actual pair orientation
- `block_atomic_state`: Actual clean pairs are atomic decoded-block units
- `block_frontier_entry`: The first nonroot clean-block visit has an actual boundary entry
- `block_internal_retention`: Actual clean-pair internal circles survive the expanded cut
-/

/-! ## `block_entering_orientation` -/

section

/-!
# A known clean-block boundary mate fixes the actual pair orientation

For an entering source slot at either outer boundary, the observed target
circle is the matching receiver boundary precisely in the direct case.
The two receiver boundaries are distinct, so a previously recovered actual
entering mate leaves no independent orientation bit for this pair.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private theorem entering_mate_circle_class {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)}
    (W : OverlapWickWitness p) (i j : Fin k)
    (s : CleanBlockSlots (Cactus.encode (ts i)).toShape)
    (t : CleanBlockSlots (Cactus.encode (ts j)).toShape)
    (hm : W.mate (cleanBlockSlotOccurrence i s) = cleanBlockSlotOccurrence j t) :
    Quotient.mk p.circle ⟨j,t.2.1⟩ = Quotient.mk p.circle ⟨i,s.2.1⟩ := by
  have hh := W.mate_circle_class (cleanBlockSlotOccurrence i s)
  rw [hm] at hh
  exact hh

/-- The left-boundary entering mate determines both values of the actual
canonical orientation from its target circle. -/
theorem cleanGoodPair_left_entering_mate_orientation {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p)
    (s : CleanBlockSlots (Cactus.encode (ts i)).toShape)
    (t : CleanBlockSlots (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape)
    (hs : s.2.1 = (Cactus.encode (ts i)).toShape.left)
    (hm : W.mate (cleanBlockSlotOccurrence i s) =
      cleanBlockSlotOccurrence (firstReuseReceiver ts d p h i) t) :
    (canonicalReceiverOrientation ts d p h i = true ↔
      t.2.1 = (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape.left) ∧
    (canonicalReceiverOrientation ts d p h i = false ↔
      t.2.1 = (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape.right) := by
  have hclass := entering_mate_circle_class ts W i _ s t hm
  rw [hs] at hclass
  rcases canonicalReceiverOrientation_boundary ts d p h i
      (cleanGoodFirstPositions_subset ts p hi) with ⟨ho,hl,hr⟩ | ⟨ho,hl,hr⟩
  · have ht : t.2.1 = (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape.left :=
      p.circle_injective _ _ _ (Quotient.exact (hclass.trans hl.symm))
    simp [ho,ht,
      
      ]
    exact ⟨rfl, (Cactus.encode (ts (firstReuseReceiver ts d p h i))).boundary_distinct⟩
  · have ht : t.2.1 = (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape.right :=
      p.circle_injective _ _ _ (Quotient.exact (hclass.trans hr.symm))
    simp [ho,ht,
      
      ]
    exact ⟨Ne.symm (Cactus.encode (ts (firstReuseReceiver ts d p h i))).boundary_distinct, rfl⟩

/-- The right-boundary entering mate gives the same orientation rule with
the receiver's right boundary as the direct target. -/
theorem cleanGoodPair_right_entering_mate_orientation {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p)
    (s : CleanBlockSlots (Cactus.encode (ts i)).toShape)
    (t : CleanBlockSlots (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape)
    (hs : s.2.1 = (Cactus.encode (ts i)).toShape.right)
    (hm : W.mate (cleanBlockSlotOccurrence i s) =
      cleanBlockSlotOccurrence (firstReuseReceiver ts d p h i) t) :
    (canonicalReceiverOrientation ts d p h i = true ↔
      t.2.1 = (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape.right) ∧
    (canonicalReceiverOrientation ts d p h i = false ↔
      t.2.1 = (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape.left) := by
  have hclass := entering_mate_circle_class ts W i _ s t hm
  rw [hs] at hclass
  rcases canonicalReceiverOrientation_boundary ts d p h i
      (cleanGoodFirstPositions_subset ts p hi) with ⟨ho,hl,hr⟩ | ⟨ho,hl,hr⟩
  · have ht : t.2.1 = (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape.right :=
      p.circle_injective _ _ _ (Quotient.exact (hclass.trans hr.symm))
    simp [ho,ht,
      
      ]
    exact ⟨rfl, Ne.symm (Cactus.encode (ts (firstReuseReceiver ts d p h i))).boundary_distinct⟩
  · have ht : t.2.1 = (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape.left :=
      p.circle_injective _ _ _ (Quotient.exact (hclass.trans hl.symm))
    simp [ho,ht,
      
      ]
    exact ⟨(Cactus.encode (ts (firstReuseReceiver ts d p h i))).boundary_distinct, rfl⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `block_atomic_state` -/

section

/-!
# Actual clean pairs are atomic decoded-block units

Every actual slot in a clean canonical pair mates into the opposite block.
Consequently its whole slot support and row support are mate-stable, and
an outside row step cannot enter it. A decoded state starts empty and is
kept saturated on whole clean pairs: an ordinary clean-unpaired row-pair
step preserves saturation; a whole clean-block step saturates both blocks
at once. An encountered receiver row has exactly the same transition.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def cleanPairSlotSupport {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i j : Fin k) :
    Finset (FourierSlotOccurrence (Shapes ts)) :=
  Finset.univ.filter (fun a => a.1.1 = i ∨ a.1.1 = j)

noncomputable def cleanPairRowSupport {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i j : Fin k) :
    Finset (SquareOccurrence (Shapes ts)) :=
  Finset.univ.filter (fun b => b.1 = i ∨ b.1 = j)

@[simp] theorem mem_cleanPairSlotSupport {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i j : Fin k)
    (a : FourierSlotOccurrence (Shapes ts)) :
    a ∈ cleanPairSlotSupport ts i j ↔ a.1.1 = i ∨ a.1.1 = j := by
  classical
  simp only [cleanPairSlotSupport, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem mem_cleanPairRowSupport {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i j : Fin k)
    (b : SquareOccurrence (Shapes ts)) :
    b ∈ cleanPairRowSupport ts i j ↔ b.1 = i ∨ b.1 = j := by
  classical
  simp only [cleanPairRowSupport, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem blockSlotEquiv_mate_blocks {k : ℕ}
    {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) (i j : Fin k)
    (F : CleanBlockSlots (τ i) ≃ CleanBlockSlots (τ j))
    (hF : ∀ s, W.mate (cleanBlockSlotOccurrence i s) = cleanBlockSlotOccurrence j (F s)) :
    (∀ a : FourierSlotOccurrence τ, a.1.1 = i → (W.mate a).1.1 = j) ∧
    (∀ a : FourierSlotOccurrence τ, a.1.1 = j → (W.mate a).1.1 = i) := by
  constructor
  · rintro ⟨⟨t,⟨b,c⟩⟩,r⟩ ht
    change t = i at ht
    subst t
    exact congrArg (fun a : FourierSlotOccurrence τ => a.1.1) (hF ⟨b,⟨c,r⟩⟩)
  · rintro ⟨⟨t,⟨b,c⟩⟩,r⟩ ht
    change t = j at ht
    subst t
    let z : CleanBlockSlots (τ j) := ⟨b,⟨c,r⟩⟩
    obtain ⟨s,hs⟩ := F.surjective z
    have hh := congrArg W.mate (hF s)
    rw [W.mate_involutive,hs] at hh
    exact (congrArg (fun a : FourierSlotOccurrence τ => a.1.1) hh).symm

/-- Actual clean source and receiver blocks exchange every slot, including
all receiver-first visits and all repeated Hermite ordinals. -/
theorem cleanGoodPair_mate_opposite_block {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p) :
    (∀ a : FourierSlotOccurrence (Shapes ts), a.1.1 = i →
      (W.mate a).1.1 = firstReuseReceiver ts d p h i) ∧
    (∀ a : FourierSlotOccurrence (Shapes ts), a.1.1 = firstReuseReceiver ts d p h i →
      (W.mate a).1.1 = i) := by
  rcases cleanBlock_actual_payload_exists ts d p h W i hi with ⟨P,hP⟩ | ⟨P,hP⟩
  · exact blockSlotEquiv_mate_blocks W i _ (cleanPayloadSlotEquiv P) hP
  · exact blockSlotEquiv_mate_blocks W i _
      (cleanPayloadSlotEquiv
        (σ := (Shapes ts (firstReuseReceiver ts d p h i)).transpose) P) hP

/-- The complete physical slot support of the actual pair is mate-stable.
In particular, an outside slot cannot mate into either pair block. -/
theorem cleanGoodPair_mate_mem_slots_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p)
    (a : FourierSlotOccurrence (Shapes ts)) :
    W.mate a ∈ cleanPairSlotSupport ts i (firstReuseReceiver ts d p h i) ↔
      a ∈ cleanPairSlotSupport ts i (firstReuseReceiver ts d p h i) := by
  have hc := cleanGoodPair_mate_opposite_block ts d p h W i hi
  have hm (a : FourierSlotOccurrence (Shapes ts))
      (ha : a ∈ cleanPairSlotSupport ts i (firstReuseReceiver ts d p h i)) :
      W.mate a ∈ cleanPairSlotSupport ts i (firstReuseReceiver ts d p h i) := by
    rcases (mem_cleanPairSlotSupport ts _ _ _).mp ha with ha | ha
    · exact (mem_cleanPairSlotSupport ts _ _ _).mpr (Or.inr (hc.1 a ha))
    · exact (mem_cleanPairSlotSupport ts _ _ _).mpr (Or.inl (hc.2 a ha))
  constructor
  · intro ha
    have hh := hm (W.mate a) ha
    simpa only [W.mate_involutive a] using hh
  · exact hm a

/-- Membership of an actual row and its seed-defined square mate agrees,
even when the row being queried is outside the clean pair. -/
theorem cleanGoodPair_squareMate_mem_rows_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p)
    (b : SquareOccurrence (Shapes ts)) :
    squareMate ts W b ∈ cleanPairRowSupport ts i (firstReuseReceiver ts d p h i) ↔
      b ∈ cleanPairRowSupport ts i (firstReuseReceiver ts d p h i) := by
  have hh := cleanGoodPair_mate_mem_slots_iff ts d p h W i hi (squareSeed ts b)
  simp only [mem_cleanPairSlotSupport] at hh
  change ((W.mate (squareSeed ts b)).1.1 = i ∨
      (W.mate (squareSeed ts b)).1.1 = firstReuseReceiver ts d p h i) ↔
    ((squareSeed ts b).1.1 = i ∨ (squareSeed ts b).1.1 = firstReuseReceiver ts d p h i) at hh
  have hb : (squareSeed ts b).1.1 = b.1 :=
    congrArg Sigma.fst (slotSquare_squareSeed ts b)
  simpa only [mem_cleanPairRowSupport, squareMate, slotSquare,hb] using hh

/-- The actual whole clean-pair row support is closed under the square mate. -/
theorem cleanGoodPair_rows_pairClosed {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p) :
    PairClosed ts W (cleanPairRowSupport ts i (firstReuseReceiver ts d p h i)) := by
  intro b hb
  exact (cleanGoodPair_squareMate_mem_rows_iff ts d p h W i hi b).mpr hb

private theorem cleanPairRowSupports_disjoint {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i j : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p)
    (hj : j ∈ cleanGoodFirstPositions ts p) (hne : i ≠ j) :
    Disjoint (cleanPairRowSupport ts i (firstReuseReceiver ts d p h i))
      (cleanPairRowSupport ts j (firstReuseReceiver ts d p h j)) := by
  classical
  have hcross (a b : Fin k) (ha : a ∈ cleanGoodFirstPositions ts p)
      (hb : b ∈ cleanGoodFirstPositions ts p) : a ≠ firstReuseReceiver ts d p h b := by
    intro he
    apply (Finset.disjoint_left.mp
      (cleanGoodFirstPositions_disjoint_cleanLastPositions ts d p h)) ha
    exact Finset.mem_image.mpr ⟨b,hb,he.symm⟩
  apply Finset.disjoint_left.mpr
  intro b hbi hbj
  rcases (mem_cleanPairRowSupport ts _ _ b).mp hbi with hbi | hbi
  · rcases (mem_cleanPairRowSupport ts _ _ b).mp hbj with hbj | hbj
    · exact hne (hbi.symm.trans hbj)
    · exact hcross i j hi hj (hbi.symm.trans hbj)
  · rcases (mem_cleanPairRowSupport ts _ _ b).mp hbj with hbj | hbj
    · exact hcross j i hj hi (hbj.symm.trans hbi)
    · obtain ⟨hFi,hgi⟩ := (mem_goodFirstPositions ts p i).mp
        (cleanGoodFirstPositions_subset ts p hi)
      obtain ⟨hFj,hgj⟩ := (mem_goodFirstPositions ts p j).mp
        (cleanGoodFirstPositions_subset ts p hj)
      exact hne (nonexceptional_firstReuseReceiver_injective ts d p h i j
        hFi hFj hgi hgj (hbi.symm.trans hbj))

/-- The decoder's state invariant requires whole clean pairs to be either
untouched or fully decoded. It is initialized empty and preserved below;
it is not an extra hypothesis about an overlap or its Wick geometry. -/
def CleanBlocksSaturated {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (S : Finset (SquareOccurrence (Shapes ts))) : Prop :=
  ∀ i ∈ cleanGoodFirstPositions ts p,
    Disjoint S (cleanPairRowSupport ts i (firstReuseReceiver ts d p h i)) ∨
      cleanPairRowSupport ts i (firstReuseReceiver ts d p h i) ⊆ S

def CleanBlockAtomicState {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (S : Finset (SquareOccurrence (Shapes ts))) : Prop :=
  PairClosed ts W S ∧ CleanBlocksSaturated ts d p h S

noncomputable def advanceCleanBlock {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (S : Finset (SquareOccurrence (Shapes ts))) (i : Fin k) :
    Finset (SquareOccurrence (Shapes ts)) :=
  S ∪ cleanPairRowSupport ts i (firstReuseReceiver ts d p h i)

theorem cleanBlockAtomicState_empty {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) : CleanBlockAtomicState ts d p h W ∅ := by
  constructor
  · intro b hb
    simp only [Finset.notMem_empty] at hb
  · intro i hi
    exact Or.inl (Finset.disjoint_empty_left _)

/-- A whole-block step preserves the initialized atomic state and marks
all rows of both actual blocks, regardless of which half was visited. -/
theorem advanceCleanBlock_atomic {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (S : Finset (SquareOccurrence (Shapes ts)))
    (hS : CleanBlockAtomicState ts d p h W S)
    (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p) :
    CleanBlockAtomicState ts d p h W (advanceCleanBlock ts d p h S i) := by
  constructor
  · intro b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · exact Finset.mem_union_left _ (hS.1 b hb)
    · exact Finset.mem_union_right _ (cleanGoodPair_rows_pairClosed ts d p h W i hi b hb)
  · intro j hj
    by_cases hij : i = j
    · subst j
      exact Or.inr Finset.subset_union_right
    · rcases hS.2 j hj with hd | hf
      · left
        apply Finset.disjoint_left.mpr
        intro b hb hbj
        rcases Finset.mem_union.mp hb with hb | hb
        · exact (Finset.disjoint_left.mp hd) hb hbj
        · exact (Finset.disjoint_left.mp
            (cleanPairRowSupports_disjoint ts d p h i j hi hj hij)) hb hbj
      · exact Or.inr (hf.trans Finset.subset_union_left)

/-- A first visit to either actual pair half finds the entire clean pair
untouched; adding its whole support contributes exactly those new rows. -/
theorem advanceCleanBlock_new_pair {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (S : Finset (SquareOccurrence (Shapes ts)))
    (hS : CleanBlockAtomicState ts d p h W S)
    (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p)
    (b : SquareOccurrence (Shapes ts))
    (hb : b ∈ cleanPairRowSupport ts i (firstReuseReceiver ts d p h i)) (hbS : b ∉ S) :
    Disjoint S (cleanPairRowSupport ts i (firstReuseReceiver ts d p h i)) ∧
      (advanceCleanBlock ts d p h S i).card =
        S.card + (cleanPairRowSupport ts i (firstReuseReceiver ts d p h i)).card := by
  have hd : Disjoint S (cleanPairRowSupport ts i (firstReuseReceiver ts d p h i)) := by
    rcases hS.2 i hi with hd | hf
    · exact hd
    · exact False.elim (hbS (hf hb))
  exact ⟨hd,Finset.card_union_of_disjoint hd⟩

/-- An ordinary step at a clean-unpaired position stays outside every clean
pair. Together with whole-block steps, it preserves atomic saturation. -/
theorem advanceUnpairedRow_atomic {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (S : Finset (SquareOccurrence (Shapes ts)))
    (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b)
    (hu : b.1 ∈ cleanUnpairedPositions ts d p h) :
    CleanBlockAtomicState ts d p h W (advancePair ts W S b) := by
  classical
  constructor
  · exact advancePair_pairClosed ts W S hS.1 b hb
  · intro i hi
    have hbi : b ∉ cleanPairRowSupport ts i (firstReuseReceiver ts d p h i) := by
      intro hbi
      have hnot := (Finset.mem_sdiff.mp hu).2
      apply hnot
      rcases (mem_cleanPairRowSupport ts _ _ b).mp hbi with he | he
      · exact Finset.mem_union_left _ (by simpa only [he] using hi)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hi,he.symm⟩)
    have hmi : squareMate ts W b ∉ cleanPairRowSupport ts i (firstReuseReceiver ts d p h i) :=
      fun hm => hbi ((cleanGoodPair_squareMate_mem_rows_iff ts d p h W i hi b).mp hm)
    rcases hS.2 i hi with hd | hf
    · left
      apply Finset.disjoint_left.mpr
      intro a ha hai
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hbi hai
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hmi hai
        · exact (Finset.disjoint_left.mp hd) ha hai
    · right
      intro a ha
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hf ha))

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `block_frontier_entry` -/

section

/-!
# The first nonroot clean-block visit has an actual boundary entry

The atomic state makes a clean block pair either untouched or fully
decoded. At the least-rank undecoded row, a lower-rank predecessor is
already decoded, so it cannot belong to that untouched pair. The actual
source step therefore crosses original blocks and enters at a boundary.
The argument treats a first visit in the receiver in exactly the same way.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem cleanBlock_first_nonroot_entry_boundary {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts))
    (S : Finset (SquareOccurrence (Shapes ts)))
    (hS : CleanBlockAtomicState ts d p h W S)
    (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p)
    (a : SquareOccurrence (Shapes ts))
    (hpair : a ∈ cleanPairRowSupport ts i (firstReuseReceiver ts d p h i))
    (hn : nextUndecodedRow ts (regularRowsOfCut ts D) (globalRowRank ts D) S = some a)
    (hroot : a ∉ globalRowRoots ts D) :
    BoundaryCircleOccurrence ts (slotCircle ts (rowFiberSlot ts a (globalRowEnter ts D a))) := by
  classical
  obtain ⟨haA, haS⟩ := Finset.mem_sdiff.mp
    (nextUndecodedRow_spec ts (regularRowsOfCut ts D) (globalRowRank ts D) S a hn).1
  obtain ⟨b, hbA, hrank, c, hc, hbc, henter⟩ :=
    global_row_forest_source_geometry ts D a haA hroot
  have hbS := lower_rank_mem_decoded_of_next ts (regularRowsOfCut ts D)
    (globalRowRank ts D) S a b hn hbA hrank
  have hdisjoint := (advanceCleanBlock_new_pair ts d p h W S hS i hi a hpair haS).1
  have hne : a.1 ≠ b.1 := by
    intro hab
    have hbpair : b ∈ cleanPairRowSupport ts i (firstReuseReceiver ts d p h i) := by
      apply (mem_cleanPairRowSupport ts _ _ b).mpr
      have ha := (mem_cleanPairRowSupport ts _ _ a).mp hpair
      simpa only [hab] using ha
    exact (Finset.disjoint_left.mp hdisjoint) hbS hbpair
  exact entering_boundary_of_other_block_predecessor ts a b hne c hbc
    (globalRowEnter ts D a) henter

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `block_internal_retention` -/

section

/-!
# Actual clean-pair internal circles survive the expanded cut

The two blocks of a clean canonical pair are F and R. Their internal
circles are therefore absent from the original S-middle cut. The actual
whole-block Wick equivalence preserves internal circles in either boundary
orientation, so no slot at an original cut can mate into either block's
internal circles. This proves retention in the explicit enlarged cut.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem payload_slot_at_circle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (a : FourierSlotOccurrence (Shapes ts)) (i : Fin k) (c : Fin (Shapes ts i).circles)
    (h : slotCircle ts a = ⟨i,c⟩) :
    ∃ s : CleanBlockSlots (Shapes ts i),
      a = cleanBlockSlotOccurrence i s ∧ s.2.1 = c := by
  rcases a with ⟨⟨t,⟨b,c'⟩⟩,r⟩
  change (⟨t,c'⟩ : CircleOccurrence (Shapes ts)) = ⟨i,c⟩ at h
  cases h
  exact ⟨⟨b,⟨c,r⟩⟩,rfl,rfl⟩

private theorem internal_occurrence_not_deleted {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) (hn : ¬MiddleBlockStep p i) (c : Fin (Shapes ts i).circles)
    (hl : c ≠ (Shapes ts i).left) (hr : c ≠ (Shapes ts i).right) :
    ¬Deleted ts p (occurrenceNode ts ⟨i,c⟩) := by
  rw [occurrenceNode, dite_eq_right hl, dite_eq_right hr]
  exact fun h => hn h.1

private theorem internal_occurrence_not_expanded {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (i : Fin k) (c : Fin (Shapes ts i).circles)
    (hl : c ≠ (Shapes ts i).left) (hr : c ≠ (Shapes ts i).right)
    (hsource : ¬Deleted ts p (occurrenceNode ts ⟨i,c⟩))
    (hmate : ∀ a : FourierSlotOccurrence (Shapes ts), slotCircle ts a = ⟨i,c⟩ →
      ¬Deleted ts p (slotNode ts (W.mate a))) :
    occurrenceNode ts ⟨i,c⟩ ∉ expandedCircleCuts ts W := by
  intro hx
  rcases (mem_expandedCircleCuts_iff ts W _).mp hx with hD | ⟨a,hDa,ha⟩
  · exact hsource hD
  · let x : InternalCircle ts := ⟨⟨i,c⟩,hl,hr⟩
    have hnode : occurrenceNode ts ⟨i,c⟩ = Sum.inl x :=
      (occurrenceNode_internal_iff ts _ x).mpr rfl
    have hc : slotCircle ts (W.mate a) = ⟨i,c⟩ :=
      (occurrenceNode_internal_iff ts _ x).mp (ha.trans hnode)
    have hn := hmate (W.mate a) hc
    rw [W.mate_involutive a] at hn
    exact hn hDa

private theorem block_slotEquiv_internal_retention {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (i j : Fin k)
    (hi : ¬MiddleBlockStep p i) (hj : ¬MiddleBlockStep p j)
    (F : CleanBlockSlots (Shapes ts i) ≃ CleanBlockSlots (Shapes ts j))
    (hint : ∀ s,
      ((F s).2.1 ≠ (Shapes ts j).left ∧ (F s).2.1 ≠ (Shapes ts j).right) ↔
      (s.2.1 ≠ (Shapes ts i).left ∧ s.2.1 ≠ (Shapes ts i).right))
    (hW : ∀ s, W.mate (cleanBlockSlotOccurrence i s) =
      cleanBlockSlotOccurrence j (F s)) :
    (∀ c, c ≠ (Shapes ts i).left → c ≠ (Shapes ts i).right →
      occurrenceNode ts ⟨i,c⟩ ∉ expandedCircleCuts ts W) ∧
    (∀ c, c ≠ (Shapes ts j).left → c ≠ (Shapes ts j).right →
      occurrenceNode ts ⟨j,c⟩ ∉ expandedCircleCuts ts W) := by
  constructor
  · intro c hl hr
    apply internal_occurrence_not_expanded ts W i c hl hr
      (internal_occurrence_not_deleted ts p i hi c hl hr)
    intro a ha
    obtain ⟨s,rfl,hs⟩ := payload_slot_at_circle ts a i c ha
    have ht := (hint s).mpr (by simpa only [hs] using And.intro hl hr)
    rw [hW s]
    change ¬Deleted ts p (occurrenceNode ts ⟨j,(F s).2.1⟩)
    exact internal_occurrence_not_deleted ts p j hj _ ht.1 ht.2
  · intro c hl hr
    apply internal_occurrence_not_expanded ts W j c hl hr
      (internal_occurrence_not_deleted ts p j hj c hl hr)
    intro a ha
    obtain ⟨t,rfl,ht⟩ := payload_slot_at_circle ts a j c ha
    obtain ⟨s,hs⟩ := F.surjective t
    have hFc : (F s).2.1 = c :=
      (congrArg (fun z : CleanBlockSlots (Shapes ts j) => z.2.1) hs).trans ht
    have hsi := (hint s).mp
      ⟨fun he => hl (hFc.symm.trans he), fun he => hr (hFc.symm.trans he)⟩
    have hm : W.mate (cleanBlockSlotOccurrence i s) = cleanBlockSlotOccurrence j t := by
      rw [hW s,hs]
    have hback := congrArg W.mate hm
    rw [W.mate_involutive] at hback
    rw [← hback]
    change ¬Deleted ts p (occurrenceNode ts ⟨i,s.2.1⟩)
    exact internal_occurrence_not_deleted ts p i hi _ hsi.1 hsi.2

private theorem iso_internal_circle_iff {τ σ : BipartiteShape}
    (e : BipartiteShape.Iso τ σ) (c : Fin τ.circles) :
    (e.circle c ≠ σ.left ∧ e.circle c ≠ σ.right) ↔
      (c ≠ τ.left ∧ c ≠ τ.right) := by
  constructor
  · intro h
    exact ⟨fun hc => h.1 (by simpa only [hc] using e.left),
      fun hc => h.2 (by simpa only [hc] using e.right)⟩
  · intro h
    exact ⟨fun hc => h.1 (e.circle.injective (hc.trans e.left.symm)),
      fun hc => h.2 (e.circle.injective (hc.trans e.right.symm))⟩

private theorem payload_circle_projection {τ σ : BipartiteShape}
    (P : CleanBlockMatePayload τ σ) (s : CleanBlockSlots τ) :
    (cleanPayloadSlotEquiv P s).2.1 = P.1.circle s.2.1 := rfl

/-- Both actual clean-pair blocks retain every internal physical circle,
including in the mate-stable enlarged cut. No NoAdjacentFR hypothesis is
needed for this block-local fact. -/
theorem cleanGoodPair_internal_circles_retained {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p) :
    (∀ c, c ≠ (Shapes ts i).left → c ≠ (Shapes ts i).right →
      occurrenceNode ts ⟨i,c⟩ ∉ expandedCircleCuts ts W) ∧
    (∀ c, c ≠ (Shapes ts (firstReuseReceiver ts d p h i)).left →
      c ≠ (Shapes ts (firstReuseReceiver ts d p h i)).right →
      occurrenceNode ts ⟨firstReuseReceiver ts d p h i,c⟩ ∉ expandedCircleCuts ts W) := by
  obtain ⟨hF,hgood⟩ := (mem_goodFirstPositions ts p i).mp
    (cleanGoodFirstPositions_subset ts p hi)
  obtain ⟨hR,_,_⟩ := nonexceptional_firstReuseReceiver_spec ts d p h i hF hgood
  have hiS : ¬MiddleBlockStep p i := fun hS => hS.1 hF
  have hjS : ¬MiddleBlockStep p (firstReuseReceiver ts d p h i) := fun hS => hS.2 hR
  rcases cleanBlock_actual_payload_exists ts d p h W i hi with ⟨P,hP⟩ | ⟨P,hP⟩
  · apply block_slotEquiv_internal_retention ts W i (firstReuseReceiver ts d p h i)
      hiS hjS (cleanPayloadSlotEquiv P) _ hP
    intro s
    exact iso_internal_circle_iff P.1 s.2.1
  · apply block_slotEquiv_internal_retention ts W i (firstReuseReceiver ts d p h i)
      hiS hjS (cleanPayloadSlotEquiv
        (σ := (Shapes ts (firstReuseReceiver ts d p h i)).transpose) P) _ hP
    intro s
    have hh := iso_internal_circle_iff P.1 s.2.1
    change (P.1.circle s.2.1 ≠ (Shapes ts (firstReuseReceiver ts d p h i)).right ∧
      P.1.circle s.2.1 ≠ (Shapes ts (firstReuseReceiver ts d p h i)).left) ↔ _ at hh
    change (P.1.circle s.2.1 ≠ (Shapes ts (firstReuseReceiver ts d p h i)).left ∧
      P.1.circle s.2.1 ≠ (Shapes ts (firstReuseReceiver ts d p h i)).right) ↔
      (s.2.1 ≠ (Shapes ts i).left ∧ s.2.1 ≠ (Shapes ts i).right)
    constructor
    · intro hc
      exact hh.mp ⟨hc.2,hc.1⟩
    · intro hc
      have he := hh.mpr hc
      exact ⟨he.2,he.1⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
