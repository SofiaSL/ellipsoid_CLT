import graph.critical.last
import graph.core.prefix_atomic_event
import graph.critical.E_only
import graph.chronological.compact_atomic_budget

/-!
# Last tagged directions

This module collects the following parts, each in its own section:

- `last_rank_locality`: Stable numeric LAST ranks and their actual local data
- `last_raw_directions`: Sparse component directions with a common raw cross-word interface
- `last_read_budget`: Actual LAST-run binary and ternary read allocation
- `last_tagged_directions`: The raw LAST predicate is computed from tags and sparse S components
-/

/-! ## `last_rank_locality` -/

section

/-! # Stable numeric LAST ranks and their actual local data

The least-source tie is resolved by the raw row number, while forest distance
still has priority. Local ranks and entering slots are literal functions of
one original tree, its exceptional row addresses and the source row address.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def C0rawExceptionalRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (i : Fin k) : Finset ℕ :=
  (directionExceptionalRows ts E i).image Fin.val

noncomputable def C0rowSetFromRaw (t : Quantitative.DerivationTree) (R : Finset ℕ) :
    Finset (Fin (Cactus.encode t).toShape.squares) :=
  Finset.univ.filter (fun a => a.val ∈ R)

@[simp] theorem C0rowSetFromRaw_actual {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (i : Fin k) :
    C0rowSetFromRaw (ts i) (C0rawExceptionalRows ts E i) = directionExceptionalRows ts E i := by
  ext a
  simp only [C0rowSetFromRaw,C0rawExceptionalRows,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨b,hb,he⟩
    exact (Fin.ext he) ▸ hb
  · intro ha
    exact ⟨a,ha,rfl⟩

noncomputable def C0treeRawRank (t : Quantitative.DerivationTree)
    (R : Finset ℕ) (r : ℕ) : ℕ :=
  if hr : r < (Cactus.encode t).toShape.squares then
    if he : (⟨r,hr⟩ : Fin (Cactus.encode t).toShape.squares) ∈ C0rowSetFromRaw t R then 0
    else CriticalRowForest.rank t (C0rowSetFromRaw t R) ⟨⟨r,hr⟩,he⟩ *
      ((Cactus.encode t).toShape.squares + 1) + r
  else 0

noncomputable def C0treeRawEnter (t : Quantitative.DerivationTree)
    (R : Finset ℕ) (r : ℕ) : ℕ × ℕ :=
  if hr : r < (Cactus.encode t).toShape.squares then
    let s : (Cactus.encode t).toShape.RowSlot ⟨r,hr⟩ :=
      if he : (⟨r,hr⟩ : Fin (Cactus.encode t).toShape.squares) ∈ C0rowSetFromRaw t R then
        (PrefixLocal.treeRowNumbering t ⟨r,hr⟩).symm 0
      else CriticalRowForest.enter t (C0rowSetFromRaw t R) ⟨⟨r,hr⟩,he⟩
    (s.1.val,s.2.val)
  else (0,0)

theorem C0canonicalLocalRank_eq_treeRawRank {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (b : SquareOccurrence (Shapes ts)) :
    C0canonicalLocalRank ts E b =
      C0treeRawRank (ts b.1) (C0rawExceptionalRows ts E b.1) b.2.val := by
  unfold C0treeRawRank
  rw [dite_eq_left b.2.isLt,C0rowSetFromRaw_actual]
  have hm := mem_directionExceptionalRows ts E b.1 b.2
  by_cases hb : b ∈ E
  · rw [dite_eq_left (hm.mpr hb)]
    exact dite_eq_left (α := ℕ) hb
  · rw [dite_eq_right (fun he => hb (hm.mp he))]
    exact dite_eq_right (α := ℕ) hb

theorem C0canonicalEnter_eq_treeRawEnter {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (b : SquareOccurrence (Shapes ts)) :
    ((C0canonicalEnter ts E b).1.val,(C0canonicalEnter ts E b).2.val) =
      C0treeRawEnter (ts b.1) (C0rawExceptionalRows ts E b.1) b.2.val := by
  unfold C0treeRawEnter
  rw [dite_eq_left b.2.isLt,C0rowSetFromRaw_actual]
  have hm := mem_directionExceptionalRows ts E b.1 b.2
  by_cases hb : b ∈ E
  · rw [dite_eq_left (hm.mpr hb)]
    have hs : C0canonicalEnter ts E b = (rowFiberNumbering ts b).symm 0 :=
      dite_eq_left hb
    rw [hs]
    rfl
  · rw [dite_eq_right (fun he => hb (hm.mp he))]
    have hs : C0canonicalEnter ts E b =
        CriticalRowForest.enter (ts b.1) (directionExceptionalRows ts E b.1)
          ⟨b.2,fun he => hb ((mem_directionExceptionalRows ts E b.1 b.2).mp he)⟩ :=
      dite_eq_right hb
    rw [hs]

theorem C0canonicalLocalRank_injective_on_retained_block {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (i : Fin k)
    (a b : Fin (Shapes ts i).squares)
    (ha : (⟨i,a⟩ : SquareOccurrence (Shapes ts)) ∉ E)
    (hb : (⟨i,b⟩ : SquareOccurrence (Shapes ts)) ∉ E)
    (he : C0canonicalLocalRank ts E ⟨i,a⟩ = C0canonicalLocalRank ts E ⟨i,b⟩) : a = b := by
  unfold C0canonicalLocalRank at he
  rw [dite_eq_right ha,dite_eq_right hb] at he
  have hmod := congrArg (fun n => n % ((Shapes ts i).squares + 1)) he
  have ha' : a.val < (Shapes ts i).squares + 1 := by omega
  have hb' : b.val < (Shapes ts i).squares + 1 := by omega
  apply Fin.ext
  simpa only [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.mul_zero,Nat.zero_mod,
    Nat.zero_add,Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hb'] using hmod

/-- Across words the rank uses only already revealed literal local data. -/
theorem C0canonicalLocalRank_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (ht : ts a.1 = us b.1) (hr : a.2.val = b.2.val)
    (hE : C0rawExceptionalRows ts E a.1 = C0rawExceptionalRows us F b.1) :
    C0canonicalLocalRank ts E a = C0canonicalLocalRank us F b := by
  rw [C0canonicalLocalRank_eq_treeRawRank,C0canonicalLocalRank_eq_treeRawRank,ht,hE,hr]

/-- The actual source entering slot is likewise derived from the same data. -/
theorem C0canonicalEnter_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hi : a.1 = b.1) (ht : ts a.1 = us b.1) (hr : a.2.val = b.2.val)
    (hE : C0rawExceptionalRows ts E a.1 = C0rawExceptionalRows us F b.1) :
    rawSlot (rowFiberSlot ts a (C0canonicalEnter ts E a)) =
      rawSlot (rowFiberSlot us b (C0canonicalEnter us F b)) := by
  have hs : ((C0canonicalEnter ts E a).1.val,(C0canonicalEnter ts E a).2.val) =
      ((C0canonicalEnter us F b).1.val,(C0canonicalEnter us F b).2.val) := by
    rw [C0canonicalEnter_eq_treeRawEnter,C0canonicalEnter_eq_treeRawEnter,ht,hE,hr]
  exact Prod.ext hi (Prod.ext hr hs)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_raw_directions` -/

section

/-! # Sparse component directions with a common raw cross-word interface

A direction record remains one bit per source-side E-clean component. Its
raw-address projection makes comparison across different ambient words
ordinary equality. Passing to this projection cannot increase its alphabet.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev C0TreeDirectionCode (t : Quantitative.DerivationTree) (R : Finset ℕ) :=
  TraceCut.Component (Cactus.encode t).toShape.Adjacent (fun _ _ h => h.symm)
    (localRowOnlyCut (Cactus.encode t).toShape (C0rowSetFromRaw t R)) → Bool

noncomputable def C0treeDirectionBytes (t : Quantitative.DerivationTree) (R : Finset ℕ)
    (c : C0TreeDirectionCode t R) (r : ℕ) : Bool :=
  if hr : r < (Cactus.encode t).toShape.squares then
    if he : (⟨r,hr⟩ : Fin (Cactus.encode t).toShape.squares) ∉ C0rowSetFromRaw t R then
      c (Quotient.mk _ ⟨.inl ⟨r,hr⟩,(not_mem_localRowOnlyCut_inl _ _ _).mpr he⟩)
    else false
  else false

noncomputable def actualC0rawDirectionBytes {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (E : Finset (SquareOccurrence (Shapes ts))) (i : Fin k) : ℕ → Bool :=
  C0treeDirectionBytes (ts i) (C0rawExceptionalRows ts E i)
    (actualLocalDirectionCode ts p i (C0rowSetFromRaw (ts i) (C0rawExceptionalRows ts E i)))

theorem C0treeDirectionBytes_range_card_le (t : Quantitative.DerivationTree) (R : Finset ℕ) :
    Nat.card (Set.range (C0treeDirectionBytes t R)) ≤
      2 ^ (1 + 4 * (C0rowSetFromRaw t R).card) := by
  have hc := localDirectionCode_card_le (fun _ : Fin 1 => t) 0 (C0rowSetFromRaw t R)
  exact (Finite.card_range_le (C0treeDirectionBytes t R)).trans hc

/-- The projected sparse bit recovers the literal retained row direction. -/
theorem actualC0rawDirectionBytes_at_row {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (i : Fin k)
    (hC : (middleCircles p i).card = 0)
    (hE : ∀ a : Fin (Shapes ts i).squares,
      (⟨i,a⟩ : SquareOccurrence (Shapes ts)) ∉ E → RegularSquare ts p ⟨i,a⟩)
    (a : Fin (Shapes ts i).squares)
    (ha : (⟨i,a⟩ : SquareOccurrence (Shapes ts)) ∉ E) :
    actualC0rawDirectionBytes ts p E i a.val = decide (squareLast p ⟨i,a⟩ = i) := by
  let R := C0rowSetFromRaw (ts i) (C0rawExceptionalRows ts E i)
  have haret : a ∉ R := by
    intro he
    have hh : a ∈ directionExceptionalRows ts E i := by
      simpa only [R,C0rowSetFromRaw_actual] using he
    exact ha ((mem_directionExceptionalRows ts E i a).mp hh)
  have hregular : ∀ b : Fin (Shapes ts i).squares, b ∉ R → RegularSquare ts p ⟨i,b⟩ := by
    intro b hb
    apply hE b
    intro he
    apply hb
    change b ∈ C0rowSetFromRaw (ts i) (C0rawExceptionalRows ts E i)
    rw [C0rowSetFromRaw_actual]
    exact (mem_directionExceptionalRows ts E i b).mpr he
  unfold actualC0rawDirectionBytes C0treeDirectionBytes
  rw [dite_eq_left a.isLt,dite_eq_left haret]
  exact actualLocalDirectionCode_at_row ts d p h i hC R hregular a haret

/-- Equal projected component records identify retained-row LAST support
across varying original tree words. No row-support list is saved. -/
theorem C0last_directions_varying_word_of_raw_component_bytes {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (i : Fin k) (hCp : (middleCircles p i).card = 0) (hCq : (middleCircles q i).card = 0)
    (hE : ∀ a : Fin (Shapes ts i).squares,
      (⟨i,a⟩ : SquareOccurrence (Shapes ts)) ∉ E → RegularSquare ts p ⟨i,a⟩)
    (hF : ∀ a : Fin (Shapes us i).squares,
      (⟨i,a⟩ : SquareOccurrence (Shapes us)) ∉ F → RegularSquare us q ⟨i,a⟩)
    (hc : actualC0rawDirectionBytes ts p E i = actualC0rawDirectionBytes us q F i)
    (a : Fin (Shapes ts i).squares) (b : Fin (Shapes us i).squares)
    (hr : a.val = b.val)
    (ha : (⟨i,a⟩ : SquareOccurrence (Shapes ts)) ∉ E)
    (hb : (⟨i,b⟩ : SquareOccurrence (Shapes us)) ∉ F) :
    squareLast p ⟨i,a⟩ = i ↔ squareLast q ⟨i,b⟩ = i := by
  have hh : actualC0rawDirectionBytes ts p E i a.val =
      actualC0rawDirectionBytes us q F i b.val := by rw [hc,hr]
  rw [actualC0rawDirectionBytes_at_row ts d p hp E i hCp hE a ha,
    actualC0rawDirectionBytes_at_row us d q hq F i hCq hF b hb] at hh
  exact decide_eq_decide.mp hh

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_read_budget` -/

section

/-! # Actual LAST-run binary and ternary read allocation

Whole clean events read no row symbols. Every ordinary read adds two new
actual clean-unpaired rows. A ternary read additionally consumes its actual
exceptional-cut owner, at most once. Thus long clean coefficient blocks are
not charged row bits, and no bad-read placement addresses are stored.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem last_ordinary_source_unpaired {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts)))
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = some b)
    (hm : ¬ChronologicalCleanBlockMode ts p S
      (W.mate (rowFiberSlot ts b (C0canonicalEnter ts E b))).1.1 b.1) :
    b.1 ∈ cleanUnpairedPositions ts d p h := by
  obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
    (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E) S b hn).1
  obtain ⟨_,hblast⟩ := (mem_regularLastRows ts p b).mp hbA
  let s := C0canonicalEnter ts E b
  let e := W.mate (rowFiberSlot ts b s)
  exact (ordinary_last_touch_both_blocks_unpaired ts d p h W S hS b s hbS
    (last_row_source_not_first ts d h b hblast)
    (next_regular_last_row_prior_decoded ts p E S b hn) e.1.1 e.1.2.1
    ⟨e.1.2.2,e.2⟩ rfl hm).1

theorem lastAtomicRun_primary_budget {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S) :
    (S ∩ cleanUnpairedRows ts d p h).card +
        2 * (lastAtomicRun ts d p h W hC0 E n S hS).primary.length ≤
      ((lastAtomicRun ts d p h W hC0 E n S hS).known ∩ cleanUnpairedRows ts d p h).card := by
  induction n generalizing S with
  | zero => simp [lastAtomicRun]
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none => rw [lastAtomicRun_succ_none ts d p h W hC0 E n S hS hn]; simp
    | some b =>
      obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
        (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E) S b hn).1
      let s := C0canonicalEnter ts E b
      let T := chronologicalOnlineAtomicStep ts d p h W S b s
      let hT := lastAtomicStep_atomic ts d p h W E S hS b hn
      have ht := ih T hT
      have hST := (last_online_atomic_step_spec ts d p h W E S hS b s hn).1
      have hinc : (S ∩ cleanUnpairedRows ts d p h).card ≤
          (T ∩ cleanUnpairedRows ts d p h).card :=
        Finset.card_le_card (Finset.inter_subset_inter hST Finset.Subset.rfl)
      rw [lastAtomicRun_succ_some ts d p h W hC0 E n S hS b hn]
      by_cases hm : ChronologicalCleanBlockMode ts p S
        (W.mate (rowFiberSlot ts b (C0canonicalEnter ts E b))).1.1 b.1
      · simp only [actualLastAtomicEventCode,dite_eq_left hm,prependCompactAtomicEvent]
        change (S ∩ cleanUnpairedRows ts d p h).card +
          2 * (lastAtomicRun ts d p h W hC0 E n T hT).primary.length ≤
          ((lastAtomicRun ts d p h W hC0 E n T hT).known ∩ _).card
        omega
      · have hb := ((mem_regularLastRows ts p b).mp hbA).1
        have hu := last_ordinary_source_unpaired ts d p h W E S hS b hn hm
        have hstep : T = advancePair ts W S b := by
          change (if ChronologicalCleanBlockMode ts p S (W.mate (rowFiberSlot ts b s)).1.1 b.1
            then _ else _) = _
          exact ite_eq_right hm
        have hcard : (T ∩ cleanUnpairedRows ts d p h).card =
            (S ∩ cleanUnpairedRows ts d p h).card + 2 := by
          rw [hstep]
          exact compact_unpaired_pair_inter_card ts d p h W S hS.1 b hb hbS hu
        simp only [actualLastAtomicEventCode,dite_eq_right hm,prependCompactAtomicEvent,List.length_cons]
        change (S ∩ cleanUnpairedRows ts d p h).card +
          2 * ((lastAtomicRun ts d p h W hC0 E n T hT).primary.length + 1) ≤
          ((lastAtomicRun ts d p h W hC0 E n T hT).known ∩ _).card
        omega

private theorem last_code_secondary_none_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b)
    (hl : squareLast p b = b.1) (s : RowFiber ts b) :
    (actualC0LastRootedCode ts d h W hC0 b s).2 = none ↔ ExceptionalOwnerUncut ts p b := by
  rw [actualC0LastRootedCode_eq_of_regular_last ts d h W hC0 b hb hl s]
  exact C0LastRootedCode_secondary_none_iff ts d h W hC0 b hb
    (last_row_source_not_first ts d h b hl) hl s

theorem lastAtomicRun_secondary_budget {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S) :
    (lastAtomicRun ts d p h W hC0 E n S hS).secondary.length ≤
      (exceptionalBadOwnerRows ts p \ S).card := by
  induction n generalizing S with
  | zero => simp [lastAtomicRun]
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none => rw [lastAtomicRun_succ_none ts d p h W hC0 E n S hS hn]; simp
    | some b =>
      obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
        (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E) S b hn).1
      obtain ⟨hb,hl⟩ := (mem_regularLastRows ts p b).mp hbA
      let s := C0canonicalEnter ts E b
      let T := chronologicalOnlineAtomicStep ts d p h W S b s
      let hT := lastAtomicStep_atomic ts d p h W E S hS b hn
      have ht := ih T hT
      have hs := last_online_atomic_step_spec ts d p h W E S hS b s hn
      have hremaining : exceptionalBadOwnerRows ts p \ T ⊆ exceptionalBadOwnerRows ts p \ S := by
        intro a ha
        obtain ⟨hab,haT⟩ := Finset.mem_sdiff.mp ha
        exact Finset.mem_sdiff.mpr ⟨hab,fun haS => haT (hs.1 haS)⟩
      rw [lastAtomicRun_succ_some ts d p h W hC0 E n S hS b hn]
      by_cases hm : ChronologicalCleanBlockMode ts p S
        (W.mate (rowFiberSlot ts b (C0canonicalEnter ts E b))).1.1 b.1
      · simp only [actualLastAtomicEventCode,dite_eq_left hm,prependCompactAtomicEvent]
        exact ht.trans (Finset.card_le_card hremaining)
      · simp only [actualLastAtomicEventCode,dite_eq_right hm,prependCompactAtomicEvent]
        by_cases hg : ExceptionalOwnerUncut ts p b
        · have hnone := (last_code_secondary_none_iff ts d h W hC0 b hb hl (C0canonicalEnter ts E b)).mpr hg
          simp only [hnone,Option.toList_none,List.nil_append]
          exact ht.trans (Finset.card_le_card hremaining)
        · have hbad : b ∈ exceptionalBadOwnerRows ts p :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
          have hsub : exceptionalBadOwnerRows ts p \ T ⊆ (exceptionalBadOwnerRows ts p \ S).erase b := by
            intro a ha
            apply Finset.mem_erase.mpr
            refine ⟨?_,hremaining ha⟩
            intro he
            subst a
            exact (Finset.mem_sdiff.mp ha).2 hs.2.1
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hbad,hbS⟩)] at hc
          cases hopt : (actualC0LastRootedCode ts d h W hC0 b (C0canonicalEnter ts E b)).2 with
          | none => exact False.elim (hg ((last_code_secondary_none_iff ts d h W hC0 b hb hl s).mp hopt))
          | some c =>
            simp only [Option.toList_some,List.singleton_append,List.length_cons]
            change (lastAtomicRun ts d p h W hC0 E n T hT).secondary.length + 1 ≤
              (exceptionalBadOwnerRows ts p \ S).card
            have hpos := Finset.card_pos.mpr ⟨b,Finset.mem_sdiff.mpr ⟨hbad,hbS⟩⟩
            omega

/-- Ordinary primary symbols are paid only by the actual unmatched tree
cost; arbitrarily many rows of complete clean pairs read no primary bit. -/
theorem actualLastAtomicRun_primary_cost_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    2 * (actualLastAtomicRun ts d p h W hC0 E).primary.length ≤
      ∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost := by
  have hh := lastAtomicRun_primary_budget ts d p h W hC0 E (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W)
  have hc : ((actualLastAtomicRun ts d p h W hC0 E).known ∩ cleanUnpairedRows ts d p h).card ≤
      (cleanUnpairedRows ts d p h).card := Finset.card_le_card Finset.inter_subset_right
  rw [cleanUnpairedRows_card] at hc
  simp only [Finset.empty_inter,Finset.card_empty,zero_add] at hh
  exact hh.trans hc

theorem actualLastAtomicRun_secondary_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    (actualLastAtomicRun ts d p h W hC0 E).secondary.length ≤
      4 * (exceptionalSquareOccurrences p).card := by
  have hh := lastAtomicRun_secondary_budget ts d p h W hC0 E (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W)
  have ht : (actualLastAtomicRun ts d p h W hC0 E).secondary.length ≤
      (exceptionalBadOwnerRows ts p).card := by simpa only [actualLastAtomicRun,Finset.sdiff_empty] using hh
  exact ht.trans (exceptionalBadOwnerRows_card_le ts p)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_tagged_directions` -/

section

/-! # The raw LAST predicate is computed from tags and sparse S components -/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def actualC0rawTaggedDirections {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (E : Finset (SquareOccurrence (Shapes ts))) (i : Fin k) (r : ℕ) : Bool :=
  if FirstBlockStep p i then false else if LastBlockStep p i then true
  else actualC0rawDirectionBytes ts p E i r

theorem actualC0rawTaggedDirections_at_regular_row {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (hE : ∀ b, b ∉ E ↔ RegularSquare ts p b)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) :
    actualC0rawTaggedDirections ts p E b.1 b.2.val = decide (squareLast p b = b.1) := by
  by_cases hF : FirstBlockStep p b.1
  · have hs := square_first_lt_last d p (fun j => Cactus.encode_index_le_two (ts j))
      (fun j => Cactus.encode_square_not_isolated (ts j)) h b
    rw [hF.1 b.2] at hs
    simp only [actualC0rawTaggedDirections,ite_eq_left hF]
    exact (decide_eq_false_iff_not.mpr (ne_of_gt hs)).symm
  · by_cases hR : LastBlockStep p b.1
    · simp only [actualC0rawTaggedDirections,ite_eq_right hF,ite_eq_left hR,hR.1 b.2,decide_true]
    · have hS : MiddleBlockStep p b.1 := ⟨hF,hR⟩
      simp only [actualC0rawTaggedDirections,ite_eq_right hF,ite_eq_right hR]
      exact actualC0rawDirectionBytes_at_row ts d p h E b.1 (hC0 b.1 hS)
        (fun a ha => (hE _).mp ha) b.2 ((hE b).mpr hb)

/-- Sparse component projection equality and equal tags supply this common
record. F/R positions consume no direction bits. -/
theorem actualC0rawTaggedDirections_eq_of_tags_and_S_bytes {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hS : ∀ i, MiddleBlockStep p i →
      actualC0rawDirectionBytes ts p E i = actualC0rawDirectionBytes us q F i) :
    actualC0rawTaggedDirections ts p E = actualC0rawTaggedDirections us q F := by
  funext i r
  by_cases hf : FirstBlockStep p i
  · simp only [actualC0rawTaggedDirections,ite_eq_left hf,ite_eq_left ((hF i).mp hf)]
  · have hqf : ¬FirstBlockStep q i := fun hh => hf ((hF i).mpr hh)
    by_cases hr : LastBlockStep p i
    · simp only [actualC0rawTaggedDirections,ite_eq_right hf,ite_eq_right hqf,
        ite_eq_left hr,ite_eq_left ((hR i).mp hr)]
    · have hqr : ¬LastBlockStep q i := fun hh => hr ((hR i).mpr hh)
      simp only [actualC0rawTaggedDirections,ite_eq_right hf,ite_eq_right hqf,ite_eq_right hr,ite_eq_right hqr]
      exact congrFun (hS i ⟨hf,hr⟩) r

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
