import graph.offdiag.gram.original.singleton_mark_transport
import graph.offdiag.gram.closed.interval
import graph.offdiag.gram.leading.word_glue
import graph.offdiag.gram.cyclic.permutation_uniqueness
import graph.offdiag.gram.closed.interval_singleton_root

/-!
# Leading

This module collects the following parts, each in its own section:

- `leading_chart`: Canonical chronological insertion before an old source position
- `leading_insertion`: Canonical leading insertion retains actual minima and exact weight
- `leading_raw_inverse`: Exact inverse chart for a literal closed leading interval
- `leading_erasure`: Actual ordered exterior minima and their original reconstruction
-/

/-! ## `leading_chart` -/

section

/-! # Canonical chronological insertion before an old source position

The old source root stays at zero. Insertion before old position zero is
placed at the final gap; all other insertions retain the literal old
prefix and shift the old suffix by the inserted length. The charts
retain every original factor color and raw mate.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gramFinCycle_symm_val {q : ℕ} (r j : Fin q) :
    ((finCycle r).symm j).val = if j.val < r.val then q-r.val+j.val else j.val-r.val := by
  let y : Fin q := ⟨if j.val < r.val then q-r.val+j.val else j.val-r.val,by
    have hr := r.isLt
    have hj := j.isLt
    split_ifs <;> omega⟩
  have he : finCycle r y = j := by
    apply Fin.ext
    rw [gramFinCycle_val]
    dsimp only [y]
    have hr := r.isLt
    have hj := j.isLt
    split_ifs <;> omega
  have hs : (finCycle r).symm j = y := by rw [←he,Equiv.symm_apply_apply]
  exact congrArg Fin.val hs

 def gramOrderedLeadingStart {k n : ℕ} (_hk : 0 < k) (_hn : n ≤ k)
    (hn0 : 0 < n) (_hq : 0 < k-n) (i : Fin (k-n)) : Fin k :=
  ⟨if i.val = 0 then k-n else i.val,by
    have hi := i.isLt
    split_ifs <;> omega⟩

section
variable {k n : ℕ} (hk : 0 < k) (hn : n ≤ k) (hn0 : 0 < n) (hq : 0 < k-n)
variable (i : Fin (k-n))

 def gramOrderedLeadingRetainedEdge : Fin (k-n) ↪ Fin k :=
  (finCycle i).symm.toEmbedding.trans
    (gramLocalCyclicEdge hk
      (gramChronologicalEdgeAt hk (gramOrderedLeadingStart hk hn hn0 hq i) n) (Nat.sub_le k n))

 theorem gramOrderedLeadingRetainedEdge_val (j : Fin (k-n)) :
    (gramOrderedLeadingRetainedEdge hk hn hn0 hq i j).val =
      if i.val = 0 then j.val else if j.val < i.val then j.val else j.val+n := by
  change ((((gramOrderedLeadingStart hk hn hn0 hq i).val+n)%k)+((finCycle i).symm j).val)%k = _
  rw [Nat.mod_add_mod,gramFinCycle_symm_val]
  simp only [gramOrderedLeadingStart]
  have hi := i.isLt
  have hj := j.isLt
  by_cases hz : i.val = 0
  · have hji : ¬j.val < i.val := by omega
    simp only [ite_eq_left hz,ite_eq_right hji]
    have hs : (k-n)+n+(j.val-i.val) = k+j.val := by omega
    simp only [hs,Nat.add_mod,Nat.mod_self,Nat.zero_add,
      Nat.mod_eq_of_lt (show j.val < k by omega)]
  · simp only [ite_eq_right hz]
    by_cases hji : j.val < i.val
    · simp only [ite_eq_left hji]
      have hs : i.val+n+(k-n-i.val+j.val) = k+j.val := by omega
      simp only [hs,Nat.add_mod,Nat.mod_self,Nat.zero_add,
      Nat.mod_eq_of_lt (show j.val < k by omega)]
    · simp only [ite_eq_right hji]
      have hs : i.val+n+(j.val-i.val) = j.val+n := by omega
      rw [hs,Nat.mod_eq_of_lt (show j.val+n < k by omega)]

 theorem gramOrderedLeadingRetainedEdge_strictMono :
    StrictMono (gramOrderedLeadingRetainedEdge hk hn hn0 hq i) := by
  intro x y hxy
  change (gramOrderedLeadingRetainedEdge hk hn hn0 hq i x).val <
    (gramOrderedLeadingRetainedEdge hk hn hn0 hq i y).val
  rw [gramOrderedLeadingRetainedEdge_val,gramOrderedLeadingRetainedEdge_val]
  have hv : x.val < y.val := hxy
  split_ifs <;> omega

 theorem gramOrderedLeadingRetainedEdge_prefix (j : Fin (k-n)) (hj : j.val < i.val) :
    (gramOrderedLeadingRetainedEdge hk hn hn0 hq i j).val = j.val := by
  rw [gramOrderedLeadingRetainedEdge_val]
  split_ifs <;> omega

 theorem gramOrderedLeadingRetainedEdge_root (j : Fin (k-n)) (hj : j.val = 0) :
    (gramOrderedLeadingRetainedEdge hk hn hn0 hq i j).val = 0 := by
  rw [gramOrderedLeadingRetainedEdge_val]
  split_ifs <;> omega

 def gramOrderedLeadingRetainedSlot (x : GramWickSlot (k-n)) : GramWickSlot k :=
  gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk
    (gramOrderedLeadingStart hk hn hn0 hq i) n) (Nat.sub_le k n)
      ((gramSlotReindex (finCycle i)).symm x)

 noncomputable def gramOrderedLeadingInsertRaw (P : GramRawPairing n)
    (Q : GramRawPairing (k-n)) : GramRawPairing k :=
  gramClosedIntervalGlue hk (gramOrderedLeadingStart hk hn hn0 hq i) hn P
    (gramRawPairingReindex Q (finCycle i))

 theorem gramOrderedLeadingInsertRaw_old_mate (P : GramRawPairing n)
    (Q : GramRawPairing (k-n)) (x : GramWickSlot (k-n)) :
    (gramOrderedLeadingInsertRaw hk hn hn0 hq i P Q).val
        (gramOrderedLeadingRetainedSlot hk hn hn0 hq i x) =
      gramOrderedLeadingRetainedSlot hk hn hn0 hq i (Q.val x) := by
  change gramClosedIntervalGluedPerm hk (gramOrderedLeadingStart hk hn hn0 hq i) hn P
      (gramRawPairingReindex Q (finCycle i))
      (gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk
        (gramOrderedLeadingStart hk hn hn0 hq i) n) (Nat.sub_le k n)
          ((gramSlotReindex (finCycle i)).symm x)) = _
  rw [gramClosedIntervalGluedPerm_exterior,gramRawPairingReindex_apply,Equiv.apply_symm_apply]
  rfl

 theorem gramOrderedLeadingInsertRaw_restrict_local (P : GramRawPairing n)
    (Q : GramRawPairing (k-n)) :
    gramLocalClosedRawPairing hk (gramOrderedLeadingStart hk hn hn0 hq i) hn
      (gramOrderedLeadingInsertRaw hk hn hn0 hq i P Q)
      (gramClosedIntervalGlue_mateClosed hk (gramOrderedLeadingStart hk hn hn0 hq i) hn P
        (gramRawPairingReindex Q (finCycle i))) = P :=
  gramClosedIntervalGlue_restrict_local hk (gramOrderedLeadingStart hk hn hn0 hq i) hn P
    (gramRawPairingReindex Q (finCycle i))

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `leading_insertion` -/

section

/-! # Canonical leading insertion retains actual minima and exact weight

The original old root and all old mate labels use the ordered retained
chart. Both raw inputs are recovered injectively. The attached local
word is a genuine generated zero-deficit word, and the exterior remains
its own generated minimum. No old-core or sample-kernel assumption is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k n : ℕ} (hk : 0 < k) (hn : n ≤ k) (hn0 : 0 < n) (hq : 0 < k-n)
variable (i : Fin (k-n))

 theorem gramOrderedLeadingInsertRaw_injective :
    Function.Injective (fun Z : GramRawPairing n × GramRawPairing (k-n) =>
      gramOrderedLeadingInsertRaw hk hn hn0 hq i Z.1 Z.2) := by
  intro Z U h
  apply Prod.ext
  · apply Wick.Pairing.ext
    intro x
    apply gramLocalCyclicSlot_injective hk (gramOrderedLeadingStart hk hn hn0 hq i) hn
    have he := congrArg (fun R : GramRawPairing k => R.val
      (gramLocalCyclicSlot hk (gramOrderedLeadingStart hk hn hn0 hq i) hn x)) h
    change gramClosedIntervalGluedPerm hk _ hn _ _ _ =
      gramClosedIntervalGluedPerm hk _ hn _ _ _ at he
    simpa only [gramClosedIntervalGluedPerm_local] using he
  · apply Wick.Pairing.ext
    intro x
    have he := congrArg (fun R : GramRawPairing k => R.val
      (gramOrderedLeadingRetainedSlot hk hn hn0 hq i x)) h
    rw [gramOrderedLeadingInsertRaw_old_mate,gramOrderedLeadingInsertRaw_old_mate] at he
    apply gramLocalCyclicSlot_injective hk
      (gramChronologicalEdgeAt hk (gramOrderedLeadingStart hk hn hn0 hq i) n)
      (Nat.sub_le k n) at he
    exact (gramSlotReindex (finCycle i)).symm.injective he

 noncomputable def gramOrderedLeadingInsert (P : GramZeroDefectSlice n)
    (Q : GramMinimalConfiguration (k-n)) : GramMinimalConfiguration k :=
  let R := gramMinimalConfigurationReindex Q (finCycle i) (finCycle_nextIndex i)
  gramClosedIntervalGluedMinimalConfiguration hk (gramOrderedLeadingStart hk hn hn0 hq i) hn
    P.val.1 R.1 P.val.2.val R.2.val

 @[simp] theorem gramOrderedLeadingInsert_raw (P : GramZeroDefectSlice n)
    (Q : GramMinimalConfiguration (k-n)) :
    gramMinimalConfigurationRaw (gramOrderedLeadingInsert hk hn hn0 hq i P Q) =
      gramOrderedLeadingInsertRaw hk hn hn0 hq i (gramMinimalConfigurationRaw P.val)
        (gramMinimalConfigurationRaw Q) := rfl

 theorem gramOrderedLeadingInsert_deficit (P : GramZeroDefectSlice n)
    (Q : GramMinimalConfiguration (k-n)) :
    gramDimensionDeficit (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1 =
      gramDimensionDeficit Q.1 := by
  let R := gramMinimalConfigurationReindex Q (finCycle i) (finCycle_nextIndex i)
  change gramDimensionDeficit (gramClosedIntervalGluedPattern hk
    (gramOrderedLeadingStart hk hn hn0 hq i) hn P.val.1 R.1 P.val.2.val R.2.val) = _
  rw [gramClosedIntervalGluedPattern_deficit_of_minimal_exterior hk
    (gramOrderedLeadingStart hk hn hn0 hq i) hn hn0 hq P.val.1 R.1
      P.val.2.val R.2.val P.property R.2.property]
  exact gramDimensionDeficit_cyclicReindex Q.1 (finCycle i)

 theorem gramOrderedLeadingInsert_weight (P : GramZeroDefectSlice n)
    (Q : GramMinimalConfiguration (k-n)) (d m : ℕ) :
    gramMinimalColorWeight (gramOrderedLeadingInsert hk hn hn0 hq i P Q) d m =
      gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw P.val) hn0 d m *
        gramMinimalColorWeight Q d m := by
  have he := gramClosedIntervalGeneratedColorWeight_of_zero_deficit (d:=d) (m:=m) hk
    (gramOrderedLeadingStart hk hn hn0 hq i) hn hn0 hq P.val.1 P.val.2.val P.property
      (gramRawPairingReindex (gramMinimalConfigurationRaw Q) (finCycle i))
  have hr := gramMinimalColorWeight_reindex Q (finCycle i) (finCycle_nextIndex i) d m
  rw [gramMinimalColorWeight_eq_generated] at hr
  rw [gramMinimalColorWeight_eq_generated,gramOrderedLeadingInsert_raw]
  calc
    _ = gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw P.val) hn0 d m *
        gramGeneratedColorWeight (gramRawPairingReindex (gramMinimalConfigurationRaw Q) (finCycle i)) d m := he
    _ = _ := congrArg (fun z : ℝ =>
      gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw P.val) hn0 d m*z) hr

 theorem gramOrderedLeadingInsert_injective :
    Function.Injective (fun Z : GramZeroDefectSlice n × GramMinimalConfiguration (k-n) =>
      gramOrderedLeadingInsert hk hn hn0 hq i Z.1 Z.2) := by
  intro Z U h
  have he := congrArg gramMinimalConfigurationRaw h
  simp only [gramOrderedLeadingInsert_raw] at he
  have hp : (gramMinimalConfigurationRaw Z.1.val,gramMinimalConfigurationRaw Z.2) =
      (gramMinimalConfigurationRaw U.1.val,gramMinimalConfigurationRaw U.2) := by
    apply gramOrderedLeadingInsertRaw_injective hk hn hn0 hq i
    exact he
  apply Prod.ext
  · apply Subtype.ext
    exact gramMinimalConfigurationRaw_injective (congrArg Prod.fst hp)
  · exact gramMinimalConfigurationRaw_injective (congrArg Prod.snd hp)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `leading_raw_inverse` -/

section

/-! # Exact inverse chart for a literal closed leading interval

The exterior restriction is cyclically pulled back to the ordered old
root, so erasure preserves root zero and the literal prefix. The two
inverse identities concern every original colored raw mate and do not
assume a graph/kernel or a counting conclusion.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {k n : ℕ} (hk : 0< k) (hn : n≤ k) (hn0 : 0< n) (hq : 0< k-n)
variable (i : Fin (k-n))
local notation "a" => gramOrderedLeadingStart hk hn hn0 hq i

 noncomputable def gramOrderedLeadingEraseRaw (R : GramRawPairing k)
    (hc : GramLocalIntervalMateClosed hk a hn R) :
    GramRawPairing n × GramRawPairing (k-n) :=
  (gramLocalClosedRawPairing hk a hn R hc,
    gramRawPairingReindex
      (gramLocalClosedRawPairing hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
        R (gramLocalIntervalMateClosed_complement hk a hn R hc)) (finCycle i).symm)

 theorem gramOrderedLeadingEraseRaw_rebuild (R : GramRawPairing k)
    (hc : GramLocalIntervalMateClosed hk a hn R) :
    gramOrderedLeadingInsertRaw hk hn hn0 hq i
      (gramOrderedLeadingEraseRaw hk hn hn0 hq i R hc).1
      (gramOrderedLeadingEraseRaw hk hn hn0 hq i R hc).2 = R := by
  unfold gramOrderedLeadingInsertRaw gramOrderedLeadingEraseRaw
  rw [show gramRawPairingReindex
      (gramRawPairingReindex
        (gramLocalClosedRawPairing hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
          R (gramLocalIntervalMateClosed_complement hk a hn R hc)) (finCycle i).symm)
      (finCycle i) =
      gramLocalClosedRawPairing hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
        R (gramLocalIntervalMateClosed_complement hk a hn R hc) from
      gramRawPairingReindex_symm _ (finCycle i).symm]
  exact gramClosedIntervalGlue_restrictions_eq hk a hn R hc

 theorem gramOrderedLeadingEraseRaw_insert (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    gramOrderedLeadingEraseRaw hk hn hn0 hq i
      (gramOrderedLeadingInsertRaw hk hn hn0 hq i P Q)
      (gramClosedIntervalGlue_mateClosed hk a hn P (gramRawPairingReindex Q (finCycle i))) =
      (P,Q) := by
  apply Prod.ext
  · exact gramOrderedLeadingInsertRaw_restrict_local hk hn hn0 hq i P Q
  · change gramRawPairingReindex
      (gramLocalClosedRawPairing hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
        (gramClosedIntervalGlue hk a hn P (gramRawPairingReindex Q (finCycle i))) _) (finCycle i).symm=Q
    rw [gramClosedIntervalGlue_restrict_exterior,gramRawPairingReindex_symm]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `leading_erasure` -/

section

/-! # Actual ordered exterior minima and their original reconstruction

Every exterior is the actual generated minimum of the same original
matching. The literal ordered chart preserves the root and sample relation;
reinserting the actual leading restriction recovers the entire original
configuration, numeric deficit and finite weight.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramOrderedLeadingErase {k n : ℕ} (hk : 0< k) (hn : n≤ k) (hn0 : 0< n) (hq : 0< k-n)
    (i : Fin (k-n)) (A : GramMinimalConfiguration k)
    (hclose : A.1.sample.r
      (gramChronologicalEdgeAt hk (gramOrderedLeadingStart hk hn hn0 hq i) n)
      (gramOrderedLeadingStart hk hn hn0 hq i))
    (hc : GramLocalIntervalMateClosed hk (gramOrderedLeadingStart hk hn hn0 hq i) hn
      (gramMinimalConfigurationRaw A)) :
    GramMinimalConfiguration (k-n) :=
  let E : GramMinimalConfiguration (k-n) :=
    ⟨gramLocalClosedPattern A.1 hk (gramChronologicalEdgeAt hk (gramOrderedLeadingStart hk hn hn0 hq i) n) (Nat.sub_le k n),
      gramLocalExteriorPairing (k:=k) (n:=n) A.1 A.2.val hk (gramOrderedLeadingStart hk hn hn0 hq i) hn hclose hc,
      gramLocalExteriorPairing_minimal (k:=k) (n:=n) A.1 A.2.val A.2.property
        hk (gramOrderedLeadingStart hk hn hn0 hq i) hn hn0 hq hclose hc⟩
  gramMinimalConfigurationReindex E (finCycle i).symm
    (gramReindex_symm_next _ (finCycle_nextIndex i))

@[simp] theorem gramOrderedLeadingErase_raw {k n : ℕ} (hk : 0< k) (hn : n≤ k) (hn0 : 0< n) (hq : 0< k-n)
    (i : Fin (k-n)) (A : GramMinimalConfiguration k)
    (hclose : A.1.sample.r
      (gramChronologicalEdgeAt hk (gramOrderedLeadingStart hk hn hn0 hq i) n)
      (gramOrderedLeadingStart hk hn hn0 hq i))
    (hc : GramLocalIntervalMateClosed hk (gramOrderedLeadingStart hk hn hn0 hq i) hn
      (gramMinimalConfigurationRaw A)) :
    gramMinimalConfigurationRaw (gramOrderedLeadingErase hk hn hn0 hq i A hclose hc) =
      (gramOrderedLeadingEraseRaw (k:=k) (n:=n) hk hn hn0 hq i (gramMinimalConfigurationRaw A) hc).2 := rfl

theorem gramOrderedLeadingErase_sample_iff {k n : ℕ} (hk : 0< k) (hn : n≤ k) (hn0 : 0< n) (hq : 0< k-n)
    (i : Fin (k-n)) (A : GramMinimalConfiguration k)
    (hclose : A.1.sample.r
      (gramChronologicalEdgeAt hk (gramOrderedLeadingStart hk hn hn0 hq i) n)
      (gramOrderedLeadingStart hk hn hn0 hq i))
    (hc : GramLocalIntervalMateClosed hk (gramOrderedLeadingStart hk hn hn0 hq i) hn
      (gramMinimalConfigurationRaw A)) (x y : Fin (k-n)) :
    (gramOrderedLeadingErase hk hn hn0 hq i A hclose hc).1.sample.r x y ↔
      A.1.sample.r (gramOrderedLeadingRetainedEdge hk hn hn0 hq i x)
        (gramOrderedLeadingRetainedEdge hk hn hn0 hq i y) := Iff.rfl

theorem gramOrderedLeadingErase_rebuild {k n : ℕ} (hk : 0< k) (hn : n≤ k) (hn0 : 0< n) (hq : 0< k-n)
    (i : Fin (k-n)) (A : GramMinimalConfiguration k)
    (hclose : A.1.sample.r
      (gramChronologicalEdgeAt hk (gramOrderedLeadingStart hk hn hn0 hq i) n)
      (gramOrderedLeadingStart hk hn hn0 hq i))
    (hc : GramLocalIntervalMateClosed hk (gramOrderedLeadingStart hk hn hn0 hq i) hn
      (gramMinimalConfigurationRaw A))
    (P : GramZeroDefectSlice n)
    (hP : gramMinimalConfigurationRaw P.val =
      (gramOrderedLeadingEraseRaw (k:=k) (n:=n) hk hn hn0 hq i (gramMinimalConfigurationRaw A) hc).1) :
    gramOrderedLeadingInsert hk hn hn0 hq i P
      (gramOrderedLeadingErase hk hn hn0 hq i A hclose hc) = A := by
  apply gramMinimalConfigurationRaw_injective
  rw [gramOrderedLeadingInsert_raw,
    gramOrderedLeadingErase_raw hk hn hn0 hq i A hclose hc,hP]
  exact gramOrderedLeadingEraseRaw_rebuild hk hn hn0 hq i (gramMinimalConfigurationRaw A) hc

theorem gramOrderedLeadingErase_deficit {k n : ℕ} (hk : 0< k) (hn : n≤ k) (hn0 : 0< n) (hq : 0< k-n)
    (i : Fin (k-n)) (A : GramMinimalConfiguration k)
    (hclose : A.1.sample.r
      (gramChronologicalEdgeAt hk (gramOrderedLeadingStart hk hn hn0 hq i) n)
      (gramOrderedLeadingStart hk hn hn0 hq i))
    (hc : GramLocalIntervalMateClosed hk (gramOrderedLeadingStart hk hn hn0 hq i) hn
      (gramMinimalConfigurationRaw A))
    (P : GramZeroDefectSlice n)
    (hP : gramMinimalConfigurationRaw P.val =
      (gramOrderedLeadingEraseRaw (k:=k) (n:=n) hk hn hn0 hq i (gramMinimalConfigurationRaw A) hc).1) :
    gramDimensionDeficit A.1 =
      gramDimensionDeficit (gramOrderedLeadingErase hk hn hn0 hq i A hclose hc).1 := by
  have he := congrArg (fun B : GramMinimalConfiguration k => gramDimensionDeficit B.1)
    (gramOrderedLeadingErase_rebuild hk hn hn0 hq i A hclose hc P hP)
  exact he.symm.trans (gramOrderedLeadingInsert_deficit hk hn hn0 hq i P _)

theorem gramOrderedLeadingErase_weight {k n : ℕ} (hk : 0< k) (hn : n≤ k) (hn0 : 0< n) (hq : 0< k-n)
    (i : Fin (k-n)) (A : GramMinimalConfiguration k)
    (hclose : A.1.sample.r
      (gramChronologicalEdgeAt hk (gramOrderedLeadingStart hk hn hn0 hq i) n)
      (gramOrderedLeadingStart hk hn hn0 hq i))
    (hc : GramLocalIntervalMateClosed hk (gramOrderedLeadingStart hk hn hn0 hq i) hn
      (gramMinimalConfigurationRaw A))
    (P : GramZeroDefectSlice n)
    (hP : gramMinimalConfigurationRaw P.val =
      (gramOrderedLeadingEraseRaw (k:=k) (n:=n) hk hn hn0 hq i (gramMinimalConfigurationRaw A) hc).1) (d m : ℕ) :
    gramMinimalColorWeight A d m =
      gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw P.val) hn0 d m *
        gramMinimalColorWeight (gramOrderedLeadingErase hk hn hn0 hq i A hclose hc) d m := by
  have he := congrArg (fun B : GramMinimalConfiguration k => gramMinimalColorWeight B d m)
    (gramOrderedLeadingErase_rebuild hk hn hn0 hq i A hclose hc P hP)
  exact he.symm.trans (gramOrderedLeadingInsert_weight hk hn hn0 hq i P _ d m)

end EllipsoidFitting.Graph.CompressedLiftGram

end
