import graph.offdiag.gram.ordered.decoration_pure
import graph.offdiag.gram.ordered.fresh
import graph.offdiag.gram.fresh.dirty_tagged_segments

/-!
# Dirty singleton family

This module collects the following parts, each in its own section:

- `source_values`: Literal source positions in the genuine ordered decoder
- `covered_transport`: Ordered fresh insertion at an actual covered original incidence
- `dirty_singleton_reflection`: Genuine dirty and nonloop tests in the ordered singleton chart
- `dirty_mark_transport`: Actual ordered dirty subdivision charts and enriched marks
- `dirty_singleton_family`: Independent actual dirty nonloop singleton records
-/

/-! ## `source_values` -/

section

/-! # Literal source positions in the genuine ordered decoder

The finite sets below are the actual original source ports, with only
Fin proofs erased. The formulas retain every original position and show
that a whole decoded gap contributes no interior core source.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 noncomputable def gramIntrinsicCoreSourceValues {k : ℕ} (p : GramWickPattern k) : Finset ℕ :=
  (gramIntrinsicCoreSourcePorts p).image Fin.val

 def gramSourceBeforeShift (i n x : ℕ) : ℕ :=
  if i=0 then x else if x< i then x else x+n

 def gramSourceAfterShift (i n x : ℕ) : ℕ := if x≤ i then x else x+n

 theorem gramMinimalConfigurationLengthEquiv_sourceValues {k l : ℕ} (h : k=l)
    (Q : GramMinimalConfiguration k) :
    gramIntrinsicCoreSourceValues (gramMinimalConfigurationLengthEquiv h Q).1 =
      gramIntrinsicCoreSourceValues Q.1 := by
  subst l;rfl

 theorem gramOrderedLeadingInsert_sourceValues {k n : ℕ} (hk : 0< k) (hn : n≤ k)
    (hn0 : 0< n) (hq : 0< k-n) (i : Fin (k-n)) (P : GramZeroDefectSlice n)
    (Q : GramMinimalConfiguration (k-n)) :
    gramIntrinsicCoreSourceValues (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceBeforeShift i.val n) := by
  unfold gramIntrinsicCoreSourceValues
  rw [gramOrderedLeadingInsert_source_image,Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro j _
  exact gramOrderedLeadingRetainedEdge_val hk hn hn0 hq i j

 theorem gramOrderedLeadingExtend_sourceValues {q n : ℕ} (hq : 0< q) (hn : 0< n)
    (i : Fin q) (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration q) :
    gramIntrinsicCoreSourceValues (gramOrderedLeadingExtend hq hn i P Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceBeforeShift i.val n) := by
  unfold gramOrderedLeadingExtend
  rw [gramOrderedLeadingInsert_sourceValues,gramMinimalConfigurationLengthEquiv_sourceValues]
  rfl

 theorem gramOrderedTreeInsert_sourceValues {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (P : GramRootedLeadingWord n) (Q : GramMinimalConfiguration q) :
    gramIntrinsicCoreSourceValues (gramOrderedTreeInsert hq i n P Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceBeforeShift i.val n) := by
  cases n with
  | zero =>
    have hf : gramSourceBeforeShift i.val 0=id := by
      funext x;dsimp [gramSourceBeforeShift];split_ifs <;> omega
    rw [gramOrderedTreeInsert,hf,Finset.image_id]
  | succ n => exact gramOrderedLeadingExtend_sourceValues hq (by omega) i P Q

 theorem gramOrderedTreeInsert_next_sourceValues {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (P : GramRootedLeadingWord n) (Q : GramMinimalConfiguration q) :
    gramIntrinsicCoreSourceValues (gramOrderedTreeInsert hq (nextIndex i) n P Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val n) := by
  rw [gramOrderedTreeInsert_sourceValues]
  apply Finset.image_congr
  intro x hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
  have hi:=i.isLt
  have hj:=j.isLt
  have hnext : (nextIndex i).val=if i.val+1< q then i.val+1 else 0 := by
    change (i.val+1)%q=if i.val+1< q then i.val+1 else 0
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have he : i.val+1=q := by omega
      rw [he,Nat.mod_self]
  change gramSourceBeforeShift (nextIndex i).val n j.val = _
  rw [hnext]
  by_cases h : i.val+1< q
  · rw [ite_eq_left h]
    dsimp [gramSourceBeforeShift,gramSourceAfterShift]
    split_ifs <;> omega
  · rw [ite_eq_right h]
    simp [gramSourceBeforeShift,gramSourceAfterShift,show j.val≤ i.val by omega]

 theorem gramOrderedFreshInsert_sourceValues {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1))
    (hA : gramIntrinsicCoreAttachments Q.1=∅) :
    gramIntrinsicCoreSourceValues (gramOrderedFreshInsert i π Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val 1) := by
  unfold gramIntrinsicCoreSourceValues
  rw [gramOrderedFreshInsert_source_image i π Q hA,Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro j _
  exact gramOrderedFreshRetainedEdge_val i j

 theorem gramOrderedFreshExtend_sourceValues {q : ℕ} (hq : 0< q) (i : Fin q)
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration q)
    (hA : gramIntrinsicCoreAttachments Q.1=∅) :
    gramIntrinsicCoreSourceValues (gramOrderedFreshExtend hq i π Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val 1) := by
  cases q with
  | zero => omega
  | succ q => exact gramOrderedFreshInsert_sourceValues i π Q hA

 theorem gramOrderedUnitInsert_sourceValues {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (C : GramCompleteOffcoreUnit n) (Q : GramMinimalConfiguration q)
    (hA : gramIntrinsicCoreAttachments Q.1=∅) :
    gramIntrinsicCoreSourceValues (gramOrderedUnitInsert hq i n C Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val n) := by
  cases n with
  | zero => exact Empty.elim C
  | succ n =>
    rw [gramOrderedUnitInsert,gramMinimalConfigurationLengthEquiv_sourceValues,
      gramOrderedTreeInsert_sourceValues,gramOrderedFreshExtend_sourceValues hq i C.1 Q hA,
      Finset.image_image]
    apply Finset.image_congr
    intro x _
    change gramSourceBeforeShift (i.val+1) n (gramSourceAfterShift i.val 1 x) = _
    dsimp [gramSourceBeforeShift,gramSourceAfterShift]
    split_ifs <;> omega

 theorem gramOrderedUnitListInsert_sourceValues (n : ℕ) {q : ℕ} (hq : 0< q)
    (i : Fin q) (C : GramOrderedOffcoreUnitList n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    gramIntrinsicCoreSourceValues (gramOrderedUnitListInsert n hq i C Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val n) := by
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero =>
      have hf : gramSourceAfterShift i.val 0=id := by
        funext x;dsimp [gramSourceAfterShift];split_ifs <;> omega
      rw [gramOrderedUnitListInsert,hf,Finset.image_id]
    | succ n =>
      rw [gramOrderedUnitListInsert,gramMinimalConfigurationLengthEquiv_sourceValues,
        gramOrderedUnitInsert_sourceValues _ _ _ _ _
          (gramOrderedUnitListInsert_pure_root _ _ _ _ Q ell hQ).1.1,
        ih (n-(gramOrderedUnitListSuccEquiv n C).1.val) (by omega),Finset.image_image]
      apply Finset.image_congr
      intro x _
      change gramSourceAfterShift i.val ((gramOrderedUnitListSuccEquiv n C).1.val+1)
        (gramSourceAfterShift i.val (n-(gramOrderedUnitListSuccEquiv n C).1.val) x) = _
      have hc:=(gramOrderedUnitListSuccEquiv n C).1.isLt
      dsimp [gramSourceAfterShift]
      split_ifs <;> omega

 theorem gramOrderedGapInsert_sourceValues {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    gramIntrinsicCoreSourceValues (gramOrderedGapInsert hq i n C Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val n) := by
  unfold gramOrderedGapInsert
  rw [gramMinimalConfigurationLengthEquiv_sourceValues,
    gramOrderedUnitListInsert_sourceValues _ _ _ _ _ ell
      (gramOrderedTreeInsert_pure_root hq (nextIndex i) _ _ Q ell hQ),
    gramOrderedTreeInsert_next_sourceValues,Finset.image_image]
  apply Finset.image_congr
  intro x _
  change gramSourceAfterShift i.val C.1.val (gramSourceAfterShift i.val (n-C.1.val) x) = _
  have hc:=C.1.isLt
  dsimp [gramSourceAfterShift]
  split_ifs <;> omega

 theorem gramSourceAfterShift_avoids_interior (i n : ℕ) (S : Finset ℕ)
    (x : ℕ) (hleft : i< x) (hright : x≤ i+n) :
    x∉S.image (gramSourceAfterShift i n) := by
  intro hx
  obtain ⟨y,_,he⟩ := Finset.mem_image.mp hx
  dsimp [gramSourceAfterShift] at he
  split_ifs at he <;> omega

 theorem gramOrderedGapInsert_no_interior_source {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) (j : Fin (q+n))
    (hleft : i.val< j.val) (hright : j.val≤ i.val+n) :
    j∉gramIntrinsicCoreSourcePorts (gramOrderedGapInsert hq i n C Q).1 := by
  intro hj
  have hv : j.val∈gramIntrinsicCoreSourceValues (gramOrderedGapInsert hq i n C Q).1 :=
    Finset.mem_image.mpr ⟨j,hj,rfl⟩
  rw [gramOrderedGapInsert_sourceValues hq i n C Q ell hQ] at hv
  exact gramSourceAfterShift_avoids_interior i.val n _ j.val hleft hright hv

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `covered_transport` -/

section

/-! # Ordered fresh insertion at an actual covered original incidence

An actual clean block at the selected original edge suffices. The rest
of the generated word may have arbitrary nonempty enriched attachments.
Source positions and the cardinality of its actual attachment family
are transported through the two literal chronological charts.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gramOrderedFreshOldStart_last {n : ℕ} (i : Fin (n+1)) :
    finCycle (gramOrderedFreshOldStart i) (Fin.last n)=i := by
  apply Fin.ext
  change (n+(if i.val=n then 0 else i.val+1))%(n+1)=i.val
  have hi:=i.isLt
  by_cases hz : i.val=n
  · simp only [ite_eq_left hz,Nat.add_zero,Nat.mod_eq_of_lt (show n< n+1 by omega)]
    exact hz.symm
  · rw [ite_eq_right hz,show n+(i.val+1)=(n+1)+i.val by omega]
    simp only [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_eq_of_lt hi]

section
variable {n : ℕ} (i : Fin (n+1)) (π : Equiv.Perm (Fin 2))
variable (Q : GramMinimalConfiguration (n+1)) (hcovered : i∈gramIntrinsicCoveredEdges Q.1)
include hcovered
local notation "e" => finCycle (gramOrderedFreshOldStart i)
local notation "f" => finCycle (gramOrderedFreshParentStart i)
local notation "R" => gramMinimalConfigurationReindex Q e (finCycle_nextIndex (gramOrderedFreshOldStart i))
local notation "F" => gramFreshSingletonConfiguration n (π,R)

 theorem exists_gramOrderedFreshRotatedCleanBlock_of_covered :
    ∃ B : GramIntrinsicCleanBlocks (gramMinimalPattern (R).2.val),
      Fin.last n∈gramIntrinsicCleanBlockEdges (gramMinimalPattern (R).2.val) B := by
  have hmem : Fin.last n∈gramIntrinsicCoveredEdges (R).1:=by
    change Fin.last n∈gramIntrinsicCoveredEdges (Q.1.cyclicReindex e)
    apply (gramIntrinsicCoveredEdges_cyclic_mem Q.1 e (finCycle_nextIndex (gramOrderedFreshOldStart i)) _).mpr
    rw [gramOrderedFreshOldStart_last]
    exact hcovered
  rw [←(R).2.property] at hmem
  obtain ⟨B,_,hB⟩:=Finset.mem_biUnion.mp hmem
  exact ⟨B,hB⟩

 theorem gramOrderedFreshInsert_source_image_of_covered :
    gramIntrinsicCoreSourcePorts (gramOrderedFreshInsert i π Q).1=
      (gramIntrinsicCoreSourcePorts Q.1).image (gramOrderedFreshRetainedEdge i) := by
  obtain ⟨B,hB⟩:=exists_gramOrderedFreshRotatedCleanBlock_of_covered i Q hcovered
  have hF:=gramFreshCleanCoreSourcePorts_eq_image (R).1 (R).2.val π B hB
  rw [(R).2.property] at hF
  change gramIntrinsicCoreSourcePorts (F).val.1=
    (gramIntrinsicCoreSourcePorts (R).1).image Fin.castSucc at hF
  change gramIntrinsicCoreSourcePorts ((F).val.1.cyclicReindex (f).symm)=_
  rw [gramIntrinsicCoreSourcePorts_cyclic_eq_inverse_image (F).val.1 (F).val.2.val (f).symm
    (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshParentStart i))),hF]
  change ((gramIntrinsicCoreSourcePorts (Q.1.cyclicReindex e)).image Fin.castSucc).image f=_
  rw [gramIntrinsicCoreSourcePorts_cyclic_eq_inverse_image Q.1 Q.2.val e
    (finCycle_nextIndex (gramOrderedFreshOldStart i)),Finset.image_image,Finset.image_image]
  rfl

 theorem gramOrderedFreshInsert_sourceValues_of_covered :
    gramIntrinsicCoreSourceValues (gramOrderedFreshInsert i π Q).1=
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val 1) := by
  unfold gramIntrinsicCoreSourceValues
  rw [gramOrderedFreshInsert_source_image_of_covered i π Q hcovered,
    Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro j _
  exact gramOrderedFreshRetainedEdge_val i j

 theorem gramOrderedFreshInsert_attachment_card_of_covered :
    (gramIntrinsicCoreAttachments (gramOrderedFreshInsert i π Q).1).card=
      (gramIntrinsicCoreAttachments Q.1).card := by
  obtain ⟨B,hB⟩:=exists_gramOrderedFreshRotatedCleanBlock_of_covered i Q hcovered
  have hR:=Nat.card_congr (gramIntrinsicCoreAttachmentCyclicEquiv Q.1 e
    (finCycle_nextIndex (gramOrderedFreshOldStart i)))
  have hF:=Nat.card_congr (gramFreshCleanCoreAttachmentEquiv (R).1 (R).2.val π B hB)
  rw [(R).2.property] at hF
  have hp:=Nat.card_congr (gramIntrinsicCoreAttachmentCyclicEquiv (F).val.1 (f).symm
    (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshParentStart i))))
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe] at hR hF hp
  change (gramIntrinsicCoreAttachments (R).1).card=
    (gramIntrinsicCoreAttachments (F).val.1).card at hF
  exact hp.trans (hF.symm.trans hR)

omit hcovered in
 theorem gramOrderedFreshInsert_covered_retained (j : Fin (n+1)) :
    gramOrderedFreshRetainedEdge i j∈gramIntrinsicCoveredEdges (gramOrderedFreshInsert i π Q).1 ↔
      j∈gramIntrinsicCoveredEdges Q.1 := by
  change gramOrderedFreshRetainedEdge i j∈gramIntrinsicCoveredEdges ((F).val.1.cyclicReindex (f).symm) ↔ _
  rw [gramIntrinsicCoveredEdges_cyclic_mem (F).val.1 (f).symm
    (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshParentStart i)))]
  unfold gramOrderedFreshRetainedEdge
  rw [Equiv.symm_apply_apply]
  change ((e).symm j).castSucc∈gramIntrinsicCoveredEdges (gramFreshInsertedPattern (R).1 (R).2.val π) ↔ _
  rw [gramFreshCoveredEdge_old_iff,(R).2.property]
  change (e).symm j∈gramIntrinsicCoveredEdges (Q.1.cyclicReindex e) ↔ _
  rw [gramIntrinsicCoveredEdges_cyclic_mem Q.1 e
    (finCycle_nextIndex (gramOrderedFreshOldStart i)),Equiv.apply_symm_apply]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_singleton_reflection` -/

section

/-! # Genuine dirty and nonloop tests in the ordered singleton chart

All tests are on actual generated sample and coordinate kernels. The old
selected edge is dirty precisely when the actual new outgoing edge is
dirty. The two retained exterior sample endpoints reflect the old nonloop
condition, including the last-slot wrap. No old-clean or desired kernel
premise is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramOrderedFreshRetainedEdge_selected {n : ℕ} (i : Fin (n+1)) :
    gramOrderedFreshRetainedEdge i i=i.castSucc :=
  Fin.ext (gramOrderedFreshRetainedEdge_prefix i i le_rfl)

theorem gramOrderedFreshRetainedEdge_selected_next {n : ℕ} (i : Fin (n+1)) :
    gramOrderedFreshRetainedEdge i (nextIndex i)=nextIndex (gramOrderedFreshPosition i) := by
  apply Fin.ext
  rw [gramOrderedFreshRetainedEdge_val]
  change (if ((i.val + 1) % (n + 1) : ℕ) ≤ i.val then
      (i.val + 1) % (n + 1) else (i.val + 1) % (n + 1) + 1) =
    (i.val + 1 + 1) % (n + 2)
  by_cases ht : i.val + 1 < n + 1
  · rw [Nat.mod_eq_of_lt ht,ite_eq_right (by omega),Nat.mod_eq_of_lt (by omega)]
  · have hi : i.val=n := by have h:=i.isLt;omega
    rw [hi,Nat.mod_self,ite_eq_left (Nat.zero_le n),show n+1+1=n+2 by omega,Nat.mod_self]

theorem gramOrderedFreshInsert_sample_retained_iff {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1)) (j l : Fin (n+1)) :
    (gramOrderedFreshInsert i π Q).1.sample.r (gramOrderedFreshRetainedEdge i j)
      (gramOrderedFreshRetainedEdge i l) ↔ Q.1.sample.r j l := by
  let e := finCycle (gramOrderedFreshOldStart i)
  let f := finCycle (gramOrderedFreshParentStart i)
  let R := gramMinimalConfigurationReindex Q e (finCycle_nextIndex (gramOrderedFreshOldStart i))
  let F := (gramFreshSingletonConfiguration n (π,R)).val
  change F.1.sample.r (f.symm (f ((e.symm j).castSucc)))
    (f.symm (f ((e.symm l).castSucc))) ↔ Q.1.sample.r j l
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  constructor
  · intro h
    have hh : Quotient.mk F.1.sample (e.symm j).castSucc=
        Quotient.mk F.1.sample (e.symm l).castSucc := Quotient.sound h
    change Quotient.mk (gramFreshInsertedPattern R.1 R.2.val π).sample (e.symm j).castSucc=
      Quotient.mk (gramFreshInsertedPattern R.1 R.2.val π).sample (e.symm l).castSucc at hh
    rw [gramFreshSampleClass_mk,gramFreshSampleClass_mk] at hh
    have hr := Quotient.exact ((gramFreshSampleClass R.1 R.2.val π).injective hh)
    change (gramMinimalPattern R.2.val).sample.r (e.symm j) (e.symm l) at hr
    rw [R.2.property] at hr
    change Q.1.sample.r (e (e.symm j)) (e (e.symm l)) at hr
    simpa only [Equiv.apply_symm_apply] using hr
  · intro h
    have hr : (gramMinimalPattern R.2.val).sample.r (e.symm j) (e.symm l) := by
      rw [R.2.property]
      change Q.1.sample.r (e (e.symm j)) (e (e.symm l))
      simpa only [Equiv.apply_symm_apply] using h
    apply Quotient.exact
    change Quotient.mk (gramFreshInsertedPattern R.1 R.2.val π).sample (e.symm j).castSucc=
      Quotient.mk (gramFreshInsertedPattern R.1 R.2.val π).sample (e.symm l).castSucc
    rw [gramFreshSampleClass_mk,gramFreshSampleClass_mk]
    exact congrArg (gramFreshSampleClass R.1 R.2.val π) (Quotient.sound hr)

/-- The actual exterior neighbors of the fresh singleton are different
precisely when the selected OLD edge is nonloop. -/
theorem gramOrderedFreshInsert_nonloop_iff {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1)) :
    (¬(gramOrderedFreshInsert i π Q).1.sample.r i.castSucc
      (nextIndex (gramOrderedFreshPosition i))) ↔ ¬Q.1.sample.r i (nextIndex i) := by
  have h := gramOrderedFreshInsert_sample_retained_iff i π Q i (nextIndex i)
  rw [gramOrderedFreshRetainedEdge_selected,gramOrderedFreshRetainedEdge_selected_next] at h
  exact not_congr h

/-- Dirty-old is equivalent to the actual new outgoing dirty edge, and
therefore is derived when the inverse begins from genuine output data. -/
theorem gramOrderedFreshInsert_new_dirty_iff {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1)) :
    gramOrderedFreshPosition i∈gramIntrinsicDirtyOriginalEdges (gramOrderedFreshInsert i π Q).1 ↔
      i∈gramIntrinsicDirtyOriginalEdges Q.1 := by
  let e := finCycle (gramOrderedFreshOldStart i)
  let f := finCycle (gramOrderedFreshParentStart i)
  let R := gramMinimalConfigurationReindex Q e (finCycle_nextIndex (gramOrderedFreshOldStart i))
  let F := (gramFreshSingletonConfiguration n (π,R)).val
  change gramOrderedFreshPosition i∈gramIntrinsicDirtyOriginalEdges (F.1.cyclicReindex f.symm) ↔ _
  rw [gramIntrinsicDirtyOriginalEdges_cyclic_mem F.1 f.symm
    (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshParentStart i)))]
  have hpos : f.symm (gramOrderedFreshPosition i)=Fin.last (n+1) := by
    apply f.injective
    rw [Equiv.apply_symm_apply]
    exact (gramOrderedFreshParentStart_last i).symm
  rw [hpos]
  change Fin.last (n+1)∈gramIntrinsicDirtyOriginalEdges
    (gramFreshInsertedPattern R.1 R.2.val π) ↔ _
  rw [gramFreshDirtyEdge_new_iff R.1 R.2.val π,R.2.property]
  change Fin.last n∈gramIntrinsicDirtyOriginalEdges (Q.1.cyclicReindex e) ↔ _
  rw [gramIntrinsicDirtyOriginalEdges_cyclic_mem Q.1 e
    (finCycle_nextIndex (gramOrderedFreshOldStart i)),gramOrderedFreshOldStart_last]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_mark_transport` -/

section

/-! # Actual ordered dirty subdivision charts and enriched marks

The dirty and nonloop data are on the literal selected OLD edge. They
imply the required tests in the computed old cyclic chart. The graph is
its genuine path3 subdivision; attachment and tagged-port maps start at
the literal old minimum and retain the two original cyclic charts.
The endpoint map depends on the actual attachment tag.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

def gramTaggedPatternEquiv {k : ℕ} {p q : GramWickPattern k} (h : p=q) :
    GramIntrinsicTaggedCorePort p ≃ GramIntrinsicTaggedCorePort q :=
  Equiv.cast (congrArg GramIntrinsicTaggedCorePort h)

@[simp] theorem gramTaggedPatternEquiv_original {k : ℕ} {p q : GramWickPattern k}
    (h : p=q) (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicTaggedCorePort_original (gramTaggedPatternEquiv h z)=
      gramIntrinsicTaggedCorePort_original z := by
  cases h
  rfl

def gramAttachmentPatternEquiv {k : ℕ} {p q : GramWickPattern k} (h : p=q) :
    gramIntrinsicCoreAttachments p ≃ gramIntrinsicCoreAttachments q :=
  Equiv.cast (congrArg (fun r : GramWickPattern k => ↥(gramIntrinsicCoreAttachments r)) h)

theorem gramIntrinsicTaggedCorePortCyclicEquiv_symm_original {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀j,e (nextIndex j)=nextIndex (e j)) (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicTaggedCorePort_original ((gramIntrinsicTaggedCorePortCyclicEquiv p W e he).symm z)=
      (gramSampleEndpointCyclicEquiv e).symm (gramIntrinsicTaggedCorePort_original z) := by
  apply (gramSampleEndpointCyclicEquiv e).injective
  rw [Equiv.apply_symm_apply]
  have h := gramIntrinsicTaggedCorePortCyclicEquiv_original p W e he
    ((gramIntrinsicTaggedCorePortCyclicEquiv p W e he).symm z)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem gramOrderedFreshOldStart_eq_next {n : ℕ} (i : Fin (n+1)) :
    gramOrderedFreshOldStart i=nextIndex i := by
  apply Fin.ext
  change (if i.val=n then 0 else i.val+1)=(i.val+1)%(n+1)
  by_cases hi : i.val=n
  · rw [ite_eq_left hi,hi,Nat.mod_self]
  · rw [ite_eq_right hi,Nat.mod_eq_of_lt (by have h:=i.isLt;omega)]

noncomputable def gramOrderedDirtyRotatedConfiguration {n : ℕ} (i : Fin (n+1))
    (Q : GramMinimalConfiguration (n+1)) : GramMinimalConfiguration (n+1) :=
  gramMinimalConfigurationReindex Q (finCycle (gramOrderedFreshOldStart i))
    (finCycle_nextIndex (gramOrderedFreshOldStart i))

theorem gramOrderedDirtyRotated_dirty {n : ℕ} (i : Fin (n+1))
    (Q : GramMinimalConfiguration (n+1)) (hd : i∈gramIntrinsicDirtyOriginalEdges Q.1) :
    Fin.last n∈gramIntrinsicDirtyOriginalEdges
      (gramMinimalPattern (gramOrderedDirtyRotatedConfiguration i Q).2.val) := by
  rw [(gramOrderedDirtyRotatedConfiguration i Q).2.property]
  change Fin.last n∈gramIntrinsicDirtyOriginalEdges
    (Q.1.cyclicReindex (finCycle (gramOrderedFreshOldStart i)))
  rw [gramIntrinsicDirtyOriginalEdges_cyclic_mem Q.1 _
    (finCycle_nextIndex (gramOrderedFreshOldStart i)),gramOrderedFreshOldStart_last]
  exact hd

theorem gramOrderedDirtyRotated_nonloop {n : ℕ} (i : Fin (n+1))
    (Q : GramMinimalConfiguration (n+1)) (hne : ¬Q.1.sample.r i (nextIndex i)) :
    Quotient.mk (gramMinimalPattern (gramOrderedDirtyRotatedConfiguration i Q).2.val).sample (Fin.last n)≠
      Quotient.mk (gramMinimalPattern (gramOrderedDirtyRotatedConfiguration i Q).2.val).sample (0 : Fin (n+1)) := by
  intro h
  have hr := Quotient.exact h
  rw [(gramOrderedDirtyRotatedConfiguration i Q).2.property] at hr
  change Q.1.sample.r (finCycle (gramOrderedFreshOldStart i) (Fin.last n))
    (finCycle (gramOrderedFreshOldStart i) (0 : Fin (n+1))) at hr
  rw [gramOrderedFreshOldStart_last] at hr
  have hz : finCycle (gramOrderedFreshOldStart i) (0 : Fin (n+1))=nextIndex i := by
    simp only [finCycle_apply,zero_add,gramOrderedFreshOldStart_eq_next]
  rw [hz] at hr
  exact hne hr

noncomputable def gramOrderedDirtyRotatedAttachmentEquiv {n : ℕ} (i : Fin (n+1))
    (Q : GramMinimalConfiguration (n+1)) :
    gramIntrinsicCoreAttachments Q.1 ≃ gramIntrinsicCoreAttachments
      (gramMinimalPattern (gramOrderedDirtyRotatedConfiguration i Q).2.val) :=
  (gramIntrinsicCoreAttachmentCyclicEquiv Q.1 (finCycle (gramOrderedFreshOldStart i))
    (finCycle_nextIndex (gramOrderedFreshOldStart i))).symm.trans
      (gramAttachmentPatternEquiv (gramOrderedDirtyRotatedConfiguration i Q).2.property.symm)

noncomputable def gramOrderedDirtyRotatedTagEquiv {n : ℕ} (i : Fin (n+1))
    (Q : GramMinimalConfiguration (n+1)) :
    GramIntrinsicTaggedCorePort Q.1 ≃ GramIntrinsicTaggedCorePort
      (gramMinimalPattern (gramOrderedDirtyRotatedConfiguration i Q).2.val) :=
  (gramIntrinsicTaggedCorePortCyclicEquiv Q.1 Q.2.val (finCycle (gramOrderedFreshOldStart i))
    (finCycle_nextIndex (gramOrderedFreshOldStart i))).symm.trans
      (gramTaggedPatternEquiv (gramOrderedDirtyRotatedConfiguration i Q).2.property.symm)

@[simp] theorem gramOrderedDirtyRotatedTagEquiv_original {n : ℕ} (i : Fin (n+1))
    (Q : GramMinimalConfiguration (n+1)) (z : GramIntrinsicTaggedCorePort Q.1) :
    gramIntrinsicTaggedCorePort_original (gramOrderedDirtyRotatedTagEquiv i Q z)=
      (gramSampleEndpointCyclicEquiv (finCycle (gramOrderedFreshOldStart i))).symm
        (gramIntrinsicTaggedCorePort_original z) := by
  let R := gramOrderedDirtyRotatedConfiguration i Q
  let y : GramIntrinsicTaggedCorePort R.1 :=
    (gramIntrinsicTaggedCorePortCyclicEquiv Q.1 Q.2.val (finCycle (gramOrderedFreshOldStart i))
      (finCycle_nextIndex (gramOrderedFreshOldStart i))).symm z
  have hcast := gramTaggedPatternEquiv_original R.2.property.symm y
  have hy : gramIntrinsicTaggedCorePort_original y=
      (gramSampleEndpointCyclicEquiv (finCycle (gramOrderedFreshOldStart i))).symm
        (gramIntrinsicTaggedCorePort_original z) :=
    gramIntrinsicTaggedCorePortCyclicEquiv_symm_original Q.1 Q.2.val _
      (finCycle_nextIndex (gramOrderedFreshOldStart i)) z
  change gramIntrinsicTaggedCorePort_original (gramTaggedPatternEquiv R.2.property.symm y)=_
  exact hcast.trans hy

section
variable {n : ℕ} (i : Fin (n+1)) (π : Equiv.Perm (Fin 2))
variable (Q : GramMinimalConfiguration (n+1))
variable (hd : i∈gramIntrinsicDirtyOriginalEdges Q.1) (hne : ¬Q.1.sample.r i (nextIndex i))
local notation "R" => gramOrderedDirtyRotatedConfiguration i Q
local notation "F" => Subtype.val (gramFreshSingletonConfiguration n (π,R))
local notation "f" => finCycle (gramOrderedFreshParentStart i)
local notation "hdR" => gramOrderedDirtyRotated_dirty i Q hd
local notation "hneR" => gramOrderedDirtyRotated_nonloop i Q hne

/-- The exact core subdivision in the computed literal old chart; that
old chart is the genuine cyclic reindexing of Q, with no graph oracle. -/
noncomputable def gramOrderedDirtyCoreGraphIso :
    graphEdgeSubdivision3 (gramIntrinsicCoreGraph (gramMinimalPattern (R).2.val))
      (gramFreshDirtyOldBlockCore (R).1 (R).2.val hdR)
      (gramFreshDirtyOldTargetCore (R).1 (R).2.val hdR hneR) ≃g
        gramIntrinsicCoreGraph (gramOrderedFreshInsert i π Q).1 :=
  (gramFreshDirtyCoreGraphIso (R).1 (R).2.val π hdR hneR).trans
    (gramIntrinsicCoreGraphCyclicIso (F).1 (f).symm
      (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshParentStart i)))).symm

noncomputable def gramOrderedDirtyAttachmentEquiv :
    gramIntrinsicCoreAttachments Q.1 ≃ gramIntrinsicCoreAttachments (gramOrderedFreshInsert i π Q).1 :=
  (gramOrderedDirtyRotatedAttachmentEquiv i Q).trans
    ((gramFreshDirtyCoreAttachmentEquiv (R).1 (R).2.val π hdR hneR).trans
      (gramIntrinsicCoreAttachmentCyclicEquiv (F).1 (f).symm
        (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshParentStart i)))).symm)

noncomputable def gramOrderedDirtyTaggedPortEquiv :
    GramIntrinsicTaggedCorePort Q.1 ≃ GramIntrinsicTaggedCorePort (gramOrderedFreshInsert i π Q).1 :=
  (gramOrderedDirtyRotatedTagEquiv i Q).trans
    ((gramFreshDirtyTaggedCorePortEquiv (R).1 (R).2.val π hdR hneR).trans
      (gramIntrinsicTaggedCorePortCyclicEquiv (F).1 (F).2.val (f).symm
        (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshParentStart i)))).symm)

/-- Both original cyclic charts and the actual attachment-dependent
choice at the subdivided incidence remain in the endpoint formula. -/
@[simp] theorem gramOrderedDirtyTaggedPortEquiv_original (z : GramIntrinsicTaggedCorePort Q.1) :
    gramIntrinsicTaggedCorePort_original (gramOrderedDirtyTaggedPortEquiv i π Q hd hne z)=
      (gramSampleEndpointCyclicEquiv (f).symm).symm
        (gramFreshDirtyTaggedEndpoint (R).1 (R).2.val hdR
          (gramOrderedDirtyRotatedTagEquiv i Q z).1.val
          ((gramSampleEndpointCyclicEquiv (finCycle (gramOrderedFreshOldStart i))).symm
            (gramIntrinsicTaggedCorePort_original z))) := by
  let y := gramOrderedDirtyRotatedTagEquiv i Q z
  let yF : GramIntrinsicTaggedCorePort (F).1 :=
    gramFreshDirtyTaggedCorePortEquiv (R).1 (R).2.val π hdR hneR y
  have hcycle := gramIntrinsicTaggedCorePortCyclicEquiv_symm_original
    (F).1 (F).2.val (f).symm
      (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshParentStart i))) yF
  have hFresh : gramIntrinsicTaggedCorePort_original yF=
      gramFreshDirtyTaggedEndpoint (R).1 (R).2.val hdR y.1.val
        (gramIntrinsicTaggedCorePort_original y) :=
    gramFreshDirtyTaggedCorePortEquiv_original (R).1 (R).2.val π hdR hneR y
  have hOld := gramOrderedDirtyRotatedTagEquiv_original i Q z
  have hpoint := congrArg
    (fun x : GramSampleEndpoint (n+1) => gramFreshDirtyTaggedEndpoint (R).1 (R).2.val hdR y.1.val x) hOld
  have hfinal := congrArg ((gramSampleEndpointCyclicEquiv (f).symm).symm)
    (hFresh.trans hpoint)
  change gramIntrinsicTaggedCorePort_original
    ((gramIntrinsicTaggedCorePortCyclicEquiv (F).1 (F).2.val (f).symm
      (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshParentStart i)))).symm yF)=_
  exact hcycle.trans hfinal

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_singleton_family` -/

section

/-! # Independent actual dirty nonloop singleton records

The record is one actual Fin2 orientation and one proper generated old
minimum whose selected edge is genuinely dirty and nonloop. Its output
slice is defined by the genuine singleton, outgoing dirty and two exterior
sample endpoint tests. No image-of-decoder predicate is used. The existing
actual singleton inverse and proved test reflection give both roundtrips.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

abbrev GramOrderedDirtyNonloopBase {n : ℕ} (i : Fin (n+1)) :=
  {Q : GramMinimalConfiguration (n+1) //
    i∈gramIntrinsicDirtyOriginalEdges Q.1 ∧ ¬Q.1.sample.r i (nextIndex i)}

abbrev GramOrderedDirtyNonloopSingleton {n : ℕ} (i : Fin (n+1)) :=
  {A : GramOrderedSingletonConfigurations i //
    gramOrderedFreshPosition i∈gramIntrinsicDirtyOriginalEdges A.val.1 ∧
      ¬A.val.1.sample.r i.castSucc (nextIndex (gramOrderedFreshPosition i))}

noncomputable instance gramOrderedDirtyNonloopBaseFintype {n : ℕ} (i : Fin (n+1)) :
    Fintype (GramOrderedDirtyNonloopBase i) := Fintype.ofFinite _
noncomputable instance gramOrderedDirtyNonloopSingletonFintype {n : ℕ} (i : Fin (n+1)) :
    Fintype (GramOrderedDirtyNonloopSingleton i) := Fintype.ofFinite _

private def orderedDirtyRecordEquiv {n : ℕ} (i : Fin (n+1)) :
    (Equiv.Perm (Fin 2)×GramOrderedDirtyNonloopBase i) ≃
      {X : Equiv.Perm (Fin 2)×GramMinimalConfiguration (n+1) //
        i∈gramIntrinsicDirtyOriginalEdges X.2.1 ∧ ¬X.2.1.sample.r i (nextIndex i)} where
  toFun X := ⟨(X.1,X.2.val),X.2.property⟩
  invFun X := (X.val.1,⟨X.val.2,X.property⟩)
  left_inv := by rintro ⟨π,⟨Q,hQ⟩⟩;rfl
  right_inv := by rintro ⟨⟨π,Q⟩,hQ⟩;rfl

noncomputable def gramOrderedDirtySingletonFamilyEquiv {n : ℕ} (i : Fin (n+1)) :
    (Equiv.Perm (Fin 2)×GramOrderedDirtyNonloopBase i) ≃
      GramOrderedDirtyNonloopSingleton i :=
  (orderedDirtyRecordEquiv i).trans ((gramOrderedFreshSingletonFamilyEquiv i).subtypeEquiv
    (fun X => by
      change (i∈gramIntrinsicDirtyOriginalEdges X.2.1 ∧ ¬X.2.1.sample.r i (nextIndex i)) ↔
        (gramOrderedFreshPosition i∈gramIntrinsicDirtyOriginalEdges
          (gramOrderedFreshInsert i X.1 X.2).1 ∧
          ¬(gramOrderedFreshInsert i X.1 X.2).1.sample.r i.castSucc
            (nextIndex (gramOrderedFreshPosition i)))
      exact and_congr (gramOrderedFreshInsert_new_dirty_iff i X.1 X.2).symm
        (gramOrderedFreshInsert_nonloop_iff i X.1 X.2).symm))

@[simp] theorem gramOrderedDirtySingletonFamilyEquiv_configuration {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramOrderedDirtyNonloopBase i) :
    ((gramOrderedDirtySingletonFamilyEquiv i) (π,Q)).val.val=
      gramOrderedFreshInsert i π Q.val := rfl

/-- Both the independent orientation and the proper generated old word
are recovered from the actual full original raw pairing. -/
theorem gramOrderedDirtySingletonFamily_raw_injective {n : ℕ} (i : Fin (n+1)) :
    Function.Injective (fun X : Equiv.Perm (Fin 2)×GramOrderedDirtyNonloopBase i =>
      gramMinimalConfigurationRaw ((gramOrderedDirtySingletonFamilyEquiv i) X).val.val) := by
  intro X Y h
  apply (gramOrderedDirtySingletonFamilyEquiv i).injective
  apply Subtype.ext
  apply Subtype.ext
  exact gramMinimalConfigurationRaw_injective h

/-- This is reconstruction from genuine output properties, not from an
assumed raw-output representation. -/
theorem gramOrderedDirtySingletonFamily_rebuild {n : ℕ} (i : Fin (n+1))
    (A : GramOrderedDirtyNonloopSingleton i) :
    gramOrderedFreshInsert i ((gramOrderedDirtySingletonFamilyEquiv i).symm A).1
      ((gramOrderedDirtySingletonFamilyEquiv i).symm A).2.val=A.val.val := by
  let X := (gramOrderedDirtySingletonFamilyEquiv i).symm A
  have h := congrArg (fun Z : GramOrderedDirtyNonloopSingleton i => Z.val.val)
    ((gramOrderedDirtySingletonFamilyEquiv i).apply_symm_apply A)
  change ((gramOrderedDirtySingletonFamilyEquiv i) X).val.val=A.val.val at h
  have hconfig := gramOrderedDirtySingletonFamilyEquiv_configuration i X.1 X.2
  have hp : (X.1,X.2)=X := by cases X;rfl
  rw [hp] at hconfig
  exact hconfig.symm.trans h

@[simp] theorem gramOrderedDirtySingletonFamily_deficit {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramOrderedDirtyNonloopBase i) :
    gramDimensionDeficit (((gramOrderedDirtySingletonFamilyEquiv i) (π,Q)).val.val).1=
      gramDimensionDeficit Q.val.1 := by
  rw [gramOrderedDirtySingletonFamilyEquiv_configuration,gramOrderedFreshInsert_deficit]

@[simp] theorem gramOrderedDirtySingletonFamily_weight {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramOrderedDirtyNonloopBase i) (d m : ℕ) :
    gramMinimalColorWeight ((gramOrderedDirtySingletonFamilyEquiv i) (π,Q)).val.val d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*gramMinimalColorWeight Q.val d m := by
  rw [gramOrderedDirtySingletonFamilyEquiv_configuration,gramOrderedFreshInsert_weight]

theorem gramOrderedDirtySingletonFamily_orientation_weight {n : ℕ} (i : Fin (n+1))
    (Q : GramOrderedDirtyNonloopBase i) (d m : ℕ) :
    (∑π : Equiv.Perm (Fin 2),
      gramMinimalColorWeight ((gramOrderedDirtySingletonFamilyEquiv i) (π,Q)).val.val d m)=
      ((2 : ℝ)*(m : ℝ)*(d : ℝ)⁻¹^2)*gramMinimalColorWeight Q.val d m := by
  simp only [gramOrderedDirtySingletonFamily_weight,Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,show Nat.factorial 2=2 from rfl,nsmul_eq_mul,Nat.cast_ofNat]
  ring

/-- Exact finite-label family weight, with no sample kernel or count
bound assumed. The collapsed-old-loop family is a separate genuine slice. -/
theorem gramOrderedDirtySingletonFamily_weight_sum {n : ℕ} (i : Fin (n+1)) (d m : ℕ) :
    (∑A : GramOrderedDirtyNonloopSingleton i,gramMinimalColorWeight A.val.val d m)=
      ((2 : ℝ)*(m : ℝ)*(d : ℝ)⁻¹^2)*
        ∑Q : GramOrderedDirtyNonloopBase i,gramMinimalColorWeight Q.val d m := by
  calc
    _=∑X : Equiv.Perm (Fin 2)×GramOrderedDirtyNonloopBase i,
        gramMinimalColorWeight ((gramOrderedDirtySingletonFamilyEquiv i) X).val.val d m :=
      ((gramOrderedDirtySingletonFamilyEquiv i).sum_comp
        (fun A => gramMinimalColorWeight A.val.val d m)).symm
    _=∑Q : GramOrderedDirtyNonloopBase i,∑π : Equiv.Perm (Fin 2),
        gramMinimalColorWeight ((gramOrderedDirtySingletonFamilyEquiv i) (π,Q)).val.val d m := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
    _=∑Q : GramOrderedDirtyNonloopBase i,
        ((2 : ℝ)*(m : ℝ)*(d : ℝ)⁻¹^2)*gramMinimalColorWeight Q.val d m := by
      apply Finset.sum_congr rfl
      intro Q _
      exact gramOrderedDirtySingletonFamily_orientation_weight i Q d m
    _=_ := (Finset.mul_sum _ _ _).symm

end EllipsoidFitting.Graph.CompressedLiftGram

end
