import graph.offdiag.gram.ordered.leading
import graph.offdiag.gram.glued.core_source_ports
import graph.offdiag.gram.pure.cycle_root_slices
import graph.offdiag.gram.ordered.fresh
import graph.offdiag.gram.ordered.unit_rebuild
import graph.offdiag.gram.physical_boundary_mates

/-!
# Decoration pure

This module collects the following parts, each in its own section:

- `leading_core_transport`: Genuine canonical leading insertion transports original core ports
- `inverse_attachments`: The actual ordered inverse retains empty enriched attachments
- `pure_invariant`: Actual pure-core and original-root invariant of the canonical decoder
- `decoration_pure`: The complete chronological forward decoder retains the actual pure root
-/

/-! ## `leading_core_transport` -/

section

/-! # Genuine canonical leading insertion transports original core ports

The exact image uses the ordered retained original edge map. Its root
zero stays a true source port, and both actual source-cardinality and
actual enriched attachment-cardinality are unchanged. All graph kernels
come from the genuine original glued raw word and its generated minimum.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k n : ℕ} (hk : 0< k) (hn : n≤ k) (hn0 : 0< n) (hq : 0< k-n)
variable (i : Fin (k-n)) (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration (k-n))
local notation "a" => gramOrderedLeadingStart hk hn hn0 hq i
local notation "e" => finCycle i
local notation "R" => gramMinimalConfigurationReindex Q e (finCycle_nextIndex i)
local notation "ι" => gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)

 theorem gramOrderedLeadingInsert_sample_core_iff (j : Fin (k-n)) :
    GramIntrinsicBridgeCore (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1
      (.inl (Quotient.mk (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1.sample
        (gramOrderedLeadingRetainedEdge hk hn hn0 hq i j))) ↔
      GramIntrinsicBridgeCore Q.1 (.inl (Quotient.mk Q.1.sample j)) := by
  let E := gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq
    P.val.1 (R).1 P.val.2.val (R).2.val P.property
  let x : GramIntrinsicDamagedVertex (gramMinimalPattern (R).2.val) :=
    .inl (Quotient.mk (gramMinimalPattern (R).2.val).sample ((e).symm j))
  have hg := gramGluedIntrinsicBridgeCore_iff hk a hn hn0 hq
    P.val.1 (R).1 P.val.2.val (R).2.val P.property (E.right x)
  have hx : GramIntrinsicBridgeCore
      (gramClosedIntervalGluedPattern hk a hn P.val.1 (R).1 P.val.2.val (R).2.val) (E.right x) ↔
      GramIntrinsicBridgeCore (gramMinimalPattern (R).2.val) x := by
    rw [hg]
    constructor
    · rintro ⟨y,hy,he⟩
      exact (E.right.injective he) ▸ hy
    · intro hy
      exact ⟨x,hy,rfl⟩
  change GramIntrinsicBridgeCore (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1
      (.inl (Quotient.mk (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1.sample
        (gramOrderedLeadingRetainedEdge hk hn hn0 hq i j))) ↔
      GramIntrinsicBridgeCore (gramMinimalPattern (R).2.val)
        (.inl (Quotient.mk (gramMinimalPattern (R).2.val).sample ((e).symm j))) at hx
  rw [(R).2.property] at hx
  have hr := gramIntrinsicBridgeCore_cyclic_iff Q.1 e (finCycle_nextIndex i)
    (.inl (Quotient.mk (Q.1.cyclicReindex e).sample ((e).symm j)))
  change GramIntrinsicBridgeCore (Q.1.cyclicReindex e)
      (.inl (Quotient.mk (Q.1.cyclicReindex e).sample ((e).symm j))) ↔
    GramIntrinsicBridgeCore Q.1 (.inl (Quotient.mk Q.1.sample (e ((e).symm j)))) at hr
  simpa only [Equiv.apply_symm_apply] using hx.trans hr

 theorem gramOrderedLeadingInsert_source_mem (j : Fin (k-n)) :
    gramOrderedLeadingRetainedEdge hk hn hn0 hq i j ∈
      gramIntrinsicCoreSourcePorts (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1 ↔
      j∈gramIntrinsicCoreSourcePorts Q.1 := by
  have hg := gramGluedCoreSourcePort_mem_iff hk a hn hn0 hq
    P.val.1 (R).1 P.val.2.val (R).2.val P.property ((e).symm j)
  rw [(R).2.property] at hg
  have hc := gramIntrinsicCoreSourcePorts_cyclic_mem Q.1 Q.2.val e
    (finCycle_nextIndex i) ((e).symm j)
  rw [Equiv.apply_symm_apply] at hc
  exact hg.trans hc

 theorem gramOrderedLeadingInsert_source_image :
    gramIntrinsicCoreSourcePorts (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1 =
      (gramIntrinsicCoreSourcePorts Q.1).image (gramOrderedLeadingRetainedEdge hk hn hn0 hq i) := by
  have hg := gramGluedCoreSourcePorts_eq_image hk a hn hn0 hq
    P.val.1 (R).1 P.val.2.val (R).2.val P.property
  rw [(R).2.property] at hg
  change gramIntrinsicCoreSourcePorts (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1 =
    (gramIntrinsicCoreSourcePorts (Q.1.cyclicReindex e)).image ι at hg
  rw [hg]
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨e x,?_,?_⟩
    · exact (gramIntrinsicCoreSourcePorts_cyclic_mem Q.1 Q.2.val e
        (finCycle_nextIndex i) x).mp hx
    · change ι ((e).symm (e x))=ι x
      rw [Equiv.symm_apply_apply]
  · intro hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨(e).symm j,?_,rfl⟩
    exact (gramIntrinsicCoreSourcePorts_cyclic_mem Q.1 Q.2.val e
      (finCycle_nextIndex i) ((e).symm j)).mpr (by simpa only [Equiv.apply_symm_apply] using hj)

 theorem gramOrderedLeadingInsert_source_card :
    (gramIntrinsicCoreSourcePorts (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1).card =
      (gramIntrinsicCoreSourcePorts Q.1).card := by
  rw [gramOrderedLeadingInsert_source_image]
  exact Finset.card_image_of_injective _ (gramOrderedLeadingRetainedEdge hk hn hn0 hq i).injective

 theorem gramOrderedLeadingInsert_root_mem :
    (⟨0,hk⟩ : Fin k)∈gramIntrinsicCoreSourcePorts (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1 ↔
      (⟨0,hq⟩ : Fin (k-n))∈gramIntrinsicCoreSourcePorts Q.1 := by
  have he : gramOrderedLeadingRetainedEdge hk hn hn0 hq i ⟨0,hq⟩=⟨0,hk⟩ :=
    Fin.ext (gramOrderedLeadingRetainedEdge_root hk hn hn0 hq i _ rfl)
  rw [←he]
  exact gramOrderedLeadingInsert_source_mem hk hn hn0 hq i P Q _

 theorem gramOrderedLeadingInsert_attachment_card :
    (gramIntrinsicCoreAttachments (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1).card =
      (gramIntrinsicCoreAttachments Q.1).card := by
  have hg := Nat.card_congr (gramGluedIntrinsicCoreAttachmentEquiv hk a hn hn0 hq
    P.val.1 (R).1 P.val.2.val (R).2.val P.property)
  rw [(R).2.property] at hg
  have hc := Nat.card_congr (gramIntrinsicCoreAttachmentCyclicEquiv Q.1 e (finCycle_nextIndex i))
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe] at hg hc
  exact hg.symm.trans hc

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `inverse_attachments` -/

section

/-! # The actual ordered inverse retains empty enriched attachments

For a fresh output, its covered new edge forces the old selected edge to
be genuinely clean. The already proved actual clean attachment equivalence
then transports emptiness backwards. Forward theorems requiring an empty
old attachment set are not used as converses.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- Reverse transport follows from actual coverage in the output, the
literal new/old covered-edge equivalence, and the genuine clean wedge. -/
theorem gramOrderedFreshInsert_attachments_empty_of_output {n : ℕ}
    (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1))
    (hA : gramIntrinsicCoreAttachments (gramOrderedFreshInsert i π Q).1=∅) :
    gramIntrinsicCoreAttachments Q.1=∅ := by
  let e := finCycle (gramOrderedFreshOldStart i)
  let f := finCycle (gramOrderedFreshParentStart i)
  let R := gramMinimalConfigurationReindex Q e (finCycle_nextIndex (gramOrderedFreshOldStart i))
  let F := gramFreshSingletonConfiguration n (π,R)
  have hF : gramIntrinsicCoreAttachments F.val.1=∅ := by
    change gramIntrinsicCoreAttachments (F.val.1.cyclicReindex f.symm)=∅ at hA
    let E := gramIntrinsicCoreAttachmentCyclicEquiv F.val.1 f.symm
      (gramReindex_symm_next f (finCycle_nextIndex (gramOrderedFreshParentStart i)))
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have h := (E.symm ⟨v,hv⟩).property
    simp only [hA,Finset.notMem_empty] at h
  have hcover := gramPureCore_covered_edges_eq_univ F.val.1 F.val.2.val
    (congrArg GramWickPattern.coordinate F.val.2.property) (by omega) hF
  have hnew : Fin.last (n+1)∈gramIntrinsicCoveredEdges
      (gramFreshInsertedPattern R.1 R.2.val π) := by
    change Fin.last (n+1)∈gramIntrinsicCoveredEdges F.val.1
    rw [hcover]
    exact Finset.mem_univ _
  have hold := (gramFreshCoveredEdge_new_iff R.1 R.2.val π).mp hnew
  obtain ⟨B,_,hB⟩ := Finset.mem_biUnion.mp hold
  let E := gramFreshCleanCoreAttachmentEquiv R.1 R.2.val π B hB
  have E' : gramIntrinsicCoreAttachments R.1 ≃ gramIntrinsicCoreAttachments F.val.1 :=
    (congrArg (fun p : GramWickPattern (n+1) =>
      gramIntrinsicCoreAttachments p ≃ gramIntrinsicCoreAttachments F.val.1) R.2.property).mp E
  have hR : gramIntrinsicCoreAttachments R.1=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have h := (E' ⟨v,hv⟩).property
    simp only [hF,Finset.notMem_empty] at h
  let D := gramIntrinsicCoreAttachmentCyclicEquiv Q.1 e
    (finCycle_nextIndex (gramOrderedFreshOldStart i))
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have h := (D.symm ⟨v,hv⟩).property
  change (D.symm ⟨v,hv⟩).val∈gramIntrinsicCoreAttachments R.1 at h
  rw [hR] at h
  exact Finset.notMem_empty _ h

theorem gramOrderedFreshExtend_attachments_empty_of_output {q : ℕ}
    (hq : 0 < q) (i : Fin q) (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration q)
    (hA : gramIntrinsicCoreAttachments (gramOrderedFreshExtend hq i π Q).1=∅) :
    gramIntrinsicCoreAttachments Q.1=∅ := by
  cases q with
  | zero => omega
  | succ q => exact gramOrderedFreshInsert_attachments_empty_of_output i π Q hA

/-- The leading-word attachment equivalence is unconditional on the old
attachment set, so its reverse use is a true cardinal identity. -/
theorem gramOrderedLeadingInsert_attachments_empty_of_output {k n : ℕ}
    (hk : 0 < k) (hn : n ≤ k) (hn0 : 0 < n) (hq : 0 < k-n)
    (i : Fin (k-n)) (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration (k-n))
    (hA : gramIntrinsicCoreAttachments (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1=∅) :
    gramIntrinsicCoreAttachments Q.1=∅ := by
  apply Finset.card_eq_zero.mp
  have h := gramOrderedLeadingInsert_attachment_card hk hn hn0 hq i P Q
  rw [hA,Finset.card_empty] at h
  exact h.symm

private theorem gramLengthEquiv_attachments_empty_iff {k l : ℕ} (h : k=l)
    (Q : GramMinimalConfiguration k) :
    gramIntrinsicCoreAttachments (gramMinimalConfigurationLengthEquiv h Q).1=∅ ↔
      gramIntrinsicCoreAttachments Q.1=∅ := by
  cases h
  rfl

/-- The actual M0 identity and positive leading erasure have one reverse
empty-attachment implication. -/
theorem gramOrderedTreeInsert_attachments_empty_of_output {q : ℕ}
    (hq : 0 < q) (i : Fin q) (n : ℕ) (P : GramRootedLeadingWord n)
    (Q : GramMinimalConfiguration q)
    (hA : gramIntrinsicCoreAttachments (gramOrderedTreeInsert hq i n P Q).1=∅) :
    gramIntrinsicCoreAttachments Q.1=∅ := by
  cases n with
  | zero => exact hA
  | succ n =>
    change gramIntrinsicCoreAttachments (gramOrderedLeadingExtend hq (by omega) i P Q).1=∅ at hA
    unfold gramOrderedLeadingExtend at hA
    have h := gramOrderedLeadingInsert_attachments_empty_of_output _ _ _ _ _ P _ hA
    exact (gramLengthEquiv_attachments_empty_iff (Nat.add_sub_cancel q (n+1)).symm Q).mp h

/-- Both factors of a complete actual unit can be removed without
introducing enriched attachments. -/
theorem gramOrderedUnitInsert_attachments_empty_of_output {q : ℕ}
    (hq : 0 < q) (i : Fin q) (n : ℕ) (C : GramCompleteOffcoreUnit n)
    (Q : GramMinimalConfiguration q)
    (hA : gramIntrinsicCoreAttachments (gramOrderedUnitInsert hq i n C Q).1=∅) :
    gramIntrinsicCoreAttachments Q.1=∅ := by
  cases n with
  | zero => exact Empty.elim C
  | succ n =>
    change gramIntrinsicCoreAttachments
      (gramMinimalConfigurationLengthEquiv _
        (gramOrderedTreeInsert (by omega : 0 < q+1) _ n C.2
          (gramOrderedFreshExtend hq i C.1 Q))).1=∅ at hA
    have ht := (gramLengthEquiv_attachments_empty_iff _ _).mp hA
    have hf := gramOrderedTreeInsert_attachments_empty_of_output _ _ n C.2 _ ht
    exact gramOrderedFreshExtend_attachments_empty_of_output hq i C.1 Q hf

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `pure_invariant` -/

section

/-! # Actual pure-core and original-root invariant of the canonical decoder

The property uses only the actual enriched attachment set, actual source
ports and the literal root position zero. It is preserved by the genuine
ordered leading and fresh constructions and by harmless length casts.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 def GramPureRootedSourceSlice {k : ℕ} (ell : ℕ) (A : GramMinimalConfiguration k) : Prop :=
  GramPureCoreSourceSlice ell A.1 ∧
    ∃ r : Fin k,r.val=0 ∧ r∈gramIntrinsicCoreSourcePorts A.1

 theorem gramPureRootedSourceSlice_lengthEquiv {k l : ℕ} (h : k=l) (ell : ℕ)
    (Q : GramMinimalConfiguration k) (hQ : GramPureRootedSourceSlice ell Q) :
    GramPureRootedSourceSlice ell (gramMinimalConfigurationLengthEquiv h Q) := by
  subst l
  exact hQ

 theorem gramOrderedLeadingInsert_pure_root {k n : ℕ} (hk : 0< k) (hn : n≤ k)
    (hn0 : 0< n) (hq : 0< k-n) (i : Fin (k-n)) (P : GramZeroDefectSlice n)
    (Q : GramMinimalConfiguration (k-n)) (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    GramPureRootedSourceSlice ell (gramOrderedLeadingInsert hk hn hn0 hq i P Q) := by
  rcases hQ with ⟨⟨hA,hcard⟩,r,hr0,hr⟩
  constructor
  · constructor
    · apply Finset.card_eq_zero.mp
      rw [gramOrderedLeadingInsert_attachment_card hk hn hn0 hq i P Q,hA,Finset.card_empty]
    · rw [gramOrderedLeadingInsert_source_card hk hn hn0 hq i P Q,hcard]
  · refine ⟨gramOrderedLeadingRetainedEdge hk hn hn0 hq i r,?_,?_⟩
    · exact gramOrderedLeadingRetainedEdge_root hk hn hn0 hq i r hr0
    · exact (gramOrderedLeadingInsert_source_mem hk hn hn0 hq i P Q r).mpr hr

 theorem gramOrderedFreshInsert_pure_root {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1)) (ell : ℕ)
    (hQ : GramPureRootedSourceSlice ell Q) :
    GramPureRootedSourceSlice ell (gramOrderedFreshInsert i π Q) := by
  rcases hQ with ⟨⟨hA,hcard⟩,r,hr0,hr⟩
  constructor
  · exact ⟨gramOrderedFreshInsert_attachment_empty i π Q hA,
      (gramOrderedFreshInsert_source_card i π Q hA).trans hcard⟩
  · refine ⟨gramOrderedFreshRetainedEdge i r,?_,?_⟩
    · rw [gramOrderedFreshRetainedEdge_val,hr0]
      simp
    · exact (gramOrderedFreshInsert_source_mem i π Q hA r).mpr hr

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `decoration_pure` -/

section

/-! # The complete chronological forward decoder retains the actual pure root

These inductions concern the genuine generated output configurations.
The actual attachment set stays empty, the actual core-source count stays
2ell, and literal original root zero stays a source throughout M0/M words,
complete units, ordered lists, gaps and descending gap arrays.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gramOrderedLeadingExtend_pure_root {q n : ℕ} (hq : 0< q) (hn : 0< n)
    (i : Fin q) (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    GramPureRootedSourceSlice ell (gramOrderedLeadingExtend hq hn i P Q) := by
  unfold gramOrderedLeadingExtend
  exact gramOrderedLeadingInsert_pure_root (k:=q+n) (n:=n) (by omega) (by omega) hn (by omega)
    (Fin.cast (Nat.add_sub_cancel q n).symm i) P
    (gramMinimalConfigurationLengthEquiv (Nat.add_sub_cancel q n).symm Q) ell
    (gramPureRootedSourceSlice_lengthEquiv _ ell Q hQ)

 theorem gramOrderedTreeInsert_pure_root {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (P : GramRootedLeadingWord n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    GramPureRootedSourceSlice ell (gramOrderedTreeInsert hq i n P Q) := by
  cases n with
  | zero => exact hQ
  | succ n => exact gramOrderedLeadingExtend_pure_root hq (by omega) i P Q ell hQ

 theorem gramOrderedFreshExtend_pure_root {q : ℕ} (hq : 0< q) (i : Fin q)
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    GramPureRootedSourceSlice ell (gramOrderedFreshExtend hq i π Q) := by
  cases q with
  | zero => omega
  | succ q => exact gramOrderedFreshInsert_pure_root i π Q ell hQ

 theorem gramOrderedUnitInsert_pure_root {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (C : GramCompleteOffcoreUnit n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    GramPureRootedSourceSlice ell (gramOrderedUnitInsert hq i n C Q) := by
  cases n with
  | zero => exact Empty.elim C
  | succ n =>
    rw [gramOrderedUnitInsert]
    apply gramPureRootedSourceSlice_lengthEquiv
    apply gramOrderedTreeInsert_pure_root
    exact gramOrderedFreshExtend_pure_root hq i C.1 Q ell hQ

 theorem gramOrderedUnitListInsert_pure_root (n : ℕ) {q : ℕ} (hq : 0< q)
    (i : Fin q) (C : GramOrderedOffcoreUnitList n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    GramPureRootedSourceSlice ell (gramOrderedUnitListInsert n hq i C Q) := by
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero => simpa only [gramOrderedUnitListInsert] using hQ
    | succ n =>
      rw [gramOrderedUnitListInsert]
      apply gramPureRootedSourceSlice_lengthEquiv
      apply gramOrderedUnitInsert_pure_root
      exact ih (n-(gramOrderedUnitListSuccEquiv n C).1.val) (by omega) _

 theorem gramOrderedGapInsert_pure_root {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    GramPureRootedSourceSlice ell (gramOrderedGapInsert hq i n C Q) := by
  unfold gramOrderedGapInsert
  apply gramPureRootedSourceSlice_lengthEquiv
  apply gramOrderedUnitListInsert_pure_root
  exact gramOrderedTreeInsert_pure_root hq (nextIndex i) (n-C.1.val) C.2.2 Q ell hQ

 theorem gramOrderedGapArrayInsert_pure_root (r n : ℕ) {q : ℕ} (hq : 0< q)
    (hr : r≤ q) (C : GramIndependentGapArray r n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    GramPureRootedSourceSlice ell (gramOrderedGapArrayInsert r n hq hr C Q) := by
  induction r generalizing n q with
  | zero =>
    cases n with
    | zero => exact hQ
    | succ n => exact Empty.elim C
  | succ r ih =>
    rw [gramOrderedGapArrayInsert]
    apply gramPureRootedSourceSlice_lengthEquiv
    apply ih
    exact gramOrderedGapInsert_pure_root hq ⟨r,by omega⟩ C.1.val C.2.1 Q ell hQ

end EllipsoidFitting.Graph.CompressedLiftGram

end
