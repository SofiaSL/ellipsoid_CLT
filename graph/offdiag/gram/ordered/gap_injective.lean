import graph.offdiag.gram.ordered.fresh
import graph.offdiag.gram.ordered.decoration_pure
import graph.offdiag.gram.ordered.unit_rebuild
import graph.offdiag.gram.independent.cycle_decoder
import graph.offdiag.gram.ordered.singleton_fiber
import graph.offdiag.gram.ordered.whole_sample_erasure

/-!
# Gap injective

This module collects the following parts, each in its own section:

- `unit_sample_core`: The first fresh sample of an actual ordered unit stays off the core
- `gap_first_sample`: The actual initial sample distinguishes a corner from a complete unit
- `gap_injective`: Faithfulness of the actual independent source-gap decoder
-/

/-! ## `unit_sample_core` -/

section

/-! # The first fresh sample of an actual ordered unit stays off the core

Actual clean coverage supplies the fresh leaf, and genuine leading-root
connectivity identifies its initial interval sample with the retained
old fresh sample. This distinguishes a complete unit from an M corner,
including a source gap ending at cyclic root zero.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

abbrev GramSampleIsCore {k : ℕ} (A : GramMinimalConfiguration k) (a : Fin k) : Prop :=
  GramIntrinsicBridgeCore A.1 (.inl (Quotient.mk A.1.sample a))

theorem gramSampleIsCore_lengthEquiv {k l : ℕ} (h : k=l)
    (A : GramMinimalConfiguration k) (a : Fin k) :
    GramSampleIsCore (gramMinimalConfigurationLengthEquiv h A) (Fin.cast h a) ↔
      GramSampleIsCore A a := by
  cases h
  rfl

/-- The two actual ordered cyclic charts retain the genuine clean fresh
sample, whose vertex is outside the intrinsic bridge core. -/
theorem gramOrderedFreshInsert_new_sample_not_core {n : ℕ}
    (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1))
    (hA : gramIntrinsicCoreAttachments Q.1=∅) :
    ¬GramSampleIsCore (gramOrderedFreshInsert i π Q) (gramOrderedFreshPosition i) := by
  let e := finCycle (gramOrderedFreshOldStart i)
  let f := finCycle (gramOrderedFreshParentStart i)
  let R := gramMinimalConfigurationReindex Q e (finCycle_nextIndex (gramOrderedFreshOldStart i))
  let F := gramFreshSingletonConfiguration n (π,R)
  obtain ⟨B,hB⟩ := exists_gramOrderedFreshRotatedCleanBlock i Q hA
  have hnew := gramFreshCleanNewSample_not_core R.1 R.2.val π B hB
  have hpos : f.symm (gramOrderedFreshPosition i)=Fin.last (n+1) := by
    apply f.injective
    rw [Equiv.apply_symm_apply]
    exact (gramOrderedFreshParentStart_last i).symm
  have hc := gramIntrinsicBridgeCore_cyclic_iff F.val.1 f.symm
    (gramReindex_symm_next f (finCycle_nextIndex (gramOrderedFreshParentStart i)))
    (.inl (Quotient.mk (F.val.1.cyclicReindex f.symm).sample (gramOrderedFreshPosition i)))
  change GramSampleIsCore (gramOrderedFreshInsert i π Q) (gramOrderedFreshPosition i) ↔
    GramIntrinsicBridgeCore F.val.1 (.inl (Quotient.mk F.val.1.sample
      (f.symm (gramOrderedFreshPosition i)))) at hc
  rw [hpos] at hc
  change GramSampleIsCore (gramOrderedFreshInsert i π Q) (gramOrderedFreshPosition i) ↔
    GramIntrinsicBridgeCore (gramFreshInsertedPattern R.1 R.2.val π)
      (.inl (Quotient.mk (gramFreshInsertedPattern R.1 R.2.val π).sample (Fin.last (n+1)))) at hc
  rw [gramFreshNewSampleClass_mk] at hc
  exact fun h => hnew (hc.mp h)

theorem gramOrderedFreshExtend_new_sample_not_core {q : ℕ}
    (hq : 0 < q) (i : Fin q) (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration q)
    (hA : gramIntrinsicCoreAttachments Q.1=∅) :
    ¬GramSampleIsCore (gramOrderedFreshExtend hq i π Q)
      (⟨i.val+1,by have := i.isLt;omega⟩ : Fin (q+1)) := by
  cases q with
  | zero => omega
  | succ q => exact gramOrderedFreshInsert_new_sample_not_core i π Q hA

/-- The first root of a leading graft is its actual retained cut sample;
therefore an offcore exterior sample remains offcore there. -/
theorem gramOrderedLeadingInsert_start_not_core {k n : ℕ}
    (hk : 0 < k) (hn : n ≤ k) (hn0 : 0 < n) (hq : 0 < k-n)
    (i : Fin (k-n)) (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration (k-n))
    (hQ : ¬GramSampleIsCore Q i) :
    ¬GramSampleIsCore (gramOrderedLeadingInsert hk hn hn0 hq i P Q)
      (gramOrderedLeadingStart hk hn hn0 hq i) := by
  let a := gramOrderedLeadingStart hk hn hn0 hq i
  let R := gramMinimalConfigurationReindex Q (finCycle i) (finCycle_nextIndex i)
  have hz : (finCycle i).symm i=(⟨0,hq⟩ : Fin (k-n)) := by
    apply (finCycle i).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change i.val=(0+i.val)%(k-n)
    simp only [Nat.zero_add,Nat.mod_eq_of_lt i.isLt]
  have hret : gramOrderedLeadingRetainedEdge hk hn hn0 hq i i=
      gramChronologicalEdgeAt hk a n := by
    change gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n)
      (((finCycle i).symm i).val)=gramChronologicalEdgeAt hk a n
    rw [hz]
    exact gramChronologicalEdgeAt_zero hk _
  have hclose : (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1.sample.r
      (gramChronologicalEdgeAt hk a n) a :=
    gramClosedIntervalGlue_root_connected_of_zero_deficit hk a hn hn0 P.val.1 P.val.2.val
      P.property (gramMinimalConfigurationRaw R)
  intro h
  apply hQ
  apply (gramOrderedLeadingInsert_sample_core_iff hk hn hn0 hq i P Q i).mp
  rw [hret,Quotient.sound hclose]
  exact h

theorem gramOrderedLeadingExtend_sample_not_core {q n : ℕ}
    (hq : 0 < q) (hn : 0 < n) (i : Fin q) (hi : 0 < i.val)
    (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration q)
    (hQ : ¬GramSampleIsCore Q i) (a : Fin (q+n)) (ha : a.val=i.val) :
    ¬GramSampleIsCore (gramOrderedLeadingExtend hq hn i P Q) a := by
  let j : Fin (q+n-n) := Fin.cast (Nat.add_sub_cancel q n).symm i
  let R := gramMinimalConfigurationLengthEquiv (Nat.add_sub_cancel q n).symm Q
  have hR : ¬GramSampleIsCore R j :=
    fun h => hQ ((gramSampleIsCore_lengthEquiv (Nat.add_sub_cancel q n).symm Q i).mp h)
  have h := gramOrderedLeadingInsert_start_not_core (by omega : 0 < q+n)
    (by omega : n ≤ q+n) hn (by omega : 0 < q+n-n) j P R hR
  have hs : gramOrderedLeadingStart (by omega : 0 < q+n) (by omega : n ≤ q+n) hn
      (by omega : 0 < q+n-n) j=a := by
    apply Fin.ext
    change (if i.val=0 then q+n-n else i.val)=a.val
    rw [ite_eq_right (by omega : ¬i.val=0)]
    exact ha.symm
  rw [hs] at h
  exact h

theorem gramOrderedTreeInsert_sample_not_core {q : ℕ}
    (hq : 0 < q) (i : Fin q) (hi : 0 < i.val) (n : ℕ) (P : GramRootedLeadingWord n)
    (Q : GramMinimalConfiguration q) (hQ : ¬GramSampleIsCore Q i)
    (a : Fin (q+n)) (ha : a.val=i.val) :
    ¬GramSampleIsCore (gramOrderedTreeInsert hq i n P Q) a := by
  cases n with
  | zero =>
    have he : a=i := Fin.ext ha
    subst a
    exact hQ
  | succ n => exact gramOrderedLeadingExtend_sample_not_core hq (by omega) i hi P Q hQ a ha

/-- The actual initial fresh sample is offcore for every independent unit,
including M0. This is an actual semantic stop test, not a flag oracle. -/
theorem gramOrderedUnitInsert_first_sample_not_core {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (C : GramCompleteOffcoreUnit n) (Q : GramMinimalConfiguration q)
    (hA : gramIntrinsicCoreAttachments Q.1=∅)
    (a : Fin (q+n)) (ha : a.val=i.val+1) :
    ¬GramSampleIsCore (gramOrderedUnitInsert hq i n C Q) a := by
  cases n with
  | zero => exact Empty.elim C
  | succ n =>
    let b : Fin (q+1) := ⟨i.val+1,by have := i.isLt;omega⟩
    have hf := gramOrderedFreshExtend_new_sample_not_core hq i C.1 Q hA
    let a' : Fin ((q+1)+n) := ⟨i.val+1,by have := i.isLt;omega⟩
    have ht := gramOrderedTreeInsert_sample_not_core (by omega : 0 < q+1) b
      (by change 0 < i.val+1;omega) n C.2 (gramOrderedFreshExtend hq i C.1 Q) hf a' rfl
    have hlen : (q+1)+n=q+(n+1) := by omega
    have he : Fin.cast hlen a'=a := Fin.ext ha.symm
    have hfinal : ¬GramSampleIsCore
        (gramMinimalConfigurationLengthEquiv hlen
          (gramOrderedTreeInsert (by omega : 0 < q+1) b n C.2
            (gramOrderedFreshExtend hq i C.1 Q))) (Fin.cast hlen a') :=
      fun h => ht ((gramSampleIsCore_lengthEquiv hlen _ a').mp h)
    rw [he] at hfinal
    exact hfinal

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_first_sample` -/

section

/-! # The actual initial sample distinguishes a corner from a complete unit

The stop condition is the actual intrinsic core predicate. Positive unit
lists begin at the genuine fresh offcore sample, while a pure M corner
begins in the old successor core sample. Thus the final cyclic source at
zero requires no special flag or oracle.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramGapCornerRecord (n : ℕ) (P : GramRootedLeadingWord n) :
    GramIndependentGapDecoration n := ⟨⟨0,by omega⟩,gramOrderedUnitListZeroEquiv.symm (),P⟩

theorem exists_gramGapCornerRecord {n : ℕ} (C : GramIndependentGapDecoration n)
    (hz : C.1.val=0) : ∃P : GramRootedLeadingWord n,C=gramGapCornerRecord n P := by
  rcases C with ⟨⟨v,hv⟩,L,P⟩
  change v=0 at hz
  subst v
  have hL : L=gramOrderedUnitListZeroEquiv.symm () :=
    gramOrderedUnitListZeroEquiv.injective (Subsingleton.elim _ _)
  subst L
  exact ⟨P,rfl⟩

theorem gramOrderedGapInsert_corner {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (P : GramRootedLeadingWord n) (Q : GramMinimalConfiguration q) :
    gramOrderedGapInsert hq i n (gramGapCornerRecord n P) Q=
      gramOrderedTreeInsert hq (nextIndex i) n P Q := by
  change gramMinimalConfigurationLengthEquiv (by omega : (q+n)+0=q+n)
    (gramOrderedUnitListInsert 0 (by omega : 0 < q+n)
      (Fin.castLE (by omega : q ≤ q+n) i) (gramOrderedUnitListZeroEquiv.symm ())
      (gramOrderedTreeInsert hq (nextIndex i) n P Q))=
        gramOrderedTreeInsert hq (nextIndex i) n P Q
  rw [gramOrderedUnitListInsert]
  rfl

private theorem gapFirst_empty_cast {k l : ℕ} (h : k=l)
    (Q : GramMinimalConfiguration k) (hA : gramIntrinsicCoreAttachments Q.1=∅) :
    gramIntrinsicCoreAttachments (gramMinimalConfigurationLengthEquiv h Q).1=∅ := by
  cases h
  exact hA

private theorem gapFirst_tree_empty {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (P : GramRootedLeadingWord n) (Q : GramMinimalConfiguration q)
    (hA : gramIntrinsicCoreAttachments Q.1=∅) :
    gramIntrinsicCoreAttachments (gramOrderedTreeInsert hq i n P Q).1=∅ := by
  cases n with
  | zero => exact hA
  | succ n =>
    change GramZeroDefectSlice (n+1) at P
    change gramIntrinsicCoreAttachments (gramOrderedLeadingExtend hq (by omega) i P Q).1=∅
    unfold gramOrderedLeadingExtend
    apply Finset.card_eq_zero.mp
    rw [gramOrderedLeadingInsert_attachment_card]
    exact Finset.card_eq_zero.mpr (gapFirst_empty_cast _ Q hA)

private theorem gapFirst_fresh_empty {q : ℕ} (hq : 0 < q) (i : Fin q)
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration q)
    (hA : gramIntrinsicCoreAttachments Q.1=∅) :
    gramIntrinsicCoreAttachments (gramOrderedFreshExtend hq i π Q).1=∅ := by
  cases q with
  | zero => omega
  | succ q => exact gramOrderedFreshInsert_attachment_empty i π Q hA

private theorem gapFirst_unit_empty {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (C : GramCompleteOffcoreUnit n) (Q : GramMinimalConfiguration q)
    (hA : gramIntrinsicCoreAttachments Q.1=∅) :
    gramIntrinsicCoreAttachments (gramOrderedUnitInsert hq i n C Q).1=∅ := by
  cases n with
  | zero => exact Empty.elim C
  | succ n =>
    rw [gramOrderedUnitInsert]
    apply gapFirst_empty_cast
    apply gapFirst_tree_empty
    exact gapFirst_fresh_empty hq i C.1 Q hA

private theorem gapFirst_list_empty (n : ℕ) {q : ℕ} (hq : 0 < q) (i : Fin q)
    (C : GramOrderedOffcoreUnitList n) (Q : GramMinimalConfiguration q)
    (hA : gramIntrinsicCoreAttachments Q.1=∅) :
    gramIntrinsicCoreAttachments (gramOrderedUnitListInsert n hq i C Q).1=∅ := by
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero =>
      rw [gramOrderedUnitListInsert]
      exact hA
    | succ n =>
      rw [gramOrderedUnitListInsert]
      apply gapFirst_empty_cast
      apply gapFirst_unit_empty
      exact ih (n-(gramOrderedUnitListSuccEquiv n C).1.val) (by omega) _

theorem gramOrderedGapInsert_attachments_empty {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q)
    (hA : gramIntrinsicCoreAttachments Q.1=∅) :
    gramIntrinsicCoreAttachments (gramOrderedGapInsert hq i n C Q).1=∅ := by
  unfold gramOrderedGapInsert
  apply gapFirst_empty_cast
  apply gapFirst_list_empty
  exact gapFirst_tree_empty hq (nextIndex i) _ _ Q hA

theorem gapFirst_leading_start_core {k n : ℕ} (hk : 0 < k) (hn : n ≤ k)
    (hn0 : 0 < n) (hq : 0 < k-n) (i : Fin (k-n)) (P : GramZeroDefectSlice n)
    (Q : GramMinimalConfiguration (k-n)) (hQ : GramSampleIsCore Q i) :
    GramSampleIsCore (gramOrderedLeadingInsert hk hn hn0 hq i P Q)
      (gramOrderedLeadingStart hk hn hn0 hq i) := by
  let a := gramOrderedLeadingStart hk hn hn0 hq i
  let R := gramMinimalConfigurationReindex Q (finCycle i) (finCycle_nextIndex i)
  have hz : (finCycle i).symm i=(⟨0,hq⟩ : Fin (k-n)) := by
    apply (finCycle i).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change i.val=(0+i.val)%(k-n)
    simp only [Nat.zero_add,Nat.mod_eq_of_lt i.isLt]
  have hret : gramOrderedLeadingRetainedEdge hk hn hn0 hq i i=
      gramChronologicalEdgeAt hk a n := by
    change gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n)
      (((finCycle i).symm i).val)=gramChronologicalEdgeAt hk a n
    rw [hz]
    exact gramChronologicalEdgeAt_zero hk _
  have hclose : (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1.sample.r
      (gramChronologicalEdgeAt hk a n) a :=
    gramClosedIntervalGlue_root_connected_of_zero_deficit hk a hn hn0 P.val.1 P.val.2.val
      P.property (gramMinimalConfigurationRaw R)
  have hc := (gramOrderedLeadingInsert_sample_core_iff hk hn hn0 hq i P Q i).mpr hQ
  rw [hret,Quotient.sound hclose] at hc
  exact hc

theorem gapFirst_corner_core {q n : ℕ} (hq : 0 < q) (hn : 0 < n) (i : Fin q)
    (P : GramRootedLeadingWord n) (Q : GramMinimalConfiguration q)
    (hnext : nextIndex i∈gramIntrinsicCoreSourcePorts Q.1)
    (a : Fin (q+n)) (ha : a.val=i.val+1) :
    GramSampleIsCore (gramOrderedTreeInsert hq (nextIndex i) n P Q) a := by
  cases n with
  | zero => omega
  | succ n =>
    let j : Fin (q+(n+1)-(n+1)) := Fin.cast (Nat.add_sub_cancel q (n+1)).symm (nextIndex i)
    let R := gramMinimalConfigurationLengthEquiv (Nat.add_sub_cancel q (n+1)).symm Q
    have hR : GramSampleIsCore R j :=
      (gramSampleIsCore_lengthEquiv (Nat.add_sub_cancel q (n+1)).symm Q (nextIndex i)).mpr
        (((mem_gramIntrinsicCoreSourcePorts Q.1 _).mp hnext).1)
    have hc := gapFirst_leading_start_core (by omega : 0 < q+(n+1))
      (by omega : n+1 ≤ q+(n+1)) (by omega : 0 < n+1)
      (by omega : 0 < q+(n+1)-(n+1)) j P R hR
    have hs : gramOrderedLeadingStart (by omega : 0 < q+(n+1))
        (by omega : n+1 ≤ q+(n+1)) (by omega : 0 < n+1)
        (by omega : 0 < q+(n+1)-(n+1)) j=a := by
      apply Fin.ext
      change (if (nextIndex i).val=0 then q+(n+1)-(n+1) else (nextIndex i).val)=a.val
      rw [Nat.add_sub_cancel]
      change (if (i.val+1)%q=0 then q else (i.val+1)%q)=a.val
      by_cases ht : i.val+1 < q
      · rw [Nat.mod_eq_of_lt ht,ite_eq_right (by omega : ¬i.val+1=0)]
        exact ha.symm
      · have he : i.val+1=q := by have := i.isLt;omega
        rw [he,Nat.mod_self,ite_eq_left rfl]
        omega
    rw [hs] at hc
    exact hc

theorem gapFirst_record_transport {s t q : ℕ} (h : s=t)
    (hq : 0 < q) (i : Fin q) (C : GramIndependentGapDecoration s)
    (Q : GramMinimalConfiguration q) :
    gramOrderedGapInsert hq i t (Equiv.cast (congrArg GramIndependentGapDecoration h) C) Q=
      gramMinimalConfigurationLengthEquiv (congrArg (fun n : ℕ => q+n) h)
        (gramOrderedGapInsert hq i s C Q) := by
  cases h
  rfl

/-- The actual semantic stop test of the chronological decoder. -/
theorem gramOrderedGapInsert_first_sample_core_iff {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (hn : 0 < n) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q)
    (hA : gramIntrinsicCoreAttachments Q.1=∅)
    (hnext : nextIndex i∈gramIntrinsicCoreSourcePorts Q.1)
    (a : Fin (q+n)) (ha : a.val=i.val+1) :
    GramSampleIsCore (gramOrderedGapInsert hq i n C Q) a ↔ C.1.val=0 := by
  constructor
  · intro hc
    by_contra hz
    obtain ⟨h,t,hlen,U,D,hC⟩ := exists_gramIndependentGapPrepend C (Nat.pos_of_ne_zero hz)
    have hdecoded : gramOrderedGapInsert hq i n C Q=
        gramMinimalConfigurationLengthEquiv (by omega : (q+t)+(h+1)=q+n)
          (gramOrderedUnitInsert (by omega) (Fin.castLE (by omega : q ≤ q+t) i)
            (h+1) U (gramOrderedGapInsert hq i t D Q)) := by
      rw [hC,gapFirst_record_transport,gramOrderedGapInsert_prepend,
        gramMinimalConfigurationLengthEquiv_trans]
      exact hlen
    let a' : Fin ((q+t)+(h+1)) := ⟨i.val+1,by have := i.isLt;omega⟩
    have hu := gramOrderedUnitInsert_first_sample_not_core (by omega : 0 < q+t)
      (Fin.castLE (by omega : q ≤ q+t) i) (h+1) U (gramOrderedGapInsert hq i t D Q)
      (gramOrderedGapInsert_attachments_empty hq i t D Q hA) a' rfl
    have hlen' : (q+t)+(h+1)=q+n := by omega
    have he : Fin.cast hlen' a'=a := Fin.ext ha.symm
    rw [hdecoded,←he] at hc
    exact hu ((gramSampleIsCore_lengthEquiv hlen' _ a').mp hc)
  · intro hz
    obtain ⟨P,rfl⟩ := exists_gramGapCornerRecord C hz
    rw [gramOrderedGapInsert_corner]
    exact gapFirst_corner_core hq hn i P Q hnext a ha

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_injective` -/

section

/-! # Faithfulness of the actual independent source-gap decoder

The actual initial sample determines whether the record is a corner or
starts with a complete unit. In the latter case its genuine sample fiber
recovers the first unit length. Original UnitInsert faithfulness and a
strictly shorter gap then recover every local factor and the old minimum.
No global decoder, graph-count, or desired reconstruction is a premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- Both independent local data and the entire genuine exterior are
recovered at an actual adjacent source boundary. The final cyclic gap is
included: the semantic core test does not replace root zero by an upper
bound on positive positions. -/
theorem gramOrderedGapInsert_injective_at_source {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (C D : GramIndependentGapDecoration n)
    (Q R : GramMinimalConfiguration q)
    (hAQ : gramIntrinsicCoreAttachments Q.1=∅)
    (hAR : gramIntrinsicCoreAttachments R.1=∅)
    (hiQ : i∈gramIntrinsicCoreSourcePorts Q.1)
    (hnQ : OriginalEstimatesProof.nextIndex i∈gramIntrinsicCoreSourcePorts Q.1)
    (hiR : i∈gramIntrinsicCoreSourcePorts R.1)
    (hnR : OriginalEstimatesProof.nextIndex i∈gramIntrinsicCoreSourcePorts R.1)
    (he : gramOrderedGapInsert hq i n C Q=gramOrderedGapInsert hq i n D R) :
    C=D ∧ Q=R := by
  have go (N : ℕ) : ∀(C D : GramIndependentGapDecoration N)
      (Q R : GramMinimalConfiguration q),
      gramIntrinsicCoreAttachments Q.1=∅ → gramIntrinsicCoreAttachments R.1=∅ →
      i∈gramIntrinsicCoreSourcePorts Q.1 →
      OriginalEstimatesProof.nextIndex i∈gramIntrinsicCoreSourcePorts Q.1 →
      i∈gramIntrinsicCoreSourcePorts R.1 →
      OriginalEstimatesProof.nextIndex i∈gramIntrinsicCoreSourcePorts R.1 →
      gramOrderedGapInsert hq i N C Q=gramOrderedGapInsert hq i N D R → C=D ∧ Q=R := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro C D Q R hAQ hAR hiQ hnQ hiR hnR he
      have hz : C.1.val=0 ↔ D.1.val=0 := by
        by_cases hN : N=0
        · have hc := C.1.isLt
          have hd := D.1.isLt
          constructor <;> intro _ <;> omega
        · have hN0 : 0 < N := Nat.pos_of_ne_zero hN
          let a : Fin (q+N) := ⟨i.val+1,by have := i.isLt;omega⟩
          have hc := gramOrderedGapInsert_first_sample_core_iff hq i N hN0 C Q hAQ hnQ a rfl
          have hd := gramOrderedGapInsert_first_sample_core_iff hq i N hN0 D R hAR hnR a rfl
          have hp : GramSampleIsCore (gramOrderedGapInsert hq i N C Q) a ↔
              GramSampleIsCore (gramOrderedGapInsert hq i N D R) a := by rw [he]
          exact hc.symm.trans (hp.trans hd)
      by_cases hC0 : C.1.val=0
      · obtain ⟨P,hC⟩ := exists_gramGapCornerRecord C hC0
        obtain ⟨S,hD⟩ := exists_gramGapCornerRecord D (hz.mp hC0)
        rw [hC,hD,gramOrderedGapInsert_corner,gramOrderedGapInsert_corner] at he
        have hp : (P,Q)=(S,R) := by
          apply gramOrderedTreeInsert_injective hq (OriginalEstimatesProof.nextIndex i) N
          exact he
        have hP : P=S := congrArg (fun Z : GramRootedLeadingWord N × GramMinimalConfiguration q => Z.1) hp
        have hQ : Q=R := congrArg (fun Z : GramRootedLeadingWord N × GramMinimalConfiguration q => Z.2) hp
        constructor
        · rw [hC,hD,hP]
        · exact hQ
      · have hD0 : D.1.val≠0 := by intro h;exact hC0 (hz.mpr h)
        obtain ⟨h,t,hlen,U,TC,hC⟩ := exists_gramIndependentGapPrepend C (Nat.pos_of_ne_zero hC0)
        obtain ⟨l,s,hlen',V,TD,hD⟩ := exists_gramIndependentGapPrepend D (Nat.pos_of_ne_zero hD0)
        let A := gramOrderedGapInsert hq i t TC Q
        let B := gramOrderedGapInsert hq i s TD R
        let j : Fin (q+t) := Fin.castLE (by omega : q ≤ q+t) i
        let j' : Fin (q+s) := Fin.castLE (by omega : q ≤ q+s) i
        have hleft : gramOrderedGapInsert hq i N C Q=
            gramMinimalConfigurationLengthEquiv (by omega : (q+t)+(h+1)=q+N)
              (gramOrderedUnitInsert (by omega) j (h+1) U A) := by
          rw [hC,gapFirst_record_transport,gramOrderedGapInsert_prepend,
            gramMinimalConfigurationLengthEquiv_trans]
          exact hlen
        have hright : gramOrderedGapInsert hq i N D R=
            gramMinimalConfigurationLengthEquiv (by omega : (q+s)+(l+1)=q+N)
              (gramOrderedUnitInsert (by omega) j' (l+1) V B) := by
          rw [hD,gapFirst_record_transport,gramOrderedGapInsert_prepend,
            gramMinimalConfigurationLengthEquiv_trans]
          exact hlen'
        rw [hleft,hright] at he
        have hunitlen : (q+t)+(h+1)=(q+s)+(l+1) := by omega
        have hu : gramMinimalConfigurationLengthEquiv hunitlen
            (gramOrderedUnitInsert (by omega : 0 < q+t) j (h+1) U A)=
              gramOrderedUnitInsert (by omega : 0 < q+s) j' (l+1) V B := by
          apply (gramMinimalConfigurationLengthEquiv (by omega : (q+s)+(l+1)=q+N)).injective
          rw [gramMinimalConfigurationLengthEquiv_trans]
          exact he
        have hm := gramOrderedUnitInsert_length_unique (by omega : 0 < q+t)
          (by omega : 0 < q+s) j j' rfl U V A B hunitlen hu
        have hhl : h=l := by omega
        subst l
        have hts : t=s := by omega
        subst s
        have hu' : gramOrderedUnitInsert (by omega : 0 < q+t) j (h+1) U A=
            gramOrderedUnitInsert (by omega : 0 < q+t) j' (h+1) V B := hu
        have hp : (U,A)=(V,B) := by
          apply gramOrderedUnitInsert_injective (by omega : 0 < q+t) j (h+1)
          exact hu'
        have hU : U=V := congrArg (fun Z : GramCompleteOffcoreUnit (h+1) × GramMinimalConfiguration (q+t) => Z.1) hp
        have htail : A=B := congrArg (fun Z : GramCompleteOffcoreUnit (h+1) × GramMinimalConfiguration (q+t) => Z.2) hp
        obtain ⟨hT,hQ⟩ := ih t (by omega) TC TD Q R hAQ hAR hiQ hnQ hiR hnR htail
        constructor
        · rw [hC,hD,hU,hT]
        · exact hQ
  exact go n C D Q R hAQ hAR hiQ hnQ hiR hnR he

end EllipsoidFitting.Graph.CompressedLiftGram

end
