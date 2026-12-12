import graph.offdiag.gram.ordered.gap_injective
import graph.offdiag.gram.ordered.decoration_covered_transport
import graph.offdiag.gram.ordered.whole_sample_erasure

/-!
# Covered gap

This module collects the following parts, each in its own section:

- `covered_gap_stop`: Actual clean-source semantic gap stopping with arbitrary marks
- `covered_gap_injective`: Joint faithfulness of admissible marked original source gaps
-/

/-! ## `covered_gap_stop` -/

section

/-! # Actual clean-source semantic gap stopping with arbitrary marks

A genuine covered selected OLD edge supplies the clean fresh leaf.
Reflected selected coverage propagates that hypothesis through every
actual decoded tail. No empty-attachment hypothesis is needed, including
the final cyclic gap whose successor is the original root zero.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- The two actual ordered cyclic charts retain the genuine clean fresh
sample, whose vertex is outside the intrinsic bridge core. -/
theorem gramOrderedFreshInsert_new_sample_not_core_of_covered {n : ℕ}
    (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1))
    (hcovered : i∈gramIntrinsicCoveredEdges Q.1) :
    ¬GramSampleIsCore (gramOrderedFreshInsert i π Q) (gramOrderedFreshPosition i) := by
  let e := finCycle (gramOrderedFreshOldStart i)
  let f := finCycle (gramOrderedFreshParentStart i)
  let R := gramMinimalConfigurationReindex Q e (finCycle_nextIndex (gramOrderedFreshOldStart i))
  let F := gramFreshSingletonConfiguration n (π,R)
  obtain ⟨B,hB⟩ := exists_gramOrderedFreshRotatedCleanBlock_of_covered i Q hcovered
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

theorem gramOrderedFreshExtend_new_sample_not_core_of_covered {q : ℕ}
    (hq : 0 < q) (i : Fin q) (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration q)
    (hcovered : i∈gramIntrinsicCoveredEdges Q.1) :
    ¬GramSampleIsCore (gramOrderedFreshExtend hq i π Q)
      (⟨i.val+1,by have := i.isLt;omega⟩ : Fin (q+1)) := by
  cases q with
  | zero => omega
  | succ q => exact gramOrderedFreshInsert_new_sample_not_core_of_covered i π Q hcovered

/-- The actual initial fresh sample is offcore for every independent unit,
including M0. This is an actual semantic stop test, not a flag oracle. -/
theorem gramOrderedUnitInsert_first_sample_not_core_of_covered {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (C : GramCompleteOffcoreUnit n) (Q : GramMinimalConfiguration q)
    (hcovered : i∈gramIntrinsicCoveredEdges Q.1)
    (a : Fin (q+n)) (ha : a.val=i.val+1) :
    ¬GramSampleIsCore (gramOrderedUnitInsert hq i n C Q) a := by
  cases n with
  | zero => exact Empty.elim C
  | succ n =>
    let b : Fin (q+1) := ⟨i.val+1,by have := i.isLt;omega⟩
    have hf := gramOrderedFreshExtend_new_sample_not_core_of_covered hq i C.1 Q hcovered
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

/-- The actual semantic stop test of the chronological decoder. -/
theorem gramOrderedGapInsert_first_sample_core_iff_of_covered {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (hn : 0 < n) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q)
    (hcovered : i∈gramIntrinsicCoveredEdges Q.1)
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
    have hu := gramOrderedUnitInsert_first_sample_not_core_of_covered (by omega : 0 < q+t)
      (Fin.castLE (by omega : q ≤ q+t) i) (h+1) U (gramOrderedGapInsert hq i t D Q)
      ((gramOrderedGapInsert_selected_covered_iff hq i t D Q).mpr hcovered) a' rfl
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

/-! ## `covered_gap_injective` -/

section

/-! # Joint faithfulness of admissible marked original source gaps

Actual selected OLD coverage suffices for the clean-source semantic stop
proof, even with arbitrary enriched attachments. The unrestricted
corner-only branch is recovered by genuine TreeInsert joint injection.
Code admissibility means precisely clean source OR an empty unit list;
no global family, decoder, or desired counting theorem is a premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- Both independent local data and the entire genuine exterior are
recovered at an actual adjacent source boundary. The final cyclic gap is
included: the semantic core test does not replace root zero by an upper
bound on positive positions. -/
theorem gramOrderedGapInsert_injective_at_covered_source {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (C D : GramIndependentGapDecoration n)
    (Q R : GramMinimalConfiguration q)
    (hCQ : i∈gramIntrinsicCoveredEdges Q.1)
    (hCR : i∈gramIntrinsicCoveredEdges R.1)
    (hiQ : i∈gramIntrinsicCoreSourcePorts Q.1)
    (hnQ : OriginalEstimatesProof.nextIndex i∈gramIntrinsicCoreSourcePorts Q.1)
    (hiR : i∈gramIntrinsicCoreSourcePorts R.1)
    (hnR : OriginalEstimatesProof.nextIndex i∈gramIntrinsicCoreSourcePorts R.1)
    (he : gramOrderedGapInsert hq i n C Q=gramOrderedGapInsert hq i n D R) :
    C=D ∧ Q=R := by
  have go (N : ℕ) : ∀(C D : GramIndependentGapDecoration N)
      (Q R : GramMinimalConfiguration q),
      i∈gramIntrinsicCoveredEdges Q.1 → i∈gramIntrinsicCoveredEdges R.1 →
      i∈gramIntrinsicCoreSourcePorts Q.1 →
      OriginalEstimatesProof.nextIndex i∈gramIntrinsicCoreSourcePorts Q.1 →
      i∈gramIntrinsicCoreSourcePorts R.1 →
      OriginalEstimatesProof.nextIndex i∈gramIntrinsicCoreSourcePorts R.1 →
      gramOrderedGapInsert hq i N C Q=gramOrderedGapInsert hq i N D R → C=D ∧ Q=R := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro C D Q R hCQ hCR hiQ hnQ hiR hnR he
      have hz : C.1.val=0 ↔ D.1.val=0 := by
        by_cases hN : N=0
        · have hc := C.1.isLt
          have hd := D.1.isLt
          constructor <;> intro _ <;> omega
        · have hN0 : 0 < N := Nat.pos_of_ne_zero hN
          let a : Fin (q+N) := ⟨i.val+1,by have := i.isLt;omega⟩
          have hc := gramOrderedGapInsert_first_sample_core_iff_of_covered hq i N hN0 C Q hCQ hnQ a rfl
          have hd := gramOrderedGapInsert_first_sample_core_iff_of_covered hq i N hN0 D R hCR hnR a rfl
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
        obtain ⟨hT,hQ⟩ := ih t (by omega) TC TD Q R hCQ hCR hiQ hnQ hiR hnR htail
        constructor
        · rw [hC,hD,hU,hT]
        · exact hQ
  exact go n C D Q R hCQ hCR hiQ hnQ hiR hnR he

/-- True decoder admissibility, rather than an empty-attachment condition.
The actual selected original edge reflects its covered status in the
output, so the two inputs share the same clean/dirty case. -/
theorem gramOrderedGapInsert_injective_at_admissible_source {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (C D : GramIndependentGapDecoration n) (Q R : GramMinimalConfiguration q)
    (hC : C.1.val=0 ∨ i∈gramIntrinsicCoveredEdges Q.1)
    (hD : D.1.val=0 ∨ i∈gramIntrinsicCoveredEdges R.1)
    (hiQ : i∈gramIntrinsicCoreSourcePorts Q.1)
    (hnQ : OriginalEstimatesProof.nextIndex i∈gramIntrinsicCoreSourcePorts Q.1)
    (hiR : i∈gramIntrinsicCoreSourcePorts R.1)
    (hnR : OriginalEstimatesProof.nextIndex i∈gramIntrinsicCoreSourcePorts R.1)
    (he : gramOrderedGapInsert hq i n C Q=gramOrderedGapInsert hq i n D R) :
    C=D ∧ Q=R := by
  have hstatus : i∈gramIntrinsicCoveredEdges Q.1 ↔ i∈gramIntrinsicCoveredEdges R.1 := by
    have hQ := gramOrderedGapInsert_selected_covered_iff hq i n C Q
    have hR := gramOrderedGapInsert_selected_covered_iff hq i n D R
    have hout : Fin.castLE (by omega : q ≤ q+n) i∈gramIntrinsicCoveredEdges (gramOrderedGapInsert hq i n C Q).1 ↔
        Fin.castLE (by omega : q ≤ q+n) i∈gramIntrinsicCoveredEdges (gramOrderedGapInsert hq i n D R).1 := by rw [he]
    exact hQ.symm.trans (hout.trans hR)
  by_cases hQ : i∈gramIntrinsicCoveredEdges Q.1
  · exact gramOrderedGapInsert_injective_at_covered_source hq i n C D Q R hQ (hstatus.mp hQ)
      hiQ hnQ hiR hnR he
  · have hR : i∉gramIntrinsicCoveredEdges R.1 := fun h => hQ (hstatus.mpr h)
    obtain ⟨P,hCP⟩ := exists_gramGapCornerRecord C (hC.resolve_right hQ)
    obtain ⟨S,hDS⟩ := exists_gramGapCornerRecord D (hD.resolve_right hR)
    rw [hCP,hDS,gramOrderedGapInsert_corner,gramOrderedGapInsert_corner] at he
    have hp : (P,Q)=(S,R) := by
      apply gramOrderedTreeInsert_injective hq (OriginalEstimatesProof.nextIndex i) n
      exact he
    have hP : P=S := congrArg (fun Z : GramRootedLeadingWord n × GramMinimalConfiguration q => Z.1) hp
    have hQR : Q=R := congrArg (fun Z : GramRootedLeadingWord n × GramMinimalConfiguration q => Z.2) hp
    constructor
    · rw [hCP,hDS,hP]
    · exact hQR

end EllipsoidFitting.Graph.CompressedLiftGram

end
