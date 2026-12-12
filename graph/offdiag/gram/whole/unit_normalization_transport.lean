import graph.offdiag.gram.glued.core_source_ports
import graph.offdiag.gram.whole.sample_unit_weight
import graph.offdiag.gram.one_edge_loop_weight
import graph.offdiag.gram.core.source
import graph.offdiag.gram.original.singleton_mark_transport
import graph.offdiag.gram.glued.intrinsic_tagged_ports

/-!
# Unit normalization transport

This module collects the following parts, each in its own section:

- `sample_core_source_ports`: Actual whole-sample erasure preserves the outgoing core root marks
- `sample_source_ports_uniform`: Uniform actual source-port transport, including M0
- `sample_normalization_step`: A genuine whole-sample erasure is a rooted reconstruction step
- `unit_normalization_transport`: Exact normalization transport for a complete offcore sample unit
-/

/-! ## `sample_core_source_ports` -/

section

/-! # Actual whole-sample erasure preserves the outgoing core root marks

The exterior is the restriction of the same original matching. Its
source-port set maps bijectively to the original set by the outgoing
literal chronological edge embedding.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0< k) (a : Fin k)
variable (B : GramIntrinsicDamagedBlock p)
variable (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr B) (.inl (Quotient.mk p.sample a)))
variable (hB : GramIntrinsicBridgeCore p (.inr B))
variable (hS : ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
variable (I : GramWholeOffcoreSampleInterval p hk a B) (hn0 : 0< I.length)
include hmin hn0

theorem GramWholeOffcoreSampleInterval.coreSourcePorts_eq_image :
    gramIntrinsicCoreSourcePorts p=
      (gramIntrinsicCoreSourcePorts (gramMinimalPattern
        (I.exteriorPairing p W hk a B hBS hB hS))).image
          (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk I.start I.length)
            (Nat.sub_le k I.length)) := by
  have hδ := I.zero_deficit p W hk a B hBS hB hS hn0
  have hq : 0< k-I.length := by have hh := I.length_lt;omega
  have h := gramGluedCoreSourcePorts_eq_image hk I.start (Nat.le_of_lt I.length_lt) hn0 hq
    (gramLocalClosedPattern p hk I.start (Nat.le_of_lt I.length_lt))
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length))
    (I.pairing p W hk a B hBS hB hS) (I.exteriorPairing p W hk a B hBS hB hS) hδ
  rw [I.rebuild_pattern p W hmin hk a B hBS hB hS] at h
  exact h

theorem GramWholeOffcoreSampleInterval.coreSourcePorts_card :
    (gramIntrinsicCoreSourcePorts p).card=
      (gramIntrinsicCoreSourcePorts (gramMinimalPattern
        (I.exteriorPairing p W hk a B hBS hB hS))).card := by
  rw [I.coreSourcePorts_eq_image p W hmin hk a B hBS hB hS hn0]
  exact Finset.card_image_of_injective _
    (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length)).injective

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `sample_source_ports_uniform` -/

section

/-! # Uniform actual source-port transport, including M0

The positive case is a true leading tree graft. At zero length the
exterior is a full cyclic reindex of the same original minimum, so no
zero-length sample quotient or leading-block argument is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k n : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0< k) (a : Fin k)
variable (hn : n≤ k) (hq : 0< k-n)
variable (hclose : p.sample.r (gramChronologicalEdgeAt hk a n) a)
variable (hclosed : GramLocalIntervalMateClosed hk a hn W.val)

include hmin hq in
 theorem gramLocalExteriorPairing_empty_coreSourcePorts_eq_image (hzero : n=0) :
    gramIntrinsicCoreSourcePorts p=
      (gramIntrinsicCoreSourcePorts (gramMinimalPattern
        (gramLocalExteriorPairing p W hk a hn hclose hclosed))).image
          (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)) := by
  rw [gramLocalExteriorPairing_minimal_all p W hmin hk a hn hq hclose hclosed]
  subst n
  simp only [gramChronologicalEdgeAt_zero,Nat.sub_zero]
  rw [gramLocalClosedPattern_full_reindex p hk a]
  ext i
  constructor
  · intro hi
    refine Finset.mem_image.mpr ⟨(finCycle a).symm i,?_,?_⟩
    · apply (gramIntrinsicCoreSourcePorts_cyclic_mem p W (finCycle a) (finCycle_nextIndex a) _).mpr
      simpa only [Equiv.apply_symm_apply] using hi
    · rw [gramLocalCyclicEdge_full,Equiv.apply_symm_apply]
  · intro hi
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hi
    have hs := (gramIntrinsicCoreSourcePorts_cyclic_mem p W (finCycle a) (finCycle_nextIndex a) j).mp hj
    have he' : finCycle a j=i := by simpa only [gramLocalCyclicEdge_full] using he
    exact he' ▸ hs

end

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0< k) (a : Fin k)
variable (B : GramIntrinsicDamagedBlock p)
variable (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr B) (.inl (Quotient.mk p.sample a)))
variable (hB : GramIntrinsicBridgeCore p (.inr B))
variable (hS : ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
variable (I : GramWholeOffcoreSampleInterval p hk a B)

include hmin in
 theorem GramWholeOffcoreSampleInterval.coreSourcePorts_eq_image_all :
    gramIntrinsicCoreSourcePorts p=
      (gramIntrinsicCoreSourcePorts (gramMinimalPattern
        (I.exteriorPairing p W hk a B hBS hB hS))).image
          (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk I.start I.length)
            (Nat.sub_le k I.length)) := by
  by_cases hn0 : 0< I.length
  · exact I.coreSourcePorts_eq_image p W hmin hk a B hBS hB hS hn0
  · have hz : I.length=0 := by omega
    exact gramLocalExteriorPairing_empty_coreSourcePorts_eq_image p W hmin hk I.start
      (Nat.le_of_lt I.length_lt) (Nat.sub_pos_of_lt I.length_lt) I.closes
      (I.mate_closed p W hk a B hBS hB hS) hz

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `sample_normalization_step` -/

section

/-! # A genuine whole-sample erasure is a rooted reconstruction step

The exterior root is the actual preimage of the retained outgoing source
port. A record stores only the removed local matching and the literal
interval descriptor. Exact raw reconstruction uses the original mate
restriction; no parent matching or proposed global decoder is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0< k) (a : Fin k)
variable (B : GramIntrinsicDamagedBlock p)
variable (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr B) (.inl (Quotient.mk p.sample a)))
variable (hB : GramIntrinsicBridgeCore p (.inr B))
variable (hS : ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
variable (I : GramWholeOffcoreSampleInterval p hk a B)
include hmin

local notation "V" => I.exteriorPairing p W hk a B hBS hB hS
local notation "ι" => gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk I.start I.length)
  (Nat.sub_le k I.length)

private theorem exterior_source_root_exists (i : Fin k)
    (hi : i∈gramIntrinsicCoreSourcePorts p) :
    ∃ j : Fin (k-I.length),j∈gramIntrinsicCoreSourcePorts (gramMinimalPattern V) ∧ ι j=i := by
  have him := hi
  rw [I.coreSourcePorts_eq_image_all p W hmin hk a B hBS hB hS] at him
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp him
  exact ⟨j,hj,he⟩

noncomputable def GramWholeOffcoreSampleInterval.exteriorSourceRoot
    (i : Fin k) (hi : i∈gramIntrinsicCoreSourcePorts p) : Fin (k-I.length) :=
  Classical.choose (exterior_source_root_exists p W hmin hk a B hBS hB hS I i hi)

theorem GramWholeOffcoreSampleInterval.exteriorSourceRoot_spec
    (i : Fin k) (hi : i∈gramIntrinsicCoreSourcePorts p) :
    I.exteriorSourceRoot p W hmin hk a B hBS hB hS i hi∈
      gramIntrinsicCoreSourcePorts (gramMinimalPattern V) ∧
      ι (I.exteriorSourceRoot p W hmin hk a B hBS hB hS i hi)=i :=
  Classical.choose_spec (exterior_source_root_exists p W hmin hk a B hBS hB hS I i hi)

theorem GramWholeOffcoreSampleInterval.exteriorSourceRoot_unique
    (i : Fin k) (hi : i∈gramIntrinsicCoreSourcePorts p) (j : Fin (k-I.length))
    (hj : ι j=i) : j=I.exteriorSourceRoot p W hmin hk a B hBS hB hS i hi := by
  apply (ι).injective
  exact hj.trans (I.exteriorSourceRoot_spec p W hmin hk a B hBS hB hS i hi).2.symm

noncomputable def GramWholeOffcoreSampleInterval.rootedExterior
    (i : Fin k) (hi : i∈gramIntrinsicCoreSourcePorts p) :
    GramCoreSourceRootedConfiguration (k-I.length) :=
  ⟨⟨gramMinimalPattern V,gramMinimalPairing V,rfl⟩,
    ⟨I.exteriorSourceRoot p W hmin hk a B hBS hB hS i hi,
      (I.exteriorSourceRoot_spec p W hmin hk a B hBS hB hS i hi).1⟩⟩

variable (hn0 : 0< I.length)
include hn0

noncomputable def GramWholeOffcoreSampleInterval.prependNormalizationCode
    (child : GramCoreSourceNormalizationCode (k-I.length)) : GramCoreSourceNormalizationCode k :=
  let _hminimum := hmin
  .leading hk I.start (Nat.le_of_lt I.length_lt) hn0
    (by have hh := I.length_lt;omega) (I.pairing p W hk a B hBS hB hS).val child

/-- This is the actual induction step for a normalized exterior: the
same original parent mate and the same outgoing root port are restored. -/
theorem GramWholeOffcoreSampleInterval.prependNormalizationCode_decode
    (i : Fin k) (hi : i∈gramIntrinsicCoreSourcePorts p)
    (child : GramCoreSourceNormalizationCode (k-I.length))
    (hchild : child.decode=gramCoreSourceRootedRaw
      (I.rootedExterior p W hmin hk a B hBS hB hS i hi)) :
    (I.prependNormalizationCode p W hmin hk a B hBS hB hS hn0 child).decode=(W.val,i) := by
  have hraw : child.decodeRaw=(V).val := congrArg Prod.fst hchild
  have hroot : child.decodeRoot=I.exteriorSourceRoot p W hmin hk a B hBS hB hS i hi :=
    congrArg Prod.snd hchild
  apply Prod.ext
  · change gramClosedIntervalGlue hk I.start (Nat.le_of_lt I.length_lt)
      (I.pairing p W hk a B hBS hB hS).val child.decodeRaw=W.val
    rw [hraw]
    exact I.rebuild_raw p W hk a B hBS hB hS
  · change ι child.decodeRoot=i
    rw [hroot]
    exact (I.exteriorSourceRoot_spec p W hmin hk a B hBS hB hS i hi).2

theorem GramWholeOffcoreSampleInterval.normalization_remainder_lt : k-I.length< k := by
  have hh := I.length_lt
  omega

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `unit_normalization_transport` -/

section

/-! # Exact normalization transport for a complete offcore sample unit

Both the positive leading-word case and the empty M0 case are included.
The outgoing source map is the composition of the actual singleton
retention with the actual exterior interval map. Attachments and deficit
are transported by proved operations on the original generated kernels.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0< k) (a : Fin k)
variable (B : GramIntrinsicCleanBlocks p)
variable (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr (.inl B)) (.inl (Quotient.mk p.sample a)))
variable (hB : GramIntrinsicBridgeCore p (.inr (.inl B)))
variable (hS : ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
variable (I : GramWholeOffcoreSampleInterval p hk a (.inl B))

local notation "V" => I.exteriorPairing p W hk a (Sum.inl B) hBS hB hS
local notation "Q" => gramMinimalPattern V
local notation "qW" => gramMinimalPairing V
local notation "hqlen" => I.exterior_length_two_le p W hk a B hBS hB hS hmin
local notation "qroot" => (Fin.mk 0 (Nat.sub_pos_of_lt I.length_lt) : Fin (k-I.length))
local notation "hqsingle" => I.exterior_root_singleton p W hk a B hBS hB hS
local notation "hqcovered" => I.exterior_root_covered p W hmin hk a B hBS hB hS
local notation "ι" => gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk I.start I.length)
  (Nat.sub_le k I.length)

include hmin in
 theorem GramWholeOffcoreSampleInterval.exterior_attachments_empty_all
    (hA : gramIntrinsicCoreAttachments p=∅) :
    gramIntrinsicCoreAttachments Q=∅ := by
  by_cases hn0 : 0< I.length
  · have hδ := I.zero_deficit p W hk a (.inl B) hBS hB hS hn0
    have hq : 0< k-I.length := Nat.sub_pos_of_lt I.length_lt
    let E := gramGluedIntrinsicCoreAttachmentEquiv hk I.start (Nat.le_of_lt I.length_lt)
      hn0 hq (gramLocalClosedPattern p hk I.start (Nat.le_of_lt I.length_lt))
      (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
        (Nat.sub_le k I.length)) (I.pairing p W hk a (.inl B) hBS hB hS) V hδ
    have E' : gramIntrinsicCoreAttachments Q ≃ gramIntrinsicCoreAttachments p :=
      (congrArg (fun r : GramWickPattern k =>
        gramIntrinsicCoreAttachments Q ≃ gramIntrinsicCoreAttachments r)
        (I.rebuild_pattern p W hmin hk a (.inl B) hBS hB hS)).mp E
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have h := (E' ⟨v,hv⟩).property
    simp [hA] at h
  · have hz : I.length=0 := by omega
    have hQ := gramLocalExteriorPairing_minimal_all p W hmin hk I.start
      (Nat.le_of_lt I.length_lt) (Nat.sub_pos_of_lt I.length_lt) I.closes
      (I.mate_closed p W hk a (.inl B) hBS hB hS)
    have hQ' : Q=gramLocalClosedPattern p hk
        (gramChronologicalEdgeAt hk I.start I.length) (Nat.sub_le k I.length) := hQ
    rw [hQ']
    cases I with
    | mk n hn c he hs hc =>
      change n=0 at hz
      subst n
      change gramIntrinsicCoreAttachments
        (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk c 0) (Nat.sub_le k 0))=∅
      rw [gramChronologicalEdgeAt_zero,gramLocalClosedPattern_full_reindex]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have h := (gramIntrinsicCoreAttachmentCyclicEquiv p (finCycle c)
        (finCycle_nextIndex c) ⟨v,hv⟩).property
      simp [hA] at h

include hmin in
 theorem GramWholeOffcoreSampleInterval.unit_attachments_empty
    (hA : gramIntrinsicCoreAttachments p=∅) :
    gramIntrinsicCoreAttachments (I.unitErasedPattern p W hmin hk a B hBS hB hS)=∅ := by
  exact gramOriginalSingletonErased_attachments_empty Q qW hqlen qroot hqsingle
    hqcovered (I.exterior_attachments_empty_all p W hmin hk a B hBS hB hS hA)

noncomputable def GramWholeOffcoreSampleInterval.unitRetainedSourceEmbedding :
    Fin (k-I.length-1) ↪ Fin k :=
  (gramOriginalSingletonRetainedEdge hqlen qroot).trans ι

include hmin in
 theorem GramWholeOffcoreSampleInterval.unit_coreSourcePorts_eq_image :
    gramIntrinsicCoreSourcePorts p=
      (gramIntrinsicCoreSourcePorts (I.unitErasedPattern p W hmin hk a B hBS hB hS)).image
        (I.unitRetainedSourceEmbedding p W hmin hk a B hBS hB hS) := by
  rw [I.coreSourcePorts_eq_image_all p W hmin hk a (.inl B) hBS hB hS]
  have hs := gramOriginalSingleton_coreSourcePorts_eq_image Q qW hqlen qroot hqsingle hqcovered
  change gramIntrinsicCoreSourcePorts Q=
    (gramIntrinsicCoreSourcePorts (I.unitErasedPattern p W hmin hk a B hBS hB hS)).image
      (gramOriginalSingletonRetainedEdge hqlen qroot) at hs
  rw [hs,Finset.image_image]
  rfl

noncomputable def GramWholeOffcoreSampleInterval.prependUnitNormalizationCode
    (child : GramCoreSourceNormalizationCode (k-I.length-1)) : GramCoreSourceNormalizationCode k :=
  .unit hk I.start (Nat.le_of_lt I.length_lt) hqlen
    (I.pairing p W hk a (.inl B) hBS hB hS).val qroot
    (I.unitOrientation p W hmin hk a B hBS hB hS) child

 theorem GramWholeOffcoreSampleInterval.prependUnitNormalizationCode_decodeRaw
    (child : GramCoreSourceNormalizationCode (k-I.length-1))
    (hchild : child.decodeRaw=I.unitErasedRaw p W hmin hk a B hBS hB hS) :
    (I.prependUnitNormalizationCode p W hmin hk a B hBS hB hS child).decodeRaw=W.val := by
  change gramClosedIntervalGlue hk I.start (Nat.le_of_lt I.length_lt)
    (I.pairing p W hk a (.inl B) hBS hB hS).val
    (gramOriginalSingletonReinsert hqlen qroot
      (I.unitOrientation p W hmin hk a B hBS hB hS) child.decodeRaw)=W.val
  rw [hchild]
  exact I.unit_rebuild_raw p W hmin hk a B hBS hB hS

 theorem GramWholeOffcoreSampleInterval.prependUnitNormalizationCode_terminalSourceEmbedding
    (child : GramCoreSourceNormalizationCode (k-I.length-1)) :
    (I.prependUnitNormalizationCode p W hmin hk a B hBS hB hS child).terminalSourceEmbedding=
      child.terminalSourceEmbedding.trans
        (I.unitRetainedSourceEmbedding p W hmin hk a B hBS hB hS) := by
  rfl

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
