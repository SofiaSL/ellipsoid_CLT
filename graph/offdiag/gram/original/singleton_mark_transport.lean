import graph.offdiag.gram.core.source
import Mathlib.Order.Circular.ZMod
import graph.offdiag.gram.fresh.core_source_ports
import graph.offdiag.gram.intrinsic.cyclic_ports

/-!
# Singleton mark transport

This module collects the following parts, each in its own section:

- `cyclic_order`: The retained original edge maps preserve true cyclic order
- `singleton_source_ports`: Original outgoing root retention under a covered singleton erasure
- `singleton_core_attachments`: Actual enriched attachments under a covered singleton erasure
- `singleton_mark_transport`: Actual original-position core marks under covered singleton erasure
-/

/-! ## `cyclic_order` -/

section

/-! # The retained original edge maps preserve true cyclic order

Literal interval erasure and inverse singleton charts retain the cyclic
order of every triple of original positions. Composing these embeddings
therefore retains the chronological source spine through normalization.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

def GramCyclicOrderPreserving {n k : ℕ} (f : Fin n→ Fin k) : Prop :=
  ∀a b c,sbtw a b c → sbtw (f a) (f b) (f c)

 theorem gramCyclicOrderPreserving_comp {n k l : ℕ} (f : Fin n→ Fin k) (g : Fin k→ Fin l)
    (hf : GramCyclicOrderPreserving f) (hg : GramCyclicOrderPreserving g) :
    GramCyclicOrderPreserving (g∘f) := by
  intro a b c h
  exact hg _ _ _ (hf _ _ _ h)

 theorem gramCyclicOrderPreserving_of_strictMono {n k : ℕ} (f : Fin n→ Fin k)
    (hf : StrictMono f) : GramCyclicOrderPreserving f := by
  intro a b c h
  rcases Fin.sbtw_iff.mp h with ⟨hab,hbc⟩|⟨hbc,hca⟩|⟨hca,hab⟩
  · exact Fin.sbtw_iff.mpr (Or.inl ⟨hf hab,hf hbc⟩)
  · exact Fin.sbtw_iff.mpr (Or.inr (Or.inl ⟨hf hbc,hf hca⟩))
  · exact Fin.sbtw_iff.mpr (Or.inr (Or.inr ⟨hf hca,hf hab⟩))

 theorem gramFinCycle_val {k : ℕ} (r i : Fin k) :
    (finCycle r i).val=if i.val+r.val< k then i.val+r.val else i.val+r.val-k := by
  change (i.val+r.val)%k=_
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have he : i.val+r.val=(i.val+r.val-k)+k := by omega
    calc
      _=((i.val+r.val-k)+k)%k := congrArg (fun x : ℕ => x%k) he
      _=(i.val+r.val-k)%k := by
        simp only [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
      _=_ := Nat.mod_eq_of_lt (by have hi := i.isLt;have hr := r.isLt;omega)

 theorem gramFinCycle_preserves_cyclic_order {k : ℕ} (r : Fin k) :
    GramCyclicOrderPreserving (finCycle r) := by
  intro a b c h
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hr := r.isLt
  simp only [Fin.sbtw_iff,Fin.lt_def] at h ⊢
  rw [gramFinCycle_val,gramFinCycle_val,gramFinCycle_val]
  split_ifs <;> omega

 theorem gramCastLE_preserves_cyclic_order {n k : ℕ} (hn : n≤ k) :
    GramCyclicOrderPreserving (Fin.castLE hn) :=
  gramCyclicOrderPreserving_of_strictMono _ (fun _ _ h => h)

 theorem gramCastSucc_preserves_cyclic_order {n : ℕ} :
    GramCyclicOrderPreserving (Fin.castSucc (n := n)) :=
  gramCyclicOrderPreserving_of_strictMono _ (fun _ _ h => h)

 theorem gramLocalCyclicEdge_as_cycle_cast {k n : ℕ} (hk : 0< k) (a : Fin k)
    (hn : n≤ k) (i : Fin n) :
    gramLocalCyclicEdge hk a hn i=finCycle a (Fin.castLE hn i) := by
  apply Fin.ext
  change (a.val+i.val)%k=(i.val+a.val)%k
  rw [Nat.add_comm]

 theorem gramLocalCyclicEdge_preserves_cyclic_order {k n : ℕ} (hk : 0< k)
    (a : Fin k) (hn : n≤ k) : GramCyclicOrderPreserving (gramLocalCyclicEdge hk a hn) := by
  intro i j l h
  rw [gramLocalCyclicEdge_as_cycle_cast,gramLocalCyclicEdge_as_cycle_cast,
    gramLocalCyclicEdge_as_cycle_cast]
  exact gramFinCycle_preserves_cyclic_order a _ _ _ (gramCastLE_preserves_cyclic_order hn _ _ _ h)

 theorem gramOriginalSingletonRetainedEdge_preserves_cyclic_order {k : ℕ}
    (hk : 2≤ k) (i : Fin k) :
    GramCyclicOrderPreserving (gramOriginalSingletonRetainedEdge hk i) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n =>
      intro a b c h
      exact gramFinCycle_preserves_cyclic_order (nextIndex i) _ _ _
        (gramCastSucc_preserves_cyclic_order _ _ _ h)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `singleton_source_ports` -/

section

/-! # Original outgoing root retention under a covered singleton erasure

Coverage is an actual hypothesis about the erased original edge. A
singleton sample alone does not imply it. The inverse chart maps the
retained source edge, with no source/target exchange.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

private theorem cyclic_source_image {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀i,e (nextIndex i)=nextIndex (e i)) :
    gramIntrinsicCoreSourcePorts p=(gramIntrinsicCoreSourcePorts (p.cyclicReindex e)).image e := by
  ext i
  constructor
  · intro hi
    refine Finset.mem_image.mpr ⟨e.symm i,?_,e.apply_symm_apply i⟩
    apply (gramIntrinsicCoreSourcePorts_cyclic_mem p W e he _).mpr
    simpa only [Equiv.apply_symm_apply] using hi
  · intro hi
    obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hi
    exact heq ▸ (gramIntrinsicCoreSourcePorts_cyclic_mem p W e he j).mp hj

 theorem gramOriginalSingleton_coreSourcePorts_eq_image {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 2≤ k)
    (i : Fin k) (hsingle : ∀j,p.sample.r i j → j=i)
    (hcovered : i∈gramIntrinsicCoveredEdges (gramMinimalPattern W)) :
    gramIntrinsicCoreSourcePorts (gramMinimalPattern W)=
      (gramIntrinsicCoreSourcePorts (gramOriginalSingletonErasedPattern p W hk i hsingle)).image
        (gramOriginalSingletonRetainedEdge hk i) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n =>
      let e := gramSingletonRotation i
      let R := gramPatternPairingReindex W e (gramSingletonRotation_next i)
      have hR : gramMinimalPattern R=(gramMinimalPattern W).cyclicReindex e := by
        apply GramWickPattern.ext
        · exact gramSampleSetoid_reindex_eq W.val e (gramSingletonRotation_next i)
        · exact gramCoordinateSetoid_reindex_eq W.val e
      have hcov : Fin.last (n+1)∈gramIntrinsicCoveredEdges (gramMinimalPattern R) := by
        rw [hR]
        apply (gramIntrinsicCoveredEdges_cyclic_mem (gramMinimalPattern W) e
          (gramSingletonRotation_next i) (Fin.last (n+1))).mpr
        simpa only [e,gramSingletonRotation_last] using hcovered
      have hfresh := gramFreshSingletonErasedCoreSourcePorts_eq_image
        (p.cyclicReindex e) R (gramSingletonRotation_preserves_singleton p i hsingle) hcov
      have hrot : gramIntrinsicCoreSourcePorts (gramMinimalPattern W)=
          (gramIntrinsicCoreSourcePorts (gramMinimalPattern R)).image e := by
        rw [hR]
        exact cyclic_source_image (gramMinimalPattern W) (gramMinimalPairing W) e
          (gramSingletonRotation_next i)
      rw [hrot,hfresh,Finset.image_image]
      rfl

 theorem gramOriginalSingleton_coreSourcePorts_card {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 2≤ k)
    (i : Fin k) (hsingle : ∀j,p.sample.r i j → j=i)
    (hcovered : i∈gramIntrinsicCoveredEdges (gramMinimalPattern W)) :
    (gramIntrinsicCoreSourcePorts (gramMinimalPattern W)).card=
      (gramIntrinsicCoreSourcePorts (gramOriginalSingletonErasedPattern p W hk i hsingle)).card := by
  rw [gramOriginalSingleton_coreSourcePorts_eq_image p W hk i hsingle hcovered]
  exact Finset.card_image_of_injective _ (gramOriginalSingletonRetainedEdge hk i).injective

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `singleton_core_attachments` -/

section

/-! # Actual enriched attachments under a covered singleton erasure

The original cyclic chart and genuine clean inverse carry the canonical
core attachments. No core-stability premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramOriginalSingletonErasedAttachmentEquiv {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 2≤ k)
    (i : Fin k) (hsingle : ∀j,p.sample.r i j → j=i)
    (hcovered : i∈gramIntrinsicCoveredEdges (gramMinimalPattern W)) :
    gramIntrinsicCoreAttachments (gramOriginalSingletonErasedPattern p W hk i hsingle) ≃
      gramIntrinsicCoreAttachments (gramMinimalPattern W) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n =>
      let e := gramSingletonRotation i
      let R := gramPatternPairingReindex W e (gramSingletonRotation_next i)
      have hR : gramMinimalPattern R=(gramMinimalPattern W).cyclicReindex e := by
        apply GramWickPattern.ext
        · exact gramSampleSetoid_reindex_eq W.val e (gramSingletonRotation_next i)
        · exact gramCoordinateSetoid_reindex_eq W.val e
      have hcov : Fin.last (n+1)∈gramIntrinsicCoveredEdges (gramMinimalPattern R) := by
        rw [hR]
        apply (gramIntrinsicCoveredEdges_cyclic_mem (gramMinimalPattern W) e
          (gramSingletonRotation_next i) (Fin.last (n+1))).mpr
        simpa only [e,gramSingletonRotation_last] using hcovered
      let E := gramFreshSingletonErasedAttachmentEquiv (p.cyclicReindex e) R
        (gramSingletonRotation_preserves_singleton p i hsingle) hcov
      have E' : gramIntrinsicCoreAttachments (gramOriginalSingletonErasedPattern p W hk i hsingle) ≃
          gramIntrinsicCoreAttachments ((gramMinimalPattern W).cyclicReindex e) :=
        (congrArg (fun r : GramWickPattern (n+2) =>
          gramIntrinsicCoreAttachments (gramOriginalSingletonErasedPattern p W hk i hsingle) ≃
            gramIntrinsicCoreAttachments r) hR).mp E
      exact E'.trans (gramIntrinsicCoreAttachmentCyclicEquiv (gramMinimalPattern W) e
        (gramSingletonRotation_next i))

 theorem gramOriginalSingletonErased_attachments_empty {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 2≤ k)
    (i : Fin k) (hsingle : ∀j,p.sample.r i j → j=i)
    (hcovered : i∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
    (hA : gramIntrinsicCoreAttachments (gramMinimalPattern W)=∅) :
    gramIntrinsicCoreAttachments (gramOriginalSingletonErasedPattern p W hk i hsingle)=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have h := (gramOriginalSingletonErasedAttachmentEquiv p W hk i hsingle hcovered ⟨v,hv⟩).property
  simp [hA] at h

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `singleton_mark_transport` -/

section

/-! # Actual original-position core marks under covered singleton erasure

The canonical endpoint map keeps both original sides. In particular an
incoming endpoint of the split edge moves to the new edge; this is not the
outgoing retained-edge map. Every attachment tag survives distinctly.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance singletonMarkQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance singletonMarkCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- The genuine original endpoint chart for the retained word. -/
def gramOriginalSingletonRetainedEndpoint {k : ℕ} (hk : 2≤ k) (i : Fin k) :
    GramSampleEndpoint (k-1) ↪ GramSampleEndpoint k := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n =>
      exact (gramFreshOldEndpoint n).trans
        (gramSampleEndpointCyclicEquiv (gramSingletonRotation i)).toEmbedding

@[simp] theorem gramOriginalSingletonRetainedEndpoint_side {k : ℕ}
    (hk : 2≤ k) (i : Fin k) (x : GramSampleEndpoint (k-1)) :
    (gramOriginalSingletonRetainedEndpoint hk i x).2=x.2 := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n => rfl

@[simp] theorem gramOriginalSingletonRetainedEndpoint_source {k : ℕ}
    (hk : 2≤ k) (i : Fin k) (j : Fin (k-1)) :
    gramOriginalSingletonRetainedEndpoint hk i (j,0)=
      (gramOriginalSingletonRetainedEdge hk i j,0) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n =>
      change gramSampleEndpointCyclicEquiv (gramSingletonRotation i)
        (gramFreshOldEndpoint n (j,0))=(gramSingletonRotation i j.castSucc,0)
      rw [gramFreshOldEndpoint_source]
      rfl

private theorem singletonMark_cast_original {k : ℕ} {A : Type*}
    {p q : GramWickPattern k} (h : p=q) (E : A≃GramIntrinsicTaggedCorePort p) (z : A) :
    gramIntrinsicTaggedCorePort_original
      ((congrArg (fun r => A≃GramIntrinsicTaggedCorePort r) h).mp E z)=
        gramIntrinsicTaggedCorePort_original (E z) := by
  subst q
  rfl

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hk : 2≤ k) (i : Fin k) (hsingle : ∀j,p.sample.r i j→ j=i)
variable (hcovered : i∈gramIntrinsicCoveredEdges (gramMinimalPattern W))

noncomputable def gramOriginalSingletonErasedCoreGraphIso :
    gramIntrinsicCoreGraph (gramOriginalSingletonErasedPattern p W hk i hsingle) ≃g
      gramIntrinsicCoreGraph (gramMinimalPattern W) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n =>
      let e := gramSingletonRotation i
      let R := gramPatternPairingReindex W e (gramSingletonRotation_next i)
      have hR : gramMinimalPattern R=(gramMinimalPattern W).cyclicReindex e := by
        apply GramWickPattern.ext
        · exact gramSampleSetoid_reindex_eq W.val e (gramSingletonRotation_next i)
        · exact gramCoordinateSetoid_reindex_eq W.val e
      have hcov : Fin.last (n+1)∈gramIntrinsicCoveredEdges (gramMinimalPattern R) := by
        rw [hR]
        apply (gramIntrinsicCoveredEdges_cyclic_mem (gramMinimalPattern W) e
          (gramSingletonRotation_next i) (Fin.last (n+1))).mpr
        simpa only [e,gramSingletonRotation_last] using hcovered
      let E := gramFreshSingletonErasedCoreGraphIso (p.cyclicReindex e) R
        (gramSingletonRotation_preserves_singleton p i hsingle) hcov
      have E' : gramIntrinsicCoreGraph (gramOriginalSingletonErasedPattern p W hk i hsingle) ≃g
          gramIntrinsicCoreGraph ((gramMinimalPattern W).cyclicReindex e) :=
        (congrArg (fun r : GramWickPattern (n+2) =>
          gramIntrinsicCoreGraph (gramOriginalSingletonErasedPattern p W hk i hsingle) ≃g
            gramIntrinsicCoreGraph r) hR).mp E
      exact E'.trans (gramIntrinsicCoreGraphCyclicIso (gramMinimalPattern W) e
        (gramSingletonRotation_next i))

noncomputable def gramOriginalSingletonErasedTaggedPortEquiv :
    GramIntrinsicTaggedCorePort (gramOriginalSingletonErasedPattern p W hk i hsingle) ≃
      GramIntrinsicTaggedCorePort (gramMinimalPattern W) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n =>
      let e := gramSingletonRotation i
      let R := gramPatternPairingReindex W e (gramSingletonRotation_next i)
      have hR : gramMinimalPattern R=(gramMinimalPattern W).cyclicReindex e := by
        apply GramWickPattern.ext
        · exact gramSampleSetoid_reindex_eq W.val e (gramSingletonRotation_next i)
        · exact gramCoordinateSetoid_reindex_eq W.val e
      have hcov : Fin.last (n+1)∈gramIntrinsicCoveredEdges (gramMinimalPattern R) := by
        rw [hR]
        apply (gramIntrinsicCoveredEdges_cyclic_mem (gramMinimalPattern W) e
          (gramSingletonRotation_next i) (Fin.last (n+1))).mpr
        simpa only [e,gramSingletonRotation_last] using hcovered
      let E := gramFreshSingletonErasedTaggedPortEquiv (p.cyclicReindex e) R
        (gramSingletonRotation_preserves_singleton p i hsingle) hcov
      have E' : GramIntrinsicTaggedCorePort (gramOriginalSingletonErasedPattern p W hk i hsingle) ≃
          GramIntrinsicTaggedCorePort ((gramMinimalPattern W).cyclicReindex e) :=
        (congrArg (fun r : GramWickPattern (n+2) =>
          GramIntrinsicTaggedCorePort (gramOriginalSingletonErasedPattern p W hk i hsingle) ≃
            GramIntrinsicTaggedCorePort r) hR).mp E
      exact E'.trans (gramIntrinsicTaggedCorePortCyclicEquiv (gramMinimalPattern W)
        (gramMinimalPairing W) e (gramSingletonRotation_next i))

@[simp] theorem gramOriginalSingletonErasedTaggedPortEquiv_original
    (z : GramIntrinsicTaggedCorePort (gramOriginalSingletonErasedPattern p W hk i hsingle)) :
    gramIntrinsicTaggedCorePort_original
      (gramOriginalSingletonErasedTaggedPortEquiv p W hk i hsingle hcovered z)=
        gramOriginalSingletonRetainedEndpoint hk i (gramIntrinsicTaggedCorePort_original z) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n =>
      let e := gramSingletonRotation i
      let R := gramPatternPairingReindex W e (gramSingletonRotation_next i)
      have hR : gramMinimalPattern R=(gramMinimalPattern W).cyclicReindex e := by
        apply GramWickPattern.ext
        · exact gramSampleSetoid_reindex_eq W.val e (gramSingletonRotation_next i)
        · exact gramCoordinateSetoid_reindex_eq W.val e
      have hcov : Fin.last (n+1)∈gramIntrinsicCoveredEdges (gramMinimalPattern R) := by
        rw [hR]
        apply (gramIntrinsicCoveredEdges_cyclic_mem (gramMinimalPattern W) e
          (gramSingletonRotation_next i) (Fin.last (n+1))).mpr
        simpa only [e,gramSingletonRotation_last] using hcovered
      let E := gramFreshSingletonErasedTaggedPortEquiv (p.cyclicReindex e) R
        (gramSingletonRotation_preserves_singleton p i hsingle) hcov
      let E' : GramIntrinsicTaggedCorePort (gramOriginalSingletonErasedPattern p W hk i hsingle) ≃
          GramIntrinsicTaggedCorePort ((gramMinimalPattern W).cyclicReindex e) :=
        (congrArg (fun r : GramWickPattern (n+2) =>
          GramIntrinsicTaggedCorePort (gramOriginalSingletonErasedPattern p W hk i hsingle) ≃
            GramIntrinsicTaggedCorePort r) hR).mp E
      change gramIntrinsicTaggedCorePort_original
        (gramIntrinsicTaggedCorePortCyclicEquiv (gramMinimalPattern W) (gramMinimalPairing W)
          e (gramSingletonRotation_next i) (E' z))=
          gramSampleEndpointCyclicEquiv e (gramFreshOldEndpoint n (gramIntrinsicTaggedCorePort_original z))
      rw [gramIntrinsicTaggedCorePortCyclicEquiv_original]
      apply congrArg (gramSampleEndpointCyclicEquiv e)
      have hcast : gramIntrinsicTaggedCorePort_original (E' z)=
          gramIntrinsicTaggedCorePort_original (E z) := singletonMark_cast_original hR E z
      have horiginal := @gramFreshSingletonErasedTaggedPortEquiv_original n
        (p.cyclicReindex e) R (gramSingletonRotation_preserves_singleton p i hsingle) hcov z
      have hE : E=gramFreshSingletonErasedTaggedPortEquiv (p.cyclicReindex e) R
          (gramSingletonRotation_preserves_singleton p i hsingle) hcov := rfl
      have hpoint := congrArg
        (fun F : GramIntrinsicTaggedCorePort (gramOriginalSingletonErasedPattern p W hk i hsingle) ≃
            GramIntrinsicTaggedCorePort (gramMinimalPattern R) =>
          gramIntrinsicTaggedCorePort_original (F z)) hE
      exact hcast.trans (hpoint.trans horiginal)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
