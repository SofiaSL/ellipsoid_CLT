import graph.offdiag.gram.fresh.clean_attachments
import graph.offdiag.gram.intrinsic.core_ports
import graph.offdiag.gram.intrinsic.tagged_core_ports

/-!
# Clean

This module collects the following parts, each in its own section:

- `clean_endpoints`: Literal original endpoints under an actual clean fresh sample leaf
- `clean_tagged_ports`: Actual attachment-tagged original core ports under a clean fresh leaf
-/

/-! ## `clean_endpoints` -/

section

/-! # Literal original endpoints under an actual clean fresh sample leaf

An old incoming endpoint of the last edge moves to the new last edge.
All original sides are retained. The two remaining endpoints both lie at
the fresh offcore sample; no retained core incidence is lost or duplicated.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance freshCleanEndpointQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

private def freshEndpointSwitch (n : ℕ) : Equiv.Perm (GramSampleEndpoint (n+2)) where
  toFun x := (if x.2=0 then x.1 else
    Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n+1)) x.1,x.2)
  invFun x := (if x.2=0 then x.1 else
    Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n+1)) x.1,x.2)
  left_inv x := by rcases x with ⟨e,s⟩;by_cases hs : s=0 <;> simp [hs]
  right_inv x := by rcases x with ⟨e,s⟩;by_cases hs : s=0 <;> simp [hs]

def gramFreshOldEndpoint (n : ℕ) : GramSampleEndpoint (n+1) ↪ GramSampleEndpoint (n+2) :=
  (Function.Embedding.prodMap (Fin.castSuccEmb (n := n+1)) (Function.Embedding.refl (Fin 2))).trans
    (freshEndpointSwitch n).toEmbedding

@[simp] theorem gramFreshOldEndpoint_side (n : ℕ) (x : GramSampleEndpoint (n+1)) :
    (gramFreshOldEndpoint n x).2=x.2 := rfl

@[simp] theorem gramFreshOldEndpoint_source (n : ℕ) (e : Fin (n+1)) :
    gramFreshOldEndpoint n (e,0)=(e.castSucc,0) := by
  change ((if (0 : Fin 2)=0 then e.castSucc else _),0)=(e.castSucc,0)
  simp only [ite_true]

@[simp] theorem gramFreshOldEndpoint_target_last (n : ℕ) :
    gramFreshOldEndpoint n (Fin.last n,1)=(Fin.last (n+1),1) := by
  change ((if (1 : Fin 2)=0 then _ else _),1)=_
  simp

 theorem gramFreshOldEndpoint_target_other (n : ℕ) (e : Fin (n+1)) (he : e≠Fin.last n) :
    gramFreshOldEndpoint n (e,1)=(e.castSucc,1) := by
  have h1 : e.castSucc≠(Fin.last n).castSucc := fun h => he ((Fin.castSucc_injective _) h)
  have h2 : e.castSucc≠Fin.last (n+1) := Fin.castSucc_ne_last e
  change (Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n+1)) e.castSucc,(1 : Fin 2))=(e.castSucc,1)
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

 theorem gramFreshEndpoint_cases (n : ℕ) (x : GramSampleEndpoint (n+2)) :
    (∃ y,gramFreshOldEndpoint n y=x) ∨
      x=(Fin.last (n+1),0) ∨ x=((Fin.last n).castSucc,1) := by
  rcases x with ⟨e,s⟩
  fin_cases s
  · induction e using Fin.lastCases with
    | last => exact .inr (.inl rfl)
    | cast e => exact .inl ⟨(e,0),gramFreshOldEndpoint_source n e⟩
  · induction e using Fin.lastCases with
    | last => exact .inl ⟨(Fin.last n,1),gramFreshOldEndpoint_target_last n⟩
    | cast e =>
      by_cases he : e=Fin.last n
      · subst e;exact .inr (.inr rfl)
      · exact .inl ⟨(e,1),gramFreshOldEndpoint_target_other n e he⟩

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2)) (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (hB : Fin.last n∈gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B)

 theorem gramFreshOldEndpoint_sampleClass (x : GramSampleEndpoint (n+1)) :
    gramSampleEndpointClass (gramFreshInsertedPattern p W π) (gramFreshOldEndpoint n x)=
      gramFreshSampleClass p W π (gramSampleEndpointClass (gramMinimalPattern W) x) := by
  rcases x with ⟨e,s⟩
  fin_cases s
  · change Quotient.mk _ e.castSucc=gramFreshSampleClass p W π (Quotient.mk _ e)
    exact gramFreshSampleClass_mk p W π e
  · by_cases he : e=Fin.last n
    · subst e
      apply (congrArg (gramSampleEndpointClass (gramFreshInsertedPattern p W π))
        (gramFreshOldEndpoint_target_last n)).trans
      change Quotient.mk _ (nextIndex (Fin.last (n+1)))=gramFreshSampleClass p W π (Quotient.mk _ (nextIndex (Fin.last n)))
      simp only [nextIndex_last]
      exact gramFreshSampleClass_zero p W π
    · apply (congrArg (gramSampleEndpointClass (gramFreshInsertedPattern p W π))
        (gramFreshOldEndpoint_target_other n e he)).trans
      change Quotient.mk _ (nextIndex e.castSucc)=gramFreshSampleClass p W π (Quotient.mk _ (nextIndex e))
      rw [freshNextOther n e he]
      exact gramFreshSampleClass_mk p W π (nextIndex e)

 theorem gramFreshDamagedBlockOfEdge_old (e : Fin (n+1)) :
    gramIntrinsicDamagedBlockOfEdge (gramFreshInsertedPattern p W π) e.castSucc=
      gramFreshDamagedBlockMap p W π (gramIntrinsicDamagedBlockOfEdge (gramMinimalPattern W) e) := by
  have hm := gramIntrinsicDamagedBlockOfEdge_mem (gramMinimalPattern W) e
  apply gramIntrinsicDamagedBlock_mem_unique _ (gramFreshInsertedPairing p W π) e.castSucc
    _ _ (gramIntrinsicDamagedBlockOfEdge_mem _ _)
  cases hb : gramIntrinsicDamagedBlockOfEdge (gramMinimalPattern W) e with
  | inl D =>
    rw [hb] at hm
    change e.castSucc∈gramIntrinsicCleanBlockEdges _ _
    rw [gramFreshIntrinsicCleanBlockEdges,mem_gramFreshExpandedSupport_old]
    exact hm
  | inr d =>
    rw [hb] at hm
    change e∈({d.val} : Finset (Fin (n+1))) at hm
    have he : e=d.val := Finset.mem_singleton.mp hm
    change e.castSucc∈({d.val.castSucc} : Finset (Fin (n+2)))
    exact Finset.mem_singleton.mpr (congrArg Fin.castSucc he)

include B hB in
theorem gramFreshOldEndpointEdge (x : GramSampleEndpoint (n+1)) :
    gramIntrinsicEndpointEdge (gramFreshInsertedPattern p W π) (gramFreshOldEndpoint n x)=
      Sym2.map (gramFreshDamagedVertexMap p W π)
        (gramIntrinsicEndpointEdge (gramMinimalPattern W) x) := by
  have hblock : gramIntrinsicDamagedBlockOfEdge (gramFreshInsertedPattern p W π)
      (gramFreshOldEndpoint n x).1=
        gramFreshDamagedBlockMap p W π (gramIntrinsicDamagedBlockOfEdge (gramMinimalPattern W) x.1) := by
    rcases x with ⟨e,s⟩
    fin_cases s
    · change gramIntrinsicDamagedBlockOfEdge _ e.castSucc=gramFreshDamagedBlockMap p W π (gramIntrinsicDamagedBlockOfEdge _ e)
      exact gramFreshDamagedBlockOfEdge_old p W π e
    · by_cases he : e=Fin.last n
      · subst e
        apply (congrArg (fun a : GramSampleEndpoint (n+2) =>
          gramIntrinsicDamagedBlockOfEdge (gramFreshInsertedPattern p W π) a.1)
            (gramFreshOldEndpoint_target_last n)).trans
        change gramIntrinsicDamagedBlockOfEdge _ (Fin.last (n+1))=gramFreshDamagedBlockMap p W π (gramIntrinsicDamagedBlockOfEdge _ (Fin.last n))
        have hold : gramIntrinsicDamagedBlockOfEdge (gramMinimalPattern W) (Fin.last n)=.inl B :=
          gramIntrinsicDamagedBlock_mem_unique _ (gramMinimalPairing W) _ _ _
            (gramIntrinsicDamagedBlockOfEdge_mem _ _) hB
        rw [gramFreshDamagedBlockOfEdge_new_clean p W π B hB,hold]
        rfl
      · exact (congrArg (fun a : GramSampleEndpoint (n+2) =>
          gramIntrinsicDamagedBlockOfEdge (gramFreshInsertedPattern p W π) a.1)
            (gramFreshOldEndpoint_target_other n e he)).trans
          (gramFreshDamagedBlockOfEdge_old p W π e)
  unfold gramIntrinsicEndpointEdge
  rw [gramFreshOldEndpoint_sampleClass p W π x,hblock]
  rfl

include B hB in
theorem gramFreshCleanNewSample_not_core :
    ¬GramIntrinsicBridgeCore (gramFreshInsertedPattern p W π)
      (.inl (gramFreshNewSampleClass p W π)) := by
  intro hv
  obtain ⟨y,hy,he⟩ := (gramFreshCleanBridgeCore_iff p W π B hB _).mp hv
  exact gramFreshDamagedVertexMap_ne_fresh p W π y he

include B hB in
theorem gramFreshCleanCoreEndpoint_is_old (x : GramSampleEndpoint (n+2))
    (u v : GramIntrinsicCoreVertex (gramFreshInsertedPattern p W π))
    (he : gramIntrinsicEndpointEdge (gramFreshInsertedPattern p W π) x=s(u.val,v.val)) :
    ∃ y,gramFreshOldEndpoint n y=x := by
  have hS : GramIntrinsicBridgeCore (gramFreshInsertedPattern p W π)
      (.inl (gramSampleEndpointClass (gramFreshInsertedPattern p W π) x)) := by
    rcases Sym2.eq_iff.mp he with ⟨hS,_⟩|⟨hS,_⟩
    · exact hS.symm ▸ u.property
    · exact hS.symm ▸ v.property
  rcases gramFreshEndpoint_cases n x with hx|rfl|rfl
  · exact hx
  · change GramIntrinsicBridgeCore _ (.inl (Quotient.mk _ (Fin.last (n+1)))) at hS
    rw [gramFreshNewSampleClass_mk] at hS
    exact False.elim (gramFreshCleanNewSample_not_core p W π B hB hS)
  · change GramIntrinsicBridgeCore _ (.inl (Quotient.mk _ (nextIndex (Fin.last n).castSucc))) at hS
    rw [freshNextOldLast,gramFreshNewSampleClass_mk] at hS
    exact False.elim (gramFreshCleanNewSample_not_core p W π B hB hS)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_tagged_ports` -/

section

/-! # Actual attachment-tagged original core ports under a clean fresh leaf

The original endpoint injection moves the last incoming endpoint and retains
its side. The actual core and enriched attachment equivalences transport
all original tags bijectively; both fresh endpoints lie off the core.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance freshCleanTaggedPortQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance freshCleanTaggedPortCoreFintype {j : ℕ} (r : GramWickPattern j) :
    Fintype (GramIntrinsicCoreVertex r) := Fintype.ofFinite _

theorem tagged_port_data_injective {j : ℕ} (r : GramWickPattern j) :
    Function.Injective (fun z : GramIntrinsicTaggedCorePort r => (z.1,z.2.val)) := by
  rintro ⟨u,⟨x,hx⟩⟩ ⟨v,⟨y,hy⟩⟩ h
  have hu : u=v := congrArg Prod.fst h
  subst v
  have he : x=y := congrArg Prod.snd h
  subst y
  rfl

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2)) (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (hB : Fin.last n∈gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B)
include B hB

local notation "G" => gramFreshInsertedPattern p W π
local notation "H" => gramMinimalPattern W
local notation "E" => gramFreshCleanGraphRootWedge p W π B hB
local notation "C" => gramFreshCleanCoreVertexEquiv p W π B hB
local notation "A" => gramFreshCleanCoreAttachmentEquiv p W π B hB
local notation "ι" => gramFreshOldEndpoint n

private theorem fresh_old_endpoint_edge (x : GramSampleEndpoint (n+1)) :
    gramIntrinsicEndpointEdge G (ι x)=Sym2.map (E).right (gramIntrinsicEndpointEdge H x) :=
  gramFreshOldEndpointEdge p W π B hB x

theorem gramFreshCleanCorePortFiber_mem_iff (u v : GramIntrinsicCoreVertex H)
    (x : GramSampleEndpoint (n+1)) :
    ι x∈gramIntrinsicCorePortFiber G (C u) (C v) ↔ x∈gramIntrinsicCorePortFiber H u v := by
  simp only [gramIntrinsicCorePortFiber,Finset.mem_filter,Finset.mem_univ,true_and]
  erw [fresh_old_endpoint_edge p W π B hB x,
    gramFreshCleanCoreVertexEquiv_val p W π B hB u,
    gramFreshCleanCoreVertexEquiv_val p W π B hB v]
  change Sym2.map (E).right (gramIntrinsicEndpointEdge H x)=Sym2.map (E).right s(u.val,v.val) ↔ _
  exact (Sym2.map.injective (E).right.injective).eq_iff

theorem gramFreshCleanCoreAttachmentPortsAt_mem_iff (u : GramIntrinsicCoreVertex H)
    (x : GramSampleEndpoint (n+1)) :
    ι x∈gramIntrinsicCoreAttachmentPortsAt G (C u) ↔ x∈gramIntrinsicCoreAttachmentPortsAt H u := by
  constructor
  · intro hx
    obtain ⟨v,hv,hxv⟩ := Finset.mem_biUnion.mp hx
    let v0 := (C).symm v
    have hv' : (gramIntrinsicCoreGraph G).Adj (C u) v := by
      simpa only [SimpleGraph.mem_neighborFinset] using hv
    have hv0 : (gramIntrinsicCoreGraph G).Adj (C u) (C v0) := by
      simpa only [v0,Equiv.apply_symm_apply] using hv' 
    have hx0 : ι x∈gramIntrinsicCorePortFiber G (C u) (C v0) := by
      simpa only [v0,Equiv.apply_symm_apply] using hxv
    refine Finset.mem_biUnion.mpr ⟨v0,?_,
      (gramFreshCleanCorePortFiber_mem_iff p W π B hB u v0 x).mp hx0⟩
    simpa only [SimpleGraph.mem_neighborFinset] using
      ((gramFreshCleanCoreGraphIso p W π B hB).map_rel_iff.mp hv0)
  · intro hx
    obtain ⟨v,hv,hxv⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_biUnion.mpr ⟨C v,?_,
      (gramFreshCleanCorePortFiber_mem_iff p W π B hB u v x).mpr hxv⟩
    have hv' : (gramIntrinsicCoreGraph H).Adj u v := by
      simpa only [SimpleGraph.mem_neighborFinset] using hv
    have ht := (gramFreshCleanCoreGraphIso p W π B hB).map_rel_iff.mpr hv'
    change (gramIntrinsicCoreGraph G).Adj (C u) (C v) at ht
    simpa only [SimpleGraph.mem_neighborFinset] using ht

theorem gramFreshCleanCoreAttachmentPort_is_old (u : GramIntrinsicCoreVertex G)
    (x : GramSampleEndpoint (n+2)) (hx : x∈gramIntrinsicCoreAttachmentPortsAt G u) :
    ∃ y : GramSampleEndpoint (n+1),ι y=x := by
  obtain ⟨v,hv,hxv⟩ := Finset.mem_biUnion.mp hx
  exact gramFreshCleanCoreEndpoint_is_old p W π B hB x u v
    (Finset.mem_filter.mp hxv).2

noncomputable def gramFreshCleanTaggedCorePort (z : GramIntrinsicTaggedCorePort H) :
    GramIntrinsicTaggedCorePort G :=
  ⟨A z.1,⟨ι z.2.val,
    (gramFreshCleanCoreAttachmentPortsAt_mem_iff p W π B hB z.1.val z.2.val).mpr
      z.2.property⟩⟩

@[simp] theorem gramFreshCleanTaggedCorePort_attachment (z : GramIntrinsicTaggedCorePort H) :
    (gramFreshCleanTaggedCorePort p W π B hB z).1=A z.1 := rfl
@[simp] theorem gramFreshCleanTaggedCorePort_original (z : GramIntrinsicTaggedCorePort H) :
    gramIntrinsicTaggedCorePort_original (gramFreshCleanTaggedCorePort p W π B hB z)=
      ι (gramIntrinsicTaggedCorePort_original z) := rfl

theorem gramFreshCleanTaggedCorePort_bijective :
    Function.Bijective (gramFreshCleanTaggedCorePort p W π B hB) := by
  constructor
  · intro z w h
    apply tagged_port_data_injective H
    have ht : A z.1=A w.1 := congrArg Sigma.fst h
    have ho : ι z.2.val=ι w.2.val := congrArg gramIntrinsicTaggedCorePort_original h
    exact Prod.ext ((A).injective ht) ((ι).injective ho)
  · intro z
    let u := (A).symm z.1
    obtain ⟨y,hy⟩ := gramFreshCleanCoreAttachmentPort_is_old p W π B hB
      z.1.val z.2.val z.2.property
    have hu : A u=z.1 := (A).apply_symm_apply z.1
    have hut : C u.val=z.1.val := congrArg Subtype.val hu
    have htag : z.2.val∈gramIntrinsicCoreAttachmentPortsAt G (C u.val) :=
      (congrArg (fun v : GramIntrinsicCoreVertex G => z.2.val∈gramIntrinsicCoreAttachmentPortsAt G v) hut).mpr
        z.2.property
    have hyG : ι y∈gramIntrinsicCoreAttachmentPortsAt G (C u.val) :=
      (congrArg (fun x : GramSampleEndpoint (n+2) => x∈gramIntrinsicCoreAttachmentPortsAt G (C u.val)) hy).mpr htag
    have hyH := (gramFreshCleanCoreAttachmentPortsAt_mem_iff p W π B hB u.val y).mp hyG
    refine ⟨⟨u,⟨y,hyH⟩⟩,tagged_port_data_injective G ?_⟩
    exact Prod.ext hu hy

/-- Actual tags are retained even if two attachment tags project to the
same original endpoint. This is a genuine finite bijection. -/
noncomputable def gramFreshCleanTaggedCorePortEquiv :
    GramIntrinsicTaggedCorePort H ≃ GramIntrinsicTaggedCorePort G :=
  Equiv.ofBijective (gramFreshCleanTaggedCorePort p W π B hB)
    (gramFreshCleanTaggedCorePort_bijective p W π B hB)

@[simp] theorem gramFreshCleanTaggedCorePortEquiv_original (z : GramIntrinsicTaggedCorePort H) :
    gramIntrinsicTaggedCorePort_original (gramFreshCleanTaggedCorePortEquiv p W π B hB z)=
      ι (gramIntrinsicTaggedCorePort_original z) := rfl

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
