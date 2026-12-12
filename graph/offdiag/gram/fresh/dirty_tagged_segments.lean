import graph.offdiag.gram.fresh.clean_attachments
import graph.offdiag.gram.fresh.clean
import graph.offdiag.gram.core.path_endpoint_ports
import graph.offdiag.gram.intrinsic.tagged_core_ports
import graph.offdiag.gram.clean.two_edge_permutation_independent
import graph.offdiag.gram.dirty.pivot_no_fold
import graph.offdiag.gram.fresh.dirty_strip_normal_form
import graph.offdiag.gram.core.path_segment_status

/-!
# Dirty tagged segments

This module collects the following parts, each in its own section:

- `dirty_endpoints`: Literal attachment-tagged endpoints under a dirty nonloop split
- `dirty_tagged_ports`: Actual tagged-port and declared-pair transport in dirty contraction
- `dirty_tagged_segments`: Actual dirty tag membership in true physical segments
-/

/-! ## `dirty_endpoints` -/

section

/-! # Literal attachment-tagged endpoints under a dirty nonloop split

The old selected incidence has two endpoint tags after subdivision. Its
old block tag uses the old edge's fresh target, while its old sample tag
uses the new edge's old target. Keeping this tag dependence avoids merging
two original tags or asserting that the original incidence was unchanged.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance freshDirtyEndpointQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance freshDirtyEndpointCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

private theorem freshOldEndpoint_ne_freshIncoming (n : ℕ) (x : GramSampleEndpoint (n+1)) :
    gramFreshOldEndpoint n x≠((Fin.last n).castSucc,1) := by
  rcases x with ⟨e,s⟩
  fin_cases s
  · change gramFreshOldEndpoint n (e,(0 : Fin 2))≠((Fin.last n).castSucc,1)
    rw [gramFreshOldEndpoint_source]
    intro h
    have hh : (0 : Fin 2)=1 := congrArg Prod.snd h
    exact zero_ne_one hh
  · change gramFreshOldEndpoint n (e,(1 : Fin 2))≠((Fin.last n).castSucc,1)
    by_cases he : e=Fin.last n
    · subst e
      rw [gramFreshOldEndpoint_target_last]
      intro h
      exact Fin.castSucc_ne_last (Fin.last n) (congrArg Prod.fst h).symm
    · rw [gramFreshOldEndpoint_target_other n e he]
      intro h
      exact he (Fin.castSucc_injective _ (congrArg Prod.fst h))

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2))
variable (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
variable (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
  Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))

local notation "H" => gramMinimalPattern W
local notation "G" => gramFreshInsertedPattern p W π
local notation "a₀" => (Sum.inr (gramFreshOldDirtyBlock p W hd) : GramIntrinsicDamagedVertex H)
local notation "b₀" => (Sum.inl (Quotient.mk (GramWickPattern.sample (gramMinimalPattern W)) (0 : Fin (n+1))) : GramIntrinsicDamagedVertex H)
local notation "M" => gramFreshDamagedVertexMap p W π
local notation "C" => gramFreshDirtyCoreGraphIso p W π hd hne

include hd

/-- No endpoint tags are deduplicated. Only the tag at the old dirty block
uses the alternate first edge of the actual subdivided incidence. -/
noncomputable def gramFreshDirtyTaggedEndpoint (u : GramIntrinsicCoreVertex H)
    (x : GramSampleEndpoint (n+1)) : GramSampleEndpoint (n+2) :=
  if u.val=a₀ ∧ x=(Fin.last n,1) then ((Fin.last n).castSucc,1)
  else gramFreshOldEndpoint n x

theorem gramFreshDirtyTaggedEndpoint_other (u : GramIntrinsicCoreVertex H)
    (x : GramSampleEndpoint (n+1)) (hx : x≠(Fin.last n,1)) :
    gramFreshDirtyTaggedEndpoint p W hd u x=gramFreshOldEndpoint n x := by
  simp only [gramFreshDirtyTaggedEndpoint,hx,and_false,ite_false]

theorem gramFreshDirtyTaggedEndpoint_block (u : GramIntrinsicCoreVertex H) (hu : u.val=a₀) :
    gramFreshDirtyTaggedEndpoint p W hd u (Fin.last n,1)=((Fin.last n).castSucc,1) := by
  simp only [gramFreshDirtyTaggedEndpoint,hu,and_self,ite_true]

theorem gramFreshDirtyTaggedEndpoint_not_block (u : GramIntrinsicCoreVertex H) (hu : u.val≠a₀)
    (x : GramSampleEndpoint (n+1)) :
    gramFreshDirtyTaggedEndpoint p W hd u x=gramFreshOldEndpoint n x := by
  simp only [gramFreshDirtyTaggedEndpoint,hu,false_and,ite_false]

theorem gramFreshDirtyTaggedEndpoint_injective (u : GramIntrinsicCoreVertex H) :
    Function.Injective (gramFreshDirtyTaggedEndpoint p W hd u) := by
  intro x y h
  by_cases hu : u.val=a₀
  · by_cases hx : x=(Fin.last n,1)
    · subst x
      by_cases hy : y=(Fin.last n,1)
      · exact hy.symm
      · rw [gramFreshDirtyTaggedEndpoint_block p W hd u hu,
          gramFreshDirtyTaggedEndpoint_other p W hd u y hy] at h
        exact False.elim (freshOldEndpoint_ne_freshIncoming n y h.symm)
    · by_cases hy : y=(Fin.last n,1)
      · subst y
        rw [gramFreshDirtyTaggedEndpoint_block p W hd u hu,
          gramFreshDirtyTaggedEndpoint_other p W hd u x hx] at h
        exact False.elim (freshOldEndpoint_ne_freshIncoming n x h)
      · rw [gramFreshDirtyTaggedEndpoint_other p W hd u x hx,
          gramFreshDirtyTaggedEndpoint_other p W hd u y hy] at h
        exact (gramFreshOldEndpoint n).injective h
  · simpa only [gramFreshDirtyTaggedEndpoint_not_block p W hd u hu] using
      (gramFreshOldEndpoint n).injective (by simpa only [gramFreshDirtyTaggedEndpoint_not_block p W hd u hu] using h)

private theorem freshDirty_oldLastBlock :
    gramIntrinsicDamagedBlockOfEdge H (Fin.last n)=gramFreshOldDirtyBlock p W hd :=
  gramIntrinsicDamagedBlock_mem_unique H (gramMinimalPairing W) _ _ _
    (gramIntrinsicDamagedBlockOfEdge_mem H _) (Finset.mem_singleton_self _)

private theorem freshDirty_newLastBlock :
    gramIntrinsicDamagedBlockOfEdge G (Fin.last (n+1))=gramFreshNewDirtyBlock p W π hd :=
  gramIntrinsicDamagedBlock_mem_unique G (gramFreshInsertedPairing p W π) _ _ _
    (gramIntrinsicDamagedBlockOfEdge_mem G _) (Finset.mem_singleton_self _)

private theorem freshDirty_oldTargetSample :
    gramSampleEndpointClass H (Fin.last n,1)=Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)) := by
  change Quotient.mk (gramMinimalPattern W).sample (nextIndex (Fin.last n))=_
  rw [nextIndex_last]

private theorem freshDirty_freshIncomingSample :
    gramSampleEndpointClass G ((Fin.last n).castSucc,1)=gramFreshNewSampleClass p W π := by
  change Quotient.mk (gramFreshInsertedPattern p W π).sample (nextIndex (Fin.last n).castSucc)=_
  rw [freshNextOldLast,gramFreshNewSampleClass_mk]

private theorem freshDirty_newTargetSample :
    gramSampleEndpointClass G (Fin.last (n+1),1)=
      gramFreshSampleClass p W π (Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))) := by
  change Quotient.mk (gramFreshInsertedPattern p W π).sample (nextIndex (Fin.last (n+1)))=_
  rw [nextIndex_last]
  exact gramFreshSampleClass_zero p W π

private theorem freshDirty_oldEndpointBlock_other (x : GramSampleEndpoint (n+1))
    (hx : x≠(Fin.last n,1)) :
    gramIntrinsicDamagedBlockOfEdge G (gramFreshOldEndpoint n x).1=
      gramFreshDamagedBlockMap p W π (gramIntrinsicDamagedBlockOfEdge H x.1) := by
  rcases x with ⟨e,s⟩
  fin_cases s
  · change gramIntrinsicDamagedBlockOfEdge G (gramFreshOldEndpoint n (e,(0 : Fin 2))).1=
      gramFreshDamagedBlockMap p W π (gramIntrinsicDamagedBlockOfEdge H e)
    rw [gramFreshOldEndpoint_source]
    exact gramFreshDamagedBlockOfEdge_old p W π e
  · change gramIntrinsicDamagedBlockOfEdge G (gramFreshOldEndpoint n (e,(1 : Fin 2))).1=
      gramFreshDamagedBlockMap p W π (gramIntrinsicDamagedBlockOfEdge H e)
    change (e,(1 : Fin 2))≠(Fin.last n,1) at hx
    have he : e≠Fin.last n := fun h => hx (Prod.ext h rfl)
    rw [gramFreshOldEndpoint_target_other n e he]
    exact gramFreshDamagedBlockOfEdge_old p W π e

include hne

/-- Exact core-port membership at each actual mapped OLD core vertex. -/
theorem gramFreshDirtyTaggedEndpoint_mem_iff (u : GramIntrinsicCoreVertex H)
    (x : GramSampleEndpoint (n+1)) :
    gramFreshDirtyTaggedEndpoint p W hd u x∈gramIntrinsicCoreAttachmentPortsAt G (C (.inl u)) ↔
      x∈gramIntrinsicCoreAttachmentPortsAt H u := by
  by_cases hx : x=(Fin.last n,1)
  · subst x
    have hsH : GramIntrinsicBridgeCore H b₀ := (gramFreshDirtyOldTargetCore p W hd hne).property
    have hbH : GramIntrinsicBridgeCore H a₀ := (gramFreshDirtyOldBlockCore p W hd).property
    have hsG : GramIntrinsicBridgeCore G (M b₀) :=
      (gramFreshDirtyBridgeCore_old_iff p W π hd hne b₀).mpr hsH
    have hbG : GramIntrinsicBridgeCore G (M a₀) :=
      (gramFreshDirtyBridgeCore_old_iff p W π hd hne a₀).mpr hbH
    have hsf : GramIntrinsicBridgeCore G (.inl (gramFreshNewSampleClass p W π)) :=
      gramFreshDirtyBridgeCore_fresh p W π hd hne
    have hbn : GramIntrinsicBridgeCore G (.inr (gramFreshNewDirtyBlock p W π hd)) :=
      gramFreshDirtyBridgeCore_newblock p W π hd hne
    have hH : (Fin.last n,1)∈gramIntrinsicCoreAttachmentPortsAt H u ↔ u.val=b₀ ∨ u.val=a₀ := by
      rw [gramIntrinsicCoreAttachmentPortsAt_mem_iff H,
        freshDirty_oldTargetSample p W hd,freshDirty_oldLastBlock p W hd]
      simp only [hsH,hbH,true_and]
    rw [hH]
    by_cases hu : u.val=a₀
    · rw [gramFreshDirtyTaggedEndpoint_block p W hd u hu]
      apply iff_of_true
      · apply (gramIntrinsicCoreAttachmentPortsAt_mem_iff G _ _).mpr
        rw [freshDirty_freshIncomingSample p W π hd,gramFreshDamagedBlockOfEdge_old,
          freshDirty_oldLastBlock p W hd,gramFreshDirtyCoreGraphIso_old_val]
        exact ⟨hsf,hbG,.inr (congrArg M hu)⟩
      · exact .inr hu
    · rw [gramFreshDirtyTaggedEndpoint_not_block p W hd u hu,
        gramFreshOldEndpoint_target_last]
      rw [gramIntrinsicCoreAttachmentPortsAt_mem_iff G,
        freshDirty_newTargetSample p W π hd,freshDirty_newLastBlock p W π hd,gramFreshDirtyCoreGraphIso_old_val]
      have hSample : M u.val=.inl (gramFreshSampleClass p W π (Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))) ↔
          u.val=b₀ := by
        change M u.val=M b₀ ↔ u.val=b₀
        exact (gramFreshDamagedVertexMap_injective p W π).eq_iff
      have hBlock : M u.val≠.inr (gramFreshNewDirtyBlock p W π hd) :=
        gramFreshDamagedVertexMap_ne_newDirty p W π hd u.val
      have hsG' : GramIntrinsicBridgeCore G
          (.inl (gramFreshSampleClass p W π (Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))))) := hsG
      simp only [hsG',hbn,true_and,hSample,hBlock,hu,or_false]
  · rw [gramFreshDirtyTaggedEndpoint_other p W hd u x hx]
    rw [gramIntrinsicCoreAttachmentPortsAt_mem_iff G,
      gramIntrinsicCoreAttachmentPortsAt_mem_iff H]
    rw [gramFreshOldEndpoint_sampleClass p W π x,
      freshDirty_oldEndpointBlock_other p W π hd x hx,gramFreshDirtyCoreGraphIso_old_val]
    change (GramIntrinsicBridgeCore G (M (.inl (gramSampleEndpointClass H x))) ∧
      GramIntrinsicBridgeCore G (M (.inr (gramIntrinsicDamagedBlockOfEdge H x.1))) ∧
      (M u.val=M (.inl (gramSampleEndpointClass H x)) ∨ M u.val=M (.inr (gramIntrinsicDamagedBlockOfEdge H x.1)))) ↔ _
    rw [gramFreshDirtyBridgeCore_old_iff p W π hd hne,
      gramFreshDirtyBridgeCore_old_iff p W π hd hne,
      (gramFreshDamagedVertexMap_injective p W π).eq_iff,
      (gramFreshDamagedVertexMap_injective p W π).eq_iff]

/-- Every new port at a mapped OLD core vertex has a literal old preimage.
The two middle endpoints cannot be mislabeled as ports at the other end. -/
theorem gramFreshDirtyTaggedEndpoint_surjective_at (u : GramIntrinsicCoreVertex H)
    (x : GramSampleEndpoint (n+2))
    (hx : x∈gramIntrinsicCoreAttachmentPortsAt G (C (.inl u))) :
    ∃y : GramSampleEndpoint (n+1),gramFreshDirtyTaggedEndpoint p W hd u y=x := by
  have hInc := (gramIntrinsicCoreAttachmentPortsAt_mem_iff G
    (C (.inl u)) x).mp hx
  have huEdge := hInc.2.2
  rw [gramFreshDirtyCoreGraphIso_old_val] at huEdge
  rcases gramFreshEndpoint_cases n x with ⟨y,rfl⟩|rfl|rfl
  · by_cases hy : y=(Fin.last n,1)
    · subst y
      rw [gramFreshOldEndpoint_target_last,freshDirty_newTargetSample p W π hd,freshDirty_newLastBlock p W π hd] at huEdge
      have hu : u.val≠a₀ := by
        intro h
        rcases huEdge with hs|hb
        · have hs' : M u.val=M b₀ := hs
          have hh : a₀=b₀ := (gramFreshDamagedVertexMap_injective p W π) ((congrArg M h).symm.trans hs')
          cases hh
        · exact gramFreshDamagedVertexMap_ne_newDirty p W π hd u.val hb
      exact ⟨(Fin.last n,1),gramFreshDirtyTaggedEndpoint_not_block p W hd u hu _⟩
    · exact ⟨y,gramFreshDirtyTaggedEndpoint_other p W hd u y hy⟩
  · change M u.val=.inl (Quotient.mk (gramFreshInsertedPattern p W π).sample (Fin.last (n+1))) ∨
      M u.val=.inr (gramIntrinsicDamagedBlockOfEdge G (Fin.last (n+1))) at huEdge
    rw [gramFreshNewSampleClass_mk,freshDirty_newLastBlock p W π hd] at huEdge
    rcases huEdge with hs|hb
    · exact False.elim (gramFreshDamagedVertexMap_ne_fresh p W π u.val hs)
    · exact False.elim (gramFreshDamagedVertexMap_ne_newDirty p W π hd u.val hb)
  · rw [freshDirty_freshIncomingSample p W π hd,gramFreshDamagedBlockOfEdge_old,freshDirty_oldLastBlock p W hd] at huEdge
    rcases huEdge with hs|hb
    · exact False.elim (gramFreshDamagedVertexMap_ne_fresh p W π u.val hs)
    · have hu : u.val=a₀ := (gramFreshDamagedVertexMap_injective p W π) hb
      exact ⟨(Fin.last n,1),gramFreshDirtyTaggedEndpoint_block p W hd u hu⟩

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_tagged_ports` -/

section

/-! # Actual tagged-port and declared-pair transport in dirty contraction

The original tag remains separate from its literal endpoint. The split
incidence uses the appropriate endpoint at each old tag. Reverse singleton
transport derives its dirty-old input, retaining the explicit nonloop
branch. Coordinate-pair annotations transport without any oldclean test.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance freshDirtyTaggedQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance freshDirtyTaggedCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2))
variable (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
variable (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
  Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
local notation "H" => gramMinimalPattern W
local notation "G" => gramFreshInsertedPattern p W π
local notation "C" => gramFreshDirtyCoreGraphIso p W π hd hne
local notation "A" => gramFreshDirtyCoreAttachmentEquiv p W π hd hne

noncomputable def gramFreshDirtyTaggedCorePort (z : GramIntrinsicTaggedCorePort H) :
    GramIntrinsicTaggedCorePort G :=
  ⟨A z.1,⟨gramFreshDirtyTaggedEndpoint p W hd z.1.val z.2.val,
    (gramFreshDirtyTaggedEndpoint_mem_iff p W π hd hne z.1.val z.2.val).mpr z.2.property⟩⟩

@[simp] theorem gramFreshDirtyTaggedCorePort_attachment (z : GramIntrinsicTaggedCorePort H) :
    (gramFreshDirtyTaggedCorePort p W π hd hne z).1=A z.1 := rfl

@[simp] theorem gramFreshDirtyTaggedCorePort_original (z : GramIntrinsicTaggedCorePort H) :
    gramIntrinsicTaggedCorePort_original (gramFreshDirtyTaggedCorePort p W π hd hne z)=
      gramFreshDirtyTaggedEndpoint p W hd z.1.val (gramIntrinsicTaggedCorePort_original z) := rfl

theorem gramFreshDirtyTaggedCorePort_bijective :
    Function.Bijective (gramFreshDirtyTaggedCorePort p W π hd hne) := by
  constructor
  · rintro ⟨u,⟨x,hx⟩⟩ ⟨v,⟨y,hy⟩⟩ h
    have ht : A u=A v := congrArg Sigma.fst h
    have hu : u=v := (A).injective ht
    subst v
    have ho : gramFreshDirtyTaggedEndpoint p W hd u.val x=
        gramFreshDirtyTaggedEndpoint p W hd u.val y :=
      congrArg gramIntrinsicTaggedCorePort_original h
    have hxy := gramFreshDirtyTaggedEndpoint_injective p W hd u.val ho
    subst y
    rfl
  · intro z
    let u := (A).symm z.1
    have hu : A u=z.1 := (A).apply_symm_apply z.1
    have hut : C (.inl u.val)=z.1.val := congrArg Subtype.val hu
    have hx : z.2.val∈gramIntrinsicCoreAttachmentPortsAt G (C (.inl u.val)) :=
      (congrArg (fun v : GramIntrinsicCoreVertex G => z.2.val∈gramIntrinsicCoreAttachmentPortsAt G v) hut).mpr z.2.property
    obtain ⟨y,hy⟩ := gramFreshDirtyTaggedEndpoint_surjective_at p W π hd hne u.val z.2.val hx
    have hyG : gramFreshDirtyTaggedEndpoint p W hd u.val y∈
        gramIntrinsicCoreAttachmentPortsAt G (C (.inl u.val)) :=
      (congrArg (fun x : GramSampleEndpoint (n+2) => x∈gramIntrinsicCoreAttachmentPortsAt G (C (.inl u.val))) hy).mpr hx
    have hyH := (gramFreshDirtyTaggedEndpoint_mem_iff p W π hd hne u.val y).mp hyG
    refine ⟨⟨u,⟨y,hyH⟩⟩,tagged_port_data_injective G ?_⟩
    exact Prod.ext hu hy

/-- The two original tags at a split incidence are not merged. -/
noncomputable def gramFreshDirtyTaggedCorePortEquiv :
    GramIntrinsicTaggedCorePort H ≃ GramIntrinsicTaggedCorePort G :=
  Equiv.ofBijective (gramFreshDirtyTaggedCorePort p W π hd hne)
    (gramFreshDirtyTaggedCorePort_bijective p W π hd hne)

@[simp] theorem gramFreshDirtyTaggedCorePortEquiv_original (z : GramIntrinsicTaggedCorePort H) :
    gramIntrinsicTaggedCorePort_original (gramFreshDirtyTaggedCorePortEquiv p W π hd hne z)=
      gramFreshDirtyTaggedEndpoint p W hd z.1.val (gramIntrinsicTaggedCorePort_original z) := rfl

end

private theorem dirty_original_port_cast {j : ℕ} {A : Type*} {p q : GramWickPattern j}
    (h : p=q) (e : A≃GramIntrinsicTaggedCorePort p) (z : A) :
    gramIntrinsicTaggedCorePort_original
      ((congrArg (fun r => A≃GramIntrinsicTaggedCorePort r) h).mp e z)=
        gramIntrinsicTaggedCorePort_original (e z) := by
  subst q
  rfl

private theorem dirty_coordinate_support_cast {j : ℕ} {A : Type*} {p q : GramWickPattern j}
    (h : p=q) (e : A≃Quotient p.coordinate) (C : A) :
    coordinateEdgeSupport q ((congrArg (fun r => A≃Quotient r.coordinate) h).mp e C)=
      coordinateEdgeSupport p (e C) := by
  subst q
  rfl

section
variable {n : ℕ} (p : GramWickPattern (n+2)) (W : GramPatternPairing p)
variable (hsingle : ∀j,p.sample.r (Fin.last (n+1)) j→ j=Fin.last (n+1))

/-- The actual singleton restriction keeps every coordinate class; no
clean/dirty predicate on a declared old pair is required. -/
noncomputable def gramDirtySingletonErasedCoordinateClassEquiv :
    Quotient (gramFreshSingletonErasedPattern p W hsingle).coordinate ≃
      Quotient (gramMinimalPattern W).coordinate := by
  let e := gramFreshCoordinateClass (gramFreshSingletonErasedPattern p W hsingle)
    (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)
  exact (congrArg (fun r : GramWickPattern (n+2) =>
    Quotient (gramFreshSingletonErasedPattern p W hsingle).coordinate ≃ Quotient r.coordinate)
      (gramFreshSingletonErasedPattern_reinsert p W hsingle)).mp e

theorem gramDirtySingletonErasedCoordinateClass_support
    (C : Quotient (gramFreshSingletonErasedPattern p W hsingle).coordinate) :
    coordinateEdgeSupport (gramMinimalPattern W) (gramDirtySingletonErasedCoordinateClassEquiv p W hsingle C)=
      gramFreshExpandedSupport n (coordinateEdgeSupport (gramFreshSingletonErasedPattern p W hsingle) C) := by
  exact (dirty_coordinate_support_cast (gramFreshSingletonErasedPattern_reinsert p W hsingle)
    (gramFreshCoordinateClass (gramFreshSingletonErasedPattern p W hsingle)
      (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)) C).trans
    (gramFreshCoordinateClass_support (gramFreshSingletonErasedPattern p W hsingle)
      (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle) C)

noncomputable def gramDirtySingletonErasedDeclaredPair
    (B : Finset (Quotient (gramFreshSingletonErasedPattern p W hsingle).coordinate)) :
    Finset (Quotient (gramMinimalPattern W).coordinate) :=
  B.map (gramDirtySingletonErasedCoordinateClassEquiv p W hsingle).toEmbedding

@[simp] theorem gramDirtySingletonErasedDeclaredPair_card
    (B : Finset (Quotient (gramFreshSingletonErasedPattern p W hsingle).coordinate)) :
    (gramDirtySingletonErasedDeclaredPair p W hsingle B).card=B.card := by
  simp only [gramDirtySingletonErasedDeclaredPair,Finset.card_map]

variable (hncovered : Fin.last (n+1)∉gramIntrinsicCoveredEdges (gramMinimalPattern W))
variable (hne : GramDirtySingletonErasedNonloop p W hsingle)

/-- Reverse of the actual nonloop dirty tagged subdivision, with its
dirty-old hypothesis proved by noncovered reflection. -/
noncomputable def gramDirtySingletonErasedTaggedPortEquiv :
    GramIntrinsicTaggedCorePort (gramFreshSingletonErasedPattern p W hsingle) ≃
      GramIntrinsicTaggedCorePort (gramMinimalPattern W) := by
  let e := gramFreshDirtyTaggedCorePortEquiv (gramFreshSingletonErasedPattern p W hsingle)
    (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)
    (gramDirtySingletonErased_last_dirty p W hsingle hncovered) hne
  exact (congrArg (fun r : GramWickPattern (n+2) =>
    GramIntrinsicTaggedCorePort (gramFreshSingletonErasedPattern p W hsingle) ≃ GramIntrinsicTaggedCorePort r)
      (gramFreshSingletonErasedPattern_reinsert p W hsingle)).mp e

@[simp] theorem gramDirtySingletonErasedTaggedPortEquiv_original
    (z : GramIntrinsicTaggedCorePort (gramFreshSingletonErasedPattern p W hsingle)) :
    gramIntrinsicTaggedCorePort_original (gramDirtySingletonErasedTaggedPortEquiv p W hsingle hncovered hne z)=
      gramFreshDirtyTaggedEndpoint (gramFreshSingletonErasedPattern p W hsingle)
        (gramFreshSingletonErasedPairing p W hsingle)
        (gramDirtySingletonErased_last_dirty p W hsingle hncovered) z.1.val
          (gramIntrinsicTaggedCorePort_original z) := by
  exact (dirty_original_port_cast (gramFreshSingletonErasedPattern_reinsert p W hsingle)
    (gramFreshDirtyTaggedCorePortEquiv (gramFreshSingletonErasedPattern p W hsingle)
      (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)
      (gramDirtySingletonErased_last_dirty p W hsingle hncovered) hne) z).trans
    (gramFreshDirtyTaggedCorePortEquiv_original (gramFreshSingletonErasedPattern p W hsingle)
      (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)
      (gramDirtySingletonErased_last_dirty p W hsingle hncovered) hne z)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_tagged_segments` -/

section

/-! # Actual dirty tag membership in true physical segments

The sample and block tags of the selected original endpoint take opposite
ends of the inserted three-incidence chain. Both collapse to the same
actual old edge. Every other original incidence is retained. No independent
segment label or endpoint deduplication is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance dirtyTaggedSegmentQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance dirtyTaggedSegmentCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (π : Equiv.Perm (Fin 2))
  (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
  (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
    Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
local notation "old" => gramMinimalPattern W
local notation "new" => gramFreshInsertedPattern p W π
local notation "oldB" => gramFreshDirtyOldBlockCore p W hd
local notation "oldS" => gramFreshDirtyOldTargetCore p W hd hne
local notation "f" => gramFreshDirtyCoreGraphIso p W π hd hne
local notation "hab" => gramFreshDirtyCore_subdivision_edge p W hd hne
local notation "T" => gramFreshDirtyTaggedCorePortEquiv p W π hd hne

private theorem dirtyTag_oldLastBlock :
    gramIntrinsicDamagedBlockOfEdge old (Fin.last n)=gramFreshOldDirtyBlock p W hd :=
  gramIntrinsicDamagedBlock_mem_unique old (gramMinimalPairing W) _ _ _
    (gramIntrinsicDamagedBlockOfEdge_mem old _) (Finset.mem_singleton_self _)

private theorem dirtyTag_oldTargetSample :
    gramSampleEndpointClass old (Fin.last n,1)=Quotient.mk (old).sample (0 : Fin (n+1)) := by
  change Quotient.mk (old).sample (nextIndex (Fin.last n))=_
  rw [nextIndex_last]

private theorem dirtyTag_newLastBlock :
    gramIntrinsicDamagedBlockOfEdge new (Fin.last (n+1))=gramFreshNewDirtyBlock p W π hd :=
  gramIntrinsicDamagedBlock_mem_unique new (gramFreshInsertedPairing p W π) _ _ _
    (gramIntrinsicDamagedBlockOfEdge_mem new _) (Finset.mem_singleton_self _)

private theorem dirtyTag_newTargetSample :
    gramSampleEndpointClass new (Fin.last (n+1),1)=
      gramFreshSampleClass p W π (Quotient.mk (old).sample (0 : Fin (n+1))) := by
  change Quotient.mk (new).sample (nextIndex (Fin.last (n+1)))=_
  rw [nextIndex_last]
  exact gramFreshSampleClass_zero p W π

private theorem dirtyTag_freshIncomingSample :
    gramSampleEndpointClass new ((Fin.last n).castSucc,1)=gramFreshNewSampleClass p W π := by
  change Quotient.mk (new).sample (nextIndex (Fin.last n).castSucc)=_
  rw [freshNextOldLast,gramFreshNewSampleClass_mk]

include hne in
private theorem dirtyTag_selected_iff (x : GramSampleEndpoint (n+1)) :
    gramIntrinsicEndpointEdge old x=s((oldB).val,(oldS).val) ↔ x=(Fin.last n,1) := by
  constructor
  · intro h
    change s(Sum.inl (gramSampleEndpointClass old x),
      Sum.inr (gramIntrinsicDamagedBlockOfEdge old x.1))=
      s(Sum.inr (gramFreshOldDirtyBlock p W hd),Sum.inl (Quotient.mk (old).sample (0 : Fin (n+1)))) at h
    rcases Sym2.eq_iff.mp h with ⟨hbad,_⟩|⟨hs,hb⟩
    · cases hbad
    · have hB := Sum.inr.inj hb
      have he : x.1=Fin.last n := Finset.mem_singleton.mp (by
        change x.1∈gramIntrinsicDamagedBlockEdges old (gramFreshOldDirtyBlock p W hd)
        rw [←hB]
        exact gramIntrinsicDamagedBlockOfEdge_mem old x.1)
      rcases x with ⟨e,s⟩
      change e=Fin.last n at he
      subst e
      fin_cases s
      · have hh : Quotient.mk (old).sample (Fin.last n)=Quotient.mk (old).sample (0 : Fin (n+1)) :=
          Sum.inl.inj hs
        exact False.elim (hne hh)
      · rfl
  · rintro rfl
    unfold gramIntrinsicEndpointEdge
    rw [dirtyTag_oldLastBlock p W hd,dirtyTag_oldTargetSample]
    exact Sym2.eq_swap

private theorem dirtyTag_path_ambient (j : Fin 3) :
    Sym2.map Subtype.val ((f).mapEdgeSet
      (graphSubdivisionPathEdge (gramIntrinsicCoreGraph old) (a:=oldB) (b:=oldS) j)).val=
      if j=0 then s(gramFreshDamagedVertexMap p W π (oldB).val,
        Sum.inl (gramFreshNewSampleClass p W π)) else
      if j=1 then s((Sum.inl (gramFreshNewSampleClass p W π) : GramIntrinsicDamagedVertex new),
        Sum.inr (gramFreshNewDirtyBlock p W π hd)) else
        s((Sum.inr (gramFreshNewDirtyBlock p W π hd) : GramIntrinsicDamagedVertex new),
          gramFreshDamagedVertexMap p W π (oldS).val) := by
  fin_cases j <;> rfl

private theorem dirtyTag_retained_ambient
    (e : {e : GramIntrinsicCorePhysicalEdge old // e.val≠s(oldB,oldS)}) :
    Sym2.map Subtype.val ((f).mapEdgeSet
      (graphSubdivisionRetainedEdge (gramIntrinsicCoreGraph old) e)).val=
      Sym2.map (gramFreshDamagedVertexMap p W π) (Sym2.map Subtype.val e.val.val) := by
  change Sym2.map Subtype.val (Sym2.map f (Sym2.map Sum.inl e.val.val))=_
  simp only [Sym2.map_map]
  rfl

private theorem dirtyTag_oldEndpointBlock_other (x : GramSampleEndpoint (n+1))
    (hx : x≠(Fin.last n,1)) :
    gramIntrinsicDamagedBlockOfEdge new (gramFreshOldEndpoint n x).1=
      gramFreshDamagedBlockMap p W π (gramIntrinsicDamagedBlockOfEdge old x.1) := by
  rcases x with ⟨e,s⟩
  fin_cases s
  · change gramIntrinsicDamagedBlockOfEdge new (gramFreshOldEndpoint n (e,0)).1=_
    rw [gramFreshOldEndpoint_source]
    exact gramFreshDamagedBlockOfEdge_old p W π e
  · change (e,(1 : Fin 2))≠(Fin.last n,1) at hx
    have he : e≠Fin.last n := fun h=>hx (Prod.ext h rfl)
    change gramIntrinsicDamagedBlockOfEdge new (gramFreshOldEndpoint n (e,1)).1=_
    rw [gramFreshOldEndpoint_target_other n e he]
    exact gramFreshDamagedBlockOfEdge_old p W π e

/-- Every actual transported dirty tag has exactly its old physical edge
under the genuine subdivision collapse, including duplicate S/B tags. -/
theorem gramFreshDirtyTaggedPortPhysicalEdge_collapse
    (z : GramIntrinsicTaggedCorePort old) :
    gramFreshDirtyPhysicalEdgeCollapse p W π hd hne
      (gramIntrinsicTaggedCorePortPhysicalEdge new (T z))=
        gramIntrinsicTaggedCorePortPhysicalEdge old z := by
  by_cases hx : gramIntrinsicTaggedCorePort_original z=(Fin.last n,1)
  · have hOld : gramIntrinsicTaggedCorePortPhysicalEdge old z=
        (Subtype.mk s(oldB,oldS) hab : GramIntrinsicCorePhysicalEdge old) := by
      apply taggedPhysicalEdge_ext
      rw [gramIntrinsicTaggedCorePortPhysicalEdge_ambient]
      exact (dirtyTag_selected_iff p W hd hne _).mpr hx
    have hm := (gramIntrinsicCoreAttachmentPortsAt_mem_iff old
      (gramIntrinsicTaggedCorePort_attachment z) (gramIntrinsicTaggedCorePort_original z)).mp z.2.property
    rw [hx,dirtyTag_oldLastBlock p W hd,dirtyTag_oldTargetSample] at hm
    rcases hm.2.2 with hs|hb
    · have hnb : z.1.val.val≠Sum.inr (gramFreshOldDirtyBlock p W hd) := by
        intro h
        cases hs.symm.trans h
      have he : gramIntrinsicTaggedCorePortPhysicalEdge new (T z)=
          (f).mapEdgeSet (graphSubdivisionPathEdge (gramIntrinsicCoreGraph old) (a:=oldB) (b:=oldS) 2) := by
        apply taggedPhysicalEdge_ext
        rw [gramIntrinsicTaggedCorePortPhysicalEdge_ambient,gramFreshDirtyTaggedCorePortEquiv_original,
          gramFreshDirtyTaggedEndpoint_not_block p W hd z.1.val hnb,hx,
          gramFreshOldEndpoint_target_last,dirtyTag_path_ambient]
        simp only [show (2 : Fin 3)≠0 from by decide,show (2 : Fin 3)≠1 from by decide,ite_false]
        unfold gramIntrinsicEndpointEdge
        rw [dirtyTag_newTargetSample p W π,dirtyTag_newLastBlock p W π hd]
        exact Sym2.eq_swap
      rw [he,gramFreshDirtyPhysicalEdgeCollapse,Equiv.symm_apply_apply,
        graphSubdivisionEdgeCollapse_path,hOld]
    · have he : gramIntrinsicTaggedCorePortPhysicalEdge new (T z)=
          (f).mapEdgeSet (graphSubdivisionPathEdge (gramIntrinsicCoreGraph old) (a:=oldB) (b:=oldS) 0) := by
        apply taggedPhysicalEdge_ext
        rw [gramIntrinsicTaggedCorePortPhysicalEdge_ambient,gramFreshDirtyTaggedCorePortEquiv_original,
          hx,gramFreshDirtyTaggedEndpoint_block p W hd z.1.val hb,dirtyTag_path_ambient]
        simp only [ite_true]
        unfold gramIntrinsicEndpointEdge
        rw [dirtyTag_freshIncomingSample p W π,gramFreshDamagedBlockOfEdge_old,
          dirtyTag_oldLastBlock p W hd]
        exact Sym2.eq_swap
      rw [he,gramFreshDirtyPhysicalEdgeCollapse,Equiv.symm_apply_apply,
        graphSubdivisionEdgeCollapse_path,hOld]
  · let e : {e : GramIntrinsicCorePhysicalEdge old // e.val≠s(oldB,oldS)} :=
      ⟨gramIntrinsicTaggedCorePortPhysicalEdge old z,by
        intro h
        apply hx
        apply (dirtyTag_selected_iff p W hd hne _).mp
        have hh := congrArg (Sym2.map (Subtype.val : GramIntrinsicCoreVertex old→ GramIntrinsicDamagedVertex old)) h
        rw [gramIntrinsicTaggedCorePortPhysicalEdge_ambient] at hh
        exact hh⟩
    have he : gramIntrinsicTaggedCorePortPhysicalEdge new (T z)=
        (f).mapEdgeSet (graphSubdivisionRetainedEdge (gramIntrinsicCoreGraph old) e) := by
      apply taggedPhysicalEdge_ext
      rw [gramIntrinsicTaggedCorePortPhysicalEdge_ambient,gramFreshDirtyTaggedCorePortEquiv_original,
        gramFreshDirtyTaggedEndpoint_other p W hd z.1.val _ hx,dirtyTag_retained_ambient,
        gramIntrinsicTaggedCorePortPhysicalEdge_ambient]
      unfold gramIntrinsicEndpointEdge
      rw [gramFreshOldEndpoint_sampleClass p W π,
        dirtyTag_oldEndpointBlock_other p W π _ hx]
      rfl
    rw [he,gramFreshDirtyPhysicalEdgeCollapse,Equiv.symm_apply_apply,
      graphSubdivisionEdgeCollapse_retained]

/-- Actual true component labels commute with the dirty tagged-port map;
no independently chosen component label is a premise. -/
theorem gramFreshDirtyTaggedPort_segment (z : GramIntrinsicTaggedCorePort old) :
    gramIntrinsicCoreBoundarySegmentProjection new
        (gramIntrinsicTaggedCorePortBoundary new (T z))=
      gramFreshDirtySegmentEquiv p W π hd hne
        (gramIntrinsicCoreBoundarySegmentProjection old
          (gramIntrinsicTaggedCorePortBoundary old z)) := by
  apply (gramFreshDirtySegmentEquiv p W π hd hne).symm.injective
  rw [Equiv.symm_apply_apply,←gramIntrinsicTaggedCorePortPhysicalEdge_segment,
    gramFreshDirtySegmentEquiv_symm_at_edge,gramFreshDirtyTaggedPortPhysicalEdge_collapse,
    gramIntrinsicTaggedCorePortPhysicalEdge_segment]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
