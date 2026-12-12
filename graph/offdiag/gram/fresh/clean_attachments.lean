import graph.offdiag.gram.fresh.dirty
import graph.offdiag.gram.intrinsic.bridge_core
import graph.offdiag.gram.intrinsic.core_ports
import graph.graph.root_wedge_transport
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import graph.offdiag.gram.intrinsic.core
import graph.tree.wedge

/-!
# Clean attachments

This module collects the following parts, each in its own section:

- `dirty_loops`: Literal dirty loops survive a nonloop fresh-sample split
- `dirty_attachments`: Actual enriched core marks under a dirty nonloop subdivision
- `clean_graph_wedge`: Actual clean-leaf incidence wedge under fresh-sample insertion
- `clean_core`: The actual canonical core survives a clean fresh-sample leaf
- `clean_loops`: Literal dirty loops under an actual clean fresh-sample insertion
- `clean_attachments`: Actual enriched attachment marks survive a clean fresh sample leaf
-/

/-! ## `dirty_loops` -/

section

/-! # Literal dirty loops survive a nonloop fresh-sample split

The split old edge and the new edge are both nonloops. All other actual
original dirty loops keep their old source sample and literal edge index.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2))

noncomputable def gramFreshDirtyOldEdge (e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π) :=
  ⟨e.val.castSucc,(gramFreshDirtyEdge_old_iff p W π e.val).mpr e.property⟩

@[simp] theorem gramFreshDirtyOldEdge_val (e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    (gramFreshDirtyOldEdge p W π e).val=e.val.castSucc := rfl

theorem gramFreshDirtyOldEdge_injective : Function.Injective (gramFreshDirtyOldEdge p W π) := by
  intro e f h
  apply Subtype.ext
  exact Fin.castSucc_injective _ (congrArg Subtype.val h)

theorem gramFreshDirty_new_not_loop
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    ¬GramIntrinsicDirtyLoop (gramFreshInsertedPattern p W π) ⟨Fin.last (n+1),(gramFreshDirtyEdge_new_iff p W π).mpr hd⟩ := by
  change Quotient.mk ((gramFreshInsertedPattern p W π)).sample (Fin.last (n+1))≠
    Quotient.mk ((gramFreshInsertedPattern p W π)).sample (nextIndex (Fin.last (n+1)))
  rw [nextIndex_last,gramFreshNewSampleClass_mk,gramFreshSampleClass_zero]
  exact gramFreshNewSampleClass_ne_old p W π _

variable (hne : Quotient.mk ((gramMinimalPattern W)).sample (Fin.last n)≠Quotient.mk ((gramMinimalPattern W)).sample (0 : Fin (n+1)))
include hne

theorem gramFreshDirtyLoop_old_iff (e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    GramIntrinsicDirtyLoop (gramFreshInsertedPattern p W π) (gramFreshDirtyOldEdge p W π e) ↔ GramIntrinsicDirtyLoop (gramMinimalPattern W) e := by
  by_cases he : e.val=Fin.last n
  · have ho : ¬GramIntrinsicDirtyLoop (gramMinimalPattern W) e := by
      change Quotient.mk ((gramMinimalPattern W)).sample e.val≠Quotient.mk ((gramMinimalPattern W)).sample (nextIndex e.val)
      simpa only [he,nextIndex_last] using hne
    have hn : ¬GramIntrinsicDirtyLoop (gramFreshInsertedPattern p W π) (gramFreshDirtyOldEdge p W π e) := by
      change Quotient.mk ((gramFreshInsertedPattern p W π)).sample e.val.castSucc≠
        Quotient.mk ((gramFreshInsertedPattern p W π)).sample (nextIndex e.val.castSucc)
      rw [he,freshNextOldLast,gramFreshSampleClass_mk,gramFreshNewSampleClass_mk]
      exact gramFreshOldSampleClass_ne_new p W π _
    exact iff_of_false hn ho
  · change Quotient.mk ((gramFreshInsertedPattern p W π)).sample e.val.castSucc=
        Quotient.mk ((gramFreshInsertedPattern p W π)).sample (nextIndex e.val.castSucc) ↔
      Quotient.mk ((gramMinimalPattern W)).sample e.val=Quotient.mk ((gramMinimalPattern W)).sample (nextIndex e.val)
    rw [freshNextOther n e.val he,gramFreshSampleClass_mk,gramFreshSampleClass_mk]
    exact (gramFreshSampleClass p W π).injective.eq_iff

/-- Every actual new dirty loop is an injected old dirty loop. -/
theorem gramFreshDirtyLoop_origin (d : gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π))
    (hd : GramIntrinsicDirtyLoop (gramFreshInsertedPattern p W π) d) :
    ∃e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W),
      GramIntrinsicDirtyLoop (gramMinimalPattern W) e ∧ gramFreshDirtyOldEdge p W π e=d := by
  rcases d with ⟨d,hdirty⟩
  induction d using Fin.lastCases with
  | last =>
    have hold := (gramFreshDirtyEdge_new_iff p W π).mp hdirty
    exact False.elim (gramFreshDirty_new_not_loop p W π hold hd)
  | cast e =>
    let eold : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W) := ⟨e,(gramFreshDirtyEdge_old_iff p W π e).mp hdirty⟩
    refine ⟨eold,(gramFreshDirtyLoop_old_iff p W π hne eold).mp hd,rfl⟩

noncomputable def gramFreshDirtyLoopEdgeEquiv :
    ↥(gramIntrinsicDirtyLoopEdges (gramMinimalPattern W)) ≃ ↥(gramIntrinsicDirtyLoopEdges (gramFreshInsertedPattern p W π)) :=
  Equiv.ofBijective
    (fun e => ⟨gramFreshDirtyOldEdge p W π e.val,by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      exact (gramFreshDirtyLoop_old_iff p W π hne e.val).mpr (Finset.mem_filter.mp e.property).2⟩)
    ⟨by
      intro e f h
      apply Subtype.ext
      exact gramFreshDirtyOldEdge_injective p W π (congrArg Subtype.val h),by
      intro d
      obtain ⟨e,he,hed⟩ := gramFreshDirtyLoop_origin p W π hne d.val (Finset.mem_filter.mp d.property).2
      exact ⟨⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩,Subtype.ext hed⟩⟩

@[simp] theorem gramFreshDirtyLoopEdgeEquiv_val (e : ↥(gramIntrinsicDirtyLoopEdges (gramMinimalPattern W))) :
    (gramFreshDirtyLoopEdgeEquiv p W π hne e).val=gramFreshDirtyOldEdge p W π e.val := rfl

theorem gramFreshDirtyLoopEdgeEquiv_source (e : ↥(gramIntrinsicDirtyLoopEdges (gramMinimalPattern W))) :
    Quotient.mk ((gramFreshInsertedPattern p W π)).sample (gramFreshDirtyLoopEdgeEquiv p W π hne e).val.val=
      gramFreshSampleClass p W π (Quotient.mk ((gramMinimalPattern W)).sample e.val.val) :=
  gramFreshSampleClass_mk p W π e.val.val

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_attachments` -/

section

/-! # Actual enriched core marks under a dirty nonloop subdivision

Original degrees and dirty-loop neighbors are preserved. The two inserted
vertices have degree two and are not dirty-loop neighbors, so neither is
an attachment mark. No suppression/length-fiber claim is made here.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance freshDirtyAttachmentQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance freshDirtyAttachmentCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2))
variable (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
variable (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
  Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))

theorem gramFreshDirtyCoreBasicAttachments_old (y : GramIntrinsicCoreVertex (gramMinimalPattern W)) :
    (gramFreshDirtyCoreGraphIso p W π hd hne) (.inl y)∈gramIntrinsicCoreBasicAttachments (gramFreshInsertedPattern p W π) ↔ y∈gramIntrinsicCoreBasicAttachments (gramMinimalPattern W) := by
  simp only [gramIntrinsicCoreBasicAttachments,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [gramFreshDirtyCore_degree_old p W π hd hne y]

theorem gramFreshDirtyCoreBasicAttachments_new_not (i : Fin 2) :
    (gramFreshDirtyCoreGraphIso p W π hd hne) (.inr i)∉gramIntrinsicCoreBasicAttachments (gramFreshInsertedPattern p W π) := by
  simp only [gramIntrinsicCoreBasicAttachments,Finset.mem_filter,Finset.mem_univ,true_and,
    gramFreshDirtyCore_degree_new p W π hd hne i]
  decide

theorem gramFreshDirtyCoreLoopNeighborAttachments_old (y : GramIntrinsicCoreVertex (gramMinimalPattern W)) :
    (gramFreshDirtyCoreGraphIso p W π hd hne) (.inl y)∈gramIntrinsicCoreLoopNeighborAttachments (gramFreshInsertedPattern p W π) ↔
      y∈gramIntrinsicCoreLoopNeighborAttachments (gramMinimalPattern W) := by
  simp only [gramIntrinsicCoreLoopNeighborAttachments,Finset.mem_filter,Finset.mem_univ,true_and]
  let f := gramFreshDirtyLoopEdgeEquiv p W π hne
  have hm (e : ↥(gramIntrinsicDirtyLoopEdges (gramMinimalPattern W))) :
      (gramFreshDamagedVertexMap p W π) (.inl (Quotient.mk ((gramMinimalPattern W)).sample e.val.val))=
        .inl (Quotient.mk ((gramFreshInsertedPattern p W π)).sample (f e).val.val) :=
    congrArg Sum.inl (gramFreshDirtyLoopEdgeEquiv_source p W π hne e).symm
  constructor
  · rintro ⟨d,hloop,he⟩
    obtain ⟨e,hef⟩ := f.surjective ⟨d,hloop⟩
    have hed : (f e).val=d := congrArg Subtype.val hef
    refine ⟨e.val,e.property,gramFreshDamagedVertexMap_injective p W π ?_⟩
    change (gramFreshDamagedVertexMap p W π) y.val=.inl (Quotient.mk ((gramFreshInsertedPattern p W π)).sample d.val) at he
    rw [←hed,←hm e] at he
    exact he
  · rintro ⟨e,he,hy⟩
    let e' : ↥(gramIntrinsicDirtyLoopEdges (gramMinimalPattern W)) := ⟨e,he⟩
    refine ⟨(f e').val,(f e').property,?_⟩
    change (gramFreshDamagedVertexMap p W π) y.val=.inl (Quotient.mk ((gramFreshInsertedPattern p W π)).sample (f e').val.val)
    exact (congrArg (gramFreshDamagedVertexMap p W π) hy).trans (hm e')

theorem gramFreshDirtyCoreLoopNeighborAttachments_new_not (i : Fin 2) :
    (gramFreshDirtyCoreGraphIso p W π hd hne) (.inr i)∉gramIntrinsicCoreLoopNeighborAttachments (gramFreshInsertedPattern p W π) := by
  simp only [gramIntrinsicCoreLoopNeighborAttachments,Finset.mem_filter,Finset.mem_univ,true_and]
  rintro ⟨d,hloop,hv⟩
  obtain ⟨e,he,hed⟩ := gramFreshDirtyLoop_origin p W π hne d (Finset.mem_filter.mp hloop).2
  subst d
  fin_cases i
  · change ((gramFreshDirtyCoreGraphIso p W π hd hne) (.inr (0 : Fin 2))).val=
      .inl (Quotient.mk ((gramFreshInsertedPattern p W π)).sample (gramFreshDirtyOldEdge p W π e).val) at hv
    have hh : gramFreshNewSampleClass p W π=
        gramFreshSampleClass p W π (Quotient.mk ((gramMinimalPattern W)).sample e.val) := by
      apply Sum.inl.inj
      simpa only [gramFreshDirtyCoreGraphIso_zero_val,gramFreshDirtyOldEdge_val,gramFreshSampleClass_mk] using hv
    exact gramFreshNewSampleClass_ne_old p W π _ hh
  · change ((gramFreshDirtyCoreGraphIso p W π hd hne) (.inr (1 : Fin 2))).val=
      .inl (Quotient.mk ((gramFreshInsertedPattern p W π)).sample (gramFreshDirtyOldEdge p W π e).val) at hv
    have hh : (Sum.inr (gramFreshNewDirtyBlock p W π hd) : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π))=
        .inl (Quotient.mk ((gramFreshInsertedPattern p W π)).sample (gramFreshDirtyOldEdge p W π e).val) := by
      simpa only [gramFreshDirtyCoreGraphIso_one_val] using hv
    cases hh

theorem gramFreshDirtyCoreAttachments_old (y : GramIntrinsicCoreVertex (gramMinimalPattern W)) :
    (gramFreshDirtyCoreGraphIso p W π hd hne) (.inl y)∈gramIntrinsicCoreAttachments (gramFreshInsertedPattern p W π) ↔ y∈gramIntrinsicCoreAttachments (gramMinimalPattern W) := by
  simp only [gramIntrinsicCoreAttachments,Finset.mem_union,
    gramFreshDirtyCoreBasicAttachments_old p W π hd hne y,
    gramFreshDirtyCoreLoopNeighborAttachments_old p W π hd hne y]

theorem gramFreshDirtyCoreAttachments_new_not (i : Fin 2) :
    (gramFreshDirtyCoreGraphIso p W π hd hne) (.inr i)∉gramIntrinsicCoreAttachments (gramFreshInsertedPattern p W π) := by
  intro hi
  rcases Finset.mem_union.mp hi with hb|hl
  · exact gramFreshDirtyCoreBasicAttachments_new_not p W π hd hne i hb
  · exact gramFreshDirtyCoreLoopNeighborAttachments_new_not p W π hd hne i hl

include hd hne in
/-- The enriched attachment alphabet is unchanged under the actual nonloop split. -/
noncomputable def gramFreshDirtyCoreAttachmentEquiv :
    ↥(gramIntrinsicCoreAttachments (gramMinimalPattern W)) ≃ ↥(gramIntrinsicCoreAttachments (gramFreshInsertedPattern p W π)) :=
  Equiv.ofBijective
    (fun y => ⟨(gramFreshDirtyCoreGraphIso p W π hd hne) (.inl y.val),(gramFreshDirtyCoreAttachments_old p W π hd hne y.val).mpr y.property⟩)
    ⟨by
      intro x y h
      apply Subtype.ext
      exact Sum.inl.inj ((gramFreshDirtyCoreGraphIso p W π hd hne).injective (congrArg Subtype.val h)),by
      intro y
      obtain ⟨v,hv⟩ := (gramFreshDirtyCoreGraphIso p W π hd hne).toEquiv.surjective y.val
      cases v with
      | inl v =>
        have hmem : (gramFreshDirtyCoreGraphIso p W π hd hne) (.inl v)∈gramIntrinsicCoreAttachments (gramFreshInsertedPattern p W π) := hv.symm ▸ y.property
        exact ⟨⟨v,(gramFreshDirtyCoreAttachments_old p W π hd hne v).mp hmem⟩,Subtype.ext hv⟩
      | inr i =>
        exact False.elim (gramFreshDirtyCoreAttachments_new_not p W π hd hne i (hv.symm ▸ y.property))⟩

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_graph_wedge` -/

section

/-! # Actual clean-leaf incidence wedge under fresh-sample insertion

When the split last edge belongs to a genuine intrinsic clean block, every
old full incidence remains unchanged. The new sample has just that block
as neighbor. The actual inserted graph is the literal old graph wedged
with K2 at that block, with no supplied canonical-core stability premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance freshCleanWedgeQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2))
local notation "PO" => gramMinimalPattern W
local notation "PN" => gramFreshInsertedPattern p W π
local notation "vm" => gramFreshDamagedVertexMap p W π

/-- Actual membership in a clean block excludes the split edge from the
literal dirty domain. -/
theorem gramFreshLast_not_dirty_of_clean (B : GramIntrinsicCleanBlocks PO)
    (hB : Fin.last n∈gramIntrinsicCleanBlockEdges PO B) :
    Fin.last n∉gramIntrinsicDirtyOriginalEdges PO := by
  intro hd
  exact (Finset.mem_sdiff.mp hd).2
    (Finset.mem_biUnion.mpr ⟨B,Finset.mem_univ _,hB⟩)

private theorem freshExpandedSingleton (e : Fin (n+1)) (he : e≠Fin.last n) :
    gramFreshExpandedSupport n {e}={e.castSucc} := by
  simp [gramFreshExpandedSupport,Ne.symm he]

/-- All old actual dirty blocks have unchanged old-sample incidences in
the clean split case. This uses the genuine singleton support of the block. -/
theorem gramFreshCleanDirtyBlockSamples_old_iff
    (hnd : Fin.last n∉gramIntrinsicDirtyOriginalEdges PO)
    (e : gramIntrinsicDirtyOriginalEdges PO) (S : Quotient (PO).sample) :
    gramFreshSampleClass p W π S∈gramIntrinsicDamagedBlockSamples PN
      (gramFreshDamagedBlockMap p W π (.inr e)) ↔
        S∈gramIntrinsicDamagedBlockSamples PO (.inr e) := by
  have he : e.val≠Fin.last n := fun hh => hnd (hh ▸ e.property)
  change gramFreshSampleClass p W π S∈gramActiveSamples PN {e.val.castSucc} ↔
    S∈gramActiveSamples PO {e.val}
  rw [mem_gramActiveSamples,mem_gramActiveSamples,
    ←freshExpandedSingleton e.val he,gramFreshExpandedSupport_degree_old]

/-- No original dirty block acquires the fresh sample when the split
edge is clean. -/
theorem gramFreshCleanDirtyBlockSamples_new_not_mem
    (hnd : Fin.last n∉gramIntrinsicDirtyOriginalEdges PO)
    (e : gramIntrinsicDirtyOriginalEdges PO) :
    gramFreshNewSampleClass p W π∉gramIntrinsicDamagedBlockSamples PN
      (gramFreshDamagedBlockMap p W π (.inr e)) := by
  have he : e.val≠Fin.last n := fun hh => hnd (hh ▸ e.property)
  change gramFreshNewSampleClass p W π∉gramActiveSamples PN {e.val.castSucc}
  rw [mem_gramActiveSamples,←freshExpandedSingleton e.val he,gramFreshExpandedSupport_degree_new]
  simp [Ne.symm he]

theorem gramFreshCleanDamagedBlockSamples_old_iff
    (hnd : Fin.last n∉gramIntrinsicDirtyOriginalEdges PO)
    (D : GramIntrinsicDamagedBlock PO) (S : Quotient (PO).sample) :
    gramFreshSampleClass p W π S∈gramIntrinsicDamagedBlockSamples PN
      (gramFreshDamagedBlockMap p W π D) ↔
        S∈gramIntrinsicDamagedBlockSamples PO D := by
  cases D with
  | inl D => exact gramFreshIntrinsicCleanBlockSamples_old_iff p W π D S
  | inr e => exact gramFreshCleanDirtyBlockSamples_old_iff p W π hnd e S

noncomputable def gramFreshCleanDamagedBlockEquiv
    (hnd : Fin.last n∉gramIntrinsicDirtyOriginalEdges PO) :
    GramIntrinsicDamagedBlock PO≃GramIntrinsicDamagedBlock PN :=
  Equiv.ofBijective (gramFreshDamagedBlockMap p W π)
    ⟨gramFreshDamagedBlockMap_injective p W π,gramFreshCleanBlockMap_surjective p W π hnd⟩

/-- The whole old full graph is an induced literal subgraph. -/
noncomputable def gramFreshCleanOldGraphEmbedding
    (hnd : Fin.last n∉gramIntrinsicDirtyOriginalEdges PO) :
    gramIntrinsicDamagedGraph PO ↪g gramIntrinsicDamagedGraph PN where
  toFun := vm
  inj' := gramFreshDamagedVertexMap_injective p W π
  map_rel_iff' := by
    intro u v
    cases u with
    | inl S =>
      cases v with
      | inl T => rfl
      | inr D => exact gramFreshCleanDamagedBlockSamples_old_iff p W π hnd D S
    | inr D =>
      cases v with
      | inl S => exact gramFreshCleanDamagedBlockSamples_old_iff p W π hnd D S
      | inr E => rfl

/-- Its only old neighbor is the actual clean block containing the split
edge. The conclusion is literal vertex equality, including the block tag. -/
theorem gramFreshCleanNewSample_neighbor_iff (B : GramIntrinsicCleanBlocks PO)
    (hB : Fin.last n∈gramIntrinsicCleanBlockEdges PO B)
    (v : GramIntrinsicDamagedVertex PO) :
    (gramIntrinsicDamagedGraph PN).Adj (.inl (gramFreshNewSampleClass p W π)) (vm v) ↔
      v=.inr (.inl B) := by
  have hnd := gramFreshLast_not_dirty_of_clean p W B hB
  cases v with
  | inl S => simp [gramFreshDamagedVertexMap,gramIntrinsicDamagedGraph]
  | inr D =>
    cases D with
    | inl D =>
      change gramFreshNewSampleClass p W π∈gramIntrinsicDamagedBlockSamples PN
        (.inl (gramFreshIntrinsicCleanBlockEquiv p W π D)) ↔
          (Sum.inr (Sum.inl D) : GramIntrinsicDamagedVertex PO)=.inr (.inl B)
      rw [gramFreshIntrinsicCleanBlockSamples_new_iff]
      constructor
      · intro hD
        exact congrArg Sum.inr (gramIntrinsicDamagedBlock_mem_unique PO (gramMinimalPairing W)
          (Fin.last n) (.inl D) (.inl B) hD hB)
      · intro he
        have hD : D=B := Sum.inl.inj (Sum.inr.inj he)
        simpa only [hD] using hB
    | inr e =>
      exact iff_of_false (gramFreshCleanDirtyBlockSamples_new_not_mem p W π hnd e)
        (by intro h;cases h)

noncomputable def gramFreshCleanLeafVertex (B : GramIntrinsicCleanBlocks PO) (u : Fin 2) :
    GramIntrinsicDamagedVertex PN :=
  if u=0 then vm (.inr (.inl B)) else .inl (gramFreshNewSampleClass p W π)

noncomputable def gramFreshCleanLeafGraphEmbedding (B : GramIntrinsicCleanBlocks PO)
    (hB : Fin.last n∈gramIntrinsicCleanBlockEdges PO B) :
    SimpleGraph.completeGraph (Fin 2) ↪g gramIntrinsicDamagedGraph PN where
  toFun := gramFreshCleanLeafVertex p W π B
  inj' := by
    intro u v h
    fin_cases u <;> fin_cases v
    · rfl
    · exact False.elim (gramFreshDamagedVertexMap_ne_fresh p W π (.inr (.inl B)) h)
    · exact False.elim (gramFreshDamagedVertexMap_ne_fresh p W π (.inr (.inl B)) h.symm)
    · rfl
  map_rel_iff' := by
    intro u v
    have hadj : (gramIntrinsicDamagedGraph PN).Adj
        (vm (.inr (.inl B))) (.inl (gramFreshNewSampleClass p W π)) :=
      ((gramFreshCleanNewSample_neighbor_iff p W π B hB _).mpr rfl).symm
    change (gramIntrinsicDamagedGraph PN).Adj
      (gramFreshCleanLeafVertex p W π B u) (gramFreshCleanLeafVertex p W π B v) ↔u≠v
    fin_cases u <;> fin_cases v
    · exact iff_of_false (gramIntrinsicDamagedGraph PN).irrefl (by decide)
    · exact iff_of_true hadj (by decide)
    · exact iff_of_true hadj.symm (by decide)
    · exact iff_of_false (gramIntrinsicDamagedGraph PN).irrefl (by decide)

/-- The actual fresh clean-leaf graph is a K2 tree joined to the whole old
incidence graph, at the block containing the split last edge. -/
noncomputable def gramFreshCleanGraphRootWedge (B : GramIntrinsicCleanBlocks PO)
    (hB : Fin.last n∈gramIntrinsicCleanBlockEdges PO B) :
    GraphRootWedge (SimpleGraph.completeGraph (Fin 2)) (gramIntrinsicDamagedGraph PO)
      (gramIntrinsicDamagedGraph PN) where
  left := gramFreshCleanLeafGraphEmbedding p W π B hB
  right := gramFreshCleanOldGraphEmbedding p W π (gramFreshLast_not_dirty_of_clean p W B hB)
  leftRoot := 0
  rightRoot := .inr (.inl B)
  root_eq := rfl
  intersection u v := by
    fin_cases u
    · constructor
      · intro h
        change vm (.inr (.inl B))=vm v at h
        exact ⟨rfl,(gramFreshDamagedVertexMap_injective p W π h).symm⟩
      · rintro ⟨_,rfl⟩;rfl
    · constructor
      · intro h
        exact False.elim (gramFreshDamagedVertexMap_ne_fresh p W π v h.symm)
      · rintro ⟨h,_⟩
        norm_num at h
  vertices v := by
    rcases gramFreshCleanVertex_cases p W π (gramFreshLast_not_dirty_of_clean p W B hB) v with
      ⟨u,hu⟩|hu
    · exact .inr ⟨u,hu.symm⟩
    · exact .inl ⟨1,hu.symm⟩
  edges := by
    intro v w hvw
    rcases gramFreshCleanVertex_cases p W π (gramFreshLast_not_dirty_of_clean p W B hB) v with
      ⟨u,rfl⟩|rfl
    · rcases gramFreshCleanVertex_cases p W π (gramFreshLast_not_dirty_of_clean p W B hB) w with
        ⟨t,rfl⟩|rfl
      · exact .inr ⟨u,t,(gramFreshCleanOldGraphEmbedding p W π
          (gramFreshLast_not_dirty_of_clean p W B hB)).map_rel_iff.mp hvw,rfl,rfl⟩
      · have hu := (gramFreshCleanNewSample_neighbor_iff p W π B hB u).mp hvw.symm
        subst u
        exact .inl ⟨0,1,by decide,rfl,rfl⟩
    · rcases gramFreshCleanVertex_cases p W π (gramFreshLast_not_dirty_of_clean p W B hB) w with
        ⟨t,rfl⟩|rfl
      · have ht := (gramFreshCleanNewSample_neighbor_iff p W π B hB t).mp hvw
        subst t
        exact .inl ⟨1,0,by decide,rfl,rfl⟩
      · exact False.elim ((gramIntrinsicDamagedGraph PN).irrefl hvw)

/-- The attached two-vertex graph is an actual finite tree. -/
theorem gramFreshCleanLeafGraph_isTree : (SimpleGraph.completeGraph (Fin 2)).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨SimpleGraph.connected_top,?_⟩
  rw [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Nat.card_eq_fintype_card]
  norm_num

/-- Literal dirty vertices are exactly the injected old dirty vertices;
there is no additional dirty-block vertex in the clean split case. -/
theorem gramFreshCleanDirtyVertex_iff
    (hnd : Fin.last n∉gramIntrinsicDirtyOriginalEdges PO)
    (v : GramIntrinsicDamagedVertex PN) :
    (∃e : gramIntrinsicDirtyOriginalEdges PN,v=.inr (.inr e)) ↔
      ∃e : gramIntrinsicDirtyOriginalEdges PO,vm (.inr (.inr e))=v := by
  constructor
  · rintro ⟨⟨e,he⟩,rfl⟩
    induction e using Fin.lastCases with
    | last => exact False.elim (hnd ((gramFreshDirtyEdge_new_iff p W π).mp he))
    | cast e =>
      exact ⟨⟨e,(gramFreshDirtyEdge_old_iff p W π e).mp he⟩,rfl⟩
  · rintro ⟨e,rfl⟩
    exact ⟨⟨e.val.castSucc,(gramFreshDirtyEdge_old_iff p W π e.val).mpr e.property⟩,rfl⟩

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_core` -/

section

/-! # The actual canonical core survives a clean fresh-sample leaf

A split inside an existing clean block attaches precisely one sample leaf.
The actual one-root wedge and exact original dirty-vertex image transport
the protected set and the entire bridge-cut core, without a stability or
nonempty-protection premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance freshCleanCoreQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2)) (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (hB : Fin.last n∈gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B)

private theorem fresh_clean_dirty_image
    (v : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π)) :
    (∃ d : gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π),v=.inr (.inr d)) ↔
      ∃ y,(∃ d : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W),y=.inr (.inr d)) ∧
        (gramFreshCleanGraphRootWedge p W π B hB).right y=v := by
  have h := gramFreshCleanDirtyVertex_iff p W π
    (gramFreshLast_not_dirty_of_clean p W B hB) v
  constructor
  · intro hd
    obtain ⟨d,he⟩ := h.mp hd
    exact ⟨.inr (.inr d),⟨d,rfl⟩,he⟩
  · rintro ⟨y,⟨d,rfl⟩,he⟩
    exact h.mpr ⟨d,he⟩

theorem gramFreshCleanProtectedVertex_iff
    (v : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π)) :
    GramIntrinsicProtectedVertex (gramFreshInsertedPattern p W π) v ↔
      ∃ y,GramIntrinsicProtectedVertex (gramMinimalPattern W) y ∧
        (gramFreshCleanGraphRootWedge p W π B hB).right y=v :=
  (gramFreshCleanGraphRootWedge p W π B hB).protectedVertex_iff_exterior
    gramFreshCleanLeafGraph_isTree
    (fun y => ∃ d : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W),y=.inr (.inr d))
    (fun v => ∃ d : gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π),v=.inr (.inr d))
    (fresh_clean_dirty_image p W π B hB) v

theorem gramFreshCleanBridgeCore_iff
    (v : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π)) :
    GramIntrinsicBridgeCore (gramFreshInsertedPattern p W π) v ↔
      ∃ y,GramIntrinsicBridgeCore (gramMinimalPattern W) y ∧
        (gramFreshCleanGraphRootWedge p W π B hB).right y=v := by
  let E := gramFreshCleanGraphRootWedge p W π B hB
  have hh (hP : ∃ y,GramIntrinsicProtectedVertex (gramMinimalPattern W) y) :
      GramIntrinsicBridgeCore (gramFreshInsertedPattern p W π) v ↔
        ∃ y,GramIntrinsicBridgeCore (gramMinimalPattern W) y ∧ E.right y=v :=
    E.protectedCore_iff_exterior gramFreshCleanLeafGraph_isTree
      (gramIntrinsicDamagedGraph_connected (gramMinimalPattern W) (by omega))
      (fun y => ∃ d : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W),y=.inr (.inr d))
      (fun v => ∃ d : gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π),v=.inr (.inr d))
      (fresh_clean_dirty_image p W π B hB) hP v
  constructor
  · intro hv
    obtain ⟨z,hz⟩ := gramIntrinsicCore_exists_protected (gramFreshInsertedPattern p W π) (by omega) v hv
    obtain ⟨y,hy,_⟩ := (gramFreshCleanProtectedVertex_iff p W π B hB z).mp hz
    exact (hh ⟨y,hy⟩).mp hv
  · rintro ⟨y,hy,he⟩
    obtain ⟨z,hz⟩ := gramIntrinsicCore_exists_protected (gramMinimalPattern W) (by omega) y hy
    exact (hh ⟨z,hz⟩).mpr ⟨y,hy,he⟩

noncomputable def gramFreshCleanCoreVertexEquiv :
    GramIntrinsicCoreVertex (gramMinimalPattern W) ≃
      GramIntrinsicCoreVertex (gramFreshInsertedPattern p W π) :=
  Equiv.ofBijective
    (fun y => ⟨(gramFreshCleanGraphRootWedge p W π B hB).right y.val,
      (gramFreshCleanBridgeCore_iff p W π B hB _).mpr ⟨y.val,y.property,rfl⟩⟩)
    ⟨by
      intro y z h
      apply Subtype.ext
      exact (gramFreshCleanGraphRootWedge p W π B hB).right.injective (congrArg Subtype.val h),by
      intro v
      obtain ⟨y,hy,he⟩ := (gramFreshCleanBridgeCore_iff p W π B hB v.val).mp v.property
      exact ⟨⟨y,hy⟩,Subtype.ext he⟩⟩

@[simp] theorem gramFreshCleanCoreVertexEquiv_val
    (y : GramIntrinsicCoreVertex (gramMinimalPattern W)) :
    (gramFreshCleanCoreVertexEquiv p W π B hB y).val=
      (gramFreshCleanGraphRootWedge p W π B hB).right y.val := rfl

noncomputable def gramFreshCleanCoreGraphIso :
    gramIntrinsicCoreGraph (gramMinimalPattern W) ≃g
      gramIntrinsicCoreGraph (gramFreshInsertedPattern p W π) where
  toEquiv := gramFreshCleanCoreVertexEquiv p W π B hB
  map_rel_iff' := by
    intro y z
    exact (gramFreshCleanGraphRootWedge p W π B hB).right.map_rel_iff

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_loops` -/

section

/-! # Literal dirty loops under an actual clean fresh-sample insertion

No dirty original edge is introduced. Its old sample incidences and loop
status are preserved exactly, with original sample classes retained.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance freshCleanLoopQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2)) (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (hB : Fin.last n∈gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B)

noncomputable def gramFreshCleanDirtyEdgeEquiv :
    gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W) ≃
      gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π) := by
  let f : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W) →
      gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π) :=
    fun e => ⟨e.val.castSucc,(gramFreshDirtyEdge_old_iff p W π e.val).mpr e.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro e d h
    apply Subtype.ext
    exact Fin.castSucc_injective _ (congrArg Subtype.val h)
  · intro d
    obtain ⟨e,he⟩ := (gramFreshCleanDirtyVertex_iff p W π
      (gramFreshLast_not_dirty_of_clean p W B hB) (.inr (.inr d))).mp ⟨d,rfl⟩
    refine ⟨e,?_⟩
    change Sum.inr (Sum.inr (f e))=Sum.inr (Sum.inr d) at he
    exact Sum.inr.inj (Sum.inr.inj he)

@[simp] theorem gramFreshCleanDirtyEdgeEquiv_val
    (e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    (gramFreshCleanDirtyEdgeEquiv p W π B hB e).val=e.val.castSucc := rfl

theorem gramFreshCleanDirtyBlockSamples_image
    (e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    gramIntrinsicDamagedBlockSamples (gramFreshInsertedPattern p W π)
        (.inr (gramFreshCleanDirtyEdgeEquiv p W π B hB e))=
      (gramIntrinsicDamagedBlockSamples (gramMinimalPattern W) (.inr e)).image
        (gramFreshSampleClass p W π) := by
  have hnd := gramFreshLast_not_dirty_of_clean p W B hB
  ext T
  rcases gramFreshSampleClass_cases p W π T with ⟨S,rfl⟩|rfl
  · change gramFreshSampleClass p W π S∈gramIntrinsicDamagedBlockSamples
      (gramFreshInsertedPattern p W π) (gramFreshDamagedBlockMap p W π (.inr e)) ↔_
    rw [gramFreshCleanDirtyBlockSamples_old_iff p W π hnd e S]
    constructor
    · intro hS
      exact Finset.mem_image.mpr ⟨S,hS,rfl⟩
    · intro hS
      obtain ⟨U,hU,he⟩ := Finset.mem_image.mp hS
      exact (gramFreshSampleClass p W π).injective he ▸ hU
  · constructor
    · intro h
      exact False.elim (gramFreshCleanDirtyBlockSamples_new_not_mem p W π hnd e h)
    · intro h
      obtain ⟨S,_,he⟩ := Finset.mem_image.mp h
      exact False.elim (gramFreshOldSampleClass_ne_new p W π S he)

theorem gramFreshCleanDirtyLoop_iff
    (e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    GramIntrinsicDirtyLoop (gramFreshInsertedPattern p W π)
        (gramFreshCleanDirtyEdgeEquiv p W π B hB e) ↔
      GramIntrinsicDirtyLoop (gramMinimalPattern W) e := by
  let d := gramFreshCleanDirtyEdgeEquiv p W π B hB e
  have hc : (gramActiveSamples (gramFreshInsertedPattern p W π) {d.val}).card=
      (gramActiveSamples (gramMinimalPattern W) {e.val}).card := by
    change (gramIntrinsicDamagedBlockSamples (gramFreshInsertedPattern p W π) (.inr d)).card=_
    rw [gramFreshCleanDirtyBlockSamples_image p W π B hB e]
    exact Finset.card_image_of_injective _ (gramFreshSampleClass p W π).injective
  have ho := gramIntrinsic_single_edge_active_card (gramMinimalPattern W) e
  have hg := gramIntrinsic_single_edge_active_card (gramFreshInsertedPattern p W π) d
  change GramIntrinsicDirtyLoop _ d ↔_
  by_cases hd : GramIntrinsicDirtyLoop (gramFreshInsertedPattern p W π) d <;>
    by_cases he : GramIntrinsicDirtyLoop (gramMinimalPattern W) e <;>
      simp only [hd,he,ite_true,ite_false] at * <;> omega

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_attachments` -/

section

/-! # Actual enriched attachment marks survive a clean fresh sample leaf -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance freshCleanAttachmentQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance freshCleanAttachmentCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2)) (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (hB : Fin.last n∈gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B)

theorem gramFreshCleanCoreBasicAttachments_mem
    (y : GramIntrinsicCoreVertex (gramMinimalPattern W)) :
    gramFreshCleanCoreVertexEquiv p W π B hB y∈
        gramIntrinsicCoreBasicAttachments (gramFreshInsertedPattern p W π) ↔
      y∈gramIntrinsicCoreBasicAttachments (gramMinimalPattern W) := by
  simp only [gramIntrinsicCoreBasicAttachments,Finset.mem_filter,Finset.mem_univ,true_and]
  change ((gramIntrinsicCoreGraph (gramFreshInsertedPattern p W π)).degree
      (gramFreshCleanCoreGraphIso p W π B hB y)≤1 ∨
    3≤(gramIntrinsicCoreGraph (gramFreshInsertedPattern p W π)).degree
      (gramFreshCleanCoreGraphIso p W π B hB y)) ↔_
  rw [(gramFreshCleanCoreGraphIso p W π B hB).degree_eq y]

theorem gramFreshCleanCoreLoopNeighborAttachments_mem
    (y : GramIntrinsicCoreVertex (gramMinimalPattern W)) :
    gramFreshCleanCoreVertexEquiv p W π B hB y∈
        gramIntrinsicCoreLoopNeighborAttachments (gramFreshInsertedPattern p W π) ↔
      y∈gramIntrinsicCoreLoopNeighborAttachments (gramMinimalPattern W) := by
  simp only [gramIntrinsicCoreLoopNeighborAttachments,Finset.mem_filter,Finset.mem_univ,true_and]
  let f := gramFreshCleanDirtyEdgeEquiv p W π B hB
  let E := gramFreshCleanGraphRootWedge p W π B hB
  have hloop (e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
      f e∈gramIntrinsicDirtyLoopEdges (gramFreshInsertedPattern p W π) ↔
        e∈gramIntrinsicDirtyLoopEdges (gramMinimalPattern W) := by
    simp only [gramIntrinsicDirtyLoopEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    exact gramFreshCleanDirtyLoop_iff p W π B hB e
  have hm (e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
      E.right (.inl (Quotient.mk (gramMinimalPattern W).sample e.val))=
        .inl (Quotient.mk (gramFreshInsertedPattern p W π).sample (f e).val) := by
    change Sum.inl (gramFreshSampleClass p W π (Quotient.mk (gramMinimalPattern W).sample e.val))=
      Sum.inl (Quotient.mk (gramFreshInsertedPattern p W π).sample e.val.castSucc)
    exact congrArg Sum.inl (gramFreshSampleClass_mk p W π e.val).symm
  constructor
  · rintro ⟨d,hd,he⟩
    obtain ⟨e,rfl⟩ := f.surjective d
    refine ⟨e,(hloop e).mp hd,E.right.injective ?_⟩
    change E.right y.val=.inl (Quotient.mk (gramFreshInsertedPattern p W π).sample (f e).val) at he
    rw [←hm e] at he
    exact he
  · rintro ⟨e,he,hy⟩
    refine ⟨f e,(hloop e).mpr he,?_⟩
    change E.right y.val=.inl (Quotient.mk (gramFreshInsertedPattern p W π).sample (f e).val)
    exact (congrArg E.right hy).trans (hm e)

theorem gramFreshCleanCoreAttachments_mem
    (y : GramIntrinsicCoreVertex (gramMinimalPattern W)) :
    gramFreshCleanCoreVertexEquiv p W π B hB y∈
        gramIntrinsicCoreAttachments (gramFreshInsertedPattern p W π) ↔
      y∈gramIntrinsicCoreAttachments (gramMinimalPattern W) := by
  simp only [gramIntrinsicCoreAttachments,Finset.mem_union,
    gramFreshCleanCoreBasicAttachments_mem p W π B hB y,
    gramFreshCleanCoreLoopNeighborAttachments_mem p W π B hB y]

noncomputable def gramFreshCleanCoreAttachmentEquiv :
    gramIntrinsicCoreAttachments (gramMinimalPattern W) ≃
      gramIntrinsicCoreAttachments (gramFreshInsertedPattern p W π) :=
  (gramFreshCleanCoreVertexEquiv p W π B hB).subtypeEquiv
    (fun y => (gramFreshCleanCoreAttachments_mem p W π B hB y).symm)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
