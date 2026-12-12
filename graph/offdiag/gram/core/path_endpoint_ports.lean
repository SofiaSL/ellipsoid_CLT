import graph.offdiag.gram.core.path_graph_iso
import graph.offdiag.gram.intrinsic.core
import graph.graph.marked_edge_singleton_segment
import graph.offdiag.gram.intrinsic.bridge_core
import graph.offdiag.gram.intrinsic.core_ports
import graph.offdiag.gram.intrinsic.tagged_core_ports

/-!
# Path endpoint ports

This module collects the following parts, each in its own section:

- `path_core`: Actual protected cores under a genuine clean core-incidence stretch
- `path_core_degrees`: The actual induced clean-stretched core and its degrees
- `path_core_reflection`: Clean subdivision reflects every original protected-core vertex
- `path_loops`: Actual dirty-loop ports under a forward clean incidence stretch
- `path_attachments`: Actual enriched core marks under a forward clean core-edge stretch
- `path_endpoint_ports`: Literal physical endpoint fibers across a clean core subdivision
-/

/-! ## `path_core` -/

section

/-! # Actual protected cores under a genuine clean core-incidence stretch

BOTH old incidence endpoints are assumed to lie in the actual old core.
The graph operation itself was derived without this assumption. Actual
dirty flags are transported; possible new nonbridge protection is handled
by the proved generic protected-hull subdivision theorem.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

private def corePathDirtyTag {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicDamagedVertex p) : Prop :=
  ∃e : gramIntrinsicDirtyOriginalEdges p,v=.inr (.inr e)

private theorem corePath_protected_iso {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y}
    (f : G ≃g H) (D : X → Prop) (E : Y → Prop) (hD : ∀u,D u ↔ E (f u)) (u : X) :
    graphProtectedVertex G D u ↔ graphProtectedVertex H E (f u) := by
  constructor
  · rintro (hd|⟨v,hv,hnb⟩)
    · exact .inl ((hD u).mp hd)
    · exact .inr ⟨f v,f.map_rel_iff.mpr hv,fun hb => hnb ((graphIso_isBridge_iff f u v).mp hb)⟩
  · rintro (hd|⟨v,hv,hnb⟩)
    · exact .inl ((hD u).mpr hd)
    · obtain ⟨v,rfl⟩ := f.surjective v
      exact .inr ⟨v,f.map_rel_iff.mp hv,fun hb => hnb ((graphIso_isBridge_iff f u v).mpr hb)⟩

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))

@[simp] theorem gramCorePathGraphIso_old (v : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    gramCorePathGraphIso p W B S A π (.inl v)=gramCorePathDamagedVertexMap p W B S A π v := rfl
@[simp] theorem gramCorePathGraphIso_zero :
    gramCorePathGraphIso p W B S A π (.inr 0)=.inl (gramCorePathNewSampleClass p W B S A π) := rfl
@[simp] theorem gramCorePathGraphIso_one :
    gramCorePathGraphIso p W B S A π (.inr 1)=.inr (.inl (gramCorePathNewBlock p W B S A π)) := rfl

private theorem corePath_old_dirty_iff (v : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    corePathDirtyTag (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathDamagedVertexMap p W B S A π v) ↔ corePathDirtyTag (gramMinimalPattern W) v := by
  cases v with
  | inl T => simp [corePathDirtyTag,gramCorePathDamagedVertexMap]
  | inr D =>
    cases D with
    | inl D => simp [corePathDirtyTag,gramCorePathDamagedVertexMap,gramCorePathDamagedBlockMap]
    | inr e =>
      constructor
      · intro _
        exact ⟨e,rfl⟩
      · intro _
        exact ⟨gramCorePathDirtyEdgeEquiv p W B S A π e,rfl⟩

private theorem corePath_core_pull
    (v : GramIntrinsicDamagedVertex (gramMinimalPattern W) ⊕ Fin 2) :
    graphBridgeCutHull
      (graphEdgeSubdivision3 (gramIntrinsicDamagedGraph (gramMinimalPattern W)) (.inr (.inl B)) (.inl S))
      (graphProtectedVertex
        (graphEdgeSubdivision3 (gramIntrinsicDamagedGraph (gramMinimalPattern W)) (.inr (.inl B)) (.inl S))
        (fun u => corePathDirtyTag (gramCorePathInsertedPattern p W B S A π) (gramCorePathGraphIso p W B S A π u))) v ↔
      GramIntrinsicBridgeCore (gramCorePathInsertedPattern p W B S A π) (gramCorePathGraphIso p W B S A π v) :=
  graphBridgeCutHull_iso_iff (gramCorePathGraphIso p W B S A π)
    (graphProtectedVertex _ (fun u => corePathDirtyTag (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathGraphIso p W B S A π u)))
    (graphProtectedVertex _ (corePathDirtyTag (gramCorePathInsertedPattern p W B S A π)))
    (corePath_protected_iso (gramCorePathGraphIso p W B S A π)
      (fun u => corePathDirtyTag (gramCorePathInsertedPattern p W B S A π) (gramCorePathGraphIso p W B S A π u))
      (corePathDirtyTag (gramCorePathInsertedPattern p W B S A π)) (fun _ => Iff.rfl)) v

variable (hBc : GramIntrinsicBridgeCore (gramMinimalPattern W) (.inr (.inl B)))
variable (hSc : GramIntrinsicBridgeCore (gramMinimalPattern W) (.inl S))
include hBc hSc

/-- Every original physical vertex keeps its actual core membership. -/
theorem gramCorePathBridgeCore_old_iff (v : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    GramIntrinsicBridgeCore (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathDamagedVertexMap p W B S A π v) ↔ GramIntrinsicBridgeCore (gramMinimalPattern W) v := by
  have hD (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
      corePathDirtyTag (gramCorePathInsertedPattern p W B S A π) (gramCorePathGraphIso p W B S A π (.inl u)) ↔
        corePathDirtyTag (gramMinimalPattern W) u := corePath_old_dirty_iff p W B S A π u
  exact (corePath_core_pull p W B S A π (.inl v)).symm.trans
    (graphEdgeSubdivision3_protectedCore_old_iff (gramIntrinsicDamagedGraph (gramMinimalPattern W))
      (gramCorePathSubdivision_old_edge p W B S A) (corePathDirtyTag (gramMinimalPattern W))
      (fun u => corePathDirtyTag (gramCorePathInsertedPattern p W B S A π) (gramCorePathGraphIso p W B S A π u))
      hD hBc hSc v)

/-- Both genuinely inserted vertices lie on the actual new core. -/
theorem gramCorePathBridgeCore_new (i : Fin 2) :
    GramIntrinsicBridgeCore (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathGraphIso p W B S A π (.inr i)) := by
  apply (corePath_core_pull p W B S A π (.inr i)).mp
  exact graphEdgeSubdivision3_protectedCore_new (gramIntrinsicDamagedGraph (gramMinimalPattern W))
    (gramCorePathSubdivision_old_edge p W B S A) (corePathDirtyTag (gramMinimalPattern W))
    (fun u => corePathDirtyTag (gramCorePathInsertedPattern p W B S A π) (gramCorePathGraphIso p W B S A π u))
    (corePath_old_dirty_iff p W B S A π) hBc hSc i

theorem gramCorePathBridgeCore_fresh :
    GramIntrinsicBridgeCore (gramCorePathInsertedPattern p W B S A π)
      (.inl (gramCorePathNewSampleClass p W B S A π)) :=
  gramCorePathBridgeCore_new p W B S A π hBc hSc 0

theorem gramCorePathBridgeCore_newblock :
    GramIntrinsicBridgeCore (gramCorePathInsertedPattern p W B S A π)
      (.inr (.inl (gramCorePathNewBlock p W B S A π))) :=
  gramCorePathBridgeCore_new p W B S A π hBc hSc 1

theorem gramCorePathBridgeCore_cases
    (v : GramIntrinsicDamagedVertex (gramCorePathInsertedPattern p W B S A π)) :
    GramIntrinsicBridgeCore (gramCorePathInsertedPattern p W B S A π) v ↔
      (∃u,GramIntrinsicBridgeCore (gramMinimalPattern W) u ∧ gramCorePathDamagedVertexMap p W B S A π u=v) ∨
        v=.inl (gramCorePathNewSampleClass p W B S A π) ∨
          v=.inr (.inl (gramCorePathNewBlock p W B S A π)) := by
  constructor
  · intro hv
    rcases gramCorePathVertex_cases p W B S A π v with ⟨u,rfl⟩|rfl|rfl
    · exact .inl ⟨u,(gramCorePathBridgeCore_old_iff p W B S A π hBc hSc u).mp hv,rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro (⟨u,hu,rfl⟩|rfl|rfl)
    · exact (gramCorePathBridgeCore_old_iff p W B S A π hBc hSc u).mpr hu
    · exact gramCorePathBridgeCore_fresh p W B S A π hBc hSc
    · exact gramCorePathBridgeCore_newblock p W B S A π hBc hSc

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_core_degrees` -/

section

/-! # The actual induced clean-stretched core and its degrees

Both old core endpoint hypotheses are retained literally. The new induced
core is the old induced core with one incidence subdivided, so original
degrees are unchanged and each of the two new vertices has degree two.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance corePathCoreQuotientFintype
    {X : Type*} [Finite X] (r : Setoid X) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance corePathCoreVertexFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))

private noncomputable def corePathInducedPullIso :
    (graphEdgeSubdivision3 (gramIntrinsicDamagedGraph (gramMinimalPattern W)) (.inr (.inl B)) (.inl S)).induce
      {u | GramIntrinsicBridgeCore (gramCorePathInsertedPattern p W B S A π) (gramCorePathGraphIso p W B S A π u)} ≃g
        gramIntrinsicCoreGraph (gramCorePathInsertedPattern p W B S A π) where
  toEquiv := Equiv.subtypeEquivOfSubtype
    (p:=GramIntrinsicBridgeCore (gramCorePathInsertedPattern p W B S A π))
    (gramCorePathGraphIso p W B S A π).toEquiv
  map_rel_iff' := by
    intro u v
    change (gramIntrinsicDamagedGraph (gramCorePathInsertedPattern p W B S A π)).Adj
      (gramCorePathGraphIso p W B S A π u.val) (gramCorePathGraphIso p W B S A π v.val) ↔
        (graphEdgeSubdivision3 (gramIntrinsicDamagedGraph (gramMinimalPattern W)) (.inr (.inl B)) (.inl S)).Adj u.val v.val
    exact (gramCorePathGraphIso p W B S A π).map_rel_iff

variable (hBc : GramIntrinsicBridgeCore (gramMinimalPattern W) (.inr (.inl B)))
variable (hSc : GramIntrinsicBridgeCore (gramMinimalPattern W) (.inl S))

noncomputable def gramCorePathCoreGraphIso :
    graphEdgeSubdivision3 (gramIntrinsicCoreGraph (gramMinimalPattern W))
      (⟨.inr (.inl B),hBc⟩ : GramIntrinsicCoreVertex (gramMinimalPattern W))
      (⟨.inl S,hSc⟩ : GramIntrinsicCoreVertex (gramMinimalPattern W)) ≃g
        gramIntrinsicCoreGraph (gramCorePathInsertedPattern p W B S A π) :=
  (graphEdgeSubdivision3InducedIso (gramIntrinsicDamagedGraph (gramMinimalPattern W))
    (GramIntrinsicBridgeCore (gramMinimalPattern W))
    (fun u => GramIntrinsicBridgeCore (gramCorePathInsertedPattern p W B S A π) (gramCorePathGraphIso p W B S A π u))
    (gramCorePathBridgeCore_old_iff p W B S A π hBc hSc)
    (gramCorePathBridgeCore_new p W B S A π hBc hSc) hBc hSc).trans
      (corePathInducedPullIso p W B S A π)

@[simp] theorem gramCorePathCoreGraphIso_old_val (v : GramIntrinsicCoreVertex (gramMinimalPattern W)) :
    (gramCorePathCoreGraphIso p W B S A π hBc hSc (.inl v)).val=
      gramCorePathDamagedVertexMap p W B S A π v.val := rfl
@[simp] theorem gramCorePathCoreGraphIso_zero_val :
    (gramCorePathCoreGraphIso p W B S A π hBc hSc (.inr 0)).val=
      .inl (gramCorePathNewSampleClass p W B S A π) := rfl
@[simp] theorem gramCorePathCoreGraphIso_one_val :
    (gramCorePathCoreGraphIso p W B S A π hBc hSc (.inr 1)).val=
      .inr (.inl (gramCorePathNewBlock p W B S A π)) := rfl

theorem gramCorePathCore_degree_old (v : GramIntrinsicCoreVertex (gramMinimalPattern W)) :
    (gramIntrinsicCoreGraph (gramCorePathInsertedPattern p W B S A π)).degree
      (gramCorePathCoreGraphIso p W B S A π hBc hSc (.inl v))=
        (gramIntrinsicCoreGraph (gramMinimalPattern W)).degree v := by
  exact ((gramCorePathCoreGraphIso p W B S A π hBc hSc).degree_eq (.inl v)).trans
    (graphEdgeSubdivision3_degree_old (gramIntrinsicCoreGraph (gramMinimalPattern W))
      (a:=⟨.inr (.inl B),hBc⟩) (b:=⟨.inl S,hSc⟩)
      (gramCorePathSubdivision_old_edge p W B S A) v)

theorem gramCorePathCore_degree_new (i : Fin 2) :
    (gramIntrinsicCoreGraph (gramCorePathInsertedPattern p W B S A π)).degree
      (gramCorePathCoreGraphIso p W B S A π hBc hSc (.inr i))=2 := by
  exact ((gramCorePathCoreGraphIso p W B S A π hBc hSc).degree_eq (.inr i)).trans
    (graphEdgeSubdivision3_degree_new (gramIntrinsicCoreGraph (gramMinimalPattern W)) i)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_core_reflection` -/

section

/-! # Clean subdivision reflects every original protected-core vertex

Fresh vertices carry no dirty protection. Any nonbridge protection at a
fresh vertex comes from a nonbridge old edge, whose old endpoints were
already protected. The old hull therefore reflects without assuming that
its selected endpoints belonged to it.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem graphEdgeSubdivision3_protected_new_nonbridge {A : Type*}
    (H : SimpleGraph A) (a b : A) (E : A ⊕ Fin 2 → Prop)
    (hE : ∀i : Fin 2,¬E (.inr i)) (i : Fin 2)
    (hi : graphProtectedVertex (graphEdgeSubdivision3 H a b) E (.inr i)) :
    ¬H.IsBridge s(a,b) := by
  rcases hi with hd|⟨w,hw,hnb⟩
  · exact False.elim (hE i hd)
  · rcases graphEdgeSubdivision3_edge_cases H a b hw with
      ⟨x,y,_hxy,_hne,he⟩|⟨c,he⟩
    · rcases Sym2.eq_iff.mp he with h|h <;> cases h.1
    · intro hb
      apply hnb
      rw [he]
      exact (graphEdgeSubdivision3_path_isBridge_iff H a b c).mpr hb

 theorem graphEdgeSubdivision3_clean_protectedCore_old_iff {A : Type*}
    (H : SimpleGraph A) {a b : A} (hab : H.Adj a b)
    (D : A → Prop) (E : A ⊕ Fin 2 → Prop)
    (hD : ∀v,E (.inl v) ↔ D v) (hE : ∀i : Fin 2,¬E (.inr i)) (v : A) :
    graphBridgeCutHull (graphEdgeSubdivision3 H a b)
      (graphProtectedVertex (graphEdgeSubdivision3 H a b) E) (.inl v) ↔
      graphBridgeCutHull H (graphProtectedVertex H D) v := by
  have hOld:=graphEdgeSubdivision3_protected_old_iff H hab D E hD
  have hAbs (u : A ⊕ Fin 2) :
      graphBridgeCutHull (graphEdgeSubdivision3 H a b)
        (graphProtectedVertex (graphEdgeSubdivision3 H a b) E) u ↔
      graphBridgeCutHull (graphEdgeSubdivision3 H a b)
        (graphEdgeSubdivision3OldProtection (graphProtectedVertex H D)) u := by
    constructor
    · apply graphBridgeCutHull_absorb
      intro z hz
      cases z with
      | inl z =>
        exact graphBridgeCutHull_of_mem (graphEdgeSubdivision3 H a b)
          (graphEdgeSubdivision3OldProtection (graphProtectedVertex H D)) (Sum.inl z) ((hOld z).mp hz)
      | inr i =>
        have hnb:=graphEdgeSubdivision3_protected_new_nonbridge H a b E hE i hz
        have ha : graphBridgeCutHull H (graphProtectedVertex H D) a:=
          graphBridgeCutHull_of_mem H _ a (.inr ⟨b,hab,hnb⟩)
        have hb : graphBridgeCutHull H (graphProtectedVertex H D) b:=
          graphBridgeCutHull_of_mem H _ b (.inr ⟨a,hab.symm,by simpa only [Sym2.eq_swap] using hnb⟩)
        exact graphEdgeSubdivision3_hull_new H hab (graphProtectedVertex H D) ha hb i
    · apply graphBridgeCutHull_mono
      intro z hz
      cases z with
      | inl z => exact (hOld z).mpr hz
      | inr i => exact False.elim hz
  exact (hAbs (.inl v)).trans (graphEdgeSubdivision3_hull_old_iff H hab _ v)

private def corePathReflectionDirtyTag {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicDamagedVertex p) : Prop :=
  ∃e : gramIntrinsicDirtyOriginalEdges p,v=.inr (.inr e)

private theorem corePathReflection_protected_iso {X Y : Type*}
    {G : SimpleGraph X} {H : SimpleGraph Y} (f : G ≃g H)
    (D : X → Prop) (E : Y → Prop) (hD : ∀u,D u ↔ E (f u)) (u : X) :
    graphProtectedVertex G D u ↔ graphProtectedVertex H E (f u) := by
  constructor
  · rintro (hd|⟨v,hv,hnb⟩)
    · exact .inl ((hD u).mp hd)
    · exact .inr ⟨f v,f.map_rel_iff.mpr hv,fun hb=>hnb ((graphIso_isBridge_iff f u v).mp hb)⟩
  · rintro (hd|⟨v,hv,hnb⟩)
    · exact .inl ((hD u).mpr hd)
    · obtain ⟨v,rfl⟩:=f.surjective v
      exact .inr ⟨v,f.map_rel_iff.mp hv,fun hb=>hnb ((graphIso_isBridge_iff f u v).mpr hb)⟩

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))

 theorem gramCorePathBridgeCore_old_iff_unconditional
    (v : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    GramIntrinsicBridgeCore (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathDamagedVertexMap p W B S A π v) ↔
      GramIntrinsicBridgeCore (gramMinimalPattern W) v := by
  let F:=gramCorePathGraphIso p W B S A π
  let D:=corePathReflectionDirtyTag (gramMinimalPattern W)
  let E:=fun u=>corePathReflectionDirtyTag (gramCorePathInsertedPattern p W B S A π) (F u)
  have hD (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) : E (.inl u) ↔ D u := by
    cases u with
    | inl T => simp [E,D,F,corePathReflectionDirtyTag,gramCorePathDamagedVertexMap]
    | inr C =>
      cases C with
      | inl C => simp [E,D,F,corePathReflectionDirtyTag,gramCorePathDamagedVertexMap,gramCorePathDamagedBlockMap]
      | inr e =>
        constructor
        · intro _;exact ⟨e,rfl⟩
        · intro _;exact ⟨gramCorePathDirtyEdgeEquiv p W B S A π e,rfl⟩
  have hE (i : Fin 2) : ¬E (.inr i) := by
    fin_cases i <;> simp [E,F,corePathReflectionDirtyTag,gramCorePathGraphIso_zero,gramCorePathGraphIso_one]
  have hPull:=graphBridgeCutHull_iso_iff F
    (graphProtectedVertex _ E)
    (graphProtectedVertex _ (corePathReflectionDirtyTag (gramCorePathInsertedPattern p W B S A π)))
    (corePathReflection_protected_iso F E
      (corePathReflectionDirtyTag (gramCorePathInsertedPattern p W B S A π)) (fun _=>Iff.rfl)) (.inl v)
  exact hPull.symm.trans (graphEdgeSubdivision3_clean_protectedCore_old_iff
    (gramIntrinsicDamagedGraph (gramMinimalPattern W))
    (gramCorePathSubdivision_old_edge p W B S A) D E hD hE v)

 theorem gramCorePath_all_core_old_of_inserted
    (hfull : ∀v : GramIntrinsicDamagedVertex (gramCorePathInsertedPattern p W B S A π),
      GramIntrinsicBridgeCore (gramCorePathInsertedPattern p W B S A π) v) :
    ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),GramIntrinsicBridgeCore (gramMinimalPattern W) v := by
  intro v
  exact (gramCorePathBridgeCore_old_iff_unconditional p W B S A π v).mp (hfull _)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_loops` -/

section

/-! # Actual dirty-loop ports under a forward clean incidence stretch

A dirty original edge has no selected endpoint: the selected endpoints
belong to the genuine old clean block. Thus both dirty endpoint classes
retain their old sample images, and all dirty loops correspond exactly.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))

private theorem corePath_dirty_endpoint_unselected
    (e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) (t : Fin 2) :
    ¬A.Selected (e.val,t) := by
  rintro ⟨j,hj⟩
  have he := (A.member j).1
  rw [hj] at he
  exact (Finset.mem_sdiff.mp e.property).2 (Finset.mem_biUnion.mpr ⟨B,Finset.mem_univ _,he⟩)

theorem gramCorePathDirtyEndpoint_sample
    (e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) (t : Fin 2) :
    gramSampleEndpointClass (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathOldEndpoint A.layout (e.val,t))=
      gramCorePathSampleClass p W B S A π (gramSampleEndpointClass (gramMinimalPattern W) (e.val,t)) := by
  rw [gramCorePathOldEndpoint_sample,ite_eq_right (corePath_dirty_endpoint_unselected p W B S A e t)]

@[simp] theorem gramCorePathDirtyEdge_source
    (e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    Quotient.mk (gramCorePathInsertedPattern p W B S A π).sample
      (gramCorePathDirtyEdgeEquiv p W B S A π e).val=
      gramCorePathSampleClass p W B S A π (Quotient.mk (gramMinimalPattern W).sample e.val) := by
  rw [gramCorePathDirtyEdgeEquiv_val]
  exact gramCorePathDirtyEndpoint_sample p W B S A π e 0

@[simp] theorem gramCorePathDirtyEdge_target
    (e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    Quotient.mk (gramCorePathInsertedPattern p W B S A π).sample
      (nextIndex (gramCorePathDirtyEdgeEquiv p W B S A π e).val)=
      gramCorePathSampleClass p W B S A π (Quotient.mk (gramMinimalPattern W).sample (nextIndex e.val)) := by
  rw [gramCorePathDirtyEdgeEquiv_val]
  exact gramCorePathDirtyEndpoint_sample p W B S A π e 1

theorem gramCorePathDirtyLoop_iff (e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    GramIntrinsicDirtyLoop (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathDirtyEdgeEquiv p W B S A π e) ↔ GramIntrinsicDirtyLoop (gramMinimalPattern W) e := by
  change Quotient.mk (gramCorePathInsertedPattern p W B S A π).sample
      (gramCorePathDirtyEdgeEquiv p W B S A π e).val=
    Quotient.mk (gramCorePathInsertedPattern p W B S A π).sample
      (nextIndex (gramCorePathDirtyEdgeEquiv p W B S A π e).val) ↔ _
  rw [gramCorePathDirtyEdge_source,gramCorePathDirtyEdge_target]
  exact (gramCorePathSampleClass p W B S A π).injective.eq_iff

noncomputable def gramCorePathDirtyLoopEquiv :
    ↥(gramIntrinsicDirtyLoopEdges (gramMinimalPattern W)) ≃
      ↥(gramIntrinsicDirtyLoopEdges (gramCorePathInsertedPattern p W B S A π)) :=
  (gramCorePathDirtyEdgeEquiv p W B S A π).subtypeEquiv
    (p:=fun e => e∈gramIntrinsicDirtyLoopEdges (gramMinimalPattern W))
    (q:=fun e => e∈gramIntrinsicDirtyLoopEdges (gramCorePathInsertedPattern p W B S A π))
    (fun e => by
      simp only [gramIntrinsicDirtyLoopEdges,Finset.mem_filter,Finset.mem_univ,true_and]
      exact (gramCorePathDirtyLoop_iff p W B S A π e).symm)

@[simp] theorem gramCorePathDirtyLoopEquiv_val
    (e : ↥(gramIntrinsicDirtyLoopEdges (gramMinimalPattern W))) :
    (gramCorePathDirtyLoopEquiv p W B S A π e).val=gramCorePathDirtyEdgeEquiv p W B S A π e.val := rfl

theorem gramCorePathDirtyLoopEquiv_source
    (e : ↥(gramIntrinsicDirtyLoopEdges (gramMinimalPattern W))) :
    Quotient.mk (gramCorePathInsertedPattern p W B S A π).sample
      (gramCorePathDirtyLoopEquiv p W B S A π e).val.val=
      gramCorePathSampleClass p W B S A π (Quotient.mk (gramMinimalPattern W).sample e.val.val) :=
  gramCorePathDirtyEdge_source p W B S A π e.val

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_attachments` -/

section

/-! # Actual enriched core marks under a forward clean core-edge stretch

Original induced-core degrees and actual dirty-loop source samples are
preserved. The two inserted vertices have degree two and are not sources
of any dirty loop. Both genuine old endpoint-core hypotheses remain.
No reverse-unit or global length-fiber classification is inferred.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance corePathAttachmentQuotientFintype
    {X : Type*} [Finite X] (r : Setoid X) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance corePathAttachmentCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))
variable (hBc : GramIntrinsicBridgeCore (gramMinimalPattern W) (.inr (.inl B)))
variable (hSc : GramIntrinsicBridgeCore (gramMinimalPattern W) (.inl S))

theorem gramCorePathCoreBasicAttachments_old (y : GramIntrinsicCoreVertex (gramMinimalPattern W)) :
    gramCorePathCoreGraphIso p W B S A π hBc hSc (.inl y)∈
      gramIntrinsicCoreBasicAttachments (gramCorePathInsertedPattern p W B S A π) ↔
        y∈gramIntrinsicCoreBasicAttachments (gramMinimalPattern W) := by
  simp only [gramIntrinsicCoreBasicAttachments,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [gramCorePathCore_degree_old]

theorem gramCorePathCoreBasicAttachments_new_not (i : Fin 2) :
    gramCorePathCoreGraphIso p W B S A π hBc hSc (.inr i)∉
      gramIntrinsicCoreBasicAttachments (gramCorePathInsertedPattern p W B S A π) := by
  simp only [gramIntrinsicCoreBasicAttachments,Finset.mem_filter,Finset.mem_univ,true_and,
    gramCorePathCore_degree_new]
  decide

theorem gramCorePathCoreLoopAttachments_old (y : GramIntrinsicCoreVertex (gramMinimalPattern W)) :
    gramCorePathCoreGraphIso p W B S A π hBc hSc (.inl y)∈
      gramIntrinsicCoreLoopNeighborAttachments (gramCorePathInsertedPattern p W B S A π) ↔
        y∈gramIntrinsicCoreLoopNeighborAttachments (gramMinimalPattern W) := by
  simp only [gramIntrinsicCoreLoopNeighborAttachments,Finset.mem_filter,Finset.mem_univ,true_and]
  let f := gramCorePathDirtyLoopEquiv p W B S A π
  have hm (e : ↥(gramIntrinsicDirtyLoopEdges (gramMinimalPattern W))) :
      gramCorePathDamagedVertexMap p W B S A π (.inl (Quotient.mk (gramMinimalPattern W).sample e.val.val))=
        .inl (Quotient.mk (gramCorePathInsertedPattern p W B S A π).sample (f e).val.val) :=
    congrArg Sum.inl (gramCorePathDirtyLoopEquiv_source p W B S A π e).symm
  constructor
  · rintro ⟨d,hloop,he⟩
    obtain ⟨e,hef⟩ := f.surjective ⟨d,hloop⟩
    have hed : (f e).val=d := congrArg Subtype.val hef
    refine ⟨e.val,e.property,gramCorePathDamagedVertexMap_injective p W B S A π ?_⟩
    change gramCorePathDamagedVertexMap p W B S A π y.val=
      .inl (Quotient.mk (gramCorePathInsertedPattern p W B S A π).sample d.val) at he
    rw [←hed,←hm e] at he
    exact he
  · rintro ⟨e,he,hy⟩
    let e' : ↥(gramIntrinsicDirtyLoopEdges (gramMinimalPattern W)) := ⟨e,he⟩
    refine ⟨(f e').val,(f e').property,?_⟩
    change gramCorePathDamagedVertexMap p W B S A π y.val=
      .inl (Quotient.mk (gramCorePathInsertedPattern p W B S A π).sample (f e').val.val)
    exact (congrArg (gramCorePathDamagedVertexMap p W B S A π) hy).trans (hm e')

theorem gramCorePathCoreLoopAttachments_new_not (i : Fin 2) :
    gramCorePathCoreGraphIso p W B S A π hBc hSc (.inr i)∉
      gramIntrinsicCoreLoopNeighborAttachments (gramCorePathInsertedPattern p W B S A π) := by
  simp only [gramIntrinsicCoreLoopNeighborAttachments,Finset.mem_filter,Finset.mem_univ,true_and]
  rintro ⟨d,hloop,hv⟩
  let f := gramCorePathDirtyLoopEquiv p W B S A π
  obtain ⟨e,hef⟩ := f.surjective ⟨d,hloop⟩
  have hed : (f e).val=d := congrArg Subtype.val hef
  rw [←hed] at hv
  fin_cases i
  · change (Sum.inl (gramCorePathNewSampleClass p W B S A π) :
      GramIntrinsicDamagedVertex (gramCorePathInsertedPattern p W B S A π))=
        .inl (Quotient.mk (gramCorePathInsertedPattern p W B S A π).sample (f e).val.val) at hv
    rw [gramCorePathDirtyLoopEquiv_source] at hv
    exact gramCorePathOldSampleClass_ne_new p W B S A π _ (Sum.inl.inj hv).symm
  · change (Sum.inr (.inl (gramCorePathNewBlock p W B S A π)) :
      GramIntrinsicDamagedVertex (gramCorePathInsertedPattern p W B S A π))=
        .inl (Quotient.mk (gramCorePathInsertedPattern p W B S A π).sample (f e).val.val) at hv
    cases hv

theorem gramCorePathCoreAttachments_old (y : GramIntrinsicCoreVertex (gramMinimalPattern W)) :
    gramCorePathCoreGraphIso p W B S A π hBc hSc (.inl y)∈
      gramIntrinsicCoreAttachments (gramCorePathInsertedPattern p W B S A π) ↔
        y∈gramIntrinsicCoreAttachments (gramMinimalPattern W) := by
  simp only [gramIntrinsicCoreAttachments,Finset.mem_union,
    gramCorePathCoreBasicAttachments_old p W B S A π hBc hSc y,
    gramCorePathCoreLoopAttachments_old p W B S A π hBc hSc y]

theorem gramCorePathCoreAttachments_new_not (i : Fin 2) :
    gramCorePathCoreGraphIso p W B S A π hBc hSc (.inr i)∉
      gramIntrinsicCoreAttachments (gramCorePathInsertedPattern p W B S A π) := by
  intro hi
  rcases Finset.mem_union.mp hi with hb|hl
  · exact gramCorePathCoreBasicAttachments_new_not p W B S A π hBc hSc i hb
  · exact gramCorePathCoreLoopAttachments_new_not p W B S A π hBc hSc i hl

noncomputable def gramCorePathCoreAttachmentEquiv :
    ↥(gramIntrinsicCoreAttachments (gramMinimalPattern W)) ≃
      ↥(gramIntrinsicCoreAttachments (gramCorePathInsertedPattern p W B S A π)) :=
  Equiv.ofBijective
    (fun y => ⟨gramCorePathCoreGraphIso p W B S A π hBc hSc (.inl y.val),
      (gramCorePathCoreAttachments_old p W B S A π hBc hSc y.val).mpr y.property⟩)
    ⟨by
      intro x y h
      apply Subtype.ext
      exact Sum.inl.inj ((gramCorePathCoreGraphIso p W B S A π hBc hSc).injective (congrArg Subtype.val h)),by
      intro y
      obtain ⟨v,hv⟩ := (gramCorePathCoreGraphIso p W B S A π hBc hSc).toEquiv.surjective y.val
      cases v with
      | inl v =>
        have hm : gramCorePathCoreGraphIso p W B S A π hBc hSc (.inl v)∈
            gramIntrinsicCoreAttachments (gramCorePathInsertedPattern p W B S A π) := hv.symm ▸ y.property
        exact ⟨⟨v,(gramCorePathCoreAttachments_old p W B S A π hBc hSc v).mp hm⟩,Subtype.ext hv⟩
      | inr i =>
        exact False.elim (gramCorePathCoreAttachments_new_not p W B S A π hBc hSc i (hv.symm ▸ y.property))⟩

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_endpoint_ports` -/

section

/-! # Literal physical endpoint fibers across a clean core subdivision

The two selected old occurrences move to the fresh sample. At the old
sample attachment they are replaced by the two new state-zero occurrences;
at the old block attachment their old-edge images are retained. Both actual
old endpoint-core hypotheses remain explicit.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance corePathPortQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance corePathPortCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- Literal endpoint membership in the retained incidence ports at a
fixed core vertex. The other endpoint must also lie in the actual core. -/
theorem gramIntrinsicCoreAttachmentPortsAt_mem_iff {k : ℕ} (p : GramWickPattern k)
    (u : GramIntrinsicCoreVertex p) (a : GramSampleEndpoint k) :
    a∈gramIntrinsicCoreAttachmentPortsAt p u ↔
      GramIntrinsicBridgeCore p (.inl (gramSampleEndpointClass p a)) ∧
      GramIntrinsicBridgeCore p (.inr (gramIntrinsicDamagedBlockOfEdge p a.1)) ∧
      (u.val=.inl (gramSampleEndpointClass p a) ∨
        u.val=.inr (gramIntrinsicDamagedBlockOfEdge p a.1)) := by
  have hadj : (gramIntrinsicDamagedGraph p).Adj
      (.inl (gramSampleEndpointClass p a)) (.inr (gramIntrinsicDamagedBlockOfEdge p a.1)) := by
    change gramSampleEndpointClass p a∈gramActiveSamples p _
    rw [mem_gramActiveSamples]
    rcases a with ⟨e,t⟩
    fin_cases t
    · exact gramSampleDegree_source_pos p _ e (gramIntrinsicDamagedBlockOfEdge_mem p e)
    · exact gramSampleDegree_target_pos p _ e (gramIntrinsicDamagedBlockOfEdge_mem p e)
  constructor
  · intro ha
    obtain ⟨v,_,ha⟩ := Finset.mem_biUnion.mp ha
    have he := (Finset.mem_filter.mp ha).2
    change s((Sum.inl (gramSampleEndpointClass p a) : GramIntrinsicDamagedVertex p),
      Sum.inr (gramIntrinsicDamagedBlockOfEdge p a.1))=s(u.val,v.val) at he
    rcases Sym2.eq_iff.mp he with ⟨hS,hB⟩|⟨hS,hB⟩
    · exact ⟨hS.symm ▸ u.property,hB.symm ▸ v.property,.inl hS.symm⟩
    · exact ⟨hS.symm ▸ v.property,hB.symm ▸ u.property,.inr hB.symm⟩
  · rintro ⟨hS,hB,hu|hu⟩
    · let v : GramIntrinsicCoreVertex p := ⟨.inr (gramIntrinsicDamagedBlockOfEdge p a.1),hB⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨v,(SimpleGraph.mem_neighborFinset (G:=gramIntrinsicCoreGraph p) _ _).mpr ?_,?_⟩
      · change (gramIntrinsicDamagedGraph p).Adj u.val v.val
        rw [hu]
        exact hadj
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,by change gramIntrinsicEndpointEdge p a=s(u.val,v.val);rw [hu];rfl⟩
    · let v : GramIntrinsicCoreVertex p := ⟨.inl (gramSampleEndpointClass p a),hS⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨v,(SimpleGraph.mem_neighborFinset (G:=gramIntrinsicCoreGraph p) _ _).mpr ?_,?_⟩
      · change (gramIntrinsicDamagedGraph p).Adj u.val v.val
        rw [hu]
        exact hadj.symm
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,by
          rw [hu]
          exact Sym2.eq_swap⟩

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))

/-- The physical block of every old original edge is its genuine old
block image, including original dirty singleton blocks. -/
theorem gramCorePathOldEndpoint_block (e : Fin k) :
    gramIntrinsicDamagedBlockOfEdge (gramCorePathInsertedPattern p W B S A π)
      (FiniteDoubleGap.old A.layout e)=
      gramCorePathDamagedBlockMap p W B S A π
        (gramIntrinsicDamagedBlockOfEdge (gramMinimalPattern W) e) := by
  apply gramIntrinsicDamagedBlock_mem_unique _ (gramCorePathInsertedPairing p W B S A π)
    (FiniteDoubleGap.old A.layout e)
  · exact gramIntrinsicDamagedBlockOfEdge_mem _ _
  · have he := gramIntrinsicDamagedBlockOfEdge_mem (gramMinimalPattern W) e
    cases hD : gramIntrinsicDamagedBlockOfEdge (gramMinimalPattern W) e with
    | inl D =>
      change FiniteDoubleGap.old A.layout e∈gramIntrinsicCleanBlockEdges _
        (gramCorePathOldBlock p W B S A π D)
      rw [gramCorePathOldBlock_edges]
      rw [hD] at he
      exact Finset.mem_image.mpr ⟨e,he,rfl⟩
    | inr d =>
      change FiniteDoubleGap.old A.layout e∈{(gramCorePathDirtyEdgeEquiv p W B S A π d).val}
      rw [hD] at he
      have hed : e=d.val := Finset.mem_singleton.mp he
      exact Finset.mem_singleton.mpr (congrArg (FiniteDoubleGap.old A.layout) hed)

theorem gramCorePathNewEndpoint_block (j : Fin 2) :
    gramIntrinsicDamagedBlockOfEdge (gramCorePathInsertedPattern p W B S A π)
      (FiniteDoubleGap.edgeEquiv A.layout (.inr j))=
        .inl (gramCorePathNewBlock p W B S A π) := by
  apply gramIntrinsicDamagedBlock_mem_unique _ (gramCorePathInsertedPairing p W B S A π)
    (FiniteDoubleGap.edgeEquiv A.layout (.inr j))
  · exact gramIntrinsicDamagedBlockOfEdge_mem _ _
  · change _∈gramIntrinsicCleanBlockEdges _ (gramCorePathNewBlock p W B S A π)
    rw [gramCorePathNewBlock_edges]
    fin_cases j
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem gramCorePathSelectedEndpoint_block (a : GramSampleEndpoint k) (ha : A.Selected a) :
    gramIntrinsicDamagedBlockOfEdge (gramMinimalPattern W) a.1=.inl B := by
  obtain ⟨j,rfl⟩ := ha
  apply gramIntrinsicDamagedBlock_mem_unique _ (gramMinimalPairing W) (A.endpoint j).1
  · exact gramIntrinsicDamagedBlockOfEdge_mem _ _
  · exact (A.member j).1

variable (hBc : GramIntrinsicBridgeCore (gramMinimalPattern W) (.inr (.inl B)))
variable (hSc : GramIntrinsicBridgeCore (gramMinimalPattern W) (.inl S))
include hBc hSc

/-- The old-edge endpoint image loses only the selected SAMPLE-tagged
ports. Its BLOCK-tagged copy is retained even at the same old endpoint. -/
theorem gramCorePathOldEndpoint_ports_iff (u : GramIntrinsicCoreVertex (gramMinimalPattern W))
    (a : GramSampleEndpoint k) :
    gramCorePathOldEndpoint A.layout a∈gramIntrinsicCoreAttachmentPortsAt
      (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathCoreGraphIso p W B S A π hBc hSc (.inl u)) ↔
      a∈gramIntrinsicCoreAttachmentPortsAt (gramMinimalPattern W) u ∧
        ¬(u.val=.inl S ∧ A.Selected a) := by
  have hblock : gramIntrinsicDamagedBlockOfEdge (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathOldEndpoint A.layout a).1=gramCorePathDamagedBlockMap p W B S A π
        (gramIntrinsicDamagedBlockOfEdge (gramMinimalPattern W) a.1) :=
    gramCorePathOldEndpoint_block p W B S A π a.1
  rw [gramIntrinsicCoreAttachmentPortsAt_mem_iff,gramIntrinsicCoreAttachmentPortsAt_mem_iff,
    gramCorePathOldEndpoint_sample,hblock]
  by_cases ha : A.Selected a
  · rw [ite_eq_left ha,gramCorePathSelectedEndpoint_block p W B S A a ha,A.selected_class a ha]
    change (GramIntrinsicBridgeCore _ (.inl (gramCorePathNewSampleClass p W B S A π)) ∧
      GramIntrinsicBridgeCore _ (gramCorePathDamagedVertexMap p W B S A π (.inr (.inl B))) ∧
      (gramCorePathDamagedVertexMap p W B S A π u.val=.inl (gramCorePathNewSampleClass p W B S A π) ∨
        gramCorePathDamagedVertexMap p W B S A π u.val=
          gramCorePathDamagedVertexMap p W B S A π (.inr (.inl B)))) ↔ _
    rw [gramCorePathBridgeCore_old_iff p W B S A π hBc hSc]
    have hf := gramCorePathBridgeCore_fresh p W B S A π hBc hSc
    have hn := gramCorePathDamagedVertexMap_ne_fresh p W B S A π u.val
    simp only [hf,hBc,hSc,true_and,false_or,hn,
      (gramCorePathDamagedVertexMap_injective p W B S A π).eq_iff,ha,and_true]
    have hne : (Sum.inl S : GramIntrinsicDamagedVertex (gramMinimalPattern W))≠.inr (.inl B) := by intro h;cases h
    have hdis : ¬(u.val=.inl S ∧ u.val=.inr (.inl B)) := by
      rintro ⟨hs,hb⟩
      exact hne (hs.symm.trans hb)
    tauto
  · rw [ite_eq_right ha]
    change (GramIntrinsicBridgeCore _ (gramCorePathDamagedVertexMap p W B S A π
      (.inl (gramSampleEndpointClass (gramMinimalPattern W) a))) ∧
      GramIntrinsicBridgeCore _ (gramCorePathDamagedVertexMap p W B S A π
        (.inr (gramIntrinsicDamagedBlockOfEdge (gramMinimalPattern W) a.1))) ∧
      (gramCorePathDamagedVertexMap p W B S A π u.val=
          gramCorePathDamagedVertexMap p W B S A π (.inl (gramSampleEndpointClass (gramMinimalPattern W) a)) ∨
        gramCorePathDamagedVertexMap p W B S A π u.val=
          gramCorePathDamagedVertexMap p W B S A π (.inr (gramIntrinsicDamagedBlockOfEdge (gramMinimalPattern W) a.1)))) ↔ _
    rw [gramCorePathBridgeCore_old_iff p W B S A π hBc hSc,
      gramCorePathBridgeCore_old_iff p W B S A π hBc hSc]
    simp only [(gramCorePathDamagedVertexMap_injective p W B S A π).eq_iff,ha,and_false,
      not_false_eq_true,and_true]

/-- The only new-edge ports at any old core vertex are state zero at the
old selected sample. Both new vertices themselves are unmarked. -/
theorem gramCorePathNewEndpoint_ports_iff (u : GramIntrinsicCoreVertex (gramMinimalPattern W))
    (j t : Fin 2) :
    gramCorePathNewEndpoint A t j∈gramIntrinsicCoreAttachmentPortsAt
      (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathCoreGraphIso p W B S A π hBc hSc (.inl u)) ↔
        u.val=.inl S ∧ t=0 := by
  have hblock : gramIntrinsicDamagedBlockOfEdge (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathNewEndpoint A t j).1=.inl (gramCorePathNewBlock p W B S A π) :=
    gramCorePathNewEndpoint_block p W B S A π j
  rw [gramIntrinsicCoreAttachmentPortsAt_mem_iff,gramCorePathNewEndpoint_sample,hblock]
  by_cases ht : t=0
  · rw [ite_eq_left ht]
    change (GramIntrinsicBridgeCore _ (gramCorePathDamagedVertexMap p W B S A π (.inl S)) ∧
      GramIntrinsicBridgeCore _ (.inr (.inl (gramCorePathNewBlock p W B S A π))) ∧
      (gramCorePathDamagedVertexMap p W B S A π u.val=
          gramCorePathDamagedVertexMap p W B S A π (.inl S) ∨
        gramCorePathDamagedVertexMap p W B S A π u.val=
          .inr (.inl (gramCorePathNewBlock p W B S A π)))) ↔ _
    rw [gramCorePathBridgeCore_old_iff p W B S A π hBc hSc]
    simp only [hSc,gramCorePathBridgeCore_newblock p W B S A π hBc hSc,
      (gramCorePathDamagedVertexMap_injective p W B S A π).eq_iff,
      gramCorePathDamagedVertexMap_ne_newblock,true_and,or_false,ht,and_true]
  · rw [ite_eq_right ht]
    have hn := gramCorePathDamagedVertexMap_ne_fresh p W B S A π u.val
    have hm := gramCorePathDamagedVertexMap_ne_newblock p W B S A π u.val
    change (_ ∧ _ ∧ (gramCorePathDamagedVertexMap p W B S A π u.val=
      .inl (gramCorePathNewSampleClass p W B S A π) ∨
      gramCorePathDamagedVertexMap p W B S A π u.val=
        .inr (.inl (gramCorePathNewBlock p W B S A π)))) ↔ _
    simp only [hn,hm,false_or,and_false,ht]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
