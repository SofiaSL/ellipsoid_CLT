import graph.offdiag.gram.core.path_state_flip
import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.intrinsic.damaged_incidence
import graph.graph.edge_subdivision

/-!
# Path graph iso

This module collects the following parts, each in its own section:

- `path_intrinsic_blocks`: Genuine intrinsic blocks after a two-edge clean incidence stretch
- `path_dirty_edges`: Original dirty classes and edges under clean incidence stretching
- `path_vertices`: Literal vertices of a forward clean incidence stretch
- `path_incidence`: Actual full sample incidences in a forward clean stretch
- `path_graph_iso`: The actual forward clean stretch is a three-edge subdivision
-/

/-! ## `path_intrinsic_blocks` -/

section

/-! # Genuine intrinsic blocks after a two-edge clean incidence stretch

Original unordered twin blocks are preserved exactly; the two new classes
form one new intrinsic block. The block classification uses a literal
original edge of each actual nonempty support, not an assumed graph or
block bijection. No global length-fiber statement is made.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))

private theorem corePath_old_support_eq_iff
    (C D : Quotient (gramMinimalPattern W).coordinate) :
    coordinateEdgeSupport (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathCoordinateClass p W B S A π C)=
    coordinateEdgeSupport (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathCoordinateClass p W B S A π D) ↔
    coordinateEdgeSupport (gramMinimalPattern W) C=coordinateEdgeSupport (gramMinimalPattern W) D := by
  rw [gramCorePathOldCoordinate_support,gramCorePathOldCoordinate_support]
  exact (Finset.image_injective (FiniteDoubleGap.old_strictMono A.layout).injective).eq_iff

/-- All original unordered twin blocks are preserved and reflected. -/
theorem gramCorePathIntrinsicCleanBlock_iff
    (X : Finset (Quotient (gramMinimalPattern W).coordinate)) :
    GramIntrinsicCleanBlock (gramCorePathInsertedPattern p W B S A π)
      (X.map (gramCorePathCoordinateClass p W B S A π)) ↔
        GramIntrinsicCleanBlock (gramMinimalPattern W) X := by
  constructor
  · intro h
    refine ⟨by simpa only [Finset.card_map] using h.1,?_⟩
    intro C hC
    have hm : gramCorePathCoordinateClass p W B S A π C∈X.map (gramCorePathCoordinateClass p W B S A π) :=
      Finset.mem_map.mpr ⟨C,hC,rfl⟩
    have hc := h.2 _ hm
    refine ⟨gramCoordinateSupport_nonempty (gramMinimalPattern W) C,
      gramCoordinateSupport_connected_of_generated_coordinate (gramMinimalPattern W)
        (gramMinimalPairing W) rfl C,?_,?_⟩
    · exact (gramCorePathOldCoordinate_regular_iff p W B S A π C).mp hc.2.2.1
    · intro D hD
      exact (corePath_old_support_eq_iff p W B S A π D C).mp
        (hc.2.2.2 _ (Finset.mem_map.mpr ⟨D,hD,rfl⟩))
  · intro h
    refine ⟨by simpa only [Finset.card_map] using h.1,?_⟩
    intro C hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_map.mp hC
    have hd := h.2 D hD
    refine ⟨gramCoordinateSupport_nonempty (gramCorePathInsertedPattern p W B S A π) _,
      gramCoordinateSupport_connected_of_generated_coordinate (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathInsertedPairing p W B S A π) rfl _,?_,?_⟩
    · exact (gramCorePathOldCoordinate_regular_iff p W B S A π D).mpr hd.2.2.1
    · intro C hC
      obtain ⟨F,hF,rfl⟩ := Finset.mem_map.mp hC
      exact (corePath_old_support_eq_iff p W B S A π F D).mpr (hd.2.2.2 F hF)

noncomputable def gramCorePathOldBlock
    (D : GramIntrinsicCleanBlocks (gramMinimalPattern W)) :
    GramIntrinsicCleanBlocks (gramCorePathInsertedPattern p W B S A π) :=
  ⟨D.val.map (gramCorePathCoordinateClass p W B S A π),
    (gramCorePathIntrinsicCleanBlock_iff p W B S A π D.val).mpr D.property⟩

@[simp] theorem gramCorePathOldBlock_val (D : GramIntrinsicCleanBlocks (gramMinimalPattern W)) :
    (gramCorePathOldBlock p W B S A π D).val=D.val.map (gramCorePathCoordinateClass p W B S A π) := rfl

noncomputable def gramCorePathNewBlock :
    GramIntrinsicCleanBlocks (gramCorePathInsertedPattern p W B S A π) := by
  refine ⟨Finset.univ.map (gramCorePathNewCoordinateClass p W B S A π),?_,?_⟩
  · simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin]
  · intro C hC
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hC
    refine ⟨gramCoordinateSupport_nonempty (gramCorePathInsertedPattern p W B S A π) _,
      gramCoordinateSupport_connected_of_generated_coordinate (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathInsertedPairing p W B S A π) rfl _,?_,?_⟩
    · exact gramCorePathNewCoordinate_regular p W B S A π u
    · intro C hC
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hC
      rw [gramCorePathNewCoordinate_support,gramCorePathNewCoordinate_support]

@[simp] theorem gramCorePathNewBlock_val :
    (gramCorePathNewBlock p W B S A π).val=
      Finset.univ.map (gramCorePathNewCoordinateClass p W B S A π) := rfl

theorem gramCorePathOldBlock_edges (D : GramIntrinsicCleanBlocks (gramMinimalPattern W)) :
    gramIntrinsicCleanBlockEdges (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathOldBlock p W B S A π D)=
      (gramIntrinsicCleanBlockEdges (gramMinimalPattern W) D).image (FiniteDoubleGap.old A.layout) := by
  let C := gramIntrinsicCleanBlockClass (gramMinimalPattern W) D
  have hC := gramIntrinsicCleanBlockClass_mem (gramMinimalPattern W) D
  have hm : gramCorePathCoordinateClass p W B S A π C∈(gramCorePathOldBlock p W B S A π D).val :=
    Finset.mem_map.mpr ⟨C,hC,rfl⟩
  rw [gramIntrinsicCleanBlockEdges_eq_support _ _ _ hm,
    gramIntrinsicCleanBlockEdges_eq_support _ _ _ hC,gramCorePathOldCoordinate_support]

theorem gramCorePathNewBlock_edges :
    gramIntrinsicCleanBlockEdges (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathNewBlock p W B S A π)=
        {FiniteDoubleGap.left A.layout,FiniteDoubleGap.right A.layout} := by
  have hm : gramCorePathNewCoordinateClass p W B S A π 0∈(gramCorePathNewBlock p W B S A π).val :=
    Finset.mem_map.mpr ⟨0,Finset.mem_univ _,rfl⟩
  rw [gramIntrinsicCleanBlockEdges_eq_support _ _ _ hm,gramCorePathNewCoordinate_support]

theorem gramCorePathOldBlock_injective : Function.Injective (gramCorePathOldBlock p W B S A π) := by
  intro D E h
  apply Subtype.ext
  exact Finset.map_injective (gramCorePathCoordinateClass p W B S A π) (congrArg Subtype.val h)

theorem gramCorePathOldBlock_ne_new (D : GramIntrinsicCleanBlocks (gramMinimalPattern W)) :
    gramCorePathOldBlock p W B S A π D≠gramCorePathNewBlock p W B S A π := by
  intro h
  obtain ⟨e,he⟩ := gramIntrinsicCleanBlockEdges_nonempty (gramMinimalPattern W) D
  have hm : FiniteDoubleGap.old A.layout e∈gramIntrinsicCleanBlockEdges
      (gramCorePathInsertedPattern p W B S A π) (gramCorePathOldBlock p W B S A π D) := by
    rw [gramCorePathOldBlock_edges]
    exact Finset.mem_image.mpr ⟨e,he,rfl⟩
  rw [h,gramCorePathNewBlock_edges] at hm
  rcases Finset.mem_insert.mp hm with hleft|hright
  · exact FiniteDoubleGap.old_ne_left A.layout e hleft
  · exact FiniteDoubleGap.old_ne_right A.layout e (Finset.mem_singleton.mp hright)

/-- Every actual inserted block is an original block image or the one
new twin block. A literal support edge determines which case occurs. -/
theorem gramCorePathBlock_cases
    (D : GramIntrinsicCleanBlocks (gramCorePathInsertedPattern p W B S A π)) :
    (∃E,D=gramCorePathOldBlock p W B S A π E) ∨ D=gramCorePathNewBlock p W B S A π := by
  obtain ⟨e,he⟩ := gramIntrinsicCleanBlockEdges_nonempty (gramCorePathInsertedPattern p W B S A π) D
  have hp := gramIntrinsicCleanBlock_edge_pair (gramCorePathInsertedPattern p W B S A π) D e he
  obtain ⟨e,rfl⟩ := (FiniteDoubleGap.edgeEquiv A.layout).surjective e
  cases e with
  | inl e =>
    have hm : ({(Quotient.mk (gramCorePathInsertedPattern p W B S A π).coordinate
        (FiniteDoubleGap.old A.layout e,0)),
      (Quotient.mk (gramCorePathInsertedPattern p W B S A π).coordinate
        (FiniteDoubleGap.old A.layout e,1))} : Finset _)=
      ({(Quotient.mk (gramMinimalPattern W).coordinate (e,0)),
        (Quotient.mk (gramMinimalPattern W).coordinate (e,1))} : Finset _).map
          (gramCorePathCoordinateClass p W B S A π) := by
      simp only [Finset.map_insert,Finset.map_singleton]
      exact congrArg₂ (fun x y => ({x,y} : Finset _))
        (gramCorePathCoordinateClass_mk p W B S A π (e,0))
        (gramCorePathCoordinateClass_mk p W B S A π (e,1))
    change ({(Quotient.mk (gramCorePathInsertedPattern p W B S A π).coordinate
        (FiniteDoubleGap.old A.layout e,0)),
      (Quotient.mk (gramCorePathInsertedPattern p W B S A π).coordinate
        (FiniteDoubleGap.old A.layout e,1))} : Finset _)=D.val at hp
    have hc := D.property
    rw [←hp,hm] at hc
    let E : GramIntrinsicCleanBlocks (gramMinimalPattern W) :=
      ⟨_,(gramCorePathIntrinsicCleanBlock_iff p W B S A π _).mp hc⟩
    refine Or.inl ⟨E,Subtype.ext ?_⟩
    exact hp.symm.trans hm
  | inr j =>
    have hj : FiniteDoubleGap.edgeEquiv A.layout (.inr j)∈
        gramIntrinsicCleanBlockEdges (gramCorePathInsertedPattern p W B S A π)
          (gramCorePathNewBlock p W B S A π) := by
      rw [gramCorePathNewBlock_edges]
      fin_cases j
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hn := gramIntrinsicCleanBlock_edge_pair (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathNewBlock p W B S A π) _ hj
    exact Or.inr (Subtype.ext (hp.symm.trans hn))

noncomputable def gramCorePathBlockEquiv :
    GramIntrinsicCleanBlocks (gramMinimalPattern W)⊕Unit ≃
      GramIntrinsicCleanBlocks (gramCorePathInsertedPattern p W B S A π) := by
  apply Equiv.ofBijective (Sum.elim (gramCorePathOldBlock p W B S A π)
    (fun _ => gramCorePathNewBlock p W B S A π))
  constructor
  · intro x y h
    cases x with
    | inl D =>
      cases y with
      | inl E => exact congrArg Sum.inl (gramCorePathOldBlock_injective p W B S A π h)
      | inr u => exact False.elim (gramCorePathOldBlock_ne_new p W B S A π D h)
    | inr u =>
      cases y with
      | inl D => exact False.elim (gramCorePathOldBlock_ne_new p W B S A π D h.symm)
      | inr v => cases u;cases v;rfl
  · intro D
    rcases gramCorePathBlock_cases p W B S A π D with ⟨E,rfl⟩|rfl
    · exact ⟨.inl E,rfl⟩
    · exact ⟨.inr (),rfl⟩

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_dirty_edges` -/

section

/-! # Original dirty classes and edges under clean incidence stretching

Every original class keeps its intrinsic status; both new classes and
both inserted edges are clean. The dirty-edge equivalence retains literal
original edge addresses, with no chosen-tree or kernel premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))

theorem gramCorePathOldCleanCoordinate_iff
    (C : Quotient (gramMinimalPattern W).coordinate) :
    gramCorePathCoordinateClass p W B S A π C∈
      gramIntrinsicCleanCoordinateClasses (gramCorePathInsertedPattern p W B S A π) ↔
        C∈gramIntrinsicCleanCoordinateClasses (gramMinimalPattern W) := by
  rw [mem_gramIntrinsicCleanCoordinateClasses,mem_gramIntrinsicCleanCoordinateClasses]
  constructor
  · rintro ⟨D,hD⟩
    rcases gramCorePathBlock_cases p W B S A π D with ⟨E,rfl⟩|rfl
    · obtain ⟨F,hF,hFC⟩ := Finset.mem_map.mp hD
      exact ⟨E,(gramCorePathCoordinateClass p W B S A π).injective hFC ▸ hF⟩
    · obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hD
      exact False.elim (gramCorePathOldCoordinateClass_ne_new p W B S A π C u hu.symm)
  · rintro ⟨D,hD⟩
    exact ⟨gramCorePathOldBlock p W B S A π D,Finset.mem_map.mpr ⟨C,hD,rfl⟩⟩

theorem gramCorePathNewCleanCoordinate (u : Fin 2) :
    gramCorePathNewCoordinateClass p W B S A π u∈
      gramIntrinsicCleanCoordinateClasses (gramCorePathInsertedPattern p W B S A π) :=
  (mem_gramIntrinsicCleanCoordinateClasses _ _).mpr
    ⟨gramCorePathNewBlock p W B S A π,Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩⟩

theorem gramCorePathOldDirtyCoordinate_iff
    (C : Quotient (gramMinimalPattern W).coordinate) :
    gramCorePathCoordinateClass p W B S A π C∈
      gramIntrinsicDirtyCoordinateClasses (gramCorePathInsertedPattern p W B S A π) ↔
        C∈gramIntrinsicDirtyCoordinateClasses (gramMinimalPattern W) := by
  rw [mem_gramIntrinsicDirtyCoordinateClasses,mem_gramIntrinsicDirtyCoordinateClasses,
    gramCorePathOldCleanCoordinate_iff]

private theorem corePath_old_not_new_edges (e : Fin k) :
    FiniteDoubleGap.old A.layout e∉
      ({FiniteDoubleGap.left A.layout,FiniteDoubleGap.right A.layout} : Finset _) := by
  intro h
  rcases Finset.mem_insert.mp h with h|h
  · exact FiniteDoubleGap.old_ne_left A.layout e h
  · exact FiniteDoubleGap.old_ne_right A.layout e (Finset.mem_singleton.mp h)

/-- Literal old-edge coverage is unchanged; there is one new clean block. -/
theorem gramCorePathOldCoveredEdge_iff (e : Fin k) :
    FiniteDoubleGap.old A.layout e∈gramIntrinsicCoveredEdges (gramCorePathInsertedPattern p W B S A π) ↔
      e∈gramIntrinsicCoveredEdges (gramMinimalPattern W) := by
  simp only [gramIntrinsicCoveredEdges,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨D,hD⟩
    rcases gramCorePathBlock_cases p W B S A π D with ⟨E,rfl⟩|rfl
    · rw [gramCorePathOldBlock_edges] at hD
      obtain ⟨f,hf,hfe⟩ := Finset.mem_image.mp hD
      have hfe' : f=e := (FiniteDoubleGap.old_strictMono A.layout).injective hfe
      exact ⟨E,hfe' ▸ hf⟩
    · rw [gramCorePathNewBlock_edges] at hD
      exact False.elim (corePath_old_not_new_edges p W B S A e hD)
  · rintro ⟨D,hD⟩
    refine ⟨gramCorePathOldBlock p W B S A π D,?_⟩
    rw [gramCorePathOldBlock_edges]
    exact Finset.mem_image.mpr ⟨e,hD,rfl⟩

/-- Exactly the same original edges remain dirty at their literal old positions. -/
theorem gramCorePathOldDirtyEdge_iff (e : Fin k) :
    FiniteDoubleGap.old A.layout e∈gramIntrinsicDirtyOriginalEdges (gramCorePathInsertedPattern p W B S A π) ↔
      e∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W) := by
  simp only [gramIntrinsicDirtyOriginalEdges,Finset.mem_sdiff,Finset.mem_univ,true_and,
    gramCorePathOldCoveredEdge_iff]

theorem gramCorePathNewEdge_not_dirty (j : Fin 2) :
    FiniteDoubleGap.edgeEquiv A.layout (.inr j)∉
      gramIntrinsicDirtyOriginalEdges (gramCorePathInsertedPattern p W B S A π) := by
  intro h
  have hn := (Finset.mem_sdiff.mp h).2
  apply hn
  apply Finset.mem_biUnion.mpr
  refine ⟨gramCorePathNewBlock p W B S A π,Finset.mem_univ _,?_⟩
  rw [gramCorePathNewBlock_edges]
  fin_cases j
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

noncomputable def gramCorePathDirtyEdgeEquiv :
    gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W) ≃
      gramIntrinsicDirtyOriginalEdges (gramCorePathInsertedPattern p W B S A π) := by
  apply Equiv.ofBijective (fun e =>
    (⟨FiniteDoubleGap.old A.layout e.val,(gramCorePathOldDirtyEdge_iff p W B S A π e.val).mpr e.property⟩ :
      gramIntrinsicDirtyOriginalEdges (gramCorePathInsertedPattern p W B S A π)))
  constructor
  · intro e f h
    exact Subtype.ext ((FiniteDoubleGap.old_strictMono A.layout).injective (congrArg Subtype.val h))
  · intro e
    obtain ⟨z,hz⟩ := (FiniteDoubleGap.edgeEquiv A.layout).surjective e.val
    cases z with
    | inl f =>
      have hf : FiniteDoubleGap.old A.layout f=e.val := hz
      refine ⟨⟨f,(gramCorePathOldDirtyEdge_iff p W B S A π f).mp (hf.symm ▸ e.property)⟩,?_⟩
      exact Subtype.ext hf
    | inr j => exact False.elim (gramCorePathNewEdge_not_dirty p W B S A π j (hz.symm ▸ e.property))

@[simp] theorem gramCorePathDirtyEdgeEquiv_val
    (e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    (gramCorePathDirtyEdgeEquiv p W B S A π e).val=FiniteDoubleGap.old A.layout e.val := rfl

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_vertices` -/

section

/-! # Literal vertices of a forward clean incidence stretch

The original sample and block vertices inject. There are exactly two new
vertices, the fresh sample and the new intrinsic clean block. This is a
coordinate classification; adjacency and any protected-core claim require
separate actual incidence arguments.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))

noncomputable def gramCorePathDamagedBlockMap :
    GramIntrinsicDamagedBlock (gramMinimalPattern W) →
      GramIntrinsicDamagedBlock (gramCorePathInsertedPattern p W B S A π)
  | .inl D => .inl (gramCorePathOldBlock p W B S A π D)
  | .inr e => .inr (gramCorePathDirtyEdgeEquiv p W B S A π e)

theorem gramCorePathDamagedBlockMap_injective :
    Function.Injective (gramCorePathDamagedBlockMap p W B S A π) := by
  intro D E h
  cases D with
  | inl D =>
    cases E with
    | inl E => exact congrArg Sum.inl (gramCorePathOldBlock_injective p W B S A π (Sum.inl.inj h))
    | inr e => cases h
  | inr e =>
    cases E with
    | inl D => cases h
    | inr f => exact congrArg Sum.inr ((gramCorePathDirtyEdgeEquiv p W B S A π).injective (Sum.inr.inj h))

noncomputable def gramCorePathDamagedVertexMap :
    GramIntrinsicDamagedVertex (gramMinimalPattern W) →
      GramIntrinsicDamagedVertex (gramCorePathInsertedPattern p W B S A π) :=
  Sum.map (gramCorePathSampleClass p W B S A π) (gramCorePathDamagedBlockMap p W B S A π)

theorem gramCorePathDamagedVertexMap_injective :
    Function.Injective (gramCorePathDamagedVertexMap p W B S A π) := by
  intro u v h
  cases u with
  | inl T =>
    cases v with
    | inl U => exact congrArg Sum.inl ((gramCorePathSampleClass p W B S A π).injective (Sum.inl.inj h))
    | inr D => cases h
  | inr D =>
    cases v with
    | inl T => cases h
    | inr E => exact congrArg Sum.inr (gramCorePathDamagedBlockMap_injective p W B S A π (Sum.inr.inj h))

theorem gramCorePathDamagedBlockMap_ne_new
    (D : GramIntrinsicDamagedBlock (gramMinimalPattern W)) :
    gramCorePathDamagedBlockMap p W B S A π D≠.inl (gramCorePathNewBlock p W B S A π) := by
  intro h
  cases D with
  | inl D => exact gramCorePathOldBlock_ne_new p W B S A π D (Sum.inl.inj h)
  | inr e => cases h

theorem gramCorePathDamagedVertexMap_ne_fresh
    (v : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    gramCorePathDamagedVertexMap p W B S A π v≠.inl (gramCorePathNewSampleClass p W B S A π) := by
  intro h
  cases v with
  | inl T => exact gramCorePathOldSampleClass_ne_new p W B S A π T (Sum.inl.inj h)
  | inr D => cases h

theorem gramCorePathDamagedVertexMap_ne_newblock
    (v : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    gramCorePathDamagedVertexMap p W B S A π v≠.inr (.inl (gramCorePathNewBlock p W B S A π)) := by
  intro h
  cases v with
  | inl T => cases h
  | inr D => exact gramCorePathDamagedBlockMap_ne_new p W B S A π D (Sum.inr.inj h)

/-- Exhaustive actual vertex classification, independent of any graph
subdivision or reverse-erasure family statement. -/
theorem gramCorePathVertex_cases
    (v : GramIntrinsicDamagedVertex (gramCorePathInsertedPattern p W B S A π)) :
    (∃u,v=gramCorePathDamagedVertexMap p W B S A π u) ∨
      v=.inl (gramCorePathNewSampleClass p W B S A π) ∨
        v=.inr (.inl (gramCorePathNewBlock p W B S A π)) := by
  cases v with
  | inl T =>
    rcases gramCorePathSampleClass_cases p W B S A π T with ⟨U,rfl⟩|rfl
    · exact .inl ⟨.inl U,rfl⟩
    · exact .inr (.inl rfl)
  | inr D =>
    cases D with
    | inl D =>
      rcases gramCorePathBlock_cases p W B S A π D with ⟨E,rfl⟩|rfl
      · exact .inl ⟨.inr (.inl E),rfl⟩
      · exact .inr (.inr rfl)
    | inr e =>
      obtain ⟨f,rfl⟩ := (gramCorePathDirtyEdgeEquiv p W B S A π).surjective e
      exact .inl ⟨.inr (.inr f),rfl⟩

/-- The literal new-vertex coordinates for an eventual path-three graph
isomorphism: state zero is the fresh sample, state one the fresh block. -/
noncomputable def gramCorePathVertexEquiv :
    GramIntrinsicDamagedVertex (gramMinimalPattern W) ⊕ Fin 2 ≃
      GramIntrinsicDamagedVertex (gramCorePathInsertedPattern p W B S A π) := by
  let f : GramIntrinsicDamagedVertex (gramMinimalPattern W) ⊕ Fin 2 →
      GramIntrinsicDamagedVertex (gramCorePathInsertedPattern p W B S A π) :=
    Sum.elim (gramCorePathDamagedVertexMap p W B S A π)
      (fun i => if i=0 then .inl (gramCorePathNewSampleClass p W B S A π) else
        .inr (.inl (gramCorePathNewBlock p W B S A π)))
  apply Equiv.ofBijective f
  constructor
  · intro u v h
    cases u with
    | inl u =>
      cases v with
      | inl v => exact congrArg Sum.inl (gramCorePathDamagedVertexMap_injective p W B S A π h)
      | inr i =>
        fin_cases i
        · exact False.elim (gramCorePathDamagedVertexMap_ne_fresh p W B S A π u h)
        · exact False.elim (gramCorePathDamagedVertexMap_ne_newblock p W B S A π u h)
    | inr i =>
      cases v with
      | inl v =>
        fin_cases i
        · exact False.elim (gramCorePathDamagedVertexMap_ne_fresh p W B S A π v h.symm)
        · exact False.elim (gramCorePathDamagedVertexMap_ne_newblock p W B S A π v h.symm)
      | inr j =>
        fin_cases i <;> fin_cases j
        · rfl
        · cases h
        · cases h
        · rfl
  · intro v
    rcases gramCorePathVertex_cases p W B S A π v with ⟨u,rfl⟩|rfl|rfl
    · exact ⟨.inl u,rfl⟩
    · exact ⟨.inr 0,rfl⟩
    · exact ⟨.inr 1,rfl⟩

@[simp] theorem gramCorePathVertexEquiv_old
    (v : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    gramCorePathVertexEquiv p W B S A π (.inl v)=gramCorePathDamagedVertexMap p W B S A π v := rfl

@[simp] theorem gramCorePathVertexEquiv_zero :
    gramCorePathVertexEquiv p W B S A π (.inr 0)=.inl (gramCorePathNewSampleClass p W B S A π) := rfl

@[simp] theorem gramCorePathVertexEquiv_one :
    gramCorePathVertexEquiv p W B S A π (.inr 1)=.inr (.inl (gramCorePathNewBlock p W B S A π)) := rfl

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_incidence` -/

section

/-! # Actual full sample incidences in a forward clean stretch

The selected old clean block loses just its incidence at S and gains the
fresh sample. Every other original damaged block has exactly its old
incidences. The one new clean block joins S and the fresh sample. These are
literal original incidence counts, not a graph-subdivision premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))

theorem gramCorePathOldBlock_degree_old
    (D : GramIntrinsicCleanBlocks (gramMinimalPattern W))
    (T : Quotient (gramMinimalPattern W).sample) :
    gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      (gramIntrinsicCleanBlockEdges (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathOldBlock p W B S A π D)) (gramCorePathSampleClass p W B S A π T)=
      if D=B ∧ T=S then 0 else
        gramSampleDegree (gramMinimalPattern W) (gramIntrinsicCleanBlockEdges (gramMinimalPattern W) D) T := by
  let C := gramIntrinsicCleanBlockClass (gramMinimalPattern W) D
  have hC := gramIntrinsicCleanBlockClass_mem (gramMinimalPattern W) D
  have hm : gramCorePathCoordinateClass p W B S A π C∈(gramCorePathOldBlock p W B S A π D).val :=
    Finset.mem_map.mpr ⟨C,hC,rfl⟩
  have hmem : C∈B.val ↔ D=B := by
    constructor
    · exact gramIntrinsicCleanBlock_eq_of_common_class (gramMinimalPattern W) D B C hC
    · rintro rfl
      exact hC
  rw [gramIntrinsicCleanBlockEdges_eq_support _ _ _ hm,
    gramIntrinsicCleanBlockEdges_eq_support _ _ _ hC,gramCorePathOldCoordinate_degree_old]
  simp only [hmem,C]

theorem gramCorePathOldBlock_degree_fresh
    (D : GramIntrinsicCleanBlocks (gramMinimalPattern W)) :
    gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      (gramIntrinsicCleanBlockEdges (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathOldBlock p W B S A π D)) (gramCorePathNewSampleClass p W B S A π)=
      if D=B then 2 else 0 := by
  let C := gramIntrinsicCleanBlockClass (gramMinimalPattern W) D
  have hC := gramIntrinsicCleanBlockClass_mem (gramMinimalPattern W) D
  have hm : gramCorePathCoordinateClass p W B S A π C∈(gramCorePathOldBlock p W B S A π D).val :=
    Finset.mem_map.mpr ⟨C,hC,rfl⟩
  have hmem : C∈B.val ↔ D=B := by
    constructor
    · exact gramIntrinsicCleanBlock_eq_of_common_class (gramMinimalPattern W) D B C hC
    · rintro rfl
      exact hC
  rw [gramIntrinsicCleanBlockEdges_eq_support _ _ _ hm,gramCorePathOldCoordinate_degree_new]
  simp only [hmem,C]

theorem gramCorePathNewBlock_degree_old (T : Quotient (gramMinimalPattern W).sample) :
    gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      (gramIntrinsicCleanBlockEdges (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathNewBlock p W B S A π)) (gramCorePathSampleClass p W B S A π T)=
      if T=S then 2 else 0 := by
  have hm : gramCorePathNewCoordinateClass p W B S A π 0∈(gramCorePathNewBlock p W B S A π).val :=
    Finset.mem_map.mpr ⟨0,Finset.mem_univ _,rfl⟩
  rw [gramIntrinsicCleanBlockEdges_eq_support _ _ _ hm]
  exact gramCorePathNewCoordinate_degree_old p W B S A π 0 T

theorem gramCorePathNewBlock_degree_fresh :
    gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      (gramIntrinsicCleanBlockEdges (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathNewBlock p W B S A π)) (gramCorePathNewSampleClass p W B S A π)=2 := by
  have hm : gramCorePathNewCoordinateClass p W B S A π 0∈(gramCorePathNewBlock p W B S A π).val :=
    Finset.mem_map.mpr ⟨0,Finset.mem_univ _,rfl⟩
  rw [gramIntrinsicCleanBlockEdges_eq_support _ _ _ hm]
  exact gramCorePathNewCoordinate_degree_new p W B S A π 0

private theorem corePath_dirty_selected_empty
    (e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    (Finset.univ.filter (fun a : GramSampleEndpoint k => a.1∈({e.val} : Finset _) ∧ A.Selected a))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  rcases (Finset.mem_filter.mp ha).2 with ⟨he,j,hj⟩
  have he' := Finset.mem_singleton.mp he
  have hB := (A.member j).1
  rw [hj,he'] at hB
  exact (Finset.mem_sdiff.mp e.property).2 (Finset.mem_biUnion.mpr ⟨B,Finset.mem_univ _,hB⟩)

theorem gramCorePathDirtySingleton_degree_fresh
    (e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      {FiniteDoubleGap.old A.layout e.val} (gramCorePathNewSampleClass p W B S A π)=0 := by
  have h := gramCorePathOldSupport_degree_new p W B S A π ({e.val} : Finset _)
  rw [corePath_dirty_selected_empty p W B S A e,Finset.card_empty] at h
  simpa only [Finset.image_singleton] using h

theorem gramCorePathDirtySingleton_degree_old
    (e : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (T : Quotient (gramMinimalPattern W).sample) :
    gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      {FiniteDoubleGap.old A.layout e.val} (gramCorePathSampleClass p W B S A π T)=
      gramSampleDegree (gramMinimalPattern W) {e.val} T := by
  have h := gramCorePathOldSupport_degree_balance p W B S A π ({e.val} : Finset _) T
  simp only [Finset.image_singleton] at h
  rw [gramCorePathDirtySingleton_degree_fresh] at h
  simpa only [ite_self,add_zero] using h.symm

/-- Uniform full old-block degree formula, retaining original dirty loops. -/
theorem gramCorePathDamagedBlockMap_degree_old
    (D : GramIntrinsicDamagedBlock (gramMinimalPattern W))
    (T : Quotient (gramMinimalPattern W).sample) :
    gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      (gramIntrinsicDamagedBlockEdges (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathDamagedBlockMap p W B S A π D)) (gramCorePathSampleClass p W B S A π T)=
      if D=.inl B ∧ T=S then 0 else
        gramSampleDegree (gramMinimalPattern W) (gramIntrinsicDamagedBlockEdges (gramMinimalPattern W) D) T := by
  cases D with
  | inl D =>
    simpa only [gramCorePathDamagedBlockMap,gramIntrinsicDamagedBlockEdges,Sum.inl.injEq] using
      gramCorePathOldBlock_degree_old p W B S A π D T
  | inr e =>
    change gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      {(gramCorePathDirtyEdgeEquiv p W B S A π e).val} (gramCorePathSampleClass p W B S A π T)=_
    rw [gramCorePathDirtyEdgeEquiv_val]
    simpa [gramIntrinsicDamagedBlockEdges] using
      gramCorePathDirtySingleton_degree_old p W B S A π e T

theorem gramCorePathDamagedBlockMap_degree_fresh
    (D : GramIntrinsicDamagedBlock (gramMinimalPattern W)) :
    gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      (gramIntrinsicDamagedBlockEdges (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathDamagedBlockMap p W B S A π D)) (gramCorePathNewSampleClass p W B S A π)=
      if D=.inl B then 2 else 0 := by
  cases D with
  | inl D =>
    simpa only [gramCorePathDamagedBlockMap,gramIntrinsicDamagedBlockEdges,Sum.inl.injEq] using
      gramCorePathOldBlock_degree_fresh p W B S A π D
  | inr e =>
    change gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      {(gramCorePathDirtyEdgeEquiv p W B S A π e).val} (gramCorePathNewSampleClass p W B S A π)=_
    rw [gramCorePathDirtyEdgeEquiv_val]
    simpa using gramCorePathDirtySingleton_degree_fresh p W B S A π e

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_graph_iso` -/

section

/-! # The actual forward clean stretch is a three-edge subdivision

The graph statement follows from actual generated class/edge coordinates
and literal incidence counts. No old-core, reverse-unit classification or
graph-isomorphism hypothesis is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))

theorem gramCorePathBlockSamples_old_iff
    (D : GramIntrinsicDamagedBlock (gramMinimalPattern W))
    (T : Quotient (gramMinimalPattern W).sample) :
    gramCorePathSampleClass p W B S A π T∈
      gramIntrinsicDamagedBlockSamples (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathDamagedBlockMap p W B S A π D) ↔
      T∈gramIntrinsicDamagedBlockSamples (gramMinimalPattern W) D ∧ ¬(D=.inl B ∧ T=S) := by
  change gramCorePathSampleClass p W B S A π T∈gramActiveSamples _ _ ↔ T∈gramActiveSamples _ _ ∧ _
  rw [mem_gramActiveSamples,mem_gramActiveSamples,gramCorePathDamagedBlockMap_degree_old]
  by_cases h : D=.inl B ∧ T=S <;> simp [h]

theorem gramCorePathBlockSamples_fresh_iff
    (D : GramIntrinsicDamagedBlock (gramMinimalPattern W)) :
    gramCorePathNewSampleClass p W B S A π∈
      gramIntrinsicDamagedBlockSamples (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathDamagedBlockMap p W B S A π D) ↔ D=.inl B := by
  change gramCorePathNewSampleClass p W B S A π∈gramActiveSamples _ _ ↔ _
  rw [mem_gramActiveSamples,gramCorePathDamagedBlockMap_degree_fresh]
  by_cases h : D=.inl B <;> simp [h]

theorem gramCorePathNewBlockSamples_old_iff (T : Quotient (gramMinimalPattern W).sample) :
    gramCorePathSampleClass p W B S A π T∈
      gramIntrinsicDamagedBlockSamples (gramCorePathInsertedPattern p W B S A π)
        (.inl (gramCorePathNewBlock p W B S A π)) ↔ T=S := by
  change gramCorePathSampleClass p W B S A π T∈gramActiveSamples _ _ ↔ _
  rw [mem_gramActiveSamples]
  simp only [gramIntrinsicDamagedBlockEdges]
  rw [gramCorePathNewBlock_degree_old]
  by_cases h : T=S <;> simp [h]

theorem gramCorePathMiddle_adj :
    (gramIntrinsicDamagedGraph (gramCorePathInsertedPattern p W B S A π)).Adj
      (.inl (gramCorePathNewSampleClass p W B S A π))
      (.inr (.inl (gramCorePathNewBlock p W B S A π))) := by
  change gramCorePathNewSampleClass p W B S A π∈gramActiveSamples _ _
  rw [mem_gramActiveSamples]
  simp only [gramIntrinsicDamagedBlockEdges]
  rw [gramCorePathNewBlock_degree_fresh]
  norm_num

include A in
/-- The deleted old edge is a genuine original incidence. -/
theorem gramCorePathSubdivision_old_edge :
    (gramIntrinsicDamagedGraph (gramMinimalPattern W)).Adj
      (.inr (.inl B)) (.inl S) := by
  change S∈gramActiveSamples (gramMinimalPattern W) (gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B)
  rw [mem_gramActiveSamples]
  rw [gramIntrinsicCleanBlockEdges_eq_support _ _ _ (gramIntrinsicCleanBlockClass_mem _ B)]
  rw [gramCorePathCoordinate_root_degree p W B S A _ (gramIntrinsicCleanBlockClass_mem _ B)]
  norm_num

private theorem corePath_old_adj_model
    (u v : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    (gramIntrinsicDamagedGraph (gramCorePathInsertedPattern p W B S A π)).Adj
      (gramCorePathDamagedVertexMap p W B S A π u) (gramCorePathDamagedVertexMap p W B S A π v) ↔
      (gramIntrinsicDamagedGraph (gramMinimalPattern W)).Adj u v ∧
        s(u,v)≠s((Sum.inr (Sum.inl B) : GramIntrinsicDamagedVertex (gramMinimalPattern W)),Sum.inl S) := by
  cases u with
  | inl T =>
    cases v with
    | inl U => change False ↔ False ∧ _; simp
    | inr D =>
      change gramCorePathSampleClass p W B S A π T∈
        gramIntrinsicDamagedBlockSamples (gramCorePathInsertedPattern p W B S A π)
          (gramCorePathDamagedBlockMap p W B S A π D) ↔ _
      rw [gramCorePathBlockSamples_old_iff]
      change (_ ∧ ¬(D=.inl B ∧ T=S)) ↔ (_ ∧
        s((Sum.inl T : GramIntrinsicDamagedVertex (gramMinimalPattern W)),Sum.inr D)≠s(Sum.inr (Sum.inl B),Sum.inl S))
      constructor
      · rintro ⟨ha,hn⟩
        refine ⟨ha,?_⟩
        intro he
        rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩
        · cases h1
        · exact hn ⟨Sum.inr.inj h2,Sum.inl.inj h1⟩
      · rintro ⟨ha,hn⟩
        refine ⟨ha,?_⟩
        rintro ⟨hD,hT⟩
        apply hn
        exact Sym2.eq_iff.mpr (.inr ⟨congrArg Sum.inl hT,congrArg Sum.inr hD⟩)
  | inr D =>
    cases v with
    | inl T =>
      change gramCorePathSampleClass p W B S A π T∈
        gramIntrinsicDamagedBlockSamples (gramCorePathInsertedPattern p W B S A π)
          (gramCorePathDamagedBlockMap p W B S A π D) ↔ _
      rw [gramCorePathBlockSamples_old_iff]
      change (_ ∧ ¬(D=.inl B ∧ T=S)) ↔ (_ ∧
        s((Sum.inr D : GramIntrinsicDamagedVertex (gramMinimalPattern W)),Sum.inl T)≠s(Sum.inr (Sum.inl B),Sum.inl S))
      constructor
      · rintro ⟨ha,hn⟩
        refine ⟨ha,?_⟩
        intro he
        rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩
        · exact hn ⟨Sum.inr.inj h1,Sum.inl.inj h2⟩
        · cases h1
      · rintro ⟨ha,hn⟩
        refine ⟨ha,?_⟩
        rintro ⟨hD,hT⟩
        apply hn
        exact Sym2.eq_iff.mpr (.inl ⟨congrArg Sum.inr hD,congrArg Sum.inl hT⟩)
    | inr E => change False ↔ False ∧ _; simp

theorem gramCorePathFresh_old_adj_iff (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    (gramIntrinsicDamagedGraph (gramCorePathInsertedPattern p W B S A π)).Adj
      (.inl (gramCorePathNewSampleClass p W B S A π)) (gramCorePathDamagedVertexMap p W B S A π u) ↔
      u=.inr (.inl B) := by
  cases u with
  | inl T => change False ↔ Sum.inl T=Sum.inr (Sum.inl B); simp
  | inr D =>
    change gramCorePathNewSampleClass p W B S A π∈gramIntrinsicDamagedBlockSamples _ _ ↔ Sum.inr D=Sum.inr (Sum.inl B)
    simpa only [Sum.inr.injEq] using gramCorePathBlockSamples_fresh_iff p W B S A π D

theorem gramCorePathNewBlock_old_adj_iff (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    (gramIntrinsicDamagedGraph (gramCorePathInsertedPattern p W B S A π)).Adj
      (.inr (.inl (gramCorePathNewBlock p W B S A π))) (gramCorePathDamagedVertexMap p W B S A π u) ↔
      u=.inl S := by
  cases u with
  | inl T =>
    change gramCorePathSampleClass p W B S A π T∈gramIntrinsicDamagedBlockSamples _ _ ↔ Sum.inl T=Sum.inl S
    simpa only [Sum.inl.injEq] using gramCorePathNewBlockSamples_old_iff p W B S A π T
  | inr D => change False ↔ Sum.inr D=Sum.inl S; simp

/-- Full actual graph subdivision, unconditional on membership in a core. -/
noncomputable def gramCorePathGraphIso :
    graphEdgeSubdivision3 (gramIntrinsicDamagedGraph (gramMinimalPattern W))
      (.inr (.inl B)) (.inl S) ≃g gramIntrinsicDamagedGraph (gramCorePathInsertedPattern p W B S A π) where
  toEquiv := gramCorePathVertexEquiv p W B S A π
  map_rel_iff' := by
    intro u v
    cases u with
    | inl u =>
      cases v with
      | inl v => exact corePath_old_adj_model p W B S A π u v
      | inr i =>
        fin_cases i
        · constructor
          · intro h
            exact (gramCorePathFresh_old_adj_iff p W B S A π u).mp h.symm
          · intro h
            exact ((gramCorePathFresh_old_adj_iff p W B S A π u).mpr h).symm
        · constructor
          · intro h
            exact (gramCorePathNewBlock_old_adj_iff p W B S A π u).mp h.symm
          · intro h
            exact ((gramCorePathNewBlock_old_adj_iff p W B S A π u).mpr h).symm
    | inr i =>
      cases v with
      | inl u =>
        fin_cases i
        · exact gramCorePathFresh_old_adj_iff p W B S A π u
        · exact gramCorePathNewBlock_old_adj_iff p W B S A π u
      | inr j =>
        change (gramIntrinsicDamagedGraph (gramCorePathInsertedPattern p W B S A π)).Adj
          (gramCorePathVertexEquiv p W B S A π (.inr i))
          (gramCorePathVertexEquiv p W B S A π (.inr j)) ↔ i≠j
        fin_cases i <;> fin_cases j
        · exact iff_of_false (gramIntrinsicDamagedGraph (gramCorePathInsertedPattern p W B S A π)).irrefl (by decide)
        · exact iff_of_true (gramCorePathMiddle_adj p W B S A π) (by decide)
        · exact iff_of_true (gramCorePathMiddle_adj p W B S A π).symm (by decide)
        · exact iff_of_false (gramIntrinsicDamagedGraph (gramCorePathInsertedPattern p W B S A π)).irrefl (by decide)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
