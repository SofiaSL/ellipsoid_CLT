import graph.offdiag.gram.fresh.intrinsic_incidence
import graph.graph.edge_subdivision
import graph.offdiag.gram.intrinsic.core_ports
import graph.offdiag.gram.intrinsic.core
import graph.graph.marked_edge_singleton_segment

/-!
# Dirty

This module collects the following parts, each in its own section:

- `dirty_vertices`: Original intrinsic vertices under a fresh dirty-edge split
- `dirty_adjacency`: Literal dirty nonloop incidence subdivision
- `dirty_graph_iso`: The actual dirty nonloop graph is a literal three-edge subdivision
- `dirty_core`: The actual dirty nonloop split subdivides the canonical protected core
- `dirty_core_degrees`: The exact actual induced core and its degrees under a dirty nonloop split
-/

/-! ## `dirty_vertices` -/

section

/-! # Original intrinsic vertices under a fresh dirty-edge split

Every old sample and intrinsic block has a literal injected image. Splitting
a dirty edge introduces exactly two additional graph vertices: the fresh
sample and the new literal dirty-edge block. No loop or core theorem is
assumed in this coordinate classification.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramFreshDamagedBlockMap {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) :
    GramIntrinsicDamagedBlock (gramMinimalPattern W) → GramIntrinsicDamagedBlock (gramFreshInsertedPattern p W π)
  | .inl B => .inl (gramFreshIntrinsicCleanBlockEquiv p W π B)
  | .inr e => .inr ⟨e.val.castSucc,(gramFreshDirtyEdge_old_iff p W π e.val).mpr e.property⟩

theorem gramFreshDamagedBlockMap_injective {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) : Function.Injective (gramFreshDamagedBlockMap p W π) := by
  intro B D h
  cases B with
  | inl B =>
    cases D with
    | inl D => exact congrArg Sum.inl ((gramFreshIntrinsicCleanBlockEquiv p W π).injective (Sum.inl.inj h))
    | inr e => cases h
  | inr e =>
    cases D with
    | inl D => cases h
    | inr f =>
      apply congrArg Sum.inr
      apply Subtype.ext
      have he : e.val.castSucc=f.val.castSucc := congrArg Subtype.val (Sum.inr.inj h)
      exact Fin.ext (congrArg (fun a : Fin (n+2) => a.val) he)

noncomputable def gramFreshDamagedVertexMap {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) :
    GramIntrinsicDamagedVertex (gramMinimalPattern W) → GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π) :=
  Sum.map (gramFreshSampleClass p W π) (gramFreshDamagedBlockMap p W π)

theorem gramFreshDamagedVertexMap_injective {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) : Function.Injective (gramFreshDamagedVertexMap p W π) := by
  intro u v h
  cases u with
  | inl S =>
    cases v with
    | inl T => exact congrArg Sum.inl ((gramFreshSampleClass p W π).injective (Sum.inl.inj h))
    | inr B => cases h
  | inr B =>
    cases v with
    | inl S => cases h
    | inr D => exact congrArg Sum.inr (gramFreshDamagedBlockMap_injective p W π (Sum.inr.inj h))

noncomputable def gramFreshOldDirtyBlock {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    GramIntrinsicDamagedBlock (gramMinimalPattern W) := .inr ⟨Fin.last n,hd⟩

noncomputable def gramFreshNewDirtyBlock {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    GramIntrinsicDamagedBlock (gramFreshInsertedPattern p W π) :=
  .inr ⟨Fin.last (n+1),(gramFreshDirtyEdge_new_iff p W π).mpr hd⟩

theorem gramFreshDamagedBlockMap_ne_new {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (B : GramIntrinsicDamagedBlock (gramMinimalPattern W)) :
    gramFreshDamagedBlockMap p W π B≠gramFreshNewDirtyBlock p W π hd := by
  intro h
  cases B with
  | inl B => cases h
  | inr e =>
    have he : e.val.castSucc=Fin.last (n+1) := congrArg Subtype.val (Sum.inr.inj h)
    exact Fin.castSucc_ne_last e.val he

theorem gramFreshDamagedVertexMap_ne_fresh {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (v : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    gramFreshDamagedVertexMap p W π v≠.inl (gramFreshNewSampleClass p W π) := by
  intro h
  cases v with
  | inl S => exact gramFreshOldSampleClass_ne_new p W π S (Sum.inl.inj h)
  | inr B => cases h

theorem gramFreshDamagedVertexMap_ne_newDirty {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (v : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    gramFreshDamagedVertexMap p W π v≠.inr (gramFreshNewDirtyBlock p W π hd) := by
  intro h
  cases v with
  | inl S => cases h
  | inr B => exact gramFreshDamagedBlockMap_ne_new p W π hd B (Sum.inr.inj h)

/-- The two new vertices and the injected old vertices exhaust the literal graph. -/
theorem gramFreshDirtyVertex_cases {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (v : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π)) :
    (∃u,v=gramFreshDamagedVertexMap p W π u) ∨
      v=.inl (gramFreshNewSampleClass p W π) ∨ v=.inr (gramFreshNewDirtyBlock p W π hd) := by
  cases v with
  | inl S =>
    rcases gramFreshSampleClass_cases p W π S with ⟨T,rfl⟩|rfl
    · exact .inl ⟨.inl T,rfl⟩
    · exact .inr (.inl rfl)
  | inr B =>
    cases B with
    | inl B =>
      obtain ⟨D,rfl⟩ := (gramFreshIntrinsicCleanBlockEquiv p W π).surjective B
      exact .inl ⟨.inr (.inl D),rfl⟩
    | inr e =>
      obtain ⟨e,he⟩ := e
      induction e using Fin.lastCases with
      | last => exact .inr (.inr rfl)
      | cast e =>
        have hOld := (gramFreshDirtyEdge_old_iff p W π e).mp he
        exact .inl ⟨.inr (.inr ⟨e,hOld⟩),rfl⟩

/-- General coverage retains the optional new dirty block as an actual flag. -/
theorem gramFreshAllVertex_cases {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (v : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π)) :
    (∃u,v=gramFreshDamagedVertexMap p W π u) ∨
      v=.inl (gramFreshNewSampleClass p W π) ∨
        ∃hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W),
          v=.inr (gramFreshNewDirtyBlock p W π hd) := by
  cases v with
  | inl S =>
    rcases gramFreshSampleClass_cases p W π S with ⟨T,rfl⟩|rfl
    · exact .inl ⟨.inl T,rfl⟩
    · exact .inr (.inl rfl)
  | inr B =>
    cases B with
    | inl B =>
      obtain ⟨D,rfl⟩ := (gramFreshIntrinsicCleanBlockEquiv p W π).surjective B
      exact .inl ⟨.inr (.inl D),rfl⟩
    | inr e =>
      obtain ⟨e,he⟩ := e
      induction e using Fin.lastCases with
      | last =>
        have hd := (gramFreshDirtyEdge_new_iff p W π).mp he
        exact .inr (.inr ⟨hd,rfl⟩)
      | cast e =>
        have hOld := (gramFreshDirtyEdge_old_iff p W π e).mp he
        exact .inl ⟨.inr (.inr ⟨e,hOld⟩),rfl⟩

theorem gramFreshCleanVertex_cases {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (hn : Fin.last n∉gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (v : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π)) :
    (∃u,v=gramFreshDamagedVertexMap p W π u) ∨ v=.inl (gramFreshNewSampleClass p W π) := by
  rcases gramFreshAllVertex_cases p W π v with h|h|⟨hd,_⟩
  · exact .inl h
  · exact .inr h
  · exact False.elim (hn hd)

theorem gramFreshCleanBlockMap_surjective {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (hn : Fin.last n∉gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    Function.Surjective (gramFreshDamagedBlockMap p W π) := by
  intro B
  rcases gramFreshCleanVertex_cases p W π hn (.inr B) with ⟨u,hu⟩|hu
  · cases u with
    | inl S => cases hu
    | inr D => exact ⟨D,(Sum.inr.inj hu).symm⟩
  · cases hu

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_adjacency` -/

section

/-! # Literal dirty nonloop incidence subdivision

The old last dirty block loses precisely its incidence to the old target
sample. The fresh sample and the new dirty block replace it by a length-three
path. Old loop endpoints are explicitly excluded from the deleted-edge
classification; none of the vertex-coordinate statements needed that premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

private theorem freshDirtySamples {k : ℕ} (p : GramWickPattern k)
    (e : gramIntrinsicDirtyOriginalEdges p) (S : Quotient p.sample) :
    S∈gramIntrinsicDamagedBlockSamples p (.inr e) ↔
      Quotient.mk p.sample e.val=S ∨ Quotient.mk p.sample (nextIndex e.val)=S := by
  change S∈gramActiveSamples p {e.val} ↔_
  constructor
  · intro h
    obtain ⟨a,ha,hend⟩ := gramActiveSample_exists_endpoint p {e.val} S h
    have he : a=e.val := Finset.mem_singleton.mp ha
    subst a
    exact hend
  · rintro (h|h)
    · rw [←h]
      exact (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p {e.val} e.val (Finset.mem_singleton_self _))
    · rw [←h]
      exact (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_target_pos p {e.val} e.val (Finset.mem_singleton_self _))

private theorem freshDirtyLast_not_clean {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W)) :
    Fin.last n∉gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B := by
  intro h
  exact (Finset.mem_sdiff.mp hd).2 (Finset.mem_biUnion.mpr ⟨B,Finset.mem_univ _,h⟩)

/-- Exactly one old sample/block incidence disappears; the endpoints must differ. -/
theorem gramFreshDirtyBlockSamples_old_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
      Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
    (B : GramIntrinsicDamagedBlock (gramMinimalPattern W)) (S : Quotient (gramMinimalPattern W).sample) :
    gramFreshSampleClass p W π S∈gramIntrinsicDamagedBlockSamples (gramFreshInsertedPattern p W π)
      (gramFreshDamagedBlockMap p W π B) ↔
        S∈gramIntrinsicDamagedBlockSamples (gramMinimalPattern W) B ∧
          ¬(B=gramFreshOldDirtyBlock p W hd ∧S=Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))) := by
  cases B with
  | inl B =>
    change gramFreshSampleClass p W π S∈gramIntrinsicDamagedBlockSamples _
      (.inl (gramFreshIntrinsicCleanBlockEquiv p W π B)) ↔_
    rw [gramFreshIntrinsicCleanBlockSamples_old_iff]
    simp [gramFreshOldDirtyBlock]
  | inr e =>
    obtain ⟨e,heD⟩ := e
    by_cases he : e=Fin.last n
    · subst e
      change gramFreshSampleClass p W π S∈gramIntrinsicDamagedBlockSamples _
        (.inr ⟨(Fin.last n).castSucc,_⟩) ↔_
      rw [freshDirtySamples,freshDirtySamples]
      simp only [freshNextOldLast,nextIndex_last,gramFreshSampleClass_mk,
        gramFreshNewSampleClass_mk,gramFreshNewSampleClass_ne_old,
        (gramFreshSampleClass p W π).injective.eq_iff,or_false]
      constructor
      · intro h
        refine ⟨.inl h,?_⟩
        rintro ⟨_,hS⟩
        exact hne (h.trans hS)
      · rintro ⟨h,hNot⟩
        rcases h with h|h
        · exact h
        · exact False.elim (hNot ⟨rfl,h.symm⟩)
    · have hB : (Sum.inr (⟨e,heD⟩ : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
          GramIntrinsicDamagedBlock (gramMinimalPattern W))≠gramFreshOldDirtyBlock p W hd := by
        intro h
        exact he (congrArg Subtype.val (Sum.inr.inj h))
      have hm : gramFreshSampleClass p W π S∈gramIntrinsicDamagedBlockSamples (gramFreshInsertedPattern p W π)
          (gramFreshDamagedBlockMap p W π (.inr ⟨e,heD⟩)) ↔
            S∈gramIntrinsicDamagedBlockSamples (gramMinimalPattern W) (.inr ⟨e,heD⟩) := by
        change gramFreshSampleClass p W π S∈gramIntrinsicDamagedBlockSamples _ (.inr ⟨e.castSucc,_⟩) ↔_
        rw [freshDirtySamples,freshDirtySamples]
        simp only [freshNextOther n e he,gramFreshSampleClass_mk,
          (gramFreshSampleClass p W π).injective.eq_iff]
      exact hm.trans (by simp only [hB,false_and,not_false_eq_true,and_true])

/-- Among old blocks only the split dirty block meets the fresh sample. -/
theorem gramFreshDirtyBlockSamples_new_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (B : GramIntrinsicDamagedBlock (gramMinimalPattern W)) :
    gramFreshNewSampleClass p W π∈gramIntrinsicDamagedBlockSamples (gramFreshInsertedPattern p W π)
      (gramFreshDamagedBlockMap p W π B) ↔ B=gramFreshOldDirtyBlock p W hd := by
  cases B with
  | inl B =>
    change gramFreshNewSampleClass p W π∈gramIntrinsicDamagedBlockSamples _
      (.inl (gramFreshIntrinsicCleanBlockEquiv p W π B)) ↔_
    rw [gramFreshIntrinsicCleanBlockSamples_new_iff]
    simp [freshDirtyLast_not_clean p W hd B,gramFreshOldDirtyBlock]
  | inr e =>
    obtain ⟨e,heD⟩ := e
    change gramFreshNewSampleClass p W π∈gramIntrinsicDamagedBlockSamples _ (.inr ⟨e.castSucc,_⟩) ↔_
    rw [freshDirtySamples]
    by_cases he : e=Fin.last n
    · subst e
      simp [freshNextOldLast,gramFreshSampleClass_mk,gramFreshNewSampleClass_mk,
        gramFreshOldDirtyBlock]
    · have hB : (Sum.inr (⟨e,heD⟩ : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
          GramIntrinsicDamagedBlock (gramMinimalPattern W))≠gramFreshOldDirtyBlock p W hd := by
        intro h
        exact he (congrArg Subtype.val (Sum.inr.inj h))
      simp [freshNextOther n e he,gramFreshSampleClass_mk,gramFreshOldSampleClass_ne_new,hB]

/-- The new dirty block meets the old target and no other old sample. -/
theorem gramFreshNewDirtyBlockSamples_old_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (S : Quotient (gramMinimalPattern W).sample) :
    gramFreshSampleClass p W π S∈gramIntrinsicDamagedBlockSamples (gramFreshInsertedPattern p W π)
      (gramFreshNewDirtyBlock p W π hd) ↔ Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))=S := by
  change gramFreshSampleClass p W π S∈gramIntrinsicDamagedBlockSamples _ (.inr ⟨Fin.last (n+1),_⟩) ↔_
  rw [freshDirtySamples]
  simp only [nextIndex_last,gramFreshNewSampleClass_mk,gramFreshSampleClass_zero,
    gramFreshNewSampleClass_ne_old,false_or,(gramFreshSampleClass p W π).injective.eq_iff]

theorem gramFreshNewDirtyBlockSamples_new {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    gramFreshNewSampleClass p W π∈gramIntrinsicDamagedBlockSamples (gramFreshInsertedPattern p W π)
      (gramFreshNewDirtyBlock p W π hd) := by
  change gramFreshNewSampleClass p W π∈gramIntrinsicDamagedBlockSamples _ (.inr ⟨Fin.last (n+1),_⟩)
  rw [freshDirtySamples]
  exact .inl (gramFreshNewSampleClass_mk p W π)

/-- Full old-vertex adjacency is the old graph with precisely one incidence removed. -/
theorem gramFreshDirtyGraph_old_adj_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
      Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
    (u v : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    (gramIntrinsicDamagedGraph (gramFreshInsertedPattern p W π)).Adj
      (gramFreshDamagedVertexMap p W π u) (gramFreshDamagedVertexMap p W π v) ↔
        (gramIntrinsicDamagedGraph (gramMinimalPattern W)).Adj u v ∧
          ¬((u=.inl (Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))) ∧v=.inr (gramFreshOldDirtyBlock p W hd)) ∨
            (u=.inr (gramFreshOldDirtyBlock p W hd) ∧v=.inl (Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))))) := by
  cases u with
  | inl S =>
    cases v with
    | inl T =>
      change False ↔ False ∧ _
      simp only [false_and]
    | inr B =>
      change gramFreshSampleClass p W π S∈gramIntrinsicDamagedBlockSamples _
        (gramFreshDamagedBlockMap p W π B) ↔
          S∈gramIntrinsicDamagedBlockSamples (gramMinimalPattern W) B ∧ _
      simpa only [Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,
        false_and,and_false,false_or,or_false,and_comm] using
        gramFreshDirtyBlockSamples_old_iff p W π hd hne B S
  | inr B =>
    cases v with
    | inl S =>
      change gramFreshSampleClass p W π S∈gramIntrinsicDamagedBlockSamples _
        (gramFreshDamagedBlockMap p W π B) ↔
          S∈gramIntrinsicDamagedBlockSamples (gramMinimalPattern W) B ∧ _
      simpa only [Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,
        false_and,and_false,false_or,or_false] using
        gramFreshDirtyBlockSamples_old_iff p W π hd hne B S
    | inr D =>
      change False ↔ False ∧ _
      simp only [false_and]

/-- The old split block is one end of the inserted three-incidence path. -/
theorem gramFreshDirtyGraph_fresh_old_adj_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (v : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    (gramIntrinsicDamagedGraph (gramFreshInsertedPattern p W π)).Adj
      (.inl (gramFreshNewSampleClass p W π)) (gramFreshDamagedVertexMap p W π v) ↔
        v=.inr (gramFreshOldDirtyBlock p W hd) := by
  cases v <;> simp [gramFreshDamagedVertexMap,gramIntrinsicDamagedGraph,
    gramFreshDirtyBlockSamples_new_iff p W π hd]

/-- The old target is the other end of the inserted three-incidence path. -/
theorem gramFreshDirtyGraph_newblock_old_adj_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (v : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    (gramIntrinsicDamagedGraph (gramFreshInsertedPattern p W π)).Adj
      (.inr (gramFreshNewDirtyBlock p W π hd)) (gramFreshDamagedVertexMap p W π v) ↔
        v=.inl (Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))) := by
  cases v <;> simp [gramFreshDamagedVertexMap,gramIntrinsicDamagedGraph,
    gramFreshNewDirtyBlockSamples_old_iff p W π hd,eq_comm]

/-- The middle incidence of the inserted path is actual and literal. -/
theorem gramFreshDirtyGraph_middle_adj {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) :
    (gramIntrinsicDamagedGraph (gramFreshInsertedPattern p W π)).Adj
      (.inl (gramFreshNewSampleClass p W π)) (.inr (gramFreshNewDirtyBlock p W π hd)) :=
  gramFreshNewDirtyBlockSamples_new p W π hd

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_graph_iso` -/

section

/-! # The actual dirty nonloop graph is a literal three-edge subdivision

Old vertices are mapped by the actual generated quotient maps, new vertex
zero is the genuine fresh sample, and new vertex one is the new original
dirty-edge block. Full adjacency reflection uses the checked nonloop
incidence deletion law, not a canonical-core or decoder premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2))
variable (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))

noncomputable def gramFreshDirtySubdivisionVertex :
    GramIntrinsicDamagedVertex (gramMinimalPattern W) ⊕ Fin 2 → GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π)
  | .inl u => (gramFreshDamagedVertexMap p W π) u
  | .inr i => if i=0 then (Sum.inl (gramFreshNewSampleClass p W π) : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π)) else (Sum.inr (gramFreshNewDirtyBlock p W π hd) : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π))

@[simp] theorem gramFreshDirtySubdivisionVertex_old (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    gramFreshDirtySubdivisionVertex p W π hd (.inl u)=(gramFreshDamagedVertexMap p W π) u := rfl
@[simp] theorem gramFreshDirtySubdivisionVertex_zero :
    gramFreshDirtySubdivisionVertex p W π hd (.inr (0 : Fin 2))=(Sum.inl (gramFreshNewSampleClass p W π) : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π)) := rfl
@[simp] theorem gramFreshDirtySubdivisionVertex_one :
    gramFreshDirtySubdivisionVertex p W π hd (.inr (1 : Fin 2))=(Sum.inr (gramFreshNewDirtyBlock p W π hd) : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π)) := rfl

theorem gramFreshDirtySubdivisionVertex_bijective :
    Function.Bijective (gramFreshDirtySubdivisionVertex p W π hd) := by
  constructor
  · intro x y h
    cases x with
    | inl u =>
      cases y with
      | inl v => exact congrArg Sum.inl (gramFreshDamagedVertexMap_injective p W π h)
      | inr i =>
        fin_cases i
        · exact False.elim (gramFreshDamagedVertexMap_ne_fresh p W π u h)
        · exact False.elim (gramFreshDamagedVertexMap_ne_newDirty p W π hd u h)
    | inr i =>
      cases y with
      | inl v =>
        fin_cases i
        · exact False.elim (gramFreshDamagedVertexMap_ne_fresh p W π v h.symm)
        · exact False.elim (gramFreshDamagedVertexMap_ne_newDirty p W π hd v h.symm)
      | inr j =>
        fin_cases i <;> fin_cases j
        · rfl
        · cases h
        · cases h
        · rfl
  · intro v
    rcases gramFreshDirtyVertex_cases p W π hd v with ⟨u,hu⟩|h|h
    · exact ⟨.inl u,hu.symm⟩
    · exact ⟨.inr 0,h.symm⟩
    · exact ⟨.inr 1,h.symm⟩

noncomputable def gramFreshDirtySubdivisionVertexEquiv :
    GramIntrinsicDamagedVertex (gramMinimalPattern W) ⊕ Fin 2 ≃ GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π) :=
  Equiv.ofBijective (gramFreshDirtySubdivisionVertex p W π hd)
    (gramFreshDirtySubdivisionVertex_bijective p W π hd)

/-- This is the actual old incidence replaced by the three-edge path. -/
theorem gramFreshDirtySubdivision_old_edge : (gramIntrinsicDamagedGraph (gramMinimalPattern W)).Adj (Sum.inr (gramFreshOldDirtyBlock p W hd) : GramIntrinsicDamagedVertex (gramMinimalPattern W)) (Sum.inl (Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))) : GramIntrinsicDamagedVertex (gramMinimalPattern W)) := by
  change Quotient.mk ((gramMinimalPattern W)).sample (0 : Fin (n+1))∈gramActiveSamples (gramMinimalPattern W) {Fin.last n}
  have h := gramSampleDegree_target_pos (gramMinimalPattern W) {Fin.last n} (Fin.last n) (Finset.mem_singleton_self _)
  rw [OriginalEstimatesProof.nextIndex_last] at h
  exact (mem_gramActiveSamples (gramMinimalPattern W) _ _).mpr h


private theorem freshDirtyOldAdj_model (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
      Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
    (u v : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    (gramIntrinsicDamagedGraph (gramFreshInsertedPattern p W π)).Adj ((gramFreshDamagedVertexMap p W π) u) ((gramFreshDamagedVertexMap p W π) v) ↔
      (gramIntrinsicDamagedGraph (gramMinimalPattern W)).Adj u v ∧ s(u,v)≠s((Sum.inr (gramFreshOldDirtyBlock p W hd) : GramIntrinsicDamagedVertex (gramMinimalPattern W)),(Sum.inl (Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))) : GramIntrinsicDamagedVertex (gramMinimalPattern W))) := by
  have hfull := gramFreshDirtyGraph_old_adj_iff p W π hd hne u v
  constructor
  · intro huv
    obtain ⟨hAdj,hNo⟩ := hfull.mp huv
    refine ⟨hAdj,?_⟩
    intro he
    rcases Sym2.eq_iff.mp he with h|h
    · exact hNo (.inr h)
    · exact hNo (.inl h)
  · rintro ⟨hAdj,hNo⟩
    apply hfull.mpr
    refine ⟨hAdj,?_⟩
    rintro (h|h)
    · exact hNo (Sym2.eq_iff.mpr (.inr h))
    · exact hNo (Sym2.eq_iff.mpr (.inl h))

/-- Exact actual generated-vertex graph isomorphism; the old sample-loop
case is intentionally excluded because it adds a cycle instead. -/
noncomputable def gramFreshDirtyGraphIso (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
      Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))) :
    graphEdgeSubdivision3 (gramIntrinsicDamagedGraph (gramMinimalPattern W)) (Sum.inr (gramFreshOldDirtyBlock p W hd) : GramIntrinsicDamagedVertex (gramMinimalPattern W)) (Sum.inl (Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))) : GramIntrinsicDamagedVertex (gramMinimalPattern W)) ≃g gramIntrinsicDamagedGraph (gramFreshInsertedPattern p W π) where
  toEquiv := gramFreshDirtySubdivisionVertexEquiv p W π hd
  map_rel_iff' := by
    intro x y
    cases x with
    | inl u =>
      cases y with
      | inl v => exact freshDirtyOldAdj_model p W π hd hne u v
      | inr i =>
        fin_cases i
        · change (gramIntrinsicDamagedGraph (gramFreshInsertedPattern p W π)).Adj ((gramFreshDamagedVertexMap p W π) u) (Sum.inl (gramFreshNewSampleClass p W π) : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π)) ↔u=(Sum.inr (gramFreshOldDirtyBlock p W hd) : GramIntrinsicDamagedVertex (gramMinimalPattern W))
          constructor
          · intro h
            exact (gramFreshDirtyGraph_fresh_old_adj_iff p W π hd u).mp h.symm
          · intro h
            exact ((gramFreshDirtyGraph_fresh_old_adj_iff p W π hd u).mpr h).symm
        · change (gramIntrinsicDamagedGraph (gramFreshInsertedPattern p W π)).Adj ((gramFreshDamagedVertexMap p W π) u) (Sum.inr (gramFreshNewDirtyBlock p W π hd) : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π)) ↔u=(Sum.inl (Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))) : GramIntrinsicDamagedVertex (gramMinimalPattern W))
          constructor
          · intro h
            exact (gramFreshDirtyGraph_newblock_old_adj_iff p W π hd u).mp h.symm
          · intro h
            exact ((gramFreshDirtyGraph_newblock_old_adj_iff p W π hd u).mpr h).symm
    | inr i =>
      cases y with
      | inl u =>
        fin_cases i
        · exact gramFreshDirtyGraph_fresh_old_adj_iff p W π hd u
        · exact gramFreshDirtyGraph_newblock_old_adj_iff p W π hd u
      | inr j =>
        change (gramIntrinsicDamagedGraph (gramFreshInsertedPattern p W π)).Adj
          (gramFreshDirtySubdivisionVertex p W π hd (.inr i))
          (gramFreshDirtySubdivisionVertex p W π hd (.inr j)) ↔i≠j
        fin_cases i <;> fin_cases j
        · exact iff_of_false (gramIntrinsicDamagedGraph (gramFreshInsertedPattern p W π)).irrefl (by decide)
        · exact iff_of_true (gramFreshDirtyGraph_middle_adj p W π hd) (by decide)
        · exact iff_of_true (gramFreshDirtyGraph_middle_adj p W π hd).symm (by decide)
        · exact iff_of_false (gramIntrinsicDamagedGraph (gramFreshInsertedPattern p W π)).irrefl (by decide)

@[simp] theorem gramFreshDirtyGraphIso_old (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
      Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
    (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    gramFreshDirtyGraphIso p W π hd hne (.inl u)=(gramFreshDamagedVertexMap p W π) u := rfl
@[simp] theorem gramFreshDirtyGraphIso_zero (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
      Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))) :
    gramFreshDirtyGraphIso p W π hd hne (.inr (0 : Fin 2))=(Sum.inl (gramFreshNewSampleClass p W π) : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π)) := rfl
@[simp] theorem gramFreshDirtyGraphIso_one (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
      Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))) :
    gramFreshDirtyGraphIso p W π hd hne (.inr (1 : Fin 2))=(Sum.inr (gramFreshNewDirtyBlock p W π hd) : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π)) := rfl

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_core` -/

section

/-! # The actual dirty nonloop split subdivides the canonical protected core

The two new vertices belong to the genuine bridge-cut core. Every old vertex
keeps its core status. The new dirty block is genuinely protected; it is not
silently excluded from the new protected set.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

private theorem freshDirty_protected_iso {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ≃g H) (D : A → Prop) (E : B → Prop) (hD : ∀u,D u ↔ E (f u)) (u : A) :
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
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2))
variable (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
variable (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
  Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))

private theorem freshDirty_old_dirty_iff (v : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    (fun v : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π) => ∃d : gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π),v=Sum.inr (Sum.inr d)) ((gramFreshDamagedVertexMap p W π) v) ↔ (fun v : GramIntrinsicDamagedVertex (gramMinimalPattern W) => ∃d : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W),v=Sum.inr (Sum.inr d)) v := by
  cases v with
  | inl S => simp [gramFreshDamagedVertexMap]
  | inr B =>
    cases B with
    | inl B => simp [gramFreshDamagedVertexMap,gramFreshDamagedBlockMap]
    | inr e =>
      constructor
      · intro _
        exact ⟨e,rfl⟩
      · intro _
        exact ⟨⟨e.val.castSucc,(gramFreshDirtyEdge_old_iff p W π e.val).mpr e.property⟩,rfl⟩

private theorem freshDirty_left_core : GramIntrinsicBridgeCore (gramMinimalPattern W) (Sum.inr (gramFreshOldDirtyBlock p W hd) : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :=
  gramIntrinsicDirtyBlock_mem_core (gramMinimalPattern W) ⟨Fin.last n,hd⟩

include hd hne in
private theorem freshDirty_right_core : GramIntrinsicBridgeCore (gramMinimalPattern W) (Sum.inl (Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))) : GramIntrinsicDamagedVertex (gramMinimalPattern W)) := by
  have hn : Quotient.mk ((gramMinimalPattern W)).sample (Fin.last n)≠
      Quotient.mk ((gramMinimalPattern W)).sample (OriginalEstimatesProof.nextIndex (Fin.last n)) := by
    simpa only [OriginalEstimatesProof.nextIndex_last] using hne
  have hh := gramIntrinsicDirty_nonloop_endpoints_mem_core (gramMinimalPattern W) (gramMinimalPairing W) ⟨Fin.last n,hd⟩ hn
  simpa only [OriginalEstimatesProof.nextIndex_last] using hh.2

private theorem freshDirty_core_pull (v : GramIntrinsicDamagedVertex (gramMinimalPattern W) ⊕ Fin 2) :
    graphBridgeCutHull (graphEdgeSubdivision3 (gramIntrinsicDamagedGraph (gramMinimalPattern W)) (Sum.inr (gramFreshOldDirtyBlock p W hd) : GramIntrinsicDamagedVertex (gramMinimalPattern W)) (Sum.inl (Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))) : GramIntrinsicDamagedVertex (gramMinimalPattern W)))
      (graphProtectedVertex (graphEdgeSubdivision3 (gramIntrinsicDamagedGraph (gramMinimalPattern W)) (Sum.inr (gramFreshOldDirtyBlock p W hd) : GramIntrinsicDamagedVertex (gramMinimalPattern W)) (Sum.inl (Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))) : GramIntrinsicDamagedVertex (gramMinimalPattern W)))
        (fun u => (fun v : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π) => ∃d : gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π),v=Sum.inr (Sum.inr d)) ((gramFreshDirtyGraphIso p W π hd hne) u))) v ↔ GramIntrinsicBridgeCore (gramFreshInsertedPattern p W π) ((gramFreshDirtyGraphIso p W π hd hne) v) :=
  graphBridgeCutHull_iso_iff (gramFreshDirtyGraphIso p W π hd hne)
    (graphProtectedVertex _ (fun u => (fun v : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π) => ∃d : gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π),v=Sum.inr (Sum.inr d)) ((gramFreshDirtyGraphIso p W π hd hne) u))) (graphProtectedVertex _ (fun v : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π) => ∃d : gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π),v=Sum.inr (Sum.inr d)))
    (freshDirty_protected_iso (gramFreshDirtyGraphIso p W π hd hne) (fun u => (fun v : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π) => ∃d : gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π),v=Sum.inr (Sum.inr d)) ((gramFreshDirtyGraphIso p W π hd hne) u)) (fun v : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π) => ∃d : gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π),v=Sum.inr (Sum.inr d)) (fun _ => Iff.rfl)) v

include hd hne

/-- No actual old sample or block gains or loses core membership. -/
theorem gramFreshDirtyBridgeCore_old_iff (v : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    GramIntrinsicBridgeCore (gramFreshInsertedPattern p W π) ((gramFreshDamagedVertexMap p W π) v) ↔ GramIntrinsicBridgeCore (gramMinimalPattern W) v := by
  have hD (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) : (fun v : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π) => ∃d : gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π),v=Sum.inr (Sum.inr d)) ((gramFreshDirtyGraphIso p W π hd hne) (.inl u)) ↔ (fun v : GramIntrinsicDamagedVertex (gramMinimalPattern W) => ∃d : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W),v=Sum.inr (Sum.inr d)) u :=
    freshDirty_old_dirty_iff p W π u
  exact (freshDirty_core_pull p W π hd hne (.inl v)).symm.trans
    (graphEdgeSubdivision3_protectedCore_old_iff (gramIntrinsicDamagedGraph (gramMinimalPattern W))
      (gramFreshDirtySubdivision_old_edge p W hd) (fun v : GramIntrinsicDamagedVertex (gramMinimalPattern W) => ∃d : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W),v=Sum.inr (Sum.inr d)) (fun u => (fun v : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π) => ∃d : gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π),v=Sum.inr (Sum.inr d)) ((gramFreshDirtyGraphIso p W π hd hne) u)) hD
      (freshDirty_left_core p W hd) (freshDirty_right_core p W hd hne) v)

/-- The inserted fresh sample and dirty block are on the actual protected core. -/
theorem gramFreshDirtyBridgeCore_new (i : Fin 2) :
    GramIntrinsicBridgeCore (gramFreshInsertedPattern p W π) ((gramFreshDirtyGraphIso p W π hd hne) (.inr i)) := by
  apply (freshDirty_core_pull p W π hd hne (.inr i)).mp
  exact graphEdgeSubdivision3_protectedCore_new (gramIntrinsicDamagedGraph (gramMinimalPattern W))
    (gramFreshDirtySubdivision_old_edge p W hd) (fun v : GramIntrinsicDamagedVertex (gramMinimalPattern W) => ∃d : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W),v=Sum.inr (Sum.inr d)) (fun u => (fun v : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π) => ∃d : gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π),v=Sum.inr (Sum.inr d)) ((gramFreshDirtyGraphIso p W π hd hne) u))
    (freshDirty_old_dirty_iff p W π)
    (freshDirty_left_core p W hd) (freshDirty_right_core p W hd hne) i

theorem gramFreshDirtyBridgeCore_fresh :
    GramIntrinsicBridgeCore (gramFreshInsertedPattern p W π) (.inl (gramFreshNewSampleClass p W π)) :=
  gramFreshDirtyBridgeCore_new p W π hd hne 0

theorem gramFreshDirtyBridgeCore_newblock :
    GramIntrinsicBridgeCore (gramFreshInsertedPattern p W π) (.inr (gramFreshNewDirtyBlock p W π hd)) :=
  gramFreshDirtyBridgeCore_new p W π hd hne 1

/-- Exhaustive actual core membership, including both literal new vertices. -/
theorem gramFreshDirtyBridgeCore_cases (v : GramIntrinsicDamagedVertex (gramFreshInsertedPattern p W π)) :
    GramIntrinsicBridgeCore (gramFreshInsertedPattern p W π) v ↔
      (∃u,GramIntrinsicBridgeCore (gramMinimalPattern W) u ∧ (gramFreshDamagedVertexMap p W π) u=v) ∨
        v=.inl (gramFreshNewSampleClass p W π) ∨ v=.inr (gramFreshNewDirtyBlock p W π hd) := by
  constructor
  · intro hv
    rcases gramFreshDirtyVertex_cases p W π hd v with ⟨u,rfl⟩|rfl|rfl
    · exact .inl ⟨u,(gramFreshDirtyBridgeCore_old_iff p W π hd hne u).mp hv,rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro (⟨u,hu,rfl⟩|rfl|rfl)
    · exact (gramFreshDirtyBridgeCore_old_iff p W π hd hne u).mpr hu
    · exact gramFreshDirtyBridgeCore_fresh p W π hd hne
    · exact gramFreshDirtyBridgeCore_newblock p W π hd hne

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_core_degrees` -/

section

/-! # The exact actual induced core and its degrees under a dirty nonloop split -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance freshDirtyCoreQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance freshDirtyCoreVertexFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2))
variable (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
variable (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
  Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))

include hd in
noncomputable def gramFreshDirtyOldBlockCore : GramIntrinsicCoreVertex (gramMinimalPattern W) :=
  ⟨(Sum.inr (gramFreshOldDirtyBlock p W hd) : GramIntrinsicDamagedVertex (gramMinimalPattern W)),gramIntrinsicDirtyBlock_mem_core (gramMinimalPattern W) ⟨Fin.last n,hd⟩⟩

include hd hne in
noncomputable def gramFreshDirtyOldTargetCore : GramIntrinsicCoreVertex (gramMinimalPattern W) := by
  refine ⟨(Sum.inl (Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))) : GramIntrinsicDamagedVertex (gramMinimalPattern W)),?_⟩
  have hn : Quotient.mk ((gramMinimalPattern W)).sample (Fin.last n)≠
      Quotient.mk ((gramMinimalPattern W)).sample (OriginalEstimatesProof.nextIndex (Fin.last n)) := by
    simpa only [OriginalEstimatesProof.nextIndex_last] using hne
  have hh := gramIntrinsicDirty_nonloop_endpoints_mem_core (gramMinimalPattern W) (gramMinimalPairing W) ⟨Fin.last n,hd⟩ hn
  simpa only [OriginalEstimatesProof.nextIndex_last] using hh.2

include hd hne

private noncomputable def freshDirtyInducedPullIso :
    (graphEdgeSubdivision3 (gramIntrinsicDamagedGraph (gramMinimalPattern W)) (Sum.inr (gramFreshOldDirtyBlock p W hd) : GramIntrinsicDamagedVertex (gramMinimalPattern W)) (Sum.inl (Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))) : GramIntrinsicDamagedVertex (gramMinimalPattern W))).induce
      {v | GramIntrinsicBridgeCore (gramFreshInsertedPattern p W π) ((gramFreshDirtyGraphIso p W π hd hne) v)} ≃g gramIntrinsicCoreGraph (gramFreshInsertedPattern p W π) where
  toEquiv := Equiv.subtypeEquivOfSubtype (p:=GramIntrinsicBridgeCore (gramFreshInsertedPattern p W π))
    (gramFreshDirtyGraphIso p W π hd hne).toEquiv
  map_rel_iff' := by
    intro x y
    change (gramIntrinsicDamagedGraph (gramFreshInsertedPattern p W π)).Adj
      ((gramFreshDirtyGraphIso p W π hd hne) x.val) ((gramFreshDirtyGraphIso p W π hd hne) y.val) ↔
      (graphEdgeSubdivision3 (gramIntrinsicDamagedGraph (gramMinimalPattern W))
        (Sum.inr (gramFreshOldDirtyBlock p W hd))
        (Sum.inl (Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))))).Adj x.val y.val
    exact (gramFreshDirtyGraphIso p W π hd hne).map_rel_iff

/-- The actual new core is the old core with this genuine incidence subdivided. -/
noncomputable def gramFreshDirtyCoreGraphIso :
    graphEdgeSubdivision3 (gramIntrinsicCoreGraph (gramMinimalPattern W))
      (gramFreshDirtyOldBlockCore p W hd) (gramFreshDirtyOldTargetCore p W hd hne) ≃g
      gramIntrinsicCoreGraph (gramFreshInsertedPattern p W π) :=
  (graphEdgeSubdivision3InducedIso (gramIntrinsicDamagedGraph (gramMinimalPattern W))
    (GramIntrinsicBridgeCore (gramMinimalPattern W)) (fun v => GramIntrinsicBridgeCore (gramFreshInsertedPattern p W π) ((gramFreshDirtyGraphIso p W π hd hne) v))
    (gramFreshDirtyBridgeCore_old_iff p W π hd hne)
    (gramFreshDirtyBridgeCore_new p W π hd hne)
    (gramFreshDirtyOldBlockCore p W hd).property
    (gramFreshDirtyOldTargetCore p W hd hne).property).trans
      (freshDirtyInducedPullIso p W π hd hne)

@[simp] theorem gramFreshDirtyCoreGraphIso_old_val (v : GramIntrinsicCoreVertex (gramMinimalPattern W)) :
    (gramFreshDirtyCoreGraphIso p W π hd hne (.inl v)).val=
      gramFreshDamagedVertexMap p W π v.val := rfl

@[simp] theorem gramFreshDirtyCoreGraphIso_zero_val :
    (gramFreshDirtyCoreGraphIso p W π hd hne (.inr (0 : Fin 2))).val=
      .inl (gramFreshNewSampleClass p W π) := rfl

@[simp] theorem gramFreshDirtyCoreGraphIso_one_val :
    (gramFreshDirtyCoreGraphIso p W π hd hne (.inr (1 : Fin 2))).val=
      .inr (gramFreshNewDirtyBlock p W π hd) := rfl

theorem gramFreshDirtyCore_degree_old (v : GramIntrinsicCoreVertex (gramMinimalPattern W)) :
    (gramIntrinsicCoreGraph (gramFreshInsertedPattern p W π)).degree (gramFreshDirtyCoreGraphIso p W π hd hne (.inl v))=
      (gramIntrinsicCoreGraph (gramMinimalPattern W)).degree v := by
  exact ((gramFreshDirtyCoreGraphIso p W π hd hne).degree_eq (.inl v)).trans
    (graphEdgeSubdivision3_degree_old (gramIntrinsicCoreGraph (gramMinimalPattern W))
      (a:=gramFreshDirtyOldBlockCore p W hd) (b:=gramFreshDirtyOldTargetCore p W hd hne)
      (gramFreshDirtySubdivision_old_edge p W hd) v)

theorem gramFreshDirtyCore_degree_new (i : Fin 2) :
    (gramIntrinsicCoreGraph (gramFreshInsertedPattern p W π)).degree (gramFreshDirtyCoreGraphIso p W π hd hne (.inr i))=2 := by
  exact ((gramFreshDirtyCoreGraphIso p W π hd hne).degree_eq (.inr i)).trans
    (graphEdgeSubdivision3_degree_new (gramIntrinsicCoreGraph (gramMinimalPattern W)) i)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
