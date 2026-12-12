import graph.offdiag.gram.fresh.sample_restriction
import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.intrinsic.damaged_incidence
import graph.offdiag.gram.intrinsic.bridge_core

/-!
# Intrinsic incidence

This module collects the following parts, each in its own section:

- `sample_supports`: Literal edge supports after insertion of one fresh sample
- `sample_degrees`: Exact sample incidence degrees of fresh-edge subdivision
- `intrinsic_blocks`: Actual intrinsic twin blocks survive fresh-sample subdivision
- `intrinsic_incidence`: Exact intrinsic incidences at a fresh sample
-/

/-! ## `sample_supports` -/

section

/-! # Literal edge supports after insertion of one fresh sample

One old edge becomes the two consecutive original edges on either side of
the fresh sample. Every other edge stays literal. Coordinate classes are
the same actual generated classes, transported by the checked quotient map.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

noncomputable def gramFreshCoordinateClass {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) :
    Quotient (gramMinimalPattern W).coordinate ≃ Quotient (gramFreshInsertedPattern p W π).coordinate :=
  (gramFreshCoordinateQuotientEquiv n π W.val).symm

noncomputable def gramFreshSampleClass {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) :
    Quotient (gramMinimalPattern W).sample ↪ Quotient (gramFreshInsertedPattern p W π).sample :=
  (Function.Embedding.inl).trans (gramFreshSampleQuotientEquiv n π W.val).symm.toEmbedding

noncomputable def gramFreshNewSampleClass {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) :
    Quotient (gramFreshInsertedPattern p W π).sample :=
  (gramFreshSampleQuotientEquiv n π W.val).symm (.inr ())

@[simp] theorem gramFreshSampleClass_mk {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) (e : Fin (n+1)) :
    Quotient.mk (gramFreshInsertedPattern p W π).sample e.castSucc=
      gramFreshSampleClass p W π (Quotient.mk (gramMinimalPattern W).sample e) := by
  apply (gramFreshSampleQuotientEquiv n π W.val).injective
  change gramFreshSampleLabel n W.val e.castSucc=
    gramFreshSampleQuotientEquiv n π W.val ((gramFreshSampleQuotientEquiv n π W.val).symm
      (.inl (Quotient.mk _ e)))
  rw [Equiv.apply_symm_apply,gramFreshSampleLabel_old]

@[simp] theorem gramFreshNewSampleClass_mk {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) :
    Quotient.mk (gramFreshInsertedPattern p W π).sample (Fin.last (n+1))=
      gramFreshNewSampleClass p W π := by
  apply (gramFreshSampleQuotientEquiv n π W.val).injective
  change gramFreshSampleLabel n W.val (Fin.last (n+1))=
    gramFreshSampleQuotientEquiv n π W.val ((gramFreshSampleQuotientEquiv n π W.val).symm (.inr ()))
  rw [Equiv.apply_symm_apply,gramFreshSampleLabel_last]

@[simp] theorem gramFreshNewSampleClass_ne_old {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) (S : Quotient (gramMinimalPattern W).sample) :
    gramFreshNewSampleClass p W π≠gramFreshSampleClass p W π S := by
  intro h
  have hh := (gramFreshSampleQuotientEquiv n π W.val).symm.injective h
  cases hh

@[simp] theorem gramFreshOldSampleClass_ne_new {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) (S : Quotient (gramMinimalPattern W).sample) :
    gramFreshSampleClass p W π S≠gramFreshNewSampleClass p W π :=
  (gramFreshNewSampleClass_ne_old p W π S).symm

theorem gramFreshSampleClass_cases {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (S : Quotient (gramFreshInsertedPattern p W π).sample) :
    (∃T,S=gramFreshSampleClass p W π T) ∨ S=gramFreshNewSampleClass p W π := by
  obtain ⟨T,rfl⟩ := (gramFreshSampleQuotientEquiv n π W.val).symm.surjective S
  cases T with
  | inl T => exact .inl ⟨T,rfl⟩
  | inr u => cases u;exact .inr rfl

@[simp] theorem gramFreshCoordinateClass_mk {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) (e : Fin (n+1)) (u : Fin 2) :
    Quotient.mk (gramFreshInsertedPattern p W π).coordinate (e.castSucc,u)=
      gramFreshCoordinateClass p W π (Quotient.mk (gramMinimalPattern W).coordinate (e,u)) := by
  apply (gramFreshCoordinateQuotientEquiv n π W.val).injective
  change Quotient.mk _ (gramFreshCoordinateCollapse n π (e.castSucc,u))=
    gramFreshCoordinateQuotientEquiv n π W.val ((gramFreshCoordinateQuotientEquiv n π W.val).symm
      (Quotient.mk _ (e,u)))
  rw [Equiv.apply_symm_apply]
  simp [gramFreshCoordinateCollapse]

@[simp] theorem gramFreshNewCoordinateClass_mk {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    Quotient.mk (gramFreshInsertedPattern p W π).coordinate (Fin.last (n+1),u)=
      gramFreshCoordinateClass p W π (Quotient.mk (gramMinimalPattern W).coordinate (Fin.last n,π.symm u)) := by
  apply (gramFreshCoordinateQuotientEquiv n π W.val).injective
  change Quotient.mk _ (gramFreshCoordinateCollapse n π (Fin.last (n+1),u))=
    gramFreshCoordinateQuotientEquiv n π W.val ((gramFreshCoordinateQuotientEquiv n π W.val).symm
      (Quotient.mk _ (Fin.last n,π.symm u)))
  rw [Equiv.apply_symm_apply,gramFreshCoordinateCollapse_last]

noncomputable def gramFreshExpandedSupport (n : ℕ) (F : Finset (Fin (n+1))) : Finset (Fin (n+2)) :=
  F.image Fin.castSucc ∪ if Fin.last n∈F then {Fin.last (n+1)} else ∅

@[simp] theorem mem_gramFreshExpandedSupport_old (n : ℕ) (F : Finset (Fin (n+1))) (e : Fin (n+1)) :
    e.castSucc∈gramFreshExpandedSupport n F ↔ e∈F := by
  by_cases h : Fin.last n∈F <;> simp [gramFreshExpandedSupport,h,Fin.castSucc_ne_last]

@[simp] theorem mem_gramFreshExpandedSupport_new (n : ℕ) (F : Finset (Fin (n+1))) :
    Fin.last (n+1)∈gramFreshExpandedSupport n F ↔ Fin.last n∈F := by
  by_cases h : Fin.last n∈F <;> simp [gramFreshExpandedSupport,h,Fin.castSucc_ne_last]

theorem gramFreshExpandedSupport_injective (n : ℕ) : Function.Injective (gramFreshExpandedSupport n) := by
  intro F H h
  apply Finset.ext
  intro e
  have hh : e.castSucc∈gramFreshExpandedSupport n F ↔ e.castSucc∈gramFreshExpandedSupport n H := by rw [h]
  simpa only [mem_gramFreshExpandedSupport_old] using hh

/-- The old last edge and the new edge carry exactly the same two classes. -/
theorem gramFreshCoordinateClass_support {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) (C : Quotient (gramMinimalPattern W).coordinate) :
    coordinateEdgeSupport (gramFreshInsertedPattern p W π) (gramFreshCoordinateClass p W π C)=
      gramFreshExpandedSupport n (coordinateEdgeSupport (gramMinimalPattern W) C) := by
  apply Finset.ext
  intro e
  induction e using Fin.lastCases with
  | last =>
    rw [mem_gramFreshExpandedSupport_new,mem_coordinateEdgeSupport_iff_exists,
      mem_coordinateEdgeSupport_iff_exists]
    constructor
    · rintro ⟨u,hu⟩
      rw [gramFreshNewCoordinateClass_mk] at hu
      exact ⟨π.symm u,(gramFreshCoordinateClass p W π).injective hu⟩
    · rintro ⟨u,hu⟩
      refine ⟨π u,?_⟩
      rw [gramFreshNewCoordinateClass_mk,Equiv.symm_apply_apply,hu]
  | cast e =>
    rw [mem_gramFreshExpandedSupport_old,mem_coordinateEdgeSupport_iff_exists,
      mem_coordinateEdgeSupport_iff_exists]
    constructor
    · rintro ⟨u,hu⟩
      rw [gramFreshCoordinateClass_mk] at hu
      exact ⟨u,(gramFreshCoordinateClass p W π).injective hu⟩
    · rintro ⟨u,hu⟩
      refine ⟨u,?_⟩
      rw [gramFreshCoordinateClass_mk,hu]

theorem gramFreshCoordinateClass_support_eq_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) (C D : Quotient (gramMinimalPattern W).coordinate) :
    coordinateEdgeSupport (gramFreshInsertedPattern p W π) (gramFreshCoordinateClass p W π C)=
      coordinateEdgeSupport (gramFreshInsertedPattern p W π) (gramFreshCoordinateClass p W π D) ↔
        coordinateEdgeSupport (gramMinimalPattern W) C=coordinateEdgeSupport (gramMinimalPattern W) D := by
  rw [gramFreshCoordinateClass_support,gramFreshCoordinateClass_support]
  exact (gramFreshExpandedSupport_injective n).eq_iff

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `sample_degrees` -/

section

/-! # Exact sample incidence degrees of fresh-edge subdivision

Both endpoints of every old support retain their incidence counts, including
old loops. The genuinely fresh sample contributes two incidences exactly
when the old last edge belongs to that support.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

@[simp] theorem gramFreshSampleClass_zero {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) :
    Quotient.mk (gramFreshInsertedPattern p W π).sample (0 : Fin (n+2))=
      gramFreshSampleClass p W π (Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1))) :=
  gramFreshSampleClass_mk p W π (0 : Fin (n+1))

/-- Old sample degrees are unchanged even when the subdivided old edge is a loop. -/
theorem gramFreshExpandedSupport_degree_old {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) (F : Finset (Fin (n+1)))
    (S : Quotient (gramMinimalPattern W).sample) :
    gramSampleDegree (gramFreshInsertedPattern p W π) (gramFreshExpandedSupport n F)
      (gramFreshSampleClass p W π S)=gramSampleDegree (gramMinimalPattern W) F S := by
  let dg : Fin (n+2) → ℕ := fun e => if e∈gramFreshExpandedSupport n F then
    (if Quotient.mk (gramFreshInsertedPattern p W π).sample e=gramFreshSampleClass p W π S then 1 else 0)+
      (if Quotient.mk (gramFreshInsertedPattern p W π).sample (nextIndex e)=gramFreshSampleClass p W π S then 1 else 0) else 0
  let ds : Fin (n+1) → ℕ := fun e => if e∈F then
    (if Quotient.mk (gramMinimalPattern W).sample e=S then 1 else 0)+
      (if Quotient.mk (gramMinimalPattern W).sample (nextIndex e)=S then 1 else 0) else 0
  change (∑ e,dg e)=∑e,ds e
  have hother (e : Fin n) : dg e.castSucc.castSucc=ds e.castSucc := by
    dsimp only [dg,ds]
    simp only [mem_gramFreshExpandedSupport_old,freshNextOther n e.castSucc (Fin.castSucc_ne_last e),
      gramFreshSampleClass_mk,(gramFreshSampleClass p W π).injective.eq_iff]
  have hlast : dg (Fin.last n).castSucc+dg (Fin.last (n+1))=ds (Fin.last n) := by
    dsimp only [dg,ds]
    simp only [mem_gramFreshExpandedSupport_old,mem_gramFreshExpandedSupport_new,
      freshNextOldLast,nextIndex_last,gramFreshSampleClass_mk,gramFreshNewSampleClass_mk,gramFreshSampleClass_zero,
      gramFreshNewSampleClass_ne_old,ite_false,(gramFreshSampleClass p W π).injective.eq_iff,
      add_zero,zero_add]
    by_cases h : Fin.last n∈F <;> simp [h]
  rw [Fin.sum_univ_castSucc dg,Fin.sum_univ_castSucc (fun e : Fin (n+1) => dg e.castSucc),
    Fin.sum_univ_castSucc ds]
  have hsum : (∑e : Fin n,dg e.castSucc.castSucc)=∑e : Fin n,ds e.castSucc :=
    Finset.sum_congr rfl (fun e _ => hother e)
  rw [hsum,add_assoc,hlast]

/-- The fresh sample degree is exactly zero or two, with no hidden simplicity premise. -/
theorem gramFreshExpandedSupport_degree_new {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) (F : Finset (Fin (n+1))) :
    gramSampleDegree (gramFreshInsertedPattern p W π) (gramFreshExpandedSupport n F)
      (gramFreshNewSampleClass p W π)=if Fin.last n∈F then 2 else 0 := by
  let dg : Fin (n+2) → ℕ := fun e => if e∈gramFreshExpandedSupport n F then
    (if Quotient.mk (gramFreshInsertedPattern p W π).sample e=gramFreshNewSampleClass p W π then 1 else 0)+
      (if Quotient.mk (gramFreshInsertedPattern p W π).sample (nextIndex e)=gramFreshNewSampleClass p W π then 1 else 0) else 0
  change (∑e,dg e)=_
  have hother (e : Fin n) : dg e.castSucc.castSucc=0 := by
    dsimp only [dg]
    simp only [mem_gramFreshExpandedSupport_old,freshNextOther n e.castSucc (Fin.castSucc_ne_last e),
      gramFreshSampleClass_mk,gramFreshOldSampleClass_ne_new,ite_false,zero_add,ite_self]
  have hlast : dg (Fin.last n).castSucc+dg (Fin.last (n+1))=if Fin.last n∈F then 2 else 0 := by
    dsimp only [dg]
    simp only [mem_gramFreshExpandedSupport_old,mem_gramFreshExpandedSupport_new,
      freshNextOldLast,nextIndex_last,gramFreshSampleClass_mk,gramFreshNewSampleClass_mk,gramFreshSampleClass_zero,
      gramFreshOldSampleClass_ne_new,ite_false,ite_true,add_zero,zero_add]
    by_cases h : Fin.last n∈F <;> simp [h]
  rw [Fin.sum_univ_castSucc dg,Fin.sum_univ_castSucc (fun e : Fin (n+1) => dg e.castSucc)]
  have hsum : (∑e : Fin n,dg e.castSucc.castSucc)=0 := Finset.sum_eq_zero (fun e _ => hother e)
  rw [hsum,zero_add,hlast]

/-- Two-regularity of an actual support is preserved and reflected. -/
theorem gramFreshExpandedSupport_degree_zero_or_two_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) (F : Finset (Fin (n+1))) :
    (∀S,gramSampleDegree (gramFreshInsertedPattern p W π) (gramFreshExpandedSupport n F) S=0 ∨
      gramSampleDegree (gramFreshInsertedPattern p W π) (gramFreshExpandedSupport n F) S=2) ↔
    ∀S,gramSampleDegree (gramMinimalPattern W) F S=0 ∨gramSampleDegree (gramMinimalPattern W) F S=2 := by
  constructor
  · intro h S
    simpa only [gramFreshExpandedSupport_degree_old] using h (gramFreshSampleClass p W π S)
  · intro h S
    rcases gramFreshSampleClass_cases p W π S with ⟨T,rfl⟩|rfl
    · simpa only [gramFreshExpandedSupport_degree_old] using h T
    · rw [gramFreshExpandedSupport_degree_new]
      by_cases he : Fin.last n∈F <;> simp [he]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `intrinsic_blocks` -/

section

/-! # Actual intrinsic twin blocks survive fresh-sample subdivision

The coordinate quotient is unchanged and its supports subdivide one literal
edge. Both directions use actual generated connected supports. There is no
assumption that an entire root/source word is injective or that a global
scheme fiber is stable.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- Unordered two-class intrinsic blocks are preserved and reflected exactly. -/
theorem gramFreshIntrinsicCleanBlock_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (B : Finset (Quotient (gramMinimalPattern W).coordinate)) :
    GramIntrinsicCleanBlock (gramFreshInsertedPattern p W π)
      (B.map (gramFreshCoordinateClass p W π).toEmbedding) ↔
        GramIntrinsicCleanBlock (gramMinimalPattern W) B := by
  let E := gramFreshCoordinateClass p W π
  let po := gramMinimalPattern W
  let pg := gramFreshInsertedPattern p W π
  constructor
  · intro h
    refine ⟨by simpa only [Finset.card_map] using h.1,?_⟩
    intro C hC
    have hEC : E C∈B.map E.toEmbedding := Finset.mem_map.mpr ⟨C,hC,rfl⟩
    have hg := h.2 (E C) hEC
    refine ⟨gramCoordinateSupport_nonempty po C,
      gramCoordinateSupport_connected_of_generated_coordinate po (gramMinimalPairing W) rfl C,?_,?_⟩
    · intro S
      have hd := hg.2.2.1 (gramFreshSampleClass p W π S)
      rw [gramFreshCoordinateClass_support] at hd
      simpa only [gramFreshExpandedSupport_degree_old] using hd
    · intro D hD
      have hED : E D∈B.map E.toEmbedding := Finset.mem_map.mpr ⟨D,hD,rfl⟩
      exact (gramFreshCoordinateClass_support_eq_iff p W π D C).mp (hg.2.2.2 (E D) hED)
  · intro h
    refine ⟨by simpa only [Finset.card_map] using h.1,?_⟩
    intro C hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_map.mp hC
    have hd := h.2 D hD
    refine ⟨gramCoordinateSupport_nonempty pg (E D),
      gramCoordinateSupport_connected_of_generated_coordinate pg (gramFreshInsertedPairing p W π) rfl (E D),?_,?_⟩
    · change ∀S,gramSampleDegree (gramFreshInsertedPattern p W π)
        (coordinateEdgeSupport (gramFreshInsertedPattern p W π) (gramFreshCoordinateClass p W π D)) S=0 ∨
          gramSampleDegree (gramFreshInsertedPattern p W π)
            (coordinateEdgeSupport (gramFreshInsertedPattern p W π) (gramFreshCoordinateClass p W π D)) S=2
      rw [gramFreshCoordinateClass_support]
      exact (gramFreshExpandedSupport_degree_zero_or_two_iff p W π _).mpr hd.2.2.1
    · intro C hC
      obtain ⟨F,hF,rfl⟩ := Finset.mem_map.mp hC
      exact (gramFreshCoordinateClass_support_eq_iff p W π F D).mpr (hd.2.2.2 F hF)

noncomputable def gramFreshIntrinsicCleanBlockEquiv {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) :
    GramIntrinsicCleanBlocks (gramMinimalPattern W) ≃ GramIntrinsicCleanBlocks (gramFreshInsertedPattern p W π) :=
  (Equiv.finsetCongr (gramFreshCoordinateClass p W π)).subtypeEquiv
    (p := GramIntrinsicCleanBlock (gramMinimalPattern W))
    (q := GramIntrinsicCleanBlock (gramFreshInsertedPattern p W π)) (fun B =>
      (gramFreshIntrinsicCleanBlock_iff p W π B).symm)

@[simp] theorem gramFreshIntrinsicCleanBlockEquiv_val {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W)) :
    (gramFreshIntrinsicCleanBlockEquiv p W π B).val=
      B.val.map (gramFreshCoordinateClass p W π).toEmbedding := rfl

theorem gramFreshIntrinsicCleanCoordinateClass_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) (C : Quotient (gramMinimalPattern W).coordinate) :
    gramFreshCoordinateClass p W π C∈gramIntrinsicCleanCoordinateClasses (gramFreshInsertedPattern p W π) ↔
      C∈gramIntrinsicCleanCoordinateClasses (gramMinimalPattern W) := by
  rw [mem_gramIntrinsicCleanCoordinateClasses,mem_gramIntrinsicCleanCoordinateClasses]
  constructor
  · rintro ⟨B,hB⟩
    obtain ⟨D,rfl⟩ := (gramFreshIntrinsicCleanBlockEquiv p W π).surjective B
    rw [gramFreshIntrinsicCleanBlockEquiv_val] at hB
    obtain ⟨F,hF,hFC⟩ := Finset.mem_map.mp hB
    have he : F=C := (gramFreshCoordinateClass p W π).injective hFC
    exact ⟨D,he ▸ hF⟩
  · rintro ⟨B,hB⟩
    refine ⟨gramFreshIntrinsicCleanBlockEquiv p W π B,?_⟩
    rw [gramFreshIntrinsicCleanBlockEquiv_val]
    exact Finset.mem_map.mpr ⟨C,hB,rfl⟩

theorem gramFreshIntrinsicDirtyCoordinateClass_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) (C : Quotient (gramMinimalPattern W).coordinate) :
    gramFreshCoordinateClass p W π C∈gramIntrinsicDirtyCoordinateClasses (gramFreshInsertedPattern p W π) ↔
      C∈gramIntrinsicDirtyCoordinateClasses (gramMinimalPattern W) := by
  rw [mem_gramIntrinsicDirtyCoordinateClasses,mem_gramIntrinsicDirtyCoordinateClasses,
    gramFreshIntrinsicCleanCoordinateClass_iff]

theorem gramFreshIntrinsicCleanBlockEdges {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W)) :
    gramIntrinsicCleanBlockEdges (gramFreshInsertedPattern p W π) (gramFreshIntrinsicCleanBlockEquiv p W π B)=
      gramFreshExpandedSupport n (gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B) := by
  let C := gramIntrinsicCleanBlockClass (gramMinimalPattern W) B
  have hC := gramIntrinsicCleanBlockClass_mem (gramMinimalPattern W) B
  have hgC : gramFreshCoordinateClass p W π C∈(gramFreshIntrinsicCleanBlockEquiv p W π B).val := by
    rw [gramFreshIntrinsicCleanBlockEquiv_val]
    exact Finset.mem_map.mpr ⟨C,hC,rfl⟩
  rw [gramIntrinsicCleanBlockEdges_eq_support _ _ _ hgC,
    gramIntrinsicCleanBlockEdges_eq_support _ _ _ hC,gramFreshCoordinateClass_support]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `intrinsic_incidence` -/

section

/-! # Exact intrinsic incidences at a fresh sample

Clean blocks retain every old incidence and acquire the fresh sample exactly
when they contain the split edge. Literal covered/dirty edge status and the
actual block-of-edge function are preserved, with the two new edge cases
stated separately. This supplies graph-wedge data without a core premise.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramFreshCoveredEdge_old_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) (e : Fin (n+1)) :
    e.castSucc∈gramIntrinsicCoveredEdges (gramFreshInsertedPattern p W π) ↔
      e∈gramIntrinsicCoveredEdges (gramMinimalPattern W) := by
  rw [gramIntrinsicCoveredEdges_iff_clean_class _ _ 0,gramFreshCoordinateClass_mk,
    gramFreshIntrinsicCleanCoordinateClass_iff,←gramIntrinsicCoveredEdges_iff_clean_class _ _ 0]

theorem gramFreshCoveredEdge_new_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) :
    Fin.last (n+1)∈gramIntrinsicCoveredEdges (gramFreshInsertedPattern p W π) ↔
      Fin.last n∈gramIntrinsicCoveredEdges (gramMinimalPattern W) := by
  rw [gramIntrinsicCoveredEdges_iff_clean_class _ _ 0,gramFreshNewCoordinateClass_mk,
    gramFreshIntrinsicCleanCoordinateClass_iff,←gramIntrinsicCoveredEdges_iff_clean_class _ _ (π.symm 0)]

theorem gramFreshDirtyEdge_old_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) (e : Fin (n+1)) :
    e.castSucc∈gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π) ↔
      e∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W) := by
  simp only [gramIntrinsicDirtyOriginalEdges,Finset.mem_sdiff,Finset.mem_univ,true_and,
    gramFreshCoveredEdge_old_iff]

theorem gramFreshDirtyEdge_new_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) :
    Fin.last (n+1)∈gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π) ↔
      Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W) := by
  simp only [gramIntrinsicDirtyOriginalEdges,Finset.mem_sdiff,Finset.mem_univ,true_and,
    gramFreshCoveredEdge_new_iff]

theorem gramFreshIntrinsicCleanBlockSamples_old_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W)) (S : Quotient (gramMinimalPattern W).sample) :
    gramFreshSampleClass p W π S∈gramIntrinsicDamagedBlockSamples (gramFreshInsertedPattern p W π)
      (.inl (gramFreshIntrinsicCleanBlockEquiv p W π B)) ↔
        S∈gramIntrinsicDamagedBlockSamples (gramMinimalPattern W) (.inl B) := by
  change gramFreshSampleClass p W π S∈gramActiveSamples _ (gramIntrinsicCleanBlockEdges _ _ ) ↔
    S∈gramActiveSamples _ (gramIntrinsicCleanBlockEdges _ B)
  rw [gramFreshIntrinsicCleanBlockEdges,mem_gramActiveSamples,gramFreshExpandedSupport_degree_old,
    ←mem_gramActiveSamples]

theorem gramFreshIntrinsicCleanBlockSamples_new_iff {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W)) :
    gramFreshNewSampleClass p W π∈gramIntrinsicDamagedBlockSamples (gramFreshInsertedPattern p W π)
      (.inl (gramFreshIntrinsicCleanBlockEquiv p W π B)) ↔
        Fin.last n∈gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B := by
  change gramFreshNewSampleClass p W π∈gramActiveSamples _ (gramIntrinsicCleanBlockEdges _ _ ) ↔_
  rw [gramFreshIntrinsicCleanBlockEdges,mem_gramActiveSamples,gramFreshExpandedSupport_degree_new]
  by_cases h : Fin.last n∈gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B <;> simp [h]

theorem gramFreshDamagedBlockOfEdge_old_clean {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W)) (e : Fin (n+1))
    (he : e∈gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B) :
    gramIntrinsicDamagedBlockOfEdge (gramFreshInsertedPattern p W π) e.castSucc=
      .inl (gramFreshIntrinsicCleanBlockEquiv p W π B) := by
  apply gramIntrinsicDamagedBlock_mem_unique _ (gramFreshInsertedPairing p W π) e.castSucc
    _ _ (gramIntrinsicDamagedBlockOfEdge_mem _ _)
  change e.castSucc∈gramIntrinsicCleanBlockEdges _ _
  rw [gramFreshIntrinsicCleanBlockEdges,mem_gramFreshExpandedSupport_old]
  exact he

theorem gramFreshDamagedBlockOfEdge_new_clean {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2))
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
    (he : Fin.last n∈gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B) :
    gramIntrinsicDamagedBlockOfEdge (gramFreshInsertedPattern p W π) (Fin.last (n+1))=
      .inl (gramFreshIntrinsicCleanBlockEquiv p W π B) := by
  apply gramIntrinsicDamagedBlock_mem_unique _ (gramFreshInsertedPairing p W π) (Fin.last (n+1))
    _ _ (gramIntrinsicDamagedBlockOfEdge_mem _ _)
  change Fin.last (n+1)∈gramIntrinsicCleanBlockEdges _ _
  rw [gramFreshIntrinsicCleanBlockEdges,mem_gramFreshExpandedSupport_new]
  exact he

end EllipsoidFitting.Graph.CompressedLiftGram

end
