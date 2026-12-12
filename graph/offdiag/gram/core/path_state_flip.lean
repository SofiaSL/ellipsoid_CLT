import graph.offdiag.gram.core.path_old_coordinate_degrees
import graph.offdiag.gram.core.path

/-!
# Path state flip

This module collects the following parts, each in its own section:

- `path_new_coordinate_degrees`: The new twin support is an actual two-edge sample connection
- `path_state_flip`: Flipping both genuine endpoint states preserves the raw unit
-/

/-! ## `path_new_coordinate_degrees` -/

section

/-! # The new twin support is an actual two-edge sample connection

Its two literal edges each connect the old selected sample to the fresh
sample. This derives zero-or-two degrees and does not assume a block or
graph subdivision law.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- The two new endpoints in a fixed old/fresh state. -/
noncomputable def gramCorePathNewEndpoint {k : ℕ} {p : GramWickPattern k}
    {B : GramIntrinsicCleanBlocks p} {S : Quotient p.sample}
    (A : GramCorePathBoundary p B S) (t : Fin 2) : Fin 2 ↪ GramSampleEndpoint (k+2) where
  toFun j := (FiniteDoubleGap.edgeEquiv A.layout (.inr j),gramCorePathSidePerm (A.side j) t)
  inj' := by
    intro i j h
    exact Sum.inr.inj ((FiniteDoubleGap.edgeEquiv A.layout).injective (congrArg Prod.fst h))

private theorem corePath_new_edge_mem {k : ℕ} {p : GramWickPattern k}
    {B : GramIntrinsicCleanBlocks p} {S : Quotient p.sample}
    (A : GramCorePathBoundary p B S) (j : Fin 2) :
    FiniteDoubleGap.edgeEquiv A.layout (.inr j)∈
      ({FiniteDoubleGap.left A.layout,FiniteDoubleGap.right A.layout} : Finset _) := by
  fin_cases j
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

private theorem corePath_new_endpoint_cases {k : ℕ} {p : GramWickPattern k}
    {B : GramIntrinsicCleanBlocks p} {S : Quotient p.sample}
    (A : GramCorePathBoundary p B S) (a : GramSampleEndpoint (k+2))
    (ha : a.1∈({FiniteDoubleGap.left A.layout,FiniteDoubleGap.right A.layout} : Finset _)) :
    ∃j t,a=gramCorePathNewEndpoint A t j := by
  have he : a.1=FiniteDoubleGap.left A.layout ∨ a.1=FiniteDoubleGap.right A.layout := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using ha
  rcases he with he|he
  · obtain ⟨t,ht⟩ := (gramCorePathSidePerm (A.side 0)).surjective a.2
    exact ⟨0,t,Prod.ext he ht.symm⟩
  · obtain ⟨t,ht⟩ := (gramCorePathSidePerm (A.side 1)).surjective a.2
    exact ⟨1,t,Prod.ext he ht.symm⟩


section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))


theorem gramCorePathNewEndpoint_sample (j t : Fin 2) :
    gramSampleEndpointClass (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathNewEndpoint A t j)=
        if t=0 then gramCorePathSampleClass p W B S A π S else
          gramCorePathNewSampleClass p W B S A π := by
  apply (gramCorePathSampleQuotientEquiv p W B S A π).injective
  have h := gramCorePathSampleQuotientEquiv_new_state p W B S A π j t 0
  have he := gramSlotEndpoint_sample_class (gramCorePathInsertedPattern p W B S A π)
    (gramCorePathNewStateSlot A.layout A.side ((j,t),0))
  rw [gramCorePathNewStateSlot_apply,gramCorePathNewSlotEquiv_apply,
    gramCorePathNewSlot_endpoint] at he
  change gramSampleEndpointClass (gramCorePathInsertedPattern p W B S A π)
    (gramCorePathNewEndpoint A t j)=
      Quotient.mk (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val))
        (gramFactorSample (gramCorePathNewStateSlot A.layout A.side ((j,t),0)).1) at he
  rw [←he] at h
  change gramCorePathSampleQuotientEquiv p W B S A π
    (gramSampleEndpointClass (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathNewEndpoint A t j))=_ at h
  rw [h]
  by_cases ht : t=0
  · simp only [ite_eq_left ht]
    change Sum.inl S=(gramCorePathSampleQuotientEquiv p W B S A π)
      ((gramCorePathSampleQuotientEquiv p W B S A π).symm (.inl S))
    exact (Equiv.apply_symm_apply _ _).symm
  · simp only [ite_eq_right ht]
    change Sum.inr ()=(gramCorePathSampleQuotientEquiv p W B S A π)
      ((gramCorePathSampleQuotientEquiv p W B S A π).symm (.inr ()))
    exact (Equiv.apply_symm_apply _ _).symm


theorem gramCorePathNewSupport_old_endpoint_fiber
    (T : Quotient (gramMinimalPattern W).sample) :
    (Finset.univ.filter (fun a : GramSampleEndpoint (k+2) =>
      a.1∈({FiniteDoubleGap.left A.layout,FiniteDoubleGap.right A.layout} : Finset _) ∧
      gramSampleEndpointClass (gramCorePathInsertedPattern p W B S A π) a=
        gramCorePathSampleClass p W B S A π T))=
      if T=S then Finset.univ.image (gramCorePathNewEndpoint A 0) else ∅ := by
  by_cases hT : T=S
  · subst T
    rw [ite_eq_left rfl]
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rintro ⟨he,hs⟩
      obtain ⟨j,t,rfl⟩ := corePath_new_endpoint_cases A a he
      rw [gramCorePathNewEndpoint_sample] at hs
      fin_cases t
      · exact ⟨j,rfl⟩
      · exact False.elim (gramCorePathOldSampleClass_ne_new p W B S A π S hs.symm)
    · rintro ⟨j,rfl⟩
      refine ⟨corePath_new_edge_mem A j,?_⟩
      rw [gramCorePathNewEndpoint_sample,ite_eq_left rfl]
  · rw [ite_eq_right hT]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    rcases (Finset.mem_filter.mp ha).2 with ⟨he,hs⟩
    obtain ⟨j,t,rfl⟩ := corePath_new_endpoint_cases A a he
    rw [gramCorePathNewEndpoint_sample] at hs
    fin_cases t
    · exact hT ((gramCorePathSampleClass p W B S A π).injective hs).symm
    · exact gramCorePathOldSampleClass_ne_new p W B S A π T hs.symm

theorem gramCorePathNewSupport_new_endpoint_fiber :
    (Finset.univ.filter (fun a : GramSampleEndpoint (k+2) =>
      a.1∈({FiniteDoubleGap.left A.layout,FiniteDoubleGap.right A.layout} : Finset _) ∧
      gramSampleEndpointClass (gramCorePathInsertedPattern p W B S A π) a=
        gramCorePathNewSampleClass p W B S A π))=
      Finset.univ.image (gramCorePathNewEndpoint A 1) := by
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · rintro ⟨he,hs⟩
    obtain ⟨j,t,rfl⟩ := corePath_new_endpoint_cases A a he
    rw [gramCorePathNewEndpoint_sample] at hs
    fin_cases t
    · exact False.elim (gramCorePathOldSampleClass_ne_new p W B S A π S hs)
    · exact ⟨j,rfl⟩
  · rintro ⟨j,rfl⟩
    refine ⟨corePath_new_edge_mem A j,?_⟩
    rw [gramCorePathNewEndpoint_sample,ite_eq_right (show (1 : Fin 2)≠0 from by decide)]

theorem gramCorePathNewCoordinate_degree_old (u : Fin 2)
    (T : Quotient (gramMinimalPattern W).sample) :
    gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      (coordinateEdgeSupport (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathNewCoordinateClass p W B S A π u))
      (gramCorePathSampleClass p W B S A π T)=if T=S then 2 else 0 := by
  rw [gramCorePathNewCoordinate_support,←gramSampleEndpointFiber_card,
    gramCorePathNewSupport_old_endpoint_fiber]
  by_cases hT : T=S
  · rw [ite_eq_left hT,ite_eq_left hT,
      Finset.card_image_of_injective _ (gramCorePathNewEndpoint A 0).injective]
    simp only [Finset.card_univ,Fintype.card_fin]
  · rw [ite_eq_right hT,ite_eq_right hT,Finset.card_empty]

theorem gramCorePathNewCoordinate_degree_new (u : Fin 2) :
    gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      (coordinateEdgeSupport (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathNewCoordinateClass p W B S A π u))
      (gramCorePathNewSampleClass p W B S A π)=2 := by
  rw [gramCorePathNewCoordinate_support,←gramSampleEndpointFiber_card,
    gramCorePathNewSupport_new_endpoint_fiber,
    Finset.card_image_of_injective _ (gramCorePathNewEndpoint A 1).injective]
  simp only [Finset.card_univ,Fintype.card_fin]

theorem gramCorePathNewCoordinate_regular (u : Fin 2)
    (T : Quotient (gramCorePathInsertedPattern p W B S A π).sample) :
    gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      (coordinateEdgeSupport (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathNewCoordinateClass p W B S A π u)) T=0 ∨
      gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      (coordinateEdgeSupport (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathNewCoordinateClass p W B S A π u)) T=2 := by
  rcases gramCorePathSampleClass_cases p W B S A π T with ⟨U,rfl⟩|rfl
  · rw [gramCorePathNewCoordinate_degree_old]
    by_cases hU : U=S <;> simp [hU]
  · exact Or.inr (gramCorePathNewCoordinate_degree_new p W B S A π u)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_state_flip` -/

section

/-! # Flipping both genuine endpoint states preserves the raw unit

The two inserted edges use the SAME port permutation at both sample
states. Simultaneously exchanging old/fresh endpoint states therefore
conjugates the new coordinates while leaving every original raw mate
unchanged. No sample-kernel or clean-support premise occurs here.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramCorePathSidePerm_flip (s t : Fin 2) :
    gramCorePathSidePerm (gramCorePathSidePerm s 1) t=
      gramCorePathSidePerm s (gramCorePathSidePerm 1 t) := by
  fin_cases s <;> fin_cases t <;> simp [gramCorePathSidePerm]

noncomputable def gramCorePathStateFlip (z : GramCorePathNewCoordinates) : GramCorePathNewCoordinates :=
  ((z.1.1,gramCorePathSidePerm 1 z.1.2),z.2)

theorem gramCorePathStateFlip_mate (π : Equiv.Perm (Fin 2)) (z : GramCorePathNewCoordinates) :
    gramCorePathStateFlip (gramCorePathNewMate π z)=
      gramCorePathNewMate π (gramCorePathStateFlip z) := by
  rcases z with ⟨⟨j,t⟩,u⟩
  by_cases hj : j=0 <;> simp [gramCorePathStateFlip,gramCorePathNewMate,hj]

theorem gramCorePathNewStateSlot_flip {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (z : GramCorePathNewCoordinates) :
    gramCorePathNewStateSlot L (fun j => gramCorePathSidePerm (s j) 1) z=
      gramCorePathNewStateSlot L s (gramCorePathStateFlip z) := by
  rcases z with ⟨⟨j,t⟩,u⟩
  change gramCorePathNewSlot L (gramEndpointSlot (j,gramCorePathSidePerm (gramCorePathSidePerm (s j) 1) t) u)=
    gramCorePathNewSlot L (gramEndpointSlot (j,gramCorePathSidePerm (s j) (gramCorePathSidePerm 1 t)) u)
  exact congrArg (fun r : Fin 2 => gramCorePathNewSlot L (gramEndpointSlot (j,r) u))
    (gramCorePathSidePerm_flip (s j) t)

/-- Literal old mates and all eight new original Gaussian slots agree. -/
theorem gramCorePathInsert_flipSides {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) :
    gramCorePathInsert L (fun j => gramCorePathSidePerm (s j) 1) π P=
      gramCorePathInsert L s π P := by
  apply Wick.Pairing.ext
  intro x
  obtain ⟨y,rfl⟩ := (gramCorePathSlotEquiv L).surjective x
  cases y with
  | inl y =>
    change (gramCorePathInsert L (fun j => gramCorePathSidePerm (s j) 1) π P).val
        (gramCorePathOldSlot L y)=
      (gramCorePathInsert L s π P).val (gramCorePathOldSlot L y)
    rw [gramCorePathInsert_old,gramCorePathInsert_old]
  | inr y =>
    obtain ⟨z,rfl⟩ := (gramCorePathNewSlotEquiv (fun j => gramCorePathSidePerm (s j) 1)).surjective y
    change (gramCorePathInsert L (fun j => gramCorePathSidePerm (s j) 1) π P).val
        (gramCorePathNewStateSlot L (fun j => gramCorePathSidePerm (s j) 1) z)=
      (gramCorePathInsert L s π P).val
        (gramCorePathNewStateSlot L (fun j => gramCorePathSidePerm (s j) 1) z)
    calc
      _=gramCorePathNewStateSlot L (fun j => gramCorePathSidePerm (s j) 1) (gramCorePathNewMate π z) :=
        gramCorePathInsert_new_state L _ π P z
      _=gramCorePathNewStateSlot L s (gramCorePathStateFlip (gramCorePathNewMate π z)) :=
        gramCorePathNewStateSlot_flip L s (gramCorePathNewMate π z)
      _=gramCorePathNewStateSlot L s (gramCorePathNewMate π (gramCorePathStateFlip z)) :=
        congrArg (gramCorePathNewStateSlot L s) (gramCorePathStateFlip_mate π z)
      _=(gramCorePathInsert L s π P).val (gramCorePathNewStateSlot L s (gramCorePathStateFlip z)) :=
        (gramCorePathInsert_new_state L s π P (gramCorePathStateFlip z)).symm
      _=(gramCorePathInsert L s π P).val
          (gramCorePathNewStateSlot L (fun j => gramCorePathSidePerm (s j) 1) z) :=
        congrArg (fun a => (gramCorePathInsert L s π P).val a) (gramCorePathNewStateSlot_flip L s z).symm

end EllipsoidFitting.Graph.CompressedLiftGram

end
