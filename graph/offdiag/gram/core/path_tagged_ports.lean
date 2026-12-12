import graph.offdiag.gram.core.path_endpoint_ports

/-! # Exact OLD-to-forward transport of original attachment tags

The transport depends on the attachment tag. At the selected old sample
it replaces a selected occurrence by its new state-zero occurrence; at the
old block it keeps the old-edge image. Thus two old tags over the same
original endpoint separate without being deduplicated. All maps concern
literal original endpoints and genuine actual core membership.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance stretchTagQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance stretchTagCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))

/-- Literal image of an original endpoint at a specified OLD physical
vertex. The tag, not just the projected endpoint, selects the branch. -/
noncomputable def gramCorePathPortImage (_π : Equiv.Perm (Fin 2))
    (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) (a : GramSampleEndpoint k) :
    GramSampleEndpoint (k+2) :=
  if h : u=.inl S ∧ A.Selected a then
    gramCorePathNewEndpoint A 0 (Classical.choose h.2)
  else gramCorePathOldEndpoint A.layout a

/-- A literal retraction sufficient to prove injection of every
attachment-dependent endpoint map, before any core hypothesis. -/
noncomputable def gramCorePathPortRetraction (_π : Equiv.Perm (Fin 2)) (a : GramSampleEndpoint (k+2)) :
    GramSampleEndpoint k :=
  match (FiniteDoubleGap.edgeEquiv A.layout).symm a.1 with
  | .inl e => (e,a.2)
  | .inr j => A.endpoint j

@[simp] theorem gramCorePathPortRetraction_old (a : GramSampleEndpoint k) :
    gramCorePathPortRetraction p W B S A π (gramCorePathOldEndpoint A.layout a)=a := by
  change (match (FiniteDoubleGap.edgeEquiv A.layout).symm
    (FiniteDoubleGap.edgeEquiv A.layout (.inl a.1)) with
    | .inl e => (e,a.2)
    | .inr j => A.endpoint j)=a
  rw [Equiv.symm_apply_apply]

@[simp] theorem gramCorePathPortRetraction_new (j t : Fin 2) :
    gramCorePathPortRetraction p W B S A π (gramCorePathNewEndpoint A t j)=A.endpoint j := by
  change (match (FiniteDoubleGap.edgeEquiv A.layout).symm
    (FiniteDoubleGap.edgeEquiv A.layout (.inr j)) with
    | .inl e => (e,gramCorePathSidePerm (A.side j) t)
    | .inr j => A.endpoint j)=_
  rw [Equiv.symm_apply_apply]

@[simp] theorem gramCorePathPortRetraction_image
    (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) (a : GramSampleEndpoint k) :
    gramCorePathPortRetraction p W B S A π (gramCorePathPortImage p W B S A π u a)=a := by
  unfold gramCorePathPortImage
  split_ifs with h
  · rw [gramCorePathPortRetraction_new]
    exact Classical.choose_spec h.2
  · exact gramCorePathPortRetraction_old p W B S A π a

theorem gramCorePathPortImage_injective (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    Function.Injective (gramCorePathPortImage p W B S A π u) := by
  intro a b h
  have he := congrArg (gramCorePathPortRetraction p W B S A π) h
  simpa only [gramCorePathPortRetraction_image] using he

theorem gramCorePathPortImage_unselected (u : GramIntrinsicDamagedVertex (gramMinimalPattern W))
    (a : GramSampleEndpoint k) (h : ¬(u=.inl S ∧ A.Selected a)) :
    gramCorePathPortImage p W B S A π u a=gramCorePathOldEndpoint A.layout a := by
  exact dite_eq_right h

/-- Outgoing and incoming original endpoint types are retained literally;
no successor replacement is used by the tag map. -/
@[simp] theorem gramCorePathPortImage_side
    (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) (a : GramSampleEndpoint k) :
    (gramCorePathPortImage p W B S A π u a).2=a.2 := by
  unfold gramCorePathPortImage
  split_ifs with h
  · change gramCorePathSidePerm (A.side (Classical.choose h.2)) 0=a.2
    rw [gramCorePathSidePerm_zero]
    exact congrArg Prod.snd (Classical.choose_spec h.2)
  · rfl

/-- The actual sample-tag branch uses the new state-zero port, retaining
its chronological boundary index and original endpoint side. -/
theorem gramCorePathPortImage_sample_selected
    (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) (hu : u=.inl S) (j : Fin 2) :
    gramCorePathPortImage p W B S A π u (A.endpoint j)=gramCorePathNewEndpoint A 0 j := by
  have hs : A.Selected (A.endpoint j) := ⟨j,rfl⟩
  unfold gramCorePathPortImage
  rw [dite_eq_left ⟨hu,hs⟩]
  apply congrArg (gramCorePathNewEndpoint A 0)
  exact A.endpoint.injective (Classical.choose_spec hs)

/-- The BLOCK tag over the SAME old boundary occurrence keeps the old
edge image. It is not sent along the sample-tag branch. -/
theorem gramCorePathPortImage_block_selected (j : Fin 2) :
    gramCorePathPortImage p W B S A π (.inr (.inl B)) (A.endpoint j)=
      gramCorePathOldEndpoint A.layout (A.endpoint j) := by
  apply gramCorePathPortImage_unselected
  rintro ⟨h,_⟩
  cases h

theorem gramCorePathPortImage_selected_tags_split (j : Fin 2) :
    gramCorePathPortImage p W B S A π (.inl S) (A.endpoint j)≠
      gramCorePathPortImage p W B S A π (.inr (.inl B)) (A.endpoint j) := by
  rw [gramCorePathPortImage_sample_selected p W B S A π _ rfl,
    gramCorePathPortImage_block_selected]
  intro h
  have he0 : FiniteDoubleGap.edgeEquiv A.layout (.inr j)=
      FiniteDoubleGap.edgeEquiv A.layout (.inl (A.endpoint j).1) := congrArg Prod.fst h
  have he := (FiniteDoubleGap.edgeEquiv A.layout).injective he0
  cases he

variable (hBc : GramIntrinsicBridgeCore (gramMinimalPattern W) (.inr (.inl B)))
variable (hSc : GramIntrinsicBridgeCore (gramMinimalPattern W) (.inl S))
include hBc hSc

theorem gramCorePathPortImage_mem (u : GramIntrinsicCoreVertex (gramMinimalPattern W))
    (a : GramSampleEndpoint k) (ha : a∈gramIntrinsicCoreAttachmentPortsAt (gramMinimalPattern W) u) :
    gramCorePathPortImage p W B S A π u.val a∈gramIntrinsicCoreAttachmentPortsAt
      (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathCoreGraphIso p W B S A π hBc hSc (.inl u)) := by
  by_cases h : u.val=.inl S ∧ A.Selected a
  · unfold gramCorePathPortImage
    rw [dite_eq_left h]
    exact (gramCorePathNewEndpoint_ports_iff p W B S A π hBc hSc u _ 0).mpr ⟨h.1,rfl⟩
  · rw [gramCorePathPortImage_unselected p W B S A π u.val a h]
    exact (gramCorePathOldEndpoint_ports_iff p W B S A π hBc hSc u a).mpr ⟨ha,h⟩

/-- Exact per-old-core-vertex endpoint fiber equivalence, with every
selected sample occurrence replaced and every other literal tag retained. -/
noncomputable def gramCorePathPortsAtEquiv (u : GramIntrinsicCoreVertex (gramMinimalPattern W)) :
    {a : GramSampleEndpoint k // a∈gramIntrinsicCoreAttachmentPortsAt (gramMinimalPattern W) u} ≃
      {a : GramSampleEndpoint (k+2) // a∈gramIntrinsicCoreAttachmentPortsAt
        (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathCoreGraphIso p W B S A π hBc hSc (.inl u))} := by
  apply Equiv.ofBijective (fun a =>
    (⟨gramCorePathPortImage p W B S A π u.val a.val,
      gramCorePathPortImage_mem p W B S A π hBc hSc u a.val a.property⟩ :
      {a : GramSampleEndpoint (k+2) // a∈gramIntrinsicCoreAttachmentPortsAt
        (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathCoreGraphIso p W B S A π hBc hSc (.inl u))}))
  constructor
  · intro a b h
    exact Subtype.ext (gramCorePathPortImage_injective p W B S A π u.val (congrArg Subtype.val h))
  · intro a
    obtain ⟨z,hz⟩ := (FiniteDoubleGap.edgeEquiv A.layout).surjective a.val.1
    cases z with
    | inl e =>
      let b : GramSampleEndpoint k := (e,a.val.2)
      have hba : gramCorePathOldEndpoint A.layout b=a.val := Prod.ext hz rfl
      have hm := (gramCorePathOldEndpoint_ports_iff p W B S A π hBc hSc u b).mp
        (hba.symm ▸ a.property)
      refine ⟨⟨b,hm.1⟩,Subtype.ext ?_⟩
      change gramCorePathPortImage p W B S A π u.val b=a.val
      rw [gramCorePathPortImage_unselected p W B S A π u.val b hm.2]
      exact hba
    | inr j =>
      let t : Fin 2 := (gramCorePathSidePerm (A.side j)).symm a.val.2
      have hba : gramCorePathNewEndpoint A t j=a.val :=
        Prod.ext hz ((gramCorePathSidePerm (A.side j)).apply_symm_apply a.val.2)
      have hm := (gramCorePathNewEndpoint_ports_iff p W B S A π hBc hSc u j t).mp
        (hba.symm ▸ a.property)
      have hb : A.endpoint j∈gramIntrinsicCoreAttachmentPortsAt (gramMinimalPattern W) u := by
        apply (gramIntrinsicCoreAttachmentPortsAt_mem_iff (gramMinimalPattern W) u _).mpr
        rw [(A.member j).2,gramCorePathSelectedEndpoint_block p W B S A _ ⟨j,rfl⟩]
        exact ⟨hSc,hBc,.inl hm.1⟩
      refine ⟨⟨A.endpoint j,hb⟩,Subtype.ext ?_⟩
      change gramCorePathPortImage p W B S A π u.val (A.endpoint j)=a.val
      rw [gramCorePathPortImage_sample_selected p W B S A π u.val hm.1 j]
      rw [hm.2] at hba
      exact hba

/-- Whole attachment-tag transport. This is a true OLD-to-forward
bijection, rather than merely a cast between equal reconstructed patterns. -/
noncomputable def gramCorePathTaggedPortEquiv :
    GramIntrinsicTaggedCorePort (gramMinimalPattern W) ≃
      GramIntrinsicTaggedCorePort (gramCorePathInsertedPattern p W B S A π) :=
  Equiv.sigmaCongr (gramCorePathCoreAttachmentEquiv p W B S A π hBc hSc)
    (fun u => gramCorePathPortsAtEquiv p W B S A π hBc hSc u.val)

@[simp] theorem gramCorePathTaggedPortEquiv_original
    (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W)) :
    gramIntrinsicTaggedCorePort_original (gramCorePathTaggedPortEquiv p W B S A π hBc hSc z)=
      gramCorePathPortImage p W B S A π (gramIntrinsicTaggedCorePort_attachment z).val
        (gramIntrinsicTaggedCorePort_original z) := rfl

@[simp] theorem gramCorePathTaggedPortEquiv_attachment
    (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W)) :
    gramIntrinsicTaggedCorePort_attachment (gramCorePathTaggedPortEquiv p W B S A π hBc hSc z)=
      gramCorePathCoreGraphIso p W B S A π hBc hSc (.inl (gramIntrinsicTaggedCorePort_attachment z)) := rfl

@[simp] theorem gramCorePathTaggedPortEquiv_side
    (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W)) :
    (gramIntrinsicTaggedCorePort_original
      (gramCorePathTaggedPortEquiv p W B S A π hBc hSc z)).2=
        (gramIntrinsicTaggedCorePort_original z).2 := by
  rw [gramCorePathTaggedPortEquiv_original,gramCorePathPortImage_side]

theorem gramCorePathTaggedPort_card :
    Nat.card (GramIntrinsicTaggedCorePort (gramCorePathInsertedPattern p W B S A π))=
      Nat.card (GramIntrinsicTaggedCorePort (gramMinimalPattern W)) :=
  (Nat.card_congr (gramCorePathTaggedPortEquiv p W B S A π hBc hSc)).symm

end
end EllipsoidFitting.Graph.CompressedLiftGram
