import graph.vertical.initial.structural_inflation
import graph.vertical.initial.structural_literal_marks
import graph.vertical.initial.endpoint.pruning_alphabet_budget

/-!
# Endpoint refund

This module collects the following parts, each in its own section:

- `completion_orientation`: Literal matched marks determine the actual completion orientation
- `endpoint_refund`: Literal original marks already contain endpoint-refund anchors
-/

/-! ## `completion_orientation` -/

section

/-! # Literal matched marks determine the actual completion orientation

The full-root completion cannot silently choose the opposite orientation
from the one retained in the actual literal packet. The two outer labels
are distinct, so the orientation is unique. These statements apply to any
compatible realized packet, not just one particular choice operator.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival InitialRootInflation

theorem boundaryOrientation_unique {d : ℕ} (τ : FramedShape)
    (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d) (hij : i≠j)
    (f g : Bool) (hf : BoundaryOrientation τ c i j f)
    (hg : BoundaryOrientation τ c i j g) : f=g := by
  cases f <;> cases g
  · rfl
  · simp only [BoundaryOrientation,Bool.false_eq_true,ite_false,ite_true] at hf hg
    exact False.elim (hij (hf.1.symm.trans hg.1))
  · simp only [BoundaryOrientation,Bool.false_eq_true,ite_false,ite_true] at hf hg
    exact False.elim (hij (hg.1.symm.trans hf.1))
  · rfl

theorem realized_literal_matched_boundaryOrientation {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ)
    (z : ∀ b,LiteralMark (τ b)) (hM : (literalMarks τ z).Realized p)
    (b : Fin K) (rev : Bool) (hz : z b=Sum.inr (Sum.inr rev)) :
    BoundaryOrientation (τ b) (p.canonicalLabeling.sourceCircles b)
      (p.canonicalLabeling.outerLeft b) (p.canonicalLabeling.outerRight b) rev := by
  have hport (u : Fin 2) : p.circle.r (outerCircle τ b u)
      (sourceCircle τ b (matchedPort (τ b) rev u)) := by
    apply hM.2 (outerCircle τ b u,sourceCircle τ b (matchedPort (τ b) rev u))
    apply Finset.mem_biUnion.mpr
    refine ⟨b,Finset.mem_univ _,?_⟩
    fin_cases u <;> simp [hz,circleMarks]
  have hnum (u : Fin 2) : p.canonicalLabeling.circle (outerCircle τ b u)=
      p.canonicalLabeling.circle (sourceCircle τ b (matchedPort (τ b) rev u)) := by
    exact congrArg (Fintype.equivFin (Quotient p.circle)) (Quotient.sound (hport u))
  have h0 := hnum 0
  have h1 := hnum 1
  cases rev
  · exact ⟨h0.symm,h1.symm⟩
  · exact ⟨h1.symm,h0.symm⟩

theorem literal_matched_completionFlip_eq {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (hm : AllSectorMarked p k)
    (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p)
    (b : Fin K) (rev : Bool) (hz : z b=Sum.inr (Sum.inr rev)) :
    completionFlip p k hm b=rev := by
  have hkind : k b≠0 ∧ k b≠4 := by
    simpa only [hz,CompatibleLiteralMark] using hk b
  have hf := completionFlip_spec p k hm b
  rcases hf with hf | hf | hf
  · exact False.elim (hkind.1 hf)
  · exact False.elim (hkind.2 hf)
  · exact boundaryOrientation_unique (τ b) _ _ _ (p.canonicalLabeling.outer_distinct b)
      _ _ hf (realized_literal_matched_boundaryOrientation p z hM b rev hz)

/-- Any setoid containing the actual packet contains every boundary relation
needed by the ACTUAL completion. This is the local generator hypothesis
used by the complete circle-relation equality. -/
theorem literal_marks_completion_ports {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (hm : AllSectorMarked p k)
    (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p)
    (S : Setoid (CircleOccurrence τ))
    (hS : ∀ a∈(literalMarks τ z).circle,S.r a.1 a.2) (b : Fin K) :
    k b=0 ∨ k b=4 ∨ ∀ u : Fin 2,S.r (outerCircle τ b u)
      (sourceCircle τ b (matchedPort (τ b) (completionFlip p k hm b) u)) := by
  have hkind := hk b
  rcases hz : z b with a | a
  · exact Or.inl (by simpa only [hz,CompatibleLiteralMark] using hkind)
  · rcases a with a | rev
    · exact Or.inr (Or.inl (by simpa only [hz,CompatibleLiteralMark] using hkind))
    · apply Or.inr
      apply Or.inr
      rw [literal_matched_completionFlip_eq p k hm z hk hM b rev hz]
      intro u
      apply hS (outerCircle τ b u,sourceCircle τ b (matchedPort (τ b) rev u))
      apply Finset.mem_biUnion.mpr
      refine ⟨b,Finset.mem_univ _,?_⟩
      fin_cases u <;> simp [hz,circleMarks]

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `endpoint_refund` -/

section

/-! # Literal original marks already contain endpoint-refund anchors

A repeated literal packet stores the exact old source row of its root.
Actual singleton endpoint copies are repeated sectors, so source injectivity
identifies this stored row with the proved refund anchor. The remaining
refund metadata consists only of copy selection and one endpoint side.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootedRolePacket

/-- A common literal anchor rule, independent of the unknown pattern. -/
def literalEndpointAnchor {K : ℕ} (τ : Fin K → FramedShape)
    (z : ∀ b,LiteralMark (τ b)) (b : Fin K) : RowOccurrence τ :=
  match z b with
  | Sum.inl u => Sum.inl ⟨b,u⟩
  | Sum.inr _ => Sum.inr b

@[simp] theorem literalEndpointAnchor_copy {K : ℕ} (τ : Fin K → FramedShape)
    (z : ∀ b,LiteralMark (τ b)) (b : Fin K) :
    rowCopy τ (literalEndpointAnchor τ z b)=b := by
  cases hz : z b <;> simp [literalEndpointAnchor,hz,rowCopy]

theorem literalEndpointAnchor_injective {K : ℕ} (τ : Fin K → FramedShape)
    (z : ∀ b,LiteralMark (τ b)) : Function.Injective (literalEndpointAnchor τ z) := by
  intro b c h
  simpa only [literalEndpointAnchor_copy] using congrArg (rowCopy τ) h

def literalEndpointAnchorEmbedding {K : ℕ} (τ : Fin K → FramedShape)
    (z : ∀ b,LiteralMark (τ b)) : Fin K ↪ RowOccurrence τ :=
  ⟨literalEndpointAnchor τ z,literalEndpointAnchor_injective τ z⟩

theorem compatibleLiteralMark_zero_is_row (σ : FramedShape) (k : Fin 5)
    (z : LiteralMark σ) (hk : CompatibleLiteralMark σ k z) (hzero : k=0) :
    ∃ u : Fin σ.squares,z=Sum.inl u := by
  cases z with
  | inl u => exact ⟨u,rfl⟩
  | inr v =>
    cases v with
    | inl v => simp only [CompatibleLiteralMark,hzero,show (0 : Fin 5)≠4 by decide] at hk
    | inr rev =>
      change k≠0 ∧ k≠4 at hk
      exact False.elim (hk.1 hzero)

/-- The literal row equality is an actual realized mark, rather than a
freely chosen numerical root/source coincidence. -/
theorem literalEndpointAnchor_related_root_of_zero {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p) (b : Fin K) (hzero : k b=0) :
    p.square.r (literalEndpointAnchor τ z b) (Sum.inr b) := by
  obtain ⟨u,hu⟩ := compatibleLiteralMark_zero_is_row (τ b) (k b) (z b) (hk b) hzero
  have hmem : (Sum.inr b,Sum.inl ⟨b,u⟩)∈(literalMarks τ z).square := by
    apply Finset.mem_biUnion.mpr
    refine ⟨b,Finset.mem_univ _,?_⟩
    simp only [hu,rowMarks,Finset.mem_singleton]
  have hr := p.square.symm (hM.1 _ hmem)
  simpa only [literalEndpointAnchor,hu] using hr

/-- Every actual endpoint refund uses the old row already retained in its
ORIGINAL compatible literal packet. No extra target address is required. -/
theorem literalEndpointAnchor_eq_endpointSingletonAnchor
    {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p) (b : endpointSingletonCopies p) :
    literalEndpointAnchor τ z b.val=endpointSingletonAnchor p k W hK hshape hm b := by
  obtain ⟨C,hC⟩ := ((mem_endpointSingletonCopies p b.val).mp b.property).1
  have hzero := singletonCirclesAt_sector_zero p k W hK hshape hm b.val C hC
  obtain ⟨u,hu⟩ := compatibleLiteralMark_zero_is_row (τ b.val) (k b.val) (z b.val)
    (hk b.val) hzero
  have hrel : p.square.r (Sum.inl ⟨b.val,u⟩) (Sum.inr b.val) := by
    simpa only [literalEndpointAnchor,hu] using
      literalEndpointAnchor_related_root_of_zero p k z hk hM b.val hzero
  have he := endpointSingletonOldIndex_unique p k W hK hshape hm b u hrel
  change literalEndpointAnchor τ z b.val=
    Sum.inl ⟨b.val,endpointSingletonOldIndex p k W hK hshape hm b⟩
  simp only [literalEndpointAnchor,hu]
  rw [he]

theorem endpointSingletonAnchorAddress_from_literal
    {K t N : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p)
    (d : Fin t ≃ endpointSingletonCopies p) (address : RowOccurrence τ ↪ Fin N) (i : Fin t) :
    endpointSingletonAnchorAddress p k W hK hshape hm d address i=
      address (literalEndpointAnchor τ z (d i).val) := by
  change address (endpointSingletonAnchor p k W hK hshape hm (d i))=_
  exact congrArg address
    (literalEndpointAnchor_eq_endpointSingletonAnchor p k W hK hshape hm z hk hM (d i)).symm

abbrev EndpointRefundMetadata (K : ℕ) := Fin K → Option (Fin 2)

/-- None means no refund at this copy; some side stores its existing packet
endpoint position. There is no row-target field in this metadata. -/
noncomputable def endpointRefundMetadata {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    EndpointRefundMetadata K :=
  fun b => if hb : b∈endpointSingletonCopies p then
    some (endpointSingletonSide p k W hK hshape hm ⟨b,hb⟩) else none

theorem endpointRefundMetadata_selected {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : endpointSingletonCopies p) :
    endpointRefundMetadata p k W hK hshape hm b.val=
      some (endpointSingletonSide p k W hK hshape hm b) := by
  rw [endpointRefundMetadata,dite_eq_left b.property]

theorem endpointRefundMetadata_isSome_iff {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) (b : Fin K) :
    (endpointRefundMetadata p k W hK hshape hm b).isSome=true ↔ b∈endpointSingletonCopies p := by
  by_cases hb : b∈endpointSingletonCopies p <;> simp [endpointRefundMetadata,hb]

def EndpointRefundMetadata.selectedCopies {K : ℕ} (code : EndpointRefundMetadata K) :
    Finset (Fin K) := Finset.univ.filter (fun b => (code b).isSome=true)

def EndpointRefundMetadata.selectedCount {K : ℕ} (code : EndpointRefundMetadata K) : ℕ :=
  code.selectedCopies.card

theorem endpointRefundMetadata_selectedCopies {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    (endpointRefundMetadata p k W hK hshape hm).selectedCopies=endpointSingletonCopies p := by
  ext b
  simp only [EndpointRefundMetadata.selectedCopies,Finset.mem_filter,Finset.mem_univ,
    true_and,endpointRefundMetadata_isSome_iff]

theorem endpointRefundMetadata_selectedCount {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    (endpointRefundMetadata p k W hK hshape hm).selectedCount=(endpointSingletonCopies p).card := by
  rw [EndpointRefundMetadata.selectedCount,endpointRefundMetadata_selectedCopies]

theorem endpointRefundMetadata_card (K : ℕ) : Nat.card (EndpointRefundMetadata K)=3^K := by
  simp only [EndpointRefundMetadata,Nat.card_eq_fintype_card,Fintype.card_fun,
    Fintype.card_option,Fintype.card_fin]

end EllipsoidFitting.Graph.InitialRootedWick

end
