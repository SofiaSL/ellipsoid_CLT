import graph.offdiag.schur.h2
import graph.offdiag.schur.nonboundary_gram_anchor
import graph.offdiag.schur.projected_deficit_decomposition
import graph.offdiag.schur.cut_h2_circle_budget

/-!
# H1 row cut

This module collects the following parts, each in its own section:

- `h2_incidence_chart`: Literal source H₂ incidences embed in both physical charts
- `gram_boundary_charge`: Actual protected Gram charge and residual diagonal Euler excess
- `h1_row_cut`: Every genuine interior source H₁ incidence gives a row-cut circle
-/

/-! ## `h2_incidence_chart` -/

section

/-! # Literal source H₂ incidences embed in both physical charts

The index is the actual old source factor, with its literal Hermite index
two. Proper-source geometry makes both row and circle maps injective.
This chart is proof data computed from the original source, not an extra
witness/address field in a matching code.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I]

abbrev SourceH2Incidence (τ : I→ FramedShape):=
  Σb : I,{f : Fin (τ b).squares × Fin ((τ b).interior+2) // (τ b).edge f.1 f.2=2}

def sourceH2IncidenceRow (τ : I→ FramedShape) (l : I→ℕ) (a : SourceH2Incidence τ) : Row τ l:=
  .inl ⟨a.1,a.2.val.1⟩
def sourceH2IncidenceCircle (τ : I→ FramedShape) (l : I→ℕ) (a : SourceH2Incidence τ) : Circle τ l:=
  .inl ⟨a.1,a.2.val.2⟩
def sourceH2IncidenceFactor (τ : I→ FramedShape) (l : I→ℕ) (a : SourceH2Incidence τ) : Factor τ l:=
  .inl ⟨a.1,.inl (.inl a.2.val)⟩

omit [Fintype I] in
@[simp] theorem sourceH2IncidenceFactor_degree (τ : I→ FramedShape) (l : I→ℕ)
    (a : SourceH2Incidence τ) : sectorDegree τ l (fun _=>0) (sourceH2IncidenceFactor τ l a)=2:=
  a.2.property

def sourceH2IncidenceSlot (τ : I→ FramedShape) (l : I→ℕ)
    (a : SourceH2Incidence τ) (i : Fin 2) : GlobalSlots (sectorDegree τ l (fun _=>0)):=
  sourceRawSlot τ l (fun _=>0) a.1 a.2.val.1 ⟨a.2.val.2,Fin.cast a.2.property.symm i⟩

omit [Fintype I] in
@[simp] theorem sourceH2IncidenceSlot_row (τ : I→ FramedShape) (l : I→ℕ)
    (a : SourceH2Incidence τ) (i : Fin 2) :
    factorRow τ l (sourceH2IncidenceSlot τ l a i).1=sourceH2IncidenceRow τ l a:=rfl
omit [Fintype I] in
@[simp] theorem sourceH2IncidenceSlot_circle (τ : I→ FramedShape) (l : I→ℕ)
    (a : SourceH2Incidence τ) (i : Fin 2) :
    factorCircle τ l (sourceH2IncidenceSlot τ l a i).1=sourceH2IncidenceCircle τ l a:=rfl

 omit [Fintype I] in
 theorem sourceH2IncidenceRow_injective (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Function.Injective (sourceH2IncidenceRow τ l):=by
  rintro ⟨b,⟨⟨q,c⟩,hc⟩⟩ ⟨b',⟨⟨q',c'⟩,hc'⟩⟩ he
  change (Sum.inl (⟨b,q⟩ : VerticalRootPairGramWick.SourceRows τ) : Row τ l)=.inl ⟨b',q'⟩ at he
  have hb:=congrArg Sigma.fst (Sum.inl.inj he)
  change b=b' at hb
  subst b'
  have hq : q=q':=Fin.ext (congrArg (fun a : VerticalRootPairGramWick.SourceRows τ=>a.2.val) (Sum.inl.inj he))
  subst q'
  have hcc:=VerticalRootPairGramWick.source_two_h2_circles_row_eq_forces_circle_eq
    (hshape b) q c c' hc hc'
  subst c'
  rfl

 omit [Fintype I] in
 theorem sourceH2IncidenceCircle_injective (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Function.Injective (sourceH2IncidenceCircle τ l):=by
  rintro ⟨b,⟨⟨q,c⟩,hc⟩⟩ ⟨b',⟨⟨q',c'⟩,hc'⟩⟩ he
  change (Sum.inl (⟨b,c⟩ : SourceCircles τ) : Circle τ l)=.inl ⟨b',c'⟩ at he
  have hb:=congrArg Sigma.fst (Sum.inl.inj he)
  change b=b' at hb
  subst b'
  have hcc : c=c':=Fin.ext (congrArg (fun a : SourceCircles τ=>a.2.val) (Sum.inl.inj he))
  subst c'
  have hqq:=source_index_two_row_unique (hshape b) q q' c hc hc'
  subst q'
  rfl

 omit [Fintype I] in
 theorem isSourceH2Circle_iff_incidence (τ : I→ FramedShape) (l : I→ℕ) (c : Circle τ l) :
    IsSourceH2Circle τ l c ↔ ∃a : SourceH2Incidence τ,sourceH2IncidenceCircle τ l a=c:=by
  cases c with
  | inr c=>
    constructor
    · intro h
      exact False.elim h
    · rintro ⟨a,h⟩
      cases h
  | inl c=>
    rcases c with ⟨b,c⟩
    constructor
    · rintro ⟨q,hq⟩
      exact ⟨⟨b,⟨(q,c),hq⟩⟩,rfl⟩
    · rintro ⟨⟨b',⟨⟨q,c'⟩,hq⟩⟩,he⟩
      change (Sum.inl (⟨b',c'⟩ : SourceCircles τ) : Circle τ l)=.inl ⟨b,c⟩ at he
      have hb:=congrArg Sigma.fst (Sum.inl.inj he)
      change b'=b at hb
      subst b'
      have hc : c'=c:=Fin.ext (congrArg (fun a : SourceCircles τ=>a.2.val) (Sum.inl.inj he))
      subst c'
      exact ⟨q,hq⟩

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `gram_boundary_charge` -/

section

/-! # Actual protected Gram charge and residual diagonal Euler excess

The two literal source-boundary classes are the only excluded interface.
Free circle classes and all other protected Gram-covered classes consume
disjoint anchors in the SAME original matching. The remaining excess is
retained explicitly; no original-source q-gap is inferred from the charge.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
variable {I : Type*} [Fintype I]

noncomputable local instance schurBoundaryChargeQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def nonboundaryGramCoveredCircles (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : Finset (Quotient (circleSetoid τ l s P)):=
  (Finset.univ.image (globalGramCircleClass τ l s P)).filter
    (fun C=>∀(b : I)(u : Fin 2),boundaryCircleClass τ l s P b u≠C)

theorem mem_nonboundaryGramCoveredCircles (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (C : Quotient (circleSetoid τ l s P)) :
    C∈nonboundaryGramCoveredCircles τ l s P ↔
      (∃a : VerticalRootPairGramWick.GramCircles l,globalGramCircleClass τ l s P a=C) ∧
      (∀(b : I)(u : Fin 2),boundaryCircleClass τ l s P b u≠C):=by
  simp only [nonboundaryGramCoveredCircles,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]

noncomputable def nonboundaryGramNonDiscoveryAnchor (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s)
    (hports : ∀(b : I)(e : Fin (l b)),
      globalGramCircleClass τ l s P ⟨b,(e,0)⟩≠globalGramCircleClass τ l s P ⟨b,(e,1)⟩)
    (C : nonboundaryGramCoveredCircles τ l s P) :
    {a : VerticalRootPairGramWick.GramCircles l // (⟨a.1,a.2.1.rev⟩ : VerticalRootPairGramWick.GlobalGramEdge l)∉
      (generatedAnchoredWalkSystem τ l s P).discoveryEdges}:=
  let hc:=(mem_nonboundaryGramCoveredCircles τ l s P C.val).mp C.property
  ⟨Classical.choose (nonboundary_gram_circle_has_nonDiscovery_occurrence τ l s P hports C.val hc.1 hc.2),
    (Classical.choose_spec (nonboundary_gram_circle_has_nonDiscovery_occurrence τ l s P hports C.val hc.1 hc.2)).2⟩

theorem nonboundaryGramNonDiscoveryAnchor_class (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s)
    (hports : ∀(b : I)(e : Fin (l b)),
      globalGramCircleClass τ l s P ⟨b,(e,0)⟩≠globalGramCircleClass τ l s P ⟨b,(e,1)⟩)
    (C : nonboundaryGramCoveredCircles τ l s P) :
    globalGramCircleClass τ l s P (nonboundaryGramNonDiscoveryAnchor τ l s P hports C).val=C.val:=
  (Classical.choose_spec (nonboundary_gram_circle_has_nonDiscovery_occurrence τ l s P hports C.val
    ((mem_nonboundaryGramCoveredCircles τ l s P C.val).mp C.property).1
    ((mem_nonboundaryGramCoveredCircles τ l s P C.val).mp C.property).2)).1

theorem nonboundaryGramNonDiscoveryAnchor_injective (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s)
    (hports : ∀(b : I)(e : Fin (l b)),
      globalGramCircleClass τ l s P ⟨b,(e,0)⟩≠globalGramCircleClass τ l s P ⟨b,(e,1)⟩) :
    Function.Injective (nonboundaryGramNonDiscoveryAnchor τ l s P hports):=by
  intro C D h
  apply Subtype.ext
  have hh:=congrArg (fun a=>globalGramCircleClass τ l s P a.val) h
  simpa only [nonboundaryGramNonDiscoveryAnchor_class] using hh

theorem nonboundaryGramCoveredCircles_card_le (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s)
    (hports : ∀(b : I)(e : Fin (l b)),
      globalGramCircleClass τ l s P ⟨b,(e,0)⟩≠globalGramCircleClass τ l s P ⟨b,(e,1)⟩) :
    (nonboundaryGramCoveredCircles τ l s P).card≤
      2*((∑b : I,l b)-(generatedAnchoredWalkSystem τ l s P).discoveryEdges.card):=by
  have hc : Nat.card {e : VerticalRootPairGramWick.GlobalGramEdge l // e∉(generatedAnchoredWalkSystem τ l s P).discoveryEdges}=
      (∑b : I,l b)-(generatedAnchoredWalkSystem τ l s P).discoveryEdges.card:=by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl
      (fun e : VerticalRootPairGramWick.GlobalGramEdge l=>e∈(generatedAnchoredWalkSystem τ l s P).discoveryEdges)]
    simp only [VerticalRootPairGramWick.GlobalGramEdge,Fintype.card_sigma,Fintype.card_fin]
    congr 1
    exact @Fintype.card_coe _ _
      (@Subtype.fintype (VerticalRootPairGramWick.GlobalGramEdge l)
        (fun e=>e∈(generatedAnchoredWalkSystem τ l s P).discoveryEdges)
        (fun e=>Classical.propDecidable _) inferInstance)
  calc
    _=Nat.card (nonboundaryGramCoveredCircles τ l s P):=by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    _≤ Nat.card {a : VerticalRootPairGramWick.GramCircles l // (⟨a.1,a.2.1.rev⟩ : VerticalRootPairGramWick.GlobalGramEdge l)∉
        (generatedAnchoredWalkSystem τ l s P).discoveryEdges}:=
      Nat.card_le_card_of_injective _ (nonboundaryGramNonDiscoveryAnchor_injective τ l s P hports)
    _=Nat.card ({e : VerticalRootPairGramWick.GlobalGramEdge l // e∉(generatedAnchoredWalkSystem τ l s P).discoveryEdges}×Fin 2):=
      Nat.card_congr (nonDiscoveryGramCoordinateEquiv τ l s P)
    _=_:=by rw [Nat.card_prod,hc,Nat.card_fin];omega

noncomputable def protectedGramBoundaryClasses (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : Finset (Quotient (circleSetoid τ l s P)):=
  nonboundaryGramCoveredCircles τ l s P ∩ protectedGeneratedCircles τ l s P

theorem free_circle_mem_nonboundaryGramCovered (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (C : Quotient (circleSetoid τ l s P))
    (hC : C∉protectedGeneratedCircles τ l s P) : C∈nonboundaryGramCoveredCircles τ l s P:=by
  apply (mem_nonboundaryGramCoveredCircles τ l s P C).mpr
  constructor
  · exact unprotectedGeneratedCircle_gram τ l s P C hC
  · intro b u hu
    apply hC
    rw [←hu]
    exact sourceCircleClass_mem_protected τ l s P ⟨b,⟨u.val,by have hh:=u.isLt;omega⟩⟩

theorem protectedGramBoundaryClasses_le_freeEulerExcess (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s)
    (hports : ∀(b : I)(e : Fin (l b)),
      globalGramCircleClass τ l s P ⟨b,(e,0)⟩≠globalGramCircleClass τ l s P ⟨b,(e,1)⟩) :
    (protectedGramBoundaryClasses τ l s P).card≤ generatedFreeEulerExcess τ l s P:=by
  let F : Finset (Quotient (circleSetoid τ l s P)):=Finset.univ\protectedGeneratedCircles τ l s P
  have hF : F.card=generatedFreeCircleCount τ l s P:=by
    have h:=schur_protected_free_card_identity (protectedGeneratedCircles τ l s P)
    dsimp only [F]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    dsimp only [generatedFreeCircleCount]
    simp only [Nat.card_eq_fintype_card] at h ⊢
    omega
  have hd : Disjoint F (protectedGramBoundaryClasses τ l s P):=by
    apply Finset.disjoint_left.mpr
    intro C hCF hCB
    exact (Finset.mem_sdiff.mp hCF).2 (Finset.mem_inter.mp hCB).2
  have hsub : F∪protectedGramBoundaryClasses τ l s P⊆nonboundaryGramCoveredCircles τ l s P:=by
    intro C hC
    rcases Finset.mem_union.mp hC with h|h
    · exact free_circle_mem_nonboundaryGramCovered τ l s P C (Finset.mem_sdiff.mp h).2
    · exact (Finset.mem_inter.mp h).1
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd,hF] at hc
  have hb:=nonboundaryGramCoveredCircles_card_le τ l s P hports
  have ht:=generatedFreeDiscoveryEdges_card τ l s P
  have he:=generated_joint_free_euler τ l s P hports
  change (generatedAnchoredWalkSystem τ l s P).discoveryEdges.card=generatedFreeRowCount τ l s P at ht
  change 2*generatedFreeRowCount τ l s P+generatedFreeCircleCount τ l s P≤2*(∑b : I,l b) at he
  unfold generatedFreeEulerExcess
  omega

noncomputable def boundaryResidualEulerExcess (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : ℕ:=
  generatedFreeEulerExcess τ l s P-(protectedGramBoundaryClasses τ l s P).card

theorem generatedProjectedDeficit_sourceBoundary_residual (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s)
    (hports : ∀(b : I)(e : Fin (l b)),
      globalGramCircleClass τ l s P ⟨b,(e,0)⟩≠globalGramCircleClass τ l s P ⟨b,(e,1)⟩) :
    generatedProjectedDeficit τ l s P=generatedProtectedSourceDeficit τ l s P+
      ((protectedGramBoundaryClasses τ l s P).card : ℤ)+(boundaryResidualEulerExcess τ l s P : ℤ):=by
  rw [generatedProjectedDeficit_protected_free τ l s P hports]
  unfold boundaryResidualEulerExcess
  rw [Nat.cast_sub (protectedGramBoundaryClasses_le_freeEulerExcess τ l s P hports)]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `h1_row_cut` -/

section

/-! # Every genuine interior source H₁ incidence gives a row-cut circle

Inside one source, distinct old rows have distinct generated row classes.
The one original H₁ color at an interior circle is therefore the only slot
of that circle in its old row class. Boundary factors are excluded by the
literal interior index, rather than by any assumption on free sample labels.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I] {d m : ℕ}

 omit [Fintype I] in
 theorem source_interior_h1_circle_row_slot_count_one
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (b : I) (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (hc : 2≤ c.val) (h1 : (τ b).edge q c=1) :
    circleRowSlotCount τ l (fun _=>0) W.val
      (Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl ⟨b,q⟩)) (.inl ⟨b,c⟩)=1:=by
  classical
  let z:=sourceRawSlot τ l (fun _=>0) b q ⟨c,⟨0,by omega⟩⟩
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨z,rfl,rfl⟩,?_⟩
  intro w
  obtain ⟨u,hu⟩:=sourcePhysicalCircleSlot_covers τ l (fun _=>0) b c w.val w.property.1
  cases u with
  | inr u=>
    have he:=congrArg (fun a : Fin ((τ b).interior+2)=>a.val) u.property
    change u.val.val=c.val at he
    have hb:=u.val.isLt
    omega
  | inl u=>
    rcases u with ⟨q',j⟩
    have hr : Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl ⟨b,q'⟩)=
        Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl ⟨b,q⟩):=by
      have hw:=w.property.2
      rw [←hu] at hw
      exact hw
    have hq : q'=q:=sourceRowClass_injective τ l S C A D (fun b=>(0,X b)) W b hr
    subst q'
    have hj : j.val<1:=lt_of_lt_of_eq j.isLt h1
    have he : j=⟨0,by omega⟩:=Fin.ext (by omega)
    apply Subtype.ext
    exact hu.symm.trans (congrArg (fun t : Fin ((τ b).edge q c)=>
      sourcePhysicalCircleSlot τ l (fun _=>0) b c (.inl ⟨q,t⟩)) he)

 theorem source_interior_h1_circle_class_has_rowCut
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (b : I) (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (hc : 2≤ c.val) (h1 : (τ b).edge q c=1) :
    CircleClassHasRowCut τ l W.val
      (Quotient.mk (circleSetoid τ l (fun _=>0) W.val) (.inl ⟨b,c⟩)):=by
  refine ⟨Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl ⟨b,q⟩),.inl ⟨b,c⟩,?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,
    source_interior_h1_circle_row_slot_count_one τ l S C A D X W b q c hc h1⟩

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
