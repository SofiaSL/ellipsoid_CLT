import graph.offdiag.schur.source.label_equiv
import graph.anchored_walk_discovery_forest
import graph.offdiag.gram.coordinate.ports
import graph.vertical.root.pair.free.interval_chronology

/-! # The genuine discovery forest of the diagonal Schur source walks

Original source rows and the actual H₂ output A0 are protected. Reversing
literal walk indices makes A0 the last anchor of the generic discovery
system. No free sample injectivity, source identification, or raw decoder
is required. Source and output-root coordinate classes are protected too.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*} [Fintype I]

noncomputable local instance schurForestQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

def protectedRowClass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : VerticalRootPairGramWick.SourceRows τ⊕I→ Quotient (rowSetoid τ l s P):=
  Sum.elim (fun q=>Quotient.mk _ (.inl q)) (fun b=>Quotient.mk _ (.inr ⟨b,0⟩))

noncomputable def protectedGeneratedRows (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : Finset (Quotient (rowSetoid τ l s P)):=
  Finset.univ.image (protectedRowClass τ l s P)

theorem sourceRowClass_mem_protected (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (q : VerticalRootPairGramWick.SourceRows τ) :
    Quotient.mk (rowSetoid τ l s P) (.inl q)∈protectedGeneratedRows τ l s P:=
  Finset.mem_image.mpr ⟨.inl q,Finset.mem_univ _,rfl⟩

theorem outputRowClass_mem_protected (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b : I) :
    Quotient.mk (rowSetoid τ l s P) (.inr ⟨b,0⟩)∈protectedGeneratedRows τ l s P:=
  Finset.mem_image.mpr ⟨.inr b,Finset.mem_univ _,rfl⟩

theorem protectedGeneratedRows_card_le (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) :
    (protectedGeneratedRows τ l s P).card≤(∑b : I,(τ b).squares)+Fintype.card I:=by
  apply (Finset.card_image_le).trans_eq
  simp only [Finset.card_univ,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,VerticalRootPairGramWick.SourceRows]

theorem unprotectedGeneratedRow_walk (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (R : Quotient (rowSetoid τ l s P))
    (hR : R∉protectedGeneratedRows τ l s P) :
    ∃(b : I)(q : Fin (l b+1)),Quotient.mk (rowSetoid τ l s P) (.inr ⟨b,q⟩)=R:=by
  obtain ⟨a,rfl⟩:=Quotient.exists_rep R
  cases a with
  | inl a=>exact False.elim (hR (sourceRowClass_mem_protected τ l s P a))
  | inr a=>exact ⟨a.1,a.2,rfl⟩

noncomputable def generatedAnchoredWalkSystem (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (P : RawPairing τ l s) :
    AnchoredWalkSystem I (Quotient (rowSetoid τ l s P)) where
  length:=l
  row:=fun b q=>Quotient.mk _ (.inr ⟨b,q.rev⟩)
  roots:={R | R∈protectedGeneratedRows τ l s P}
  anchor:=by
    intro b
    rw [Fin.rev_last]
    exact outputRowClass_mem_protected τ l s P b
  cover:=by
    intro R hR
    obtain ⟨b,q,hq⟩:=unprotectedGeneratedRow_walk τ l s P R hR
    exact ⟨b,q.rev,by simpa only [Fin.rev_rev] using hq⟩

abbrev GlobalGramFactor (l : I→ℕ):=Σb : I,GramTraceFactor (l b)

def globalGramFactorOriginal (τ : I→ FramedShape) (l : I→ℕ) (a : GlobalGramFactor l) : Factor τ l:=
  .inl ⟨a.1,.inr a.2⟩

/-- Forest indices are reversed; the original edge and factor remain literal. -/
def globalGramFactorEdge (l : I→ℕ) (a : GlobalGramFactor l) : VerticalRootPairGramWick.GlobalGramEdge l:=⟨a.1,a.2.1.rev⟩

def globalGramFactorSlot (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (a : GlobalGramFactor l) : GlobalSlots (sectorDegree τ l s):=
  ⟨globalGramFactorOriginal τ l a,⟨0,by change 0<1;omega⟩⟩

def globalGramFlipFactor (l : I→ℕ) (a : GlobalGramFactor l) : GlobalGramFactor l:=
  ⟨a.1,gramCoordinateFlipFactor a.2⟩

omit [Fintype I] in
theorem globalGramFlipFactor_edge (l : I→ℕ) (a : GlobalGramFactor l) :
    globalGramFactorEdge l (globalGramFlipFactor l a)=globalGramFactorEdge l a:=rfl

omit [Fintype I] in
theorem globalGramFlipFactor_circle (τ : I→ FramedShape) (l : I→ℕ) (a : GlobalGramFactor l) :
    factorCircle τ l (globalGramFactorOriginal τ l (globalGramFlipFactor l a))=
      factorCircle τ l (globalGramFactorOriginal τ l a):=by
  rcases a with ⟨b,e,u⟩
  fin_cases u <;> simp [globalGramFlipFactor,globalGramFactorOriginal,gramCoordinateFlipFactor,factorCircle]

theorem globalGramFactor_row_target (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a : GlobalGramFactor l) (ha : ¬a.2.2.val<2) :
    Quotient.mk (rowSetoid τ l s P) (factorRow τ l (globalGramFactorOriginal τ l a))=
      (generatedAnchoredWalkSystem τ l s P).target (globalGramFactorEdge l a):=by
  rcases a with ⟨b,e,u⟩
  change Quotient.mk (rowSetoid τ l s P) (.inr ⟨b,if u.val<2 then e.castSucc else e.succ⟩)=
    Quotient.mk (rowSetoid τ l s P) (.inr ⟨b,(e.rev.castSucc).rev⟩)
  rw [ite_eq_right ha,Fin.rev_castSucc,Fin.rev_rev]

theorem globalGramFactor_row_source (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a : GlobalGramFactor l) (ha : a.2.2.val<2) :
    Quotient.mk (rowSetoid τ l s P) (factorRow τ l (globalGramFactorOriginal τ l a))=
      (generatedAnchoredWalkSystem τ l s P).source (globalGramFactorEdge l a):=by
  rcases a with ⟨b,e,u⟩
  change Quotient.mk (rowSetoid τ l s P) (.inr ⟨b,if u.val<2 then e.castSucc else e.succ⟩)=
    Quotient.mk (rowSetoid τ l s P) (.inr ⟨b,(e.rev.succ).rev⟩)
  rw [ite_eq_left ha,Fin.rev_succ,Fin.rev_rev]

theorem globalGramFlipFactor_row_of_source (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a : GlobalGramFactor l) (ha : a.2.2.val<2) :
    Quotient.mk (rowSetoid τ l s P)
      (factorRow τ l (globalGramFactorOriginal τ l (globalGramFlipFactor l a)))=
      (generatedAnchoredWalkSystem τ l s P).target (globalGramFactorEdge l a):=by
  have ht : ¬(globalGramFlipFactor l a).2.2.val<2:=by
    rcases a with ⟨b,e,u⟩
    fin_cases u
    · change ¬(2 : ℕ)<2
      omega
    · change ¬(3 : ℕ)<2
      omega
    · norm_num at ha
    · norm_num at ha
  have h:=globalGramFactor_row_target τ l s P (globalGramFlipFactor l a) ht
  simpa only [globalGramFlipFactor_edge] using h

def protectedCircleClass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : SourceCircles τ⊕I→ Quotient (circleSetoid τ l s P):=
  Sum.elim (fun c=>Quotient.mk _ (.inl c)) (fun b=>Quotient.mk _ (.inr (.inr b)))

noncomputable def protectedGeneratedCircles (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : Finset (Quotient (circleSetoid τ l s P)):=
  Finset.univ.image (protectedCircleClass τ l s P)

theorem sourceCircleClass_mem_protected (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (c : SourceCircles τ) :
    Quotient.mk (circleSetoid τ l s P) (.inl c)∈protectedGeneratedCircles τ l s P:=
  Finset.mem_image.mpr ⟨.inl c,Finset.mem_univ _,rfl⟩

theorem rootCircleClass_mem_protected (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b : I) :
    Quotient.mk (circleSetoid τ l s P) (.inr (.inr b))∈protectedGeneratedCircles τ l s P:=
  Finset.mem_image.mpr ⟨.inr b,Finset.mem_univ _,rfl⟩

theorem unprotectedGeneratedCircle_gram (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (C : Quotient (circleSetoid τ l s P))
    (hC : C∉protectedGeneratedCircles τ l s P) :
    ∃a : VerticalRootPairGramWick.GramCircles l,Quotient.mk (circleSetoid τ l s P) (.inr (.inl a))=C:=by
  obtain ⟨a,rfl⟩:=Quotient.exists_rep C
  cases a with
  | inl a=>exact False.elim (hC (sourceCircleClass_mem_protected τ l s P a))
  | inr a=>
    cases a with
    | inl a=>exact ⟨a,rfl⟩
    | inr b=>exact False.elim (hC (rootCircleClass_mem_protected τ l s P b))

/-- A factor in a free coordinate class is literally a Gram H₁ factor;
original source and output H₂ colors are genuinely excluded by protection. -/
theorem exists_globalGramFactor_of_free_circle (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (C : Quotient (circleSetoid τ l s P))
    (hC : C∉protectedGeneratedCircles τ l s P) (f : Factor τ l)
    (hf : Quotient.mk (circleSetoid τ l s P) (factorCircle τ l f)=C) :
    ∃a : GlobalGramFactor l,globalGramFactorOriginal τ l a=f:=by
  cases f with
  | inr b=>exact False.elim (hC (by rw [←hf];exact rootCircleClass_mem_protected τ l s P b))
  | inl f=>
    rcases f with ⟨b,f⟩
    cases f with
    | inr a=>exact ⟨⟨b,a⟩,rfl⟩
    | inl f=>
      cases f with
      | inl f=>exact False.elim (hC (by rw [←hf];exact sourceCircleClass_mem_protected τ l s P ⟨b,f.2⟩))
      | inr u=>exact False.elim (hC (by rw [←hf];exact sourceCircleClass_mem_protected τ l s P ⟨b,⟨u.val,by have hu:=u.isLt;omega⟩⟩))

theorem generatedFreeDiscoveryEdges_card (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) :
    (generatedAnchoredWalkSystem τ l s P).discoveryEdges.card=
      Nat.card {R : Quotient (rowSetoid τ l s P) // R∉protectedGeneratedRows τ l s P}:=
  (generatedAnchoredWalkSystem τ l s P).discoveryEdges_card

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
