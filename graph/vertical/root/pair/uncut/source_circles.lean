import graph.matching.fiber_uncut_row_label
import graph.vertical.root.pair.paired_cover_root_coverage
import graph.vertical.root.pair.closed
import graph.vertical.root.pair.normal.h2_factor_alignment
import graph.vertical.root.pair.h2.cut_circle_charge

/-!
# Source circles

This module collects the following parts, each in its own section:

- `row_label`: An actual uncut pretrace circle class has a single generated row
- `source_circles`: Every occupied uncut protected source circle is an actual H₂ factor
-/

/-! ## `row_label` -/

section

/-! # An actual uncut pretrace circle class has a single generated row

The physical two-port bound and the SAME original Gaussian involution
instantiate the generic uncut-fiber propagation. Inactive physical circles
are allowed; no numerical label equality replaces a generated class.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer MatchingFiber FiniteIncidence
variable {B : Type} [Fintype B]

 omit [Fintype B] in
 theorem rawSlotMatching_imageSetoid (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (P : RawPairing τ k l) :
    imageSetoid (rawSlotMatching τ k l P)
      (fun z : GlobalSlots (productDegree τ k l) => factorCircle τ l z.1)=
        pretraceCircleSetoid τ k l P := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro c d h
    cases h with
    | edge z => exact pretraceCircleSetoid_mate τ k l P z
  · apply Setoid.eqvGen_le
    intro c d h
    cases h with
    | mate z => exact Relation.EqvGen.rel _ _ (EdgeStep.edge z)

 theorem uncutCircleClass_original_slot_row_eq
    (τ : B → FramedShape) (l : B → ℕ) (k : B → Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (K : Quotient (pretraceCircleSetoid τ k l P)) (hK : ¬HasCircleRowCut τ l k P K)
    (x y : GlobalSlots (productDegree τ k l))
    (hx : Quotient.mk (pretraceCircleSetoid τ k l P) (factorCircle τ l x.1)=K)
    (hy : Quotient.mk (pretraceCircleSetoid τ k l P) (factorCircle τ l y.1)=K) :
    Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l x.1)=
      Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l y.1) := by
  let f : GlobalSlots (productDegree τ k l) → PhysicalCircle τ l:=fun z => factorCircle τ l z.1
  let r : GlobalSlots (productDegree τ k l) → Quotient (generatedRowSetoid τ k l P):=
    fun z => Quotient.mk _ (factorRow τ l z.1)
  have hf (c : PhysicalCircle τ l) : Nat.card {z : GlobalSlots (productDegree τ k l) // f z=c}≤2:=
    physicalCircleSlotFiber_card_le_two τ k l hshape c
  have hr (z : GlobalSlots (productDegree τ k l)) : r ((rawSlotMatching τ k l P).val z)=r z:=
    Quotient.sound (generatedRowSetoid_mate τ k l P z)
  have hm:=MatchingFiber.image_class_row_label_eq (rawSlotMatching τ k l P) f r hf hr
  have hs : imageSetoid (rawSlotMatching τ k l P) f=pretraceCircleSetoid τ k l P:=
    rawSlotMatching_imageSetoid τ k l P
  rw [hs] at hm
  apply hm K _ x y hx hy
  intro c hc R
  exact not_hasCircleRowCut_count_ne_one τ l k P K hK c hc R

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `source_circles` -/

section

/-! # Every occupied uncut protected source circle is an actual H₂ factor

The original source embeddings distinguish every old row and the anchored
root within one copy. Uncut row-label propagation puts both physical ports
on the same generated row class, hence on the same physical protected row.
Original row-circle incidence injectivity then identifies their factors.
In particular every genuine protected H₁ port forces a true row cut.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B] {d m : ℕ}

 def protectedFactorRowIndex (σ : FramedShape) : ProtectedSourceFactor σ→ Fin (σ.squares+1) :=
  Sum.elim (fun x=>x.1.succ) (fun _=>0)

 omit [Fintype B] in
 theorem protectedSourceFactor_row (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (x : ProtectedSourceFactor (τ b)) :
    factorRow τ l (protectedSourceFactor τ l b x)=
      protectedSourcePhysicalRow τ l b (protectedFactorRowIndex (τ b) x) := by
  cases x with
  | inl x=>rfl
  | inr u=>fin_cases u <;> rfl

section Actual
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
  (hshape : ∀b,ProperHorizontalShape (τ b))
  (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
include hshape hanchor

 theorem uncut_protected_source_circle_isH2 (b : B) (c : Fin ((τ b).interior+4))
    (hactive : ¬sourceCircleGhost (τ b) (k b) c)
    (huncut : ¬HasCircleRowCut τ l k W.val (Quotient.mk (pretraceCircleSetoid τ k l W.val) (Sum.inl ⟨b,c⟩))) :
    IsH2PhysicalCircle τ l k (Sum.inl ⟨b,c⟩) := by
  obtain ⟨z,hz⟩:=sourceCircle_has_original_slot τ k l b (hshape b) c hactive
  let a0 : CircleSlotFiber τ k l (Sum.inl ⟨b,c⟩):=⟨z,hz⟩
  obtain ⟨a1,hne,hu⟩:=(Nat.card_eq_two_iff' a0).mp
    (sourceCircleSlots_card_two τ k l b (hshape b) c hactive)
  obtain ⟨x,hx⟩:=exists_protectedSourceFactor_of_circle τ l a0.val.1 b c a0.property
  obtain ⟨y,hy⟩:=exists_protectedSourceFactor_of_circle τ l a1.val.1 b c a1.property
  have hrx : factorRow τ l a0.val.1=protectedSourcePhysicalRow τ l b (protectedFactorRowIndex (τ b) x):=by
    rw [←hx]
    exact protectedSourceFactor_row τ l b x
  have hry : factorRow τ l a1.val.1=protectedSourcePhysicalRow τ l b (protectedFactorRowIndex (τ b) y):=by
    rw [←hy]
    exact protectedSourceFactor_row τ l b y
  have hrows:=uncutCircleClass_original_slot_row_eq τ l k hshape W.val _ huncut a0.val a1.val
    (congrArg (Quotient.mk (pretraceCircleSetoid τ k l W.val)) a0.property)
    (congrArg (Quotient.mk (pretraceCircleSetoid τ k l W.val)) a1.property)
  rw [hrx,hry] at hrows
  have hidx:=generatedSourceRowClass_injective τ k l S C A D i j W hanchor b hrows
  have hr : factorRow τ l a0.val.1=factorRow τ l a1.val.1:=
    hrx.trans ((congrArg (protectedSourcePhysicalRow τ l b) hidx).trans hry.symm)
  have hf : a0.val.1=a1.val.1:=factorRowCircle_injective τ l (Prod.ext hr (a0.property.trans a1.property.symm))
  have hslot : a0.val≠a1.val:=by intro h;exact hne (Subtype.ext h.symm)
  have hlo:=two_distinct_original_slots_degree_ge_two τ k l a0.val a1.val hslot hf
  have hhi:=originalFactorDegree_le_two τ k l hshape a0.val.1
  exact ⟨a0.val.1,by omega,a0.property⟩

 theorem protectedSourceH1_hasCircleRowCut (f : ProductFactor τ l)
    (h1 : productDegree τ k l f=1) (b : B) (c : Fin ((τ b).interior+4))
    (hc : factorCircle τ l f=Sum.inl ⟨b,c⟩) :
    HasCircleRowCut τ l k W.val (Quotient.mk (pretraceCircleSetoid τ k l W.val) (Sum.inl ⟨b,c⟩)) := by
  by_contra hn
  let z : GlobalSlots (productDegree τ k l):=⟨f,⟨0,by omega⟩⟩
  have ha : ¬sourceCircleGhost (τ b) (k b) c:=by
    intro h
    exact sourceCircleGhost_has_no_original_slot τ k l b c h z hc
  obtain ⟨g,hg,hgc⟩:=uncut_protected_source_circle_isH2 τ k l S C A D i j W hshape hanchor b c ha hn
  have he : f=g:=degree_two_factor_circle_port_factor τ l k hshape g hg z (hc.trans hgc.symm)
  rw [he,hg] at h1
  omega
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
