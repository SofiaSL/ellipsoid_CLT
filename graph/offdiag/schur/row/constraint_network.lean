import graph.offdiag.schur.normal.incidence_equiv
import graph.offdiag.schur.tracefree_sector_sum
import graph.offdiag.schur.root.circle
import graph.offdiag.schur.source.h1_row_cut
import graph.offdiag.schur.component.label_symmetry

/-!
# Constraint network

This module collects the following parts, each in its own section:

- `endpoint_chart`: Actual four-slot Schur row charts with two literal endpoint pairs
- `constraint_network`: The actual constraint-color network on physical Schur rows
-/

/-! ## `endpoint_chart` -/

section

/-! # Actual four-slot Schur row charts with two literal endpoint pairs

The output chart has one genuine H₂ endpoint and its two original H₁
neighbors. Later walk rows use the previous and next edge endpoints.
Old source rows use one fixed enumeration of their actual four slots.
All charts cover the original slots, without a row-label normality premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*}

theorem rowEndpointSlot_ext {F : Type*} {r : F→ℕ} (z w : GlobalSlots r)
    (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w:=by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  change f=g at hf
  subst g
  have hu : u=v:=Fin.ext hv
  subst v
  rfl

private def outputNeighborCode (τ : I→ FramedShape) (l : I→ℕ) : Factor τ l→ℕ
  | .inl ⟨_,.inl (.inr u)⟩=>u.val
  | .inl ⟨_,.inr f⟩=>f.2.val
  | _=>0

private theorem outputNeighborCode_apply (τ : I→ FramedShape) (l : I→ℕ)
    (b : I) (u : Fin 2) : outputNeighborCode τ l (outputNeighborFactor τ l b u)=u.val:=by
  unfold outputNeighborFactor
  split_ifs <;> rfl

 theorem outputNeighborFactor_injective (τ : I→ FramedShape) (l : I→ℕ) (b : I) :
    Function.Injective (outputNeighborFactor τ l b):=by
  intro u v h
  have hv:=congrArg (outputNeighborCode τ l) h
  simp only [outputNeighborCode_apply] at hv
  exact Fin.ext hv

 theorem outputNeighborFactor_ne_root (τ : I→ FramedShape) (l : I→ℕ)
    (b : I) (u : Fin 2) : outputNeighborFactor τ l b u≠.inr b:=by
  unfold outputNeighborFactor
  split_ifs <;> intro h <;> cases h

 theorem outputNeighborFactor_row (τ : I→ FramedShape) (l : I→ℕ)
    (b : I) (u : Fin 2) : factorRow τ l (outputNeighborFactor τ l b u)=.inr ⟨b,0⟩:=by
  unfold outputNeighborFactor
  split_ifs with h
  · apply congrArg (fun q : Fin (l b+1)=>(Sum.inr (⟨b,q⟩ : VerticalRootPairGramWick.WalkRows l) : Row τ l))
    exact Fin.ext h
  · simp only [factorRow,u.isLt,ite_true]
    rfl

 def outputRowEndpointSlot (τ : I→ FramedShape) (l : I→ℕ)
    (b : I) (e j : Fin 2) : GlobalSlots (sectorDegree τ l (fun _=>0)):=
  if e=0 then ⟨.inr b,j⟩ else
    ⟨outputNeighborFactor τ l b j,⟨0,by rw [outputNeighborFactor_degree];omega⟩⟩

 theorem outputRowEndpointSlot_row (τ : I→ FramedShape) (l : I→ℕ)
    (b : I) (e j : Fin 2) :
    factorRow τ l (outputRowEndpointSlot τ l b e j).1=.inr ⟨b,0⟩:=by
  unfold outputRowEndpointSlot
  split_ifs
  · rfl
  · exact outputNeighborFactor_row τ l b j

 theorem outputRowEndpointSlot_injective (τ : I→ FramedShape) (l : I→ℕ) (b : I) :
    Function.Injective (fun u : Fin 2×Fin 2=>outputRowEndpointSlot τ l b u.1 u.2):=by
  rintro ⟨e,j⟩ ⟨f,k⟩ h
  by_cases he : e=0 <;> by_cases hf : f=0
  · subst e;subst f
    refine Prod.ext rfl ?_
    exact Fin.ext (congrArg (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>z.2.val) h)
  · exfalso
    have hh:=congrArg Sigma.fst h
    simp only [outputRowEndpointSlot,he,hf,ite_true,ite_false] at hh
    exact outputNeighborFactor_ne_root τ l b k hh.symm
  · exfalso
    have hh:=congrArg Sigma.fst h
    simp only [outputRowEndpointSlot,he,hf,ite_true,ite_false] at hh
    exact outputNeighborFactor_ne_root τ l b j hh
  · have hef : e=f:=by have hi:=e.isLt;have hj:=f.isLt;apply Fin.ext;omega
    have hh:=congrArg Sigma.fst h
    simp only [outputRowEndpointSlot,he,hf,ite_false] at hh
    exact Prod.ext hef (outputNeighborFactor_injective τ l b hh)

 theorem outputRowEndpointSlot_covers (τ : I→ FramedShape) (l : I→ℕ) (b : I)
    (z : RowSlots τ l (fun _=>0) (.inr ⟨b,0⟩)) :
    ∃u : Fin 2×Fin 2,outputRowEndpointSlot τ l b u.1 u.2=z.val:=by
  by_cases hf : z.val.1=.inr b
  · have hd : sectorDegree τ l (fun _=>0) z.val.1=2:=by rw [hf];rfl
    have hz : z.val.2.val<2:=lt_of_lt_of_eq z.val.2.isLt hd
    refine ⟨(0,⟨z.val.2.val,hz⟩),?_⟩
    apply rowEndpointSlot_ext
    · simpa only [outputRowEndpointSlot,ite_true] using hf.symm
    · rfl
  · obtain ⟨u,hu⟩:=outputNeighborFactor_covers τ l b z.val.1 z.property hf
    refine ⟨(1,u),?_⟩
    apply rowEndpointSlot_ext
    · simpa only [outputRowEndpointSlot,show (1 : Fin 2)≠0 by decide,ite_false] using hu
    · have hd : sectorDegree τ l (fun _=>0) z.val.1=1:=by rw [←hu,outputNeighborFactor_degree]
      have hz : z.val.2.val<1:=lt_of_lt_of_eq z.val.2.isLt hd
      change 0=z.val.2.val
      omega

noncomputable def outputRowEndpointSlotsEquiv (τ : I→ FramedShape) (l : I→ℕ) (b : I) :
    (Fin 2×Fin 2)≃RowSlots τ l (fun _=>0) (.inr ⟨b,0⟩):=
  Equiv.ofBijective (fun u=>⟨outputRowEndpointSlot τ l b u.1 u.2,
    outputRowEndpointSlot_row τ l b u.1 u.2⟩) (by
    constructor
    · intro u v h
      exact outputRowEndpointSlot_injective τ l b (congrArg Subtype.val h)
    · intro z
      obtain ⟨u,hu⟩:=outputRowEndpointSlot_covers τ l b z
      exact ⟨u,Subtype.ext hu⟩)

noncomputable def sourceEndpointEnumeration (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) (q : Fin (τ b).squares) :
    (Fin 2×Fin 2)≃RowSlots τ l (fun _=>0) (.inl ⟨b,q⟩):=
  (Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin,VerticalRootPairGramWick.SourceRowSlots,Fintype.card_sigma]
    exact (degreeFourRows_of_horizontalShape (hshape b) q q.isLt).symm) :
      (Fin 2×Fin 2)≃VerticalRootPairGramWick.SourceRowSlots (τ b) q).trans
    (sourceRowSlotsEquiv τ l (fun _=>0) b q)

noncomputable def rowEndpointSlotsEquiv (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : Row τ l) :
    (Fin 2×Fin 2)≃RowSlots τ l (fun _=>0) r:=
  match r with
  | .inl ⟨b,q⟩=>sourceEndpointEnumeration τ l hshape b q
  | .inr ⟨b,q⟩=>Fin.cases (outputRowEndpointSlotsEquiv τ l b)
      (fun i=>finProdFinEquiv.trans (freeRowSlotsEquiv τ l (fun _=>0) b i)) q

noncomputable def rowEndpointSlot (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : Row τ l) (e j : Fin 2) :
    GlobalSlots (sectorDegree τ l (fun _=>0)):=
  (rowEndpointSlotsEquiv τ l hshape r (e,j)).val

@[simp] theorem rowEndpointSlot_row (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : Row τ l) (e j : Fin 2) :
    factorRow τ l (rowEndpointSlot τ l hshape r e j).1=r:=
  (rowEndpointSlotsEquiv τ l hshape r (e,j)).property

 theorem rowEndpointSlot_injective (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : Row τ l) :
    Function.Injective (fun u : Fin 2×Fin 2=>rowEndpointSlot τ l hshape r u.1 u.2):=by
  intro u v h
  exact (rowEndpointSlotsEquiv τ l hshape r).injective (Subtype.ext h)

 theorem rowEndpointSlot_covers (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    ∃u : Fin 2×Fin 2,rowEndpointSlot τ l hshape (factorRow τ l z.1) u.1 u.2=z:=by
  let t : RowSlots τ l (fun _=>0) (factorRow τ l z.1):=⟨z,rfl⟩
  exact ⟨(rowEndpointSlotsEquiv τ l hshape _).symm t,
    congrArg Subtype.val ((rowEndpointSlotsEquiv τ l hshape _).apply_symm_apply t)⟩

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `constraint_network` -/

section

/-! # The actual constraint-color network on physical Schur rows

Every original row has two endpoint addresses, each with two original
ports. Their computed colors are genuine coordinate-constraint classes.
The two ports at each endpoint have one color. Source rows are loops;
the walk rows join their incoming and outgoing constraint classes.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I]

omit [Fintype I] in
abbrev ConstraintColor (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)):=
  Quotient (coordinateConstraintSetoid τ l (fun _=>0) P)

 def slotConstraintColor (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    ConstraintColor τ l P:=
  coordinateConstraintClass τ l (fun _=>0) P
    (Quotient.mk (circleSetoid τ l (fun _=>0) P) (factorCircle τ l z.1))

 omit [Fintype I] in
 theorem slotConstraintColor_mate (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    slotConstraintColor τ l P (P.val z)=slotConstraintColor τ l P z:=
  congrArg (coordinateConstraintClass τ l (fun _=>0) P)
    (Quotient.sound (circleSetoid_mate τ l (fun _=>0) P z))

 omit [Fintype I] in
 theorem outputRowEndpointSlot_color (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (b : I) (e j : Fin 2) :
    slotConstraintColor τ l P (outputRowEndpointSlot τ l b e j)=
      slotConstraintColor τ l P (outputRowEndpointSlot τ l b e 0):=by
  fin_cases e
  · rfl
  · by_cases h : l b=0
    · change coordinateConstraintClass τ l (fun _=>0) P
        (Quotient.mk _ (factorCircle τ l (outputNeighborFactor τ l b j)))=
        coordinateConstraintClass τ l (fun _=>0) P
        (Quotient.mk _ (factorCircle τ l (outputNeighborFactor τ l b 0)))
      simpa [outputNeighborFactor,h,factorCircle] using
        coordinateConstraintClass_source τ l (fun _=>0) P b
          ⟨j.val,by have hj:=j.isLt;omega⟩ 0
    · fin_cases j
      · rfl
      · change coordinateConstraintClass τ l (fun _=>0) P
          (Quotient.mk _ (factorCircle τ l (outputNeighborFactor τ l b 1)))=
          coordinateConstraintClass τ l (fun _=>0) P
          (Quotient.mk _ (factorCircle τ l (outputNeighborFactor τ l b 0)))
        simpa [outputNeighborFactor,h,factorCircle] using
          (coordinateConstraintClass_gram τ l (fun _=>0) P b ⟨0,Nat.pos_of_ne_zero h⟩).symm

 omit [Fintype I] in
 theorem freeRowEndpointSlot_color (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (b : I) (q : Fin (l b)) (e j : Fin 2) :
    slotConstraintColor τ l P (freeRowSlot τ l (fun _=>0) b q (finProdFinEquiv (e,j)))=
      slotConstraintColor τ l P (freeRowSlot τ l (fun _=>0) b q (finProdFinEquiv (e,(0 : Fin 2)))):=by
  fin_cases e <;> fin_cases j
  · rfl
  · simpa [slotConstraintColor,freeRowSlot,freeRowFactor,finProdFinEquiv,factorCircle] using
      (coordinateConstraintClass_gram τ l (fun _=>0) P b q).symm
  · rfl
  · by_cases h : q.val+1=l b
    · simpa [slotConstraintColor,freeRowSlot,freeRowFactor,finProdFinEquiv,h,factorCircle] using
        coordinateConstraintClass_source τ l (fun _=>0) P b 1 0
    · simpa [slotConstraintColor,freeRowSlot,freeRowFactor,finProdFinEquiv,h,factorCircle] using
        (coordinateConstraintClass_gram τ l (fun _=>0) P b
          ⟨q.val+1,by have hq:=q.isLt;omega⟩).symm

noncomputable def rowEndpointColor (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (r : Row τ l) (e : Fin 2) : ConstraintColor τ l P:=
  slotConstraintColor τ l P (rowEndpointSlot τ l hshape r e 0)

 omit [Fintype I] in
 theorem source_row_slot_color (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (b : I) (q : Fin (τ b).squares)
    (z : RowSlots τ l (fun _=>0) (.inl ⟨b,q⟩)) :
    slotConstraintColor τ l P z.val=
      coordinateConstraintClass τ l (fun _=>0) P (Quotient.mk _ (.inl ⟨b,0⟩)):=by
  obtain ⟨u,hu⟩:=sourceRawSlot_covers τ l (fun _=>0) b q z
  change sourceRawSlot τ l (fun _=>0) b q u=z.val at hu
  rw [←hu]
  exact coordinateConstraintClass_source τ l (fun _=>0) P b u.1 0

 omit [Fintype I] in
 theorem rowEndpointSlot_color (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (r : Row τ l) (e j : Fin 2) :
    slotConstraintColor τ l P (rowEndpointSlot τ l hshape r e j)=rowEndpointColor τ l hshape P r e:=by
  cases r with
  | inl r=>
    rcases r with ⟨b,q⟩
    exact (source_row_slot_color τ l P b q (rowEndpointSlotsEquiv τ l hshape _ (e,j))).trans
      (source_row_slot_color τ l P b q (rowEndpointSlotsEquiv τ l hshape _ (e,0))).symm
  | inr r=>
    rcases r with ⟨b,q⟩
    induction q using Fin.cases with
    | zero=>exact outputRowEndpointSlot_color τ l P b e j
    | succ q=>exact freeRowEndpointSlot_color τ l P b q e j

 omit [Fintype I] in
 theorem rowEndpointColor_source (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (b : I) (q : Fin (τ b).squares) (e : Fin 2) :
    rowEndpointColor τ l hshape P (.inl ⟨b,q⟩) e=
      coordinateConstraintClass τ l (fun _=>0) P (Quotient.mk _ (.inl ⟨b,0⟩)):=
  source_row_slot_color τ l P b q (rowEndpointSlotsEquiv τ l hshape _ (e,0))

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
