import graph.offdiag.schur.source.physical
import graph.offdiag.schur.free.row_slots

/-!
# Incidence equiv

This module collects the following parts, each in its own section:

- `source_transport`: Actual interior source-circle crossing and normal-fiber transport
- `row_slots`: Actual full four-slot equivalence on normal Schur-source rows
- `incidence_equiv`: Exact original incidence fibers in a normal diagonal-source run
-/

/-! ## `source_transport` -/

section

/-! # Actual interior source-circle crossing and normal-fiber transport

Only the two original boundary circles can meet the newly added boundary
factors. Interior source-circle exclusion uses the ORIGINAL source-row
embedding and Wick factor colors. Normality remains its precise actual
numerical two-fiber condition, not a supplied run decoder.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*} {d m : ℕ}

structure TwoRowFiber (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (A : ∀b,Fin (l b+1)→ Fin m)
    (a b : Row τ l) : Prop where
  sameLabel : rowLabel τ l S A a=rowLabel τ l S A b
  distinct : a≠b
  cover : ∀ r : Row τ l, rowLabel τ l S A r = rowLabel τ l S A a → r = a ∨ r = b

structure TwoCircleFiber (τ : I→ FramedShape) (l : I→ℕ)
    (C : ∀b,Fin ((τ b).interior+2)↪Fin d) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d) (a b : Circle τ l) : Prop where
  sameLabel : circleLabel τ l C D x a=circleLabel τ l C D x b
  distinct : a≠b
  cover : ∀ c : Circle τ l, circleLabel τ l C D x c = circleLabel τ l C D x a → c = a ∨ c = b

/-- Interior original source circles cannot use the added boundary factors.
No old-source/nonfree-walk sample distinctness is presumed. -/
theorem source_slot_mate_interior_circle_ne (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (b : I) (q : Fin (τ b).squares) (u : VerticalRootPairGramWick.SourceRowSlots (τ b) q) (hu : 2≤ u.1.val) :
    factorCircle τ l (W.val.val (sourceSlot τ l x b q u)).1≠.inl ⟨b,u.1⟩ := by
  intro hr
  have hc:=W.property (sourceSlot τ l x b q u)
  have hcolor:=W.val.property.2 (sourceSlot τ l x b q u)
  rcases hm : W.val.val (sourceSlot τ l x b q u) with ⟨f,z⟩
  rw [hm] at hr hc hcolor
  cases f with
  | inr b'=>cases hr
  | inl f=>
    rcases f with ⟨b',f⟩
    cases f with
    | inr g=>cases hr
    | inl f=>
      cases f with
      | inr v=>
        change (Sum.inl (⟨b',⟨v.val,by have h:=v.isLt;omega⟩⟩ : SourceCircles τ) : Circle τ l)=
          .inl ⟨b,u.1⟩ at hr
        have hv:=congrArg (fun c : SourceCircles τ=>c.2.val) (Sum.inl.inj hr)
        change v.val=u.1.val at hv
        have h:=v.isLt
        omega
      | inl f=>
        rcases f with ⟨q',c'⟩
        change (Sum.inl (⟨b',c'⟩ : SourceCircles τ) : Circle τ l)=.inl ⟨b,u.1⟩ at hr
        have hcir : (⟨b',c'⟩ : SourceCircles τ)=⟨b,u.1⟩:=Sum.inl.inj hr
        have hb:=congrArg Sigma.fst hcir
        change b'=b at hb
        subst b'
        have hcc : c'=u.1:=Fin.ext (congrArg (fun c : SourceCircles τ=>c.2.val) hcir)
        subst c'
        have hsample:=congrArg Prod.fst hc
        change S b q'=S b q at hsample
        have hq:=(S b).injective hsample
        subst q'
        exact hcolor rfl

/-- The genuine mate, not a chosen target address, determines the other
row in an actual two-row numerical fiber. -/
theorem source_row_mate_of_twoFiber (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (b : I) (q : Fin (τ b).squares) (r : Row τ l)
    (h : TwoRowFiber τ l S A (.inl ⟨b,q⟩) r) (u : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
    factorRow τ l (W.val.val (sourceSlot τ l x b q u)).1=r := by
  have he : rowLabel τ l S A (factorRow τ l (W.val.val (sourceSlot τ l x b q u)).1)=
      rowLabel τ l S A (.inl ⟨b,q⟩):=
    (congrArg Prod.fst (labels_factor τ l S C A D x _)).trans
      (congrArg Prod.fst (W.property (sourceSlot τ l x b q u)))
  exact (h.cover _ he).resolve_left (source_slot_mate_row_ne τ l S C A D x W b q u)

/-- Interior source slots cross to the other actual circle in its full
normal numerical fiber, preserving the true original physical circle. -/
theorem source_interior_circle_mate_of_twoFiber (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (b : I) (q : Fin (τ b).squares) (u : VerticalRootPairGramWick.SourceRowSlots (τ b) q) (hu : 2≤ u.1.val)
    (c : Circle τ l) (h : TwoCircleFiber τ l C D x (.inl ⟨b,u.1⟩) c) :
    factorCircle τ l (W.val.val (sourceSlot τ l x b q u)).1=c:=by
  have he : circleLabel τ l C D x (factorCircle τ l (W.val.val (sourceSlot τ l x b q u)).1)=
      circleLabel τ l C D x (.inl ⟨b,u.1⟩):=
    (congrArg Prod.snd (labels_factor τ l S C A D x _)).trans
      (congrArg Prod.snd (W.property (sourceSlot τ l x b q u)))
  exact (h.cover _ he).resolve_left (source_slot_mate_interior_circle_ne τ l S C A D x W b q u hu)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `row_slots` -/

section

/-! # Actual full four-slot equivalence on normal Schur-source rows

Both literal source rows and all nonoutput receiver positions have four
original slots. Actual numerical normality and the Wick involution thus
supply the full forward/reverse mate equivalence, not an input decoder.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*}

abbrev RowSlots (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (a : Row τ l):=
  {z : GlobalSlots (sectorDegree τ l s) // factorRow τ l z.1=a}

def sourceRawSlot (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (q : Fin (τ b).squares) (u : VerticalRootPairGramWick.SourceRowSlots (τ b) q) : GlobalSlots (sectorDegree τ l s):=
  ⟨.inl ⟨b,.inl (.inl (q,u.1))⟩,u.2⟩

private def rawSourceColumnCode (τ : I→ FramedShape) (l : I→ℕ) : Factor τ l→ℕ
  | .inl ⟨_,.inl (.inl f)⟩=>f.2.val
  | _=>0

theorem sourceRawSlot_injective (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (q : Fin (τ b).squares) : Function.Injective (sourceRawSlot τ l s b q):=by
  intro u v h
  rcases u with ⟨c,r⟩
  rcases v with ⟨c',t⟩
  have hc:=congrArg (fun z : GlobalSlots (sectorDegree τ l s)=>rawSourceColumnCode τ l z.1) h
  change c.val=c'.val at hc
  have hcc : c=c':=Fin.ext hc
  subst c'
  have hv:=congrArg (fun z : GlobalSlots (sectorDegree τ l s)=>z.2.val) h
  have hrt : r=t:=Fin.ext hv
  subst t
  rfl

theorem sourceRawSlot_covers (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (q : Fin (τ b).squares) (z : RowSlots τ l s (.inl ⟨b,q⟩)) :
    ∃u : VerticalRootPairGramWick.SourceRowSlots (τ b) q,sourceRawSlot τ l s b q u=z.val:=by
  have hr:=z.property
  have hb:=congrArg (rowCopy τ l) hr
  rw [rowCopy_factorRow] at hb
  rcases z with ⟨⟨f,r⟩,hz⟩
  cases f with
  | inr b'=>cases hr
  | inl f=>
    rcases f with ⟨b',f⟩
    change b'=b at hb
    subst b'
    cases f with
    | inr f=>cases hr
    | inl f=>
      cases f with
      | inr u=>cases hr
      | inl f=>
        rcases f with ⟨q',c⟩
        have hq:=congrArg (fun y : VerticalRootPairGramWick.SourceRows τ=>y.2.val) (Sum.inl.inj hr)
        change q'.val=q.val at hq
        have he : q'=q:=Fin.ext hq
        subst q'
        exact ⟨⟨c,r⟩,rfl⟩

noncomputable def sourceRowSlotsEquiv (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (q : Fin (τ b).squares) :
    VerticalRootPairGramWick.SourceRowSlots (τ b) q≃RowSlots τ l s (.inl ⟨b,q⟩):=
  Equiv.ofBijective (fun u=>⟨sourceRawSlot τ l s b q u,rfl⟩) (by
    constructor
    · intro u v h
      exact sourceRawSlot_injective τ l s b q (congrArg Subtype.val h)
    · intro z
      obtain ⟨u,hu⟩:=sourceRawSlot_covers τ l s b q z
      exact ⟨u,Subtype.ext hu⟩)

theorem sourceRowSlots_card (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (q : Fin (τ b).squares) :
    Nat.card (RowSlots τ l s (.inl ⟨b,q⟩))=∑c : Fin ((τ b).interior+2),(τ b).edge q c:=by
  rw [←Nat.card_congr (sourceRowSlotsEquiv τ l s b q)]
  simp only [VerticalRootPairGramWick.SourceRowSlots,Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_fin]

theorem nonoutputRowSlots_card (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hrows : ∀b (q : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge q c=4)
    (a : Row τ l) (ha : ∀b,a≠.inr ⟨b,0⟩) : Nat.card (RowSlots τ l s a)=4:=by
  cases a with
  | inl a=>rcases a with ⟨b,q⟩;exact (sourceRowSlots_card τ l s b q).trans (hrows b q)
  | inr a=>
    rcases a with ⟨b,q⟩
    induction q using Fin.cases with
    | zero=>exact False.elim (ha b rfl)
    | succ q=>exact freeRowSlots_card τ l s b q

/-- A retained normal source row determines all four actual receiver
mates and all reverse mates. The protected output row is excluded literally. -/
theorem exists_normal_source_row_slot_equiv [Fintype I] {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (hrows : ∀b (q : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge q c=4)
    (b : I) (q : Fin (τ b).squares) (a : Row τ l)
    (hnormal : TwoRowFiber τ l S A (.inl ⟨b,q⟩) a) (ha : ∀b,a≠.inr ⟨b,0⟩) :
    ∃e : VerticalRootPairGramWick.SourceRowSlots (τ b) q≃RowSlots τ l (fun b=>(x b).1) a,
      (∀u,(e u).val=W.val.val (sourceSlot τ l x b q u)) ∧
      (∀z,W.val.val z.val=sourceSlot τ l x b q (e.symm z)):=by
  let f : VerticalRootPairGramWick.SourceRowSlots (τ b) q→ RowSlots τ l (fun b=>(x b).1) a:=
    fun u=>⟨W.val.val (sourceSlot τ l x b q u),
      source_row_mate_of_twoFiber τ l S C A D x W b q a hnormal u⟩
  have hi : Function.Injective f:=by
    intro u v h
    have hh:=(W.val.val).injective (congrArg Subtype.val h)
    exact sourceRawSlot_injective τ l (fun b=>(x b).1) b q hh
  have hc : Fintype.card (VerticalRootPairGramWick.SourceRowSlots (τ b) q)=
      Fintype.card (RowSlots τ l (fun b=>(x b).1) a):=by
    have hs : Nat.card (VerticalRootPairGramWick.SourceRowSlots (τ b) q)=4:=by
      simpa only [VerticalRootPairGramWick.SourceRowSlots,Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_fin] using hrows b q
    have ht:=nonoutputRowSlots_card τ l (fun b=>(x b).1) hrows a ha
    simpa only [Nat.card_eq_fintype_card] using hs.trans ht.symm
  let e:=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,hc⟩)
  refine ⟨e,(fun _=>rfl),?_⟩
  intro z
  have he:=congrArg Subtype.val (e.apply_symm_apply z)
  change W.val.val (sourceSlot τ l x b q (e.symm z))=z.val at he
  have hh:=congrArg W.val.val he
  rw [W.val.property.1] at hh
  exact hh.symm

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `incidence_equiv` -/

section

/-! # Exact original incidence fibers in a normal diagonal-source run

The full four-slot row equivalence makes the original Wick restriction
surjective onto every receiver-row/circle incidence. Original source
coordinate injectivity forces its inverse back to the specified column.
No incidence-preserving decoder or target multiplicity is supplied.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*} [Fintype I] {d m : ℕ}

abbrev PhysicalIncidenceSlots (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (a : Row τ l) (c : Circle τ l):=
  {z : GlobalSlots (sectorDegree τ l s) // factorRow τ l z.1=a ∧ factorCircle τ l z.1=c}

theorem exists_normal_source_incidence_equiv
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (hrows : ∀b (q : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge q c=4)
    (b : I) (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2)) (hc : 2≤ c.val)
    (a : Row τ l) (t : Circle τ l)
    (hr : TwoRowFiber τ l S A (.inl ⟨b,q⟩) a) (ha : ∀j,a≠.inr ⟨j,0⟩)
    (ht : TwoCircleFiber τ l C D x (.inl ⟨b,c⟩) t) :
    ∃e : Fin ((τ b).edge q c)≃PhysicalIncidenceSlots τ l (fun j=>(x j).1) a t,
      (∀u,(e u).val=W.val.val (sourceSlot τ l x b q ⟨c,u⟩)) ∧
      (∀z,W.val.val z.val=sourceSlot τ l x b q ⟨c,e.symm z⟩):=by
  obtain ⟨E,hE,hEr⟩:=exists_normal_source_row_slot_equiv τ l S C A D x W hrows b q a hr ha
  let f : Fin ((τ b).edge q c)→ PhysicalIncidenceSlots τ l (fun j=>(x j).1) a t:=
    fun u=>⟨W.val.val (sourceSlot τ l x b q ⟨c,u⟩),
      source_row_mate_of_twoFiber τ l S C A D x W b q a hr ⟨c,u⟩,
      source_interior_circle_mate_of_twoFiber τ l S C A D x W b q ⟨c,u⟩ hc t ht⟩
  have hfinj : Function.Injective f:=by
    intro u v he
    have hs:=sourceRawSlot_injective τ l (fun j=>(x j).1) b q
      ((W.val.val).injective (congrArg Subtype.val he))
    have hv:=congrArg (fun z : VerticalRootPairGramWick.SourceRowSlots (τ b) q=>z.2.val) hs
    exact Fin.ext hv
  have hfsurj : Function.Surjective f:=by
    intro z
    obtain ⟨u,hu⟩:=E.surjective ⟨z.val,z.property.1⟩
    have hmate : W.val.val (sourceSlot τ l x b q u)=z.val:=
      (hE u).symm.trans (congrArg Subtype.val hu)
    have hlabel : circleLabel τ l C D x t=C b u.1:=by
      have hh:=(congrArg Prod.snd (labels_factor τ l S C A D x
        (W.val.val (sourceSlot τ l x b q u)).1)).trans
          (congrArg Prod.snd (W.property (sourceSlot τ l x b q u)))
      rw [hmate,z.property.2] at hh
      exact hh
    have huc : u.1=c:=by
      have hh:=hlabel.symm.trans ht.sameLabel.symm
      exact (C b).injective hh
    rcases u with ⟨cu,ou⟩
    change cu=c at huc
    subst cu
    exact ⟨ou,Subtype.ext hmate⟩
  let e:=Equiv.ofBijective f ⟨hfinj,hfsurj⟩
  refine ⟨e,(fun _=>rfl),?_⟩
  intro z
  have he:=congrArg Subtype.val (e.apply_symm_apply z)
  change W.val.val (sourceSlot τ l x b q ⟨c,e.symm z⟩)=z.val at he
  have hh:=congrArg W.val.val he
  rw [W.val.property.1] at hh
  exact hh.symm

/-- Full actual receiver incidence multiplicity equals the original
source edge degree, including its zero-degree nonincidences. -/
theorem normal_source_incidence_card
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (hrows : ∀b (q : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge q c=4)
    (b : I) (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2)) (hc : 2≤ c.val)
    (a : Row τ l) (t : Circle τ l)
    (hr : TwoRowFiber τ l S A (.inl ⟨b,q⟩) a) (ha : ∀j,a≠.inr ⟨j,0⟩)
    (ht : TwoCircleFiber τ l C D x (.inl ⟨b,c⟩) t) :
    Nat.card (PhysicalIncidenceSlots τ l (fun j=>(x j).1) a t)=(τ b).edge q c:=by
  obtain ⟨e,he,her⟩:=exists_normal_source_incidence_equiv τ l S C A D x W hrows b q c hc a t hr ha ht
  rw [←Nat.card_congr e]
  exact Nat.card_fin _

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
