import graph.offdiag.schur.free.singleton_mates
import graph.offdiag.schur.stem_receivers
import graph.offdiag.schur.normal.incidence_equiv
import graph.vertical.root.pair.backbone.slot_chart
import graph.vertical.root.pair.receiver.slot_faithfulness
import graph.offdiag.schur.gram.neighbor_transport

/-!
# Incidence iff

This module collects the following parts, each in its own section:

- `ladder_chart`: Canonical actual ladder coordinates for both diagonal receiver kinds
- `adjacency`: Actual adjacency of the two diagonal-source receiver ladders
- `incidence_iff`: Complete actual receiver-ladder incidence reflection
-/

/-! ## `ladder_chart` -/

section

/-! # Canonical actual ladder coordinates for both diagonal receiver kinds

Only the shape-only backbone chart is reused from the earlier source
model. The diagonal free ladder has its own genuine source-boundary end.
No Fin6 root-survival or within-wrap injection theorem is imported as a
premise of any statement here.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite VerticalRepeatedRowSplit RootedStemPayload
variable {I : Type*} [Fintype I]

def receiverLadderRow (r l : I→ℕ) (t : I⊕I) :
    Fin (VerticalRootPairGramWick.receiverLadderLength r l t)→ StemReceiverRow r l:=by
  cases t with
  | inl b=>exact fun a=>.inl ⟨b,a⟩
  | inr b=>exact fun a=>.inr ⟨b,a⟩

def receiverLadderCircle (σ : I→ FramedShape) (r l : I→ℕ) (t : I⊕I) :
    Fin (2*VerticalRootPairGramWick.receiverLadderLength r l t+2)→ Circle (VerticalRootPairGramWick.stemFamily σ r) l:=by
  cases t with
  | inl b=>
    exact fun c=>.inl ⟨b,⟨c.val,by
      have hc:=c.isLt
      change c.val<2*(r b+1)+2 at hc
      have hs:=VerticalRootPairGramWick.stem_wrap_eq_succ (σ b) (r b)
      have hh : c.val<(FramedShape.stem (r b+1) (σ b)).interior+2:=by
        rw [stem_circle_count]
        omega
      exact lt_of_lt_of_eq hh (congrArg (fun T : FramedShape=>T.interior+2) hs).symm⟩⟩
  | inr b=>exact freeLadderCircle (VerticalRootPairGramWick.stemFamily σ r) l b

omit [Fintype I] in
theorem receiverLadderCircle_injective (σ : I→ FramedShape) (r l : I→ℕ) (t : I⊕I) :
    Function.Injective (receiverLadderCircle σ r l t):=by
  cases t with
  | inl b=>
    intro c e h
    have hh:=congrArg (fun x : SourceCircles (VerticalRootPairGramWick.stemFamily σ r)=>x.2.val) (Sum.inl.inj h)
    exact Fin.ext hh
  | inr b=>exact freeLadderCircle_injective (VerticalRootPairGramWick.stemFamily σ r) l b

def receiverLadderPort (r l : I→ℕ) (t : I⊕I)
    (a : Fin (VerticalRootPairGramWick.receiverLadderLength r l t)) (u : Fin 4) : Fin (2*VerticalRootPairGramWick.receiverLadderLength r l t+2):=
  ⟨2*a.val+u.val,by have ha:=a.isLt;have hu:=u.isLt;omega⟩

def receiverLadderRowSlot (σ : I→ FramedShape) (r l : I→ℕ) (s : I→ Fin 2)
    (t : I⊕I) (a : Fin (VerticalRootPairGramWick.receiverLadderLength r l t)) (u : Fin 4) :
    GlobalSlots (sectorDegree (VerticalRootPairGramWick.stemFamily σ r) l s):=by
  cases t with
  | inl b=>
    exact sourceRawSlot (VerticalRootPairGramWick.stemFamily σ r) l s b (stemBackboneRow (σ b) (r b) a)
      (VerticalRootPairGramWick.backboneSourceSlot (σ b) (r b) a u)
  | inr b=>exact freeRowSlot (VerticalRootPairGramWick.stemFamily σ r) l s b a u

omit [Fintype I] in
theorem receiverLadderRowSlot_row (σ : I→ FramedShape) (r l : I→ℕ) (s : I→ Fin 2)
    (t : I⊕I) (a : Fin (VerticalRootPairGramWick.receiverLadderLength r l t)) (u : Fin 4) :
    factorRow (VerticalRootPairGramWick.stemFamily σ r) l (receiverLadderRowSlot σ r l s t a u).1=
      stemReceiverPhysical σ r l (receiverLadderRow r l t a):=by
  cases t with
  | inl b=>rfl
  | inr b=>exact freeRowSlot_row (VerticalRootPairGramWick.stemFamily σ r) l s b a u

omit [Fintype I] in
theorem receiverLadderRowSlot_circle (σ : I→ FramedShape) (r l : I→ℕ) (s : I→ Fin 2)
    (t : I⊕I) (a : Fin (VerticalRootPairGramWick.receiverLadderLength r l t)) (u : Fin 4) :
    factorCircle (VerticalRootPairGramWick.stemFamily σ r) l (receiverLadderRowSlot σ r l s t a u).1=
      receiverLadderCircle σ r l t (receiverLadderPort r l t a u):=by
  cases t with
  | inl b=>rfl
  | inr b=>exact freeRowSlot_circle_ladder (VerticalRootPairGramWick.stemFamily σ r) l s b a u

noncomputable def receiverLadderRowSlotsEquiv (σ : I→ FramedShape) (r l : I→ℕ) (s : I→ Fin 2)
    (t : I⊕I) (a : Fin (VerticalRootPairGramWick.receiverLadderLength r l t)) :
    Fin 4≃RowSlots (VerticalRootPairGramWick.stemFamily σ r) l s (stemReceiverPhysical σ r l (receiverLadderRow r l t a)):=by
  cases t with
  | inl b=>
    exact (VerticalRootPairGramWick.backboneSourceSlotsEquiv (σ b) (r b) a).trans
      (sourceRowSlotsEquiv (VerticalRootPairGramWick.stemFamily σ r) l s b (stemBackboneRow (σ b) (r b) a))
  | inr b=>exact freeRowSlotsEquiv (VerticalRootPairGramWick.stemFamily σ r) l s b a

omit [Fintype I] in
@[simp] theorem receiverLadderRowSlotsEquiv_apply (σ : I→ FramedShape) (r l : I→ℕ) (s : I→ Fin 2)
    (t : I⊕I) (a : Fin (VerticalRootPairGramWick.receiverLadderLength r l t)) (u : Fin 4) :
    (receiverLadderRowSlotsEquiv σ r l s t a u).val=receiverLadderRowSlot σ r l s t a u:=by
  cases t <;> rfl

omit [Fintype I] in
/-- Every original slot over the receiver row is covered by the same
canonical chart, which is independent of an entering mate or any Wick code. -/
theorem receiverLadderRowSlot_covers (σ : I→ FramedShape) (r l : I→ℕ) (s : I→ Fin 2)
    (t : I⊕I) (a : Fin (VerticalRootPairGramWick.receiverLadderLength r l t))
    (z : GlobalSlots (sectorDegree (VerticalRootPairGramWick.stemFamily σ r) l s))
    (hz : factorRow (VerticalRootPairGramWick.stemFamily σ r) l z.1=stemReceiverPhysical σ r l (receiverLadderRow r l t a)) :
    ∃u : Fin 4,receiverLadderRowSlot σ r l s t a u=z:=by
  obtain ⟨u,hu⟩:=(receiverLadderRowSlotsEquiv σ r l s t a).surjective ⟨z,hz⟩
  exact ⟨u,by simpa only [receiverLadderRowSlotsEquiv_apply] using congrArg Subtype.val hu⟩

omit [Fintype I] in
/-- The full ORIGINAL row-circle incidence is exactly the literal ladder
interval 2a,...,2a+3 in both computed receiver branches. -/
theorem receiverLadder_incidence_iff (σ : I→ FramedShape) (r l : I→ℕ) (s : I→ Fin 2)
    (t : I⊕I) (a : Fin (VerticalRootPairGramWick.receiverLadderLength r l t)) (c : Fin (2*VerticalRootPairGramWick.receiverLadderLength r l t+2)) :
    (∃z : GlobalSlots (sectorDegree (VerticalRootPairGramWick.stemFamily σ r) l s),
      factorRow (VerticalRootPairGramWick.stemFamily σ r) l z.1=stemReceiverPhysical σ r l (receiverLadderRow r l t a) ∧
      factorCircle (VerticalRootPairGramWick.stemFamily σ r) l z.1=receiverLadderCircle σ r l t c) ↔ LadderIncidence a.val c.val:=by
  constructor
  · rintro ⟨z,hrow,hcircle⟩
    obtain ⟨u,hu⟩:=receiverLadderRowSlot_covers σ r l s t a z hrow
    rw [←hu,receiverLadderRowSlot_circle] at hcircle
    have he:=receiverLadderCircle_injective σ r l t hcircle
    have hv:=congrArg (fun c : Fin (2*VerticalRootPairGramWick.receiverLadderLength r l t+2)=>c.val) he
    change 2*a.val+u.val=c.val at hv
    unfold LadderIncidence
    have hh:=u.isLt
    omega
  · intro h
    let u : Fin 4:=⟨c.val-2*a.val,by unfold LadderIncidence at h;omega⟩
    refine ⟨receiverLadderRowSlot σ r l s t a u,receiverLadderRowSlot_row σ r l s t a u,?_⟩
    rw [receiverLadderRowSlot_circle]
    apply congrArg (receiverLadderCircle σ r l t)
    apply Fin.ext
    change 2*a.val+u.val=c.val
    dsimp [u]
    unfold LadderIncidence at h
    omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `adjacency` -/

section

/-! # Actual adjacency of the two diagonal-source receiver ladders

This is a statement about full original-slot incidence. Source/free branch
changes can occur only at a literal source boundary label, which is cut.
The remaining same-kind receiver depths are genuine neighboring integers.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite VerticalRepeatedRowSplit
variable {I : Type*} [Fintype I] {d : ℕ}

omit [Fintype I] in
theorem receiverLadderCircle_copy (σ : I→ FramedShape) (r l : I→ℕ)
    (t : I⊕I) (c : Fin (2*VerticalRootPairGramWick.receiverLadderLength r l t+2)) :
    circleCopy (VerticalRootPairGramWick.stemFamily σ r) l (receiverLadderCircle σ r l t c)=Sum.elim id id t:=by
  cases t with
  | inl b=>rfl
  | inr b=>
    change circleCopy (VerticalRootPairGramWick.stemFamily σ r) l (freeLadderCircle (VerticalRootPairGramWick.stemFamily σ r) l b c)=b
    unfold freeLadderCircle
    split_ifs <;> rfl

omit [Fintype I] in
/-- The source/free canonical circle charts intersect only at the two
actual source-boundary coordinates; this uses no free-label injectivity. -/
theorem receiver_source_circle_ne_free_of_boundary_cut
    (σ : I→ FramedShape) (r l : I→ℕ)
    (C : ∀b,Fin ((VerticalRootPairGramWick.stemFamily σ r b).interior+2)↪Fin d)
    (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (b b' : I) (c : Fin (2*VerticalRootPairGramWick.receiverLadderLength r l (.inl b)+2))
    (c' : Fin (2*VerticalRootPairGramWick.receiverLadderLength r l (.inr b')+2))
    (hcut : ∀(j : I)(u : Fin 2),
      circleLabel (VerticalRootPairGramWick.stemFamily σ r) l C D x (receiverLadderCircle σ r l (.inl b) c)≠
        C j ⟨u.val,by have hu:=u.isLt;omega⟩) :
    receiverLadderCircle σ r l (.inl b) c≠receiverLadderCircle σ r l (.inr b') c':=by
  intro he
  change (Sum.inl _ : Circle (VerticalRootPairGramWick.stemFamily σ r) l)=freeLadderCircle (VerticalRootPairGramWick.stemFamily σ r) l b' c' at he
  by_cases hc : c'.val<2*l b'
  · simp only [freeLadderCircle,dite_eq_left hc] at he
    cases he
  · unfold freeLadderCircle at he
    rw [dite_eq_right hc] at he
    have hh:=congrArg (circleLabel (VerticalRootPairGramWick.stemFamily σ r) l C D x) he
    have hu : c'.val-2*l b'<2:=by
      have ht:=c'.isLt
      change c'.val<2*l b'+2 at ht
      omega
    apply hcut b' ⟨c'.val-2*l b',hu⟩
    exact hh

omit [Fintype I] in
/-- Two different canonical receiver rows sharing an uncut actual circle
belong to the same kind/copy and have adjacent depths. -/
theorem receiverLadder_shared_circle_adjacent
    (σ : I→ FramedShape) (r l : I→ℕ)
    (C : ∀b,Fin ((VerticalRootPairGramWick.stemFamily σ r b).interior+2)↪Fin d)
    (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (t t' : I⊕I) (a : Fin (VerticalRootPairGramWick.receiverLadderLength r l t))
    (a' : Fin (VerticalRootPairGramWick.receiverLadderLength r l t')) (u v : Fin 4)
    (hne : receiverLadderRow r l t a≠receiverLadderRow r l t' a')
    (hcircle : receiverLadderCircle σ r l t (receiverLadderPort r l t a u)=
      receiverLadderCircle σ r l t' (receiverLadderPort r l t' a' v))
    (hcut : ∀(j : I)(w : Fin 2),
      circleLabel (VerticalRootPairGramWick.stemFamily σ r) l C D x
        (receiverLadderCircle σ r l t (receiverLadderPort r l t a u))≠
          C j ⟨w.val,by have hw:=w.isLt;omega⟩) :
    VerticalRootPairGramWick.StemReceiverAdjacent r l
      (receiverLadderRow r l t a) (receiverLadderRow r l t' a'):=by
  have hcopy:=congrArg (circleCopy (VerticalRootPairGramWick.stemFamily σ r) l) hcircle
  rw [receiverLadderCircle_copy,receiverLadderCircle_copy] at hcopy
  cases t with
  | inl b=>
    cases t' with
    | inl b'=>
      change b=b' at hcopy
      subst b'
      have he:=receiverLadderCircle_injective σ r l (.inl b) hcircle
      have hv:=congrArg (fun c : Fin (2*VerticalRootPairGramWick.receiverLadderLength r l (.inl b)+2)=>c.val) he
      change 2*a.val+u.val=2*a'.val+v.val at hv
      have haa : a.val≠a'.val:=by
        intro h
        apply hne
        exact congrArg (receiverLadderRow r l (.inl b)) (Fin.ext h)
      exact Or.inl ⟨b,a,a',rfl,rfl,by have hu:=u.isLt;have hv':=v.isLt;omega⟩
    | inr b'=>
      exact False.elim (receiver_source_circle_ne_free_of_boundary_cut σ r l C D x b b'
        (receiverLadderPort r l (.inl b) a u) (receiverLadderPort r l (.inr b') a' v) hcut hcircle)
  | inr b=>
    cases t' with
    | inl b'=>
      have hcut' : ∀(j : I)(w : Fin 2),
          circleLabel (VerticalRootPairGramWick.stemFamily σ r) l C D x
            (receiverLadderCircle σ r l (.inl b') (receiverLadderPort r l (.inl b') a' v))≠
              C j ⟨w.val,by have hw:=w.isLt;omega⟩:=by
        intro j w h
        apply hcut j w
        exact (congrArg (circleLabel (VerticalRootPairGramWick.stemFamily σ r) l C D x) hcircle).trans h
      exact False.elim (receiver_source_circle_ne_free_of_boundary_cut σ r l C D x b' b
        (receiverLadderPort r l (.inl b') a' v) (receiverLadderPort r l (.inr b) a u) hcut' hcircle.symm)
    | inr b'=>
      change b=b' at hcopy
      subst b'
      have he:=receiverLadderCircle_injective σ r l (.inr b) hcircle
      have hv:=congrArg (fun c : Fin (2*VerticalRootPairGramWick.receiverLadderLength r l (.inr b)+2)=>c.val) he
      change 2*a.val+u.val=2*a'.val+v.val at hv
      have haa : a.val≠a'.val:=by
        intro h
        apply hne
        exact congrArg (receiverLadderRow r l (.inr b)) (Fin.ext h)
      exact Or.inr ⟨b,a,a',rfl,rfl,by have hu:=u.isLt;have hv':=v.isLt;omega⟩

omit [Fintype I] in
/-- Full slot coverage derives the same adjacency from arbitrary actual
original slots. No target port ordinal is supplied or stored. -/
theorem receiver_actual_shared_circle_adjacent
    (σ : I→ FramedShape) (r l : I→ℕ) (s : I→ Fin 2)
    (C : ∀b,Fin ((VerticalRootPairGramWick.stemFamily σ r b).interior+2)↪Fin d)
    (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (t t' : I⊕I) (a : Fin (VerticalRootPairGramWick.receiverLadderLength r l t))
    (a' : Fin (VerticalRootPairGramWick.receiverLadderLength r l t'))
    (z z' : GlobalSlots (sectorDegree (VerticalRootPairGramWick.stemFamily σ r) l s))
    (hz : factorRow (VerticalRootPairGramWick.stemFamily σ r) l z.1=
      stemReceiverPhysical σ r l (receiverLadderRow r l t a))
    (hz' : factorRow (VerticalRootPairGramWick.stemFamily σ r) l z'.1=
      stemReceiverPhysical σ r l (receiverLadderRow r l t' a'))
    (hne : receiverLadderRow r l t a≠receiverLadderRow r l t' a')
    (hcircle : factorCircle (VerticalRootPairGramWick.stemFamily σ r) l z.1=factorCircle (VerticalRootPairGramWick.stemFamily σ r) l z'.1)
    (hcut : ∀(j : I)(w : Fin 2),circleLabel (VerticalRootPairGramWick.stemFamily σ r) l C D x
      (factorCircle (VerticalRootPairGramWick.stemFamily σ r) l z.1)≠C j ⟨w.val,by have hw:=w.isLt;omega⟩) :
    VerticalRootPairGramWick.StemReceiverAdjacent r l
      (receiverLadderRow r l t a) (receiverLadderRow r l t' a'):=by
  obtain ⟨u,hu⟩:=receiverLadderRowSlot_covers σ r l s t a z hz
  obtain ⟨v,hv⟩:=receiverLadderRowSlot_covers σ r l s t' a' z' hz'
  rw [←hu,←hv,receiverLadderRowSlot_circle,receiverLadderRowSlot_circle] at hcircle
  rw [←hu,receiverLadderRowSlot_circle] at hcut
  exact receiverLadder_shared_circle_adjacent σ r l C D x t t' a a' u v hne hcircle hcut

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `incidence_iff` -/

section

/-! # Complete actual receiver-ladder incidence reflection

A normal source-row/circle pair transports both positive and zero
incidences. Literal full-slot coverage of the target ladder therefore
derives the index-preserving graph property required by the rooted
ladder alphabet, rather than assuming that property of a proposed code.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite VerticalRepeatedRowSplit RootedStemPayload
variable {I : Type*} [Fintype I] {d m : ℕ}

theorem normal_source_incidence_nonempty_iff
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
    (∃z : GlobalSlots (sectorDegree τ l (fun j=>(x j).1)),
      factorRow τ l z.1=a ∧ factorCircle τ l z.1=t) ↔0<(τ b).edge q c:=by
  obtain ⟨e,he,her⟩:=exists_normal_source_incidence_equiv τ l S C A D x W hrows b q c hc a t hr ha ht
  constructor
  · rintro ⟨z,hz,hc⟩
    let u:=e.symm ⟨z,hz,hc⟩
    exact lt_of_le_of_lt (Nat.zero_le u.val) u.isLt
  · intro hp
    let u : Fin ((τ b).edge q c):=⟨0,hp⟩
    exact ⟨(e u).val,(e u).property⟩

omit [Fintype I] in
theorem stemReceiverPhysical_ne_output (σ : I→ FramedShape) (r l : I→ℕ)
    (Y : StemReceiverRow r l) (b : I) : stemReceiverPhysical σ r l Y≠.inr ⟨b,0⟩:=by
  cases Y with
  | inl Y=>intro h;cases h
  | inr Y=>
    intro h
    have hv:=congrArg (fun a : VerticalRootPairGramWick.WalkRows l=>a.2.val) (Sum.inr.inj h)
    change Y.2.val+1=0 at hv
    omega

/-- Full actual target incidence is exactly the original source index.
Both end pairs and all zero incidences remain part of the conclusion. -/
theorem normal_receiver_ladder_incidence_iff
    (σ : I→ FramedShape) (r l : I→ℕ)
    (S : ∀b,Fin (VerticalRootPairGramWick.stemFamily σ r b).squares ↪ Fin m)
    (C : ∀b,Fin ((VerticalRootPairGramWick.stemFamily σ r b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing (VerticalRootPairGramWick.stemFamily σ r) l S C A D x)
    (hrows : ∀b (q : Fin (VerticalRootPairGramWick.stemFamily σ r b).squares),
      ∑c : Fin ((VerticalRootPairGramWick.stemFamily σ r b).interior+2),(VerticalRootPairGramWick.stemFamily σ r b).edge q c=4)
    (b : I) (q : Fin (VerticalRootPairGramWick.stemFamily σ r b).squares)
    (c : Fin ((VerticalRootPairGramWick.stemFamily σ r b).interior+2)) (hc : 2≤ c.val)
    (T : I⊕I) (a : Fin (VerticalRootPairGramWick.receiverLadderLength r l T))
    (e : Fin (2*VerticalRootPairGramWick.receiverLadderLength r l T+2))
    (hr : TwoRowFiber (VerticalRootPairGramWick.stemFamily σ r) l S A (.inl ⟨b,q⟩)
      (stemReceiverPhysical σ r l (receiverLadderRow r l T a)))
    (ht : TwoCircleFiber (VerticalRootPairGramWick.stemFamily σ r) l C D x (.inl ⟨b,c⟩)
      (receiverLadderCircle σ r l T e)) :
    LadderIncidence a.val e.val ↔0<(VerticalRootPairGramWick.stemFamily σ r b).edge q c:=by
  rw [←receiverLadder_incidence_iff σ r l (fun j=>(x j).1) T a e]
  exact normal_source_incidence_nonempty_iff (VerticalRootPairGramWick.stemFamily σ r) l S C A D x W hrows b q c hc _ _ hr
    (stemReceiverPhysical_ne_output σ r l (receiverLadderRow r l T a)) ht

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
