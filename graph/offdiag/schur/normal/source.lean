import graph.offdiag.schur.source.two_h2_circles

/-!
# Source

This module collects the following parts, each in its own section:

- `source_pair`: A fully normal proper source actually mates to another source copy
- `source_copy_pairing`: The genuine fully normal source copies form one computed matching
-/

/-! ## `source_pair` -/

section

/-! # A fully normal proper source actually mates to another source copy

A proper horizontal source has two distinct H₂ circles. Their receiver
colors must be source colors or the one output H₂ color in the copy fixed
by the first actual mate. Both cannot land at that one root coordinate,
because the old source circle labels are injective. The resulting
source-source mate is genuine and its copy is different by original
source-label injectivity and Wick color exclusion.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite InitialRootedWick HorizontalSpaceSupport
variable {I : Type*} {d m : ℕ}

section Actual
variable (τ : I→ FramedShape) (l : I→ℕ)
  (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
  (x : VerticalDiagonalMixedRootWick.Assignment I d)
  (W : SchurSourceProductPairing τ l S C A D x)

theorem source_slot_source_mate_copy_ne
    (b : I) (q : Fin (τ b).squares) (u : VerticalRootPairGramWick.SourceRowSlots (τ b) q)
    (b' : I) (q' : Fin (τ b').squares) (c' : Fin ((τ b').interior+2))
    (hm : (W.val.val (sourceSlot τ l x b q u)).1=.inl ⟨b',.inl (.inl (q',c'))⟩) : b'≠b:=by
  intro hb
  subst b'
  have hc:=W.property (sourceSlot τ l x b q u)
  dsimp only at hc
  rw [hm] at hc
  change (S b q',C b c')=(S b q,C b u.1) at hc
  have hq:=(S b).injective (congrArg Prod.fst hc)
  have he:=(C b).injective (congrArg Prod.snd hc)
  subst q'
  subst c'
  exact W.val.property.2 _ hm

/-- This is the actual normal-source baseline, with no source-partner or
free-receiver-kind premise. One of the two literal H₂ ports supplies the
exiting source-source mate. -/
theorem normal_proper_source_has_other_source_mate
    (b : I) (hshape : ProperHorizontalShape (τ b))
    (R : Fin (τ b).squares→ Row τ l)
    (hR : ∀q,TwoRowFiber τ l S A (.inl ⟨b,q⟩) (R q))
    (hC : ∀c : Fin ((τ b).interior+2),2≤ c.val→
      ∃t : Circle τ l,TwoCircleFiber τ l C D x (.inl ⟨b,c⟩) t) :
    ∃(q : Fin (τ b).squares)(c : Fin ((τ b).interior+2))
      (h2 : 2≤(τ b).edge q c)
      (b' : I)(q' : Fin (τ b').squares)(c' : Fin ((τ b').interior+2)),
      b'≠b ∧
      (W.val.val (sourceSlot τ l x b q ⟨c,⟨0,by omega⟩⟩)).1=
        .inl ⟨b',.inl (.inl (q',c'))⟩:=by
  obtain ⟨q0,q1,c0,c1,hne,h20,h21⟩:=proper_horizontal_exists_two_h2_circles hshape
  have hc0:=source_index_ge_two_is_interior (τ b) hshape q0 c0 (by omega)
  have hc1:=source_index_ge_two_is_interior (τ b) hshape q1 c1 (by omega)
  obtain ⟨t0,ht0⟩:=hC c0 hc0
  obtain ⟨t1,ht1⟩:=hC c1 hc1
  let u0 : VerticalRootPairGramWick.SourceRowSlots (τ b) q0:=⟨c0,⟨0,by omega⟩⟩
  let u1 : VerticalRootPairGramWick.SourceRowSlots (τ b) q1:=⟨c1,⟨0,by omega⟩⟩
  have h0:=normal_source_h2_mate_source_or_root τ l S C A D x W b hshape
    q0 c0 (by omega) (R q0) (hR q0) t0 ht0
  have h1:=normal_source_h2_mate_source_or_root τ l S C A D x W b hshape
    q1 c1 (by omega) (R q1) (hR q1) t1 ht1
  change (∃(b' : I)(q' : Fin (τ b').squares)(c' : Fin ((τ b').interior+2)),
      (W.val.val (sourceSlot τ l x b q0 u0)).1=.inl ⟨b',.inl (.inl (q',c'))⟩ ∧
        2≤(τ b').edge q' c') ∨
      ∃b' : I,(W.val.val (sourceSlot τ l x b q0 u0)).1=.inr b' at h0
  change (∃(b' : I)(q' : Fin (τ b').squares)(c' : Fin ((τ b').interior+2)),
      (W.val.val (sourceSlot τ l x b q1 u1)).1=.inl ⟨b',.inl (.inl (q',c'))⟩ ∧
        2≤(τ b').edge q' c') ∨
      ∃b' : I,(W.val.val (sourceSlot τ l x b q1 u1)).1=.inr b' at h1
  rcases h0 with ⟨b',q',c',hm,_⟩ | ⟨b0,hr0⟩
  · exact ⟨q0,c0,(by omega),b',q',c',source_slot_source_mate_copy_ne τ l S C A D x W b q0 u0 b' q' c' hm,hm⟩
  · rcases h1 with ⟨b',q',c',hm,_⟩ | ⟨b1,hr1⟩
    · exact ⟨q1,c1,(by omega),b',q',c',source_slot_source_mate_copy_ne τ l S C A D x W b q1 u1 b' q' c' hm,hm⟩
    · have hm0:=source_row_mate_of_twoFiber τ l S C A D x W b q0 (R q0) (hR q0) u0
      have hm1:=source_row_mate_of_twoFiber τ l S C A D x W b q1 (R q1) (hR q1) u1
      have hb0 : rowCopy τ l (R q0)=b0:=by rw [←hm0,hr0];rfl
      have hb1 : rowCopy τ l (R q1)=b1:=by rw [←hm1,hr1];rfl
      have hb : b0=b1:=hb0.symm.trans
        ((normal_source_partner_copy_eq τ l S C A D x W b hshape R hR hC q0 q1).trans hb1)
      have hx0:=congrArg Prod.snd (W.property (sourceSlot τ l x b q0 u0))
      have hx1:=congrArg Prod.snd (W.property (sourceSlot τ l x b q1 u1))
      dsimp only at hx0 hx1
      rw [hr0] at hx0
      rw [hr1] at hx1
      change (x b0).2=C b c0 at hx0
      change (x b1).2=C b c1 at hx1
      have he : C b c0=C b c1:=hx0.symm.trans ((congrArg (fun a=>(x a).2) hb).trans hx1)
      exact False.elim (hne ((C b).injective he))

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `source_copy_pairing` -/

section

/-! # The genuine fully normal source copies form one computed matching

Every literal source has a real source-source mate by its two H₂ circles.
Connectivity pins the target copy of all its original slots. Involution
then proves reciprocity. The resulting copy matching is uniquely fixed
by the original raw mates and contributes no independent matching factor.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite InitialRootedWick HorizontalSpaceSupport
variable {I : Type*} {d m : ℕ}

private theorem sourceSlot_covers_source_factor
    (τ : I→ FramedShape) (l : I→ℕ) (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (b : I) (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (z : GlobalSlots (sectorDegree τ l (fun i=>(x i).1)))
    (hf : z.1=.inl ⟨b,.inl (.inl (q,c))⟩) :
    ∃u : VerticalRootPairGramWick.SourceRowSlots (τ b) q,sourceSlot τ l x b q u=z:=by
  rcases z with ⟨f,u⟩
  change f=.inl ⟨b,.inl (.inl (q,c))⟩ at hf
  subst f
  exact ⟨⟨c,u⟩,rfl⟩

/-- A unique matching is derived from the actual source slots. Its
existence is not a decoding, target-copy, or source-kernel assumption. -/
theorem existsUnique_normal_source_copy_pairing
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (R : ∀b,Fin (τ b).squares→ Row τ l)
    (hR : ∀b q,TwoRowFiber τ l S A (.inl ⟨b,q⟩) (R b q))
    (hC : ∀(b : I)(c : Fin ((τ b).interior+2)),2≤ c.val→
      ∃t : Circle τ l,TwoCircleFiber τ l C D x (.inl ⟨b,c⟩) t) :
    ∃! M : Wick.Pairing (fun b : I=>b),
      ∀(b : I)(q : Fin (τ b).squares)(u : VerticalRootPairGramWick.SourceRowSlots (τ b) q),
        factorCopy τ l (W.val.val (sourceSlot τ l x b q u)).1=M.val b:=by
  have hw (b : I) : ∃b' : I,b'≠b ∧
      ∃(q : Fin (τ b).squares)(u : VerticalRootPairGramWick.SourceRowSlots (τ b) q)
        (q' : Fin (τ b').squares)(u' : VerticalRootPairGramWick.SourceRowSlots (τ b') q'),
          W.val.val (sourceSlot τ l x b q u)=sourceSlot τ l x b' q' u':=by
    obtain ⟨q,c,h2,b',q',c',hne,hm⟩:=normal_proper_source_has_other_source_mate
      τ l S C A D x W b (hshape b) (R b) (hR b) (hC b)
    let u : VerticalRootPairGramWick.SourceRowSlots (τ b) q:=⟨c,⟨0,by omega⟩⟩
    obtain ⟨u',hu'⟩:=sourceSlot_covers_source_factor τ l x b' q' c'
      (W.val.val (sourceSlot τ l x b q u)) hm
    exact ⟨b',hne,q,u,q',u',hu'.symm⟩
  choose f hne hm using hw
  have hmap (b : I) (q : Fin (τ b).squares) (u : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
      factorCopy τ l (W.val.val (sourceSlot τ l x b q u)).1=f b:=by
    obtain ⟨q0,u0,q',u',he⟩:=hm b
    calc
      _=factorCopy τ l (W.val.val (sourceSlot τ l x b q0 u0)).1:=
        normal_source_one_mate_pins_partner_copy τ l S C A D x W b (hshape b)
          (R b) (hR b) (hC b) q0 u0 q u
      _=f b:=by rw [he];rfl
  have hf : Function.Involutive f:=by
    intro b
    obtain ⟨q,u,q',u',he⟩:=hm b
    have hi:=congrArg W.val.val he
    rw [W.val.property.1] at hi
    have hh:=hmap (f b) q' u'
    rw [←hi] at hh
    exact hh.symm
  let M : Wick.Pairing (fun b : I=>b):=
    ⟨hf.toPerm f,⟨hf,hne⟩⟩
  refine ⟨M,hmap,?_⟩
  intro M' hM'
  apply Wick.Pairing.ext
  intro b
  obtain ⟨q,hpos⟩:=source_circle_has_positive_incidence (hshape b) (τ b).toShape.left
  let u : VerticalRootPairGramWick.SourceRowSlots (τ b) q:=⟨(τ b).toShape.left,⟨0,hpos⟩⟩
  exact (hM' b q u).symm.trans (hmap b q u)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
