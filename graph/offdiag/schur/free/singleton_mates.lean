import graph.offdiag.schur.free.row_slots
import graph.rooted.ladder

/-!
# Singleton mates

This module collects the following parts, each in its own section:

- `ladder_chart`: The actual open ladder at all later diagonal-source walk positions
- `singleton_mates`: A genuine two-port orientation at each later singleton sample
-/

/-! ## `ladder_chart` -/

section

/-! # The actual open ladder at all later diagonal-source walk positions

Rows are A1 through Al. Their circle order is G0's pair through G(l-1)'s
pair, followed by the two ORIGINAL source boundary circles. Thus the full
literal four-port incidence is exactly the generic rooted ladder geometry.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite RootedStemPayload
variable {I : Type*}

def freeLadderRow (τ : I→ FramedShape) (l : I→ℕ) (b : I) (a : Fin (l b)) : Row τ l:=
  .inr ⟨b,a.succ⟩

def freeLadderCircle (τ : I→ FramedShape) (l : I→ℕ) (b : I) (c : Fin (2*l b+2)) : Circle τ l:=
  if hc : c.val<2*l b then
    .inr (.inl ⟨b,(⟨c.val/2,by omega⟩,⟨c.val%2,Nat.mod_lt _ (by omega)⟩)⟩)
  else .inl ⟨b,⟨c.val-2*l b,by have hh:=c.isLt;omega⟩⟩

private def freeLadderCircleCode (τ : I→ FramedShape) (l : I→ℕ) (b : I) : Circle τ l→ℕ:=
  Sum.elim (fun c=>2*l b+c.2.val)
    (Sum.elim (fun c=>2*c.2.1.val+c.2.2.val) (fun _=>0))

private theorem freeLadderCircleCode_apply (τ : I→ FramedShape) (l : I→ℕ)
    (b : I) (c : Fin (2*l b+2)) :
    freeLadderCircleCode τ l b (freeLadderCircle τ l b c)=c.val:=by
  unfold freeLadderCircle
  split_ifs with hc
  · change 2*(c.val/2)+c.val%2=c.val
    omega
  · change 2*l b+(c.val-2*l b)=c.val
    omega

theorem freeLadderCircle_injective (τ : I→ FramedShape) (l : I→ℕ) (b : I) :
    Function.Injective (freeLadderCircle τ l b):=by
  intro c e h
  have hh:=congrArg (freeLadderCircleCode τ l b) h
  rw [freeLadderCircleCode_apply,freeLadderCircleCode_apply] at hh
  exact Fin.ext hh

def freeLadderPort (l : I→ℕ) (b : I) (a : Fin (l b)) (u : Fin 4) : Fin (2*l b+2):=
  ⟨2*a.val+u.val,by have ha:=a.isLt;have hu:=u.isLt;omega⟩

/-- The same four literal H₁ slots give the actual circle index 2a+u. -/
theorem freeRowSlot_circle_ladder (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (a : Fin (l b)) (u : Fin 4) :
    factorCircle τ l (freeRowSlot τ l s b a u).1=
      freeLadderCircle τ l b (freeLadderPort l b a u):=by
  change factorCircle τ l (freeRowFactor τ l b a u)=_
  unfold freeRowFactor
  split_ifs with hu ha
  · have hc : (freeLadderPort l b a u).val<2*l b:=by
      dsimp [freeLadderPort]
      have hh:=a.isLt
      omega
    simp only [factorCircle,freeLadderCircle,dite_eq_left hc]
    apply congrArg (fun v : Fin (l b)×Fin 2=>(Sum.inr (Sum.inl (⟨b,v⟩ : VerticalRootPairGramWick.GramCircles l)) : Circle τ l))
    apply Prod.ext <;> apply Fin.ext
    · dsimp [freeLadderPort]
      omega
    · dsimp [freeLadderPort]
      omega
  · have hc : ¬(freeLadderPort l b a u).val<2*l b:=by
      dsimp [freeLadderPort]
      omega
    simp only [factorCircle,freeLadderCircle,dite_eq_right hc]
    apply congrArg (fun v : Fin ((τ b).interior+2)=>(Sum.inl (⟨b,v⟩ : SourceCircles τ) : Circle τ l))
    apply Fin.ext
    dsimp [freeLadderPort]
    omega
  · have hc : (freeLadderPort l b a u).val<2*l b:=by
      dsimp [freeLadderPort]
      have hh:=a.isLt
      have hh':=u.isLt
      omega
    simp only [factorCircle,freeLadderCircle,dite_eq_left hc]
    apply congrArg (fun v : Fin (l b)×Fin 2=>(Sum.inr (Sum.inl (⟨b,v⟩ : VerticalRootPairGramWick.GramCircles l)) : Circle τ l))
    apply Prod.ext <;> apply Fin.ext
    · dsimp [freeLadderPort]
      have hh:=u.isLt
      omega
    · dsimp [freeLadderPort]
      have hh:=u.isLt
      omega

/-- This is the full actual original-slot incidence, including both
boundary circles. It is not a selected subset of matching edges. -/
theorem freeLadder_incidence_iff (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (a : Fin (l b)) (c : Fin (2*l b+2)) :
    (∃z : GlobalSlots (sectorDegree τ l s),factorRow τ l z.1=freeLadderRow τ l b a ∧
      factorCircle τ l z.1=freeLadderCircle τ l b c) ↔ LadderIncidence a.val c.val:=by
  constructor
  · rintro ⟨z,hrow,hcircle⟩
    obtain ⟨u,hu⟩:=freeRowSlot_covers τ l s b a z hrow
    rw [←hu,freeRowSlot_circle_ladder] at hcircle
    have he:=(freeLadderCircle_injective τ l b) hcircle
    have hv:=congrArg (fun q : Fin (2*l b+2)=>q.val) he
    change 2*a.val+u.val=c.val at hv
    unfold LadderIncidence
    have hh:=u.isLt
    omega
  · intro h
    let u : Fin 4:=⟨c.val-2*a.val,by unfold LadderIncidence at h;omega⟩
    refine ⟨freeRowSlot τ l s b a u,freeRowSlot_row τ l s b a u,?_⟩
    rw [freeRowSlot_circle_ladder]
    apply congrArg (freeLadderCircle τ l b)
    apply Fin.ext
    change 2*a.val+u.val=c.val
    dsimp [u]
    unfold LadderIncidence at h
    omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `singleton_mates` -/

section

/-! # A genuine two-port orientation at each later singleton sample

The full actual generated singleton condition confines the involution to
its four original H₁ slots. Unequal outgoing coordinates force incoming
mates and one actual Fin2 permutation, including the source-boundary end.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*} {d m : ℕ}

def freeIncomingSlot (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (q : Fin (l b)) (u : Fin 2) : GlobalSlots (sectorDegree τ l s):=
  freeRowSlot τ l s b q ⟨u.val,by have h:=u.isLt;omega⟩

def freeOutgoingSlot (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (q : Fin (l b)) (u : Fin 2) : GlobalSlots (sectorDegree τ l s):=
  freeRowSlot τ l s b q ⟨u.val+2,by have h:=u.isLt;omega⟩

theorem freeOutgoingSlot_injective (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (q : Fin (l b)) : Function.Injective (freeOutgoingSlot τ l s b q):=by
  intro u v h
  have hv:=congrArg (fun z : Fin 4=>z.val) (freeRowSlot_injective τ l s b q h)
  change u.val+2=v.val+2 at hv
  exact Fin.ext (by omega)

section Actual
variable (τ : I→ FramedShape) (l : I→ℕ)
  (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
  (x : VerticalDiagonalMixedRootWick.Assignment I d)
  (W : SchurSourceProductPairing τ l S C A D x)
  (b : I) (q : Fin (l b))

private theorem freeOutgoingSlot_coordinates_ne (hD : ∀b e,(D b e).1≠(D b e).2) :
    VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
        (fun b=>A b 0) x (freeOutgoingSlot τ l (fun b=>(x b).1) b q 0).1≠
      VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
        (fun b=>A b 0) x (freeOutgoingSlot τ l (fun b=>(x b).1) b q 1).1:=by
  intro h
  have hc:=congrArg Prod.snd h
  by_cases hq : q.val+1=l b
  · have hh : C b 0=C b 1:=by
      simpa [freeOutgoingSlot,freeRowSlot,freeRowFactor,hq,
        VerticalDiagonalMixedRootWick.coordinate,schurSourceProductCoordinate,
        schurSourceCoordinate,gramTraceCoordinate,VerticalRootPairGramWick.pathLabels] using hc
    have he:=congrArg (fun c : Fin ((τ b).interior+2)=>c.val) ((C b).injective hh)
    norm_num at he
  · have hh : (D b ⟨q.val+1,by have h:=q.isLt;omega⟩).1=
        (D b ⟨q.val+1,by have h:=q.isLt;omega⟩).2:=by
      simpa [freeOutgoingSlot,freeRowSlot,freeRowFactor,hq,
        VerticalDiagonalMixedRootWick.coordinate,schurSourceProductCoordinate,
        schurSourceCoordinate,gramTraceCoordinate,VerticalRootPairGramWick.pathLabels] using hc
    exact hD b _ hh

private theorem freeOutgoingSlot_coordinate_injective (hD : ∀b e,(D b e).1≠(D b e).2) :
    Function.Injective (fun u : Fin 2=>VerticalDiagonalMixedRootWick.coordinate
      (schurSourceProductCoordinate τ l S C A D) (fun b=>A b 0) x
        (freeOutgoingSlot τ l (fun b=>(x b).1) b q u).1):=by
  intro u v h
  fin_cases u <;> fin_cases v
  · rfl
  · exact False.elim (freeOutgoingSlot_coordinates_ne τ l S C A D x b q hD h)
  · exact False.elim (freeOutgoingSlot_coordinates_ne τ l S C A D x b q hD h.symm)
  · rfl

private theorem freeOutgoing_mate_ne_outgoing (hD : ∀b e,(D b e).1≠(D b e).2) (u v : Fin 2) :
    W.val.val (freeOutgoingSlot τ l (fun b=>(x b).1) b q u)≠
      freeOutgoingSlot τ l (fun b=>(x b).1) b q v:=by
  intro hm
  have hc:=W.property (freeOutgoingSlot τ l (fun b=>(x b).1) b q u)
  rw [hm] at hc
  have hv:=freeOutgoingSlot_coordinate_injective τ l S C A D x b q hD hc
  apply W.val.property.2 (freeOutgoingSlot τ l (fun b=>(x b).1) b q u)
  rw [hm,hv]

theorem generated_free_singleton_mate_row
    (hsingle : ∀r : Row τ l,(rowSetoid τ l (fun b=>(x b).1) W.val).r r (.inr ⟨b,q.succ⟩)→
      r=.inr ⟨b,q.succ⟩) (z : GlobalSlots (sectorDegree τ l (fun b=>(x b).1)))
    (hz : factorRow τ l z.1=.inr ⟨b,q.succ⟩) :
    factorRow τ l (W.val.val z).1=.inr ⟨b,q.succ⟩:=by
  apply hsingle
  have hh:=rowSetoid_mate τ l (fun b=>(x b).1) W.val z
  exact Eq.mp (congrArg (fun r=>(rowSetoid τ l (fun b=>(x b).1) W.val).r
    (factorRow τ l (W.val.val z).1) r) hz) hh

theorem exists_free_singleton_outgoing_mate
    (hsingle : ∀r : Row τ l,(rowSetoid τ l (fun b=>(x b).1) W.val).r r (.inr ⟨b,q.succ⟩)→
      r=.inr ⟨b,q.succ⟩) (hD : ∀b e,(D b e).1≠(D b e).2) (u : Fin 2) :
    ∃v : Fin 2,W.val.val (freeOutgoingSlot τ l (fun b=>(x b).1) b q u)=
      freeIncomingSlot τ l (fun b=>(x b).1) b q v:=by
  have hr:=generated_free_singleton_mate_row τ l S C A D x W b q hsingle
    (freeOutgoingSlot τ l (fun b=>(x b).1) b q u) (freeRowSlot_row τ l (fun b=>(x b).1) b q _)
  obtain ⟨v,hv⟩:=freeRowSlot_covers τ l (fun b=>(x b).1) b q
    (W.val.val (freeOutgoingSlot τ l (fun b=>(x b).1) b q u)) hr
  fin_cases v
  · exact ⟨0,hv.symm⟩
  · exact ⟨1,hv.symm⟩
  · exact False.elim (freeOutgoing_mate_ne_outgoing τ l S C A D x W b q hD u 0 hv.symm)
  · exact False.elim (freeOutgoing_mate_ne_outgoing τ l S C A D x W b q hD u 1 hv.symm)

noncomputable def freeSingletonPortMap
    (hsingle : ∀r : Row τ l,(rowSetoid τ l (fun b=>(x b).1) W.val).r r (.inr ⟨b,q.succ⟩)→
      r=.inr ⟨b,q.succ⟩) (hD : ∀b e,(D b e).1≠(D b e).2) (u : Fin 2) : Fin 2:=
  Classical.choose (exists_free_singleton_outgoing_mate τ l S C A D x W b q hsingle hD u)

theorem freeSingletonPortMap_mate
    (hsingle : ∀r : Row τ l,(rowSetoid τ l (fun b=>(x b).1) W.val).r r (.inr ⟨b,q.succ⟩)→
      r=.inr ⟨b,q.succ⟩) (hD : ∀b e,(D b e).1≠(D b e).2) (u : Fin 2) :
    W.val.val (freeOutgoingSlot τ l (fun b=>(x b).1) b q u)=
      freeIncomingSlot τ l (fun b=>(x b).1) b q
        (freeSingletonPortMap τ l S C A D x W b q hsingle hD u):=
  Classical.choose_spec (exists_free_singleton_outgoing_mate τ l S C A D x W b q hsingle hD u)

noncomputable def freeSingletonPortEquiv
    (hsingle : ∀r : Row τ l,(rowSetoid τ l (fun b=>(x b).1) W.val).r r (.inr ⟨b,q.succ⟩)→
      r=.inr ⟨b,q.succ⟩) (hD : ∀b e,(D b e).1≠(D b e).2) : Equiv.Perm (Fin 2):=
  Equiv.ofBijective (freeSingletonPortMap τ l S C A D x W b q hsingle hD)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro u v h
      have hh : W.val.val (freeOutgoingSlot τ l (fun b=>(x b).1) b q u)=
          W.val.val (freeOutgoingSlot τ l (fun b=>(x b).1) b q v):=by
        rw [freeSingletonPortMap_mate τ l S C A D x W b q hsingle hD u,
          freeSingletonPortMap_mate τ l S C A D x W b q hsingle hD v,h]
      exact freeOutgoingSlot_injective τ l (fun b=>(x b).1) b q ((W.val.val).injective hh),rfl⟩)

theorem freeSingletonPortEquiv_reverse_mate
    (hsingle : ∀r : Row τ l,(rowSetoid τ l (fun b=>(x b).1) W.val).r r (.inr ⟨b,q.succ⟩)→
      r=.inr ⟨b,q.succ⟩) (hD : ∀b e,(D b e).1≠(D b e).2) (v : Fin 2) :
    W.val.val (freeIncomingSlot τ l (fun b=>(x b).1) b q v)=
      freeOutgoingSlot τ l (fun b=>(x b).1) b q
        ((freeSingletonPortEquiv τ l S C A D x W b q hsingle hD).symm v):=by
  let E:=freeSingletonPortEquiv τ l S C A D x W b q hsingle hD
  have hm:=freeSingletonPortMap_mate τ l S C A D x W b q hsingle hD (E.symm v)
  change W.val.val (freeOutgoingSlot τ l (fun b=>(x b).1) b q (E.symm v))=
    freeIncomingSlot τ l (fun b=>(x b).1) b q (E (E.symm v)) at hm
  rw [E.apply_symm_apply] at hm
  rw [←hm]
  exact W.val.property.1 _

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
