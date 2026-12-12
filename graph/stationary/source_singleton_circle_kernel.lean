import graph.stationary.source_singleton
import Mathlib.GroupTheory.Perm.ViaEmbedding
import graph.stationary.source

/-!
# Source singleton circle kernel

This module collects the following parts, each in its own section:

- `source_terminal_singleton_slots`: A true terminal singleton is inserted by exchanging the original right-boundary H₁ pair with the LEFT pair of a new last Gram edge. The boundary factors remain original factors in the upper word. All 
- `source_terminal_singleton_raw`: Exact terminal original-factor surgery, including an empty shorter path. The original boundary pair moves to the new Gram left pair; the new local pair uses the retained boundary factors and Gram righ
- `source_terminal_singleton_circles`: Terminal singleton coordinate collapse onto the original boundary pair. Retained circle points, including empty output circles, remain literal; the new Gram pair carries exactly the true source-bounda
- `source_terminal_singleton_circle_kernel`: Every generated circle class, including isolated retained circles, is preserved by the true terminal subdivision. Original mate generators and any fixed retained relation both enter the two-way kernel
- `source_singleton_circle_kernel`: Every generated circle class, including isolated retained circles, is preserved by the true singleton subdivision. Original mate generators and any fixed retained relation both enter the two-way kerne
-/

/-! ## `source_terminal_singleton_slots` -/

section

/-! A true terminal singleton is inserted by exchanging the original
right-boundary H₁ pair with the LEFT pair of a new last Gram edge.
The boundary factors remain original factors in the upper word. All
other stationary factors and old Gram factors remain literal. The
construction allows n=0; no old Gram edge is required. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
open VerticalRootPairGramWick.FreeInterval
variable {F : Type} {n : ℕ}

private def terminalFourFactorMap (b : Fin 2↪F) : Fin 2⊕Fin 2→ Factor F (n+1)
  | .inl u=>.inl (b u)
  | .inr u=>.inr (gramOutgoingSlot (Fin.last n) u).1

private theorem terminalFourFactorMap_injective (b : Fin 2↪F) :
    Function.Injective (terminalFourFactorMap (n:=n) b):=by
  intro x y h
  cases x with
  | inl u=>
    cases y with
    | inl v=>exact congrArg Sum.inl (b.injective (Sum.inl.inj h))
    | inr v=>cases h
  | inr u=>
    cases y with
    | inl v=>cases h
    | inr v=>
      have hv:=congrArg (fun f : GramTraceFactor (n+1)=>f.2.val) (Sum.inr.inj h)
      change u.val=v.val at hv
      exact congrArg Sum.inr (Fin.ext hv)

private def terminalFourFactorEmbedding (b : Fin 2↪F) : Fin 2⊕Fin 2↪Factor F (n+1):=
  ⟨terminalFourFactorMap b,terminalFourFactorMap_injective b⟩

private def terminalCrossSwap (π : Equiv.Perm (Fin 2)) : Equiv.Perm (Fin 2⊕Fin 2) where
  toFun x:=match x with | .inl u=>.inr (π u) | .inr u=>.inl (π.symm u)
  invFun x:=match x with | .inl u=>.inr (π u) | .inr u=>.inl (π.symm u)
  left_inv x:=by cases x <;> simp
  right_inv x:=by cases x <;> simp

noncomputable def terminalFactorSwap (b : Fin 2↪F) (π : Equiv.Perm (Fin 2)) :
    Equiv.Perm (Factor F (n+1)):=
  (terminalCrossSwap π).viaEmbedding (terminalFourFactorEmbedding b)

 theorem terminalFactorSwap_boundary (b : Fin 2↪F) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    terminalFactorSwap (n:=n) b π (.inl (b u))=.inr (gramOutgoingSlot (Fin.last n) (π u)).1:=
  Equiv.Perm.viaEmbedding_apply (terminalCrossSwap π) (terminalFourFactorEmbedding b) (.inl u)

 theorem terminalFactorSwap_left (b : Fin 2↪F) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    terminalFactorSwap (n:=n) b π (.inr (gramOutgoingSlot (Fin.last n) u).1)=.inl (b (π.symm u)):=
  Equiv.Perm.viaEmbedding_apply (terminalCrossSwap π) (terminalFourFactorEmbedding b) (.inr u)

 theorem terminalFactorSwap_source_other (b : Fin 2↪F) (π : Equiv.Perm (Fin 2))
    (f : F) (hf : f∉Set.range b) : terminalFactorSwap (n:=n) b π (.inl f)=.inl f:=by
  apply Equiv.Perm.viaEmbedding_apply_of_notMem
  rintro ⟨x,hx⟩
  cases x with
  | inl u=>exact hf ⟨u,Sum.inl.inj hx⟩
  | inr u=>cases hx

 theorem terminalFactorSwap_right (b : Fin 2↪F) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    terminalFactorSwap (n:=n) b π (.inr (gramIncomingSlot (Fin.last n) u).1)=
      .inr (gramIncomingSlot (Fin.last n) u).1:=by
  apply Equiv.Perm.viaEmbedding_apply_of_notMem
  rintro ⟨x,hx⟩
  cases x with
  | inl v=>cases hx
  | inr v=>
    have hv:=congrArg (fun f : GramTraceFactor (n+1)=>f.2.val) (Sum.inr.inj hx)
    fin_cases u <;> fin_cases v <;> norm_num [terminalFourFactorEmbedding,
      terminalFourFactorMap,gramOutgoingSlot,gramIncomingSlot,gramCoordinateRightFactor,
      gramCoordinateFlipFactor,gramCoordinateLeftFactor,gramFactorSlot] at hv

 theorem terminalFactorSwap_old_gram (b : Fin 2↪F) (π : Equiv.Perm (Fin 2))
    (e : Fin n) (u : Fin 4) : terminalFactorSwap b π (.inr (e.castSucc,u))=.inr (e.castSucc,u):=by
  apply Equiv.Perm.viaEmbedding_apply_of_notMem
  rintro ⟨x,hx⟩
  cases x with
  | inl v=>cases hx
  | inr v=>
    have he:=congrArg (fun f : GramTraceFactor (n+1)=>f.1) (Sum.inr.inj hx)
    exact Fin.castSucc_ne_last e he.symm

private theorem terminalFourFactor_degree (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (x : Fin 2⊕Fin 2) : degree r (n+1) (terminalFourFactorEmbedding b x)=1:=by
  cases x with
  | inl u=>exact hb u
  | inr u=>rfl

 theorem terminalFactorSwap_degree (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (f : Factor F (n+1)) :
    degree r (n+1) (terminalFactorSwap b π f)=degree r (n+1) f:=by
  by_cases hf : f∈Set.range (terminalFourFactorEmbedding b)
  · obtain ⟨x,rfl⟩:=hf
    rw [show terminalFactorSwap b π (terminalFourFactorEmbedding b x)=
      terminalFourFactorEmbedding b (terminalCrossSwap π x) from
        Equiv.Perm.viaEmbedding_apply (terminalCrossSwap π) (terminalFourFactorEmbedding b) x]
    exact (terminalFourFactor_degree r b hb (terminalCrossSwap π x)).trans
      (terminalFourFactor_degree r b hb x).symm
  · rw [show terminalFactorSwap b π f=f from
      Equiv.Perm.viaEmbedding_apply_of_notMem (terminalCrossSwap π) (terminalFourFactorEmbedding b) f hf]

noncomputable def terminalFactorEquiv (b : Fin 2↪F) (π : Equiv.Perm (Fin 2)) :
    Factor F n⊕GramTraceFactor 1≃Factor F (n+1):=
  (factorEquiv (t:=1) (Fin.last n)).trans (terminalFactorSwap b π)

 theorem terminalFactorEquiv_boundary (b : Fin 2↪F) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    terminalFactorEquiv (n:=n) b π (.inl (.inl (b u)))=
      .inr (gramOutgoingSlot (Fin.last n) (π u)).1:=
  terminalFactorSwap_boundary b π u

 theorem terminalFactorEquiv_source_other (b : Fin 2↪F) (π : Equiv.Perm (Fin 2))
    (f : F) (hf : f∉Set.range b) : terminalFactorEquiv (n:=n) b π (.inl (.inl f))=.inl f:=
  terminalFactorSwap_source_other b π f hf

 theorem terminalFactorEquiv_old_gram (b : Fin 2↪F) (π : Equiv.Perm (Fin 2))
    (e : Fin n) (u : Fin 4) : terminalFactorEquiv b π (.inl (.inr (e,u)))=.inr (e.castSucc,u):=by
  change terminalFactorSwap b π (.inr (oldEdge (t:=1) (Fin.last n) e,u))=_
  have he : oldEdge (t:=1) (Fin.last n) e=e.castSucc:=by
    apply Fin.ext
    simp only [oldEdge,Fin.val_last,e.isLt,ite_true,Fin.val_castSucc]
  rw [he]
  exact terminalFactorSwap_old_gram b π e u

 theorem terminalFactorEquiv_new_outgoing (b : Fin 2↪F) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    terminalFactorEquiv (n:=n) b π (.inr (gramOutgoingSlot (0 : Fin 1) u).1)=.inl (b (π.symm u)):=by
  change terminalFactorSwap b π (.inr (gramOutgoingSlot (newEdge (t:=1) (Fin.last n) 0) u).1)=_
  have he : newEdge (t:=1) (Fin.last n) (0 : Fin 1)=Fin.last n:=by apply Fin.ext;rfl
  rw [he]
  exact terminalFactorSwap_left b π u

 theorem terminalFactorEquiv_new_incoming (b : Fin 2↪F) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    terminalFactorEquiv (n:=n) b π (.inr (gramIncomingSlot (0 : Fin 1) u).1)=
      .inr (gramIncomingSlot (Fin.last n) u).1:=by
  change terminalFactorSwap b π (.inr (gramIncomingSlot (newEdge (t:=1) (Fin.last n) 0) u).1)=_
  have he : newEdge (t:=1) (Fin.last n) (0 : Fin 1)=Fin.last n:=by apply Fin.ext;rfl
  rw [he]
  exact terminalFactorSwap_right b π u

 theorem terminalFactorEquiv_degree (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (f : Factor F n⊕GramTraceFactor 1) :
    degree r (n+1) (terminalFactorEquiv b π f)=Sum.elim (degree r n) (fun _=>1) f:=by
  change degree r (n+1) (terminalFactorSwap b π (factorEquiv (t:=1) (Fin.last n) f))=_
  rw [terminalFactorSwap_degree r b hb,factorEquiv_degree]

noncomputable def terminalSlotEquiv (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) :
    GlobalSlots (degree r n)⊕GramWickSlot 1≃GlobalSlots (degree r (n+1)):=
  (Equiv.sumSigmaDistrib (fun f : Factor F n⊕GramTraceFactor 1=>
    Fin (Sum.elim (degree r n) (fun _=>1) f))).symm.trans
      (Equiv.sigmaCongr (terminalFactorEquiv b π)
        (fun f=>finCongr (terminalFactorEquiv_degree r b hb π f).symm))

 theorem terminalSlotEquiv_factor (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (z : GlobalSlots (degree r n)⊕GramWickSlot 1) :
    (terminalSlotEquiv r b hb π z).1=terminalFactorEquiv b π (Sum.map Sigma.fst Sigma.fst z):=by
  cases z <;> rfl

private theorem terminalSlot_ext {r : F→ℕ} {k : ℕ} (z w : GlobalSlots (degree r k))
    (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w:=by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  change f=g at hf
  subst g
  have hu : u=v:=Fin.ext hv
  subst v
  rfl

def terminalBoundarySlot (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (k : ℕ) (u : Fin 2) : GlobalSlots (degree r k):=
  ⟨.inl (b u),⟨0,by change 0< r (b u);rw [hb];omega⟩⟩

 theorem terminalSlotEquiv_new_outgoing (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    terminalSlotEquiv (n:=n) r b hb π (.inr (gramOutgoingSlot (0 : Fin 1) u))=
      terminalBoundarySlot r b hb (n+1) (π.symm u):=by
  apply terminalSlot_ext
  · rw [terminalSlotEquiv_factor]
    change terminalFactorEquiv b π (.inr (gramOutgoingSlot (0 : Fin 1) u).1)=.inl (b (π.symm u))
    exact terminalFactorEquiv_new_outgoing b π u
  · rfl

 theorem terminalSlotEquiv_new_incoming (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    terminalSlotEquiv (n:=n) r b hb π (.inr (gramIncomingSlot (0 : Fin 1) u))=
      gramSlot r (gramIncomingSlot (Fin.last n) u):=by
  apply terminalSlot_ext
  · rw [terminalSlotEquiv_factor]
    change terminalFactorEquiv b π (.inr (gramIncomingSlot (0 : Fin 1) u).1)=
      .inr (gramIncomingSlot (Fin.last n) u).1
    exact terminalFactorEquiv_new_incoming b π u
  · rfl

end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_terminal_singleton_raw` -/

section

/-! Exact terminal original-factor surgery, including an empty shorter path.
The original boundary pair moves to the new Gram left pair; the new
local pair uses the retained boundary factors and Gram right pair.
Both inverse laws are actual original colored-mate identities. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
variable {F : Type} {n : ℕ}

noncomputable def terminalInsertedPerm (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) :
    Equiv.Perm (GlobalSlots (degree r (n+1))):=
  (terminalSlotEquiv r b hb π).symm.trans
    ((Equiv.sumCongr P.val gramOneLoopRawPairing.val).trans (terminalSlotEquiv r b hb π))

 theorem terminalInsertedPerm_old (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (z : GlobalSlots (degree r n)) :
    terminalInsertedPerm r b hb π P (terminalSlotEquiv r b hb π (.inl z))=
      terminalSlotEquiv r b hb π (.inl (P.val z)):=by
  simp only [terminalInsertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,
    Equiv.sumCongr_apply,Sum.map_inl]

 theorem terminalInsertedPerm_new (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (z : GramWickSlot 1) :
    terminalInsertedPerm r b hb π P (terminalSlotEquiv r b hb π (.inr z))=
      terminalSlotEquiv r b hb π (.inr (gramOneLoopRawPairing.val z)):=by
  simp only [terminalInsertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,
    Equiv.sumCongr_apply,Sum.map_inr]

noncomputable def terminalRawInsert (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) : RawPairing r (n+1):=by
  refine ⟨terminalInsertedPerm r b hb π P,?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩:=(terminalSlotEquiv r b hb π).surjective z
    cases x with
    | inl z=>rw [terminalInsertedPerm_old,terminalInsertedPerm_old,P.property.1]
    | inr z=>rw [terminalInsertedPerm_new,terminalInsertedPerm_new,gramOneLoopRawPairing.property.1]
  · intro z h
    obtain ⟨x,rfl⟩:=(terminalSlotEquiv r b hb π).surjective z
    cases x with
    | inl z=>
      rw [terminalInsertedPerm_old] at h
      have he:=(terminalSlotEquiv_factor r b hb π (.inl (P.val z))).symm.trans
        (h.trans (terminalSlotEquiv_factor r b hb π (.inl z)))
      exact P.property.2 z (Sum.inl.inj ((terminalFactorEquiv b π).injective he))
    | inr z=>
      rw [terminalInsertedPerm_new] at h
      have he:=(terminalSlotEquiv_factor r b hb π (.inr (gramOneLoopRawPairing.val z))).symm.trans
        (h.trans (terminalSlotEquiv_factor r b hb π (.inr z)))
      exact gramOneLoopRawPairing.property.2 z (Sum.inr.inj ((terminalFactorEquiv b π).injective he))

 theorem terminalRawInsert_old (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (z : GlobalSlots (degree r n)) :
    (terminalRawInsert r b hb π P).val (terminalSlotEquiv r b hb π (.inl z))=
      terminalSlotEquiv r b hb π (.inl (P.val z)):=terminalInsertedPerm_old r b hb π P z

 theorem terminalRawInsert_new (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (z : GramWickSlot 1) :
    (terminalRawInsert r b hb π P).val (terminalSlotEquiv r b hb π (.inr z))=
      terminalSlotEquiv r b hb π (.inr (gramOneLoopRawPairing.val z)):=terminalInsertedPerm_new r b hb π P z

 theorem terminalRawInsert_boundary (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (u : Fin 2) :
    (terminalRawInsert r b hb π P).val (terminalBoundarySlot r b hb (n+1) u)=
      gramSlot r (gramIncomingSlot (Fin.last n) (π u)):=by
  have h:=terminalSlotEquiv_new_outgoing (n:=n) r b hb π (π u)
  rw [Equiv.symm_apply_apply] at h
  rw [←h,terminalRawInsert_new,gramOneLoopRawPairing_outgoing,terminalSlotEquiv_new_incoming]

 theorem terminalRawInsert_joint_injective (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1) :
    Function.Injective (fun x : Equiv.Perm (Fin 2)×RawPairing r n=>terminalRawInsert r b hb x.1 x.2):=by
  intro x y h
  have hπ : x.1=y.1:=by
    apply Equiv.ext
    intro u
    have he:=congrArg (fun Q : RawPairing r (n+1)=>Q.val (terminalBoundarySlot r b hb (n+1) u)) h
    rw [terminalRawInsert_boundary,terminalRawInsert_boundary] at he
    have hv:=congrArg (fun z : GlobalSlots (degree r (n+1))=>
      match z.1 with | .inl _=>(0 : Fin 2) | .inr f=>(gramFactorCoordinate f).2) he
    change (gramFactorCoordinate (gramIncomingSlot (Fin.last n) (x.1 u)).1).2=
      (gramFactorCoordinate (gramIncomingSlot (Fin.last n) (y.1 u)).1).2 at hv
    rw [gramIncomingSlot_coordinate,gramIncomingSlot_coordinate] at hv
    exact hv
  have hP : x.2=y.2:=by
    apply Wick.Pairing.ext
    intro z
    have he:=congrArg (fun Q : RawPairing r (n+1)=>Q.val (terminalSlotEquiv r b hb x.1 (.inl z))) h
    rw [terminalRawInsert_old,hπ,terminalRawInsert_old] at he
    exact Sum.inl.inj ((terminalSlotEquiv r b hb y.1).injective he)
  exact Prod.ext hπ hP

section Restriction
variable (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1) (π : Equiv.Perm (Fin 2)) (Q : RawPairing r (n+1))
  (hnew : ∀z : GramWickSlot 1,Q.val (terminalSlotEquiv r b hb π (.inr z))=
    terminalSlotEquiv r b hb π (.inr (gramOneLoopRawPairing.val z)))

include hnew in
private theorem terminalOldMate_exists (z : GlobalSlots (degree r n)) :
    ∃y : GlobalSlots (degree r n),Q.val (terminalSlotEquiv r b hb π (.inl z))=
      terminalSlotEquiv r b hb π (.inl y):=by
  obtain ⟨x,hx⟩:=(terminalSlotEquiv r b hb π).surjective (Q.val (terminalSlotEquiv r b hb π (.inl z)))
  cases x with
  | inl y=>exact ⟨y,hx.symm⟩
  | inr y=>
    have he : terminalSlotEquiv r b hb π (.inr (gramOneLoopRawPairing.val y))=
        terminalSlotEquiv r b hb π (.inl z):=
      (hnew y).symm.trans ((congrArg Q.val hx).trans (Q.property.1 _))
    have hh:=(terminalSlotEquiv r b hb π).injective he
    cases hh

private noncomputable def terminalOldMate (z : GlobalSlots (degree r n)) : GlobalSlots (degree r n):=
  Classical.choose (terminalOldMate_exists r b hb π Q hnew z)

private theorem terminalOldMate_spec (z : GlobalSlots (degree r n)) :
    Q.val (terminalSlotEquiv r b hb π (.inl z))=
      terminalSlotEquiv r b hb π (.inl (terminalOldMate r b hb π Q hnew z)):=
  Classical.choose_spec (terminalOldMate_exists r b hb π Q hnew z)

private theorem terminalOldMate_involutive : Function.Involutive (terminalOldMate r b hb π Q hnew):=by
  intro z
  have he : terminalSlotEquiv r b hb π (.inl (terminalOldMate r b hb π Q hnew
      (terminalOldMate r b hb π Q hnew z)))=terminalSlotEquiv r b hb π (.inl z):=
    (terminalOldMate_spec r b hb π Q hnew _).symm.trans
      ((congrArg Q.val (terminalOldMate_spec r b hb π Q hnew z)).symm.trans (Q.property.1 _))
  exact Sum.inl.inj ((terminalSlotEquiv r b hb π).injective he)

noncomputable def terminalRestrictedRaw : RawPairing r n:=by
  let E : Equiv.Perm (GlobalSlots (degree r n)):={
    toFun:=terminalOldMate r b hb π Q hnew
    invFun:=terminalOldMate r b hb π Q hnew
    left_inv:=terminalOldMate_involutive r b hb π Q hnew
    right_inv:=terminalOldMate_involutive r b hb π Q hnew }
  refine ⟨E,terminalOldMate_involutive r b hb π Q hnew,?_⟩
  intro z hz
  apply Q.property.2 (terminalSlotEquiv r b hb π (.inl z))
  calc
    (Q.val (terminalSlotEquiv r b hb π (.inl z))).1=
        (terminalSlotEquiv r b hb π (.inl (terminalOldMate r b hb π Q hnew z))).1:=
      congrArg Sigma.fst (terminalOldMate_spec r b hb π Q hnew z)
    _=terminalFactorEquiv b π (.inl (terminalOldMate r b hb π Q hnew z).1):=
      terminalSlotEquiv_factor r b hb π _
    _=terminalFactorEquiv b π (.inl z.1):=congrArg (fun f=>terminalFactorEquiv b π (.inl f)) hz
    _=(terminalSlotEquiv r b hb π (.inl z)).1:=(terminalSlotEquiv_factor r b hb π (.inl z)).symm

 theorem terminalRestrictedRaw_mate (z : GlobalSlots (degree r n)) :
    Q.val (terminalSlotEquiv r b hb π (.inl z))=
      terminalSlotEquiv r b hb π (.inl ((terminalRestrictedRaw r b hb π Q hnew).val z)):=
  terminalOldMate_spec r b hb π Q hnew z

 theorem terminalRestrictedRaw_rebuild :
    terminalRawInsert r b hb π (terminalRestrictedRaw r b hb π Q hnew)=Q:=by
  apply Wick.Pairing.ext
  intro z
  obtain ⟨x,rfl⟩:=(terminalSlotEquiv r b hb π).surjective z
  cases x with
  | inl z=>exact (terminalRawInsert_old r b hb π _ z).trans (terminalRestrictedRaw_mate r b hb π Q hnew z).symm
  | inr z=>exact (terminalRawInsert_new r b hb π _ z).trans (hnew z).symm
end Restriction

 theorem terminalRestrictedRaw_insert (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) :
    terminalRestrictedRaw r b hb π (terminalRawInsert r b hb π P) (terminalRawInsert_new r b hb π P)=P:=by
  apply Wick.Pairing.ext
  intro z
  have h:=terminalRestrictedRaw_mate r b hb π (terminalRawInsert r b hb π P)
    (terminalRawInsert_new r b hb π P) z
  rw [terminalRawInsert_old] at h
  exact Sum.inl.inj ((terminalSlotEquiv r b hb π).injective h.symm)

end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_terminal_singleton_circles` -/

section

/-! Terminal singleton coordinate collapse onto the original boundary
pair. Retained circle points, including empty output circles, remain
literal; the new Gram pair carries exactly the true source-boundary
coordinates. The chart includes an empty shorter walk. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
open VerticalRootPairGramWick.FreeInterval
variable {F C : Type} {n : ℕ}

noncomputable def terminalCircleSection (C : Type) (n : ℕ) (x : PhysicalCircle C n) : PhysicalCircle C (n+1):=
  circleEquiv (t:=1) (Fin.last n) (.inl x)

noncomputable def terminalCircleCollapse (fc : F→ C) (b : Fin 2↪F) (π : Equiv.Perm (Fin 2))
    (x : PhysicalCircle C (n+1)) : PhysicalCircle C n:=
  match (circleEquiv (t:=1) (Fin.last n)).symm x with
  | .inl x=>x
  | .inr x=>.inl (fc (b (π.symm x.2)))

 theorem terminalCircleCollapse_section (fc : F→ C) (b : Fin 2↪F) (π : Equiv.Perm (Fin 2))
    (x : PhysicalCircle C n) : terminalCircleCollapse fc b π (terminalCircleSection C n x)=x:=by
  simp only [terminalCircleCollapse,terminalCircleSection,Equiv.symm_apply_apply]

 theorem terminalCircleSection_source (c : C) : terminalCircleSection C n (.inl c)=.inl c:=rfl

private theorem terminalCircle_oldEdge (e : Fin n) : oldEdge (t:=1) (Fin.last n) e=e.castSucc:=by
  apply Fin.ext
  simp only [oldEdge,Fin.val_last,e.isLt,ite_true,Fin.val_castSucc]

private theorem terminalCircle_newEdge : newEdge (t:=1) (Fin.last n) (0 : Fin 1)=Fin.last n:=by
  apply Fin.ext
  rfl

 theorem terminalCircleSection_gram (e : Fin n) (u : Fin 2) :
    terminalCircleSection C n (.inr (e,u))=.inr (e.castSucc,u):=by
  change Sum.inr (oldEdge (t:=1) (Fin.last n) e,u)=_
  rw [terminalCircle_oldEdge]

 theorem terminalCircleCollapse_source (fc : F→ C) (b : Fin 2↪F) (π : Equiv.Perm (Fin 2)) (c : C) :
    terminalCircleCollapse (n:=n) fc b π (.inl c)=.inl c:=by
  rw [←terminalCircleSection_source (n:=n) c,terminalCircleCollapse_section]

 theorem terminalCircleCollapse_old (fc : F→ C) (b : Fin 2↪F) (π : Equiv.Perm (Fin 2))
    (e : Fin n) (u : Fin 2) : terminalCircleCollapse fc b π (.inr (e.castSucc,u))=.inr (e,u):=by
  rw [←terminalCircleSection_gram e u,terminalCircleCollapse_section]

 theorem terminalCircleCollapse_new (fc : F→ C) (b : Fin 2↪F) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    terminalCircleCollapse (n:=n) fc b π (.inr (Fin.last n,u))=.inl (fc (b (π.symm u))):=by
  have h:=circleEquiv_new (C:=C) (t:=1) (Fin.last n) (0 : Fin 1) u
  rw [terminalCircle_newEdge] at h
  rw [←h]
  simp only [terminalCircleCollapse,Equiv.symm_apply_apply]

private theorem terminalFactorCircle_outgoing (fc : F→ C) {k : ℕ} (e : Fin k) (u : Fin 2) :
    factorCircle fc k (.inr (gramOutgoingSlot e u).1)=.inr (e,u):=by fin_cases u <;> rfl

private theorem terminalFactorCircle_incoming (fc : F→ C) {k : ℕ} (e : Fin k) (u : Fin 2) :
    factorCircle fc k (.inr (gramIncomingSlot e u).1)=.inr (e,u):=by
  fin_cases u <;> norm_num [factorCircle,gramIncomingSlot,gramCoordinateRightFactor,
    gramCoordinateFlipFactor,gramCoordinateLeftFactor,gramFactorSlot]

 theorem terminalFactorCircle_old_collapse (fc : F→ C) (b : Fin 2↪F) (π : Equiv.Perm (Fin 2))
    (f : Factor F n) :
    terminalCircleCollapse fc b π (factorCircle fc (n+1) (terminalFactorEquiv b π (.inl f)))=
      factorCircle fc n f:=by
  cases f with
  | inl f=>
    by_cases hf : f∈Set.range b
    · obtain ⟨u,rfl⟩:=hf
      rw [terminalFactorEquiv_boundary,terminalFactorCircle_outgoing,terminalCircleCollapse_new,
        Equiv.symm_apply_apply]
      rfl
    · rw [terminalFactorEquiv_source_other b π f hf]
      exact terminalCircleCollapse_source fc b π (fc f)
  | inr f=>
    rcases f with ⟨e,u⟩
    rw [terminalFactorEquiv_old_gram]
    fin_cases u
    · exact terminalCircleCollapse_old fc b π e 0
    · exact terminalCircleCollapse_old fc b π e 1
    · exact terminalCircleCollapse_old fc b π e 0
    · exact terminalCircleCollapse_old fc b π e 1

 theorem terminalSlotCircle_old_collapse (r : F→ℕ) (fc : F→ C) (b : Fin 2↪F)
    (hb : ∀u,r (b u)=1) (π : Equiv.Perm (Fin 2)) (z : GlobalSlots (degree r n)) :
    terminalCircleCollapse fc b π (factorCircle fc (n+1) (terminalSlotEquiv r b hb π (.inl z)).1)=
      factorCircle fc n z.1:=by
  rw [terminalSlotEquiv_factor]
  change terminalCircleCollapse fc b π (factorCircle fc (n+1) (terminalFactorEquiv b π (.inl z.1)))=_
  exact terminalFactorCircle_old_collapse fc b π z.1

 theorem terminalSlotCircle_new_collapse (r : F→ℕ) (fc : F→ C) (b : Fin 2↪F)
    (hb : ∀u,r (b u)=1) (π : Equiv.Perm (Fin 2)) (z : GramWickSlot 1) :
    terminalCircleCollapse fc b π (factorCircle fc (n+1) (terminalSlotEquiv r b hb π (.inr z)).1)=
      .inl (fc (b (π.symm (gramFactorCoordinate z.1).2))):=by
  obtain ⟨⟨⟨e,s⟩,u⟩,rfl⟩:=(gramEndpointSlotEquiv 1).surjective z
  fin_cases e
  fin_cases s
  · change terminalCircleCollapse fc b π
      (factorCircle fc (n+1) (terminalSlotEquiv r b hb π (.inr (gramOutgoingSlot 0 u))).1)=
        .inl (fc (b (π.symm (gramFactorCoordinate (gramOutgoingSlot (0 : Fin 1) u).1).2)))
    rw [terminalSlotEquiv_new_outgoing]
    change terminalCircleCollapse fc b π (.inl (fc (b (π.symm u))))=_
    rw [terminalCircleCollapse_source,gramOutgoingSlot_coordinate]
  · change terminalCircleCollapse fc b π
      (factorCircle fc (n+1) (terminalSlotEquiv r b hb π (.inr (gramIncomingSlot 0 u))).1)=
        .inl (fc (b (π.symm (gramFactorCoordinate (gramIncomingSlot (0 : Fin 1) u).1).2)))
    rw [terminalSlotEquiv_new_incoming]
    change terminalCircleCollapse fc b π (factorCircle fc (n+1) (.inr (gramIncomingSlot (Fin.last n) u).1))=_
    rw [terminalFactorCircle_incoming,terminalCircleCollapse_new,gramIncomingSlot_coordinate]

 theorem terminalCircle_new_join (r : F→ℕ) (fc : F→ C) (U : Setoid C) (b : Fin 2↪F)
    (hb : ∀u,r (b u)=1) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (u : Fin 2) :
    (circleSetoid r fc (n+1) U (terminalRawInsert r b hb π P)).r
      (terminalCircleSection C n (.inl (fc (b (π.symm u))))) (.inr (Fin.last n,u)):=by
  have h:=circleSetoid_mate r fc (n+1) U (terminalRawInsert r b hb π P)
    (terminalBoundarySlot r b hb (n+1) (π.symm u))
  rw [terminalRawInsert_boundary,Equiv.apply_symm_apply] at h
  change (circleSetoid r fc (n+1) U (terminalRawInsert r b hb π P)).r
    (factorCircle fc (n+1) (.inr (gramIncomingSlot (Fin.last n) u).1)) (.inl (fc (b (π.symm u)))) at h
  rw [terminalFactorCircle_incoming] at h
  rw [terminalCircleSection_source]
  exact (circleSetoid r fc (n+1) U (terminalRawInsert r b hb π P)).symm h

 theorem terminalCircleCollapse_section_related (r : F→ℕ) (fc : F→ C) (U : Setoid C) (b : Fin 2↪F)
    (hb : ∀u,r (b u)=1) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (x : PhysicalCircle C (n+1)) :
    (circleSetoid r fc (n+1) U (terminalRawInsert r b hb π P)).r
      (terminalCircleSection C n (terminalCircleCollapse fc b π x)) x:=by
  obtain ⟨x,rfl⟩:=(circleEquiv (C:=C) (t:=1) (Fin.last n)).surjective x
  cases x with
  | inl x=>
    change (circleSetoid r fc (n+1) U (terminalRawInsert r b hb π P)).r
      (terminalCircleSection C n (terminalCircleCollapse fc b π (terminalCircleSection C n x)))
      (terminalCircleSection C n x)
    rw [terminalCircleCollapse_section]
  | inr x=>
    rcases x with ⟨e,u⟩
    have he : e=0:=Subsingleton.elim _ _
    subst e
    rw [circleEquiv_new,terminalCircle_newEdge,terminalCircleCollapse_new]
    exact terminalCircle_new_join r fc U b hb π P u

end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_terminal_singleton_circle_kernel` -/

section

/-! Every generated circle class, including isolated retained circles,
is preserved by the true terminal subdivision. Original mate generators
and any fixed retained relation both enter the two-way kernel proof. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
variable {F C : Type} {n : ℕ}

theorem terminalLocalRaw_coordinate (z : GramWickSlot 1) :
    gramFactorCoordinate (gramOneLoopRawPairing.val z).1=gramFactorCoordinate z.1:=by
  obtain ⟨⟨⟨e,s⟩,u⟩,rfl⟩:=(gramEndpointSlotEquiv 1).surjective z
  have he : e=0:=Subsingleton.elim _ _
  subst e
  fin_cases s
  · change gramFactorCoordinate (gramOneLoopRawPairing.val (gramOutgoingSlot (0 : Fin 1) u)).1=
      gramFactorCoordinate (gramOutgoingSlot (0 : Fin 1) u).1
    rw [gramOneLoopRawPairing_outgoing,gramIncomingSlot_coordinate,gramOutgoingSlot_coordinate]
  · change gramFactorCoordinate (gramOneLoopRawPairing.val (gramIncomingSlot (0 : Fin 1) u)).1=
      gramFactorCoordinate (gramIncomingSlot (0 : Fin 1) u).1
    rw [gramOneLoopRawPairing_incoming,gramIncomingSlot_coordinate,gramOutgoingSlot_coordinate]

section Kernel
variable (r : F→ℕ) (c : F→ C) (U : Setoid C) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
  (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)

noncomputable def terminalCircleLabel (v : PhysicalCircle C (n+1)) : Quotient (circleSetoid r c n U P):=
  Quotient.mk _ (terminalCircleCollapse c b π v)

 theorem terminalCircleLabel_old (v : PhysicalCircle C n) :
    terminalCircleLabel r c U b π P (terminalCircleSection C n v)=Quotient.mk _ v:=by
  rw [terminalCircleLabel,terminalCircleCollapse_section]

 theorem terminalCircleSetoid_le_label : circleSetoid r c (n+1) U (terminalRawInsert r b hb π P)≤
    Setoid.ker (terminalCircleLabel r c U b π P):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    obtain ⟨v,rfl⟩:=(terminalSlotEquiv r b hb π).surjective z
    cases v with
    | inl z=>
      change Quotient.mk _ (terminalCircleCollapse c b π
        (factorCircle c (n+1) ((terminalRawInsert r b hb π P).val (terminalSlotEquiv r b hb π (.inl z))).1))=_
      rw [terminalRawInsert_old,terminalSlotCircle_old_collapse r c b hb π]
      change Quotient.mk _ (factorCircle c n (P.val z).1)=
        Quotient.mk _ (terminalCircleCollapse c b π (factorCircle c (n+1) (terminalSlotEquiv r b hb π (.inl z)).1))
      rw [terminalSlotCircle_old_collapse r c b hb π]
      exact Quotient.sound (circleSetoid_mate r c n U P z)
    | inr z=>
      change Quotient.mk _ (terminalCircleCollapse c b π
        (factorCircle c (n+1) ((terminalRawInsert r b hb π P).val (terminalSlotEquiv r b hb π (.inr z))).1))=_
      rw [terminalRawInsert_new,terminalSlotCircle_new_collapse r c b hb π]
      change Quotient.mk _ (Sum.inl (c (b (π.symm (gramFactorCoordinate (gramOneLoopRawPairing.val z).1).2))))=
        Quotient.mk _ (terminalCircleCollapse c b π (factorCircle c (n+1) (terminalSlotEquiv r b hb π (.inr z)).1))
      rw [terminalSlotCircle_new_collapse r c b hb π,terminalLocalRaw_coordinate]
  | retained x y h=>
    change Quotient.mk _ (terminalCircleCollapse c b π (.inl x))=
      Quotient.mk _ (terminalCircleCollapse c b π (.inl y))
    rw [terminalCircleCollapse_source,terminalCircleCollapse_source]
    exact Quotient.sound (circleSetoid_retained r c n U P x y h)

 theorem terminalCircleSetoid_old_lift : circleSetoid r c n U P≤
    Setoid.comap (terminalCircleSection C n) (circleSetoid r c (n+1) U (terminalRawInsert r b hb π P)):=by
  let G:=circleSetoid r c (n+1) U (terminalRawInsert r b hb π P)
  have hat (z : GlobalSlots (degree r n)) : G.r
      (terminalCircleSection C n (factorCircle c n z.1))
      (factorCircle c (n+1) (terminalSlotEquiv r b hb π (.inl z)).1):=by
    have h:=terminalCircleCollapse_section_related r c U b hb π P
      (factorCircle c (n+1) (terminalSlotEquiv r b hb π (.inl z)).1)
    rw [terminalSlotCircle_old_collapse r c b hb π] at h
    exact h
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have h:=circleSetoid_mate r c (n+1) U (terminalRawInsert r b hb π P)
      (terminalSlotEquiv r b hb π (.inl z))
    rw [terminalRawInsert_old] at h
    exact G.trans (hat (P.val z)) (G.trans h (G.symm (hat z)))
  | retained x y h=>
    change G.r (terminalCircleSection C n (.inl x)) (terminalCircleSection C n (.inl y))
    rw [terminalCircleSection_source,terminalCircleSection_source]
    exact circleSetoid_retained r c (n+1) U (terminalRawInsert r b hb π P) x y h

 theorem terminalCircleLabel_kernel_le : Setoid.ker (terminalCircleLabel r c U b π P)≤
    circleSetoid r c (n+1) U (terminalRawInsert r b hb π P):=by
  intro x y h
  let G:=circleSetoid r c (n+1) U (terminalRawInsert r b hb π P)
  exact G.trans (G.symm (terminalCircleCollapse_section_related r c U b hb π P x))
    (G.trans (terminalCircleSetoid_old_lift r c U b hb π P (Quotient.exact h))
      (terminalCircleCollapse_section_related r c U b hb π P y))

noncomputable def terminalCircleQuotientMap :
    Quotient (circleSetoid r c (n+1) U (terminalRawInsert r b hb π P))→ Quotient (circleSetoid r c n U P):=
  Quotient.lift (terminalCircleLabel r c U b π P)
    (fun _ _ h=>terminalCircleSetoid_le_label r c U b hb π P h)

noncomputable def terminalCircleQuotientEquiv :
    Quotient (circleSetoid r c (n+1) U (terminalRawInsert r b hb π P))≃Quotient (circleSetoid r c n U P):=by
  apply Equiv.ofBijective (terminalCircleQuotientMap r c U b hb π P)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x=>
      induction y using Quotient.inductionOn with
      | h y=>intro h;exact Quotient.sound (terminalCircleLabel_kernel_le r c U b hb π P h)
  · intro x
    induction x using Quotient.inductionOn with
    | h x=>exact ⟨Quotient.mk _ (terminalCircleSection C n x),terminalCircleLabel_old r c U b π P x⟩

 theorem terminalCircleQuotient_card :
    Nat.card (Quotient (circleSetoid r c (n+1) U (terminalRawInsert r b hb π P)))=
      Nat.card (Quotient (circleSetoid r c n U P)):=
  Nat.card_congr (terminalCircleQuotientEquiv r c U b hb π P)
end Kernel
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_singleton_circle_kernel` -/

section

/-! Every generated circle class, including isolated retained circles,
is preserved by the true singleton subdivision. Original mate generators
and any fixed retained relation both enter the two-way kernel proof. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
variable {F C : Type} {n : ℕ}

section Kernel
variable (r : F→ℕ) (c : F→ C) (U : Setoid C) (e : Fin n)
  (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)

noncomputable def singletonCircleLabel (v : PhysicalCircle C (n+1)) : Quotient (circleSetoid r c n U P):=
  Quotient.mk _ (singletonCircleCollapse e π v)

 theorem singletonCircleLabel_old (v : PhysicalCircle C n) :
    singletonCircleLabel r c U e π P (singletonCircleSection e v)=Quotient.mk _ v:=by
  rw [singletonCircleLabel,singletonCircleCollapse_section]

 theorem singletonCircleSetoid_le_label : circleSetoid r c (n+1) U (singletonRawInsert r e π P)≤
    Setoid.ker (singletonCircleLabel r c U e π P):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    obtain ⟨v,rfl⟩:=(singletonSlotEquiv r e π).surjective z
    cases v with
    | inl z=>
      change Quotient.mk _ (singletonCircleCollapse e π
        (factorCircle c (n+1) ((singletonRawInsert r e π P).val (singletonSlotEquiv r e π (.inl z))).1))=_
      rw [singletonRawInsert_old,singletonSlotCircle_old_collapse]
      change Quotient.mk _ (factorCircle c n (P.val z).1)=
        Quotient.mk _ (singletonCircleCollapse e π (factorCircle c (n+1) (singletonSlotEquiv r e π (.inl z)).1))
      rw [singletonSlotCircle_old_collapse]
      exact Quotient.sound (circleSetoid_mate r c n U P z)
    | inr z=>
      change Quotient.mk _ (singletonCircleCollapse e π
        (factorCircle c (n+1) ((singletonRawInsert r e π P).val (singletonSlotEquiv r e π (.inr z))).1))=_
      rw [singletonRawInsert_new,singletonSlotCircle_new_collapse]
      change Quotient.mk _ (Sum.inr (e,(gramFactorCoordinate (gramOneLoopRawPairing.val z).1).2))=
        Quotient.mk _ (singletonCircleCollapse e π (factorCircle c (n+1) (singletonSlotEquiv r e π (.inr z)).1))
      rw [singletonSlotCircle_new_collapse,terminalLocalRaw_coordinate]
  | retained x y h=>
    change Quotient.mk _ (singletonCircleCollapse e π (.inl x))=
      Quotient.mk _ (singletonCircleCollapse e π (.inl y))
    rw [singletonCircleCollapse_source,singletonCircleCollapse_source]
    exact Quotient.sound (circleSetoid_retained r c n U P x y h)

 theorem singletonCircleSetoid_old_lift : circleSetoid r c n U P≤
    Setoid.comap (singletonCircleSection e) (circleSetoid r c (n+1) U (singletonRawInsert r e π P)):=by
  let G:=circleSetoid r c (n+1) U (singletonRawInsert r e π P)
  have hat (z : GlobalSlots (degree r n)) : G.r
      (singletonCircleSection e (factorCircle c n z.1))
      (factorCircle c (n+1) (singletonSlotEquiv r e π (.inl z)).1):=by
    have h:=singletonCircleCollapse_section_related r c U e π P
      (factorCircle c (n+1) (singletonSlotEquiv r e π (.inl z)).1)
    rw [singletonSlotCircle_old_collapse] at h
    exact h
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have h:=circleSetoid_mate r c (n+1) U (singletonRawInsert r e π P)
      (singletonSlotEquiv r e π (.inl z))
    rw [singletonRawInsert_old] at h
    exact G.trans (hat (P.val z)) (G.trans h (G.symm (hat z)))
  | retained x y h=>
    change G.r (singletonCircleSection e (.inl x)) (singletonCircleSection e (.inl y))
    rw [singletonCircleSection_source,singletonCircleSection_source]
    exact circleSetoid_retained r c (n+1) U (singletonRawInsert r e π P) x y h

 theorem singletonCircleLabel_kernel_le : Setoid.ker (singletonCircleLabel r c U e π P)≤
    circleSetoid r c (n+1) U (singletonRawInsert r e π P):=by
  intro x y h
  let G:=circleSetoid r c (n+1) U (singletonRawInsert r e π P)
  exact G.trans (G.symm (singletonCircleCollapse_section_related r c U e π P x))
    (G.trans (singletonCircleSetoid_old_lift r c U e π P (Quotient.exact h))
      (singletonCircleCollapse_section_related r c U e π P y))

noncomputable def singletonCircleQuotientMap :
    Quotient (circleSetoid r c (n+1) U (singletonRawInsert r e π P))→ Quotient (circleSetoid r c n U P):=
  Quotient.lift (singletonCircleLabel r c U e π P)
    (fun _ _ h=>singletonCircleSetoid_le_label r c U e π P h)

noncomputable def singletonCircleQuotientEquiv :
    Quotient (circleSetoid r c (n+1) U (singletonRawInsert r e π P))≃Quotient (circleSetoid r c n U P):=by
  apply Equiv.ofBijective (singletonCircleQuotientMap r c U e π P)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x=>
      induction y using Quotient.inductionOn with
      | h y=>intro h;exact Quotient.sound (singletonCircleLabel_kernel_le r c U e π P h)
  · intro x
    induction x using Quotient.inductionOn with
    | h x=>exact ⟨Quotient.mk _ (singletonCircleSection e x),singletonCircleLabel_old r c U e π P x⟩

 theorem singletonCircleQuotient_card :
    Nat.card (Quotient (circleSetoid r c (n+1) U (singletonRawInsert r e π P)))=
      Nat.card (Quotient (circleSetoid r c n U P)):=
  Nat.card_congr (singletonCircleQuotientEquiv r c U e π P)
end Kernel
end EllipsoidFitting.Graph.StationaryGramSource

end
