import graph.stationary.source
import graph.offdiag.gram.fresh.sample

/-!
# Source singleton

This module collects the following parts, each in its own section:

- `source_singleton_slots`: Literal internal subdivision of one stationary-source Gram edge. Every retained source factor is unchanged. Only the two adjacent incoming half-edges are exchanged; the new edge carries one actual two
- `source_singleton_raw`: Exact original raw insertion and restriction for one interior singleton. The lower word may be dirty and its stationary factors are unrestricted. Both inverse laws use actual colored mates on the lite
- `source_singleton_rows`: The actual original row chart of an internal singleton subdivision. All stationary attachments, including both boundary ends, are transported by the literal old-row injection. The inserted four slots 
- `source_singleton_circles`: Physical circle collapse for a real internal singleton. The new edge pair is identified with the old selected pair using its recovered orientation; every stationary circle remains literal.
- `source_singleton_row_kernel`: The generated upper row quotient is genuinely the lower quotient plus one singleton. Both inclusions of the kernel identity are proved from the original retained and local Gaussian mates.
-/

/-! ## `source_singleton_slots` -/

section

/-! Literal internal subdivision of one stationary-source Gram edge.
Every retained source factor is unchanged. Only the two adjacent incoming
half-edges are exchanged; the new edge carries one actual two-port
orientation. The four remaining factors are exactly the new interior row.
This chart does not assert that a source-boundary row is an interior row. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
open VerticalRootPairGramWick.FreeInterval
variable {F : Type} {n : ℕ}

noncomputable def singletonEndpointFactorEquiv (k : ℕ) :
    ((Fin k×Fin 2)×Fin 2)≃GramTraceFactor k:=
  (gramEndpointSlotEquiv k).trans (gramFreshFactorSlotEquiv k).symm

private def singletonIncomingSwitch (e : Fin n) :
    Equiv.Perm ((Fin (n+1)×Fin 2)×Fin 2) where
  toFun x:=((if x.1.2=0 then x.1.1 else Equiv.swap e.castSucc e.succ x.1.1,x.1.2),x.2)
  invFun x:=((if x.1.2=0 then x.1.1 else Equiv.swap e.castSucc e.succ x.1.1,x.1.2),x.2)
  left_inv x:=by rcases x with ⟨⟨a,s⟩,u⟩;by_cases hs : s=0 <;> simp [hs]
  right_inv x:=by rcases x with ⟨⟨a,s⟩,u⟩;by_cases hs : s=0 <;> simp [hs]

private def singletonPortSwitch (e : Fin n) (π : Equiv.Perm (Fin 2)) :
    Equiv.Perm ((Fin (n+1)×Fin 2)×Fin 2) where
  toFun x:=(x.1,if x.1.1=e.succ then π x.2 else x.2)
  invFun x:=(x.1,if x.1.1=e.succ then π.symm x.2 else x.2)
  left_inv x:=by by_cases h : x.1.1=e.succ <;> simp [h]
  right_inv x:=by by_cases h : x.1.1=e.succ <;> simp [h]

noncomputable def singletonFactorSwitch (e : Fin n) (π : Equiv.Perm (Fin 2)) :
    Equiv.Perm (GramTraceFactor (n+1)):=
  (singletonEndpointFactorEquiv (n+1)).symm.trans
    ((singletonIncomingSwitch e).trans
      ((singletonPortSwitch e π).trans (singletonEndpointFactorEquiv (n+1))))

 theorem singletonFactorSwitch_endpoint (e : Fin n) (π : Equiv.Perm (Fin 2))
    (a : Fin (n+1)) (s u : Fin 2) :
    singletonFactorSwitch e π (gramEndpointSlot (a,s) u).1=
      (gramEndpointSlot ((if s=0 then a else Equiv.swap e.castSucc e.succ a),s)
        (if (if s=0 then a else Equiv.swap e.castSucc e.succ a)=e.succ then π u else u)).1:=by
  change singletonEndpointFactorEquiv (n+1) ((singletonPortSwitch e π)
    ((singletonIncomingSwitch e) ((singletonEndpointFactorEquiv (n+1)).symm
      (singletonEndpointFactorEquiv (n+1) ((a,s),u)))))=_
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def singletonFactorEquiv (e : Fin n) (π : Equiv.Perm (Fin 2)) :
    Factor F n ⊕ GramTraceFactor 1 ≃ Factor F (n+1):=
  (factorEquiv (t:=1) e.succ).trans
    (Equiv.sumCongr (Equiv.refl F) (singletonFactorSwitch e π))

 theorem singletonFactorEquiv_source (e : Fin n) (π : Equiv.Perm (Fin 2)) (f : F) :
    singletonFactorEquiv e π (.inl (.inl f))=.inl f:=rfl

 theorem singletonFactorEquiv_degree (r : F→ℕ) (e : Fin n) (π : Equiv.Perm (Fin 2))
    (f : Factor F n ⊕ GramTraceFactor 1) :
    degree r (n+1) (singletonFactorEquiv e π f)=Sum.elim (degree r n) (fun _=>1) f:=by
  cases f with
  | inl f=>cases f <;> rfl
  | inr f=>rfl

noncomputable def singletonSlotEquiv (r : F→ℕ) (e : Fin n) (π : Equiv.Perm (Fin 2)) :
    GlobalSlots (degree r n) ⊕ GramWickSlot 1 ≃ GlobalSlots (degree r (n+1)):=
  (Equiv.sumSigmaDistrib (fun f : Factor F n ⊕ GramTraceFactor 1 =>
    Fin (Sum.elim (degree r n) (fun _=>1) f))).symm.trans
      (Equiv.sigmaCongr (singletonFactorEquiv e π)
        (fun f=>finCongr (singletonFactorEquiv_degree r e π f).symm))

 theorem singletonSlotEquiv_factor (r : F→ℕ) (e : Fin n) (π : Equiv.Perm (Fin 2))
    (z : GlobalSlots (degree r n) ⊕ GramWickSlot 1) :
    (singletonSlotEquiv r e π z).1=singletonFactorEquiv e π (Sum.map Sigma.fst Sigma.fst z):=by
  cases z <;> rfl

 theorem singletonSlotEquiv_source (r : F→ℕ) (e : Fin n) (π : Equiv.Perm (Fin 2))
    (f : F) (u : Fin (r f)) :
    singletonSlotEquiv r e π (.inl ⟨.inl f,u⟩)=⟨.inl f,u⟩:=rfl

def gramSlot (r : F→ℕ) {k : ℕ} (z : GramWickSlot k) : GlobalSlots (degree r k):=⟨.inr z.1,z.2⟩

private theorem singleton_edge_old (e : Fin n) : oldEdge (t:=1) e.succ e=e.castSucc:=by
  apply Fin.ext
  simp only [oldEdge,Fin.val_succ,show e.val< e.val+1 by omega,ite_true,Fin.val_castSucc]

private theorem singleton_edge_new (e : Fin n) : newEdge (t:=1) e.succ (0 : Fin 1)=e.succ:=by
  apply Fin.ext
  change e.val+1+0=e.val+1
  omega

private theorem singleton_gramSlot_ext (r : F→ℕ) {k : ℕ}
    (z : GlobalSlots (degree r k)) (w : GramWickSlot k) (hf : z.1=.inr w.1) : z=gramSlot r w:=by
  rcases z with ⟨f,j⟩
  dsimp only at hf
  subst f
  have hj : j=w.2:=by
    apply Fin.ext
    have h1:=j.isLt
    have h2:=w.2.isLt
    change j.val<1 at h1
    change w.2.val<1 at h2
    omega
  subst j
  rfl

 theorem singletonSlotEquiv_old_outgoing (r : F→ℕ) (e : Fin n) (π : Equiv.Perm (Fin 2))
    (a : Fin n) (u : Fin 2) :
    singletonSlotEquiv r e π (.inl (gramSlot r (gramOutgoingSlot a u)))=
      gramSlot r (gramOutgoingSlot (oldEdge (t:=1) e.succ a) u):=by
  apply singleton_gramSlot_ext
  rw [singletonSlotEquiv_factor]
  change Sum.inr (singletonFactorSwitch e π (gramOutgoingSlot (oldEdge (t:=1) e.succ a) u).1)=_
  change Sum.inr (singletonFactorSwitch e π (gramEndpointSlot (oldEdge (t:=1) e.succ a,0) u).1)=_
  rw [singletonFactorSwitch_endpoint]
  have hn : oldEdge (t:=1) e.succ a≠e.succ:=by
    intro h
    have hh:=edgeMap_injective (t:=1) e.succ
      (show edgeMap (t:=1) e.succ (.inl a)=edgeMap (t:=1) e.succ (.inr (0 : Fin 1)) from
        h.trans (singleton_edge_new e).symm)
    cases hh
  simp only [ite_true,hn,ite_false]
  rfl

 theorem singletonSlotEquiv_old_incoming_split (r : F→ℕ) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    singletonSlotEquiv r e π (.inl (gramSlot r (gramIncomingSlot e u)))=
      gramSlot r (gramIncomingSlot e.succ (π u)):=by
  apply singleton_gramSlot_ext
  rw [singletonSlotEquiv_factor]
  change Sum.inr (singletonFactorSwitch e π (gramIncomingSlot (oldEdge (t:=1) e.succ e) u).1)=_
  rw [singleton_edge_old]
  change Sum.inr (singletonFactorSwitch e π (gramEndpointSlot (e.castSucc,1) u).1)=_
  rw [singletonFactorSwitch_endpoint]
  simp only [show (1 : Fin 2)≠0 by decide,ite_false,Equiv.swap_apply_left,ite_true]
  rfl

 theorem singletonSlotEquiv_new_outgoing (r : F→ℕ) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    singletonSlotEquiv r e π (.inr (gramOutgoingSlot (0 : Fin 1) u))=
      gramSlot r (gramOutgoingSlot e.succ (π u)):=by
  apply singleton_gramSlot_ext
  rw [singletonSlotEquiv_factor]
  change Sum.inr (singletonFactorSwitch e π (gramOutgoingSlot (newEdge (t:=1) e.succ 0) u).1)=_
  rw [singleton_edge_new]
  change Sum.inr (singletonFactorSwitch e π (gramEndpointSlot (e.succ,0) u).1)=_
  rw [singletonFactorSwitch_endpoint]
  simp only [ite_true]
  rfl

 theorem singletonSlotEquiv_new_incoming (r : F→ℕ) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    singletonSlotEquiv r e π (.inr (gramIncomingSlot (0 : Fin 1) u))=
      gramSlot r (gramIncomingSlot e.castSucc u):=by
  apply singleton_gramSlot_ext
  rw [singletonSlotEquiv_factor]
  change Sum.inr (singletonFactorSwitch e π (gramIncomingSlot (newEdge (t:=1) e.succ 0) u).1)=_
  rw [singleton_edge_new]
  change Sum.inr (singletonFactorSwitch e π (gramEndpointSlot (e.succ,1) u).1)=_
  rw [singletonFactorSwitch_endpoint]
  have hn : e.castSucc≠e.succ:=by intro h;have hh:=congrArg Fin.val h;change e.val=e.val+1 at hh;omega
  simp only [show (1 : Fin 2)≠0 by decide,ite_false,Equiv.swap_apply_right,hn,ite_false]
  rfl

end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_singleton_raw` -/

section

/-! Exact original raw insertion and restriction for one interior singleton.
The lower word may be dirty and its stationary factors are unrestricted.
Both inverse laws use actual colored mates on the literal complement;
no generated-kernel or reconstruction property is supplied as data. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
variable {F : Type} {n : ℕ}

noncomputable def singletonInsertedPerm (r : F→ℕ) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) :
    Equiv.Perm (GlobalSlots (degree r (n+1))):=
  (singletonSlotEquiv r e π).symm.trans
    ((Equiv.sumCongr P.val gramOneLoopRawPairing.val).trans (singletonSlotEquiv r e π))

 theorem singletonInsertedPerm_old (r : F→ℕ) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (z : GlobalSlots (degree r n)) :
    singletonInsertedPerm r e π P (singletonSlotEquiv r e π (.inl z))=
      singletonSlotEquiv r e π (.inl (P.val z)):=by
  simp only [singletonInsertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,
    Equiv.sumCongr_apply,Sum.map_inl]

 theorem singletonInsertedPerm_new (r : F→ℕ) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (z : GramWickSlot 1) :
    singletonInsertedPerm r e π P (singletonSlotEquiv r e π (.inr z))=
      singletonSlotEquiv r e π (.inr (gramOneLoopRawPairing.val z)):=by
  simp only [singletonInsertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,
    Equiv.sumCongr_apply,Sum.map_inr]

noncomputable def singletonRawInsert (r : F→ℕ) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) : RawPairing r (n+1):=by
  refine ⟨singletonInsertedPerm r e π P,?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩:=(singletonSlotEquiv r e π).surjective z
    cases x with
    | inl z=>rw [singletonInsertedPerm_old,singletonInsertedPerm_old,P.property.1]
    | inr z=>rw [singletonInsertedPerm_new,singletonInsertedPerm_new,gramOneLoopRawPairing.property.1]
  · intro z h
    obtain ⟨x,rfl⟩:=(singletonSlotEquiv r e π).surjective z
    cases x with
    | inl z=>
      rw [singletonInsertedPerm_old] at h
      have he:=(singletonSlotEquiv_factor r e π (.inl (P.val z))).symm.trans
        (h.trans (singletonSlotEquiv_factor r e π (.inl z)))
      exact P.property.2 z (Sum.inl.inj ((singletonFactorEquiv e π).injective he))
    | inr z=>
      rw [singletonInsertedPerm_new] at h
      have he:=(singletonSlotEquiv_factor r e π (.inr (gramOneLoopRawPairing.val z))).symm.trans
        (h.trans (singletonSlotEquiv_factor r e π (.inr z)))
      exact gramOneLoopRawPairing.property.2 z (Sum.inr.inj ((singletonFactorEquiv e π).injective he))

 theorem singletonRawInsert_old (r : F→ℕ) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (z : GlobalSlots (degree r n)) :
    (singletonRawInsert r e π P).val (singletonSlotEquiv r e π (.inl z))=
      singletonSlotEquiv r e π (.inl (P.val z)):=singletonInsertedPerm_old r e π P z

 theorem singletonRawInsert_new (r : F→ℕ) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (z : GramWickSlot 1) :
    (singletonRawInsert r e π P).val (singletonSlotEquiv r e π (.inr z))=
      singletonSlotEquiv r e π (.inr (gramOneLoopRawPairing.val z)):=singletonInsertedPerm_new r e π P z

 theorem singletonRawInsert_incoming (r : F→ℕ) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (u : Fin 2) :
    (singletonRawInsert r e π P).val (gramSlot r (gramIncomingSlot e.castSucc u))=
      gramSlot r (gramOutgoingSlot e.succ (π u)):=by
  rw [←singletonSlotEquiv_new_incoming r e π u,singletonRawInsert_new,
    gramOneLoopRawPairing_incoming,singletonSlotEquiv_new_outgoing]

 theorem singletonRawInsert_joint_injective (r : F→ℕ) (e : Fin n) :
    Function.Injective (fun x : Equiv.Perm (Fin 2)×RawPairing r n=>singletonRawInsert r e x.1 x.2):=by
  intro x y h
  have hπ : x.1=y.1:=by
    apply Equiv.ext
    intro u
    have he:=congrArg (fun Q : RawPairing r (n+1)=>
      Q.val (gramSlot r (gramIncomingSlot e.castSucc u))) h
    rw [singletonRawInsert_incoming,singletonRawInsert_incoming] at he
    have hv:=congrArg (fun z : GlobalSlots (degree r (n+1))=>
      match z.1 with | .inl _=>0 | .inr f=>f.2.val) he
    change (x.1 u).val=(y.1 u).val at hv
    exact Fin.ext hv
  have hP : x.2=y.2:=by
    apply Wick.Pairing.ext
    intro z
    have he:=congrArg (fun Q : RawPairing r (n+1)=>
      Q.val (singletonSlotEquiv r e x.1 (.inl z))) h
    rw [singletonRawInsert_old,hπ,singletonRawInsert_old] at he
    exact Sum.inl.inj ((singletonSlotEquiv r e y.1).injective he)
  exact Prod.ext hπ hP

section Restriction
variable (r : F→ℕ) (e : Fin n) (π : Equiv.Perm (Fin 2)) (Q : RawPairing r (n+1))
  (hnew : ∀z : GramWickSlot 1,Q.val (singletonSlotEquiv r e π (.inr z))=
    singletonSlotEquiv r e π (.inr (gramOneLoopRawPairing.val z)))

include hnew in
private theorem singletonOldMate_exists (z : GlobalSlots (degree r n)) :
    ∃y : GlobalSlots (degree r n),Q.val (singletonSlotEquiv r e π (.inl z))=
      singletonSlotEquiv r e π (.inl y):=by
  obtain ⟨x,hx⟩:=(singletonSlotEquiv r e π).surjective (Q.val (singletonSlotEquiv r e π (.inl z)))
  cases x with
  | inl y=>exact ⟨y,hx.symm⟩
  | inr y=>
    have he : singletonSlotEquiv r e π (.inr (gramOneLoopRawPairing.val y))=
        singletonSlotEquiv r e π (.inl z):=
      (hnew y).symm.trans ((congrArg Q.val hx).trans (Q.property.1 _))
    have hh:=(singletonSlotEquiv r e π).injective he
    cases hh

private noncomputable def singletonOldMate (z : GlobalSlots (degree r n)) : GlobalSlots (degree r n):=
  Classical.choose (singletonOldMate_exists r e π Q hnew z)

private theorem singletonOldMate_spec (z : GlobalSlots (degree r n)) :
    Q.val (singletonSlotEquiv r e π (.inl z))=
      singletonSlotEquiv r e π (.inl (singletonOldMate r e π Q hnew z)):=
  Classical.choose_spec (singletonOldMate_exists r e π Q hnew z)

private theorem singletonOldMate_involutive : Function.Involutive (singletonOldMate r e π Q hnew):=by
  intro z
  have he : singletonSlotEquiv r e π (.inl (singletonOldMate r e π Q hnew
      (singletonOldMate r e π Q hnew z)))=singletonSlotEquiv r e π (.inl z):=
    (singletonOldMate_spec r e π Q hnew _).symm.trans
      ((congrArg Q.val (singletonOldMate_spec r e π Q hnew z)).symm.trans (Q.property.1 _))
  exact Sum.inl.inj ((singletonSlotEquiv r e π).injective he)

noncomputable def singletonRestrictedRaw : RawPairing r n:=by
  let E : Equiv.Perm (GlobalSlots (degree r n)):={
    toFun:=singletonOldMate r e π Q hnew
    invFun:=singletonOldMate r e π Q hnew
    left_inv:=singletonOldMate_involutive r e π Q hnew
    right_inv:=singletonOldMate_involutive r e π Q hnew }
  refine ⟨E,singletonOldMate_involutive r e π Q hnew,?_⟩
  intro z hz
  apply Q.property.2 (singletonSlotEquiv r e π (.inl z))
  calc
    (Q.val (singletonSlotEquiv r e π (.inl z))).1=
        (singletonSlotEquiv r e π (.inl (singletonOldMate r e π Q hnew z))).1:=
      congrArg Sigma.fst (singletonOldMate_spec r e π Q hnew z)
    _=singletonFactorEquiv e π (.inl (singletonOldMate r e π Q hnew z).1):=
      singletonSlotEquiv_factor r e π _
    _=singletonFactorEquiv e π (.inl z.1):=congrArg (fun f=>singletonFactorEquiv e π (.inl f)) hz
    _=(singletonSlotEquiv r e π (.inl z)).1:=(singletonSlotEquiv_factor r e π (.inl z)).symm

 theorem singletonRestrictedRaw_mate (z : GlobalSlots (degree r n)) :
    Q.val (singletonSlotEquiv r e π (.inl z))=
      singletonSlotEquiv r e π (.inl ((singletonRestrictedRaw r e π Q hnew).val z)):=
  singletonOldMate_spec r e π Q hnew z

 theorem singletonRestrictedRaw_rebuild :
    singletonRawInsert r e π (singletonRestrictedRaw r e π Q hnew)=Q:=by
  apply Wick.Pairing.ext
  intro z
  obtain ⟨x,rfl⟩:=(singletonSlotEquiv r e π).surjective z
  cases x with
  | inl z=>exact (singletonRawInsert_old r e π _ z).trans (singletonRestrictedRaw_mate r e π Q hnew z).symm
  | inr z=>exact (singletonRawInsert_new r e π _ z).trans (hnew z).symm
end Restriction

 theorem singletonRestrictedRaw_insert (r : F→ℕ) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) :
    singletonRestrictedRaw r e π (singletonRawInsert r e π P) (singletonRawInsert_new r e π P)=P:=by
  apply Wick.Pairing.ext
  intro z
  have h:=singletonRestrictedRaw_mate r e π (singletonRawInsert r e π P)
    (singletonRawInsert_new r e π P) z
  rw [singletonRawInsert_old] at h
  exact Sum.inl.inj ((singletonSlotEquiv r e π).injective h.symm)

end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_singleton_rows` -/

section

/-! The actual original row chart of an internal singleton subdivision.
All stationary attachments, including both boundary ends, are transported
by the literal old-row injection. The inserted four slots occupy one new
physical row, with no assumptions on the generated lower sample kernel. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
open VerticalRootPairGramWick.FreeInterval
variable {F R : Type} {n : ℕ}

 theorem singletonFactorEquiv_old_outgoing (e : Fin n) (π : Equiv.Perm (Fin 2))
    (a : Fin n) (u : Fin 2) :
    singletonFactorEquiv (F:=F) e π (.inl (.inr (gramOutgoingSlot a u).1))=
      .inr (gramOutgoingSlot (oldEdge (t:=1) e.succ a) u).1:=by
  have h:=congrArg Sigma.fst (singletonSlotEquiv_old_outgoing (fun _ : F=>1) e π a u)
  rw [singletonSlotEquiv_factor] at h
  exact h

 theorem singletonFactorEquiv_old_incoming_split (e : Fin n) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    singletonFactorEquiv (F:=F) e π (.inl (.inr (gramIncomingSlot e u).1))=
      .inr (gramIncomingSlot e.succ (π u)).1:=by
  have h:=congrArg Sigma.fst (singletonSlotEquiv_old_incoming_split (fun _ : F=>1) e π u)
  rw [singletonSlotEquiv_factor] at h
  exact h

 theorem singletonFactorEquiv_old_incoming_other (e : Fin n) (π : Equiv.Perm (Fin 2))
    (a : Fin n) (ha : a≠e) (u : Fin 2) :
    singletonFactorEquiv (F:=F) e π (.inl (.inr (gramIncomingSlot a u).1))=
      .inr (gramIncomingSlot (oldEdge (t:=1) e.succ a) u).1:=by
  change Sum.inr (singletonFactorSwitch e π (gramEndpointSlot (oldEdge (t:=1) e.succ a,1) u).1)=_
  rw [singletonFactorSwitch_endpoint]
  have he : oldEdge (t:=1) e.succ e=e.castSucc:=by
    apply Fin.ext
    simp only [oldEdge,Fin.val_succ,show e.val< e.val+1 by omega,ite_true,Fin.val_castSucc]
  have hn : oldEdge (t:=1) e.succ a≠e.succ:=by
    intro h
    have hg : newEdge (t:=1) e.succ (0 : Fin 1)=e.succ:=by apply Fin.ext;rfl
    have hh:=edgeMap_injective (t:=1) e.succ
      (show edgeMap (t:=1) e.succ (.inl a)=edgeMap (t:=1) e.succ (.inr (0 : Fin 1)) from h.trans hg.symm)
    cases hh
  have ho : oldEdge (t:=1) e.succ a≠e.castSucc:=by
    intro h
    have hh:=edgeMap_injective (t:=1) e.succ
      (show edgeMap (t:=1) e.succ (.inl a)=edgeMap (t:=1) e.succ (.inl e) from h.trans he.symm)
    exact ha (Sum.inl.inj hh)
  simp only [show (1 : Fin 2)≠0 by decide,ite_false,Equiv.swap_apply_of_ne_of_ne ho hn,hn,ite_false]
  rfl

theorem singletonFactorRow_outgoing (a : F→ R⊕Fin 2) {k : ℕ}
    (e : Fin k) (u : Fin 2) : factorRow a k (.inr (gramOutgoingSlot e u).1)=.inr e.castSucc:=by
  fin_cases u <;> rfl

theorem singletonFactorRow_incoming (a : F→ R⊕Fin 2) {k : ℕ}
    (e : Fin k) (u : Fin 2) : factorRow a k (.inr (gramIncomingSlot e u).1)=.inr e.succ:=by
  fin_cases u <;> rfl

noncomputable def singletonRowEquiv (e : Fin n) : PhysicalRow R n⊕Fin 1≃PhysicalRow R (n+1):=
  rowEquiv (t:=1) e.castSucc

 theorem singletonFactorRow_old (a : F→ R⊕Fin 2) (e : Fin n) (π : Equiv.Perm (Fin 2))
    (f : Factor F n) :
    factorRow a (n+1) (singletonFactorEquiv e π (.inl f))=
      singletonRowEquiv e (.inl (factorRow a n f)):=by
  cases f with
  | inl f=>
    rw [singletonFactorEquiv_source]
    change Sum.map id (endpoint (n+1)) (a f)=singletonRowEquiv e (.inl (Sum.map id (endpoint n) (a f)))
    cases hf : a f with
    | inl v=>rfl
    | inr s=>
      change Sum.inr (endpoint (n+1) s)=rowEquiv (t:=1) e.castSucc (.inl (.inr (endpoint n s)))
      rw [rowEquiv_walk]
      apply congrArg Sum.inr
      apply Fin.ext
      fin_cases s
      · change 0=(if e.val<0 then 0+1 else 0)
        simp
      · change n+1=(if e.val< n then n+1 else n)
        simp only [e.isLt,ite_true]
  | inr f=>
    obtain ⟨⟨⟨b,s⟩,u⟩,hh⟩:=(gramEndpointSlotEquiv n).surjective (gramFreshFactorSlotEquiv n f)
    have hf : (gramEndpointSlot (b,s) u).1=f:=congrArg Sigma.fst hh
    rw [←hf]
    fin_cases s
    · change factorRow a (n+1) (singletonFactorEquiv e π (.inl (.inr (gramOutgoingSlot b u).1)))=
        singletonRowEquiv e (.inl (factorRow a n (.inr (gramOutgoingSlot b u).1)))
      rw [singletonFactorEquiv_old_outgoing,singletonFactorRow_outgoing,singletonFactorRow_outgoing]
      change Sum.inr (oldEdge (t:=1) e.succ b).castSucc=rowEquiv (t:=1) e.castSucc (.inl (.inr b.castSucc))
      rw [rowEquiv_walk]
      apply congrArg Sum.inr
      apply Fin.ext
      change (if b.val< e.val+1 then b.val else b.val+1)=(if e.val< b.val then b.val+1 else b.val)
      split_ifs <;> omega
    · change factorRow a (n+1) (singletonFactorEquiv e π (.inl (.inr (gramIncomingSlot b u).1)))=
        singletonRowEquiv e (.inl (factorRow a n (.inr (gramIncomingSlot b u).1)))
      by_cases hb : b=e
      · subst b
        rw [singletonFactorEquiv_old_incoming_split,singletonFactorRow_incoming,singletonFactorRow_incoming]
        change Sum.inr e.succ.succ=rowEquiv (t:=1) e.castSucc (.inl (.inr e.succ))
        rw [rowEquiv_walk]
        apply congrArg Sum.inr
        apply Fin.ext
        change e.val+1+1=(if e.val< e.val+1 then e.val+1+1 else e.val+1)
        simp
      · rw [singletonFactorEquiv_old_incoming_other e π b hb,singletonFactorRow_incoming,singletonFactorRow_incoming]
        change Sum.inr (oldEdge (t:=1) e.succ b).succ=rowEquiv (t:=1) e.castSucc (.inl (.inr b.succ))
        rw [rowEquiv_walk]
        apply congrArg Sum.inr
        apply Fin.ext
        have hbe : b.val≠e.val:=fun h=>hb (Fin.ext h)
        change (if b.val< e.val+1 then b.val else b.val+1)+1=(if e.val< b.val+1 then b.val+1+1 else b.val+1)
        split_ifs <;> omega

 theorem singletonSlotRow_old (r : F→ℕ) (a : F→ R⊕Fin 2) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (z : GlobalSlots (degree r n)) :
    factorRow a (n+1) (singletonSlotEquiv r e π (.inl z)).1=
      singletonRowEquiv e (.inl (factorRow a n z.1)):=by
  rw [singletonSlotEquiv_factor]
  change factorRow a (n+1) (singletonFactorEquiv e π (.inl z.1))=_
  exact singletonFactorRow_old a e π z.1

 theorem singletonSlotRow_new (r : F→ℕ) (a : F→ R⊕Fin 2) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (z : GramWickSlot 1) :
    factorRow a (n+1) (singletonSlotEquiv r e π (.inr z)).1=
      singletonRowEquiv e (.inr (0 : Fin 1)):=by
  obtain ⟨⟨⟨b,s⟩,u⟩,rfl⟩:=(gramEndpointSlotEquiv 1).surjective z
  fin_cases b
  fin_cases s
  · change factorRow a (n+1) (singletonSlotEquiv r e π (.inr (gramOutgoingSlot 0 u))).1=_
    rw [singletonSlotEquiv_new_outgoing]
    change factorRow a (n+1) (.inr (gramOutgoingSlot e.succ (π u)).1)=_
    rw [singletonFactorRow_outgoing]
    change Sum.inr e.succ.castSucc=rowEquiv (t:=1) e.castSucc (.inr (0 : Fin 1))
    rw [rowEquiv_new]
    apply congrArg Sum.inr
    apply Fin.ext
    rfl
  · change factorRow a (n+1) (singletonSlotEquiv r e π (.inr (gramIncomingSlot 0 u))).1=_
    rw [singletonSlotEquiv_new_incoming]
    change factorRow a (n+1) (.inr (gramIncomingSlot e.castSucc u).1)=_
    rw [singletonFactorRow_incoming]
    change Sum.inr e.castSucc.succ=rowEquiv (t:=1) e.castSucc (.inr (0 : Fin 1))
    rw [rowEquiv_new]
    apply congrArg Sum.inr
    apply Fin.ext
    rfl

end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_singleton_circles` -/

section

/-! Physical circle collapse for a real internal singleton. The new
edge pair is identified with the old selected pair using its recovered
orientation; every stationary circle remains literal. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
open VerticalRootPairGramWick.FreeInterval
variable {F C : Type} {n : ℕ}

noncomputable def singletonCircleSection (e : Fin n) (c : PhysicalCircle C n) : PhysicalCircle C (n+1):=
  circleEquiv (t:=1) e.succ (.inl c)

noncomputable def singletonCircleCollapse (e : Fin n) (π : Equiv.Perm (Fin 2))
    (c : PhysicalCircle C (n+1)) : PhysicalCircle C n:=
  match (circleEquiv (t:=1) e.succ).symm c with
  | .inl c=>c
  | .inr c=>.inr (e,π.symm c.2)

 theorem singletonCircleCollapse_section (e : Fin n) (π : Equiv.Perm (Fin 2))
    (c : PhysicalCircle C n) : singletonCircleCollapse e π (singletonCircleSection e c)=c:=by
  simp only [singletonCircleCollapse,singletonCircleSection,Equiv.symm_apply_apply]

 theorem singletonCircleSection_source (e : Fin n) (c : C) :
    singletonCircleSection e (.inl c)=.inl c:=rfl

 theorem singletonCircleSection_gram (e a : Fin n) (u : Fin 2) :
    singletonCircleSection (C:=C) e (.inr (a,u))=.inr (oldEdge (t:=1) e.succ a,u):=rfl

 theorem singletonCircleCollapse_source (e : Fin n) (π : Equiv.Perm (Fin 2)) (c : C) :
    singletonCircleCollapse e π (.inl c)=.inl c:=by
  rw [←singletonCircleSection_source e c,singletonCircleCollapse_section]

 theorem singletonCircleCollapse_old (e : Fin n) (π : Equiv.Perm (Fin 2))
    (a : Fin n) (u : Fin 2) :
    singletonCircleCollapse (C:=C) e π (.inr (oldEdge (t:=1) e.succ a,u))=.inr (a,u):=by
  rw [←singletonCircleSection_gram e a u,singletonCircleCollapse_section]

private theorem singletonCircle_newEdge (e : Fin n) : newEdge (t:=1) e.succ (0 : Fin 1)=e.succ:=by
  apply Fin.ext
  rfl

private theorem singletonCircle_oldEdge (e : Fin n) : oldEdge (t:=1) e.succ e=e.castSucc:=by
  apply Fin.ext
  simp only [oldEdge,Fin.val_succ,show e.val< e.val+1 by omega,ite_true,Fin.val_castSucc]

 theorem singletonCircleCollapse_new (e : Fin n) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    singletonCircleCollapse (C:=C) e π (.inr (e.succ,u))=.inr (e,π.symm u):=by
  have h:=circleEquiv_new (C:=C) (t:=1) e.succ (0 : Fin 1) u
  rw [singletonCircle_newEdge] at h
  rw [←h]
  simp only [singletonCircleCollapse,Equiv.symm_apply_apply]

private theorem singletonFactorCircle_outgoing (c : F→ C) {k : ℕ} (a : Fin k) (u : Fin 2) :
    factorCircle c k (.inr (gramOutgoingSlot a u).1)=.inr (a,u):=by
  fin_cases u <;> rfl

private theorem singletonFactorCircle_incoming (c : F→ C) {k : ℕ} (a : Fin k) (u : Fin 2) :
    factorCircle c k (.inr (gramIncomingSlot a u).1)=.inr (a,u):=by
  fin_cases u <;> norm_num [factorCircle,gramIncomingSlot,gramCoordinateRightFactor,
    gramCoordinateFlipFactor,gramCoordinateLeftFactor,gramFactorSlot]

 theorem singletonFactorCircle_old_collapse (c : F→ C) (e : Fin n) (π : Equiv.Perm (Fin 2))
    (f : Factor F n) :
    singletonCircleCollapse e π (factorCircle c (n+1) (singletonFactorEquiv e π (.inl f)))=
      factorCircle c n f:=by
  cases f with
  | inl f=>
    rw [singletonFactorEquiv_source]
    exact singletonCircleCollapse_source e π (c f)
  | inr f=>
    obtain ⟨⟨⟨a,s⟩,u⟩,hh⟩:=(gramEndpointSlotEquiv n).surjective (gramFreshFactorSlotEquiv n f)
    have hf : (gramEndpointSlot (a,s) u).1=f:=congrArg Sigma.fst hh
    rw [←hf]
    fin_cases s
    · change singletonCircleCollapse e π
        (factorCircle c (n+1) (singletonFactorEquiv e π (.inl (.inr (gramOutgoingSlot a u).1))))=
        factorCircle c n (.inr (gramOutgoingSlot a u).1)
      rw [singletonFactorEquiv_old_outgoing,singletonFactorCircle_outgoing,
        singletonFactorCircle_outgoing,singletonCircleCollapse_old]
    · change singletonCircleCollapse e π
        (factorCircle c (n+1) (singletonFactorEquiv e π (.inl (.inr (gramIncomingSlot a u).1))))=
        factorCircle c n (.inr (gramIncomingSlot a u).1)
      by_cases ha : a=e
      · subst a
        rw [singletonFactorEquiv_old_incoming_split,singletonFactorCircle_incoming,
          singletonFactorCircle_incoming,singletonCircleCollapse_new,Equiv.symm_apply_apply]
      · rw [singletonFactorEquiv_old_incoming_other e π a ha,singletonFactorCircle_incoming,
          singletonFactorCircle_incoming,singletonCircleCollapse_old]

 theorem singletonSlotCircle_old_collapse (r : F→ℕ) (c : F→ C) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (z : GlobalSlots (degree r n)) :
    singletonCircleCollapse e π (factorCircle c (n+1) (singletonSlotEquiv r e π (.inl z)).1)=
      factorCircle c n z.1:=by
  rw [singletonSlotEquiv_factor]
  change singletonCircleCollapse e π (factorCircle c (n+1) (singletonFactorEquiv e π (.inl z.1)))=_
  exact singletonFactorCircle_old_collapse c e π z.1

 theorem singletonSlotCircle_new_collapse (r : F→ℕ) (c : F→ C) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (z : GramWickSlot 1) :
    singletonCircleCollapse e π (factorCircle c (n+1) (singletonSlotEquiv r e π (.inr z)).1)=
      .inr (e,(gramFactorCoordinate z.1).2):=by
  obtain ⟨⟨⟨a,s⟩,u⟩,rfl⟩:=(gramEndpointSlotEquiv 1).surjective z
  fin_cases a
  fin_cases s
  · change singletonCircleCollapse e π
      (factorCircle c (n+1) (singletonSlotEquiv r e π (.inr (gramOutgoingSlot 0 u))).1)=
        .inr (e,(gramFactorCoordinate (gramOutgoingSlot (0 : Fin 1) u).1).2)
    rw [singletonSlotEquiv_new_outgoing]
    change singletonCircleCollapse e π (factorCircle c (n+1) (.inr (gramOutgoingSlot e.succ (π u)).1))=_
    rw [singletonFactorCircle_outgoing,singletonCircleCollapse_new,Equiv.symm_apply_apply,gramOutgoingSlot_coordinate]
  · change singletonCircleCollapse e π
      (factorCircle c (n+1) (singletonSlotEquiv r e π (.inr (gramIncomingSlot 0 u))).1)=
        .inr (e,(gramFactorCoordinate (gramIncomingSlot (0 : Fin 1) u).1).2)
    rw [singletonSlotEquiv_new_incoming]
    change singletonCircleCollapse e π (factorCircle c (n+1) (.inr (gramIncomingSlot e.castSucc u).1))=_
    rw [singletonFactorCircle_incoming,←singletonCircle_oldEdge e,singletonCircleCollapse_old,gramIncomingSlot_coordinate]

 theorem singletonCircle_new_join (r : F→ℕ) (c : F→ C) (U : Setoid C)
    (e : Fin n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (u : Fin 2) :
    (circleSetoid r c (n+1) U (singletonRawInsert r e π P)).r
      (singletonCircleSection e (.inr (e,π.symm u))) (.inr (e.succ,u)):=by
  have h:=circleSetoid_mate r c (n+1) U (singletonRawInsert r e π P)
    (gramSlot r (gramIncomingSlot e.castSucc (π.symm u)))
  rw [singletonRawInsert_incoming,Equiv.apply_symm_apply] at h
  change (circleSetoid r c (n+1) U (singletonRawInsert r e π P)).r
    (factorCircle c (n+1) (.inr (gramOutgoingSlot e.succ u).1))
    (factorCircle c (n+1) (.inr (gramIncomingSlot e.castSucc (π.symm u)).1)) at h
  rw [singletonFactorCircle_outgoing,singletonFactorCircle_incoming] at h
  rw [singletonCircleSection_gram,singletonCircle_oldEdge]
  exact (circleSetoid r c (n+1) U (singletonRawInsert r e π P)).symm h

 theorem singletonCircleCollapse_section_related (r : F→ℕ) (c : F→ C) (U : Setoid C)
    (e : Fin n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (x : PhysicalCircle C (n+1)) :
    (circleSetoid r c (n+1) U (singletonRawInsert r e π P)).r
      (singletonCircleSection e (singletonCircleCollapse e π x)) x:=by
  obtain ⟨x,rfl⟩:=(circleEquiv (C:=C) (t:=1) e.succ).surjective x
  cases x with
  | inl x=>
    change (circleSetoid r c (n+1) U (singletonRawInsert r e π P)).r
      (singletonCircleSection e (singletonCircleCollapse e π (singletonCircleSection e x)))
      (singletonCircleSection e x)
    rw [singletonCircleCollapse_section]
  | inr x=>
    rcases x with ⟨a,u⟩
    have ha : a=0:=Subsingleton.elim _ _
    subst a
    rw [circleEquiv_new,singletonCircle_newEdge,singletonCircleCollapse_new]
    exact singletonCircle_new_join r c U e π P u

end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_singleton_row_kernel` -/

section

/-! The generated upper row quotient is genuinely the lower quotient plus
one singleton. Both inclusions of the kernel identity are proved from
the original retained and local Gaussian mates. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
variable {F R : Type} {n : ℕ}
section Kernel
variable (r : F→ℕ) (a : F→ R⊕Fin 2) (e : Fin n)
  (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)

noncomputable def singletonRowLabel (v : PhysicalRow R (n+1)) :
    Quotient (rowSetoid r a n P)⊕Fin 1:=
  Sum.map (Quotient.mk _) id ((singletonRowEquiv e).symm v)

 theorem singletonRowLabel_old (v : PhysicalRow R n) :
    singletonRowLabel r a e P (singletonRowEquiv e (.inl v))=.inl (Quotient.mk _ v):=by
  simp only [singletonRowLabel,Equiv.symm_apply_apply,Sum.map_inl]

 theorem singletonRowLabel_new (v : Fin 1) :
    singletonRowLabel r a e P (singletonRowEquiv e (.inr v))=.inr v:=by
  simp only [singletonRowLabel,Equiv.symm_apply_apply,Sum.map_inr,id_eq]

 theorem singletonRowSetoid_le_label :
    rowSetoid r a (n+1) (singletonRawInsert r e π P)≤ Setoid.ker (singletonRowLabel r a e P):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    obtain ⟨v,rfl⟩:=(singletonSlotEquiv r e π).surjective z
    cases v with
    | inl z=>
      change singletonRowLabel r a e P
        (factorRow a (n+1) ((singletonRawInsert r e π P).val (singletonSlotEquiv r e π (.inl z))).1)=_
      rw [singletonRawInsert_old,singletonSlotRow_old,singletonSlotRow_old,
        singletonRowLabel_old,singletonRowLabel_old]
      exact congrArg Sum.inl (Quotient.sound (rowSetoid_mate r a n P z))
    | inr z=>
      change singletonRowLabel r a e P
        (factorRow a (n+1) ((singletonRawInsert r e π P).val (singletonSlotEquiv r e π (.inr z))).1)=_
      rw [singletonRawInsert_new,singletonSlotRow_new,singletonSlotRow_new]

 theorem singletonRowSetoid_old_lift : rowSetoid r a n P≤
    Setoid.comap (fun v=>singletonRowEquiv e (.inl v))
      (rowSetoid r a (n+1) (singletonRawInsert r e π P)):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have hg:=rowSetoid_mate r a (n+1) (singletonRawInsert r e π P)
      (singletonSlotEquiv r e π (.inl z))
    rw [singletonRawInsert_old,singletonSlotRow_old,singletonSlotRow_old] at hg
    exact hg

 theorem singletonRowLabel_kernel_le : Setoid.ker (singletonRowLabel r a e P)≤
    rowSetoid r a (n+1) (singletonRawInsert r e π P):=by
  intro x y h
  obtain ⟨v,rfl⟩:=(singletonRowEquiv e).surjective x
  obtain ⟨w,rfl⟩:=(singletonRowEquiv e).surjective y
  cases v with
  | inl v=>
    cases w with
    | inl w=>
      change singletonRowLabel r a e P (singletonRowEquiv e (.inl v))=
        singletonRowLabel r a e P (singletonRowEquiv e (.inl w)) at h
      rw [singletonRowLabel_old,singletonRowLabel_old] at h
      exact singletonRowSetoid_old_lift r a e π P (Quotient.exact (Sum.inl.inj h))
    | inr w=>
      change singletonRowLabel r a e P (singletonRowEquiv e (.inl v))=
        singletonRowLabel r a e P (singletonRowEquiv e (.inr w)) at h
      rw [singletonRowLabel_old,singletonRowLabel_new] at h
      cases h
  | inr v=>
    cases w with
    | inl w=>
      change singletonRowLabel r a e P (singletonRowEquiv e (.inr v))=
        singletonRowLabel r a e P (singletonRowEquiv e (.inl w)) at h
      rw [singletonRowLabel_new,singletonRowLabel_old] at h
      cases h
    | inr w=>
      have hw : w=v:=Subsingleton.elim _ _
      subst w
      exact (rowSetoid r a (n+1) (singletonRawInsert r e π P)).refl _

noncomputable def singletonRowQuotientMap :
    Quotient (rowSetoid r a (n+1) (singletonRawInsert r e π P))→ Quotient (rowSetoid r a n P)⊕Fin 1:=
  Quotient.lift (singletonRowLabel r a e P) (fun _ _ h=>singletonRowSetoid_le_label r a e π P h)

noncomputable def singletonRowQuotientEquiv :
    Quotient (rowSetoid r a (n+1) (singletonRawInsert r e π P))≃Quotient (rowSetoid r a n P)⊕Fin 1:=by
  apply Equiv.ofBijective (singletonRowQuotientMap r a e π P)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x=>
      induction y using Quotient.inductionOn with
      | h y=>intro h;exact Quotient.sound (singletonRowLabel_kernel_le r a e π P h)
  · intro x
    cases x with
    | inl v=>
      induction v using Quotient.inductionOn with
      | h v=>exact ⟨Quotient.mk _ (singletonRowEquiv e (.inl v)),singletonRowLabel_old r a e P v⟩
    | inr v=>exact ⟨Quotient.mk _ (singletonRowEquiv e (.inr v)),singletonRowLabel_new r a e P v⟩

 theorem singletonRawInsert_generated_singleton (v : PhysicalRow R (n+1))
    (hv : (rowSetoid r a (n+1) (singletonRawInsert r e π P)).r v
      (singletonRowEquiv e (.inr (0 : Fin 1)))) : v=singletonRowEquiv e (.inr (0 : Fin 1)):=by
  have hl:=singletonRowSetoid_le_label r a e π P hv
  obtain ⟨w,rfl⟩:=(singletonRowEquiv e).surjective v
  cases w with
  | inl w=>
    change singletonRowLabel r a e P (singletonRowEquiv e (.inl w))=
      singletonRowLabel r a e P (singletonRowEquiv e (.inr (0 : Fin 1))) at hl
    rw [singletonRowLabel_old,singletonRowLabel_new] at hl
    cases hl
  | inr w=>exact congrArg (fun u : Fin 1=>singletonRowEquiv e (.inr u)) (Subsingleton.elim _ _)
end Kernel

 theorem singletonRowQuotient_card [Finite R] (r : F→ℕ) (a : F→ R⊕Fin 2)
    (e : Fin n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) :
    Nat.card (Quotient (rowSetoid r a (n+1) (singletonRawInsert r e π P)))=
      Nat.card (Quotient (rowSetoid r a n P))+1:=by
  rw [Nat.card_congr (singletonRowQuotientEquiv r a e π P),Nat.card_sum,Nat.card_fin]

end EllipsoidFitting.Graph.StationaryGramSource

end
