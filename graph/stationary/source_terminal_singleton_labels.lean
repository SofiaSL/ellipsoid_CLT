import graph.stationary.source_singleton
import graph.stationary.source_singleton_circle_kernel
import graph.stationary.source_gram
import graph.stationary.source

/-!
# Source terminal singleton labels

This module collects the following parts, each in its own section:

- `source_singleton_labels`: Actual class labels of a singleton smoothing split into the full old labels and one arbitrary sample label. All unrelated numerical coincidences remain allowed, and every retained circle value is fixe
- `source_singleton_classification`: A true generated singleton in an interior stationary path has one literal two-port orientation. Its original mate restriction reconstructs the entire upper word over an arbitrary dirty lower word. The
- `source_terminal_singleton_rows`: Actual terminal singleton row geometry, including the one-edge case. The right-boundary pair is required to exhaust the right attachments; this is a literal source-incidence fact proved for Schur sour
- `source_terminal_singleton_row_kernel`: The terminal surgery has precisely one new generated singleton row. This follows from the original source-boundary exhaustion and the actual colored-mate transport, including n=0. No sample pushout is
- `source_singleton_site_stability`: Singleton sites of the original physical rows are stable under a true singleton insertion. Every retained site keeps exactly its old singleton status; the new site is the only additional singleton. Th
- `source_terminal_singleton_labels`: Actual class labels of a terminal smoothing split into the full old labels and one arbitrary sample label. All unrelated numerical coincidences remain allowed, and every retained circle value is fixed
-/

/-! ## `source_singleton_labels` -/

section

/-! Actual class labels of a singleton smoothing split into the full
old labels and one arbitrary sample label. All unrelated numerical
coincidences remain allowed, and every retained circle value is fixed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
variable {F R C : Type} {n d m : ℕ}
section Labels
variable (r : F→ℕ) (a : F→ R⊕Fin 2) (fc : F→ C) (U : Setoid C)
  (e : Fin n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)

 theorem singletonRowQuotient_old (v : PhysicalRow R n) :
    singletonRowQuotientEquiv r a e π P (Quotient.mk _ (singletonRowEquiv e (.inl v)))=
      .inl (Quotient.mk _ v):=singletonRowLabel_old r a e P v

 theorem singletonCircleQuotient_old (v : PhysicalCircle C n) :
    singletonCircleQuotientEquiv r fc U e π P (Quotient.mk _ (singletonCircleSection e v))=
      Quotient.mk _ v:=singletonCircleLabel_old r fc U e π P v

 theorem singletonRowQuotient_symm_old (v : PhysicalRow R n) :
    (singletonRowQuotientEquiv r a e π P).symm (.inl (Quotient.mk _ v))=
      Quotient.mk _ (singletonRowEquiv e (.inl v)):=by
  apply (singletonRowQuotientEquiv r a e π P).injective
  rw [Equiv.apply_symm_apply,singletonRowQuotient_old]

 theorem singletonCircleQuotient_symm_old (v : PhysicalCircle C n) :
    (singletonCircleQuotientEquiv r fc U e π P).symm (Quotient.mk _ v)=
      Quotient.mk _ (singletonCircleSection e v):=by
  apply (singletonCircleQuotientEquiv r fc U e π P).injective
  rw [Equiv.apply_symm_apply,singletonCircleQuotient_old]

noncomputable def singletonLabelsSplit
    (X : NumericalLabels r a fc U (n+1) (singletonRawInsert r e π P) d m) :
    NumericalLabels r a fc U n P d m×Fin m:=
  ((fun q=>X.1 ((singletonRowQuotientEquiv r a e π P).symm (.inl q)),
    fun c=>X.2 ((singletonCircleQuotientEquiv r fc U e π P).symm c)),
    X.1 ((singletonRowQuotientEquiv r a e π P).symm (.inr (0 : Fin 1))))

noncomputable def singletonLabelsMerge (Y : NumericalLabels r a fc U n P d m×Fin m) :
    NumericalLabels r a fc U (n+1) (singletonRawInsert r e π P) d m:=
  (fun q=>Sum.elim Y.1.1 (fun _=>Y.2) (singletonRowQuotientEquiv r a e π P q),
    fun c=>Y.1.2 (singletonCircleQuotientEquiv r fc U e π P c))

 theorem singletonLabelsSplit_merge (Y : NumericalLabels r a fc U n P d m×Fin m) :
    singletonLabelsSplit r a fc U e π P (singletonLabelsMerge r a fc U e π P Y)=Y:=by
  apply Prod.ext
  · apply Prod.ext <;> funext q <;>
      simp only [singletonLabelsSplit,singletonLabelsMerge,Equiv.apply_symm_apply,Sum.elim_inl]
  · simp only [singletonLabelsSplit,singletonLabelsMerge,Equiv.apply_symm_apply,Sum.elim_inr]

 theorem singletonLabelsMerge_split
    (X : NumericalLabels r a fc U (n+1) (singletonRawInsert r e π P) d m) :
    singletonLabelsMerge r a fc U e π P (singletonLabelsSplit r a fc U e π P X)=X:=by
  apply Prod.ext
  · funext q
    cases hq : singletonRowQuotientEquiv r a e π P q with
    | inl q'=>
      change Sum.elim (fun v=>X.1 ((singletonRowQuotientEquiv r a e π P).symm (.inl v)))
        (fun _=>X.1 ((singletonRowQuotientEquiv r a e π P).symm (.inr (0 : Fin 1))))
        (singletonRowQuotientEquiv r a e π P q)=X.1 q
      rw [hq]
      exact congrArg X.1 (by rw [←hq,Equiv.symm_apply_apply])
    | inr j=>
      have hj : j=0:=Subsingleton.elim _ _
      subst j
      change Sum.elim (fun v=>X.1 ((singletonRowQuotientEquiv r a e π P).symm (.inl v)))
        (fun _=>X.1 ((singletonRowQuotientEquiv r a e π P).symm (.inr (0 : Fin 1))))
        (singletonRowQuotientEquiv r a e π P q)=X.1 q
      rw [hq]
      exact congrArg X.1 (by rw [←hq,Equiv.symm_apply_apply])
  · funext c
    exact congrArg X.2 ((singletonCircleQuotientEquiv r fc U e π P).symm_apply_apply c)

noncomputable def singletonNumericalLabelsEquiv :
    NumericalLabels r a fc U (n+1) (singletonRawInsert r e π P) d m≃
      NumericalLabels r a fc U n P d m×Fin m where
  toFun:=singletonLabelsSplit r a fc U e π P
  invFun:=singletonLabelsMerge r a fc U e π P
  left_inv:=singletonLabelsMerge_split r a fc U e π P
  right_inv:=singletonLabelsSplit_merge r a fc U e π P

 theorem singletonLabelsSplit_old_row
    (X : NumericalLabels r a fc U (n+1) (singletonRawInsert r e π P) d m) (v : PhysicalRow R n) :
    (singletonLabelsSplit r a fc U e π P X).1.1 (Quotient.mk _ v)=
      X.1 (Quotient.mk _ (singletonRowEquiv e (.inl v))):=by
  change X.1 ((singletonRowQuotientEquiv r a e π P).symm (.inl (Quotient.mk _ v)))=_
  rw [singletonRowQuotient_symm_old]

 theorem singletonLabelsSplit_old_circle
    (X : NumericalLabels r a fc U (n+1) (singletonRawInsert r e π P) d m) (v : PhysicalCircle C n) :
    (singletonLabelsSplit r a fc U e π P X).1.2 (Quotient.mk _ v)=
      X.2 (Quotient.mk _ (singletonCircleSection e v)):=by
  change X.2 ((singletonCircleQuotientEquiv r fc U e π P).symm (Quotient.mk _ v))=_
  rw [singletonCircleQuotient_symm_old]

 theorem singletonLabelsMerge_old_row (Y : NumericalLabels r a fc U n P d m) (v : Fin m)
    (q : PhysicalRow R n) :
    (singletonLabelsMerge r a fc U e π P (Y,v)).1
      (Quotient.mk _ (singletonRowEquiv e (.inl q)))=Y.1 (Quotient.mk _ q):=by
  change Sum.elim Y.1 (fun _=>v)
    (singletonRowQuotientEquiv r a e π P (Quotient.mk _ (singletonRowEquiv e (.inl q))))=_
  rw [singletonRowQuotient_old]
  rfl

 theorem singletonLabelsMerge_circle_at (Y : NumericalLabels r a fc U n P d m) (v : Fin m)
    (c : PhysicalCircle C (n+1)) :
    (singletonLabelsMerge r a fc U e π P (Y,v)).2 (Quotient.mk _ c)=
      Y.2 (Quotient.mk _ (singletonCircleCollapse e π c)):=rfl
end Labels
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_singleton_classification` -/

section

/-! A true generated singleton in an interior stationary path has one
literal two-port orientation. Its original mate restriction reconstructs
the entire upper word over an arbitrary dirty lower word. The singleton
and the actual unequal Gram coordinates derive the local mate law. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
variable {F R C : Type} {n d m : ℕ}
section Classification
variable (r : F→ℕ) (a : F→ R⊕Fin 2) (fc : F→ C) (U : Setoid C)
  (e : Fin n) (Q : RawPairing r (n+1))
  (Y : NumericalLabels r a fc U (n+1) Q d m)
  (hsingle : ∀v,(rowSetoid r a (n+1) Q).r v
    (singletonRowEquiv e (.inr (0 : Fin 1)))→ v=singletonRowEquiv e (.inr (0 : Fin 1)))
  (hdistinct : Y.2 (Quotient.mk _ (.inr (e.succ,0)))≠Y.2 (Quotient.mk _ (.inr (e.succ,1))))

include hsingle in
 theorem singletonActualLocalMate_exists (z : GramWickSlot 1) :
    ∃w : GramWickSlot 1,Q.val (singletonSlotEquiv r e (Equiv.refl _) (.inr z))=
      singletonSlotEquiv r e (Equiv.refl _) (.inr w):=by
  have hr:=rowSetoid_mate r a (n+1) Q (singletonSlotEquiv r e (Equiv.refl _) (.inr z))
  rw [singletonSlotRow_new r a e (Equiv.refl _)] at hr
  have hm:=hsingle _ hr
  obtain ⟨v,hv⟩:=(singletonSlotEquiv r e (Equiv.refl _)).surjective
    (Q.val (singletonSlotEquiv r e (Equiv.refl _) (.inr z)))
  cases v with
  | inr w=>exact ⟨w,hv.symm⟩
  | inl w=>
    rw [←hv,singletonSlotRow_old r a e (Equiv.refl _)] at hm
    have hh:=(singletonRowEquiv e).injective hm
    cases hh

private theorem singletonActualOutgoing_injective : Function.Injective
    (fun u : Fin 2=>gramSlot r (gramOutgoingSlot e.succ u)):=by
  intro u v h
  have hh:=congrArg (fun z : GlobalSlots (degree r (n+1))=>
    match z.1 with | .inl _=>0 | .inr f=>f.2.val) h
  change u.val=v.val at hh
  exact Fin.ext hh

include hdistinct in
private theorem singletonActualOutgoing_values_injective : Function.Injective
    (fun u : Fin 2=>Y.2 (Quotient.mk _
      (factorCircle fc (n+1) (gramSlot r (gramOutgoingSlot e.succ u)).1))):=by
  intro u v h
  fin_cases u <;> fin_cases v
  · rfl
  · exact False.elim (hdistinct h)
  · exact False.elim (hdistinct h.symm)
  · rfl

include hdistinct in
private theorem singletonActualOutgoing_mate_ne_outgoing (u v : Fin 2) :
    Q.val (gramSlot r (gramOutgoingSlot e.succ u))≠gramSlot r (gramOutgoingSlot e.succ v):=by
  intro h
  have hc:=congrArg Y.2 (Quotient.sound (circleSetoid_mate r fc (n+1) U Q
    (gramSlot r (gramOutgoingSlot e.succ u))))
  rw [h] at hc
  have huv:=singletonActualOutgoing_values_injective r a fc U e Q Y hdistinct hc
  apply Q.property.2 (gramSlot r (gramOutgoingSlot e.succ u))
  rw [h,huv]

include hsingle hdistinct in
 theorem singletonActualOutgoingMate_exists (u : Fin 2) :
    ∃v : Fin 2,Q.val (gramSlot r (gramOutgoingSlot e.succ u))=
      gramSlot r (gramIncomingSlot e.castSucc v):=by
  have hl:=singletonActualLocalMate_exists r a e Q hsingle (gramOutgoingSlot 0 u)
  rw [singletonSlotEquiv_new_outgoing] at hl
  obtain ⟨z,hz⟩:=hl
  obtain ⟨⟨⟨j,t⟩,v⟩,rfl⟩:=(gramEndpointSlotEquiv 1).surjective z
  have hj : j=0:=Subsingleton.elim _ _
  subst j
  fin_cases t
  · change Q.val (gramSlot r (gramOutgoingSlot e.succ u))=
      singletonSlotEquiv r e (Equiv.refl _) (.inr (gramOutgoingSlot 0 v)) at hz
    rw [singletonSlotEquiv_new_outgoing] at hz
    exact False.elim (singletonActualOutgoing_mate_ne_outgoing r a fc U e Q Y hdistinct u v hz)
  · change Q.val (gramSlot r (gramOutgoingSlot e.succ u))=
      singletonSlotEquiv r e (Equiv.refl _) (.inr (gramIncomingSlot 0 v)) at hz
    rw [singletonSlotEquiv_new_incoming] at hz
    exact ⟨v,hz⟩

noncomputable def singletonActualPortMap (u : Fin 2) : Fin 2:=
  Classical.choose (singletonActualOutgoingMate_exists r a fc U e Q Y hsingle hdistinct u)

 theorem singletonActualPortMap_mate (u : Fin 2) :
    Q.val (gramSlot r (gramOutgoingSlot e.succ u))=
      gramSlot r (gramIncomingSlot e.castSucc (singletonActualPortMap r a fc U e Q Y hsingle hdistinct u)):=
  Classical.choose_spec (singletonActualOutgoingMate_exists r a fc U e Q Y hsingle hdistinct u)

noncomputable def singletonActualPortEquiv : Equiv.Perm (Fin 2):=
  Equiv.ofBijective (singletonActualPortMap r a fc U e Q Y hsingle hdistinct)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro u v h
      have hm : Q.val (gramSlot r (gramOutgoingSlot e.succ u))=
          Q.val (gramSlot r (gramOutgoingSlot e.succ v)):=by
        rw [singletonActualPortMap_mate r a fc U e Q Y hsingle hdistinct u,
          singletonActualPortMap_mate r a fc U e Q Y hsingle hdistinct v,h]
      exact singletonActualOutgoing_injective r e (Q.val.injective hm),rfl⟩)

 theorem singletonActualPortEquiv_reverse_mate (u : Fin 2) :
    Q.val (gramSlot r (gramIncomingSlot e.castSucc u))=
      gramSlot r (gramOutgoingSlot e.succ
        ((singletonActualPortEquiv r a fc U e Q Y hsingle hdistinct).symm u)):=by
  let E:=singletonActualPortEquiv r a fc U e Q Y hsingle hdistinct
  have h:=singletonActualPortMap_mate r a fc U e Q Y hsingle hdistinct (E.symm u)
  change Q.val (gramSlot r (gramOutgoingSlot e.succ (E.symm u)))=
    gramSlot r (gramIncomingSlot e.castSucc (E (E.symm u))) at h
  rw [E.apply_symm_apply] at h
  rw [←h]
  exact Q.property.1 _

 theorem singletonActualPortEquiv_local_mates (z : GramWickSlot 1) :
    Q.val (singletonSlotEquiv r e (singletonActualPortEquiv r a fc U e Q Y hsingle hdistinct).symm (.inr z))=
      singletonSlotEquiv r e (singletonActualPortEquiv r a fc U e Q Y hsingle hdistinct).symm
        (.inr (gramOneLoopRawPairing.val z)):=by
  let E:=singletonActualPortEquiv r a fc U e Q Y hsingle hdistinct
  obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩:=(gramEndpointSlotEquiv 1).surjective z
  have hj : j=0:=Subsingleton.elim _ _
  subst j
  fin_cases t
  · change Q.val (singletonSlotEquiv r e E.symm (.inr (gramOutgoingSlot 0 u)))=
      singletonSlotEquiv r e E.symm (.inr (gramOneLoopRawPairing.val (gramOutgoingSlot 0 u)))
    rw [singletonSlotEquiv_new_outgoing,gramOneLoopRawPairing_outgoing,singletonSlotEquiv_new_incoming]
    have h:=singletonActualPortMap_mate r a fc U e Q Y hsingle hdistinct (E.symm u)
    change Q.val (gramSlot r (gramOutgoingSlot e.succ (E.symm u)))=
      gramSlot r (gramIncomingSlot e.castSucc (E (E.symm u))) at h
    rw [E.apply_symm_apply] at h
    exact h
  · change Q.val (singletonSlotEquiv r e E.symm (.inr (gramIncomingSlot 0 u)))=
      singletonSlotEquiv r e E.symm (.inr (gramOneLoopRawPairing.val (gramIncomingSlot 0 u)))
    rw [singletonSlotEquiv_new_incoming,gramOneLoopRawPairing_incoming,singletonSlotEquiv_new_outgoing]
    exact singletonActualPortEquiv_reverse_mate r a fc U e Q Y hsingle hdistinct u

noncomputable def singletonActualErasedRaw : RawPairing r n:=
  singletonRestrictedRaw r e (singletonActualPortEquiv r a fc U e Q Y hsingle hdistinct).symm Q
    (singletonActualPortEquiv_local_mates r a fc U e Q Y hsingle hdistinct)

 theorem singletonActualErasedRaw_rebuild :
    singletonRawInsert r e (singletonActualPortEquiv r a fc U e Q Y hsingle hdistinct).symm
      (singletonActualErasedRaw r a fc U e Q Y hsingle hdistinct)=Q:=
  singletonRestrictedRaw_rebuild r e _ Q _
end Classification
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_terminal_singleton_rows` -/

section

/-! Actual terminal singleton row geometry, including the one-edge case.
The right-boundary pair is required to exhaust the right attachments;
this is a literal source-incidence fact proved for Schur sources. All
row identities are derived from the real boundary-factor swap. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
variable {F R : Type} {n : ℕ}

noncomputable def terminalRowEquiv (R : Type) (n : ℕ) :
    PhysicalRow R n⊕Fin 1≃PhysicalRow R (n+1):=
  (Equiv.sumAssoc R (Fin (n+1)) (Fin 1)).trans
    (Equiv.sumCongr (Equiv.refl R) finSumFinEquiv)

 theorem terminalRowEquiv_source (v : R) :
    terminalRowEquiv R n (.inl (.inl v))=.inl v:=rfl

 theorem terminalRowEquiv_walk (v : Fin (n+1)) :
    terminalRowEquiv R n (.inl (.inr v))=.inr v.castSucc:=by
  apply congrArg Sum.inr
  apply Fin.ext
  rfl

 theorem terminalRowEquiv_new : terminalRowEquiv R n (.inr (0 : Fin 1))=.inr (Fin.last (n+1)):=by
  apply congrArg Sum.inr
  apply Fin.ext
  rfl

 theorem terminalFactorRow_old (a : F→ R⊕Fin 2) (b : Fin 2↪F)
    (ha : ∀u,a (b u)=.inr (1 : Fin 2))
    (hex : ∀f,a f=.inr (1 : Fin 2)→ f∈Set.range b)
    (π : Equiv.Perm (Fin 2)) (f : Factor F n) :
    factorRow a (n+1) (terminalFactorEquiv b π (.inl f))=
      terminalRowEquiv R n (.inl (factorRow a n f)):=by
  cases f with
  | inl f=>
    by_cases hf : f∈Set.range b
    · obtain ⟨u,rfl⟩:=hf
      rw [terminalFactorEquiv_boundary,singletonFactorRow_outgoing]
      change Sum.inr (Fin.last n).castSucc=
        terminalRowEquiv R n (.inl (Sum.map id (endpoint n) (a (b u))))
      rw [ha]
      change Sum.inr (Fin.last n).castSucc=terminalRowEquiv R n (.inl (.inr (Fin.last n)))
      rw [terminalRowEquiv_walk]
    · rw [terminalFactorEquiv_source_other b π f hf]
      change Sum.map id (endpoint (n+1)) (a f)=terminalRowEquiv R n (.inl (Sum.map id (endpoint n) (a f)))
      cases hfa : a f with
      | inl v=>rfl
      | inr v=>
        have hv : v=0:=by
          by_contra h0
          have hv1 : v=1:=by have h:=v.isLt;apply Fin.ext;omega
          rw [hv1] at hfa
          exact hf (hex f hfa)
        subst v
        change Sum.inr (0 : Fin (n+2))=terminalRowEquiv R n (.inl (.inr (0 : Fin (n+1))))
        rw [terminalRowEquiv_walk]
        rfl
  | inr f=>
    rcases f with ⟨e,u⟩
    rw [terminalFactorEquiv_old_gram]
    fin_cases u
    · change Sum.inr e.castSucc.castSucc=terminalRowEquiv R n (.inl (.inr e.castSucc))
      rw [terminalRowEquiv_walk]
    · change Sum.inr e.castSucc.castSucc=terminalRowEquiv R n (.inl (.inr e.castSucc))
      rw [terminalRowEquiv_walk]
    · change Sum.inr e.castSucc.succ=terminalRowEquiv R n (.inl (.inr e.succ))
      rw [terminalRowEquiv_walk]
      exact congrArg Sum.inr (Fin.ext rfl)
    · change Sum.inr e.castSucc.succ=terminalRowEquiv R n (.inl (.inr e.succ))
      rw [terminalRowEquiv_walk]
      exact congrArg Sum.inr (Fin.ext rfl)

 theorem terminalSlotRow_old (r : F→ℕ) (a : F→ R⊕Fin 2) (b : Fin 2↪F)
    (hb : ∀u,r (b u)=1) (ha : ∀u,a (b u)=.inr (1 : Fin 2))
    (hex : ∀f,a f=.inr (1 : Fin 2)→ f∈Set.range b)
    (π : Equiv.Perm (Fin 2)) (z : GlobalSlots (degree r n)) :
    factorRow a (n+1) (terminalSlotEquiv r b hb π (.inl z)).1=
      terminalRowEquiv R n (.inl (factorRow a n z.1)):=by
  rw [terminalSlotEquiv_factor]
  change factorRow a (n+1) (terminalFactorEquiv b π (.inl z.1))=_
  exact terminalFactorRow_old a b ha hex π z.1

 theorem terminalSlotRow_new (r : F→ℕ) (a : F→ R⊕Fin 2) (b : Fin 2↪F)
    (hb : ∀u,r (b u)=1) (ha : ∀u,a (b u)=.inr (1 : Fin 2))
    (π : Equiv.Perm (Fin 2)) (z : GramWickSlot 1) :
    factorRow a (n+1) (terminalSlotEquiv r b hb π (.inr z)).1=terminalRowEquiv R n (.inr (0 : Fin 1)):=by
  obtain ⟨⟨⟨e,s⟩,u⟩,rfl⟩:=(gramEndpointSlotEquiv 1).surjective z
  fin_cases e
  fin_cases s
  · change factorRow a (n+1) (terminalSlotEquiv r b hb π (.inr (gramOutgoingSlot 0 u))).1=_
    rw [terminalSlotEquiv_new_outgoing]
    change Sum.map id (endpoint (n+1)) (a (b (π.symm u)))=_
    rw [ha]
    change Sum.inr (Fin.last (n+1))=terminalRowEquiv R n (.inr (0 : Fin 1))
    rw [terminalRowEquiv_new]
  · change factorRow a (n+1) (terminalSlotEquiv r b hb π (.inr (gramIncomingSlot 0 u))).1=_
    rw [terminalSlotEquiv_new_incoming]
    change factorRow a (n+1) (.inr (gramIncomingSlot (Fin.last n) u).1)=_
    rw [singletonFactorRow_incoming,terminalRowEquiv_new]
    exact congrArg Sum.inr (Fin.ext rfl)

end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_terminal_singleton_row_kernel` -/

section

/-! The terminal surgery has precisely one new generated singleton row.
This follows from the original source-boundary exhaustion and the actual
colored-mate transport, including n=0. No sample pushout is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
variable {F R : Type} {n : ℕ}

noncomputable def terminalRowLabel (r : F→ℕ) (a : F→ R⊕Fin 2) (P : RawPairing r n)
    (v : PhysicalRow R (n+1)) : Quotient (rowSetoid r a n P)⊕Fin 1:=
  Sum.map (Quotient.mk _) id ((terminalRowEquiv R n).symm v)

 theorem terminalRowLabel_old (r : F→ℕ) (a : F→ R⊕Fin 2) (P : RawPairing r n) (v : PhysicalRow R n) :
    terminalRowLabel r a P (terminalRowEquiv R n (.inl v))=.inl (Quotient.mk _ v):=by
  simp only [terminalRowLabel,Equiv.symm_apply_apply,Sum.map_inl]

 theorem terminalRowLabel_new (r : F→ℕ) (a : F→ R⊕Fin 2) (P : RawPairing r n) (v : Fin 1) :
    terminalRowLabel r a P (terminalRowEquiv R n (.inr v))=.inr v:=by
  simp only [terminalRowLabel,Equiv.symm_apply_apply,Sum.map_inr,id_eq]

section Kernel
variable (r : F→ℕ) (a : F→ R⊕Fin 2) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
  (ha : ∀u,a (b u)=.inr (1 : Fin 2))
  (hex : ∀f,a f=.inr (1 : Fin 2)→ f∈Set.range b)
  (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
include ha hex

 theorem terminalRowSetoid_le_label :
    rowSetoid r a (n+1) (terminalRawInsert r b hb π P)≤ Setoid.ker (terminalRowLabel r a P):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    obtain ⟨v,rfl⟩:=(terminalSlotEquiv r b hb π).surjective z
    cases v with
    | inl z=>
      change terminalRowLabel r a P
        (factorRow a (n+1) ((terminalRawInsert r b hb π P).val (terminalSlotEquiv r b hb π (.inl z))).1)=_
      rw [terminalRawInsert_old,terminalSlotRow_old r a b hb ha hex π,terminalSlotRow_old r a b hb ha hex π,
        terminalRowLabel_old,terminalRowLabel_old]
      exact congrArg Sum.inl (Quotient.sound (rowSetoid_mate r a n P z))
    | inr z=>
      change terminalRowLabel r a P
        (factorRow a (n+1) ((terminalRawInsert r b hb π P).val (terminalSlotEquiv r b hb π (.inr z))).1)=_
      rw [terminalRawInsert_new,terminalSlotRow_new r a b hb ha π,terminalSlotRow_new r a b hb ha π]

 theorem terminalRowSetoid_old_lift : rowSetoid r a n P≤
    Setoid.comap (fun v=>terminalRowEquiv R n (.inl v))
      (rowSetoid r a (n+1) (terminalRawInsert r b hb π P)):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have hg:=rowSetoid_mate r a (n+1) (terminalRawInsert r b hb π P)
      (terminalSlotEquiv r b hb π (.inl z))
    rw [terminalRawInsert_old,terminalSlotRow_old r a b hb ha hex π,terminalSlotRow_old r a b hb ha hex π] at hg
    exact hg

 theorem terminalRowLabel_kernel_le : Setoid.ker (terminalRowLabel r a P)≤
    rowSetoid r a (n+1) (terminalRawInsert r b hb π P):=by
  intro x y h
  obtain ⟨v,rfl⟩:=(terminalRowEquiv R n).surjective x
  obtain ⟨w,rfl⟩:=(terminalRowEquiv R n).surjective y
  cases v with
  | inl v=>
    cases w with
    | inl w=>
      change terminalRowLabel r a P (terminalRowEquiv R n (.inl v))=
        terminalRowLabel r a P (terminalRowEquiv R n (.inl w)) at h
      rw [terminalRowLabel_old,terminalRowLabel_old] at h
      exact terminalRowSetoid_old_lift r a b hb ha hex π P (Quotient.exact (Sum.inl.inj h))
    | inr w=>
      change terminalRowLabel r a P (terminalRowEquiv R n (.inl v))=
        terminalRowLabel r a P (terminalRowEquiv R n (.inr w)) at h
      rw [terminalRowLabel_old,terminalRowLabel_new] at h
      cases h
  | inr v=>
    cases w with
    | inl w=>
      change terminalRowLabel r a P (terminalRowEquiv R n (.inr v))=
        terminalRowLabel r a P (terminalRowEquiv R n (.inl w)) at h
      rw [terminalRowLabel_new,terminalRowLabel_old] at h
      cases h
    | inr w=>
      have hw : w=v:=Subsingleton.elim _ _
      subst w
      exact (rowSetoid r a (n+1) (terminalRawInsert r b hb π P)).refl _

noncomputable def terminalRowQuotientMap :
    Quotient (rowSetoid r a (n+1) (terminalRawInsert r b hb π P))→ Quotient (rowSetoid r a n P)⊕Fin 1:=
  Quotient.lift (terminalRowLabel r a P) (fun _ _ h=>terminalRowSetoid_le_label r a b hb ha hex π P h)

noncomputable def terminalRowQuotientEquiv :
    Quotient (rowSetoid r a (n+1) (terminalRawInsert r b hb π P))≃Quotient (rowSetoid r a n P)⊕Fin 1:=by
  apply Equiv.ofBijective (terminalRowQuotientMap r a b hb ha hex π P)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x=>
      induction y using Quotient.inductionOn with
      | h y=>intro h;exact Quotient.sound (terminalRowLabel_kernel_le r a b hb ha hex π P h)
  · intro x
    cases x with
    | inl v=>
      induction v using Quotient.inductionOn with
      | h v=>exact ⟨Quotient.mk _ (terminalRowEquiv R n (.inl v)),terminalRowLabel_old r a P v⟩
    | inr v=>exact ⟨Quotient.mk _ (terminalRowEquiv R n (.inr v)),terminalRowLabel_new r a P v⟩

 theorem terminalRawInsert_generated_singleton (v : PhysicalRow R (n+1))
    (hv : (rowSetoid r a (n+1) (terminalRawInsert r b hb π P)).r v
      (terminalRowEquiv R n (.inr (0 : Fin 1)))) : v=terminalRowEquiv R n (.inr (0 : Fin 1)):=by
  have hl:=terminalRowSetoid_le_label r a b hb ha hex π P hv
  obtain ⟨w,rfl⟩:=(terminalRowEquiv R n).surjective v
  cases w with
  | inl w=>
    change terminalRowLabel r a P (terminalRowEquiv R n (.inl w))=
      terminalRowLabel r a P (terminalRowEquiv R n (.inr (0 : Fin 1))) at hl
    rw [terminalRowLabel_old,terminalRowLabel_new] at hl
    cases hl
  | inr w=>exact congrArg (fun u : Fin 1=>terminalRowEquiv R n (.inr u)) (Subsingleton.elim _ _)
end Kernel

 theorem terminalRowQuotient_card [Finite R] (r : F→ℕ) (a : F→ R⊕Fin 2)
    (b : Fin 2↪F) (hb : ∀u,r (b u)=1) (ha : ∀u,a (b u)=.inr (1 : Fin 2))
    (hex : ∀f,a f=.inr (1 : Fin 2)→ f∈Set.range b)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) :
    Nat.card (Quotient (rowSetoid r a (n+1) (terminalRawInsert r b hb π P)))=
      Nat.card (Quotient (rowSetoid r a n P))+1:=by
  rw [Nat.card_congr (terminalRowQuotientEquiv r a b hb ha hex π P),Nat.card_sum,Nat.card_fin]

end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_singleton_site_stability` -/

section

/-! Singleton sites of the original physical rows are stable under a
true singleton insertion. Every retained site keeps exactly its old
singleton status; the new site is the only additional singleton. This
is derived from the complete generated kernels and permits a canonical
chronological strip reader without a list of removal addresses. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
variable {F R : Type} {n : ℕ}

def PhysicalRowSingleton (r : F→ℕ) (a : F→ R⊕Fin 2) (P : RawPairing r n)
    (v : PhysicalRow R n) : Prop:=∀w,(rowSetoid r a n P).r w v→ w=v

 theorem singletonPhysicalRow_old_iff (r : F→ℕ) (a : F→ R⊕Fin 2)
    (e : Fin n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (v : PhysicalRow R n) :
    PhysicalRowSingleton r a (singletonRawInsert r e π P) (singletonRowEquiv e (.inl v))↔
      PhysicalRowSingleton r a P v:=by
  constructor
  · intro h w hw
    have hu:=h (singletonRowEquiv e (.inl w)) (singletonRowSetoid_old_lift r a e π P hw)
    exact Sum.inl.inj ((singletonRowEquiv e).injective hu)
  · intro h u hu
    have hh:=singletonRowSetoid_le_label r a e π P hu
    obtain ⟨w,rfl⟩:=(singletonRowEquiv e).surjective u
    cases w with
    | inl w=>
      change singletonRowLabel r a e P (singletonRowEquiv e (.inl w))=
        singletonRowLabel r a e P (singletonRowEquiv e (.inl v)) at hh
      rw [singletonRowLabel_old,singletonRowLabel_old] at hh
      exact congrArg (fun z=>singletonRowEquiv e (.inl z)) (h w (Quotient.exact (Sum.inl.inj hh)))
    | inr w=>
      change singletonRowLabel r a e P (singletonRowEquiv e (.inr w))=
        singletonRowLabel r a e P (singletonRowEquiv e (.inl v)) at hh
      rw [singletonRowLabel_new,singletonRowLabel_old] at hh
      cases hh

 theorem singletonPhysicalRow_new (r : F→ℕ) (a : F→ R⊕Fin 2)
    (e : Fin n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) :
    PhysicalRowSingleton r a (singletonRawInsert r e π P) (singletonRowEquiv e (.inr (0 : Fin 1))):=
  singletonRawInsert_generated_singleton r a e π P

 theorem singletonPhysicalRow_cases (r : F→ℕ) (a : F→ R⊕Fin 2)
    (e : Fin n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (v : PhysicalRow R (n+1)) :
    PhysicalRowSingleton r a (singletonRawInsert r e π P) v↔
      (∃w,PhysicalRowSingleton r a P w ∧v=singletonRowEquiv e (.inl w))∨
      v=singletonRowEquiv e (.inr (0 : Fin 1)):=by
  obtain ⟨w,rfl⟩:=(singletonRowEquiv e).surjective v
  cases w with
  | inl w=>
    constructor
    · intro h
      exact Or.inl ⟨w,(singletonPhysicalRow_old_iff r a e π P w).mp h,rfl⟩
    · rintro (⟨z,hz,h⟩|h)
      · have he:=Sum.inl.inj ((singletonRowEquiv e).injective h)
        subst z
        exact (singletonPhysicalRow_old_iff r a e π P w).mpr hz
      · have he:=(singletonRowEquiv e).injective h
        cases he
  | inr j=>
    have hj : j=0:=Subsingleton.elim _ _
    subst j
    exact iff_of_true (singletonPhysicalRow_new r a e π P) (Or.inr rfl)

section Terminal
variable (r : F→ℕ) (a : F→ R⊕Fin 2) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
  (ha : ∀u,a (b u)=.inr (1 : Fin 2))
  (hex : ∀f,a f=.inr (1 : Fin 2)→ f∈Set.range b)
  (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
include ha hex

 theorem terminalPhysicalRow_old_iff (v : PhysicalRow R n) :
    PhysicalRowSingleton r a (terminalRawInsert r b hb π P) (terminalRowEquiv R n (.inl v))↔
      PhysicalRowSingleton r a P v:=by
  constructor
  · intro h w hw
    have hu:=h (terminalRowEquiv R n (.inl w)) (terminalRowSetoid_old_lift r a b hb ha hex π P hw)
    exact Sum.inl.inj ((terminalRowEquiv R n).injective hu)
  · intro h u hu
    have hh:=terminalRowSetoid_le_label r a b hb ha hex π P hu
    obtain ⟨w,rfl⟩:=(terminalRowEquiv R n).surjective u
    cases w with
    | inl w=>
      change terminalRowLabel r a P (terminalRowEquiv R n (.inl w))=
        terminalRowLabel r a P (terminalRowEquiv R n (.inl v)) at hh
      rw [terminalRowLabel_old,terminalRowLabel_old] at hh
      exact congrArg (fun z=>terminalRowEquiv R n (.inl z)) (h w (Quotient.exact (Sum.inl.inj hh)))
    | inr w=>
      change terminalRowLabel r a P (terminalRowEquiv R n (.inr w))=
        terminalRowLabel r a P (terminalRowEquiv R n (.inl v)) at hh
      rw [terminalRowLabel_new,terminalRowLabel_old] at hh
      cases hh

 theorem terminalPhysicalRow_new :
    PhysicalRowSingleton r a (terminalRawInsert r b hb π P) (terminalRowEquiv R n (.inr (0 : Fin 1))):=
  terminalRawInsert_generated_singleton r a b hb ha hex π P
end Terminal
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_terminal_singleton_labels` -/

section

/-! Actual class labels of a terminal smoothing split into the full
old labels and one arbitrary sample label. All unrelated numerical
coincidences remain allowed, and every retained circle value is fixed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
variable {F R C : Type} {n d m : ℕ}
section Labels
variable (r : F→ℕ) (a : F→ R⊕Fin 2) (fc : F→ C) (U : Setoid C)
  (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
  (ha : ∀u,a (b u)=.inr (1 : Fin 2))
  (hex : ∀f,a f=.inr (1 : Fin 2)→ f∈Set.range b)
  (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)

 theorem terminalRowQuotient_old (v : PhysicalRow R n) :
    terminalRowQuotientEquiv r a b hb ha hex π P (Quotient.mk _ (terminalRowEquiv R n (.inl v)))=
      .inl (Quotient.mk _ v):=terminalRowLabel_old r a P v

 theorem terminalCircleQuotient_old (v : PhysicalCircle C n) :
    terminalCircleQuotientEquiv r fc U b hb π P (Quotient.mk _ (terminalCircleSection C n v))=
      Quotient.mk _ v:=terminalCircleLabel_old r fc U b π P v

 theorem terminalRowQuotient_symm_old (v : PhysicalRow R n) :
    (terminalRowQuotientEquiv r a b hb ha hex π P).symm (.inl (Quotient.mk _ v))=
      Quotient.mk _ (terminalRowEquiv R n (.inl v)):=by
  apply (terminalRowQuotientEquiv r a b hb ha hex π P).injective
  rw [Equiv.apply_symm_apply,terminalRowQuotient_old]

 theorem terminalCircleQuotient_symm_old (v : PhysicalCircle C n) :
    (terminalCircleQuotientEquiv r fc U b hb π P).symm (Quotient.mk _ v)=
      Quotient.mk _ (terminalCircleSection C n v):=by
  apply (terminalCircleQuotientEquiv r fc U b hb π P).injective
  rw [Equiv.apply_symm_apply,terminalCircleQuotient_old]

noncomputable def terminalLabelsSplit
    (X : NumericalLabels r a fc U (n+1) (terminalRawInsert r b hb π P) d m) :
    NumericalLabels r a fc U n P d m×Fin m:=
  ((fun q=>X.1 ((terminalRowQuotientEquiv r a b hb ha hex π P).symm (.inl q)),
    fun c=>X.2 ((terminalCircleQuotientEquiv r fc U b hb π P).symm c)),
    X.1 ((terminalRowQuotientEquiv r a b hb ha hex π P).symm (.inr (0 : Fin 1))))

noncomputable def terminalLabelsMerge (Y : NumericalLabels r a fc U n P d m×Fin m) :
    NumericalLabels r a fc U (n+1) (terminalRawInsert r b hb π P) d m:=
  (fun q=>Sum.elim Y.1.1 (fun _=>Y.2) (terminalRowQuotientEquiv r a b hb ha hex π P q),
    fun c=>Y.1.2 (terminalCircleQuotientEquiv r fc U b hb π P c))

 theorem terminalLabelsSplit_merge (Y : NumericalLabels r a fc U n P d m×Fin m) :
    terminalLabelsSplit r a fc U b hb ha hex π P (terminalLabelsMerge r a fc U b hb ha hex π P Y)=Y:=by
  apply Prod.ext
  · apply Prod.ext <;> funext q <;>
      simp only [terminalLabelsSplit,terminalLabelsMerge,Equiv.apply_symm_apply,Sum.elim_inl]
  · simp only [terminalLabelsSplit,terminalLabelsMerge,Equiv.apply_symm_apply,Sum.elim_inr]

 theorem terminalLabelsMerge_split
    (X : NumericalLabels r a fc U (n+1) (terminalRawInsert r b hb π P) d m) :
    terminalLabelsMerge r a fc U b hb ha hex π P (terminalLabelsSplit r a fc U b hb ha hex π P X)=X:=by
  apply Prod.ext
  · funext q
    cases hq : terminalRowQuotientEquiv r a b hb ha hex π P q with
    | inl q'=>
      change Sum.elim (fun v=>X.1 ((terminalRowQuotientEquiv r a b hb ha hex π P).symm (.inl v)))
        (fun _=>X.1 ((terminalRowQuotientEquiv r a b hb ha hex π P).symm (.inr (0 : Fin 1))))
        (terminalRowQuotientEquiv r a b hb ha hex π P q)=X.1 q
      rw [hq]
      exact congrArg X.1 (by rw [←hq,Equiv.symm_apply_apply])
    | inr j=>
      have hj : j=0:=Subsingleton.elim _ _
      subst j
      change Sum.elim (fun v=>X.1 ((terminalRowQuotientEquiv r a b hb ha hex π P).symm (.inl v)))
        (fun _=>X.1 ((terminalRowQuotientEquiv r a b hb ha hex π P).symm (.inr (0 : Fin 1))))
        (terminalRowQuotientEquiv r a b hb ha hex π P q)=X.1 q
      rw [hq]
      exact congrArg X.1 (by rw [←hq,Equiv.symm_apply_apply])
  · funext c
    exact congrArg X.2 ((terminalCircleQuotientEquiv r fc U b hb π P).symm_apply_apply c)

noncomputable def terminalNumericalLabelsEquiv :
    NumericalLabels r a fc U (n+1) (terminalRawInsert r b hb π P) d m≃
      NumericalLabels r a fc U n P d m×Fin m where
  toFun:=terminalLabelsSplit r a fc U b hb ha hex π P
  invFun:=terminalLabelsMerge r a fc U b hb ha hex π P
  left_inv:=terminalLabelsMerge_split r a fc U b hb ha hex π P
  right_inv:=terminalLabelsSplit_merge r a fc U b hb ha hex π P

 theorem terminalLabelsSplit_old_row
    (X : NumericalLabels r a fc U (n+1) (terminalRawInsert r b hb π P) d m) (v : PhysicalRow R n) :
    (terminalLabelsSplit r a fc U b hb ha hex π P X).1.1 (Quotient.mk _ v)=
      X.1 (Quotient.mk _ (terminalRowEquiv R n (.inl v))):=by
  change X.1 ((terminalRowQuotientEquiv r a b hb ha hex π P).symm (.inl (Quotient.mk _ v)))=_
  rw [terminalRowQuotient_symm_old]

 theorem terminalLabelsSplit_old_circle
    (X : NumericalLabels r a fc U (n+1) (terminalRawInsert r b hb π P) d m) (v : PhysicalCircle C n) :
    (terminalLabelsSplit r a fc U b hb ha hex π P X).1.2 (Quotient.mk _ v)=
      X.2 (Quotient.mk _ (terminalCircleSection C n v)):=by
  change X.2 ((terminalCircleQuotientEquiv r fc U b hb π P).symm (Quotient.mk _ v))=_
  rw [terminalCircleQuotient_symm_old]

 theorem terminalLabelsMerge_old_row (Y : NumericalLabels r a fc U n P d m) (v : Fin m)
    (q : PhysicalRow R n) :
    (terminalLabelsMerge r a fc U b hb ha hex π P (Y,v)).1
      (Quotient.mk _ (terminalRowEquiv R n (.inl q)))=Y.1 (Quotient.mk _ q):=by
  change Sum.elim Y.1 (fun _=>v)
    (terminalRowQuotientEquiv r a b hb ha hex π P (Quotient.mk _ (terminalRowEquiv R n (.inl q))))=_
  rw [terminalRowQuotient_old]
  rfl

 theorem terminalLabelsMerge_circle_at (Y : NumericalLabels r a fc U n P d m) (v : Fin m)
    (c : PhysicalCircle C (n+1)) :
    (terminalLabelsMerge r a fc U b hb ha hex π P (Y,v)).2 (Quotient.mk _ c)=
      Y.2 (Quotient.mk _ (terminalCircleCollapse fc b π c)):=rfl
end Labels
end EllipsoidFitting.Graph.StationaryGramSource

end
