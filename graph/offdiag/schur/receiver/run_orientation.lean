import graph.offdiag.schur.normal.incidence_equiv
import graph.offdiag.schur.root.circle
import graph.offdiag.schur.receiver.incidence_iff
import graph.projection_obstruction

/-!
# Run orientation

This module collects the following parts, each in its own section:

- `circle_kind`: Actual kind of a normal shared source-circle receiver
- `run_orientation`: One actual receiver interval for a diagonal-source normal run
-/

/-! ## `circle_kind` -/

section

/-! # Actual kind of a normal shared source-circle receiver

A shared source circle between different original source samples cannot
have a single H₂ output circle as its normal partner. After the two true
source boundary labels are cut, only interior source and Gram circles
remain. These alternatives are derived from the original factor chart.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*} {d m : ℕ}

/-- A literal interior source circle contains only its actual old source
factors; the added boundary factors have indices zero or one. -/
theorem factor_source_of_interior_circle (τ : I→ FramedShape) (l : I→ℕ)
    (f : Factor τ l) (b : I) (c : Fin ((τ b).interior+2)) (hc : 2≤ c.val)
    (hf : factorCircle τ l f=.inl ⟨b,c⟩) :
    ∃q : Fin (τ b).squares,f=.inl ⟨b,.inl (.inl (q,c))⟩:=by
  cases f with
  | inr b'=>cases hf
  | inl f=>
    rcases f with ⟨b',f⟩
    cases f with
    | inr g=>cases hf
    | inl f=>
      cases f with
      | inr v=>
        have he:=congrArg (fun y : SourceCircles τ=>y.2.val) (Sum.inl.inj hf)
        change v.val=c.val at he
        have hv:=v.isLt
        omega
      | inl f=>
        rcases f with ⟨q,c'⟩
        have hh:=Sum.inl.inj hf
        have hb:=congrArg Sigma.fst hh
        change b'=b at hb
        subst b'
        have hcc : c'=c:=Fin.ext (congrArg (fun y : SourceCircles τ=>y.2.val) hh)
        subst c'
        exact ⟨q,rfl⟩

/-- Two genuinely different source sample endpoints cannot both mate into
one output H₂ circle, since both output slots have its SAME physical sample. -/
theorem normal_source_shared_circle_not_root
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (b : I) (q q' : Fin (τ b).squares) (hqq : q≠q')
    (c : Fin ((τ b).interior+2)) (hc : 2≤ c.val)
    (hqc : 0<(τ b).edge q c) (hq'c : 0<(τ b).edge q' c) (b' : I) :
    ¬TwoCircleFiber τ l C D x (.inl ⟨b,c⟩) (.inr (.inr b')):=by
  intro hcircle
  let v : VerticalRootPairGramWick.SourceRowSlots (τ b) q:=⟨c,⟨0,hqc⟩⟩
  let v' : VerticalRootPairGramWick.SourceRowSlots (τ b) q':=⟨c,⟨0,hq'c⟩⟩
  have hcol:=source_interior_circle_mate_of_twoFiber τ l S C A D x W b q v hc _ hcircle
  have hcol':=source_interior_circle_mate_of_twoFiber τ l S C A D x W b q' v' hc _ hcircle
  have hf:=factor_eq_root_of_circle τ l _ b' hcol
  have hf':=factor_eq_root_of_circle τ l _ b' hcol'
  have hs:=congrArg Prod.fst (W.property (sourceSlot τ l x b q v))
  have hs':=congrArg Prod.fst (W.property (sourceSlot τ l x b q' v'))
  change (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
    (fun b=>A b 0) x (W.val.val (sourceSlot τ l x b q v)).1).1=S b q at hs
  change (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
    (fun b=>A b 0) x (W.val.val (sourceSlot τ l x b q' v')).1).1=S b q' at hs'
  rw [hf] at hs
  rw [hf'] at hs'
  change A b' 0=S b q at hs
  change A b' 0=S b q' at hs'
  exact hqq ((S b).injective (hs.symm.trans hs'))

/-- The protected source-boundary labels are literal original coordinates.
No independently supplied receiver kind or target copy is used. -/
theorem normal_source_shared_circle_partner_kind
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (b : I) (q q' : Fin (τ b).squares) (hqq : q≠q')
    (c : Fin ((τ b).interior+2)) (hc : 2≤ c.val)
    (hqc : 0<(τ b).edge q c) (hq'c : 0<(τ b).edge q' c)
    (t : Circle τ l) (hcircle : TwoCircleFiber τ l C D x (.inl ⟨b,c⟩) t)
    (hcut : ∀(b' : I)(u : Fin 2),circleLabel τ l C D x t≠C b' ⟨u.val,by have hu:=u.isLt;omega⟩) :
    (∃(b' : I)(c' : Fin ((τ b').interior+2)),2≤ c'.val ∧ t=.inl ⟨b',c'⟩) ∨
      ∃(b' : I)(e : Fin (l b'))(u : Fin 2),t=.inr (.inl ⟨b',(e,u)⟩):=by
  cases t with
  | inl t=>
    rcases t with ⟨b',c'⟩
    have hcc : 2≤ c'.val:=by
      by_contra hn
      have hu : c'.val<2:=by omega
      apply hcut b' ⟨c'.val,hu⟩
      rfl
    exact Or.inl ⟨b',c',hcc,rfl⟩
  | inr t=>
    cases t with
    | inl t=>rcases t with ⟨b',e,u⟩;exact Or.inr ⟨b',e,u,rfl⟩
    | inr b'=>exact False.elim (normal_source_shared_circle_not_root τ l S C A D x W
        b q q' hqq c hc hqc hq'c b' hcircle)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `run_orientation` -/

section

/-! # One actual receiver interval for a diagonal-source normal run

The row and circle images are the actual two-point numerical fiber
partners. Original Wick mates derive adjacency, and source injectivity
derives simplicity. Kind/copy and one global orientation are conclusions.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite VerticalRepeatedRowSplit
open VerticalRootPairGramWick (normalFiberPartner normalFiberPartner_spec normalFiberPartner_injective)
variable {I : Type*} [Fintype I] {d m : ℕ}

omit [Fintype I] in
theorem receiverLadderRow_covers (r l : I→ℕ) (Y : StemReceiverRow r l) :
    ∃(t : I⊕I)(a : Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.receiverLadderLength r l t)),Y=receiverLadderRow r l t a:=by
  cases Y with
  | inl Y=>exact ⟨.inl Y.1,Y.2,rfl⟩
  | inr Y=>exact ⟨.inr Y.1,Y.2,rfl⟩

omit [Fintype I] in
/-- The actual entering mates at one shared original source circle force
one adjacent step in the genuine receiver ladders. -/
theorem normal_source_neighbors_receiver_adjacent
    (σ : I→ FramedShape) (r l : I→ℕ)
    (S : ∀b,Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).squares ↪ Fin m)
    (C : ∀b,Fin ((EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S C A D x)
    (b : I) (q q' : Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).squares) (hqq : q≠q')
    (c : Fin ((EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).interior+2)) (hc : 2≤ c.val)
    (hqc : 0<(EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).edge q c) (hq'c : 0<(EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).edge q' c)
    (Y Y' : StemReceiverRow r l)
    (hr : TwoRowFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A (.inl ⟨b,q⟩) (stemReceiverPhysical σ r l Y))
    (hr' : TwoRowFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A (.inl ⟨b,q'⟩) (stemReceiverPhysical σ r l Y'))
    (t : Circle (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l)
    (ht : TwoCircleFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x (.inl ⟨b,c⟩) t)
    (hcut : ∀(j : I)(u : Fin 2),circleLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x t≠
      C j ⟨u.val,by have hu:=u.isLt;omega⟩) :
    VerticalRootPairGramWick.StemReceiverAdjacent r l Y Y':=by
  let u : VerticalRootPairGramWick.SourceRowSlots (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b) q:=⟨c,⟨0,hqc⟩⟩
  let v : VerticalRootPairGramWick.SourceRowSlots (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b) q':=⟨c,⟨0,hq'c⟩⟩
  have hrow:=source_row_mate_of_twoFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S C A D x W b q _ hr u
  have hrow':=source_row_mate_of_twoFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S C A D x W b q' _ hr' v
  have hcircle:=source_interior_circle_mate_of_twoFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S C A D x W b q u hc t ht
  have hcircle':=source_interior_circle_mate_of_twoFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S C A D x W b q' v hc t ht
  have hne : Y≠Y':=by
    intro he
    have hss:=hr.sameLabel.trans
      ((congrArg (rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A)
        (congrArg (stemReceiverPhysical σ r l) he)).trans hr'.sameLabel.symm)
    change S b q=S b q' at hss
    exact hqq ((S b).injective hss)
  obtain ⟨T,a,rfl⟩:=receiverLadderRow_covers r l Y
  obtain ⟨T',a',rfl⟩:=receiverLadderRow_covers r l Y'
  apply receiver_actual_shared_circle_adjacent σ r l (fun j=>(x j).1) C D x T T' a a'
    (W.val.val (sourceSlot (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l x b q u))
    (W.val.val (sourceSlot (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l x b q' v)) hrow hrow' hne
    (hcircle.trans hcircle'.symm)
  intro j w he
  apply hcut j w
  exact (congrArg (circleLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x) hcircle).symm.trans he

/-- Normality and the actual protected-label cut construct the whole
receiver run. No independently supplied image, copy, or orientation enters. -/
theorem exists_actual_normal_source_receiver_run
    (σ : I→ FramedShape) (r l : I→ℕ)
    (S : ∀b,Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).squares ↪ Fin m)
    (C : ∀b,Fin ((EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S C A D x)
    (b : I) (n : ℕ) (q : Fin (n+1)↪Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).squares)
    (c : Fin n→ Fin ((EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).interior+2))
    (hc : ∀a,2≤(c a).val)
    (hleft : ∀a,0<(EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).edge (q a.castSucc) (c a))
    (hright : ∀a,0<(EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).edge (q a.succ) (c a))
    (hrows : ∀a,Nat.card {Y : Row (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l //
      rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A Y=S b (q a)}=2)
    (hprotect : ∀a,S b (q a)∉protectedSourceSampleLabels σ r l S A)
    (hcircles : ∀a,Nat.card {t : Circle (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l //
      circleLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x t=C b (c a)}=2)
    (hcut : ∀(a : Fin n)(j : I)(u : Fin 2),C b (c a)≠
      C j ⟨u.val,by have hu:=u.isLt;omega⟩) :
    ∃F : Fin (n+1)→ StemReceiverRow r l,
      (∀a,stemReceiverPhysical σ r l (F a)=normalFiberPartner
        (rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A) (.inl ⟨b,q a⟩)) ∧
      Function.Injective F ∧
      (∀a,∀u : VerticalRootPairGramWick.SourceRowSlots (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b) (q a),
        factorRow (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (W.val.val (sourceSlot (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l x b (q a) u)).1=
          stemReceiverPhysical σ r l (F a)) ∧
      (∀a : Fin n,VerticalRootPairGramWick.StemReceiverAdjacent r l (F a.castSucc) (F a.succ)) ∧
      (∀a,VerticalRootPairGramWick.stemReceiverTag r l (F a)=
        VerticalRootPairGramWick.stemReceiverTag r l (F ⟨0,by omega⟩)) ∧
      ((∀a,VerticalRootPairGramWick.stemReceiverDepth r l (F a)=
        VerticalRootPairGramWick.stemReceiverDepth r l (F ⟨0,by omega⟩)+a.val) ∨
       (∀a,VerticalRootPairGramWick.stemReceiverDepth r l (F a)+a.val=
        VerticalRootPairGramWick.stemReceiverDepth r l (F ⟨0,by omega⟩))) :=by
  have hF (a : Fin (n+1)) : ∃Y : StemReceiverRow r l,
      stemReceiverPhysical σ r l Y=normalFiberPartner
        (rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A) (.inl ⟨b,q a⟩):=by
    have hp:=normalFiberPartner_spec (rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A) (.inl ⟨b,q a⟩) (hrows a)
    apply unprotected_row_eq_stemReceiver σ r l S A
    rw [hp.1]
    exact hprotect a
  choose F hF using hF
  have htwo (a : Fin (n+1)) : TwoRowFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A
      (.inl ⟨b,q a⟩) (stemReceiverPhysical σ r l (F a)):=by
    rw [hF a]
    have hp:=normalFiberPartner_spec (rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A) (.inl ⟨b,q a⟩) (hrows a)
    exact ⟨hp.1.symm,Ne.symm hp.2.1,hp.2.2⟩
  have hinj : Function.Injective F:=by
    intro a a' he
    have hp : normalFiberPartner (rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A) (.inl ⟨b,q a⟩)=
        normalFiberPartner (rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A) (.inl ⟨b,q a'⟩):=
      (hF a).symm.trans ((congrArg (stemReceiverPhysical σ r l) he).trans (hF a'))
    have hh:=normalFiberPartner_injective (rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A) hp
    have hv:=congrArg (fun z : EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceRows (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r)=>z.2.val) (Sum.inl.inj hh)
    exact q.injective (Fin.ext hv)
  have hmate (a : Fin (n+1)) (u : VerticalRootPairGramWick.SourceRowSlots (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b) (q a)) :
      factorRow (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (W.val.val (sourceSlot (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l x b (q a) u)).1=
        stemReceiverPhysical σ r l (F a):=
    source_row_mate_of_twoFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S C A D x W b (q a) _ (htwo a) u
  have hadj (a : Fin n) : VerticalRootPairGramWick.StemReceiverAdjacent r l (F a.castSucc) (F a.succ):=by
    let t:=normalFiberPartner (circleLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x) (.inl ⟨b,c a⟩)
    have hp:=normalFiberPartner_spec (circleLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x) (.inl ⟨b,c a⟩) (hcircles a)
    have ht : TwoCircleFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x (.inl ⟨b,c a⟩) t:=
      ⟨hp.1.symm,Ne.symm hp.2.1,hp.2.2⟩
    have hqq : q a.castSucc≠q a.succ:=by
      intro he
      have hh:=congrArg (fun z : Fin (n+1)=>z.val) (q.injective he)
      change a.val=a.val+1 at hh
      omega
    apply normal_source_neighbors_receiver_adjacent σ r l S C A D x W b _ _ hqq (c a) (hc a)
      (hleft a) (hright a) (F a.castSucc) (F a.succ) (htwo a.castSucc) (htwo a.succ) t ht
    intro j u he
    apply hcut a j u
    exact hp.1.symm.trans he
  have horient:=VerticalRootPairGramWick.injective_stem_receiver_run F hinj hadj
  exact ⟨F,hF,hinj,hmate,hadj,horient.1,horient.2⟩

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
