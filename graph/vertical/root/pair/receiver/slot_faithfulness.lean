import graph.vertical.root.pair.stem.neighbor_transport
import graph.vertical.root.pair.gram.normal_trace_circles
import graph.coefficient_contraction
import graph.vertical.root.pair.backbone.slot_chart
import graph.vertical.root.pair.normal.incidence_equiv

/-!
# Slot faithfulness

This module collects the following parts, each in its own section:

- `continuation`: Actual receiver-kind and depth continuation along a normal source
- `run_orientation`: One literal kind, copy, and orientation for a simple receiver run
- `ladder_chart`: Canonical physical ladder charts for both actual receiver kinds
- `ladder_incidence`: The canonical receiver ladder has exactly its original incidences
- `slot_faithfulness`: Actual receiver vertices determine the original Gaussian slot
-/

/-! ## `continuation` -/

section

/-! # Actual receiver-kind and depth continuation along a normal source

The two receiver branches are source backbones and free Gram positions.
Actual shared-circle mates rule out a branch change. The genuine cyclic
trace excludes outer singleton ports, and the two proved adjacency charts
derive the next literal depth. No independently selected run path is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite VerticalRepeatedRowSplit OriginalEstimatesProof

variable {B : Type*}

def stemReceiverCopy (r l : B→ℕ) : StemReceiverRow r l→ B:=Sum.elim Sigma.fst Sigma.fst

theorem stemReceiverPhysical_copy (σ : B→ FramedShape) (r l : B→ℕ) (x : StemReceiverRow r l) :
    physicalRowCopy (stemFamily σ r) l (stemReceiverPhysical σ r l x)=stemReceiverCopy r l x := by
  cases x <;> rfl

def StemReceiverAdjacent (r l : B→ℕ) (x y : StemReceiverRow r l) : Prop:=
  (∃(b : B) (a a' : Fin (r b+1)),x=Sum.inl ⟨b,a⟩ ∧ y=Sum.inl ⟨b,a'⟩ ∧
    (a.val+1=a'.val ∨ a'.val+1=a.val)) ∨
  (∃(b : B) (a a' : Fin (l b)),x=Sum.inr ⟨b,a⟩ ∧ y=Sum.inr ⟨b,a'⟩ ∧
    (a.val+1=a'.val ∨ a'.val+1=a.val))

private theorem sourceRowSlots_circle_source (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (τ b).squares) (z : PhysicalRowSlots τ k l (Sum.inl ⟨b,q⟩)) :
    ∃c : SourceCircles τ,factorCircle τ l z.val.1=Sum.inl c := by
  obtain ⟨u,hu⟩:=sourceSlot_covers τ k l b q z
  rw [←hu]
  exact ⟨⟨b,u.1.succ.succ⟩,rfl⟩

private theorem freeRowSlots_circle_not_source (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (l b)) (z : PhysicalRowSlots τ k l (Sum.inr ⟨b,q.castSucc⟩))
    (c : SourceCircles τ) : factorCircle τ l z.val.1≠Sum.inl c := by
  obtain ⟨u,hu⟩:=freeRowSlot_covers τ k l b q z.val z.property
  rw [←hu]
  change factorCircle τ l (freeRowFactor τ l b q u)≠Sum.inl c
  unfold freeRowFactor
  split_ifs with hu hq
  · simp only [factorCircle,hu,dite_eq_left]
    intro h
    cases h
  · intro h
    cases h
  · intro h
    cases h

private def walkDepth (τ : B→ FramedShape) (l : B→ℕ) : PhysicalRow τ l→ℕ:=
  Sum.elim (fun _=>0) (fun x=>x.2.val)

variable {K d m : ℕ}

/-- The full actual normal-incidence receiver is one adjacent step in the
SAME literal source/Gram interval, with its kind and direction derived. -/
theorem normal_source_neighbors_receiver_adjacent
    (σ : Fin K→ FramedShape) (r : Fin K→ℕ) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (S : ∀b,Fin ((stemFamily σ r b).squares+1)↪Fin m)
    (C : ∀b,Fin ((stemFamily σ r b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : Fin K→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0) (htrace : ∀b,j b=i (nextIndex b))
    (W : GlobalNumericPairing (productDegree (stemFamily σ r) k l)
      (productCoordinate (stemFamily σ r) l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : Fin K) (q q' : Fin (stemFamily σ r b).squares) (hqq : q≠q')
    (c : Fin ((stemFamily σ r b).interior+2))
    (hc : 0<(stemFamily σ r b).edge q c) (hc' : 0<(stemFamily σ r b).edge q' c)
    (x y : StemReceiverRow r l)
    (hr : TwoPhysicalRowFiber (stemFamily σ r) l S A (Sum.inl ⟨b,q⟩) (stemReceiverPhysical σ r l x))
    (hr' : TwoPhysicalRowFiber (stemFamily σ r) l S A (Sum.inl ⟨b,q'⟩) (stemReceiverPhysical σ r l y))
    (t : PhysicalCircle (stemFamily σ r) l)
    (ht : TwoPhysicalCircleFiber (stemFamily σ r) l C D i j
      (sourcePhysicalCircle (stemFamily σ r) l ⟨b,c⟩) t) : StemReceiverAdjacent r l x y := by
  let u : SourceRowSlots (stemFamily σ r b) q:=⟨c,⟨0,hc⟩⟩
  let v : SourceRowSlots (stemFamily σ r b) q':=⟨c,⟨0,hc'⟩⟩
  have hrow:=source_row_mate_of_twoPhysicalFiber (stemFamily σ r) k l S C A D i j hanchor W ⟨b,q⟩ _ hr u
  have hrow':=source_row_mate_of_twoPhysicalFiber (stemFamily σ r) k l S C A D i j hanchor W ⟨b,q'⟩ _ hr' v
  have hcol:=source_circle_mate_of_twoPhysicalFiber (stemFamily σ r) k l S C A D i j W b q u t ht
  have hcol':=source_circle_mate_of_twoPhysicalFiber (stemFamily σ r) k l S C A D i j W b q' v t ht
  have hcopy : stemReceiverCopy r l x=stemReceiverCopy r l y := by
    rw [←stemReceiverPhysical_copy σ r l x,←stemReceiverPhysical_copy σ r l y]
    exact (normal_source_incidence_partner_copy (stemFamily σ r) k l S C A D i j hanchor W
      b q c _ t hr ht hc).trans (normal_source_incidence_partner_copy (stemFamily σ r) k l S C A D i j hanchor W
        b q' c _ t hr' ht hc').symm
  cases x with
  | inl x=>
    rcases x with ⟨b1,a1⟩
    cases y with
    | inl y=>
      rcases y with ⟨b2,a2⟩
      change b1=b2 at hcopy
      subst b2
      exact Or.inl ⟨b1,a1,a2,rfl,rfl,normal_source_neighbors_backbone_adjacent σ r k l S C A D i j
        hanchor W b q q' hqq c hc hc' b1 a1 a2 hr hr' t ht⟩
    | inr y=>
      rcases y with ⟨b2,a2⟩
      obtain ⟨cs,hcs⟩:=sourceRowSlots_circle_source (stemFamily σ r) k l b1
        (stemBackboneRow (σ b1) (r b1) a1) ⟨W.val.val (sourceSlot (stemFamily σ r) k l b q u),hrow⟩
      have hn:=freeRowSlots_circle_not_source (stemFamily σ r) k l b2 a2
        ⟨W.val.val (sourceSlot (stemFamily σ r) k l b q' v),hrow'⟩ cs
      exact False.elim (hn (hcol'.trans (hcol.symm.trans hcs)))
  | inr x=>
    rcases x with ⟨b1,a1⟩
    cases y with
    | inl y=>
      rcases y with ⟨b2,a2⟩
      obtain ⟨cs,hcs⟩:=sourceRowSlots_circle_source (stemFamily σ r) k l b2
        (stemBackboneRow (σ b2) (r b2) a2) ⟨W.val.val (sourceSlot (stemFamily σ r) k l b q' v),hrow'⟩
      have hn:=freeRowSlots_circle_not_source (stemFamily σ r) k l b1 a1
        ⟨W.val.val (sourceSlot (stemFamily σ r) k l b q u),hrow⟩ cs
      exact False.elim (hn (hcol.trans (hcol'.symm.trans hcs)))
    | inr y=>
      rcases y with ⟨b2,a2⟩
      change b1=b2 at hcopy
      subst b2
      rcases normal_source_circle_partner_kind (stemFamily σ r) l C D i j htrace
        ⟨b,c.succ.succ⟩ t ht with ⟨cs,he⟩|⟨g,he⟩
      · have hn:=freeRowSlots_circle_not_source (stemFamily σ r) k l b1 a1
          ⟨W.val.val (sourceSlot (stemFamily σ r) k l b q u),hrow⟩ cs
        exact False.elim (hn (hcol.trans he))
      · rcases g with ⟨bb,e,cc⟩
        rw [he] at ht
        have hends:=normal_source_neighbors_gram_endpoints (stemFamily σ r) k l S C A D i j
          hanchor W b q q' hqq c hc hc' _ _ hr hr' bb e cc ht
        refine Or.inr ⟨b1,a1,a2,rfl,rfl,?_⟩
        rcases hends with ⟨ha,hb⟩|⟨ha,hb⟩
        · have hda:=congrArg (walkDepth (stemFamily σ r) l) ha
          have hdb:=congrArg (walkDepth (stemFamily σ r) l) hb
          change a1.val=e.val at hda
          change a2.val=e.val+1 at hdb
          omega
        · have hda:=congrArg (walkDepth (stemFamily σ r) l) ha
          have hdb:=congrArg (walkDepth (stemFamily σ r) l) hb
          change a1.val=e.val+1 at hda
          change a2.val=e.val at hdb
          omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `run_orientation` -/

section

/-! # One literal kind, copy, and orientation for a simple receiver run

After actual Wick geometry has established receiver adjacency and
injectivity, the whole receiver sequence has one kind and copy and one
global depth orientation. There is no independent receiver address or
orientation choice at each row.
-/

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open RootedStemPayload

variable {B : Type*}

def stemReceiverTag (r l : B→ℕ) : StemReceiverRow r l→ B⊕B:=
  Sum.elim (fun x=>Sum.inl x.1) (fun x=>Sum.inr x.1)

def stemReceiverDepth (r l : B→ℕ) : StemReceiverRow r l→ℕ:=
  Sum.elim (fun x=>x.2.val) (fun x=>x.2.val)

theorem StemReceiverAdjacent.tag_eq {r l : B→ℕ} {x y : StemReceiverRow r l}
    (h : StemReceiverAdjacent r l x y) : stemReceiverTag r l x=stemReceiverTag r l y := by
  rcases h with ⟨b,a,a',rfl,rfl,ha⟩|⟨b,a,a',rfl,rfl,ha⟩ <;> rfl

theorem StemReceiverAdjacent.depth_step {r l : B→ℕ} {x y : StemReceiverRow r l}
    (h : StemReceiverAdjacent r l x y) :
    stemReceiverDepth r l x+1=stemReceiverDepth r l y ∨
      stemReceiverDepth r l y+1=stemReceiverDepth r l x := by
  rcases h with ⟨b,a,a',rfl,rfl,ha⟩|⟨b,a,a',rfl,rfl,ha⟩ <;> exact ha

/-- A receiver is faithfully represented by its kind/copy tag and depth. -/
theorem stemReceiver_eq_of_tag_depth_eq {r l : B→ℕ} {x y : StemReceiverRow r l}
    (ht : stemReceiverTag r l x=stemReceiverTag r l y)
    (hd : stemReceiverDepth r l x=stemReceiverDepth r l y) : x=y := by
  cases x with
  | inl x=>
    cases y with
    | inl y=>
      rcases x with ⟨b,a⟩
      rcases y with ⟨b',a'⟩
      change (Sum.inl b : B⊕B)=Sum.inl b' at ht
      have hb:=Sum.inl.inj ht
      subst b'
      change a.val=a'.val at hd
      have ha : a=a':=Fin.ext hd
      subst a'
      rfl
    | inr y=>
      change (Sum.inl x.1 : B⊕B)=Sum.inr y.1 at ht
      cases ht
  | inr x=>
    cases y with
    | inl y=>
      change (Sum.inr x.1 : B⊕B)=Sum.inl y.1 at ht
      cases ht
    | inr y=>
      rcases x with ⟨b,a⟩
      rcases y with ⟨b',a'⟩
      change (Sum.inr b : B⊕B)=Sum.inr b' at ht
      have hb:=Sum.inr.inj ht
      subst b'
      change a.val=a'.val at hd
      have ha : a=a':=Fin.ext hd
      subst a'
      rfl

private theorem injective_fin_unit_step_sequence {n : ℕ} (f : Fin (n+1)→ℕ)
    (hinj : Function.Injective f)
    (hstep : ∀a : Fin n,f a.castSucc+1=f a.succ ∨ f a.succ+1=f a.castSucc) :
    (∀a,f a=f ⟨0,by omega⟩+a.val) ∨ (∀a,f a+a.val=f ⟨0,by omega⟩) := by
  let g : ℕ→ℕ:=fun t=>if ht : t< n+1 then f ⟨t,ht⟩ else 0
  have hg (t : ℕ) (ht : t< n+1) : g t=f ⟨t,ht⟩:=by
    simp only [g,dite_eq_left ht]
  have hgi : ∀ (a : ℕ), n+1 > a → ∀ (b : ℕ), n+1 > b → g a=g b → a=b := by
    intro a ha b hb he
    rw [hg a ha,hg b hb] at he
    exact congrArg Fin.val (hinj he)
  have hgs : ∀ (t : ℕ), t+1 < n+1 → g t+1=g (t+1) ∨ g (t+1)+1=g t := by
    intro t ht
    have hs:=hstep ⟨t,by omega⟩
    change f ⟨t,by omega⟩+1=f ⟨t+1,ht⟩ ∨ f ⟨t+1,ht⟩+1=f ⟨t,by omega⟩ at hs
    simpa only [hg t (by omega),hg (t+1) ht] using hs
  rcases injective_unit_step_sequence g (n+1) hgi hgs with h|h
  · left
    intro a
    simpa only [hg a.val a.isLt,hg 0 (by omega)] using h a.val a.isLt
  · right
    intro a
    simpa only [hg a.val a.isLt,hg 0 (by omega)] using h a.val a.isLt

/-- Every simple path in the genuine receiver adjacency has one global
kind/copy and a forward or reversed literal interval depth sequence. -/
theorem injective_stem_receiver_run {r l : B→ℕ} {n : ℕ}
    (F : Fin (n+1)→ StemReceiverRow r l) (hinj : Function.Injective F)
    (hstep : ∀a : Fin n,StemReceiverAdjacent r l (F a.castSucc) (F a.succ)) :
    (∀a,stemReceiverTag r l (F a)=stemReceiverTag r l (F ⟨0,by omega⟩)) ∧
      ((∀a,stemReceiverDepth r l (F a)=stemReceiverDepth r l (F ⟨0,by omega⟩)+a.val) ∨
       (∀a,stemReceiverDepth r l (F a)+a.val=stemReceiverDepth r l (F ⟨0,by omega⟩))) := by
  have hconstantNat : ∀t (ht : t< n+1),
      stemReceiverTag r l (F ⟨t,ht⟩)=stemReceiverTag r l (F ⟨0,by omega⟩) := by
    intro t
    induction t with
    | zero=>intro ht;rfl
    | succ t ih=>
      intro ht
      have hs:=StemReceiverAdjacent.tag_eq (hstep ⟨t,by omega⟩)
      change stemReceiverTag r l (F ⟨t,by omega⟩)=stemReceiverTag r l (F ⟨t+1,ht⟩) at hs
      exact hs.symm.trans (ih (by omega))
  have hconstant (a : Fin (n+1)) :
      stemReceiverTag r l (F a)=stemReceiverTag r l (F ⟨0,by omega⟩):=
    hconstantNat a.val a.isLt
  have hdepthinj : Function.Injective (fun a=>stemReceiverDepth r l (F a)) := by
    intro a a' he
    apply hinj
    exact stemReceiver_eq_of_tag_depth_eq ((hconstant a).trans (hconstant a').symm) he
  refine ⟨hconstant,?_⟩
  exact injective_fin_unit_step_sequence (fun a=>stemReceiverDepth r l (F a)) hdepthinj
    (fun a=>StemReceiverAdjacent.depth_step (hstep a))

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `ladder_chart` -/

section

/-! # Canonical physical ladder charts for both actual receiver kinds

Source backbones and free Gram positions have the same literal four-port
ladder. The chart keeps the original outer ports, Gram edge/coordinate
ports, and source columns distinct. It is defined from kind/copy/depth,
independently of a Wick witness or its chosen circle partners.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite VerticalRepeatedRowSplit RootedStemPayload

variable {B : Type*}

def receiverLadderLength (r l : B→ℕ) : B⊕B→ℕ:=Sum.elim (fun b=>r b+1) l

def receiverLadderRow (r l : B→ℕ) (t : B⊕B) :
    Fin (receiverLadderLength r l t)→ StemReceiverRow r l:=by
  cases t with
  | inl b=>exact fun a=>Sum.inl ⟨b,a⟩
  | inr b=>exact fun a=>Sum.inr ⟨b,a⟩

/-- A canonical column coordinate is an actual original physical circle. -/
def receiverLadderCircle (σ : B→ FramedShape) (r l : B→ℕ) (t : B⊕B) :
    Fin (2*receiverLadderLength r l t+2)→ PhysicalCircle (stemFamily σ r) l:=by
  cases t with
  | inl b=>
    exact fun c=>sourcePhysicalCircle (stemFamily σ r) l ⟨b,⟨c.val,by
      have hc:=c.isLt
      change c.val<2*(r b+1)+2 at hc
      have hs:=stem_wrap_eq_succ (σ b) (r b)
      have hh : c.val<(FramedShape.stem (r b+1) (σ b)).interior+2:=by
        rw [stem_circle_count]
        omega
      exact lt_of_lt_of_eq hh (congrArg (fun T : FramedShape=>T.interior+2) hs).symm⟩⟩
  | inr b=>
    exact fun c=>if hc : c.val<2 then Sum.inr (Sum.inl (b,⟨c.val,hc⟩)) else
      Sum.inr (Sum.inr ⟨b,⟨(c.val-2)/2,by
        have hh:=c.isLt
        change c.val<2*l b+2 at hh
        omega⟩,⟨(c.val-2)%2,Nat.mod_lt _ (by omega)⟩⟩)

private def receiverLadderCircleCode (σ : B→ FramedShape) (r l : B→ℕ) (t : B⊕B) :
    PhysicalCircle (stemFamily σ r) l→ℕ:=by
  cases t with
  | inl b=>exact Sum.elim (fun x=>x.2.val-2) (fun _=>0)
  | inr b=>
    exact Sum.elim (fun _=>0)
      (Sum.elim (fun x=>x.2.val) (fun x=>2*(x.2.1.val+1)+x.2.2.val))

private theorem receiverLadderCircleCode_apply (σ : B→ FramedShape) (r l : B→ℕ)
    (t : B⊕B) (c : Fin (2*receiverLadderLength r l t+2)) :
    receiverLadderCircleCode σ r l t (receiverLadderCircle σ r l t c)=c.val := by
  cases t with
  | inl b=>
    change c.val+1+1-2=c.val
    omega
  | inr b=>
    dsimp only [receiverLadderCircle,receiverLadderCircleCode]
    split_ifs with hc
    · rfl
    · change 2*((c.val-2)/2+1)+(c.val-2)%2=c.val
      omega

theorem receiverLadderCircle_injective (σ : B→ FramedShape) (r l : B→ℕ) (t : B⊕B) :
    Function.Injective (receiverLadderCircle σ r l t) := by
  intro c d he
  have hh:=congrArg (receiverLadderCircleCode σ r l t) he
  rw [receiverLadderCircleCode_apply,receiverLadderCircleCode_apply] at hh
  exact Fin.ext hh

/-- The four literal column indices at a receiver row. -/
def receiverLadderPortCircle (r l : B→ℕ) (t : B⊕B)
    (a : Fin (receiverLadderLength r l t)) (u : Fin 4) :
    Fin (2*receiverLadderLength r l t+2):=
  ⟨2*a.val+u.val,by have ha:=a.isLt;have hu:=u.isLt;omega⟩

def receiverLadderRowSlot (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ)
    (t : B⊕B) (a : Fin (receiverLadderLength r l t)) (u : Fin 4) :
    GlobalSlots (productDegree (stemFamily σ r) k l):=by
  cases t with
  | inl b=>
    exact sourceSlot (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a)
      (backboneSourceSlot (σ b) (r b) a u)
  | inr b=>exact freeRowSlot (stemFamily σ r) k l b a u

theorem receiverLadderRowSlot_row (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ)
    (t : B⊕B) (a : Fin (receiverLadderLength r l t)) (u : Fin 4) :
    factorRow (stemFamily σ r) l (receiverLadderRowSlot σ r k l t a u).1=
      stemReceiverPhysical σ r l (receiverLadderRow r l t a) := by
  cases t with
  | inl b=>rfl
  | inr b=>exact freeRowSlot_row (stemFamily σ r) k l b a u

private def freeReceiverCircle (τ : B→ FramedShape) (l : B→ℕ) (b : B) (c : Fin (2*l b+2)) :
    PhysicalCircle τ l:=
  if hc : c.val<2 then Sum.inr (Sum.inl (b,⟨c.val,hc⟩)) else
    Sum.inr (Sum.inr ⟨b,⟨(c.val-2)/2,by have hh:=c.isLt;omega⟩,
      ⟨(c.val-2)%2,Nat.mod_lt _ (by omega)⟩⟩)

private theorem freeRowSlot_circle_chart (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (a : Fin (l b)) (u : Fin 4) :
    factorCircle τ l (freeRowSlot τ k l b a u).1=
      freeReceiverCircle τ l b ⟨2*a.val+u.val,by have ha:=a.isLt;have hu:=u.isLt;omega⟩ := by
  change factorCircle τ l (freeRowFactor τ l b a u)=_
  unfold freeRowFactor
  split_ifs with hu ha
  · have hc : 2*a.val+u.val<2:=by omega
    simp only [factorCircle,hu,dite_true]
    unfold freeReceiverCircle
    rw [dite_eq_left hc]
    apply congrArg (fun v : Fin 2=>(Sum.inr (Sum.inl (b,v)) : PhysicalCircle τ l))
    apply Fin.ext
    dsimp
    omega
  · have hc : ¬2*a.val+u.val<2:=by omega
    simp only [factorCircle]
    unfold freeReceiverCircle
    rw [dite_eq_right hc]
    apply congrArg (fun v : Fin (l b)×Fin 2=>(Sum.inr (Sum.inr ⟨b,v⟩) : PhysicalCircle τ l))
    apply Prod.ext <;> apply Fin.ext
    · dsimp
      omega
    · dsimp
      omega
  · have hc : ¬2*a.val+u.val<2:=by have hh:=a.isLt;have hh':=u.isLt;omega
    simp only [factorCircle]
    unfold freeReceiverCircle
    rw [dite_eq_right hc]
    apply congrArg (fun v : Fin (l b)×Fin 2=>(Sum.inr (Sum.inr ⟨b,v⟩) : PhysicalCircle τ l))
    apply Prod.ext <;> apply Fin.ext
    · dsimp
      have hh:=u.isLt
      omega
    · dsimp
      have hh:=u.isLt
      omega

/-- The physical circle formula uses true original endpoint ports. -/
theorem receiverLadderRowSlot_circle (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ)
    (t : B⊕B) (a : Fin (receiverLadderLength r l t)) (u : Fin 4) :
    factorCircle (stemFamily σ r) l (receiverLadderRowSlot σ r k l t a u).1=
      receiverLadderCircle σ r l t (receiverLadderPortCircle r l t a u) := by
  cases t with
  | inl b=>rfl
  | inr b=>exact freeRowSlot_circle_chart (stemFamily σ r) k l b a u

theorem receiverLadderRowSlot_injective (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ)
    (t : B⊕B) (a : Fin (receiverLadderLength r l t)) :
    Function.Injective (receiverLadderRowSlot σ r k l t a) := by
  cases t with
  | inl b=>
    intro u v he
    exact backboneSourceSlot_injective (σ b) (r b) a
      (sourceSlot_injective (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a) he)
  | inr b=>exact freeRowSlot_injective (stemFamily σ r) k l b a

/-- Every actual receiver row slot belongs to its canonical ladder chart. -/
theorem receiverLadderRowSlot_covers (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ)
    (t : B⊕B) (a : Fin (receiverLadderLength r l t))
    (z : PhysicalRowSlots (stemFamily σ r) k l (stemReceiverPhysical σ r l (receiverLadderRow r l t a))) :
    ∃u : Fin 4,receiverLadderRowSlot σ r k l t a u=z.val := by
  cases t with
  | inl b=>
    obtain ⟨v,hv⟩:=sourceSlot_covers (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a) z
    obtain ⟨u,hu⟩:=backboneSourceSlot_covers (σ b) (r b) a v
    exact ⟨u,(congrArg (sourceSlot (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a)) hu).trans hv⟩
  | inr b=>exact freeRowSlot_covers (stemFamily σ r) k l b a z.val z.property

noncomputable def receiverLadderRowSlotsEquiv (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ)
    (t : B⊕B) (a : Fin (receiverLadderLength r l t)) :
    Fin 4≃PhysicalRowSlots (stemFamily σ r) k l (stemReceiverPhysical σ r l (receiverLadderRow r l t a)):=
  Equiv.ofBijective (fun u=>⟨receiverLadderRowSlot σ r k l t a u,receiverLadderRowSlot_row σ r k l t a u⟩)
    ⟨fun _ _ he=>receiverLadderRowSlot_injective σ r k l t a (congrArg Subtype.val he),
      fun z=>by obtain ⟨u,hu⟩:=receiverLadderRowSlot_covers σ r k l t a z;exact ⟨u,Subtype.ext hu⟩⟩

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `ladder_incidence` -/

section

/-! # The canonical receiver ladder has exactly its original incidences

The physical four-slot chart is exhaustive. Its distinct physical circles
therefore give exactly the first-Hermite incidence index of the literal
open stem. In particular, there are no additional receiver incidences
hidden by coincident numerical labels.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite RootedStemPayload

variable {B : Type*}

/-- A canonical open-stem incidence is the full actual physical incidence. -/
theorem exists_receiverLadderIncidenceEquiv
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ) (t : B⊕B)
    (a : Fin (receiverLadderLength r l t)) (c : Fin (2*receiverLadderLength r l t+2)) :
    Nonempty (Fin ((openStem (receiverLadderLength r l t)).edge a.val c.val)≃
      PhysicalIncidenceSlots (stemFamily σ r) k l
        (stemReceiverPhysical σ r l (receiverLadderRow r l t a)) (receiverLadderCircle σ r l t c)) := by
  classical
  have hindex : (openStem (receiverLadderLength r l t)).edge a.val c.val=
      if 2*a.val≤ c.val ∧ c.val<2*a.val+4 then 1 else 0:=
    stem_backbone_edge_eq emptyFrame (receiverLadderLength r l t) a.val c.val a.isLt
      (by change c.val<(openStem (receiverLadderLength r l t)).interior+2;rw [openStem_circles];exact c.isLt)
  have hcondition (u : Fin ((openStem (receiverLadderLength r l t)).edge a.val c.val)) :
      2*a.val≤ c.val ∧ c.val<2*a.val+4 := by
    have hu:=u.isLt
    have hp : 0<(openStem (receiverLadderLength r l t)).edge a.val c.val:=by omega
    have hp':=lt_of_lt_of_eq hp hindex
    by_contra hn
    simp only [hn,ite_false] at hp'
    omega
  let f : Fin ((openStem (receiverLadderLength r l t)).edge a.val c.val)→
      PhysicalIncidenceSlots (stemFamily σ r) k l
        (stemReceiverPhysical σ r l (receiverLadderRow r l t a)) (receiverLadderCircle σ r l t c):=
    fun u=>by
      have hb:=hcondition u
      let v : Fin 4:=⟨c.val-2*a.val,by omega⟩
      refine ⟨receiverLadderRowSlot σ r k l t a v,receiverLadderRowSlot_row σ r k l t a v,?_⟩
      rw [receiverLadderRowSlot_circle]
      apply congrArg (receiverLadderCircle σ r l t)
      apply Fin.ext
      change 2*a.val+(c.val-2*a.val)=c.val
      omega
  have hinj : Function.Injective f := by
    intro u v he
    have hle:=openStem_edge_le_one (receiverLadderLength r l t) a.val c.val
    have hu:=u.isLt
    have hv:=v.isLt
    apply Fin.ext
    omega
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨v,hv⟩:=receiverLadderRowSlot_covers σ r k l t a ⟨z.val,z.property.1⟩
    change receiverLadderRowSlot σ r k l t a v=z.val at hv
    have hcircle : receiverLadderCircle σ r l t (receiverLadderPortCircle r l t a v)=
        receiverLadderCircle σ r l t c := by
      rw [←receiverLadderRowSlot_circle, hv]
      exact z.property.2
    have hc:=congrArg Fin.val (receiverLadderCircle_injective σ r l t hcircle)
    change 2*a.val+v.val=c.val at hc
    have hvlt:=v.isLt
    have hb : 2*a.val≤ c.val ∧ c.val<2*a.val+4:=by omega
    have hpos : 0<(openStem (receiverLadderLength r l t)).edge a.val c.val:=by
      rw [hindex,ite_eq_left hb]
      omega
    let u : Fin ((openStem (receiverLadderLength r l t)).edge a.val c.val):=⟨0,hpos⟩
    refine ⟨u,Subtype.ext ?_⟩
    change receiverLadderRowSlot σ r k l t a ⟨c.val-2*a.val,by have hh:=hcondition u;omega⟩=z.val
    have he : (⟨c.val-2*a.val,by have hh:=hcondition u;omega⟩ : Fin 4)=v:=by
      apply Fin.ext
      change c.val-2*a.val=v.val
      omega
    rw [he]
    exact hv
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩⟩

/-- The target multiplicity is the true canonical open-stem index. -/
theorem receiverLadderIncidence_card
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ) (t : B⊕B)
    (a : Fin (receiverLadderLength r l t)) (c : Fin (2*receiverLadderLength r l t+2)) :
    Nat.card (PhysicalIncidenceSlots (stemFamily σ r) k l
      (stemReceiverPhysical σ r l (receiverLadderRow r l t a)) (receiverLadderCircle σ r l t c))=
      (openStem (receiverLadderLength r l t)).edge a.val c.val := by
  obtain ⟨e⟩:=exists_receiverLadderIncidenceEquiv σ r k l t a c
  rw [←Nat.card_congr e]
  exact Nat.card_fin _

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `slot_faithfulness` -/

section

/-! # Actual receiver vertices determine the original Gaussian slot

Each canonical receiver row has four distinct physical circle ports and
one first-Hermite ordinal at each. Thus the genuine row/circle image of a
source slot determines its full original mate, including factor color and
ordinal. No local permutation decoder is assumed.
-/

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite

variable {B : Type*}

/-- There is no additional original-slot choice once the receiver row and
physical circle have been recovered. -/
theorem receiverLadderRow_slot_eq_of_circle
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ) (t : B⊕B)
    (a : Fin (receiverLadderLength r l t)) (z z' : GlobalSlots (productDegree (stemFamily σ r) k l))
    (hr : factorRow (stemFamily σ r) l z.1=stemReceiverPhysical σ r l (receiverLadderRow r l t a))
    (hr' : factorRow (stemFamily σ r) l z'.1=stemReceiverPhysical σ r l (receiverLadderRow r l t a))
    (hc : factorCircle (stemFamily σ r) l z.1=factorCircle (stemFamily σ r) l z'.1) : z=z' := by
  obtain ⟨u,hu⟩:=receiverLadderRowSlot_covers σ r k l t a ⟨z,hr⟩
  obtain ⟨v,hv⟩:=receiverLadderRowSlot_covers σ r k l t a ⟨z',hr'⟩
  change receiverLadderRowSlot σ r k l t a u=z at hu
  change receiverLadderRowSlot σ r k l t a v=z' at hv
  rw [←hu,←hv,receiverLadderRowSlot_circle,receiverLadderRowSlot_circle] at hc
  have hh:=congrArg Fin.val (receiverLadderCircle_injective σ r l t hc)
  change 2*a.val+u.val=2*a.val+v.val at hh
  have he : u=v:=Fin.ext (by omega)
  rw [←hu,←hv,he]

/-- Physical circle readout is injective on the full original receiver row. -/
theorem receiverLadderRow_circle_injective
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ) (t : B⊕B)
    (a : Fin (receiverLadderLength r l t)) :
    Function.Injective (fun z : PhysicalRowSlots (stemFamily σ r) k l
      (stemReceiverPhysical σ r l (receiverLadderRow r l t a))=>factorCircle (stemFamily σ r) l z.val.1) := by
  intro z z' he
  exact Subtype.ext (receiverLadderRow_slot_eq_of_circle σ r k l t a z.val z'.val z.property z'.property he)

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
