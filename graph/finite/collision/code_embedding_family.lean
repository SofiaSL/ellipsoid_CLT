import graph.finite.forbidden
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Forall2

/-!
# Code embedding family

This module collects the following parts, each in its own section:

- `contract_naturality`: A genuine quotient bijection transports one actual collision merge, including the complete original-to-contracted class map.
- `contract_embedding`: Collision merges are natural on a genuine embedded old quotient. Additional isolated fresh classes need not be identified with old ones.
- `code_quotient_transport`: The entire ordered collision-code family is natural under a genuine initial quotient bijection matching every original forbidden endpoint. Both inverse maps are derived, retaining decisions, rank and 
- `code_embedding_family`: A genuine embedded old quotient induces the COMPLETE ordered code bijection when every forbidden endpoint is old. Isolated fresh classes remain additional classes, never spuriously identified with old
-/

/-! ## `contract_naturality` -/

section

/-! A genuine quotient bijection transports one actual collision merge,
including the complete original-to-contracted class map. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
universe u v
variable {A : Type u} {B : Type v}

noncomputable def mergeComplementEquiv {V : Type*} {W : Type*}
    (E : V≃W) (b : V) (d : W) (hb : E b=d) :
    {q : V //q≠b}≃{q : W //q≠d}:=
  E.subtypeEquiv (fun q=>by
    constructor
    · intro h he
      exact h (E.injective (he.trans hb.symm))
    · intro h he
      exact h ((congrArg E he).trans hb))

theorem mergeComplementEquiv_natural {V : Type*} {W : Type*}
    (E : V≃W) (a b : V) (c d : W) (hab : a≠b) (hcd : c≠d)
    (ha : E a=c) (hb : E b=d) (q : V) :
    mergeComplementEquiv E b d hb (mergeMap a b hab q)=
      mergeMap c d hcd (E q):=by
  apply Subtype.ext
  by_cases hq : q=b
  · subst q
    rw [mergeMap_right]
    change E a=(mergeMap c d hcd (E b)).val
    rw [hb,mergeMap_right]
    exact ha
  · have he : E q≠d:=fun h=>hq (E.injective (h.trans hb.symm))
    simp only [mergeMap,dite_eq_right hq,dite_eq_right he]
    rfl

noncomputable def contractQuotientTransport (r : Setoid A) (s : Setoid B)
    (E : Quotient r≃Quotient s) (a b : A) (c d : B)
    (hab : ¬r.r a b) (hcd : ¬s.r c d)
    (_ha : E (Quotient.mk r a)=Quotient.mk s c)
    (hb : E (Quotient.mk r b)=Quotient.mk s d) :
    Quotient (contract r a b hab)≃Quotient (contract s c d hcd):=
  (contractQuotientEquiv r a b hab).trans
    ((mergeComplementEquiv E (Quotient.mk r b) (Quotient.mk s d) hb).trans
      (contractQuotientEquiv s c d hcd).symm)

theorem contractQuotientTransport_classMap (r : Setoid A) (s : Setoid B)
    (E : Quotient r≃Quotient s) (a b : A) (c d : B)
    (hab : ¬r.r a b) (hcd : ¬s.r c d)
    (ha : E (Quotient.mk r a)=Quotient.mk s c)
    (hb : E (Quotient.mk r b)=Quotient.mk s d) (q : Quotient r) :
    contractQuotientTransport r s E a b c d hab hcd ha hb (contractMap r a b hab q)=
      contractMap s c d hcd (E q):=by
  apply (contractQuotientEquiv s c d hcd).injective
  change contractQuotientEquiv s c d hcd
    ((contractQuotientEquiv s c d hcd).symm
      (mergeComplementEquiv E (Quotient.mk r b) (Quotient.mk s d) hb
        (contractQuotientEquiv r a b hab (contractMap r a b hab q))))=_
  rw [Equiv.apply_symm_apply,contractMap_chart,contractMap_chart]
  exact mergeComplementEquiv_natural E _ _ _ _ _ _ ha hb q

end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `contract_embedding` -/

section

/-! Collision merges are natural on a genuine embedded old quotient.
Additional isolated fresh classes need not be identified with old ones. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
universe u v
variable {A : Type u} {B : Type v}

noncomputable def mergeComplementEmbedding {V W : Type*} (E : V↪W)
    (b : V) (d : W) (hb : E b=d) : {q : V //q≠b}↪{q : W //q≠d} where
  toFun:=fun q=>⟨E q.val,fun he=>q.property (E.injective (he.trans hb.symm))⟩
  inj':=fun _q _q' he=>Subtype.ext (E.injective (congrArg Subtype.val he))

theorem mergeComplementEmbedding_natural {V W : Type*} (E : V↪W)
    (a b : V) (c d : W) (hab : a≠b) (hcd : c≠d)
    (ha : E a=c) (hb : E b=d) (q : V) :
    mergeComplementEmbedding E b d hb (mergeMap a b hab q)=mergeMap c d hcd (E q):=by
  apply Subtype.ext
  by_cases hq : q=b
  · subst q
    rw [mergeMap_right]
    change E a=(mergeMap c d hcd (E b)).val
    rw [hb,mergeMap_right]
    exact ha
  · have he : E q≠d:=fun h=>hq (E.injective (h.trans hb.symm))
    simp only [mergeMap,dite_eq_right hq,dite_eq_right he]
    rfl

noncomputable def contractQuotientEmbedding (r : Setoid A) (s : Setoid B)
    (E : Quotient r↪Quotient s) (a b : A) (c d : B)
    (hab : ¬r.r a b) (hcd : ¬s.r c d)
    (_ha : E (Quotient.mk r a)=Quotient.mk s c)
    (hb : E (Quotient.mk r b)=Quotient.mk s d) :
    Quotient (contract r a b hab)↪Quotient (contract s c d hcd):=
  (contractQuotientEquiv r a b hab).toEmbedding.trans
    ((mergeComplementEmbedding E (Quotient.mk r b) (Quotient.mk s d) hb).trans
      (contractQuotientEquiv s c d hcd).symm.toEmbedding)

theorem contractQuotientEmbedding_classMap (r : Setoid A) (s : Setoid B)
    (E : Quotient r↪Quotient s) (a b : A) (c d : B)
    (hab : ¬r.r a b) (hcd : ¬s.r c d)
    (ha : E (Quotient.mk r a)=Quotient.mk s c)
    (hb : E (Quotient.mk r b)=Quotient.mk s d) (q : Quotient r) :
    contractQuotientEmbedding r s E a b c d hab hcd ha hb (contractMap r a b hab q)=
      contractMap s c d hcd (E q):=by
  apply (contractQuotientEquiv s c d hcd).injective
  change contractQuotientEquiv s c d hcd
    ((contractQuotientEquiv s c d hcd).symm
      (mergeComplementEmbedding E (Quotient.mk r b) (Quotient.mk s d) hb
        (contractQuotientEquiv r a b hab (contractMap r a b hab q))))=_
  rw [Equiv.apply_symm_apply,contractMap_chart,contractMap_chart]
  exact mergeComplementEmbedding_natural E _ _ _ _ _ _ ha hb q

end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `code_quotient_transport` -/

section

/-! The entire ordered collision-code family is natural under a genuine
initial quotient bijection matching every original forbidden endpoint.
Both inverse maps are derived, retaining decisions, rank and class maps. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
universe u v
variable {A : Type u} {B : Type v}

noncomputable def codeDecisions {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) : List Bool:=List.ofFn (word c)

theorem codeDecisions_injective (r : Setoid A) (es : List (A×A)) :
    Function.Injective (codeDecisions : Code A r es→ List Bool):=by
  intro c d h
  exact word_injective r es (List.ofFn_injective h)

def collisionEndpointsMatch {r : Setoid A} {s : Setoid B}
    (E : Quotient r≃Quotient s) (e : A×A) (f : B×B) : Prop:=
  E (Quotient.mk r e.1)=Quotient.mk s f.1 ∧
    E (Quotient.mk r e.2)=Quotient.mk s f.2

theorem collisionEndpointsMatch_ne {r : Setoid A} {s : Setoid B}
    (E : Quotient r≃Quotient s) {e : A×A} {f : B×B}
    (he : collisionEndpointsMatch E e f) (h : ¬r.r e.1 e.2) : ¬s.r f.1 f.2:=by
  intro hs
  apply h
  apply Quotient.exact
  apply E.injective
  exact he.1.trans ((Quotient.sound hs).trans he.2.symm)

structure CodeQuotientTransport {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) (s : Setoid B) (E : Quotient r≃Quotient s) (fs : List (B×B)) where
  code : Code B s fs
  quotientEquiv : Quotient (terminal c)≃Quotient (terminal code)
  rank_eq : rank code=rank c
  decisions_eq : codeDecisions code=codeDecisions c
  classMap_natural : ∀q,quotientEquiv (classMap c q)=classMap code (E q)

theorem existsCodeQuotientTransport {r : Setoid A} {es : List (A×A)} (c : Code A r es) :
    ∀ (s : Setoid B) (E : Quotient r≃Quotient s) (fs : List (B×B)),
      List.Forall₂ (collisionEndpointsMatch E) es fs→ Nonempty (CodeQuotientTransport c s E fs):=by
  induction c with
  | nil r=>
    intro s E fs hm
    have hf : fs=[]:=List.forall₂_nil_left_iff.mp hm
    subst fs
    exact ⟨⟨.nil s,E,rfl,rfl,fun _=>rfl⟩⟩
  | @delete r e es h c ih=>
    intro s E fs hm
    obtain ⟨f,fs,he,hs,rfl⟩:=List.forall₂_cons_left_iff.mp hm
    have ht:=collisionEndpointsMatch_ne E he h
    obtain ⟨D⟩:=ih s E fs hs
    exact ⟨{
      code:=.delete ht D.code
      quotientEquiv:=D.quotientEquiv
      rank_eq:=D.rank_eq
      decisions_eq:=by
        simpa only [codeDecisions,word,List.ofFn_cons] using
          congrArg (List.cons false) D.decisions_eq
      classMap_natural:=D.classMap_natural }⟩
  | @merge r e es h c ih=>
    intro s E fs hm
    obtain ⟨f,fs,he,hs,rfl⟩:=List.forall₂_cons_left_iff.mp hm
    have ht:=collisionEndpointsMatch_ne E he h
    let E':=contractQuotientTransport r s E e.1 e.2 f.1 f.2 h ht he.1 he.2
    have heval (a : A) (b : B) (hab : E (Quotient.mk r a)=Quotient.mk s b) :
        E' (Quotient.mk (contract r e.1 e.2 h) a)=
          Quotient.mk (contract s f.1 f.2 ht) b:=
      (contractQuotientTransport_classMap r s E e.1 e.2 f.1 f.2 h ht he.1 he.2
        (Quotient.mk r a)).trans (congrArg (contractMap s f.1 f.2 ht) hab)
    have hs' : List.Forall₂ (collisionEndpointsMatch E') es fs:=by
      refine List.Forall₂.imp ?_ hs
      intro a b hab
      exact ⟨heval a.1 b.1 hab.1,heval a.2 b.2 hab.2⟩
    obtain ⟨D⟩:=ih (contract s f.1 f.2 ht) E' fs hs'
    exact ⟨{
      code:=.merge ht D.code
      quotientEquiv:=D.quotientEquiv
      rank_eq:=congrArg (fun n=>n+1) D.rank_eq
      decisions_eq:=by
        simpa only [codeDecisions,word,List.ofFn_cons] using
          congrArg (List.cons true) D.decisions_eq
      classMap_natural:=by
        intro q
        exact (D.classMap_natural (contractMap r e.1 e.2 h q)).trans
          (congrArg (classMap D.code)
            (contractQuotientTransport_classMap r s E e.1 e.2 f.1 f.2 h ht he.1 he.2 q)) }⟩

noncomputable def codeQuotientTransport {r : Setoid A} {s : Setoid B}
    (E : Quotient r≃Quotient s) {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (collisionEndpointsMatch E) es fs) (c : Code A r es) :
    CodeQuotientTransport c s E fs:=Classical.choice (existsCodeQuotientTransport c s E fs hm)

theorem collisionEndpointsMatch_symm {r : Setoid A} {s : Setoid B}
    (E : Quotient r≃Quotient s) {e : A×A} {f : B×B}
    (h : collisionEndpointsMatch E e f) : collisionEndpointsMatch E.symm f e:=by
  constructor
  · exact (congrArg E.symm h.1.symm).trans (E.symm_apply_apply _)
  · exact (congrArg E.symm h.2.symm).trans (E.symm_apply_apply _)

theorem collisionEndpointList_symm {r : Setoid A} {s : Setoid B}
    (E : Quotient r≃Quotient s) {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (collisionEndpointsMatch E) es fs) :
    List.Forall₂ (collisionEndpointsMatch E.symm) fs es:=by
  induction hm with
  | nil=>exact .nil
  | cons h hs ih=>exact .cons (collisionEndpointsMatch_symm E h) ih

noncomputable def codeQuotientEquiv {r : Setoid A} {s : Setoid B}
    (E : Quotient r≃Quotient s) {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (collisionEndpointsMatch E) es fs) : Code A r es≃Code B s fs where
  toFun:=fun c=>(codeQuotientTransport E hm c).code
  invFun:=fun c=>(codeQuotientTransport E.symm (collisionEndpointList_symm E hm) c).code
  left_inv:=by
    intro c
    apply codeDecisions_injective r es
    exact (codeQuotientTransport E.symm (collisionEndpointList_symm E hm)
      (codeQuotientTransport E hm c).code).decisions_eq.trans
        (codeQuotientTransport E hm c).decisions_eq
  right_inv:=by
    intro c
    apply codeDecisions_injective s fs
    exact (codeQuotientTransport E hm
      (codeQuotientTransport E.symm (collisionEndpointList_symm E hm) c).code).decisions_eq.trans
        (codeQuotientTransport E.symm (collisionEndpointList_symm E hm) c).decisions_eq

theorem codeQuotientEquiv_rank {r : Setoid A} {s : Setoid B}
    (E : Quotient r≃Quotient s) {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (collisionEndpointsMatch E) es fs) (c : Code A r es) :
    rank (codeQuotientEquiv E hm c)=rank c:=(codeQuotientTransport E hm c).rank_eq

end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `code_embedding_family` -/

section

/-! A genuine embedded old quotient induces the COMPLETE ordered code
bijection when every forbidden endpoint is old. Isolated fresh classes
remain additional classes, never spuriously identified with old ones. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
universe u v
variable {A : Type u} {B : Type v}

def embeddedEndpointsMatch {r : Setoid A} {s : Setoid B}
    (E : Quotient r↪Quotient s) (e : A×A) (f : B×B) : Prop:=
  E (Quotient.mk r e.1)=Quotient.mk s f.1 ∧
    E (Quotient.mk r e.2)=Quotient.mk s f.2

theorem embeddedEndpointsMatch_rel_iff {r : Setoid A} {s : Setoid B}
    (E : Quotient r↪Quotient s) {e : A×A} {f : B×B}
    (he : embeddedEndpointsMatch E e f) : r.r e.1 e.2 ↔s.r f.1 f.2:=by
  constructor
  · intro h
    exact Quotient.exact (he.1.symm.trans ((congrArg E (Quotient.sound h)).trans he.2))
  · intro h
    exact Quotient.exact (E.injective (he.1.trans ((Quotient.sound h).trans he.2.symm)))

structure CodeEmbeddingFamily (r : Setoid A) (s : Setoid B)
    (E : Quotient r↪Quotient s) (es : List (A×A)) (fs : List (B×B)) where
  equiv : Code A r es≃Code B s fs
  terminalEmbedding : ∀c,Quotient (terminal c)↪Quotient (terminal (equiv c))
  rank_eq : ∀c,rank (equiv c)=rank c
  decisions_eq : ∀c,codeDecisions (equiv c)=codeDecisions c
  classMap_natural : ∀c q,terminalEmbedding c (classMap c q)=classMap (equiv c) (E q)

namespace CodeEmbeddingFamily

noncomputable def nil (r : Setoid A) (s : Setoid B) (E : Quotient r↪Quotient s) :
    CodeEmbeddingFamily r s E [] [] where
  equiv:={
    toFun:=fun _=>.nil s
    invFun:=fun _=>.nil r
    left_inv:=by intro c;cases c;rfl
    right_inv:=by intro c;cases c;rfl }
  terminalEmbedding:=fun c=>by cases c;exact E
  rank_eq:=fun c=>by cases c;rfl
  decisions_eq:=fun c=>by cases c;rfl
  classMap_natural:=fun c q=>by cases c;rfl

noncomputable def emptyCons (r : Setoid A) (s : Setoid B) (E : Quotient r↪Quotient s)
    (e : A×A) (f : B×B) (es : List (A×A)) (fs : List (B×B))
    (hr : r.r e.1 e.2) (hs : s.r f.1 f.2) :
    CodeEmbeddingFamily r s E (e::es) (f::fs):=by
  letI : IsEmpty (Code A r (e::es)):=⟨fun c=>by cases c with
    | delete h c=>exact h hr
    | merge h c=>exact h hr⟩
  letI : IsEmpty (Code B s (f::fs)):=⟨fun c=>by cases c with
    | delete h c=>exact h hs
    | merge h c=>exact h hs⟩
  exact ⟨Equiv.equivOfIsEmpty _ _,fun c=>isEmptyElim c,fun c=>isEmptyElim c,
    fun c=>isEmptyElim c,fun c=>isEmptyElim c⟩

noncomputable def cons {r : Setoid A} {s : Setoid B} (E : Quotient r↪Quotient s)
    (e : A×A) (f : B×B) {es : List (A×A)} {fs : List (B×B)}
    (hr : ¬r.r e.1 e.2) (hs : ¬s.r f.1 f.2) (he : embeddedEndpointsMatch E e f)
    (D : CodeEmbeddingFamily r s E es fs)
    (G : CodeEmbeddingFamily (contract r e.1 e.2 hr) (contract s f.1 f.2 hs)
      (contractQuotientEmbedding r s E e.1 e.2 f.1 f.2 hr hs he.1 he.2) es fs) :
    CodeEmbeddingFamily r s E (e::es) (f::fs) where
  equiv:=(consEquiv r e es hr).trans
    ((Equiv.sumCongr D.equiv G.equiv).trans (consEquiv s f fs hs).symm)
  terminalEmbedding:=by
    intro c
    cases c with
    | delete h c=>exact D.terminalEmbedding c
    | merge h c=>exact G.terminalEmbedding c
  rank_eq:=by
    intro c
    cases c with
    | delete h c=>exact D.rank_eq c
    | merge h c=>exact congrArg (fun n=>n+1) (G.rank_eq c)
  decisions_eq:=by
    intro c
    cases c with
    | delete h c=>
      change codeDecisions (Code.delete hs (D.equiv c))=codeDecisions (Code.delete h c)
      simpa only [codeDecisions,word,List.ofFn_cons] using congrArg (List.cons false) (D.decisions_eq c)
    | merge h c=>
      change codeDecisions (Code.merge hs (G.equiv c))=codeDecisions (Code.merge h c)
      simpa only [codeDecisions,word,List.ofFn_cons] using congrArg (List.cons true) (G.decisions_eq c)
  classMap_natural:=by
    intro c q
    cases c with
    | delete h c=>exact D.classMap_natural c q
    | merge h c=>
      exact (G.classMap_natural c (contractMap r e.1 e.2 hr q)).trans
        (congrArg (classMap (G.equiv c))
          (contractQuotientEmbedding_classMap r s E e.1 e.2 f.1 f.2 hr hs he.1 he.2 q))

end CodeEmbeddingFamily

/-- The family equivalence and terminal embedding are constructed from
initial quotient embedding and actual ordered endpoint matches alone. -/
theorem nonemptyCodeEmbeddingFamily (r : Setoid A) (s : Setoid B)
    (E : Quotient r↪Quotient s) (es : List (A×A)) (fs : List (B×B))
    (hm : List.Forall₂ (embeddedEndpointsMatch E) es fs) : Nonempty (CodeEmbeddingFamily r s E es fs):=by
  induction es generalizing r s fs with
  | nil=>
    have hf : fs=[]:=List.forall₂_nil_left_iff.mp hm
    subst fs
    exact ⟨CodeEmbeddingFamily.nil r s E⟩
  | cons e es ih=>
    obtain ⟨f,fs,he,ht,rfl⟩:=List.forall₂_cons_left_iff.mp hm
    by_cases hr : r.r e.1 e.2
    · exact ⟨CodeEmbeddingFamily.emptyCons r s E e f es fs hr ((embeddedEndpointsMatch_rel_iff E he).mp hr)⟩
    · have hs : ¬s.r f.1 f.2:=fun h=>hr ((embeddedEndpointsMatch_rel_iff E he).mpr h)
      let E':=contractQuotientEmbedding r s E e.1 e.2 f.1 f.2 hr hs he.1 he.2
      have heval (a : A) (b : B) (hab : E (Quotient.mk r a)=Quotient.mk s b) :
          E' (Quotient.mk (contract r e.1 e.2 hr) a)=
            Quotient.mk (contract s f.1 f.2 hs) b:=
        (contractQuotientEmbedding_classMap r s E e.1 e.2 f.1 f.2 hr hs he.1 he.2
          (Quotient.mk r a)).trans (congrArg (contractMap s f.1 f.2 hs) hab)
      have ht' : List.Forall₂ (embeddedEndpointsMatch E') es fs:=by
        refine List.Forall₂.imp ?_ ht
        intro a b hab
        exact ⟨heval a.1 b.1 hab.1,heval a.2 b.2 hab.2⟩
      obtain ⟨D⟩:=ih r s E fs ht
      obtain ⟨G⟩:=ih (contract r e.1 e.2 hr) (contract s f.1 f.2 hs) E' fs ht'
      exact ⟨CodeEmbeddingFamily.cons E e f hr hs he D G⟩

noncomputable def codeEmbeddingFamily (r : Setoid A) (s : Setoid B)
    (E : Quotient r↪Quotient s) (es : List (A×A)) (fs : List (B×B))
    (hm : List.Forall₂ (embeddedEndpointsMatch E) es fs) : CodeEmbeddingFamily r s E es fs:=
  Classical.choice (nonemptyCodeEmbeddingFamily r s E es fs hm)

end EllipsoidFitting.Graph.FiniteCollision

end
