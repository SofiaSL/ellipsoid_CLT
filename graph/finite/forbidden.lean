import graph.finite.label.single_class_merge
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Forbidden

This module collects the following parts, each in its own section:

- `collision_expansion`: Ordered deletion/contraction of forbidden numerical equalities. An edge already equal in the current partition kills its branch. Thus cycles cancel before absolute values, and every recorded contracti
- `collision_initial_separation`: A surviving code never repairs a forbidden equality already present in the ORIGINAL partition. Conversely, if all original forbidden pairs are separated, the literal all-delete code exists. No numeric
- `collision_rank_count`: The signed expansion has a genuine merge-ranked alphabet. Each surviving branch records a subset of the original edge positions. Its subset size is exactly the loss of current quotient classes, and th
- `collision_support`: A rank-h deletion/contraction code touches at most 2h original quotient classes. Every other original class keeps its complete tag; no outside class can merge with the support or another outside class
-/

/-! ## `collision_expansion` -/

section

/-! Ordered deletion/contraction of forbidden numerical equalities.
An edge already equal in the current partition kills its branch. Thus
cycles cancel before absolute values, and every recorded contraction
removes one genuine current quotient class. The complete arbitrary signed
weight is retained by the actual quotient pullback. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
universe u v
variable {A : Type u} {C : Type v}

inductive Code (A : Type u) : Setoid A→ List (A×A)→ Type u
  | nil (r : Setoid A) : Code A r []
  | delete {r : Setoid A} {e : A×A} {es : List (A×A)}
      (h : ¬r.r e.1 e.2) (c : Code A r es) : Code A r (e::es)
  | merge {r : Setoid A} {e : A×A} {es : List (A×A)}
      (h : ¬r.r e.1 e.2) (c : Code A (contract r e.1 e.2 h) es) : Code A r (e::es)

noncomputable def word {r : Setoid A} {es : List (A×A)} : Code A r es→ Fin es.length→ Bool
  | .nil _=>Fin.elim0
  | .delete _ c=>Fin.cons false (word c)
  | .merge _ c=>Fin.cons true (word c)

 theorem word_injective (r : Setoid A) (es : List (A×A)) :
    Function.Injective (word : Code A r es→ Fin es.length→ Bool) := by
  intro c
  induction c with
  | nil r=>intro d _;cases d;rfl
  | @delete r e es h c ih=>
    intro d he
    cases d with
    | delete h' d=>
      have ht : word c=word d:=by funext i;exact congrFun he i.succ
      exact congrArg (Code.delete h) (ih ht)
    | merge h' d=>
      have hh:=congrFun he 0
      change false=true at hh
      cases hh
  | @merge r e es h c ih=>
    intro d he
    cases d with
    | delete h' d=>
      have hh:=congrFun he 0
      change true=false at hh
      cases hh
    | merge h' d=>
      have ht : word c=word d:=by funext i;exact congrFun he i.succ
      exact congrArg (Code.merge h) (ih ht)

noncomputable instance codeFintype (r : Setoid A) (es : List (A×A)) : Fintype (Code A r es):=
  Fintype.ofInjective word (word_injective r es)

noncomputable def terminal {r : Setoid A} {es : List (A×A)} : Code A r es→ Setoid A
  | .nil r=>r
  | .delete _ c=>terminal c
  | .merge _ c=>terminal c

noncomputable def rank {r : Setoid A} {es : List (A×A)} : Code A r es→ℕ
  | .nil _=>0
  | .delete _ c=>rank c
  | .merge _ c=>rank c+1

noncomputable def classMap {r : Setoid A} {es : List (A×A)} :
    (c : Code A r es)→ Quotient r→ Quotient (terminal c)
  | .nil _,q=>q
  | .delete _ c,q=>classMap c q
  | .merge h c,q=>classMap c (contractMap _ _ _ h q)

 theorem classMap_mk {r : Setoid A} {es : List (A×A)} (c : Code A r es) (a : A) :
    classMap c (Quotient.mk r a)=Quotient.mk (terminal c) a := by
  induction c with
  | nil r=>rfl
  | delete h c ih=>exact ih
  | merge h c ih=>exact ih

 theorem terminal_card_add_rank [Finite A] {r : Setoid A} {es : List (A×A)} (c : Code A r es) :
    Nat.card (Quotient (terminal c))+rank c=Nat.card (Quotient r) := by
  induction c with
  | nil r=>simp only [terminal,rank,Nat.add_zero]
  | delete h c ih=>exact ih
  | @merge r e es h c ih=>
    have hc:=contract_card r e.1 e.2 h
    change Nat.card (Quotient (terminal c))+(rank c+1)=Nat.card (Quotient r)
    omega

noncomputable def consEquiv (r : Setoid A) (e : A×A) (es : List (A×A)) (h : ¬r.r e.1 e.2) :
    Code A r (e::es)≃Code A r es⊕Code A (contract r e.1 e.2 h) es where
  toFun
    | .delete _ c=>.inl c
    | .merge _ c=>.inr c
  invFun
    | .inl c=>.delete h c
    | .inr c=>.merge h c
  left_inv c:=by cases c <;> rfl
  right_inv c:=by cases c <;> rfl

def Avoids (r : Setoid A) (es : List (A×A)) (f : Quotient r→ C) : Prop:=
  ∀e∈es,f (Quotient.mk r e.1)≠f (Quotient.mk r e.2)

 theorem avoids_cons (r : Setoid A) (e : A×A) (es : List (A×A)) (f : Quotient r→ C) :
    Avoids r (e::es) f ↔ f (Quotient.mk r e.1)≠f (Quotient.mk r e.2) ∧ Avoids r es f := by
  simp only [Avoids,List.mem_cons,forall_eq_or_imp]

 theorem avoids_contract (r : Setoid A) (e : A×A) (es : List (A×A)) (h : ¬r.r e.1 e.2)
    (f : Quotient (contract r e.1 e.2 h)→ C) :
    Avoids r es (f∘contractMap r e.1 e.2 h) ↔ Avoids (contract r e.1 e.2 h) es f := Iff.rfl

section Weighted
variable [Finite A] [Fintype C]
noncomputable local instance collisionQuotientFintype (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def restrictedSum (r : Setoid A) (es : List (A×A)) (F : (Quotient r→ C)→ℝ) : ℝ:=
  ∑f : Quotient r→ C,if Avoids r es f then F f else 0

noncomputable def signedTerm {r : Setoid A} {es : List (A×A)}
    (F : (Quotient r→ C)→ℝ) (c : Code A r es) : ℝ:=
  (-1:ℝ)^rank c*∑g : Quotient (terminal c)→ C,F (g∘classMap c)

 theorem signedTerm_delete {r : Setoid A} {e : A×A} {es : List (A×A)}
    (F : (Quotient r→ C)→ℝ) (h : ¬r.r e.1 e.2) (c : Code A r es) :
    signedTerm F (.delete h c)=signedTerm F c := rfl

 theorem signedTerm_merge {r : Setoid A} {e : A×A} {es : List (A×A)}
    (F : (Quotient r→ C)→ℝ) (h : ¬r.r e.1 e.2) (c : Code A (contract r e.1 e.2 h) es) :
    signedTerm F (.merge h c)=
      -signedTerm (fun g=>F (g∘contractMap r e.1 e.2 h)) c := by
  change (-1:ℝ)^(rank c+1)*
      (∑g : Quotient (terminal c)→ C,F ((g∘classMap c)∘contractMap r e.1 e.2 h))=
    -((-1:ℝ)^rank c*
      (∑g : Quotient (terminal c)→ C,F ((g∘classMap c)∘contractMap r e.1 e.2 h)))
  rw [pow_succ]
  ring

 theorem restrictedSum_cons (r : Setoid A) (e : A×A) (es : List (A×A))
    (h : ¬r.r e.1 e.2) (F : (Quotient r→ C)→ℝ) :
    restrictedSum r (e::es) F=restrictedSum r es F-
      restrictedSum (contract r e.1 e.2 h) es (fun g=>F (g∘contractMap r e.1 e.2 h)) := by
  classical
  have he:=unequal_label_sum r e.1 e.2 h (fun f=>if Avoids r es f then F f else 0)
  have hl : restrictedSum r (e::es) F=
      ∑f : Quotient r→ C,if f (Quotient.mk r e.1)≠f (Quotient.mk r e.2) then
        (if Avoids r es f then F f else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro f _
    rw [avoids_cons]
    by_cases h1 : f (Quotient.mk r e.1)≠f (Quotient.mk r e.2) <;>
      by_cases h2 : Avoids r es f <;> simp [h1,h2]
  rw [hl,he]
  rfl

 theorem restrictedSum_eq_signed_codes (r : Setoid A) (es : List (A×A))
    (F : (Quotient r→ C)→ℝ) :
    restrictedSum r es F=∑c : Code A r es,signedTerm F c := by
  classical
  induction es generalizing r with
  | nil=>
    let : Unique (Code A r []) := { default:=Code.nil r,uniq:=fun c=>by cases c;rfl }
    rw [Fintype.sum_unique]
    change restrictedSum r [] F=signedTerm F (Code.nil r)
    simp [restrictedSum,Avoids,signedTerm,rank,terminal,classMap,Function.comp_def]
    rfl
  | cons e es ih=>
    by_cases h : r.r e.1 e.2
    · let : IsEmpty (Code A r (e::es)):=⟨fun c=>by cases c with
        | delete hn _=>exact hn h
        | merge hn _=>exact hn h⟩
      have hz : restrictedSum r (e::es) F=0 := by
        apply Finset.sum_eq_zero
        intro f _
        apply ite_eq_right
        intro hf
        exact (hf e List.mem_cons_self) (congrArg f (Quotient.sound h))
      rw [hz]
      simp only [Finset.univ_eq_empty,Finset.sum_empty]
    · rw [restrictedSum_cons r e es h F,ih r,ih (contract r e.1 e.2 h)]
      symm
      calc
        _=∑z : Code A r es⊕Code A (contract r e.1 e.2 h) es,
            Sum.elim (signedTerm F) (fun c=>-signedTerm (fun g=>F (g∘contractMap r e.1 e.2 h)) c) z := by
          apply Fintype.sum_equiv (consEquiv r e es h)
          intro c
          cases c with
          | delete _ c=>rfl
          | merge _ c=>exact signedTerm_merge F h c
        _=_ := by
          rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl,Sum.elim_inr,Finset.sum_neg_distrib,sub_eq_add_neg]
end Weighted
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `collision_initial_separation` -/

section

/-! A surviving code never repairs a forbidden equality already present
in the ORIGINAL partition. Conversely, if all original forbidden pairs
are separated, the literal all-delete code exists. No numerical color
cardinality or admissible-label witness is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A : Type*}

 theorem code_initial_separated {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) : ∀e∈es,¬r.r e.1 e.2 := by
  induction c with
  | nil r=>intro e he;cases he
  | @delete r e es h c ih=>
    intro a ha
    rcases List.mem_cons.mp ha with he|ha
    · subst a;exact h
    · exact ih a ha
  | @merge r e es h c ih=>
    intro a ha
    rcases List.mem_cons.mp ha with he|ha
    · subst a;exact h
    · intro hr
      exact ih a ha (le_contract r e.1 e.2 h hr)

 theorem code_initial_avoids {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) : Avoids r es (id : Quotient r→ Quotient r) := by
  intro e he hq
  exact code_initial_separated c e he (Quotient.exact hq)

 theorem nonempty_code_iff_initial_separated (r : Setoid A) (es : List (A×A)) :
    Nonempty (Code A r es) ↔ ∀e∈es,¬r.r e.1 e.2 := by
  constructor
  · rintro ⟨c⟩
    exact code_initial_separated c
  · induction es with
    | nil=>intro _;exact ⟨Code.nil r⟩
    | cons e es ih=>
      intro h
      have hh : ¬r.r e.1 e.2:=h e List.mem_cons_self
      obtain ⟨c⟩:=ih (fun a ha=>h a (List.mem_cons_of_mem e ha))
      exact ⟨Code.delete hh c⟩
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `collision_rank_count` -/

section

/-! The signed expansion has a genuine merge-ranked alphabet.
Each surviving branch records a subset of the original edge positions.
Its subset size is exactly the loss of current quotient classes, and the
rank-h carrier therefore has at most choose(E,h) elements. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A : Type*}

noncomputable def selectedPositions {r : Setoid A} {es : List (A×A)} (c : Code A r es) :
    Finset (Fin es.length):=Finset.univ.filter (fun i=>word c i=true)

 theorem rank_eq_word_count {r : Setoid A} {es : List (A×A)} (c : Code A r es) :
    rank c=∑i : Fin es.length,if word c i=true then 1 else 0 := by
  induction c with
  | nil r=>simp [rank,word]
  | delete h c ih=>simp [rank,word,Fin.sum_univ_succ,ih]
  | merge h c ih=>simp [rank,word,Fin.sum_univ_succ,ih,Nat.add_comm]

 theorem selectedPositions_card {r : Setoid A} {es : List (A×A)} (c : Code A r es) :
    (selectedPositions c).card=rank c := by
  rw [rank_eq_word_count]
  exact Finset.card_filter _ _

 theorem selectedPositions_injective (r : Setoid A) (es : List (A×A)) :
    Function.Injective (selectedPositions : Code A r es→ Finset (Fin es.length)) := by
  intro c d he
  apply word_injective r es
  funext i
  have hi : (word c i=true)↔(word d i=true):=by
    have hh:=Iff.of_eq (congrArg (fun S : Finset (Fin es.length)=>i∈S) he)
    simpa only [selectedPositions,Finset.mem_filter,Finset.mem_univ,true_and] using hh
  cases hc : word c i <;> cases hd : word d i <;> simp_all

noncomputable def rankPositionEmbedding (r : Setoid A) (es : List (A×A)) (h : ℕ) :
    {c : Code A r es //rank c=h}↪{S : Finset (Fin es.length) //S.card=h} where
  toFun c:=⟨selectedPositions c.val,(selectedPositions_card c.val).trans c.property⟩
  inj' c d he:=by
    apply Subtype.ext
    exact selectedPositions_injective r es (congrArg Subtype.val he)

 theorem fixed_card_subsets_count (n h : ℕ) :
    Nat.card {S : Finset (Fin n) //S.card=h}=n.choose h := by
  classical
  let E : {S : Finset (Fin n) //S.card=h}≃
      {S : Finset (Fin n) //S∈(Finset.univ : Finset (Fin n)).powersetCard h}:=
    Equiv.subtypeEquivRight (fun S=>by simp only [Finset.mem_powersetCard,Finset.subset_univ,true_and])
  rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe,
    Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

 theorem rank_code_count (r : Setoid A) (es : List (A×A)) (h : ℕ) :
    Nat.card {c : Code A r es //rank c=h}≤ es.length.choose h := by
  have hc:=Nat.card_le_card_of_injective (rankPositionEmbedding r es h)
    (rankPositionEmbedding r es h).injective
  exact hc.trans_eq (fixed_card_subsets_count es.length h)

 theorem rank_eq_actual_class_loss [Finite A] {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) :
    rank c=Nat.card (Quotient r)-Nat.card (Quotient (terminal c)) := by
  have h:=terminal_card_add_rank c
  omega

 theorem actual_loss_code_count [Finite A] (r : Setoid A) (es : List (A×A)) (h : ℕ) :
    Nat.card {c : Code A r es //
      Nat.card (Quotient r)-Nat.card (Quotient (terminal c))=h}≤ es.length.choose h := by
  let E : {c : Code A r es //Nat.card (Quotient r)-Nat.card (Quotient (terminal c))=h}≃
      {c : Code A r es //rank c=h}:=
    Equiv.subtypeEquivRight (fun c=>by rw [rank_eq_actual_class_loss c])
  rw [Nat.card_congr E]
  exact rank_code_count r es h
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `collision_support` -/

section

/-! A rank-h deletion/contraction code touches at most 2h original
quotient classes. Every other original class keeps its complete tag;
no outside class can merge with the support or another outside class.
These are exact quotient statements, not a numerical kernel estimate. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
universe u v w
variable {A : Type u} {V : Type v} {C : Type w}

 theorem mergeMap_eval (a b : V) (hab : a≠b) (f : V→ C)
    (hf : f a=f b) (v : V) : f (mergeMap a b hab v).val=f v := by
  classical
  by_cases hv : v=b
  · subst v
    rw [mergeMap_right]
    exact hf
  · simp only [mergeMap,dite_eq_right hv]

 theorem contract_le_of_rel (r s : Setoid A) (x y : A)
    (hxy : ¬r.r x y) (hrs : r ≤ s) (hs : s.r x y) :
    contract r x y hxy ≤ s := by
  let f : Quotient r→ Quotient s:=Quotient.map id hrs
  have hf : f (Quotient.mk r x)=f (Quotient.mk r y):=Quotient.sound hs
  intro a b hab
  change mergeMap (Quotient.mk r x) (Quotient.mk r y) _ (Quotient.mk r a)=
    mergeMap (Quotient.mk r x) (Quotient.mk r y) _ (Quotient.mk r b) at hab
  have hh:=congrArg (fun q : {q : Quotient r //q≠Quotient.mk r y}=>f q.val) hab
  rw [mergeMap_eval _ _ _ f hf,mergeMap_eval _ _ _ f hf] at hh
  exact Quotient.exact hh

 theorem terminal_le_of_selected_relations {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) : ∀s : Setoid A,r ≤ s→
      (∀i : Fin es.length,word c i=true→ s.r (es.get i).1 (es.get i).2)→ terminal c ≤ s := by
  induction c with
  | nil r=>intro s hrs _;exact hrs
  | @delete r e es h c ih=>
    intro s hrs he
    apply ih s hrs
    intro i hi
    have hh:=he i.succ hi
    change s.r (es.get i).1 (es.get i).2 at hh
    exact hh
  | @merge r e es h c ih=>
    intro s hrs he
    have hhead : s.r e.1 e.2:=he 0 rfl
    apply ih s (contract_le_of_rel r s e.1 e.2 h hrs hhead)
    intro i hi
    have hh:=he i.succ hi
    change s.r (es.get i).1 (es.get i).2 at hh
    exact hh

noncomputable def selectedVertices {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) : Finset A:=by
  classical
  exact ((selectedPositions c).product (Finset.univ : Finset (Fin 2))).image
    (fun p=>if p.2=0 then (es.get p.1).1 else (es.get p.1).2)

 theorem selectedVertices_card_le {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) : (selectedVertices c).card ≤ 2*rank c := by
  classical
  have h:=Finset.card_image_le (s:=(selectedPositions c).product (Finset.univ : Finset (Fin 2)))
    (f:=fun p=>if p.2=0 then (es.get p.1).1 else (es.get p.1).2)
  simpa only [selectedVertices,Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_fin,
    selectedPositions_card,Nat.mul_comm] using h

 theorem selectedVertices_left {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) (i : Fin es.length) (hi : word c i=true) :
    (es.get i).1∈selectedVertices c := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨(i,0),Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,?_⟩
  · simpa only [selectedPositions,Finset.mem_filter,Finset.mem_univ,true_and] using hi
  · simp

 theorem selectedVertices_right {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) (i : Fin es.length) (hi : word c i=true) :
    (es.get i).2∈selectedVertices c := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨(i,1),Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,?_⟩
  · simpa only [selectedPositions,Finset.mem_filter,Finset.mem_univ,true_and] using hi
  · have hne : (1 : Fin 2)≠0:=by decide
    simp only [ite_eq_right hne]

noncomputable def support {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) : Finset (Quotient r):=by
  classical
  exact (selectedVertices c).image (Quotient.mk r)

 theorem support_card_le {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) : (support c).card ≤ 2*rank c := by
  classical
  change ((selectedVertices c).image (Quotient.mk r)).card ≤ 2*rank c
  exact (Finset.card_image_le).trans (selectedVertices_card_le c)

 theorem terminal_le_support_tag {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) :
    terminal c ≤ Setoid.ker (fun a=>quotientBoundaryTag (support c) (Quotient.mk r a)) := by
  classical
  apply terminal_le_of_selected_relations c
  · intro a b hab
    change quotientBoundaryTag (support c) (Quotient.mk r a)=
      quotientBoundaryTag (support c) (Quotient.mk r b)
    rw [Quotient.sound hab]
  · intro i hi
    have hx : Quotient.mk r (es.get i).1∈support c:=
      Finset.mem_image.mpr ⟨_,selectedVertices_left c i hi,rfl⟩
    have hy : Quotient.mk r (es.get i).2∈support c:=
      Finset.mem_image.mpr ⟨_,selectedVertices_right c i hi,rfl⟩
    change quotientBoundaryTag (support c) (Quotient.mk r (es.get i).1)=
      quotientBoundaryTag (support c) (Quotient.mk r (es.get i).2)
    simp only [quotientBoundaryTag,ite_eq_left hx,ite_eq_left hy]

 theorem classMap_support_tag_eq {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) (q q' : Quotient r) (he : classMap c q=classMap c q') :
    quotientBoundaryTag (support c) q=quotientBoundaryTag (support c) q' := by
  induction q using Quotient.inductionOn with
  | h a=>
    induction q' using Quotient.inductionOn with
    | h b=>
      rw [classMap_mk,classMap_mk] at he
      exact terminal_le_support_tag c (Quotient.exact he)

 theorem classMap_support_mem_iff {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) (q q' : Quotient r) (he : classMap c q=classMap c q') :
    q∈support c ↔ q'∈support c := by
  classical
  have hh:=classMap_support_tag_eq c q q' he
  constructor
  · intro hq
    by_contra hq'
    simp only [quotientBoundaryTag,ite_eq_left hq,ite_eq_right hq',reduceCtorEq] at hh
  · intro hq'
    by_contra hq
    simp only [quotientBoundaryTag,ite_eq_right hq,ite_eq_left hq',reduceCtorEq] at hh

 theorem classMap_eq_of_not_mem_support {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) (q q' : Quotient r) (hq : q∉support c)
    (he : classMap c q=classMap c q') : q=q' := by
  classical
  have hq' : q'∉support c:=fun h=>(hq ((classMap_support_mem_iff c q q' he).mpr h))
  have hh:=classMap_support_tag_eq c q q' he
  simpa only [quotientBoundaryTag,ite_eq_right hq,ite_eq_right hq',Option.some.injEq] using hh

 theorem classMap_off_support_injective {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) :
    Function.Injective (fun q : {q : Quotient r //q∉support c}=>classMap c q.val) := by
  intro q q' he
  apply Subtype.ext
  exact classMap_eq_of_not_mem_support c q.val q'.val q.property he
end EllipsoidFitting.Graph.FiniteCollision

end
