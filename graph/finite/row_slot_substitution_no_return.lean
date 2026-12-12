import Mathlib.Basic.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import graph.coefficient_contraction
import Mathlib.Order.Fin.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FinCases

/-!
# Row slot substitution no return

This module collects the following parts, each in its own section:

- `option_word_signed_count`: Exact finite Option-word coefficients. None marks a retained original position; every Some carries its actual token weight. Complete word sums are taken before coefficients or absolute values.
- `path_embedding_orientation`: A genuine injective finite path map has one global orientation. The assertion includes empty and one-point domains and uses only actual adjacent-index images; no independently supplied orientation is 
- `pendant_component`: Literal pendant extensions of generated components. Old vertices remain original; each new vertex has its one real anchor. Relation closure, quotient classes and component cardinal changes are compute
- `row_slot_substitution_no_return`: Literal endpoint-slot replacement preserves the actual absence of an internal row mate. This finite statement uses only slot and physical row charts; there is no quotient-kernel or normalization assum
-/

/-! ## `option_word_signed_count` -/

section

/-! Exact finite Option-word coefficients. None marks a retained original
position; every Some carries its actual token weight. Complete word sums
are taken before coefficients or absolute values. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteOptionWord
open Polynomial
variable {A : Type} [Fintype A]

 def noneDegree : Option A→ℕ
  | none=>1
  | some _=>0
 def tokenWeight (w : A→ℝ) : Option A→ℝ
  | none=>1
  | some a=>w a
 def noneCount {N : ℕ} (f : Fin N→ Option A) : ℕ:=∑i,noneDegree (f i)
noncomputable def wordWeight (w : A→ℝ) {N : ℕ} (f : Fin N→ Option A) : ℝ:=∏i,tokenWeight w (f i)
omit [Fintype A] in
noncomputable def letterPolynomial (w : A→ℝ) : Option A→ℝ[X]
  | none=>X
  | some a=>C (w a)

 omit [Fintype A] in
 theorem letterPolynomial_eq (w : A→ℝ) (o : Option A) :
    letterPolynomial w o=C (tokenWeight w o)*X^(noneDegree o):=by
  cases o <;> simp [letterPolynomial,tokenWeight,noneDegree]

 omit [Fintype A] in
 theorem wordPolynomial_eq (w : A→ℝ) {N : ℕ} (f : Fin N→ Option A) :
    (∏i,letterPolynomial w (f i))=C (wordWeight w f)*X^(noneCount f):=by
  simp_rw [letterPolynomial_eq]
  rw [Finset.prod_mul_distrib,←map_prod,Finset.prod_pow_eq_pow_sum]
  rfl

 theorem signed_word_polynomial_sum (w : A→ℝ) (N : ℕ) :
    (∑f : Fin N→ Option A,∏i,letterPolynomial w (f i))=(X+C (∑a,w a))^N:=by
  rw [←Fintype.prod_sum]
  have h : (∑o : Option A,letterPolynomial w o)=X+C (∑a,w a):=by
    rw [Fintype.sum_option]
    simp only [letterPolynomial,map_sum]
  simp_rw [h]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

 theorem signed_word_coefficient (w : A→ℝ) (N n : ℕ) :
    (∑f : Fin N→ Option A,if noneCount f=n then wordWeight w f else 0)=
      (N.choose n : ℝ)*(∑a,w a)^(N-n):=by
  have h:=congrArg (fun p : ℝ[X]=>p.coeff n) (signed_word_polynomial_sum w N)
  simp only [Polynomial.finsetSum_coeff] at h
  simp_rw [wordPolynomial_eq] at h
  simpa only [Polynomial.coeff_C_mul,Polynomial.coeff_mul_C,Polynomial.coeff_X_pow,
    Polynomial.coeff_X_add_C_pow,mul_ite,ite_mul,mul_one,mul_zero,one_mul,zero_mul,eq_comm,mul_comm] using h

 omit [Fintype A] in
 theorem tokenWeight_one (o : Option A) : tokenWeight (fun _ : A=>(1 : ℝ)) o=1:=by cases o <;> rfl
 omit [Fintype A] in
 theorem wordWeight_one {N : ℕ} (f : Fin N→ Option A) : wordWeight (fun _ : A=>(1 : ℝ)) f=1:=by
  simp only [wordWeight,tokenWeight_one,Finset.prod_const_one]

 theorem option_word_noneCount_card (N n : ℕ) :
    Nat.card {f : Fin N→ Option A //noneCount f=n}=N.choose n*Nat.card A^(N-n):=by
  have h:=signed_word_coefficient (fun _ : A=>(1 : ℝ)) N n
  simp only [wordWeight_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    ←Nat.card_eq_fintype_card] at h
  have he : (Nat.card {f : Fin N→ Option A //noneCount f=n} : ℝ)=
      ∑f : Fin N→ Option A,if noneCount f=n then (1 : ℝ) else 0:=by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp only [Finset.sum_boole]
  apply Nat.cast_injective (R:=ℝ)
  simpa only [Nat.cast_mul,Nat.cast_pow] using he.trans h

end EllipsoidFitting.Graph.FiniteOptionWord

end

/-! ## `path_embedding_orientation` -/

section

/-! A genuine injective finite path map has one global orientation.
The assertion includes empty and one-point domains and uses only actual
adjacent-index images; no independently supplied orientation is needed. -/
namespace EllipsoidFitting.Graph.FiniteLinearInvolution

theorem monotone_or_antitone_of_injective_neighbors {N M : ℕ} (f : Fin N→ Fin M)
    (hinj : Function.Injective f)
    (hstep : ∀i j : Fin N,i.val+1=j.val→
      (f i).val+1=(f j).val ∨ (f j).val+1=(f i).val) : Monotone f ∨ Antitone f := by
  let g : ℕ→ℕ:=fun t=>if ht : t< N then (f ⟨t,ht⟩).val else 0
  have hg (t : ℕ) (ht : t< N) : g t=(f ⟨t,ht⟩).val:=by
    simp only [g,dite_eq_left ht]
  have hgi : ∀a,N>a→∀b,N>b→ g a=g b→ a=b:=by
    intro a ha b hb he
    rw [hg a ha,hg b hb] at he
    exact congrArg Fin.val (hinj (Fin.ext he))
  have hgs : ∀t,t+1< N→ g t+1=g (t+1) ∨ g (t+1)+1=g t:=by
    intro t ht
    have hh:=hstep ⟨t,by omega⟩ ⟨t+1,ht⟩ rfl
    simpa only [hg t (by omega),hg (t+1) ht] using hh
  rcases RootedStemPayload.injective_unit_step_sequence g N hgi hgs with hi|hi
  · left
    intro i j hij
    have hfi:=hi i.val i.isLt
    have hfj:=hi j.val j.isLt
    have hgi' : g i.val=(f i).val:=by simpa only [Fin.eta] using hg i.val i.isLt
    have hgj' : g j.val=(f j).val:=by simpa only [Fin.eta] using hg j.val j.isLt
    rw [hgi'] at hfi
    rw [hgj'] at hfj
    change i.val≤ j.val at hij
    change (f i).val≤(f j).val
    omega
  · right
    intro i j hij
    have hfi:=hi i.val i.isLt
    have hfj:=hi j.val j.isLt
    have hgi' : g i.val=(f i).val:=by simpa only [Fin.eta] using hg i.val i.isLt
    have hgj' : g j.val=(f j).val:=by simpa only [Fin.eta] using hg j.val j.isLt
    rw [hgi'] at hfi
    rw [hgj'] at hfj
    change i.val≤ j.val at hij
    change (f j).val≤(f i).val
    omega
end EllipsoidFitting.Graph.FiniteLinearInvolution

end

/-! ## `pendant_component` -/

section

/-! Literal pendant extensions of generated components. Old vertices
remain original; each new vertex has its one real anchor. Relation
closure, quotient classes and component cardinal changes are computed
from these generators, rather than supplied as reader hypotheses. -/
open scoped Classical
namespace EllipsoidFitting.Graph.PendantComponent
variable {V J : Type*}

inductive Step (R : V→ V→ Prop) (anchor : J→ V) : (V⊕J)→(V⊕J)→ Prop
  | old {x y : V} (h : R x y) : Step R anchor (.inl x) (.inl y)
  | attach (j : J) : Step R anchor (.inr j) (.inl (anchor j))

def collapse (anchor : J→ V) : V⊕J→ V:=Sum.elim id anchor

def baseSetoid (R : V→ V→ Prop) : Setoid V:=Relation.EqvGen.setoid R

def upperSetoid (R : V→ V→ Prop) (anchor : J→ V) : Setoid (V⊕J):=
  Relation.EqvGen.setoid (Step R anchor)

theorem upper_le_collapse (R : V→ V→ Prop) (anchor : J→ V) :
    upperSetoid R anchor≤ Setoid.comap (collapse anchor) (baseSetoid R) :=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | old h=>exact Relation.EqvGen.rel _ _ h
  | attach j=>exact Relation.EqvGen.refl _

theorem base_le_old (R : V→ V→ Prop) (anchor : J→ V) :
    baseSetoid R≤ Setoid.comap Sum.inl (upperSetoid R anchor) :=by
  apply Setoid.eqvGen_le
  intro x y h
  exact Relation.EqvGen.rel _ _ (Step.old h)

theorem collapse_section_related (R : V→ V→ Prop) (anchor : J→ V) (x : V⊕J) :
    (upperSetoid R anchor).r (.inl (collapse anchor x)) x :=by
  cases x with
  | inl x=>exact Relation.EqvGen.refl _
  | inr j=>exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Step.attach j))

theorem eqvGen_iff (R : V→ V→ Prop) (anchor : J→ V) (x y : V⊕J) :
    (upperSetoid R anchor).r x y ↔(baseSetoid R).r (collapse anchor x) (collapse anchor y) :=by
  constructor
  · intro h
    exact upper_le_collapse R anchor h
  · intro h
    exact (upperSetoid R anchor).trans
      ((upperSetoid R anchor).symm (collapse_section_related R anchor x))
      ((upperSetoid R anchor).trans (base_le_old R anchor h) (collapse_section_related R anchor y))

noncomputable def quotientMap (R : V→ V→ Prop) (anchor : J→ V) :
    Quotient (upperSetoid R anchor)→ Quotient (baseSetoid R):=
  Quotient.lift (fun x=>Quotient.mk _ (collapse anchor x))
    (fun _x _y h=>Quotient.sound (upper_le_collapse R anchor h))

noncomputable def quotientEquiv (R : V→ V→ Prop) (anchor : J→ V) :
    Quotient (upperSetoid R anchor)≃Quotient (baseSetoid R) :=by
  apply Equiv.ofBijective (quotientMap R anchor)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x=>
      induction y using Quotient.inductionOn with
      | h y=>
        intro h
        exact Quotient.sound ((eqvGen_iff R anchor x y).mpr (Quotient.exact h))
  · intro q
    induction q using Quotient.inductionOn with
    | h x=>exact ⟨Quotient.mk _ (.inl x),rfl⟩

abbrev Component (R : V→ V→ Prop) (a : V):={x : V // (baseSetoid R).r a x}

noncomputable def componentFiberEquiv (R : V→ V→ Prop) (anchor : J→ V) (a : V) :
    {x : V⊕J // (upperSetoid R anchor).r (.inl a) x}≃
      Component R a ⊕ {j : J // (baseSetoid R).r a (anchor j)} where
  toFun z:=by
    rcases z with ⟨x,h⟩
    cases x with
    | inl x=>exact .inl ⟨x,upper_le_collapse R anchor h⟩
    | inr j=>exact .inr ⟨j,upper_le_collapse R anchor h⟩
  invFun z:=by
    cases z with
    | inl x=>exact ⟨.inl x.val,(eqvGen_iff R anchor _ _).mpr x.property⟩
    | inr j=>exact ⟨.inr j.val,(eqvGen_iff R anchor _ _).mpr j.property⟩
  left_inv z:=by rcases z with ⟨x,h⟩;cases x <;> rfl
  right_inv z:=by cases z <;> rfl

theorem component_card [Finite V] [Finite J] (R : V→ V→ Prop) (anchor : J→ V) (a : V) :
    Nat.card {x : V⊕J // (upperSetoid R anchor).r (.inl a) x}=
      Nat.card (Component R a)+Nat.card {j : J // (baseSetoid R).r a (anchor j)} :=by
  rw [Nat.card_congr (componentFiberEquiv R anchor a),Nat.card_sum]

theorem component_card_at_anchor [Finite V] [Finite J] (R : V→ V→ Prop) (anchor : J→ V)
    (hclasses : ∀i j,(baseSetoid R).r (anchor i) (anchor j)→ i=j) (i : J) :
    Nat.card {x : V⊕J // (upperSetoid R anchor).r (.inl (anchor i)) x}=
      Nat.card (Component R (anchor i))+1 :=by
  rw [component_card]
  have hcard : Nat.card {j : J // (baseSetoid R).r (anchor i) (anchor j)}=1:=by
    let : Unique {j : J // (baseSetoid R).r (anchor i) (anchor j)}:={
      default:=⟨i,(baseSetoid R).refl _⟩
      uniq:=fun j=>Subtype.ext (hclasses i j.val j.property).symm }
    exact Nat.card_unique
  rw [hcard]
end EllipsoidFitting.Graph.PendantComponent

end

/-! ## `row_slot_substitution_no_return` -/

section

/-! Literal endpoint-slot replacement preserves the actual absence of
an internal row mate. This finite statement uses only slot and physical
row charts; there is no quotient-kernel or normalization assumption. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RowSlotSubstitution

def NoReturnAt {A R : Type*} (row : A→ R) (P : A→ A) (v : R) : Prop:=
  ∀x,row x=v→ row (P x)≠v

private theorem rev_ne_self (j : Fin 2) : j.rev≠j := by fin_cases j <;> decide

theorem noReturn_old_iff_and_fresh {A B R S : Type*}
    (P : A→ A) (Q : B→ B) (E : A⊕((Fin 2×Fin 2)×Fin 2)≃B) (J : R⊕Fin 2≃S)
    (row : A→ R) (row' : B→ S) (select : Fin 2→ Fin 2→ A) (selectedRow : Fin 2→ R)
    (hP : Function.Involutive P)
    (hselect : ∀j u,∃v,P (select j u)=select j.rev v)
    (hselectedRow : ∀j u,row (select j u)=selectedRow j)
    (hQold : ∀x,Q (E (.inl x))=E (.inl (P x)))
    (hQnew : ∀j t u,∃v,Q (E (.inr ((j,t),u)))=E (.inr ((j.rev,t),v)))
    (hrowSelected : ∀j u,row' (E (.inl (select j u)))=J (.inr j))
    (hrowOther : ∀x,¬(∃j u,select j u=x)→ row' (E (.inl x))=J (.inl (row x)))
    (hrowNew : ∀j t u,row' (E (.inr ((j,t),u)))=
      if t=0 then J (.inl (selectedRow j)) else J (.inr j)) :
    (∀v,NoReturnAt row' Q (J (.inl v))↔NoReturnAt row P v) ∧
      ∀j,NoReturnAt row' Q (J (.inr j)) := by
  let Selected (x : A):=∃j u,select j u=x
  have hselected (x : A) : Selected (P x)↔Selected x := by
    have hforward (z : A) (hz : Selected z) : Selected (P z) := by
      obtain ⟨j,u,rfl⟩:=hz
      obtain ⟨v,hv⟩:=hselect j u
      exact ⟨j.rev,v,hv.symm⟩
    constructor
    · intro hx
      have hh:=hforward (P x) hx
      simpa only [hP x] using hh
    · exact hforward x
  constructor
  · intro v
    constructor
    · intro h x hx
      by_cases hs : Selected x
      · obtain ⟨j,u,rfl⟩:=hs
        intro he
        obtain ⟨w,hw⟩:=hselect j u
        have h1 : selectedRow j=v:=by simpa only [hselectedRow] using hx
        have h2 : selectedRow j.rev=v:=by simpa only [hw,hselectedRow] using he
        have hz : row' (E (.inr ((j,0),u)))=J (.inl v) := by
          rw [hrowNew,ite_eq_left rfl,h1]
        obtain ⟨w',hw'⟩:=hQnew j 0 u
        apply h (E (.inr ((j,0),u))) hz
        rw [hw',hrowNew,ite_eq_left rfl,h2]
      · have hsp : ¬Selected (P x):=fun hh=>hs ((hselected x).mp hh)
        have hu:=h (E (.inl x)) ((hrowOther x hs).trans (congrArg (fun r=>J (.inl r)) hx))
        intro he
        apply hu
        rw [hQold,hrowOther (P x) hsp]
        exact congrArg (fun r=>J (.inl r)) he
    · intro h z hz he
      obtain ⟨w,rfl⟩:=E.surjective z
      cases w with
      | inl x=>
        by_cases hs : Selected x
        · obtain ⟨j,u,rfl⟩:=hs
          have hh:=J.injective ((hrowSelected j u).symm.trans hz)
          cases hh
        · have hsp : ¬Selected (P x):=fun hh=>hs ((hselected x).mp hh)
          have hx : row x=v:=Sum.inl.inj (J.injective ((hrowOther x hs).symm.trans hz))
          have hp : row' (E (.inl (P x)))=J (.inl v):=by simpa only [hQold] using he
          exact h x hx (Sum.inl.inj (J.injective ((hrowOther (P x) hsp).symm.trans hp)))
      | inr w=>
        rcases w with ⟨⟨j,t⟩,u⟩
        by_cases ht : t=0
        · subst t
          rw [hrowNew,ite_eq_left rfl] at hz
          obtain ⟨v',hv'⟩:=hQnew j 0 u
          have hp : row' (E (.inr ((j.rev,0),v')))=J (.inl v):=by simpa only [hv'] using he
          rw [hrowNew,ite_eq_left rfl] at hp
          have h1 : selectedRow j=v:=Sum.inl.inj (J.injective hz)
          have h2 : selectedRow j.rev=v:=Sum.inl.inj (J.injective hp)
          obtain ⟨w,hw⟩:=hselect j 0
          apply h (select j 0) ((hselectedRow j 0).trans h1)
          rw [hw,hselectedRow]
          exact h2
        · rw [hrowNew,ite_eq_right ht] at hz
          have hh:=J.injective hz
          cases hh
  · intro j z hz he
    obtain ⟨w,rfl⟩:=E.surjective z
    cases w with
    | inl x=>
      by_cases hs : Selected x
      · obtain ⟨i,u,rfl⟩:=hs
        have hi : i=j:=Sum.inr.inj (J.injective ((hrowSelected i u).symm.trans hz))
        obtain ⟨v,hv⟩:=hselect i u
        have hp : row' (E (.inl (select i.rev v)))=J (.inr j):=by
          simpa only [hQold,hv] using he
        have hj : i.rev=j:=Sum.inr.inj (J.injective ((hrowSelected i.rev v).symm.trans hp))
        exact rev_ne_self i (hj.trans hi.symm)
      · have hh:=J.injective ((hrowOther x hs).symm.trans hz)
        cases hh
    | inr w=>
      rcases w with ⟨⟨i,t⟩,u⟩
      by_cases ht : t=0
      · rw [hrowNew,ite_eq_left ht] at hz
        have hh:=J.injective hz
        cases hh
      · rw [hrowNew,ite_eq_right ht] at hz
        have hi : i=j:=Sum.inr.inj (J.injective hz)
        obtain ⟨v,hv⟩:=hQnew i t u
        have hp : row' (E (.inr ((i.rev,t),v)))=J (.inr j):=by simpa only [hv] using he
        rw [hrowNew,ite_eq_right ht] at hp
        have hj : i.rev=j:=Sum.inr.inj (J.injective hp)
        exact rev_ne_self i (hj.trans hi.symm)
end EllipsoidFitting.Graph.RowSlotSubstitution

end
