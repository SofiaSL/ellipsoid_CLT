import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.Logic.Equiv.Basic

/-!
# Strip

This module collects the following parts, each in its own section:

- `list_frontier`: The computed least nonempty numeric strip stream
- `codec_relation`: A canonical relation built from genuine local strip equivalences
- `codec_existence`: Existence of canonical finite-strip encoding and decoding
- `codec_equiv`: The full finite-strip family equivalence
- `codec_metadata`: Exact metadata of the derived independent finite-strip family
- `local_domains`: Refinement and disjoint cases for genuine local equivalences
- `local_refinement_congr`: Predicate presentation of a refined local equivalence
-/

/-! ## `list_frontier` -/

section

/-! # The computed least nonempty numeric strip stream

Finite list arrays have a true decreasing size. Removing the head at the
least nonempty label is inverse to inserting a head there, provided all
smaller streams are empty. No geometric or reconstruction data occur here.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph
namespace FiniteStripLists

variable {N : ℕ} {β : Type*}

noncomputable def total (L : Fin N  →  List β) : ℕ := ∑i,(L i).length

 theorem length_le_total (L : Fin N  →  List β) (i : Fin N) : (L i).length ≤ total L :=
  Finset.single_le_sum (fun j _=>Nat.zero_le ((L j).length)) (Finset.mem_univ i)

 theorem total_eq_zero_iff (L : Fin N  →  List β) : total L=0 ↔ ∀i,L i=[]:=by
  constructor
  · intro h i
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h ▸ length_le_total L i))
  · intro h
    simp [total,h]

 theorem nonempty_of_total_pos (L : Fin N  →  List β) (h : 0< total L) :
    (Finset.univ.filter (fun i=>L i≠[])).Nonempty:=by
  by_contra hn
  have hz : ∀i,L i=[]:=by
    intro i
    by_contra hi
    exact hn ⟨i,by simp only [Finset.mem_filter,Finset.mem_univ,true_and];exact hi⟩
  have he:=(total_eq_zero_iff L).mpr hz
  omega

noncomputable def first (L : Fin N  →  List β) (h : 0< total L) : Fin N :=
  (Finset.univ.filter (fun i=>L i≠[])).min' (nonempty_of_total_pos L h)

 theorem first_nonempty (L : Fin N  →  List β) (h : 0< total L) : L (first L h)≠[]:=by
  have hm:=Finset.min'_mem _ (nonempty_of_total_pos L h)
  exact (Finset.mem_filter.mp hm).2

 theorem first_le (L : Fin N  →  List β) (h : 0< total L) (i : Fin N) (hi : L i≠[]) :
    first L h ≤ i:=by
  exact Finset.min'_le _ _ (by simp only [Finset.mem_filter,Finset.mem_univ,true_and];exact hi)

 theorem before_first (L : Fin N  →  List β) (h : 0< total L) (j : Fin N)
    (hj : j < first L h) : L j=[]:=by
  by_contra hn
  exact (not_le_of_gt hj) (first_le L h j hn)

noncomputable def prepend (i : Fin N) (b : β) (L : Fin N  →  List β) : Fin N → List β :=
  Function.update L i (b::L i)

noncomputable def pop (i : Fin N) (L : Fin N  →  List β) : Fin N → List β :=
  Function.update L i (L i).tail

 theorem prepend_apply (i : Fin N) (b : β) (L : Fin N  →  List β) (j : Fin N) :
    prepend i b L j=if i=j then b::L j else L j:=by
  by_cases h:i=j
  · subst j;simp [prepend]
  · simp [prepend,Function.update_of_ne (Ne.symm h),h]

 theorem pop_apply (i : Fin N) (L : Fin N  →  List β) (j : Fin N) :
    pop i L j=if i=j then (L j).tail else L j:=by
  by_cases h:i=j
  · subst j;simp [pop]
  · simp [pop,Function.update_of_ne (Ne.symm h),h]

 theorem prepend_length (i : Fin N) (b : β) (L : Fin N  →  List β) (j : Fin N) :
    (prepend i b L j).length=(L j).length+if i=j then 1 else 0:=by
  rw [prepend_apply]
  split_ifs <;> simp

 theorem total_prepend (i : Fin N) (b : β) (L : Fin N  →  List β) :
    total (prepend i b L)=total L+1:=by
  simp only [total,prepend_length,Finset.sum_add_distrib]
  simp

 theorem pop_prepend (i : Fin N) (b : β) (L : Fin N  →  List β) :
    pop i (prepend i b L)=L:=by
  funext j
  by_cases h:i=j
  · subst j;simp [pop_apply,prepend_apply]
  · simp [pop_apply,prepend_apply,h]

 theorem prepend_head_pop (i : Fin N) (L : Fin N  →  List β) (hi : L i≠[]) :
    prepend i ((L i).head hi) (pop i L)=L:=by
  funext j
  by_cases h:i=j
  · subst j
    simp only [prepend_apply,pop_apply,ite_true]
    exact List.cons_head_tail hi
  · simp only [prepend_apply,pop_apply,h,ite_false]

 theorem total_pop_add_one (i : Fin N) (L : Fin N  →  List β) (hi : L i≠[]) :
    total (pop i L)+1=total L:=by
  calc
    _=total (prepend i ((L i).head hi) (pop i L)):=(total_prepend _ _ _).symm
    _=total L:=congrArg total (prepend_head_pop i L hi)

 theorem first_prepend (i : Fin N) (b : β) (L : Fin N  →  List β)
    (hbefore : ∀ j, j < i → L j=[]) :
    first (prepend i b L) (by rw [total_prepend];omega)=i:=by
  apply le_antisymm
  · exact first_le _ _ i (by simp [prepend_apply])
  · by_contra hn
    have hj : first (prepend i b L) (by rw [total_prepend];omega)< i:=lt_of_not_ge hn
    have hne:=first_nonempty (prepend i b L) (by rw [total_prepend];omega)
    have hji : i≠first (prepend i b L) (by rw [total_prepend];omega):=Ne.symm (ne_of_lt hj)
    rw [prepend_apply,ite_eq_right hji,hbefore _ hj] at hne
    exact hne rfl

 theorem pop_first_before (L : Fin N  →  List β) (h : 0< total L) (j : Fin N)
    (hj : j < first L h) : pop (first L h) L j=[]:=by
  rw [pop_apply,ite_eq_right (Ne.symm (ne_of_lt hj)),before_first L h j hj]

 theorem prepend_injective (i : Fin N) {b c : β} {L K : Fin N  →  List β}
    (h : prepend i b L=prepend i c K) : b=c ∧ L=K:=by
  have hi:=congrFun h i
  simp only [prepend_apply,ite_true,List.cons.injEq] at hi
  refine ⟨hi.1,?_⟩
  funext j
  by_cases hij:i=j
  · subst j;exact hi.2
  · have hj:=congrFun h j
    simpa only [prepend_apply,hij,ite_false] using hj

end FiniteStripLists
end EllipsoidFitting.Graph

end

/-! ## `codec_relation` -/

section

/-! # A canonical relation built from genuine local strip equivalences

The data are local forward/inverse equivalences and their unit and enabled
metadata. The complete finite-stream decoder is derived from these data.
The least numeric nonempty stream fixes the recursion order, so no
commutation law or stored contraction history is required.
-/

open scoped BigOperators Classical
universe u v
namespace EllipsoidFitting.Graph

structure FiniteStripSystem (α : Type u) (β : Type v) (N : ℕ) where
  units : α  →  Fin N  →  ℕ
  allowed : α  →  Fin N  →  Prop
  step : (i : Fin N)  →  (β × {a : α // allowed a i}) ≃ {a : α // 0< units a i}
  units_step : ∀i b a j, units ((step i) (b,a)).val j = units a.val j+if i=j then 1 else 0
  allowed_step : ∀i b a j, allowed ((step i) (b,a)).val j ↔ allowed a.val j

namespace FiniteStripSystem
variable {α : Type u} {β : Type v} {N : ℕ} (S : FiniteStripSystem α β N)

noncomputable def size (a : α) : ℕ := ∑i,S.units a i

 theorem size_step (i : Fin N) (b : β) (a : {a : α // S.allowed a i}) :
    S.size ((S.step i) (b,a)).val=S.size a.val+1:=by
  simp only [size,S.units_step,Finset.sum_add_distrib]
  simp

 theorem units_le_size (a : α) (i : Fin N) : S.units a i ≤ S.size a:=
  Finset.single_le_sum (fun j _=>Nat.zero_le (S.units a j)) (Finset.mem_univ i)

 theorem size_eq_zero_iff (a : α) : S.size a=0 ↔ ∀i,S.units a i=0:=by
  constructor
  · intro h i
    exact Nat.eq_zero_of_le_zero (h ▸ S.units_le_size a i)
  · intro h
    simp [size,h]

 theorem step_symm_value (a : α) (i : Fin N) (hi : 0< S.units a i) :
    ((S.step i) ((S.step i).symm ⟨a,hi⟩)).val=a:=
  congrArg Subtype.val ((S.step i).apply_symm_apply ⟨a,hi⟩)

 theorem positive_allowed (a : α) (i : Fin N) (hi : 0< S.units a i) : S.allowed a i:=by
  let p:=(S.step i).symm ⟨a,hi⟩
  have he : ((S.step i) p).val=a:=S.step_symm_value a i hi
  have hm:=S.allowed_step i p.1 p.2 i
  rw [he] at hm
  exact hm.mpr p.2.property

noncomputable def positiveLabels (a : α) : Finset (Fin N) :=
  Finset.univ.filter (fun i=>0< S.units a i)

 theorem positiveLabels_nonempty (a : α) (h : 0< S.size a) : (S.positiveLabels a).Nonempty:=by
  by_contra hn
  have hz : ∀i,S.units a i=0:=by
    intro i
    by_contra hi
    exact hn ⟨i,by simp only [positiveLabels,Finset.mem_filter,Finset.mem_univ,true_and];omega⟩
  have he:=(S.size_eq_zero_iff a).mpr hz
  omega

noncomputable def first (a : α) (h : 0< S.size a) : Fin N :=
  (S.positiveLabels a).min' (S.positiveLabels_nonempty a h)

 theorem first_positive (a : α) (h : 0< S.size a) : 0< S.units a (S.first a h):=
  (Finset.mem_filter.mp (Finset.min'_mem _ (S.positiveLabels_nonempty a h))).2

 theorem first_le (a : α) (h : 0< S.size a) (i : Fin N) (hi : 0< S.units a i) :
    S.first a h ≤ i:=
  Finset.min'_le _ _ (by simp only [positiveLabels,Finset.mem_filter,Finset.mem_univ,true_and];exact hi)

 theorem before_first (a : α) (h : 0< S.size a) (j : Fin N) (hj : j < S.first a h) :
    S.units a j=0:=by
  have hn : ¬0< S.units a j:=fun hp=>(not_le_of_gt hj) (S.first_le a h j hp)
  omega

def Terminal := {a : α // ∀i,S.units a i=0}

def Code := Σt : S.Terminal, {L : Fin N → List β // ∀i,¬S.allowed t.val i → L i=[]}

inductive Relation (t : α) : (Fin N → List β)  →  α  →  Prop
  | nil (hz : ∀i,S.units t i=0) : Relation t (fun _=>[]) t
  | cons (i : Fin N) (b : β) (L : Fin N → List β) (a : {a : α // S.allowed a i})
      (h : Relation t L a.val) (hbefore : ∀j,j < i → L j=[]) :
      Relation t (FiniteStripLists.prepend i b L) ((S.step i) (b,a)).val

variable {S}

 theorem Relation.units {t a : α} {L : Fin N → List β} (h : S.Relation t L a) (j : Fin N) :
    S.units a j=(L j).length:=by
  induction h with
  | nil hz=>simp [hz]
  | cons i b L a h hb ih=>rw [S.units_step,ih,FiniteStripLists.prepend_length]

 theorem Relation.allowed {t a : α} {L : Fin N → List β} (h : S.Relation t L a) (j : Fin N) :
    S.allowed a j ↔ S.allowed t j:=by
  induction h with
  | nil=>rfl
  | cons i b L a h hb ih=>exact (S.allowed_step i b a j).trans ih

 theorem Relation.terminal {t a : α} {L : Fin N → List β} (h : S.Relation t L a) :
    ∀i,S.units t i=0:=by
  induction h with
  | nil hz=>exact hz
  | cons i b L a h hb ih=>exact ih

 theorem Relation.mask {t a : α} {L : Fin N → List β} (h : S.Relation t L a) :
    ∀i,¬S.allowed t i → L i=[]:=by
  intro i hn
  by_contra hne
  have hp : 0< S.units a i:=by rw [h.units i];exact List.length_pos_iff.mpr hne
  exact hn ((h.allowed i).mp (S.positive_allowed a i hp))

 theorem Relation.size {t a : α} {L : Fin N → List β} (h : S.Relation t L a) :
    S.size a=FiniteStripLists.total L:=by
  simp only [FiniteStripSystem.size,FiniteStripLists.total,h.units]

 theorem Relation.first_cons {t : α} (i : Fin N) (b : β) (L : Fin N → List β)
    (a : {a : α // S.allowed a i}) (h : S.Relation t L a.val)
    (hb : ∀j,j < i → L j=[]) :
    S.first ((S.step i) (b,a)).val (by rw [S.size_step];omega)=i:=by
  apply le_antisymm
  · apply S.first_le
    rw [S.units_step,ite_eq_left rfl]
    omega
  · by_contra hn
    let j:=S.first ((S.step i) (b,a)).val (by rw [S.size_step];omega)
    have hj:j < i:=lt_of_not_ge hn
    have hp:=S.first_positive ((S.step i) (b,a)).val (by rw [S.size_step];omega)
    change 0< S.units ((S.step i) (b,a)).val j at hp
    rw [S.units_step,ite_eq_right (Ne.symm (ne_of_lt hj)),h.units j,hb j hj] at hp
    simp at hp

end FiniteStripSystem
end EllipsoidFitting.Graph

end

/-! ## `codec_existence` -/

section

/-! # Existence of canonical finite-strip encoding and decoding

Every permitted independent list array can be inserted from its terminal.
Conversely, every actual state contracts to a terminal with those lists.
Both inductions decrease the computed sum of units or list lengths.
-/

open scoped BigOperators Classical
universe u v
namespace EllipsoidFitting.Graph.FiniteStripSystem
variable {α : Type u} {β : Type v} {N : ℕ} (S : FiniteStripSystem α β N)

 theorem exists_decode (t : S.Terminal) (L : Fin N → List β)
    (hm : ∀i,¬S.allowed t.val i → L i=[]) : ∃a,S.Relation t.val L a:=by
  have aux : ∀k,∀L : Fin N → List β,FiniteStripLists.total L=k  → 
      (∀i,¬S.allowed t.val i → L i=[])  →  ∃a,S.Relation t.val L a:=by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih=>
      intro L he hm
      by_cases hz:FiniteStripLists.total L=0
      · have hL:L=(fun _=>[]):=funext ((FiniteStripLists.total_eq_zero_iff L).mp hz)
        rw [hL]
        exact ⟨t.val,Relation.nil t.property⟩
      · have hp:0< FiniteStripLists.total L:=Nat.pos_of_ne_zero hz
        let i:=FiniteStripLists.first L hp
        have hi:L i≠[]:=FiniteStripLists.first_nonempty L hp
        let b:=(L i).head hi
        let K:=FiniteStripLists.pop i L
        have hk:FiniteStripLists.total K< k:=by
          have ht:=FiniteStripLists.total_pop_add_one i L hi
          change FiniteStripLists.total K+1=FiniteStripLists.total L at ht
          omega
        have hKm:∀j,¬S.allowed t.val j → K j=[]:=by
          intro j hn
          have hj:=hm j hn
          simp only [K,FiniteStripLists.pop_apply,hj,List.tail_nil,ite_self]
        obtain ⟨a,ha⟩:=ih (FiniteStripLists.total K) hk K rfl hKm
        have hai:S.allowed a i:=by
          apply (ha.allowed i).mpr
          by_contra hn
          exact hi (hm i hn)
        have hb:∀j,j < i → K j=[]:=by
          intro j hj
          exact FiniteStripLists.pop_first_before L hp j hj
        have hc:S.Relation t.val (FiniteStripLists.prepend i b K)
            ((S.step i) (b,⟨a,hai⟩)).val:=Relation.cons i b K ⟨a,hai⟩ ha hb
        have hr:FiniteStripLists.prepend i b K=L:=FiniteStripLists.prepend_head_pop i L hi
        rw [hr] at hc
        exact ⟨_,hc⟩
  exact aux (FiniteStripLists.total L) L rfl hm

 theorem exists_encode (a : α) : ∃c : S.Code,S.Relation c.1.val c.2.val a:=by
  have aux : ∀k,∀a : α,S.size a=k  →  ∃c : S.Code,S.Relation c.1.val c.2.val a:=by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih=>
      intro a he
      by_cases hz:S.size a=0
      · have ht:∀i,S.units a i=0:=(S.size_eq_zero_iff a).mp hz
        exact ⟨⟨⟨a,ht⟩,⟨fun _=>[],by intros;rfl⟩⟩,Relation.nil ht⟩
      · have hp:0< S.size a:=Nat.pos_of_ne_zero hz
        let i:=S.first a hp
        have hi:0< S.units a i:=S.first_positive a hp
        let p:=(S.step i).symm ⟨a,hi⟩
        have hg:((S.step i) p).val=a:=S.step_symm_value a i hi
        have hk:S.size p.2.val< k:=by
          have ht:=S.size_step i p.1 p.2
          rw [hg] at ht
          omega
        obtain ⟨c,hc⟩:=ih (S.size p.2.val) hk p.2.val rfl
        have hb:∀j,j < i → c.2.val j=[]:=by
          intro j hj
          have hzj:=S.before_first a hp j hj
          have hm:=S.units_step i p.1 p.2 j
          rw [hg,ite_eq_right (Ne.symm (ne_of_lt hj))] at hm
          have hu:S.units p.2.val j=0:=by omega
          apply List.length_eq_zero_iff.mp
          exact (hc.units j).symm.trans hu
        have hnew:S.Relation c.1.val (FiniteStripLists.prepend i p.1 c.2.val) a:=by
          have hh:=Relation.cons i p.1 c.2.val p.2 hc hb
          rw [hg] at hh
          exact hh
        exact ⟨⟨c.1,⟨_,hnew.mask⟩⟩,hnew⟩
  exact aux (S.size a) a rfl

end EllipsoidFitting.Graph.FiniteStripSystem

end

/-! ## `codec_equiv` -/

section

/-! # The full finite-strip family equivalence

Local inverses and their computed unit arrays imply both global inverses.
The independently chosen terminal and all enabled orientation lists are
therefore in genuine bijection with actual states. No family-level
reconstruction or kernel identity is an input.
-/

open scoped BigOperators Classical
universe u v
namespace EllipsoidFitting.Graph.FiniteStripSystem
variable {α : Type u} {β : Type v} {N : ℕ} (S : FiniteStripSystem α β N)

 theorem first_congr {a b : α} (he:a=b) (ha:0< S.size a) (hb:0< S.size b) :
    S.first a ha=S.first b hb:=by
  subst b
  rfl

 theorem list_first_congr {L K : Fin N → List β} (he:L=K)
    (hL:0< FiniteStripLists.total L) (hK:0< FiniteStripLists.total K) :
    FiniteStripLists.first L hL=FiniteStripLists.first K hK:=by
  subst K
  rfl

 theorem step_val_injective (i : Fin N) {b c : β}
    {a a' : {a : α // S.allowed a i}}
    (h : ((S.step i) (b,a)).val=((S.step i) (c,a')).val) : b=c ∧ a.val=a'.val:=by
  have hp:(b,a)=(c,a'):=(S.step i).injective (Subtype.ext h)
  exact ⟨congrArg Prod.fst hp,congrArg (fun x=>x.2.val) hp⟩

variable {S}

 theorem Relation.code_unique {t a : α} {L : Fin N → List β} (h : S.Relation t L a) :
    ∀t' L' a',S.Relation t' L' a'  →  a=a'  →  t=t' ∧ L=L':=by
  induction h with
  | nil hz=>
    intro t' L' a' h' he
    cases h' with
    | nil hz'=>exact ⟨he,rfl⟩
    | cons j c K y h' hb'=>
      have hp:=((S.step j) (c,y)).property
      have hzero:S.units ((S.step j) (c,y)).val j=0:=by rw [←he];exact hz j
      omega
  | cons i b L x h hb ih=>
    intro t' L' a' h' he
    cases h' with
    | nil hz'=>
      have hp:=((S.step i) (b,x)).property
      have hzero:S.units ((S.step i) (b,x)).val i=0:=by rw [he];exact hz' i
      omega
    | cons j c K y h' hb'=>
      have hfi:=Relation.first_cons (S:=S) i b L x h hb
      have hfj:=Relation.first_cons (S:=S) j c K y h' hb'
      have hij:i=j:=hfi.symm.trans ((S.first_congr he _ _).trans hfj)
      subst j
      obtain ⟨hbc,hxy⟩:=S.step_val_injective i he
      obtain ⟨htt,hLK⟩:=ih _ _ _ h' hxy
      refine ⟨htt,?_⟩
      rw [hbc,hLK]

 theorem Relation.output_unique {t a : α} {L : Fin N → List β} (h : S.Relation t L a) :
    ∀t' L' a',S.Relation t' L' a'  →  t=t'  →  L=L'  →  a=a':=by
  induction h with
  | nil hz=>
    intro t' L' a' h' htt hLL
    cases h' with
    | nil hz'=>exact htt
    | cons j c K y h' hb'=>
      have hj:=congrFun hLL j
      simp only [FiniteStripLists.prepend_apply,ite_true] at hj
      simp at hj
  | cons i b L x h hb ih=>
    intro t' L' a' h' htt hLL
    cases h' with
    | nil hz'=>
      have hi:=congrFun hLL i
      simp only [FiniteStripLists.prepend_apply,ite_true] at hi
      simp at hi
    | cons j c K y h' hb'=>
      have hfi:=FiniteStripLists.first_prepend i b L hb
      have hfj:=FiniteStripLists.first_prepend j c K hb'
      have hij:i=j:=hfi.symm.trans ((list_first_congr hLL _ _).trans hfj)
      subst j
      obtain ⟨hbc,hLK⟩:=FiniteStripLists.prepend_injective i hLL
      have hxy:=ih _ _ _ h' htt hLK
      have hpair:(b,x)=(c,y):=Prod.ext hbc (Subtype.ext hxy)
      exact congrArg (fun p=>((S.step i) p).val) hpair

variable (S)

noncomputable def decode (c : S.Code) : α :=
  Classical.choose (S.exists_decode c.1 c.2.val c.2.property)

 theorem decode_relation (c : S.Code) : S.Relation c.1.val c.2.val (S.decode c):=
  Classical.choose_spec (S.exists_decode c.1 c.2.val c.2.property)

 theorem decode_injective : Function.Injective S.decode:=by
  intro c d he
  obtain ⟨ht,hL⟩:=(S.decode_relation c).code_unique _ _ _ (S.decode_relation d) he
  cases c with
  | mk t L=>
    cases d with
    | mk s K=>
      have hts:t=s:=Subtype.ext ht
      subst s
      exact congrArg (Sigma.mk t) (Subtype.ext hL)

 theorem decode_surjective : Function.Surjective S.decode:=by
  intro a
  obtain ⟨c,hc⟩:=S.exists_encode a
  exact ⟨c,(S.decode_relation c).output_unique _ _ _ hc rfl rfl⟩

noncomputable def codeEquiv : S.Code ≃ α :=
  Equiv.ofBijective S.decode ⟨S.decode_injective,S.decode_surjective⟩

noncomputable def encodeEquiv : α ≃ S.Code := S.codeEquiv.symm

 theorem codeEquiv_relation (c : S.Code) : S.Relation c.1.val c.2.val (S.codeEquiv c):=
  S.decode_relation c

 theorem encodeEquiv_relation (a : α) :
    S.Relation (S.encodeEquiv a).1.val (S.encodeEquiv a).2.val a:=by
  have h:=S.codeEquiv_relation (S.encodeEquiv a)
  have he:S.codeEquiv (S.encodeEquiv a)=a:=S.codeEquiv.apply_symm_apply a
  rw [he] at h
  exact h

 theorem encodeEquiv_units (a : α) (i : Fin N) :
    S.units a i=(((S.encodeEquiv a).2.val) i).length:=
  (S.encodeEquiv_relation a).units i

 theorem encodeEquiv_allowed (a : α) (i : Fin N) :
    S.allowed a i ↔ S.allowed (S.encodeEquiv a).1.val i:=
  (S.encodeEquiv_relation a).allowed i

end EllipsoidFitting.Graph.FiniteStripSystem

end

/-! ## `codec_metadata` -/

section

/-! # Exact metadata of the derived independent finite-strip family

An actual local invariant, additive degree law, or multiplicative finite
weight law extends along the proved whole-family equivalence. These are
transport theorems for the canonical relation, not assumptions about a
signed raw kernel or about an independent global decoder.
-/

open scoped BigOperators Classical
universe u v w
namespace EllipsoidFitting.Graph.FiniteStripSystem
variable {α : Type u} {β : Type v} {N : ℕ} (S : FiniteStripSystem α β N)

variable {S}

 theorem Relation.invariant {t a : α} {L : Fin N → List β} (h : S.Relation t L a)
    {ζ : Type w} (f : α → ζ)
    (hf : ∀i b (x : {a : α // S.allowed a i}),f ((S.step i) (b,x)).val=f x.val) :
    f a=f t:=by
  induction h with
  | nil=>rfl
  | cons i b L x h hb ih=>exact (hf i b x).trans ih

 theorem sum_weighted_prepend (k : Fin N → ℕ) (i : Fin N) (b : β) (L : Fin N → List β) :
    (∑j,k j*(FiniteStripLists.prepend i b L j).length)=(∑j,k j*(L j).length)+k i:=by
  simp only [FiniteStripLists.prepend_length,Nat.mul_add,Finset.sum_add_distrib]
  simp

 theorem Relation.degree {t a : α} {L : Fin N → List β} (h : S.Relation t L a)
    (degree : α → ℕ) (k : α → Fin N → ℕ)
    (hd : ∀i b (x : {a : α // S.allowed a i}),
      degree ((S.step i) (b,x)).val=degree x.val+k x.val i)
    (hk : ∀i b (x : {a : α // S.allowed a i}) j,
      k ((S.step i) (b,x)).val j=k x.val j) :
    degree a=degree t+∑j,k t j*(L j).length:=by
  induction h with
  | nil=>simp
  | cons i b L x h hb ih=>
    have hki:k x.val i=k t i:=h.invariant (fun a=>k a i) (fun j c y=>hk j c y i)
    rw [hd,ih,hki,sum_weighted_prepend]
    omega

 theorem prod_weighted_prepend {R : Type w} [CommMonoid R] (k : Fin N → R)
    (i : Fin N) (b : β) (L : Fin N → List β) :
    (∏j,k j^(FiniteStripLists.prepend i b L j).length)=k i*(∏j,k j^(L j).length):=by
  simp only [FiniteStripLists.prepend_length,pow_add,Finset.prod_mul_distrib]
  simp [mul_comm]

 theorem Relation.weight {t a : α} {L : Fin N → List β} (h : S.Relation t L a)
    {R : Type w} [CommMonoid R] (weight : α → R) (k : α → Fin N → R)
    (hw : ∀i b (x : {a : α // S.allowed a i}),
      weight ((S.step i) (b,x)).val=weight x.val*k x.val i)
    (hk : ∀i b (x : {a : α // S.allowed a i}) j,
      k ((S.step i) (b,x)).val j=k x.val j) :
    weight a=weight t*(∏j,k t j^(L j).length):=by
  induction h with
  | nil=>simp
  | cons i b L x h hb ih=>
    have hki:k x.val i=k t i:=h.invariant (fun a=>k a i) (fun j c y=>hk j c y i)
    rw [hw,ih,hki,prod_weighted_prepend]
    ac_rfl

variable (S)

 theorem encodeEquiv_invariant {ζ : Type w} (f : α → ζ)
    (hf : ∀i b (x : {a : α // S.allowed a i}),f ((S.step i) (b,x)).val=f x.val) (a : α) :
    f a=f (S.encodeEquiv a).1.val:=
  (S.encodeEquiv_relation a).invariant f hf

end EllipsoidFitting.Graph.FiniteStripSystem

end

/-! ## `local_domains` -/

section

/-! # Refinement and disjoint cases for genuine local equivalences

These are type-level constructions from actual local equivalences. A
preserved domain predicate may be retained, and complementary literal
statuses may be combined without adding a status symbol to the record.
-/

open scoped Classical
universe u v
namespace EllipsoidFitting.Graph
namespace FiniteStripLocal
variable {α : Type u} {β : Type v}

noncomputable def productRefinement (P R : α → Prop) :
    (β × {a : α // P a ∧ R a}) ≃
      {x : β × {a : α // P a} // R x.2.val} where
  toFun x := ⟨(x.1, ⟨x.2.val,x.2.property.1⟩),x.2.property.2⟩
  invFun x := (x.val.1, ⟨x.val.2.val,x.val.2.property,x.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def refinement (P Q R : α → Prop)
    (E : (β × {a : α // P a}) ≃ {a : α // Q a})
    (hR : ∀ x, R (E x).val ↔ R x.2.val) :
    (β × {a : α // P a ∧ R a}) ≃ {a : α // Q a ∧ R a} :=
  (productRefinement P R).trans
    ((Equiv.subtypeEquiv E (fun x => (hR x).symm)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter Q R))

 theorem refinement_val (P Q R : α → Prop)
    (E : (β × {a : α // P a}) ≃ {a : α // Q a})
    (hR : ∀ x, R (E x).val ↔ R x.2.val)
    (x : β × {a : α // P a ∧ R a}) :
    (refinement P Q R E hR x).val =
      (E (x.1,⟨x.2.val,x.2.property.1⟩)).val := rfl

noncomputable def sourceCases (A C : α → Prop) :
    (β × {a : α // A a}) ≃
      (β × {a : α // A a ∧ C a}) ⊕ (β × {a : α // A a ∧ ¬ C a}) :=
  (Equiv.sumCompl (fun x : β × {a : α // A a} => C x.2.val)).symm.trans
    (Equiv.sumCongr (productRefinement A C).symm
      (productRefinement A (fun a => ¬ C a)).symm)

noncomputable def targetCases (U C : α → Prop) :
    {a : α // U a} ≃ {a : α // U a ∧ C a} ⊕ {a : α // U a ∧ ¬ C a} :=
  (Equiv.sumCompl (fun x : {a : α // U a} => C x.val)).symm.trans
    (Equiv.sumCongr (Equiv.subtypeSubtypeEquivSubtypeInter U C)
      (Equiv.subtypeSubtypeEquivSubtypeInter U (fun a => ¬ C a)))

noncomputable def casesEquiv (A U C : α → Prop)
    (E : (β × {a : α // A a ∧ C a}) ≃ {a : α // U a ∧ C a})
    (F : (β × {a : α // A a ∧ ¬ C a}) ≃ {a : α // U a ∧ ¬ C a}) :
    (β × {a : α // A a}) ≃ {a : α // U a} :=
  (sourceCases A C).trans ((Equiv.sumCongr E F).trans (targetCases U C).symm)

 theorem casesEquiv_val_pos (A U C : α → Prop)
    (E : (β × {a : α // A a ∧ C a}) ≃ {a : α // U a ∧ C a})
    (F : (β × {a : α // A a ∧ ¬ C a}) ≃ {a : α // U a ∧ ¬ C a})
    (x : β × {a : α // A a}) (hx : C x.2.val) :
    (casesEquiv A U C E F x).val =
      (E (x.1,⟨x.2.val,x.2.property,hx⟩)).val := by
  simp [casesEquiv,sourceCases,targetCases,productRefinement,hx,Equiv.symm_trans]


 theorem casesEquiv_val_neg (A U C : α → Prop)
    (E : (β × {a : α // A a ∧ C a}) ≃ {a : α // U a ∧ C a})
    (F : (β × {a : α // A a ∧ ¬ C a}) ≃ {a : α // U a ∧ ¬ C a})
    (x : β × {a : α // A a}) (hx : ¬ C x.2.val) :
    (casesEquiv A U C E F x).val =
      (F (x.1,⟨x.2.val,x.2.property,hx⟩)).val := by
  simp [casesEquiv,sourceCases,targetCases,productRefinement,hx,Equiv.symm_trans]


end FiniteStripLocal
end EllipsoidFitting.Graph

end

/-! ## `local_refinement_congr` -/

section

/-! # Predicate presentation of a refined local equivalence

The value law is proved with abstract predicates before instantiating
large proof-bearing original graph records.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.FiniteStripLocal
universe u v
variable {α : Type u} {β : Type v}

noncomputable def refinementCongr (P Q R A B : α → Prop)
    (E : (β × {a : α // P a}) ≃ {a : α // Q a})
    (hR : ∀ x, R (E x).val ↔ R x.2.val)
    (hA : ∀ a, A a ↔ P a ∧ R a)
    (hB : ∀ a, Q a ∧ R a ↔ B a) :
    (β × {a : α // A a}) ≃ {a : α // B a} :=
  (Equiv.prodCongr (Equiv.refl β) (Equiv.subtypeEquivRight hA)).trans
    ((refinement P Q R E hR).trans (Equiv.subtypeEquivRight hB))

 theorem refinementCongr_val (P Q R A B : α → Prop)
    (E : (β × {a : α // P a}) ≃ {a : α // Q a})
    (hR : ∀ x, R (E x).val ↔ R x.2.val)
    (hA : ∀ a, A a ↔ P a ∧ R a)
    (hB : ∀ a, Q a ∧ R a ↔ B a)
    (x : β × {a : α // A a}) :
    (refinementCongr P Q R A B E hR hA hB x).val =
      (E (x.1,⟨x.2.val,((hA x.2.val).mp x.2.property).1⟩)).val := rfl

end EllipsoidFitting.Graph.FiniteStripLocal

end
