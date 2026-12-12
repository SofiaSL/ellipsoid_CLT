import graph.offdiag.gram.labeled.segment_representatives
import graph.finite.quotient.boundary_merge
import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic

/-!
# Single class merge

This module collects the following parts, each in its own section:

- `segment_schedule`: A computed schedule in the unchanged full tag-label set
- `single_class_merge`: One genuine class identification and its complete numerical-label fiber. The class map removes exactly one of two distinct current classes. Every signed weight is pulled back literally, before taking 
-/

/-! ## `segment_schedule` -/

section

/-! # A computed schedule in the unchanged full tag-label set

The idempotent projection sends every label to the least label of its
actual segment. Its fixed labels are in genuine bijection with segments.
Processing the fixed ambient Fin N order requires no independent sorting
address, and all nonrepresentative streams can be empty.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {T U C D : Type*} {N : ℕ}

noncomputable def finiteLabelSegmentRepresentative (e : Fin N≃T) (s : T→ C)
    (hs : Function.Surjective s) (i : Fin N) : Fin N:=
  finiteLabelSegmentFirst e s hs (s (e i))

theorem finiteLabelSegmentRepresentative_le (e : Fin N≃T) (s : T→ C)
    (hs : Function.Surjective s) (i : Fin N) :
    finiteLabelSegmentRepresentative e s hs i ≤ i:=
  finiteLabelSegmentFirst_le e s hs i rfl

theorem finiteLabelSegmentRepresentative_segment (e : Fin N≃T) (s : T→ C)
    (hs : Function.Surjective s) (i : Fin N) :
    s (e (finiteLabelSegmentRepresentative e s hs i))=s (e i):=
  finiteLabelSegmentFirst_segment e s hs (s (e i))

theorem finiteLabelSegmentRepresentative_idempotent (e : Fin N≃T) (s : T→ C)
    (hs : Function.Surjective s) :
    ∀ i,finiteLabelSegmentRepresentative e s hs (finiteLabelSegmentRepresentative e s hs i)=
      finiteLabelSegmentRepresentative e s hs i := by
  intro i
  unfold finiteLabelSegmentRepresentative
  rw [finiteLabelSegmentFirst_segment e s hs]

noncomputable def finiteLabelSegmentRepresentativeEquiv (e : Fin N≃T) (s : T→ C)
    (hs : Function.Surjective s) :
    {i : Fin N // finiteLabelSegmentRepresentative e s hs i=i} ≃ C where
  toFun i:=s (e i.val)
  invFun c:=⟨finiteLabelSegmentFirst e s hs c,by
    unfold finiteLabelSegmentRepresentative
    rw [finiteLabelSegmentFirst_segment e s hs c]⟩
  left_inv i:=Subtype.ext i.property
  right_inv c:=finiteLabelSegmentFirst_segment e s hs c

theorem finiteLabelSegmentRepresentative_card (e : Fin N≃T) (s : T→ C)
    (hs : Function.Surjective s) :
    Nat.card {i : Fin N // finiteLabelSegmentRepresentative e s hs i=i}=Nat.card C:=
  Nat.card_congr (finiteLabelSegmentRepresentativeEquiv e s hs)

theorem finiteLabelSegmentRepresentative_transport (e : Fin N≃T)
    (et : T≃U) (ec : C≃D) (s : T→ C) (t : U→ D)
    (hs : Function.Surjective s) (hnat : ∀ a,t (et a)=ec (s a)) (i : Fin N) :
    finiteLabelSegmentRepresentative (e.trans et) t
      (fun d=>by obtain ⟨a,ha⟩:=hs (ec.symm d);exact ⟨et a,by rw [hnat,ha,ec.apply_symm_apply]⟩) i=
      finiteLabelSegmentRepresentative e s hs i := by
  unfold finiteLabelSegmentRepresentative
  change finiteLabelSegmentFirst (e.trans et) t _ (t (et (e i)))=_
  rw [hnat]
  exact finiteLabelSegmentFirst_transport e et ec s t hs hnat (s (e i))

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `single_class_merge` -/

section

/-! One genuine class identification and its complete numerical-label fiber.
The class map removes exactly one of two distinct current classes. Every
signed weight is pulled back literally, before taking an absolute value. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
universe u v w
variable {A : Type u} {V : Type v} {C : Type w}

noncomputable def mergeMap (a b : V) (hab : a≠b) (v : V) : {v : V //v≠b} := by
  classical
  exact if h : v=b then ⟨a,hab⟩ else ⟨v,h⟩

 theorem mergeMap_keep (a b : V) (hab : a≠b) (v : {v : V //v≠b}) :
    mergeMap a b hab v.val=v := by
  classical
  simp only [mergeMap,dite_eq_right v.property]

 theorem mergeMap_left (a b : V) (hab : a≠b) : mergeMap a b hab a=⟨a,hab⟩ := by
  classical
  simp only [mergeMap,dite_eq_right hab]

 theorem mergeMap_right (a b : V) (hab : a≠b) : mergeMap a b hab b=⟨a,hab⟩ := by
  classical
  simp [mergeMap]

noncomputable def kernelQuotientEquiv (f : A→ V) (hf : Function.Surjective f) :
    Quotient (Setoid.ker f)≃V :=
  Equiv.ofBijective (Quotient.lift f (fun _ _ h=>h)) (by
    constructor
    · intro q q' h
      induction q using Quotient.inductionOn with
      | h a=>
        induction q' using Quotient.inductionOn with
        | h b=>exact Quotient.sound h
    · intro v
      obtain ⟨a,rfl⟩:=hf v
      exact ⟨Quotient.mk _ a,rfl⟩)

noncomputable def mergeLabelsEquiv (a b : V) (hab : a≠b) :
    ({v : V //v≠b}→ C)≃{f : V→ C //f a=f b} where
  toFun f:=⟨fun v=>f (mergeMap a b hab v),by
    change f (mergeMap a b hab a)=f (mergeMap a b hab b)
    rw [mergeMap_left,mergeMap_right]⟩
  invFun f v:=f.val v.val
  left_inv f:=by
    funext v
    exact congrArg f (mergeMap_keep a b hab v)
  right_inv f:=by
    classical
    apply Subtype.ext
    funext v
    by_cases h : v=b
    · subst v
      simpa only [mergeMap_right] using f.property
    · simp only [mergeMap,dite_eq_right h]

noncomputable def contract (r : Setoid A) (x y : A) (hxy : ¬r.r x y) : Setoid A :=
  Setoid.ker (fun a=>mergeMap (Quotient.mk r x) (Quotient.mk r y)
    (fun h=>hxy (Quotient.exact h)) (Quotient.mk r a))

 theorem le_contract (r : Setoid A) (x y : A) (hxy : ¬r.r x y) : r≤ contract r x y hxy := by
  intro a b hab
  change mergeMap _ _ _ (Quotient.mk r a)=mergeMap _ _ _ (Quotient.mk r b)
  rw [Quotient.sound hab]

 theorem contract_pair (r : Setoid A) (x y : A) (hxy : ¬r.r x y) :
    (contract r x y hxy).r x y := by
  change mergeMap _ _ _ (Quotient.mk r x)=mergeMap _ _ _ (Quotient.mk r y)
  rw [mergeMap_left,mergeMap_right]

noncomputable def contractMap (r : Setoid A) (x y : A) (hxy : ¬r.r x y) :
    Quotient r→ Quotient (contract r x y hxy) :=
  Quotient.map id (le_contract r x y hxy)

noncomputable def contractQuotientEquiv (r : Setoid A) (x y : A) (hxy : ¬r.r x y) :
    Quotient (contract r x y hxy)≃{q : Quotient r //q≠Quotient.mk r y} :=
  kernelQuotientEquiv _ (by
    intro q
    refine ⟨q.val.out,?_⟩
    change mergeMap (Quotient.mk r x) (Quotient.mk r y) _ (Quotient.mk r q.val.out)=q
    rw [Quotient.out_eq]
    exact mergeMap_keep _ _ _ q)

 theorem contractQuotientEquiv_mk (r : Setoid A) (x y : A) (hxy : ¬r.r x y) (a : A) :
    contractQuotientEquiv r x y hxy (Quotient.mk _ a)=
      mergeMap (Quotient.mk r x) (Quotient.mk r y)
        (fun h=>hxy (Quotient.exact h)) (Quotient.mk r a) := rfl

 theorem contractMap_chart (r : Setoid A) (x y : A) (hxy : ¬r.r x y) (q : Quotient r) :
    contractQuotientEquiv r x y hxy (contractMap r x y hxy q)=
      mergeMap (Quotient.mk r x) (Quotient.mk r y)
        (fun h=>hxy (Quotient.exact h)) q := by
  induction q using Quotient.inductionOn with | h a=>rfl

 theorem contract_card [Finite A] (r : Setoid A) (x y : A) (hxy : ¬r.r x y) :
    Nat.card (Quotient (contract r x y hxy))+1=Nat.card (Quotient r) := by
  rw [Nat.card_congr (contractQuotientEquiv r x y hxy)]
  have h:=Nat.card_congr (Equiv.subtypeNeSumPUnit.{u} (Quotient.mk r y))
  simpa only [Nat.card_sum,Nat.card_unique] using h

noncomputable def contractLabelsEquiv (r : Setoid A) (x y : A) (hxy : ¬r.r x y) :
    (Quotient (contract r x y hxy)→ C)≃
      {f : Quotient r→ C //f (Quotient.mk r x)=f (Quotient.mk r y)} :=
  (Equiv.arrowCongr (contractQuotientEquiv r x y hxy) (Equiv.refl C)).trans
    (mergeLabelsEquiv _ _ (fun h=>hxy (Quotient.exact h)))

 theorem contractLabelsEquiv_apply (r : Setoid A) (x y : A) (hxy : ¬r.r x y)
    (f : Quotient (contract r x y hxy)→ C) :
    (contractLabelsEquiv r x y hxy f).val=f∘contractMap r x y hxy := by
  funext q
  change f ((contractQuotientEquiv r x y hxy).symm
    (mergeMap (Quotient.mk r x) (Quotient.mk r y) _ q))=f (contractMap r x y hxy q)
  apply congrArg f
  apply (contractQuotientEquiv r x y hxy).injective
  rw [Equiv.apply_symm_apply,contractMap_chart]

section Sums
variable [Finite A] [Fintype C]
noncomputable local instance quotientFintype (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

 theorem equal_label_sum (r : Setoid A) (x y : A) (hxy : ¬r.r x y)
    (F : (Quotient r→ C)→ℝ) :
    (∑f : Quotient r→ C,if f (Quotient.mk r x)=f (Quotient.mk r y) then F f else 0)=
      ∑g : Quotient (contract r x y hxy)→ C,F (g∘contractMap r x y hxy) := by
  classical
  calc
    _=∑f : {f : Quotient r→ C //f (Quotient.mk r x)=f (Quotient.mk r y)},F f.val := by
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype _ (fun f=>by simp) F
    _=_ := by
      symm
      apply Fintype.sum_equiv (contractLabelsEquiv r x y hxy)
      intro g
      rw [contractLabelsEquiv_apply]

 theorem unequal_label_sum (r : Setoid A) (x y : A) (hxy : ¬r.r x y)
    (F : (Quotient r→ C)→ℝ) :
    (∑f : Quotient r→ C,if f (Quotient.mk r x)≠f (Quotient.mk r y) then F f else 0)=
      (∑f : Quotient r→ C,F f)-
      ∑g : Quotient (contract r x y hxy)→ C,F (g∘contractMap r x y hxy) := by
  classical
  rw [←equal_label_sum r x y hxy F,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : f (Quotient.mk r x)=f (Quotient.mk r y) <;> simp [h]
end Sums
end EllipsoidFitting.Graph.FiniteCollision

end
