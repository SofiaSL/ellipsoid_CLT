import graph.vertical.initial.circle.budget_ledger
import Mathlib.Data.Setoid.Basic

/-!
# Boundary merge

This module collects the following parts, each in its own section:

- `continuation_ledger`: Exact continuation and singleton counts for any finite quotient
- `continuation_embedding`: Continuation cost cannot decrease when actual physical representatives are embedded into a larger generated diagram and their class equivalence is reflected. Every old class embeds into its actual new
- `anchored_ledger`: The exact continuation ledger of the actual classes meeting a fixed root set. Added rows and anchored classes are both computed.
- `anchored_class_count`: The root-induced quotient counts exactly the original classes that meet the actual root set. No independent terminal relation is supplied.
- `boundary_merge`: Exact cost of merging classes only through a marked boundary
-/

/-! ## `continuation_ledger` -/

section

/-! # Exact continuation and singleton counts for any finite quotient

A nonempty physical class pays its cardinality minus two continuation cells.
Singleton classes are retained explicitly in the exact Euler ledger.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph

noncomputable local instance quotientContinuationFintype {A : Type*} [Finite A] (r : Setoid A) :
    Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def quotientPhysicalSupport {A : Type*} [Fintype A] (r : Setoid A)
    (q : Quotient r) : Finset A:=Finset.univ.filter (fun a=>Quotient.mk r a=q)

noncomputable def quotientContinuationCost {A : Type*} [Fintype A] (r : Setoid A) : ℕ:=
  ∑q : Quotient r,((quotientPhysicalSupport r q).card-2)

noncomputable def quotientSingletonClasses {A : Type*} [Fintype A] (r : Setoid A) :
    Finset (Quotient r):=Finset.univ.filter (fun q=>(quotientPhysicalSupport r q).card=1)

 theorem quotientPhysicalSupport_nonempty {A : Type*} [Fintype A] (r : Setoid A)
    (q : Quotient r) : (quotientPhysicalSupport r q).Nonempty:=by
  obtain ⟨a,ha⟩:=Quotient.exists_rep q
  exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩

 theorem quotientPhysicalSupport_sum_card {A : Type*} [Fintype A] (r : Setoid A) :
    (∑q : Quotient r,(quotientPhysicalSupport r q).card)=Fintype.card A:=by
  have h:=Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset A) (Finset.univ : Finset (Quotient r)) (Quotient.mk r)
  simpa only [quotientPhysicalSupport,Finset.mem_univ,Finset.filter_true,Finset.card_univ] using h

 theorem quotientContinuationCost_identity {A : Type*} [Fintype A] (r : Setoid A) :
    quotientContinuationCost r+2*Nat.card (Quotient r)=
      Fintype.card A+(quotientSingletonClasses r).card:=by
  have hpoint (q : Quotient r) :
      ((quotientPhysicalSupport r q).card-2)+2=(quotientPhysicalSupport r q).card+
        (if (quotientPhysicalSupport r q).card=1 then 1 else 0):=by
    have hn:=Finset.card_pos.mpr (quotientPhysicalSupport_nonempty r q)
    by_cases h1:(quotientPhysicalSupport r q).card=1
    · simp only [h1,ite_true]
    · simp only [ite_eq_right h1]
      omega
  have hs:=Finset.sum_congr rfl
    (fun q (_ : q∈(Finset.univ : Finset (Quotient r)))=>hpoint q)
  have hsingle : (∑q : Quotient r,
      if (quotientPhysicalSupport r q).card=1 then (1 : ℕ) else 0)=
        (quotientSingletonClasses r).card:=by
    simpa only [quotientSingletonClasses,Nat.cast_id] using
      Finset.sum_boole (R := ℕ) (fun q : Quotient r=>(quotientPhysicalSupport r q).card=1) Finset.univ
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  rw [quotientPhysicalSupport_sum_card,hsingle] at hs
  simpa only [quotientContinuationCost,Nat.card_eq_fintype_card,Nat.mul_comm,Nat.cast_id] using hs

 theorem quotientPhysicalSupport_card_one_iff {A : Type*} [Fintype A] (r : Setoid A)
    (a : A) :
    (quotientPhysicalSupport r (Quotient.mk r a)).card=1 ↔
      ∀b,r.r b a→ b=a:=by
  classical
  have ha : a∈quotientPhysicalSupport r (Quotient.mk r a):=by simp [quotientPhysicalSupport]
  constructor
  · intro h b hb
    have hset:=Finset.card_eq_one.mp h
    obtain ⟨c,hc⟩:=hset
    have hc1 : a=c:=by simpa only [hc,Finset.mem_singleton] using ha
    have hc2 : b=c:=by
      have hm : b∈quotientPhysicalSupport r (Quotient.mk r a):=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound hb⟩
      simpa only [hc,Finset.mem_singleton] using hm
    exact hc2.trans hc1.symm
  · intro h
    apply Finset.card_eq_one.mpr
    refine ⟨a,?_⟩
    ext b
    simp only [quotientPhysicalSupport,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro hb
      exact h b (Quotient.exact hb)
    · intro hb
      subst b
      rfl

end EllipsoidFitting.Graph

end

/-! ## `continuation_embedding` -/

section

/-! Continuation cost cannot decrease when actual physical representatives
are embedded into a larger generated diagram and their class equivalence
is reflected. Every old class embeds into its actual new class; extra
physical classes contribute nonnegative cost. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph
noncomputable local instance quotientCostEmbeddingFintype {A : Type*} [Finite A] (r : Setoid A) :
  Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def embeddedQuotientMap {A B : Type*} (r : Setoid A) (s : Setoid B)
    (f : A↪B) (hiff : ∀a b,r.r a b↔s.r (f a) (f b)) : Quotient r→ Quotient s:=
  Quotient.lift (fun a=>Quotient.mk s (f a)) (fun a b h=>Quotient.sound ((hiff a b).mp h))

theorem embeddedQuotientMap_injective {A B : Type*} (r : Setoid A) (s : Setoid B)
    (f : A↪B) (hiff : ∀a b,r.r a b↔s.r (f a) (f b)) :
    Function.Injective (embeddedQuotientMap r s f hiff) :=by
  intro x y
  induction x using Quotient.inductionOn with
  | h x=>
    induction y using Quotient.inductionOn with
    | h y=>intro h;exact Quotient.sound ((hiff x y).mpr (Quotient.exact h))

theorem quotientPhysicalSupport_card_le_embedding {A B : Type*} [Fintype A] [Fintype B]
    (r : Setoid A) (s : Setoid B) (f : A↪B)
    (hiff : ∀a b,r.r a b↔s.r (f a) (f b)) (q : Quotient r) :
    (quotientPhysicalSupport r q).card≤
      (quotientPhysicalSupport s (embeddedQuotientMap r s f hiff q)).card :=by
  have hsub : (quotientPhysicalSupport r q).image f⊆
      quotientPhysicalSupport s (embeddedQuotientMap r s f hiff q):=by
    intro b hb
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
    have he : Quotient.mk r a=q:=(Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg (embeddedQuotientMap r s f hiff) he⟩
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ f.injective] at hc
  exact hc

theorem quotientContinuationCost_le_embedding {A B : Type*} [Fintype A] [Fintype B]
    (r : Setoid A) (s : Setoid B) (f : A↪B)
    (hiff : ∀a b,r.r a b↔s.r (f a) (f b)) :
    quotientContinuationCost r≤ quotientContinuationCost s :=by
  let F:=embeddedQuotientMap r s f hiff
  have hi : Function.Injective F:=embeddedQuotientMap_injective r s f hiff
  unfold quotientContinuationCost
  calc
    _≤∑q : Quotient r,((quotientPhysicalSupport s (F q)).card-2):=by
      apply Finset.sum_le_sum
      intro q hq
      exact Nat.sub_le_sub_right (quotientPhysicalSupport_card_le_embedding r s f hiff q) 2
    _=∑q∈Finset.univ.image F,((quotientPhysicalSupport s q).card-2):=by
      rw [Finset.sum_image]
      exact fun a ha b hb h=>hi h
    _≤∑q : Quotient s,((quotientPhysicalSupport s q).card-2):=by
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
end EllipsoidFitting.Graph

end

/-! ## `anchored_ledger` -/

section

/-! The exact continuation ledger of the actual classes meeting a
fixed root set. Added rows and anchored classes are both computed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.QuotientAnchorLedger
variable {R : Type*} [Fintype R]
noncomputable local instance anchoredQuotientFintype (s : Setoid R) : Fintype (Quotient s):=Fintype.ofFinite _

noncomputable def anchorClasses (s : Setoid R) (B : Finset R) : Finset (Quotient s):=B.image (Quotient.mk s)
noncomputable def anchoredSupport (s : Setoid R) (B : Finset R) : Finset R:=
  Finset.univ.filter (fun r=>Quotient.mk s r ∈ anchorClasses s B)
noncomputable def addedRows (s : Setoid R) (B : Finset R) : ℕ:=(anchoredSupport s B).card-B.card
noncomputable def anchoredContinuationCost (s : Setoid R) (B : Finset R) : ℕ:=
  ∑C ∈ anchorClasses s B,((quotientPhysicalSupport s C).card-2)
noncomputable def unanchoredContinuationCost (s : Setoid R) (B : Finset R) : ℕ:=
  ∑C ∈ (Finset.univ \ anchorClasses s B),((quotientPhysicalSupport s C).card-2)

 theorem roots_subset_anchoredSupport (s : Setoid R) (B : Finset R) : B ⊆ anchoredSupport s B:=by
  intro r hr
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨r,hr,rfl⟩⟩

 theorem mem_anchoredSupport_iff (s : Setoid R) (B : Finset R) (r : R) :
    r ∈ anchoredSupport s B ↔ ∃b ∈ B,s.r r b:=by
  simp only [anchoredSupport,Finset.mem_filter,Finset.mem_univ,true_and,anchorClasses,Finset.mem_image]
  constructor
  · rintro ⟨b,hb,he⟩
    exact ⟨b,hb,Quotient.exact he.symm⟩
  · rintro ⟨b,hb,hrb⟩
    exact ⟨b,hb,(Quotient.sound hrb).symm⟩

 theorem anchoredSupport_sum_card (s : Setoid R) (B : Finset R) :
    (∑C ∈ anchorClasses s B,(quotientPhysicalSupport s C).card)=(anchoredSupport s B).card:=by
  have h:=Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset R)
    (anchorClasses s B) (Quotient.mk s)
  simpa only [quotientPhysicalSupport,anchoredSupport] using h

 theorem anchoredSupport_card_eq_root_add_added (s : Setoid R) (B : Finset R) :
    (anchoredSupport s B).card=B.card+addedRows s B:=by
  have h:=Finset.card_le_card (roots_subset_anchoredSupport s B)
  unfold addedRows
  omega

 theorem anchoredContinuationCost_identity (s : Setoid R) (B : Finset R)
    (hmin : ∀C ∈ anchorClasses s B,2 ≤ (quotientPhysicalSupport s C).card) :
    anchoredContinuationCost s B+2*(anchorClasses s B).card=B.card+addedRows s B:=by
  have hp (C : Quotient s) (hC : C ∈ anchorClasses s B) :
      ((quotientPhysicalSupport s C).card-2)+2=(quotientPhysicalSupport s C).card:=by
    have h:=hmin C hC
    omega
  have h:=Finset.sum_congr rfl hp
  rw [Finset.sum_add_distrib] at h
  have hconst : (∑_C ∈ anchorClasses s B,(2 : ℕ))=2*(anchorClasses s B).card:=by
    simp [Nat.mul_comm]
  rw [hconst,anchoredSupport_sum_card,anchoredSupport_card_eq_root_add_added] at h
  exact h

 theorem continuationCost_split (s : Setoid R) (B : Finset R) :
    anchoredContinuationCost s B+unanchoredContinuationCost s B=quotientContinuationCost s:=by
  unfold anchoredContinuationCost unanchoredContinuationCost quotientContinuationCost
  exact Finset.sum_add_sum_compl (anchorClasses s B) (fun C=>(quotientPhysicalSupport s C).card-2)

 theorem addedRows_le_anchoredContinuationCost (s : Setoid R) (B : Finset R)
    (hmin : ∀C ∈ anchorClasses s B,2 ≤ (quotientPhysicalSupport s C).card)
    (hroots : 2*(anchorClasses s B).card ≤ B.card) :
    addedRows s B ≤ anchoredContinuationCost s B:=by
  have h:=anchoredContinuationCost_identity s B hmin
  omega

end EllipsoidFitting.Graph.QuotientAnchorLedger

end

/-! ## `anchored_class_count` -/

section

/-! The root-induced quotient counts exactly the original classes that
meet the actual root set. No independent terminal relation is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.QuotientAnchorLedger
variable {R : Type*} [Fintype R]

omit [Fintype R] in
noncomputable def rootClassQuotientEquiv (s : Setoid R) (B : Finset R) :
    Quotient (Setoid.comap (Subtype.val : B → R) s) ≃ anchorClasses s B:=by
  let E:=Setoid.comapQuotientEquiv (Subtype.val : B → R) s
  have hr : Set.range ((@Quotient.mk'' R s) ∘ (Subtype.val : B → R))=
      (anchorClasses s B : Set (Quotient s)):=by
    ext C
    constructor
    · rintro ⟨b,rfl⟩
      exact Finset.mem_image.mpr ⟨b.val,b.property,rfl⟩
    · intro hC
      obtain ⟨b,hb,he⟩:=Finset.mem_image.mp hC
      exact ⟨⟨b,hb⟩,he⟩
  exact E.trans (Set.equivOfEq hr)

 omit [Fintype R] in
 theorem rootClassQuotient_card (s : Setoid R) (B : Finset R) :
    Nat.card (Quotient (Setoid.comap (Subtype.val : B → R) s))=(B.image (Quotient.mk s)).card:=by
  calc
    _=Nat.card (anchorClasses s B):=Nat.card_congr (rootClassQuotientEquiv s B)
    _=(anchorClasses s B).card:=by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    _=_:=rfl

end EllipsoidFitting.Graph.QuotientAnchorLedger

end

/-! ## `boundary_merge` -/

section

/-! # Exact cost of merging classes only through a marked boundary

Outside the boundary, the complete original class remains a preserved tag.
The quotient therefore loses exactly the boundary-image cardinal loss.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph

noncomputable def quotientBoundaryTag {Q : Type*} (F : Finset Q) (q : Q) : Option Q:=by
  classical
  exact if q∈F then none else some q

noncomputable def quotientCoarsening {A : Type*} (r s : Setoid A) (hrs : r ≤ s) : Quotient r→ Quotient s:=
  Quotient.map id hrs

 theorem quotientCoarsening_surjective {A : Type*} (r s : Setoid A) (hrs : r ≤ s) :
    Function.Surjective (quotientCoarsening r s hrs):=by
  intro q
  obtain ⟨a,rfl⟩:=Quotient.exists_rep q
  exact ⟨Quotient.mk r a,rfl⟩

 theorem quotientBoundaryTag_eq_of_coarsening_eq {A : Type*} (r s : Setoid A)
    (hrs : r ≤ s) (F : Finset (Quotient r))
    (htag : s ≤ Setoid.ker (fun a=>quotientBoundaryTag F (Quotient.mk r a)))
    (q q' : Quotient r) (h : quotientCoarsening r s hrs q=quotientCoarsening r s hrs q') :
    quotientBoundaryTag F q=quotientBoundaryTag F q':=by
  induction q using Quotient.inductionOn with
  | h a=>
    induction q' using Quotient.inductionOn with
    | h b=>exact htag (Quotient.exact h)

 theorem quotientBoundaryMerge_card_identity {A : Type*} [Finite A]
    (r s : Setoid A) (hrs : r ≤ s) (F : Finset (Quotient r))
    (htag : s ≤ Setoid.ker (fun a=>quotientBoundaryTag F (Quotient.mk r a))) :
    Nat.card (Quotient s)+F.card=Nat.card (Quotient r)+
      (F.image (quotientCoarsening r s hrs)).card:=by
  classical
  let : Fintype (Quotient r):=Fintype.ofFinite _
  let : Fintype (Quotient s):=Fintype.ofFinite _
  let f:=quotientCoarsening r s hrs
  let U : Finset (Quotient r):=Finset.univ\F
  have hU (q : Quotient r) : q∈U ↔ q∉F:=by simp only [U,Finset.mem_sdiff,Finset.mem_univ,true_and]
  have hinj : Set.InjOn f U:=by
    intro q hq q' hq' he
    have hh:=quotientBoundaryTag_eq_of_coarsening_eq r s hrs F htag q q' he
    simpa only [quotientBoundaryTag,ite_eq_right ((hU q).mp hq),ite_eq_right ((hU q').mp hq'),Option.some.injEq] using hh
  have hcard : (U.image f).card=U.card:=Finset.card_image_iff.mpr hinj
  have hd : Disjoint (F.image f) (U.image f):=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨q,hq,hqx⟩:=Finset.mem_image.mp hx
    obtain ⟨q',hq',hq'x⟩:=Finset.mem_image.mp hy
    have hh:=quotientBoundaryTag_eq_of_coarsening_eq r s hrs F htag q q' (hqx.trans hq'x.symm)
    simp only [quotientBoundaryTag,ite_eq_left hq,ite_eq_right ((hU q').mp hq'),reduceCtorEq] at hh
  have hc : F.image f∪U.image f=Finset.univ:=by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨q,rfl⟩:=quotientCoarsening_surjective r s hrs x
    by_cases hq:q∈F
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q,(hU q).mpr hq,rfl⟩)
  have hsc:=Finset.card_union_of_disjoint hd
  rw [hc,Finset.card_univ,hcard] at hsc
  have hrc : F.card+U.card=Fintype.card (Quotient r):=by
    dsimp only [U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    have hb:=Finset.card_le_univ F
    omega
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  dsimp only [f] at hsc
  omega

end EllipsoidFitting.Graph

end
