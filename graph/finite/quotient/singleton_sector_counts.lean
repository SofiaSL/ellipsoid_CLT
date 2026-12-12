import graph.finite.quotient.boundary_merge

/-!
# Singleton sector counts

This module collects the following parts, each in its own section:

- `normal_cut_bounds`: Exact physical-row cut counts. A generated class of size at least three is paid by three continuation units per excess cell. Normal classes meeting protected rows use at most twice the protected count
- `normal_class_cut`: Protected generated classes may be given directly, so the original base budget is retained without choosing additional representatives.
- `nonregular_support`: Exact finite support accounting retaining singleton classes.
- `singleton_sector_counts`: Actual singleton quotient classes split by their original representative sector. Representatives inject into the active physical copies; the non-singleton continuation debt stays in the exact counting
-/

/-! ## `normal_cut_bounds` -/

section

/-! Exact physical-row cut counts. A generated class of size at least
three is paid by three continuation units per excess cell. Normal
classes meeting protected rows use at most twice the protected count. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.QuotientNormalCut
variable {A : Type*} [Fintype A]
noncomputable local instance cutQuotientFintype (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def largeClasses (r : Setoid A) : Finset (Quotient r):=
  Finset.univ.filter (fun q=>3≤(quotientPhysicalSupport r q).card)
noncomputable def largeRows (r : Setoid A) : Finset A:=
  Finset.univ.filter (fun a=>Quotient.mk r a∈largeClasses r)
noncomputable def normalProtectedClasses (r : Setoid A) (B : Finset A) : Finset (Quotient r):=
  (QuotientAnchorLedger.anchorClasses r B).filter (fun q=>(quotientPhysicalSupport r q).card=2)
noncomputable def normalProtectedRows (r : Setoid A) (B : Finset A) : Finset A:=
  Finset.univ.filter (fun a=>Quotient.mk r a∈normalProtectedClasses r B)

theorem rows_in_classes_card (r : Setoid A) (Q : Finset (Quotient r)) :
    (Finset.univ.filter (fun a : A=>Quotient.mk r a∈Q)).card=
      ∑q∈Q,(quotientPhysicalSupport r q).card:=by
  exact (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset A) Q (Quotient.mk r)).symm

@[simp] theorem mem_largeRows (r : Setoid A) (a : A) :
    a∈largeRows r↔3≤(quotientPhysicalSupport r (Quotient.mk r a)).card:=by
  simp only [largeRows,largeClasses,Finset.mem_filter,Finset.mem_univ,true_and]

theorem largeRows_card_le (r : Setoid A) :
    (largeRows r).card≤3*quotientContinuationCost r:=by
  unfold largeRows
  rw [rows_in_classes_card]
  calc
    _≤∑q∈largeClasses r,3*((quotientPhysicalSupport r q).card-2):=by
      apply Finset.sum_le_sum
      intro q hq
      have h:=(Finset.mem_filter.mp hq).2
      omega
    _=3*(∑q∈largeClasses r,((quotientPhysicalSupport r q).card-2)):=by
      rw [Finset.mul_sum]
    _≤3*quotientContinuationCost r:=by
      apply Nat.mul_le_mul_left
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

@[simp] theorem mem_normalProtectedRows (r : Setoid A) (B : Finset A) (a : A) :
    a∈normalProtectedRows r B↔
      (quotientPhysicalSupport r (Quotient.mk r a)).card=2 ∧ ∃b∈B,r.r a b:=by
  simp only [normalProtectedRows,normalProtectedClasses,QuotientAnchorLedger.anchorClasses,
    Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · rintro ⟨⟨b,hb,he⟩,hc⟩
    exact ⟨hc,b,hb,Quotient.exact he.symm⟩
  · rintro ⟨hc,b,hb,hab⟩
    exact ⟨⟨b,hb,(Quotient.sound hab).symm⟩,hc⟩

theorem normalProtectedRows_card_le (r : Setoid A) (B : Finset A) :
    (normalProtectedRows r B).card≤2*B.card:=by
  unfold normalProtectedRows
  rw [rows_in_classes_card]
  have he : (∑q∈normalProtectedClasses r B,(quotientPhysicalSupport r q).card)=
      2*(normalProtectedClasses r B).card:=by
    calc
      _=∑_q∈normalProtectedClasses r B,(2 : ℕ):=by
        apply Finset.sum_congr rfl
        intro q hq
        exact (Finset.mem_filter.mp hq).2
      _=2*(normalProtectedClasses r B).card:=by simp [Nat.mul_comm]
  rw [he]
  apply Nat.mul_le_mul_left
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_image_le)

theorem nonregularRows_card_le_of_no_singletons (r : Setoid A)
    (hmin : ∀a : A,2≤(quotientPhysicalSupport r (Quotient.mk r a)).card) :
    (Finset.univ.filter (fun a : A=>(quotientPhysicalSupport r (Quotient.mk r a)).card≠2)).card≤
      3*quotientContinuationCost r:=by
  have he : (Finset.univ.filter (fun a : A=>(quotientPhysicalSupport r (Quotient.mk r a)).card≠2))=
      largeRows r:=by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_largeRows]
    have h:=hmin a
    omega
  rw [he]
  exact largeRows_card_le r
end EllipsoidFitting.Graph.QuotientNormalCut

end

/-! ## `normal_class_cut` -/

section

/-! Protected generated classes may be given directly, so the original
base budget is retained without choosing additional representatives. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.QuotientNormalCut
variable {A : Type*} [Fintype A]
noncomputable local instance normalClassCutFintype (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

theorem normal_rows_in_classes_card_le (r : Setoid A) (Q : Finset (Quotient r)) :
    (Finset.univ.filter (fun a : A=>Quotient.mk r a∈Q ∧
      (quotientPhysicalSupport r (Quotient.mk r a)).card=2)).card≤2*Q.card:=by
  let Q₂:=Q.filter (fun q=>(quotientPhysicalSupport r q).card=2)
  have he : (Finset.univ.filter (fun a : A=>Quotient.mk r a∈Q ∧
      (quotientPhysicalSupport r (Quotient.mk r a)).card=2))=
      Finset.univ.filter (fun a : A=>Quotient.mk r a∈Q₂):=by
    ext a;simp only [Q₂,Finset.mem_filter]
  rw [he,rows_in_classes_card]
  calc
    _=∑_q∈Q₂,(2 : ℕ):=by
      apply Finset.sum_congr rfl
      intro q hq
      exact (Finset.mem_filter.mp hq).2
    _=2*Q₂.card:=by simp [Nat.mul_comm]
    _≤2*Q.card:=Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
end EllipsoidFitting.Graph.QuotientNormalCut

end

/-! ## `nonregular_support` -/

section

/-! Exact finite support accounting retaining singleton classes. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.QuotientNormalCut
variable {A : Type*} [Fintype A]
noncomputable local instance nonregularQuotientFintype (r : Setoid A) :
    Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def singletonRows (r : Setoid A) : Finset A :=
  Finset.univ.filter (fun a => (quotientPhysicalSupport r (Quotient.mk r a)).card=1)

noncomputable def nonregularRows (r : Setoid A) : Finset A :=
  Finset.univ.filter (fun a => (quotientPhysicalSupport r (Quotient.mk r a)).card≠2)

theorem singletonRows_card (r : Setoid A) :
    (singletonRows r).card=(quotientSingletonClasses r).card := by
  have he : singletonRows r=Finset.univ.filter
      (fun a : A => Quotient.mk r a ∈ quotientSingletonClasses r) := by
    ext a
    simp only [singletonRows,quotientSingletonClasses,Finset.mem_filter,
      Finset.mem_univ,true_and]
  rw [he,rows_in_classes_card]
  calc
    _=∑_q∈quotientSingletonClasses r,(1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact (Finset.mem_filter.mp hq).2
    _=_ := by simp

theorem nonregularRows_card_le (r : Setoid A) :
    (nonregularRows r).card ≤
      3*quotientContinuationCost r+(quotientSingletonClasses r).card := by
  have hs : nonregularRows r ⊆ largeRows r ∪ singletonRows r := by
    intro a ha
    have hn := (Finset.mem_filter.mp ha).2
    have hp := Finset.card_pos.mpr (quotientPhysicalSupport_nonempty r (Quotient.mk r a))
    by_cases h1 : (quotientPhysicalSupport r (Quotient.mk r a)).card=1
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩))
    · exact Finset.mem_union.mpr (Or.inl ((mem_largeRows r a).mpr (by omega)))
  calc
    _≤(largeRows r ∪ singletonRows r).card := Finset.card_le_card hs
    _≤(largeRows r).card+(singletonRows r).card := Finset.card_union_le _ _
    _≤_ := by rw [singletonRows_card];exact Nat.add_le_add_right (largeRows_card_le r) _

end EllipsoidFitting.Graph.QuotientNormalCut

end

/-! ## `singleton_sector_counts` -/

section

/-! Actual singleton quotient classes split by their original representative
sector. Representatives inject into the active physical copies; the
non-singleton continuation debt stays in the exact counting identity. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph
variable {I : Type*} [Fintype I]
noncomputable local instance sectorSingletonQuotientFintype (r : Setoid I) :
    Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def activeSingletonClasses (r : Setoid I) (s : I→ Fin 2) : Finset (Quotient r):=
  (quotientSingletonClasses r).filter (fun q=>s q.out=0)
noncomputable def inactiveSingletonClasses (r : Setoid I) (s : I→ Fin 2) : Finset (Quotient r):=
  (quotientSingletonClasses r).filter (fun q=>s q.out≠0)

 theorem singletonRepresentativeFiber_card_one (r : Setoid I) (q : Quotient r)
    (hq : q∈quotientSingletonClasses r) :
    Nat.card {a : I //Quotient.mk r a=Quotient.mk r q.out}=1:=by
  have hc : (quotientPhysicalSupport r q).card=1:=(Finset.mem_filter.mp hq).2
  rw [Quotient.out_eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact hc

 theorem singletonClasses_sector_partition (r : Setoid I) (s : I→ Fin 2) :
    (activeSingletonClasses r s).card+(inactiveSingletonClasses r s).card=
      (quotientSingletonClasses r).card:=by
  exact Finset.card_filter_add_card_filter_not (s:=quotientSingletonClasses r) (fun q=>s q.out=0)

 theorem activeSingletonClasses_add_inactive_le (r : Setoid I) (s : I→ Fin 2) :
    (activeSingletonClasses r s).card+Nat.card {b : I //s b≠0}≤ Fintype.card I:=by
  let f : {q : Quotient r //q∈activeSingletonClasses r s}→{b : I //s b=0}:=
    fun q=>⟨q.val.out,(Finset.mem_filter.mp q.property).2⟩
  have hf : Function.Injective f:=by
    intro q z he
    apply Subtype.ext
    have ho : q.val.out=z.val.out:=congrArg Subtype.val he
    exact (Quotient.out_eq q.val).symm.trans
      ((congrArg (Quotient.mk r) ho).trans (Quotient.out_eq z.val))
  have hb:=Nat.card_le_card_of_injective f hf
  have hp : Nat.card {b : I //s b=0}+Nat.card {b : I //s b≠0}=Nat.card I:=by
    simpa only [Nat.card_sum,ne_eq] using Nat.card_congr (Equiv.sumCompl (fun b : I=>s b=0))
  have hb' : (activeSingletonClasses r s).card≤ Nat.card {b : I //s b=0}:=by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hb
  rw [←Nat.card_eq_fintype_card]
  omega

 theorem quotient_classes_le_half_copies_and_singletons (r : Setoid I) (s : I→ Fin 2) :
    2*Nat.card (Quotient r)≤ Fintype.card I+
      (activeSingletonClasses r s).card+(inactiveSingletonClasses r s).card:=by
  have hi:=quotientContinuationCost_identity r
  have hs:=singletonClasses_sector_partition r s
  omega

 theorem singleton_sector_weight_sum (r : Setoid I) (s : I→ Fin 2) :
    (∑q : Quotient r,if q∈quotientSingletonClasses r then
      (if s q.out=0 then (4 : ℤ) else 6) else 0)=
      4*((activeSingletonClasses r s).card : ℤ)+6*((inactiveSingletonClasses r s).card : ℤ):=by
  have hp (q : Quotient r) :
      (if q∈quotientSingletonClasses r then (if s q.out=0 then (4 : ℤ) else 6) else 0)=
      4*(if q∈activeSingletonClasses r s then 1 else 0)+
        6*(if q∈inactiveSingletonClasses r s then 1 else 0):=by
    by_cases hq : q∈quotientSingletonClasses r <;> by_cases hs : s q.out=0 <;>
      simp [activeSingletonClasses,inactiveSingletonClasses,hq,hs]
  simp_rw [hp]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  congr 1 <;> congr 1 <;> simp

end EllipsoidFitting.Graph

end
