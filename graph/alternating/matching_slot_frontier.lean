import graph.rooted.ladder
import Mathlib.Data.Nat.Factorial.Basic
import graph.wick.matching_edge_chart
import graph.matching.fiber_uncut_row_label

/-!
# Matching slot frontier

This module collects the following parts, each in its own section:

- `profile_geometric_bound`: The actual address profile has one factorial denominator from its circle packet lengths. It survives the joint geometric length sum. The remaining factorial ratio has only r+a powers, rather than r+2a
- `matching_slot_frontier`: A finite alternating frontier uses the original known slots
-/

/-! ## `profile_geometric_bound` -/

section

/-! The actual address profile has one factorial denominator from its
circle packet lengths. It survives the joint geometric length sum.
The remaining factorial ratio has only r+a powers, rather than r+2a. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots

 theorem profile_factorial_ratio_le (r a : ℕ) :
    ((r+2*a).factorial : ℝ)/(a.factorial : ℝ)≤((r+2*a : ℕ) : ℝ)^(r+a):=by
  have hle : r+a ≤ r+2*a:=by omega
  have he:=Nat.factorial_mul_descFactorial hle
  have hd:=Nat.descFactorial_le_pow (r+2*a) (r+a)
  have hs : r+2*a-(r+a)=a:=by omega
  rw [hs] at he
  have hn : (r+2*a).factorial≤ a.factorial*(r+2*a)^(r+a):=by
    rw [←he]
    exact Nat.mul_le_mul_left _ hd
  have hnR : ((r+2*a).factorial : ℝ)≤(a.factorial : ℝ)*((r+2*a : ℕ) : ℝ)^(r+a):=by
    exact_mod_cast hn
  apply (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos a : (0 : ℝ)< a.factorial)).mpr
  nlinarith

 theorem geometric_profile_address_sum_le (r a : ℕ) (S : Finset ℕ) {ρ : ℝ}
    (hρ : 0≤ρ) (hρ1 : ρ≤3/4) :
    (∑n∈S,((n+1 : ℕ) : ℝ)^(r+2*a)*ρ^n)/(a.factorial : ℝ)≤
      ((r+2*a : ℕ) : ℝ)^(r+a)*4^(r+2*a+1):=by
  have hbase:=RootedStemPayload.geometric_nat_power_sum_le_quarter_window (r+2*a) S hρ hρ1
  have hf : (0 : ℝ)< a.factorial:=by exact_mod_cast Nat.factorial_pos a
  calc
    _≤(((r+2*a).factorial : ℝ)*4^(r+2*a+1))/(a.factorial : ℝ):=
      div_le_div_of_nonneg_right hbase hf.le
    _=(((r+2*a).factorial : ℝ)/(a.factorial : ℝ))*4^(r+2*a+1):=by ring
    _≤_:=mul_le_mul_of_nonneg_right (profile_factorial_ratio_le r a) (by positivity)

 theorem geometric_circle_profile_sum_le (a : ℕ) (S : Finset ℕ) {ρ : ℝ}
    (hρ : 0≤ρ) (hρ1 : ρ≤3/4) :
    (∑n∈S,((n+1 : ℕ) : ℝ)^(2*a)*ρ^n)/(a.factorial : ℝ)≤
      4*(32*(a : ℝ))^a:=by
  have h:=geometric_profile_address_sum_le 0 a S hρ hρ1
  simp only [zero_add] at h
  apply h.trans
  rw [pow_succ,pow_mul,mul_pow]
  push_cast
  ring_nf
  rw [show (32 : ℝ)=2*16 by norm_num,mul_pow]
  ring_nf
  exact le_rfl

end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots

end

/-! ## `matching_slot_frontier` -/

section

/-! # A finite alternating frontier uses the original known slots

The initial known domain contains the protected entries and their actual
mates. It need not be a union of whole physical rows. Original row/circle
connectivity gives a literal frontier until every slot is known. Both
row and whole-circle-class updates preserve mate closure and add a true
previously unknown slot. No reconstruction or counting premise is used.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots
open MatchingFiber
variable {X R : Type*} [Fintype X]

noncomputable def initial (P : Wick.Pairing (id : X→ X)) (A : Finset X) : Finset X:=
  A∪A.image P.val

omit [Fintype X] in
def MateClosed (P : Wick.Pairing (id : X→ X)) (K : Finset X) : Prop:=
  ∀x∈K,P.val x∈K

 omit [Fintype X] in
 theorem initial_contains (P : Wick.Pairing (id : X→ X)) (A : Finset X) : A⊆initial P A:=
  Finset.subset_union_left

 omit [Fintype X] in
 theorem initial_mateClosed (P : Wick.Pairing (id : X→ X)) (A : Finset X) : MateClosed P (initial P A):=by
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  · obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_union_left _ (by simpa only [P.property.1] using hy)

 omit [Fintype X] in
 theorem initial_eq_of_known_mates (P G : Wick.Pairing (id : X→ X)) (A : Finset X)
    (h : ∀x∈A,P.val x=G.val x) : initial P A=initial G A:=by
  unfold initial
  congr 1
  apply Finset.image_congr
  exact h

 omit [Fintype X] in
 theorem initial_mates_eq (P G : Wick.Pairing (id : X→ X)) (A : Finset X)
    (h : ∀x∈A,P.val x=G.val x) : ∀x∈initial P A,P.val x=G.val x:=by
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · exact h x hx
  · obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    have hh:=h y hy
    have hG : G.val (P.val y)=y:=by rw [hh];exact G.property.1 _
    exact (P.property.1 y).trans hG.symm

 theorem exists_original_frontier (Q : Wick.Pairing (id : X→ X)) (f : X→ R)
    (A K : Finset X) (hA : A⊆K)
    (hcover : ∀y : X,∃a∈A,(Setoid.ker f ⊔ matchingSetoid Q).r a y)
    (hK : K≠Finset.univ) :
    ∃x∈K,∃y∉K,f x=f y ∨ y=Q.val x:=by
  by_contra hn
  have hrow : Setoid.ker f≤ Setoid.ker (fun x : X=>x∈K):=by
    intro x y hxy
    apply propext
    constructor
    · intro hx
      by_contra hy
      exact hn ⟨x,hx,y,hy,Or.inl hxy⟩
    · intro hy
      by_contra hx
      exact hn ⟨y,hy,x,hx,Or.inl hxy.symm⟩
  have hQ (x : X) : Q.val x∈K ↔ x∈K:=by
    have hf (z : X) (hz : z∈K) : Q.val z∈K:=by
      by_contra hq
      exact hn ⟨z,hz,Q.val z,hq,Or.inr rfl⟩
    constructor
    · intro hx
      have hh:=hf (Q.val x) hx
      simpa only [Q.property.1] using hh
    · exact hf x
  have hcircle : matchingSetoid Q≤ Setoid.ker (fun x : X=>x∈K):=by
    intro x y hxy
    rcases hxy with hxy|hxy
    · exact congrArg (fun z : X=>z∈K) hxy
    · rw [hxy]
      exact propext (hQ y)
  have hjoin : Setoid.ker f ⊔ matchingSetoid Q≤ Setoid.ker (fun x : X=>x∈K):=
    sup_le hrow hcircle
  apply hK
  apply Finset.eq_univ_of_forall
  intro y
  obtain ⟨a,ha,hay⟩:=hcover y
  have hh:=hjoin hay
  change (a∈K)=(y∈K) at hh
  exact hh.mp (hA ha)

noncomputable def rowUpdate (P : Wick.Pairing (id : X→ X)) (f : X→ R) (K : Finset X) (r : R) : Finset X:=
  let F:=Finset.univ.filter (fun x=>f x=r)
  K∪(F∪F.image P.val)

 theorem rowUpdate_mateClosed (P : Wick.Pairing (id : X→ X)) (f : X→ R) (K : Finset X)
    (hK : MateClosed P K) (r : R) : MateClosed P (rowUpdate P f K r):=by
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · exact Finset.mem_union_left _ (hK x hx)
  · exact Finset.mem_union_right _ (initial_mateClosed P _ x hx)

 theorem rowUpdate_contains (P : Wick.Pairing (id : X→ X)) (f : X→ R) (K : Finset X) (r : R) :
    K⊆rowUpdate P f K r:=Finset.subset_union_left

 theorem rowUpdate_card_gt (P : Wick.Pairing (id : X→ X)) (f : X→ R) (K : Finset X) (r : R)
    (y : X) (hy : y∉K) (hyr : f y=r) : K.card<(rowUpdate P f K r).card:=by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨rowUpdate_contains P f K r,?_⟩
  intro h
  have hm : y∈rowUpdate P f K r:=Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyr⟩))
  exact hy (h ▸ hm)

noncomputable def circleClassSlots (P Q : Wick.Pairing (id : X→ X)) (x : X) : Finset X:=
  Finset.univ.filter (fun y=>(pairSetoid P Q).r y x)

noncomputable def circleUpdate (P Q : Wick.Pairing (id : X→ X)) (K : Finset X) (x : X) : Finset X:=
  K∪circleClassSlots P Q x

 theorem circleUpdate_mateClosed (P Q : Wick.Pairing (id : X→ X)) (K : Finset X)
    (hK : MateClosed P K) (x : X) : MateClosed P (circleUpdate P Q K x):=by
  intro y hy
  rcases Finset.mem_union.mp hy with hy|hy
  · exact Finset.mem_union_left _ (hK y hy)
  · apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hm : (pairSetoid P Q).r (P.val y) y:=
      (le_sup_left : matchingSetoid P≤ pairSetoid P Q) (Or.inr rfl)
    exact (pairSetoid P Q).trans hm (Finset.mem_filter.mp hy).2

 theorem circleUpdate_card_gt (P Q : Wick.Pairing (id : X→ X)) (K : Finset X)
    (x : X) (hy : Q.val x∉K) : K.card<(circleUpdate P Q K x).card:=by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.subset_union_left,?_⟩
  intro h
  have hm : Q.val x∈circleUpdate P Q K x:=by
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,(le_sup_right : matchingSetoid Q≤ pairSetoid P Q) (Or.inr rfl)⟩
  exact hy (h ▸ hm)

end AlternatingSlots
end EllipsoidFitting.Graph.MatchingEdges

end
