import graph.finite.forbidden
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import graph.finite.collision.code_embedding_family
import Mathlib.Data.Setoid.Basic

/-!
# Terminal kernel order

This module collects the following parts, each in its own section:

- `partial_expansion`: Expand only the external forbidden pairs. The retained internal inequalities stay in the EXACT arbitrary signed kernel. Equality with the complete original code sum performs the whole internal cancell
- `rank_weight_bound`: Complete surviving collision families have a binomial rank mass. The actual selected-position map is injective, so cycle-killed branches are absent before this nonnegative estimate. No list-permutatio
- `rank_tail_bound`: The genuinely nonzero collision ranks have binomial mass minus the empty selected set. This estimate retains cycle cancellation in the actual Code alphabet before summing nonnegative rank weights.
- `signed_avoids_transport`: Complete signed collision values depend on the actual numerical Avoids predicate, even for different list presentations. The proof re-expands both COMPLETE families through their restricted label sums
- `signed_quotient_naturality`: Exact arbitrary signed-kernel naturality for the full ordered collision family, including genuine terminal numerical-label bijections. No absolute value, free numerical fiber or source injection is as
- `terminal_filter_equiv`: Exact removal of forbidden edges that remain separated in the actual terminal partition. Later merges are accounted for: a deleted decision alone is insufficient. Internal fresh-pair exclusions may be
- `terminal_filter_signed`: Terminal-separated external pairs can be removed from the COMPLETE signed collision family with exact rank, terminal classes and kernels.
- `terminal_weight_expansion`: Terminal-weighted deletion/contraction has an unconditional Boolean expansion. A currently equal pair cancels its whole branch. This identity retains arbitrary signed functions of the actual terminal 
- `terminal_kernel_order`: Reordering constraints preserves complete signed numerical sums even with arbitrary terminal-partition predicates and arbitrary rank weights. No termwise bijection of collision codes is asserted.
-/

/-! ## `partial_expansion` -/

section

/-! Expand only the external forbidden pairs. The retained internal
inequalities stay in the EXACT arbitrary signed kernel. Equality with
the complete original code sum performs the whole internal cancellation
before any absolute value or numerical estimate. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A C : Type}

theorem avoids_filter_partition (r : Setoid A) (es : List (A×A))
    (internal : A×A→ Bool) (f : Quotient r→ C) :
    Avoids r es f↔Avoids r (es.filter (fun e=>!(internal e))) f∧
      Avoids r (es.filter internal) f:=by
  constructor
  · intro h
    exact ⟨fun e he=>h e (List.mem_filter.mp he).1,
      fun e he=>h e (List.mem_filter.mp he).1⟩
  · rintro ⟨hext,hint⟩ e he
    cases hp : internal e with
    | false=>exact hext e (by simp [List.mem_filter,he,hp])
    | true=>exact hint e (by simp [List.mem_filter,he,hp])

section Weighted
variable [Finite A] [Fintype C]
noncomputable local instance partialCollisionQuotientFintype (r : Setoid A) :
    Fintype (Quotient r):=Fintype.ofFinite _

/-- All internal inequalities remain in the pulled-back kernel of each
external code; source injections are never asserted of contracted labels. -/
theorem restrictedSum_eq_partial_signed_codes (r : Setoid A) (es : List (A×A))
    (internal : A×A→ Bool) (F : (Quotient r→ C)→ℝ) :
    restrictedSum r es F=
      ∑c : Code A r (es.filter (fun e=>!(internal e))),
        signedTerm (fun f=>if Avoids r (es.filter internal) f then F f else 0) c:=by
  calc
    _=restrictedSum r (es.filter (fun e=>!(internal e)))
        (fun f=>if Avoids r (es.filter internal) f then F f else 0):=by
      unfold restrictedSum
      apply Finset.sum_congr rfl
      intro f _
      rw [avoids_filter_partition r es internal f]
      by_cases hext : Avoids r (es.filter (fun e=>!(internal e))) f <;>
        by_cases hint : Avoids r (es.filter internal) f <;>
          simp only [hext,hint,and_self,and_false,false_and,ite_true,ite_false]
    _=_:=restrictedSum_eq_signed_codes _ _ _

/-- The FULL original code family equals the partial external expansion.
This is the complete internal signed re-summation, with arbitrary F. -/
theorem complete_signed_codes_eq_partial (r : Setoid A) (es : List (A×A))
    (internal : A×A→ Bool) (F : (Quotient r→ C)→ℝ) :
    (∑c : Code A r es,signedTerm F c)=
      ∑c : Code A r (es.filter (fun e=>!(internal e))),
        signedTerm (fun f=>if Avoids r (es.filter internal) f then F f else 0) c:=by
  rw [←restrictedSum_eq_signed_codes]
  exact restrictedSum_eq_partial_signed_codes r es internal F
end Weighted
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `rank_weight_bound` -/

section

/-! Complete surviving collision families have a binomial rank mass.
The actual selected-position map is injective, so cycle-killed branches
are absent before this nonnegative estimate. No list-permutation or
termwise numerical independence is inferred. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A : Type*}

theorem sum_rank_weight_le (r : Setoid A) (es : List (A × A))
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ c : Code A r es, t ^ rank c) ≤ (1 + t) ^ es.length := by
  classical
  calc
    _ = ∑ S ∈ (Finset.univ : Finset (Code A r es)).image selectedPositions, t ^ S.card := by
      rw [Finset.sum_image]
      · simp_rw [selectedPositions_card]
      · intro a _ b _ h
        exact selectedPositions_injective r es h
    _ ≤ ∑ S : Finset (Fin es.length), t ^ S.card := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro S _ _
      exact pow_nonneg ht _
    _ = _ := by
      simpa only [one_pow, mul_one, Fintype.card_fin, add_comm] using
        Fintype.sum_pow_mul_eq_add_pow (Fin es.length) t (1 : ℝ)

theorem sum_restricted_rank_weight_le (r : Setoid A) (es : List (A × A))
    (P : Code A r es → Prop) (t : ℝ) (ht : 0 ≤ t) :
    (∑ c : {c : Code A r es // P c}, t ^ rank c.val) ≤ (1 + t) ^ es.length := by
  classical
  calc
    _ = ∑ c ∈ (Finset.univ : Finset (Code A r es)).filter P, t ^ rank c := by
      symm
      exact Finset.sum_subtype _ (fun _ => by simp) _
    _ ≤ ∑ c : Code A r es, t ^ rank c := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro c _ _
      exact pow_nonneg ht _
    _ ≤ _ := sum_rank_weight_le r es t ht

theorem sum_rank_weight_le_exp (r : Setoid A) (es : List (A × A))
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ c : Code A r es, t ^ rank c) ≤ Real.exp ((es.length : ℝ) * t) := by
  apply (sum_rank_weight_le r es t ht).trans
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  simpa only [add_comm] using Real.add_one_le_exp t
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `rank_tail_bound` -/

section

/-! The genuinely nonzero collision ranks have binomial mass minus the
empty selected set. This estimate retains cycle cancellation in the
actual Code alphabet before summing nonnegative rank weights. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A : Type*}

theorem sum_positive_rank_weight_le (r : Setoid A) (es : List (A × A))
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ c : {c : Code A r es // 0 < rank c}, t ^ rank c.val) ≤
      (1 + t) ^ es.length - 1 := by
  classical
  let U : Finset (Code A r es) := Finset.univ.filter (fun c => 0 < rank c)
  have hsum : (∑ S : Finset (Fin es.length), t ^ S.card) = (1 + t) ^ es.length := by
    simpa only [one_pow, mul_one, Fintype.card_fin, add_comm] using
      Fintype.sum_pow_mul_eq_add_pow (Fin es.length) t (1 : ℝ)
  calc
    _ = ∑ c ∈ U, t ^ rank c := by
      symm
      exact Finset.sum_subtype _ (fun _ => by simp [U]) _
    _ = ∑ S ∈ U.image selectedPositions, t ^ S.card := by
      rw [Finset.sum_image]
      · simp_rw [selectedPositions_card]
      · intro a _ b _ h
        exact selectedPositions_injective r es h
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin es.length))).erase ∅, t ^ S.card := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro S hS
        rcases Finset.mem_image.mp hS with ⟨c, hc, rfl⟩
        apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_univ _⟩
        intro he
        have hz : (selectedPositions c).card = 0 := Finset.card_eq_zero.mpr he
        rw [selectedPositions_card] at hz
        exact (Nat.ne_of_gt (Finset.mem_filter.mp hc).2) hz
      · intro S _ _
        exact pow_nonneg ht _
    _ = _ := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ ∅), hsum]
      simp

theorem sum_positive_rank_weight_le_exp_sub_one (r : Setoid A) (es : List (A × A))
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ c : {c : Code A r es // 0 < rank c}, t ^ rank c.val) ≤
      Real.exp ((es.length : ℝ) * t) - 1 := by
  apply (sum_positive_rank_weight_le r es t ht).trans
  apply sub_le_sub_right
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  simpa only [add_comm] using Real.add_one_le_exp t
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `signed_avoids_transport` -/

section

/-! Complete signed collision values depend on the actual numerical
Avoids predicate, even for different list presentations. The proof
re-expands both COMPLETE families through their restricted label sums;
no Code bijection, rank transport or termwise permutation is asserted. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
universe u v w
variable {A : Type u} {B : Type v} {C : Type w}
variable [Finite A] [Finite B] [Fintype C]
noncomputable local instance unique_finite_collision_signed_avoids_transport_1  (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance unique_finite_collision_signed_avoids_transport_2  (s : Setoid B) : Fintype (Quotient s) := Fintype.ofFinite _

 theorem restrictedSum_of_avoids_iff {r : Setoid A} {s : Setoid B}
    (E : Quotient r ≃ Quotient s) (es : List (A × A)) (fs : List (B × B))
    (h : ∀ f : Quotient s → C, Avoids r es (f ∘ E) ↔ Avoids s fs f)
    (F : (Quotient r → C) → ℝ) :
    restrictedSum r es F = restrictedSum s fs (fun f => F (f ∘ E)) := by
  unfold restrictedSum
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr E.symm (Equiv.refl C))
  intro f
  change (if Avoids s fs f then F (f ∘ E) else 0) =
    (if Avoids r es (f ∘ E) then F (f ∘ E) else 0)
  simp only [h f]

 theorem sum_signedTerm_of_avoids_iff {r : Setoid A} {s : Setoid B}
    (E : Quotient r ≃ Quotient s) (es : List (A × A)) (fs : List (B × B))
    (h : ∀ f : Quotient s → C, Avoids r es (f ∘ E) ↔ Avoids s fs f)
    (F : (Quotient r → C) → ℝ) :
    (∑ c : Code A r es, signedTerm F c) =
      ∑ c : Code B s fs, signedTerm (fun f => F (f ∘ E)) c := by
  rw [← restrictedSum_eq_signed_codes, ← restrictedSum_eq_signed_codes]
  exact restrictedSum_of_avoids_iff E es fs h F

 theorem sum_signedTerm_pullback_of_avoids_iff {r : Setoid A} {s : Setoid B}
    (E : Quotient r ≃ Quotient s) (es : List (A × A)) (fs : List (B × B))
    (h : ∀ f : Quotient s → C, Avoids r es (f ∘ E) ↔ Avoids s fs f)
    (F : (Quotient s → C) → ℝ) :
    (∑ c : Code A r es, signedTerm (fun f => F (f ∘ E.symm)) c) =
      ∑ c : Code B s fs, signedTerm F c := by
  have hk : (fun f : Quotient s → C => F ((f ∘ E) ∘ E.symm)) = F := by
    funext f
    apply congrArg F
    funext q
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  simpa only [hk] using
    sum_signedTerm_of_avoids_iff E es fs h (fun f => F (f ∘ E.symm))
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `signed_quotient_naturality` -/

section

/-! Exact arbitrary signed-kernel naturality for the full ordered
collision family, including genuine terminal numerical-label bijections.
No absolute value, free numerical fiber or source injection is assumed. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteCollision
universe u v w
variable {A : Type u} {B : Type v} {C : Type w}
variable [Finite A] [Finite B] [Fintype C]
noncomputable local instance (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _
noncomputable local instance (s : Setoid B) : Fintype (Quotient s):=Fintype.ofFinite _

theorem signedTerm_quotient_natural {r : Setoid A} {s : Setoid B}
    (E : Quotient r≃Quotient s) {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (collisionEndpointsMatch E) es fs)
    (F : (Quotient r→ C)→ℝ) (c : Code A r es) :
    signedTerm (fun f=>F (f∘E)) (codeQuotientEquiv E hm c)=signedTerm F c:=by
  let D:=codeQuotientTransport E hm c
  change (-1 : ℝ)^rank D.code*
      (∑g : Quotient (terminal D.code)→ C,F ((g∘classMap D.code)∘E))=
    (-1 : ℝ)^rank c*(∑g : Quotient (terminal c)→ C,F (g∘classMap c))
  rw [D.rank_eq]
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr D.quotientEquiv (Equiv.refl C))
  intro g
  apply congrArg F
  funext q
  change g (classMap c q)=g (D.quotientEquiv.symm (classMap D.code (E q)))
  rw [←D.classMap_natural,Equiv.symm_apply_apply]

theorem sum_signedTerm_quotient_natural {r : Setoid A} {s : Setoid B}
    (E : Quotient r≃Quotient s) {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (collisionEndpointsMatch E) es fs)
    (F : (Quotient r→ C)→ℝ) :
    (∑c : Code A r es,signedTerm F c)=
      ∑c : Code B s fs,signedTerm (fun f=>F (f∘E)) c:=by
  apply Fintype.sum_equiv (codeQuotientEquiv E hm)
  intro c
  exact (signedTerm_quotient_natural E hm F c).symm

theorem sum_rank_weighted_signedTerm_quotient_natural {r : Setoid A} {s : Setoid B}
    (E : Quotient r≃Quotient s) {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (collisionEndpointsMatch E) es fs)
    (F : (Quotient r→ C)→ℝ) (weight : ℕ→ℝ) :
    (∑c : Code A r es,weight (rank c)*signedTerm F c)=
      ∑c : Code B s fs,weight (rank c)*signedTerm (fun f=>F (f∘E)) c:=by
  apply Fintype.sum_equiv (codeQuotientEquiv E hm)
  intro c
  rw [codeQuotientEquiv_rank,signedTerm_quotient_natural]

end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `terminal_filter_equiv` -/

section

/-! Exact removal of forbidden edges that remain separated in the actual
terminal partition. Later merges are accounted for: a deleted decision
alone is insufficient. Internal fresh-pair exclusions may be retained. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
universe u
variable {A : Type u}

theorem initial_le_terminal {r : Setoid A} {es : List (A×A)} (c : Code A r es) : r≤ terminal c:=by
  induction c with
  | nil r=>exact le_refl _
  | delete h c ih=>exact ih
  | @merge r e es h c ih=>exact (le_contract r e.1 e.2 h).trans ih

noncomputable def terminalRestrictedCons (r : Setoid A) (e : A×A) (es : List (A×A))
    (h : ¬r.r e.1 e.2) (T : Setoid A→ Prop) :
    {c : Code A r (e::es) // T (terminal c)}≃
      ({c : Code A r es //T (terminal c)}⊕
        {c : Code A (contract r e.1 e.2 h) es //T (terminal c)}) where
  toFun:=fun c=>match c with
    | ⟨.delete _ d,hd⟩=>.inl ⟨d,hd⟩
    | ⟨.merge _ d,hd⟩=>.inr ⟨d,hd⟩
  invFun:=Sum.elim (fun c=>⟨.delete h c.val,c.property⟩)
    (fun c=>⟨.merge h c.val,c.property⟩)
  left_inv:=by
    rintro ⟨c,hc⟩
    cases c <;> rfl
  right_inv:=by
    rintro (⟨c,hc⟩|⟨c,hc⟩) <;> rfl

structure TerminalCodeEquiv (r : Setoid A) (es fs : List (A×A)) (T : Setoid A→ Prop) where
  equiv : {c : Code A r es //T (terminal c)}≃{c : Code A r fs //T (terminal c)}
  terminal_eq : ∀c,terminal (equiv c).val=terminal c.val
  rank_eq : ∀c,rank (equiv c).val=rank c.val

namespace TerminalCodeEquiv

noncomputable def refl (r : Setoid A) (es : List (A×A)) (T : Setoid A→ Prop) :
    TerminalCodeEquiv r es es T:=⟨Equiv.refl _,fun _=>rfl,fun _=>rfl⟩

noncomputable def trans {r : Setoid A} {es fs gs : List (A×A)} {T : Setoid A→ Prop}
    (E : TerminalCodeEquiv r es fs T) (D : TerminalCodeEquiv r fs gs T) :
    TerminalCodeEquiv r es gs T:=⟨E.equiv.trans D.equiv,
      fun c=>(D.terminal_eq (E.equiv c)).trans (E.terminal_eq c),
      fun c=>(D.rank_eq (E.equiv c)).trans (E.rank_eq c)⟩

noncomputable def cons {r : Setoid A} {es fs : List (A×A)} (e : A×A)
    (h : ¬r.r e.1 e.2) (T : Setoid A→ Prop)
    (E : TerminalCodeEquiv r es fs T)
    (D : TerminalCodeEquiv (contract r e.1 e.2 h) es fs T) :
    TerminalCodeEquiv r (e::es) (e::fs) T where
  equiv:=(terminalRestrictedCons r e es h T).trans
    ((Equiv.sumCongr E.equiv D.equiv).trans (terminalRestrictedCons r e fs h T).symm)
  terminal_eq:=by
    rintro ⟨c,hc⟩
    cases c with
    | delete h' c=>exact E.terminal_eq ⟨c,hc⟩
    | merge h' c=>exact D.terminal_eq ⟨c,hc⟩
  rank_eq:=by
    rintro ⟨c,hc⟩
    cases c with
    | delete h' c=>exact E.rank_eq ⟨c,hc⟩
    | merge h' c=>exact congrArg (fun n=>n+1) (D.rank_eq ⟨c,hc⟩)

noncomputable def emptyCons (r : Setoid A) (e : A×A) (es fs : List (A×A))
    (T : Setoid A→ Prop) (h : r.r e.1 e.2) :
    TerminalCodeEquiv r (e::es) (e::fs) T:=by
  letI : IsEmpty {c : Code A r (e::es) //T (terminal c)}:=⟨fun x=>by
    cases x.val with
    | delete hn c=>exact hn h
    | merge hn c=>exact hn h⟩
  letI : IsEmpty {c : Code A r (e::fs) //T (terminal c)}:=⟨fun x=>by
    cases x.val with
    | delete hn c=>exact hn h
    | merge hn c=>exact hn h⟩
  exact ⟨Equiv.equivOfIsEmpty _ _,fun c=>isEmptyElim c,fun c=>isEmptyElim c⟩

noncomputable def skipHead (r : Setoid A) (e : A×A) (es : List (A×A))
    (T : Setoid A→ Prop) (hT : ∀s,T s→¬s.r e.1 e.2) :
    TerminalCodeEquiv r (e::es) es T where
  equiv:={
    toFun:=fun c=>match c with
      | ⟨.delete _ d,hd⟩=>⟨d,hd⟩
      | ⟨.merge h d,hd⟩=>False.elim
          (hT (terminal d) hd (initial_le_terminal d (contract_pair r e.1 e.2 h)))
    invFun:=fun c=>⟨.delete (fun hr=>hT (terminal c.val) c.property
        (initial_le_terminal c.val hr)) c.val,c.property⟩
    left_inv:=by
      rintro ⟨c,hc⟩
      cases c with
      | delete h c=>rfl
      | merge h c=>exact False.elim (hT (terminal c) hc (initial_le_terminal c (contract_pair r e.1 e.2 h)))
    right_inv:=fun _=>rfl }
  terminal_eq:=by
    rintro ⟨c,hc⟩
    cases c with
    | delete h c=>rfl
    | merge h c=>exact False.elim (hT (terminal c) hc (initial_le_terminal c (contract_pair r e.1 e.2 h)))
  rank_eq:=by
    rintro ⟨c,hc⟩
    cases c with
    | delete h c=>rfl
    | merge h c=>exact False.elim (hT (terminal c) hc (initial_le_terminal c (contract_pair r e.1 e.2 h)))

end TerminalCodeEquiv

/-- Complete code-family inverse for deleting any specified collection
of actually terminal-separated pairs, preserving rank and partition. -/
noncomputable def terminalCodeFilterEquiv (r : Setoid A) (es : List (A×A))
    (keep : A×A→ Prop) (T : Setoid A→ Prop)
    (hT : ∀s,T s→∀e∈es,¬keep e→¬s.r e.1 e.2) :
    TerminalCodeEquiv r es (es.filter (fun e=>decide (keep e))) T:=by
  induction es generalizing r with
  | nil=>exact TerminalCodeEquiv.refl r [] T
  | cons e es ih=>
    have ht : ∀s,T s→∀f∈es,¬keep f→¬s.r f.1 f.2:=
      fun s hs f hf hk=>hT s hs f (List.mem_cons_of_mem e hf) hk
    by_cases hk : keep e
    · by_cases he : r.r e.1 e.2
      · simpa [List.filter_cons,hk] using
          TerminalCodeEquiv.emptyCons r e es (es.filter (fun e=>decide (keep e))) T he
      · simpa [List.filter_cons,hk] using
          TerminalCodeEquiv.cons e he T (ih r ht) (ih (contract r e.1 e.2 he) ht)
    · have hh : ∀s,T s→¬s.r e.1 e.2:=
        fun s hs=>hT s hs e List.mem_cons_self hk
      simpa [List.filter_cons,hk] using
        (TerminalCodeEquiv.skipHead r e es T hh).trans (ih r ht)

end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `terminal_filter_signed` -/

section

/-! Terminal-separated external pairs can be removed from the COMPLETE
signed collision family with exact rank, terminal classes and kernels. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteCollision
universe u v
variable {A : Type u} {C : Type v}

noncomputable def setoidEqQuotientEquiv {r s : Setoid A} (h : r=s) : Quotient r≃Quotient s:=by
  cases h
  exact Equiv.refl _

theorem setoidEqQuotientEquiv_mk {r s : Setoid A} (h : r=s) (a : A) :
    setoidEqQuotientEquiv h (Quotient.mk r a)=Quotient.mk s a:=by
  cases h
  rfl

theorem terminal_not_rel_of_off_support {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) (a b : A) (hab : ¬r.r a b)
    (hoff : Quotient.mk r a∉support c) : ¬(terminal c).r a b:=by
  intro ht
  have he : classMap c (Quotient.mk r a)=classMap c (Quotient.mk r b):=by
    rw [classMap_mk,classMap_mk]
    exact Quotient.sound ht
  exact hab (Quotient.exact (classMap_eq_of_not_mem_support c _ _ hoff he))

variable [Finite A] [Fintype C]
noncomputable local instance (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

theorem signedTerm_eq_of_terminal_rank {r : Setoid A} {es fs : List (A×A)}
    (c : Code A r es) (d : Code A r fs) (ht : terminal c=terminal d)
    (hr : rank d=rank c) (F : (Quotient r→ C)→ℝ) : signedTerm F d=signedTerm F c:=by
  let E:=setoidEqQuotientEquiv ht
  have hn (q : Quotient r) : E (classMap c q)=classMap d q:=by
    induction q using Quotient.inductionOn with
    | h a=>
      rw [classMap_mk,classMap_mk]
      exact setoidEqQuotientEquiv_mk ht a
  change (-1 : ℝ)^rank d*(∑g : Quotient (terminal d)→ C,F (g∘classMap d))=
    (-1 : ℝ)^rank c*(∑g : Quotient (terminal c)→ C,F (g∘classMap c))
  rw [hr]
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr E (Equiv.refl C))
  intro g
  apply congrArg F
  funext q
  change g (classMap c q)=g (E.symm (classMap d q))
  rw [←hn,Equiv.symm_apply_apply]

theorem TerminalCodeEquiv.signedTerm {r : Setoid A} {es fs : List (A×A)}
    {T : Setoid A→ Prop} (E : TerminalCodeEquiv r es fs T)
    (F : (Quotient r→ C)→ℝ) (c : {c : Code A r es //T (terminal c)}) :
    FiniteCollision.signedTerm F (E.equiv c).val=FiniteCollision.signedTerm F c.val:=
  signedTerm_eq_of_terminal_rank c.val (E.equiv c).val (E.terminal_eq c).symm (E.rank_eq c) F

theorem TerminalCodeEquiv.sum_signedTerm {r : Setoid A} {es fs : List (A×A)}
    {T : Setoid A→ Prop} (E : TerminalCodeEquiv r es fs T)
    (F : (Quotient r→ C)→ℝ) (weight : ℕ→ℝ) :
    (∑c : {c : Code A r es //T (terminal c)},weight (rank c.val)*FiniteCollision.signedTerm F c.val)=
      ∑c : {c : Code A r fs //T (terminal c)},weight (rank c.val)*FiniteCollision.signedTerm F c.val:=by
  apply Fintype.sum_equiv E.equiv
  intro c
  rw [E.rank_eq,E.signedTerm]

end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `terminal_weight_expansion` -/

section

/-! Terminal-weighted deletion/contraction has an unconditional Boolean
expansion. A currently equal pair cancels its whole branch. This identity
retains arbitrary signed functions of the actual terminal partition. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
universe u
variable {A : Type u}

def adjoinPair (r : Setoid A) (e : A × A) : Setoid A :=
  r ⊔ Relation.EqvGen.setoid (fun x y => x = e.1 ∧ y = e.2)

theorem le_adjoinPair (r : Setoid A) (e : A × A) : r ≤ adjoinPair r e := le_sup_left

theorem adjoinPair_rel (r : Setoid A) (e : A × A) :
    (adjoinPair r e).r e.1 e.2 := by
  have hle : Relation.EqvGen.setoid (fun x y => x = e.1 ∧ y = e.2) ≤ adjoinPair r e :=
    le_sup_right
  exact hle (Relation.EqvGen.rel _ _ ⟨rfl,rfl⟩)

theorem adjoinPair_le (r s : Setoid A) (e : A × A)
    (hrs : r ≤ s) (he : s.r e.1 e.2) : adjoinPair r e ≤ s := by
  apply sup_le hrs
  apply Setoid.eqvGen_le
  rintro x y ⟨rfl,rfl⟩
  exact he

theorem adjoinPair_eq_of_rel (r : Setoid A) (e : A × A)
    (h : r.r e.1 e.2) : adjoinPair r e = r :=
  le_antisymm (adjoinPair_le r r e le_rfl h) (le_adjoinPair r e)

theorem adjoinPair_eq_contract (r : Setoid A) (e : A × A)
    (h : ¬ r.r e.1 e.2) : adjoinPair r e = contract r e.1 e.2 h := by
  apply le_antisymm
  · exact adjoinPair_le _ _ _ (le_contract _ _ _ h) (contract_pair _ _ _ h)
  · exact contract_le_of_rel _ _ _ _ h (le_adjoinPair r e) (adjoinPair_rel r e)

theorem adjoinPair_comm (r : Setoid A) (e f : A × A) :
    adjoinPair (adjoinPair r e) f = adjoinPair (adjoinPair r f) e := by
  simp only [adjoinPair, sup_assoc, sup_comm, sup_left_comm]

noncomputable def booleanTerminalSum (r : Setoid A) :
    List (A × A) → (Setoid A → ℝ) → ℝ
  | [], W => W r
  | e :: es, W => booleanTerminalSum r es W - booleanTerminalSum (adjoinPair r e) es W

noncomputable def signedTerminalSum (r : Setoid A) (es : List (A × A))
    (W : Setoid A → ℝ) : ℝ :=
  ∑ c : Code A r es, (-1 : ℝ) ^ rank c * W (terminal c)

theorem signedTerminalSum_cons (r : Setoid A) (e : A × A) (es : List (A × A))
    (h : ¬ r.r e.1 e.2) (W : Setoid A → ℝ) :
    signedTerminalSum r (e :: es) W = signedTerminalSum r es W -
      signedTerminalSum (contract r e.1 e.2 h) es W := by
  classical
  calc
    _ = ∑ z : Code A r es ⊕ Code A (contract r e.1 e.2 h) es,
        Sum.elim (fun c => (-1 : ℝ)^rank c * W (terminal c))
          (fun c => -((-1 : ℝ)^rank c * W (terminal c))) z := by
      apply Fintype.sum_equiv (consEquiv r e es h)
      intro c
      cases c with
      | delete h c => rfl
      | merge h c =>
        change (-1 : ℝ)^(rank c+1)*W (terminal c) = -((-1 : ℝ)^rank c*W (terminal c))
        rw [pow_succ]
        ring
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib,
        signedTerminalSum, sub_eq_add_neg]

theorem signedTerminalSum_eq_booleanTerminalSum (r : Setoid A)
    (es : List (A × A)) (W : Setoid A → ℝ) :
    signedTerminalSum r es W = booleanTerminalSum r es W := by
  classical
  induction es generalizing r with
  | nil =>
    let : Unique (Code A r []) :=
      { default := Code.nil r, uniq := fun c => by cases c; rfl }
    unfold signedTerminalSum
    rw [Fintype.sum_unique]
    change (-1 : ℝ)^0*W r = W r
    simp only [pow_zero, one_mul]
  | cons e es ih =>
    by_cases h : r.r e.1 e.2
    · let : IsEmpty (Code A r (e :: es)) := ⟨fun c => by cases c with
        | delete hn _ => exact hn h
        | merge hn _ => exact hn h⟩
      simp only [signedTerminalSum, Finset.univ_eq_empty, Finset.sum_empty,
        booleanTerminalSum, adjoinPair_eq_of_rel r e h, sub_self]
    · rw [signedTerminalSum_cons r e es h W, ih, ih]
      simp only [booleanTerminalSum, adjoinPair_eq_contract r e h]

theorem booleanTerminalSum_perm {es fs : List (A × A)} (h : es.Perm fs)
    (r : Setoid A) (W : Setoid A → ℝ) :
    booleanTerminalSum r es W = booleanTerminalSum r fs W := by
  induction h generalizing r with
  | nil => rfl
  | cons e h ih => simp only [booleanTerminalSum, ih]
  | swap e f es =>
    simp only [booleanTerminalSum]
    rw [adjoinPair_comm r e f]
    ring
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ r).trans (ih₂ r)

theorem signedTerminalSum_perm {es fs : List (A × A)} (h : es.Perm fs)
    (r : Setoid A) (W : Setoid A → ℝ) :
    signedTerminalSum r es W = signedTerminalSum r fs W := by
  rw [signedTerminalSum_eq_booleanTerminalSum, signedTerminalSum_eq_booleanTerminalSum]
  exact booleanTerminalSum_perm h r W

end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `terminal_kernel_order` -/

section

/-! Reordering constraints preserves complete signed numerical sums even
with arbitrary terminal-partition predicates and arbitrary rank weights.
No termwise bijection of collision codes is asserted. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
universe u v
variable {A : Type u} {C : Type v}
variable [Finite A] [Fintype C]
noncomputable local instance terminalKernelOrderQuotientFintype (r : Setoid A) :
    Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def terminalKernelMass (r t : Setoid A)
    (F : (Quotient r → C) → ℝ) : ℝ :=
  if h : r ≤ t then ∑ g : Quotient t → C, F (g ∘ Quotient.map id h) else 0

omit [Finite A] in
theorem classMap_eq_terminalMap {r : Setoid A} {es : List (A × A)}
    (c : Code A r es) : classMap c = Quotient.map id (initial_le_terminal c) := by
  funext q
  induction q using Quotient.inductionOn with
  | h a => exact classMap_mk c a

theorem signedTerm_eq_terminalKernelMass {r : Setoid A} {es : List (A × A)}
    (c : Code A r es) (F : (Quotient r → C) → ℝ) :
    signedTerm F c = (-1 : ℝ)^rank c * terminalKernelMass r (terminal c) F := by
  rw [terminalKernelMass, dite_eq_left (initial_le_terminal c)]
  unfold signedTerm
  rw [classMap_eq_terminalMap]

theorem terminal_filtered_signed_sum_eq (r : Setoid A) (es : List (A × A))
    (T : Setoid A → Prop) (weight : ℕ → ℝ) (F : (Quotient r → C) → ℝ) :
    (∑ c : Code A r es, if T (terminal c) then weight (rank c) * signedTerm F c else 0) =
      signedTerminalSum r es (fun t => if T t then
        weight (Nat.card (Quotient r) - Nat.card (Quotient t)) * terminalKernelMass r t F else 0) := by
  classical
  unfold signedTerminalSum
  apply Finset.sum_congr rfl
  intro c hc
  rw [signedTerm_eq_terminalKernelMass, rank_eq_actual_class_loss]
  dsimp only
  by_cases ht : T (terminal c) <;> simp only [ht, ite_true, ite_false] <;> ring

theorem terminal_filtered_signed_sum_perm {es fs : List (A × A)} (h : es.Perm fs)
    (r : Setoid A) (T : Setoid A → Prop) (weight : ℕ → ℝ)
    (F : (Quotient r → C) → ℝ) :
    (∑ c : Code A r es, if T (terminal c) then weight (rank c) * signedTerm F c else 0) =
      ∑ c : Code A r fs, if T (terminal c) then weight (rank c) * signedTerm F c else 0 := by
  rw [terminal_filtered_signed_sum_eq, terminal_filtered_signed_sum_eq]
  exact signedTerminalSum_perm h r _

theorem terminal_restricted_signed_sum_perm {es fs : List (A × A)} (h : es.Perm fs)
    (r : Setoid A) (T : Setoid A → Prop) (weight : ℕ → ℝ)
    (F : (Quotient r → C) → ℝ) :
    (∑ c : {c : Code A r es // T (terminal c)}, weight (rank c.val) * signedTerm F c.val) =
      ∑ c : {c : Code A r fs // T (terminal c)}, weight (rank c.val) * signedTerm F c.val := by
  classical
  have eq_es : (∑ c : Code A r es, if T (terminal c) then weight (rank c) * signedTerm F c else 0) =
      ∑ c : {c : Code A r es // T (terminal c)}, weight (rank c.val) * signedTerm F c.val := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun c => by simp) _
  have eq_fs : (∑ c : Code A r fs, if T (terminal c) then weight (rank c) * signedTerm F c else 0) =
      ∑ c : {c : Code A r fs // T (terminal c)}, weight (rank c.val) * signedTerm F c.val := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun c => by simp) _
  rw [← eq_es, ← eq_fs]
  exact terminal_filtered_signed_sum_perm h r T weight F
end EllipsoidFitting.Graph.FiniteCollision

end
