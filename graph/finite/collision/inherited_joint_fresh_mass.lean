import graph.finite.collision.untouched_append_mass_factor
import graph.finite.collision.untouched_quotient
import graph.finite.clean_endpoint_recovery

/-!
# Inherited joint fresh mass

This module collects the following parts, each in its own section:

- `retained_pair_list`
- `inherited_untouched_equiv`: The strict append module is imported only for its existing generic UntouchedFreshCode alias, oldFreshPrefixRestrictedEquiv and literal terminal-equality quotient helper. No suffix-family construction 
- `inherited_code_signed_factor`: Exact complete signed factorization on the derived inherited-order Code family, with an arbitrary LOWER-CODE-dependent old numerical kernel. The retained kernel need not be invariant under list permut
- `inherited_joint_signed_factor`: Exact coupled row/circle factorization through the two complete inherited-order Code inverses. The retained kernel can depend jointly on both actual lower Codes and both numerical label maps. No actua
- `inherited_support_transport`: Exact old collision support survives the genuine inherited-order Code inverse. This permits exact joint hit masks, not merely an upper bound on hits, to remain in the retained signed numerical kernel.
- `inherited_joint_fresh_mass`: Evaluate the complete fresh row/coordinate mass for arbitrary many units after the genuine coupled inherited-Code factorization. The old kernel retains both collision Codes and all coupled old numeric
-/

/-! ## `retained_pair_list` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A B J : Type} {r : Setoid A} {s : Setoid B}

/-- Both INITIAL endpoints are in the genuine retained summand. -/
def KeepRetainedPair (E : Quotient s ≃ Quotient r ⊕ J) (e : B × B) : Prop :=
  (∃ q : Quotient r, E (Quotient.mk s e.1) = Sum.inl q) ∧
    (∃ q : Quotient r, E (Quotient.mk s e.2) = Sum.inl q)

/-- The upper list is filtered in its actual inherited order. -/
noncomputable def retainedUpperPairs (E : Quotient s ≃ Quotient r ⊕ J)
    (ps : List (B × B)) : List (B × B) :=
  ps.filter (fun e => decide (KeepRetainedPair E e))

/-- A lower endpoint is a chosen representative of its ACTUAL old class.
There is no independent endpoint/ordering witness in this definition. -/
noncomputable def retainedPairPullback (E : Quotient s ≃ Quotient r ⊕ J)
    (e : B × B) : Option (A × A) :=
  match E (Quotient.mk s e.1), E (Quotient.mk s e.2) with
  | .inl q, .inl q' => some (Quotient.out q, Quotient.out q')
  | _, _ => none

noncomputable def retainedLowerPairs (E : Quotient s ≃ Quotient r ⊕ J)
    (ps : List (B × B)) : List (A × A) :=
  ps.filterMap (retainedPairPullback E)

/-- The actual retained list and its computed lower endpoints match in
exactly the SAME order, without any permutation of collision decisions. -/
theorem retainedPairs_match (E : Quotient s ≃ Quotient r ⊕ J)
    (ps : List (B × B)) :
    List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E))
      (retainedLowerPairs E ps) (retainedUpperPairs E ps) := by
  induction ps with
  | nil => exact .nil
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    cases hx : E (Quotient.mk s x) with
    | inl q =>
      cases hy : E (Quotient.mk s y) with
      | inl q' =>
        have he : embeddedEndpointsMatch (oldQuotientEmbedding E)
            (Quotient.out q, Quotient.out q') (x,y) := by
          constructor
          · change E.symm (.inl (Quotient.mk r (Quotient.out q))) = Quotient.mk s x
            apply E.injective
            rw [Equiv.apply_symm_apply, Quotient.out_eq, hx]
          · change E.symm (.inl (Quotient.mk r (Quotient.out q'))) = Quotient.mk s y
            apply E.injective
            rw [Equiv.apply_symm_apply, Quotient.out_eq, hy]
        simpa [retainedLowerPairs, retainedUpperPairs, retainedPairPullback,
          KeepRetainedPair, hx, hy] using List.Forall₂.cons he ih
      | inr j =>
        simpa [retainedLowerPairs, retainedUpperPairs, retainedPairPullback,
          KeepRetainedPair, hx, hy] using ih
    | inr j =>
      cases hy : E (Quotient.mk s y) with
      | inl q =>
        simpa [retainedLowerPairs, retainedUpperPairs, retainedPairPullback,
          KeepRetainedPair, hx, hy] using ih
      | inr k =>
        simpa [retainedLowerPairs, retainedUpperPairs, retainedPairPullback,
          KeepRetainedPair, hx, hy] using ih

/-- A pair removed by the actual filter has at least one initial fresh
endpoint. Both endpoints may be fresh; old/fresh is not assumed. -/
theorem not_keepRetainedPair_has_fresh (E : Quotient s ≃ Quotient r ⊕ J)
    {e : B × B} (he : ¬ KeepRetainedPair E e) :
    (∃ j : J, E (Quotient.mk s e.1) = Sum.inr j) ∨
      (∃ j : J, E (Quotient.mk s e.2) = Sum.inr j) := by
  cases hx : E (Quotient.mk s e.1) with
  | inl q =>
    cases hy : E (Quotient.mk s e.2) with
    | inl q' => exact False.elim (he ⟨⟨q,hx⟩,⟨q',hy⟩⟩)
    | inr j => exact Or.inr ⟨j,rfl⟩
  | inr j => exact Or.inl ⟨j,rfl⟩

/-- Actual fresh-singleton terminal separation suffices for every removed
pair with initially distinct endpoints, including distinct fresh/fresh. -/
theorem removedRetainedPair_terminal_separated (E : Quotient s ≃ Quotient r ⊕ J)
    {t : Setoid B} (ht : TerminalFreshSeparated E t) {e : B × B}
    (he : ¬ KeepRetainedPair E e) (hneq : ¬ s.r e.1 e.2) :
    ¬ t.r e.1 e.2 := by
  intro hrel
  rcases not_keepRetainedPair_has_fresh E he with hx | hy
  · exact hneq (ht e.1 e.2 hx hrel)
  · exact hneq (s.symm (ht e.2 e.1 hy (t.symm hrel)))

/-- This is the ONLY geometry input beyond the true quotient E: each
removed original forbidden pair has distinct INITIAL classes. An actual
source structural witness must derive it in the final specialization. -/
noncomputable def retainedCodeFilter (E : Quotient s ≃ Quotient r ⊕ J)
    (ps : List (B × B))
    (hneq : ∀ e ∈ ps, ¬ KeepRetainedPair E e → ¬ s.r e.1 e.2) :
    TerminalCodeEquiv s ps (retainedUpperPairs E ps) (TerminalFreshSeparated E) :=
  terminalCodeFilterEquiv s ps (KeepRetainedPair E) (TerminalFreshSeparated E)
    (fun _t ht e he hk => removedRetainedPair_terminal_separated E ht hk (hneq e he hk))

end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `inherited_untouched_equiv` -/

section

/-! The strict append module is imported only for its existing generic
UntouchedFreshCode alias, oldFreshPrefixRestrictedEquiv and literal
terminal-equality quotient helper. No suffix-family construction is used.
The actual ORIGINAL pair list is filtered in inherited order. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A B J : Type} {r : Setoid A} {s : Setoid B}

noncomputable def inheritedUntouchedInput (E : Quotient s ≃ Quotient r ⊕ J)
    (ps : List (B × B)) (c : UntouchedFreshCode E ps) :
    {c : Code B s ps // TerminalFreshSeparated E (terminal c)} :=
  ⟨c.val, (terminalFreshSeparated_iff_untouched E c.val).mpr c.property⟩

noncomputable def inheritedUntouchedPrefix (E : Quotient s ≃ Quotient r ⊕ J)
    (ps : List (B × B))
    (hneq : ∀ e ∈ ps, ¬ KeepRetainedPair E e → ¬ s.r e.1 e.2)
    (c : UntouchedFreshCode E ps) :
    {c : Code B s (retainedUpperPairs E ps) // TerminalFreshSeparated E (terminal c)} :=
  (retainedCodeFilter E ps hneq).equiv (inheritedUntouchedInput E ps c)

/-- The complete actual untouched family has a derived inverse to the
complete SAME-ORDER lower code family. No inverse or reconstruction
assumption is supplied. -/
noncomputable def inheritedUntouchedCodeEquiv (E : Quotient s ≃ Quotient r ⊕ J)
    (ps : List (B × B))
    (hneq : ∀ e ∈ ps, ¬ KeepRetainedPair E e → ¬ s.r e.1 e.2) :
    UntouchedFreshCode E ps ≃ Code A r (retainedLowerPairs E ps) :=
  (Equiv.subtypeEquivRight (fun c : Code B s ps =>
    (terminalFreshSeparated_iff_untouched E c).symm)).trans
      ((retainedCodeFilter E ps hneq).equiv.trans
        (oldFreshPrefixRestrictedEquiv E (retainedPairs_match E ps)))

/-- Exact actual retained code, not a permutation of arbitrary lists. -/
theorem inheritedUntouchedCodeEquiv_prefix (E : Quotient s ≃ Quotient r ⊕ J)
    (ps : List (B × B))
    (hneq : ∀ e ∈ ps, ¬ KeepRetainedPair E e → ¬ s.r e.1 e.2)
    (c : UntouchedFreshCode E ps) :
    (oldFreshCodeFamily E (retainedPairs_match E ps)).equiv
      (inheritedUntouchedCodeEquiv E ps hneq c) =
        (inheritedUntouchedPrefix E ps hneq c).val :=
  (oldFreshCodeFamily E (retainedPairs_match E ps)).equiv.apply_symm_apply _

/-- Rank equality is DERIVED only for this genuine terminal-separated
filter and its matched lower list; no arbitrary list-permutation rank
claim is made. -/
theorem inheritedUntouchedCodeEquiv_rank (E : Quotient s ≃ Quotient r ⊕ J)
    (ps : List (B × B))
    (hneq : ∀ e ∈ ps, ¬ KeepRetainedPair E e → ¬ s.r e.1 e.2)
    (c : UntouchedFreshCode E ps) :
    rank (inheritedUntouchedCodeEquiv E ps hneq c) = rank c.val := by
  have hd := (oldFreshCodeFamily E (retainedPairs_match E ps)).rank_eq
    (inheritedUntouchedCodeEquiv E ps hneq c)
  rw [inheritedUntouchedCodeEquiv_prefix] at hd
  exact hd.symm.trans ((retainedCodeFilter E ps hneq).rank_eq
    (inheritedUntouchedInput E ps c))

/-- The retained-family terminal is literally the ORIGINAL upper terminal. -/
theorem inheritedUntouched_terminal_eq (E : Quotient s ≃ Quotient r ⊕ J)
    (ps : List (B × B))
    (hneq : ∀ e ∈ ps, ¬ KeepRetainedPair E e → ¬ s.r e.1 e.2)
    (c : UntouchedFreshCode E ps) :
    terminal ((oldFreshCodeFamily E (retainedPairs_match E ps)).equiv
      (inheritedUntouchedCodeEquiv E ps hneq c)) = terminal c.val :=
  (congrArg terminal (inheritedUntouchedCodeEquiv_prefix E ps hneq c)).trans
    ((retainedCodeFilter E ps hneq).terminal_eq (inheritedUntouchedInput E ps c))

/-- The upper terminal splits into the ACTUAL computed lower-code
terminal and precisely the original fresh tags. -/
noncomputable def inheritedUntouchedTerminalQuotientEquiv
    (E : Quotient s ≃ Quotient r ⊕ J) (ps : List (B × B))
    (hneq : ∀ e ∈ ps, ¬ KeepRetainedPair E e → ¬ s.r e.1 e.2)
    (c : UntouchedFreshCode E ps) :
    Quotient (terminal c.val) ≃
      Quotient (terminal (inheritedUntouchedCodeEquiv E ps hneq c)) ⊕ J :=
  (setoidEqQuotientEquiv (inheritedUntouched_terminal_eq E ps hneq c).symm).trans
    (oldFreshTerminalQuotientEquiv E (retainedPairs_match E ps)
      (inheritedUntouchedCodeEquiv E ps hneq c))

theorem inheritedUntouchedTerminalQuotientEquiv_old
    (E : Quotient s ≃ Quotient r ⊕ J) (ps : List (B × B))
    (hneq : ∀ e ∈ ps, ¬ KeepRetainedPair E e → ¬ s.r e.1 e.2)
    (c : UntouchedFreshCode E ps) (q : Quotient r) :
    inheritedUntouchedTerminalQuotientEquiv E ps hneq c
      (classMap c.val (E.symm (.inl q))) =
        Sum.inl (classMap (inheritedUntouchedCodeEquiv E ps hneq c) q) := by
  unfold inheritedUntouchedTerminalQuotientEquiv
  rw [Equiv.trans_apply, terminalEqQuotient_classMap,
    oldFreshTerminalQuotientEquiv_old]

theorem inheritedUntouchedTerminalQuotientEquiv_fresh
    (E : Quotient s ≃ Quotient r ⊕ J) (ps : List (B × B))
    (hneq : ∀ e ∈ ps, ¬ KeepRetainedPair E e → ¬ s.r e.1 e.2)
    (c : UntouchedFreshCode E ps) (j : J) :
    inheritedUntouchedTerminalQuotientEquiv E ps hneq c
      (classMap c.val (E.symm (.inr j))) = Sum.inr j := by
  unfold inheritedUntouchedTerminalQuotientEquiv
  rw [Equiv.trans_apply, terminalEqQuotient_classMap,
    oldFreshTerminalQuotientEquiv_fresh]

noncomputable def inheritedUntouchedTerminalLabelsEquiv
    (E : Quotient s ≃ Quotient r ⊕ J) (ps : List (B × B))
    (hneq : ∀ e ∈ ps, ¬ KeepRetainedPair E e → ¬ s.r e.1 e.2)
    (c : UntouchedFreshCode E ps) (C : Type) :
    (Quotient (terminal c.val) → C) ≃
      (Quotient (terminal (inheritedUntouchedCodeEquiv E ps hneq c)) → C) × (J → C) :=
  (Equiv.arrowCongr (inheritedUntouchedTerminalQuotientEquiv E ps hneq c)
    (Equiv.refl C)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem inheritedUntouchedTerminalLabelsEquiv_old {C : Type}
    (E : Quotient s ≃ Quotient r ⊕ J) (ps : List (B × B))
    (hneq : ∀ e ∈ ps, ¬ KeepRetainedPair E e → ¬ s.r e.1 e.2)
    (c : UntouchedFreshCode E ps) (f : Quotient (terminal c.val) → C) (q : Quotient r) :
    (inheritedUntouchedTerminalLabelsEquiv E ps hneq c C f).1
      (classMap (inheritedUntouchedCodeEquiv E ps hneq c) q) =
        f (classMap c.val (E.symm (.inl q))) := by
  change f ((inheritedUntouchedTerminalQuotientEquiv E ps hneq c).symm
    (.inl (classMap (inheritedUntouchedCodeEquiv E ps hneq c) q))) = _
  apply congrArg f
  apply (inheritedUntouchedTerminalQuotientEquiv E ps hneq c).injective
  rw [Equiv.apply_symm_apply, inheritedUntouchedTerminalQuotientEquiv_old]

theorem inheritedUntouchedTerminalLabelsEquiv_fresh {C : Type}
    (E : Quotient s ≃ Quotient r ⊕ J) (ps : List (B × B))
    (hneq : ∀ e ∈ ps, ¬ KeepRetainedPair E e → ¬ s.r e.1 e.2)
    (c : UntouchedFreshCode E ps) (f : Quotient (terminal c.val) → C) (j : J) :
    (inheritedUntouchedTerminalLabelsEquiv E ps hneq c C f).2 j =
      f (classMap c.val (E.symm (.inr j))) := by
  change f ((inheritedUntouchedTerminalQuotientEquiv E ps hneq c).symm (.inr j)) = _
  apply congrArg f
  apply (inheritedUntouchedTerminalQuotientEquiv E ps hneq c).injective
  rw [Equiv.apply_symm_apply, inheritedUntouchedTerminalQuotientEquiv_fresh]
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `inherited_code_signed_factor` -/

section

/-! Exact complete signed factorization on the derived inherited-order
Code family, with an arbitrary LOWER-CODE-dependent old numerical kernel.
The retained kernel need not be invariant under list permutations. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A B J C : Type} {r : Setoid A} {s : Setoid B}
variable [Finite A] [Finite B] [Fintype J] [Fintype C]
noncomputable local instance inheritedCodeOldQuotientFintype (r : Setoid A) :
    Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance inheritedCodeUpperQuotientFintype (s : Setoid B) :
    Fintype (Quotient s) := Fintype.ofFinite _

/-- This exact factor retains the actual computed lower Code in K.
It does not replace K by an unweighted cardinality or F=1 mass. -/
theorem signedTerm_inheritedUntouched_codeKernel
    (E : Quotient s ≃ Quotient r ⊕ J) (ps : List (B × B))
    (hneq : ∀ e ∈ ps, ¬ KeepRetainedPair E e → ¬ s.r e.1 e.2)
    (K : Code A r (retainedLowerPairs E ps) → (Quotient r → C) → ℝ)
    (G : (J → C) → ℝ) (c : UntouchedFreshCode E ps) :
    signedTerm (oldFreshSplitKernel E (K (inheritedUntouchedCodeEquiv E ps hneq c)) G) c.val =
      signedTerm (K (inheritedUntouchedCodeEquiv E ps hneq c))
        (inheritedUntouchedCodeEquiv E ps hneq c) * ∑ g : J → C, G g := by
  have hl :
      (∑ f : Quotient (terminal c.val) → C,
        oldFreshSplitKernel E (K (inheritedUntouchedCodeEquiv E ps hneq c)) G
          (f ∘ classMap c.val)) =
      (∑ f : Quotient (terminal (inheritedUntouchedCodeEquiv E ps hneq c)) → C,
        K (inheritedUntouchedCodeEquiv E ps hneq c)
          (f ∘ classMap (inheritedUntouchedCodeEquiv E ps hneq c))) * ∑ g : J → C, G g := by
    calc
      _ = ∑ z : (Quotient (terminal (inheritedUntouchedCodeEquiv E ps hneq c)) → C) × (J → C),
          K (inheritedUntouchedCodeEquiv E ps hneq c)
            (z.1 ∘ classMap (inheritedUntouchedCodeEquiv E ps hneq c)) * G z.2 := by
        apply Fintype.sum_equiv (inheritedUntouchedTerminalLabelsEquiv E ps hneq c C)
        intro f
        unfold oldFreshSplitKernel
        congr 1
        · apply congrArg (K (inheritedUntouchedCodeEquiv E ps hneq c))
          funext q
          exact (inheritedUntouchedTerminalLabelsEquiv_old E ps hneq c f q).symm
        · apply congrArg G
          funext j
          exact (inheritedUntouchedTerminalLabelsEquiv_fresh E ps hneq c f j).symm
      _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  change (-1 : ℝ) ^ rank c.val *
      (∑ f : Quotient (terminal c.val) → C,
        oldFreshSplitKernel E (K (inheritedUntouchedCodeEquiv E ps hneq c)) G
          (f ∘ classMap c.val)) =
    ((-1 : ℝ) ^ rank (inheritedUntouchedCodeEquiv E ps hneq c) *
      (∑ f : Quotient (terminal (inheritedUntouchedCodeEquiv E ps hneq c)) → C,
        K (inheritedUntouchedCodeEquiv E ps hneq c)
          (f ∘ classMap (inheritedUntouchedCodeEquiv E ps hneq c)))) * ∑ g : J → C, G g
  rw [hl, ← inheritedUntouchedCodeEquiv_rank E ps hneq c]
  ring

/-- Complete signed family identity before absolute value, including
arbitrary dependence on the retained collision Code. -/
theorem sum_signedTerm_inheritedUntouched_codeKernel
    (E : Quotient s ≃ Quotient r ⊕ J) (ps : List (B × B))
    (hneq : ∀ e ∈ ps, ¬ KeepRetainedPair E e → ¬ s.r e.1 e.2)
    (K : Code A r (retainedLowerPairs E ps) → (Quotient r → C) → ℝ)
    (G : (J → C) → ℝ) :
    (∑ c : UntouchedFreshCode E ps,
      signedTerm (oldFreshSplitKernel E (K (inheritedUntouchedCodeEquiv E ps hneq c)) G) c.val) =
      (∑ d : Code A r (retainedLowerPairs E ps), signedTerm (K d) d) * ∑ g : J → C, G g := by
  calc
    _ = ∑ c : UntouchedFreshCode E ps,
        signedTerm (K (inheritedUntouchedCodeEquiv E ps hneq c))
          (inheritedUntouchedCodeEquiv E ps hneq c) * ∑ g : J → C, G g := by
      apply Finset.sum_congr rfl
      intro c _
      exact signedTerm_inheritedUntouched_codeKernel E ps hneq K G c
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      exact (inheritedUntouchedCodeEquiv E ps hneq).sum_comp (fun d => signedTerm (K d) d)

theorem sum_signedTerm_inheritedUntouched_codeKernel_eval
    (E : Quotient s ≃ Quotient r ⊕ J) (ps : List (B × B))
    (hneq : ∀ e ∈ ps, ¬ KeepRetainedPair E e → ¬ s.r e.1 e.2)
    (K : Code A r (retainedLowerPairs E ps) → (Quotient r → C) → ℝ)
    (G : (J → C) → ℝ) (a : ℝ) (hG : (∑ g : J → C, G g) = a) :
    (∑ c : UntouchedFreshCode E ps,
      signedTerm (oldFreshSplitKernel E (K (inheritedUntouchedCodeEquiv E ps hneq c)) G) c.val) =
      (∑ d : Code A r (retainedLowerPairs E ps), signedTerm (K d) d) * a := by
  rw [sum_signedTerm_inheritedUntouched_codeKernel E ps hneq K G, hG]
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `inherited_joint_signed_factor` -/

section

/-! Exact coupled row/circle factorization through the two complete
inherited-order Code inverses. The retained kernel can depend jointly
on both actual lower Codes and both numerical label maps. No actual
source-response kernel is assumed to have this form. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision

section Scalar
variable {A C : Type} [Finite A] [Fintype C]
noncomputable local instance inheritedJointScalarQuotientFintype (r : Setoid A) :
    Fintype (Quotient r) := Fintype.ofFinite _

theorem signedTerm_mul_right {r : Setoid A} {es : List (A × A)}
    (F : (Quotient r → C) → ℝ) (c : Code A r es) (a : ℝ) :
    signedTerm (fun f => F f * a) c = signedTerm F c * a := by
  unfold signedTerm
  rw [← Finset.sum_mul]
  ring
end Scalar

section Joint
variable {AR BR AC BC JR JC CR CC : Type}
variable [Finite AR] [Finite BR] [Finite AC] [Finite BC]
variable [Fintype JR] [Fintype JC] [Fintype CR] [Fintype CC]
variable {rR : Setoid AR} {sR : Setoid BR} {rC : Setoid AC} {sC : Setoid BC}
noncomputable local instance inheritedJointOldRowFintype (r : Setoid AR) :
    Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance inheritedJointNewRowFintype (r : Setoid BR) :
    Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance inheritedJointOldCircleFintype (r : Setoid AC) :
    Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance inheritedJointNewCircleFintype (r : Setoid BC) :
    Fintype (Quotient r) := Fintype.ofFinite _

def jointOldFreshKernel (ER : Quotient sR ≃ Quotient rR ⊕ JR)
    (EC : Quotient sC ≃ Quotient rC ⊕ JC)
    (F : (Quotient rR → CR) → (Quotient rC → CC) → ℝ)
    (GR : (JR → CR) → ℝ) (GC : (JC → CC) → ℝ)
    (f : Quotient sR → CR) (g : Quotient sC → CC) : ℝ :=
  F (fun q => f (ER.symm (.inl q))) (fun q => g (EC.symm (.inl q))) *
    GR (fun j => f (ER.symm (.inr j))) * GC (fun j => g (EC.symm (.inr j)))

theorem jointSignedTerm_eq_nested {es : List (AR × AR)} {fs : List (AC × AC)}
    (F : (Quotient rR → CR) → (Quotient rC → CC) → ℝ)
    (c : Code AR rR es) (e : Code AC rC fs) :
    jointSignedTerm F c e = signedTerm (fun f => signedTerm (F f) e) c := by
  unfold jointSignedTerm signedTerm
  rw [Finset.mul_sum]

theorem jointSignedTerm_inheritedUntouched_splitKernel
    (ER : Quotient sR ≃ Quotient rR ⊕ JR) (EC : Quotient sC ≃ Quotient rC ⊕ JC)
    (rs : List (BR × BR)) (cs : List (BC × BC))
    (hr : ∀ e ∈ rs, ¬ KeepRetainedPair ER e → ¬ sR.r e.1 e.2)
    (hc : ∀ e ∈ cs, ¬ KeepRetainedPair EC e → ¬ sC.r e.1 e.2)
    (F : (Quotient rR → CR) → (Quotient rC → CC) → ℝ)
    (GR : (JR → CR) → ℝ) (GC : (JC → CC) → ℝ)
    (c : UntouchedFreshCode ER rs) (e : UntouchedFreshCode EC cs) :
    jointSignedTerm (jointOldFreshKernel ER EC F GR GC) c.val e.val =
      jointSignedTerm F (inheritedUntouchedCodeEquiv ER rs hr c)
        (inheritedUntouchedCodeEquiv EC cs hc e) * (∑ f : JR → CR, GR f) * (∑ g : JC → CC, GC g) := by
  let dc := inheritedUntouchedCodeEquiv EC cs hc e
  have hcircle (f : Quotient sR → CR) :
      signedTerm (jointOldFreshKernel ER EC F GR GC f) e.val =
        signedTerm (F (fun q => f (ER.symm (.inl q)))) dc *
          GR (fun j => f (ER.symm (.inr j))) * (∑ g : JC → CC, GC g) := by
    change signedTerm (oldFreshSplitKernel EC
      (fun q => F (fun z => f (ER.symm (.inl z))) q * GR (fun j => f (ER.symm (.inr j)))) GC) e.val = _
    rw [signedTerm_inheritedUntouched_codeKernel EC cs hc
      (fun _ q => F (fun z => f (ER.symm (.inl z))) q * GR (fun j => f (ER.symm (.inr j)))) GC e]
    rw [signedTerm_mul_right]
  rw [jointSignedTerm_eq_nested]
  calc
    _ = signedTerm (fun f => signedTerm (F (fun q => f (ER.symm (.inl q)))) dc *
        GR (fun j => f (ER.symm (.inr j))) * (∑ g : JC → CC, GC g)) c.val := by
      apply congrArg (fun K => signedTerm K c.val)
      funext f
      exact hcircle f
    _ = signedTerm (oldFreshSplitKernel ER (fun f => signedTerm (F f) dc) GR) c.val *
        (∑ g : JC → CC, GC g) := by
      rw [signedTerm_mul_right]
      rfl
    _ = (signedTerm (fun f => signedTerm (F f) dc) (inheritedUntouchedCodeEquiv ER rs hr c) *
        (∑ f : JR → CR, GR f)) * (∑ g : JC → CC, GC g) := by
      rw [signedTerm_inheritedUntouched_codeKernel ER rs hr (fun _ f => signedTerm (F f) dc) GR c]
    _ = _ := by rw [← jointSignedTerm_eq_nested]

theorem sum_jointSignedTerm_inheritedUntouched_codeKernel
    (ER : Quotient sR ≃ Quotient rR ⊕ JR) (EC : Quotient sC ≃ Quotient rC ⊕ JC)
    (rs : List (BR × BR)) (cs : List (BC × BC))
    (hr : ∀ e ∈ rs, ¬ KeepRetainedPair ER e → ¬ sR.r e.1 e.2)
    (hc : ∀ e ∈ cs, ¬ KeepRetainedPair EC e → ¬ sC.r e.1 e.2)
    (K : Code AR rR (retainedLowerPairs ER rs) → Code AC rC (retainedLowerPairs EC cs) →
      (Quotient rR → CR) → (Quotient rC → CC) → ℝ)
    (GR : (JR → CR) → ℝ) (GC : (JC → CC) → ℝ) :
    (∑ c : UntouchedFreshCode ER rs, ∑ e : UntouchedFreshCode EC cs,
      jointSignedTerm (jointOldFreshKernel ER EC
        (K (inheritedUntouchedCodeEquiv ER rs hr c) (inheritedUntouchedCodeEquiv EC cs hc e)) GR GC)
        c.val e.val) =
      (∑ c : Code AR rR (retainedLowerPairs ER rs), ∑ e : Code AC rC (retainedLowerPairs EC cs),
        jointSignedTerm (K c e) c e) * (∑ f : JR → CR, GR f) * (∑ g : JC → CC, GC g) := by
  calc
    _ = ∑ c : UntouchedFreshCode ER rs, ∑ e : UntouchedFreshCode EC cs,
        jointSignedTerm (K (inheritedUntouchedCodeEquiv ER rs hr c)
          (inheritedUntouchedCodeEquiv EC cs hc e)) (inheritedUntouchedCodeEquiv ER rs hr c)
          (inheritedUntouchedCodeEquiv EC cs hc e) * (∑ f : JR → CR, GR f) * (∑ g : JC → CC, GC g) := by
      apply Finset.sum_congr rfl
      intro c hcm
      apply Finset.sum_congr rfl
      intro e hem
      exact jointSignedTerm_inheritedUntouched_splitKernel ER EC rs cs hr hc _ GR GC c e
    _ = _ := by
      simp only [← Finset.sum_mul]
      congr 2
      apply Fintype.sum_equiv (inheritedUntouchedCodeEquiv ER rs hr)
      intro c
      exact (inheritedUntouchedCodeEquiv EC cs hc).sum_comp (fun e =>
        jointSignedTerm (K (inheritedUntouchedCodeEquiv ER rs hr c) e)
          (inheritedUntouchedCodeEquiv ER rs hr c) e)
end Joint
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `inherited_support_transport` -/

section

/-! Exact old collision support survives the genuine inherited-order
Code inverse. This permits exact joint hit masks, not merely an upper
bound on hits, to remain in the retained signed numerical kernel. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A B J : Type} {r : Setoid A} {s : Setoid B}

theorem inheritedUntouched_support_old_iff
    (E : Quotient s ≃ Quotient r ⊕ J) (ps : List (B × B))
    (hn : ∀ e ∈ ps, ¬ KeepRetainedPair E e → ¬ s.r e.1 e.2)
    (c : UntouchedFreshCode E ps) (q : Quotient r) :
    q ∈ support (inheritedUntouchedCodeEquiv E ps hn c) ↔ E.symm (.inl q) ∈ support c.val := by
  let d := inheritedUntouchedCodeEquiv E ps hn c
  let Z := inheritedUntouchedTerminalQuotientEquiv E ps hn c
  have hold (q : Quotient r) : Z (classMap c.val (E.symm (.inl q))) = .inl (classMap d q) :=
    inheritedUntouchedTerminalQuotientEquiv_old E ps hn c q
  have hfresh (j : J) : Z (classMap c.val (E.symm (.inr j))) = .inr j :=
    inheritedUntouchedTerminalQuotientEquiv_fresh E ps hn c j
  constructor
  · intro hq
    obtain ⟨q',hne,he⟩ := (mem_support_iff_nontrivial_terminal_fiber d q).mp hq
    apply (mem_support_iff_nontrivial_terminal_fiber c.val _).mpr
    refine ⟨E.symm (.inl q'),?_,?_⟩
    · intro heq
      exact hne (Sum.inl.inj (E.symm.injective heq))
    · apply Z.injective
      rw [hold, hold, he]
  · intro hq
    obtain ⟨p,hne,he⟩ := (mem_support_iff_nontrivial_terminal_fiber c.val _).mp hq
    rcases hp : E p with q' | j
    · have hp' : p = E.symm (.inl q') := by
        apply E.injective
        rw [Equiv.apply_symm_apply]
        exact hp
      rw [hp'] at hne he
      apply (mem_support_iff_nontrivial_terminal_fiber d q).mpr
      refine ⟨q',?_,?_⟩
      · intro h
        apply hne
        rw [h]
      · have hz := congrArg Z he
        rw [hold,hold] at hz
        exact Sum.inl.inj hz
    · have hp' : p = E.symm (.inr j) := by
        apply E.injective
        rw [Equiv.apply_symm_apply]
        exact hp
      rw [hp'] at he
      have hz := congrArg Z he
      rw [hold,hfresh] at hz
      cases hz
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `inherited_joint_fresh_mass` -/

section

/-! Evaluate the complete fresh row/coordinate mass for arbitrary many
units after the genuine coupled inherited-Code factorization. The old
kernel retains both collision Codes and all coupled old numerical labels. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
variable {AR BR AC BC U : Type}
variable [Finite AR] [Finite BR] [Finite AC] [Finite BC]
variable [Fintype U]
variable {rR : Setoid AR} {sR : Setoid BR} {rC : Setoid AC} {sC : Setoid BC}

theorem sum_jointSignedTerm_inheritedUntouched_freshUnitMass
    (ER : Quotient sR ≃ Quotient rR ⊕ U) (EC : Quotient sC ≃ Quotient rC ⊕ (U × Fin 2))
    (rs : List (BR × BR)) (cs : List (BC × BC))
    (hr : ∀ e ∈ rs, ¬ KeepRetainedPair ER e → ¬ sR.r e.1 e.2)
    (hc : ∀ e ∈ cs, ¬ KeepRetainedPair EC e → ¬ sC.r e.1 e.2) (d m : ℕ)
    (K : Code AR rR (retainedLowerPairs ER rs) → Code AC rC (retainedLowerPairs EC cs) →
      (Quotient rR → Fin m) → (Quotient rC → Fin d) → ℝ) :
    (∑ c : UntouchedFreshCode ER rs, ∑ e : UntouchedFreshCode EC cs,
      jointSignedTerm (jointOldFreshKernel ER EC
        (K (inheritedUntouchedCodeEquiv ER rs hr c) (inheritedUntouchedCodeEquiv EC cs hc e))
        (fun _ : U → Fin m => 1)
        (fun g : U × Fin 2 → Fin d => if FreshUnitProper g then 1 else 0)) c.val e.val) =
      (∑ c : Code AR rR (retainedLowerPairs ER rs), ∑ e : Code AC rC (retainedLowerPairs EC cs),
        jointSignedTerm (K c e) c e) * ((m : ℝ) * (d.descFactorial 2 : ℝ))^Fintype.card U := by
  have hR := @freshUnitRow_constant_sum U _ m (Classical.decEq U) (1 : ℝ)
  have hC := @freshUnitProper_constant_sum U _ d (Classical.decEq (U × Fin 2)) (1 : ℝ)
  simp only [mul_one] at hR hC
  have he := sum_jointSignedTerm_inheritedUntouched_codeKernel ER EC rs cs hr hc K
    (fun _ : U → Fin m => (1 : ℝ))
    (fun g : U × Fin 2 → Fin d => if FreshUnitProper g then (1 : ℝ) else 0)
  rw [hR,hC] at he
  rw [he,mul_pow]
  ring
end EllipsoidFitting.Graph.FiniteCollision

end
