import graph.finite.collision.code_embedding_family
import graph.finite.collision.untouched_quotient
import graph.finite.collision.terminal_kernel_order

/-!
# Untouched append mass factor

This module collects the following parts, each in its own section:

- `old_fresh_code_family`: A complete lower collision-code family with truly isolated fresh upper classes. The terminal quotient is the ACTUAL lower-code terminal plus fresh tags, not an unspecified retained coalescence.
- `old_fresh_terminal_labels`: Full numerical label functions on the ACTUAL matched lower code, with every isolated fresh tag separate and both original class maps computed literally. No source injection or signed weight is dropped
- `untouched_append_separation`: True fresh-support avoidance is a predicate of the actual terminal partition. A suffix whose pairs each join an old and a fresh initial class is therefore terminal-separated on the complete untouched 
- `untouched_append_equiv`: The COMPLETE actual upper Code family with untouched fresh classes has a computed inverse onto the actual lower Code family. The literal old prefix is matched in order; appended old/fresh constraints 
- `untouched_append_signed_factor`: Exact signed numerical factorization on the COMPLETE genuine untouched family. The kernel explicitly retains an arbitrary signed old-label function and a fresh-label function. Actual source adapters m
- `untouched_append_mass_factor`: Pre-evaluated fresh masses keep scalar substitution inside the generic quotient theorem, avoiding repeated elaboration of large actual source quotient charts. The complete signed family and literal nu
-/

/-! ## `old_fresh_code_family` -/

section

/-! A complete lower collision-code family with truly isolated fresh
upper classes. The terminal quotient is the ACTUAL lower-code terminal
plus fresh tags, not an unspecified retained coalescence. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A B J : Type} {r : Setoid A} {s : Setoid B}

noncomputable def oldQuotientEmbedding (E : Quotient s≃Quotient r⊕J) : Quotient r↪Quotient s where
  toFun:=fun q=>E.symm (.inl q)
  inj':=fun _q _q' h=>Sum.inl.inj (E.symm.injective h)

noncomputable def oldFreshCodeFamily (E : Quotient s≃Quotient r⊕J)
    {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs) :
    CodeEmbeddingFamily r s (oldQuotientEmbedding E) es fs:=
  codeEmbeddingFamily r s (oldQuotientEmbedding E) es fs hm

private theorem endpointList_old {V W : Type*} {R : V→ W→ Prop} {es : List V} {fs : List W}
    (h : List.Forall₂ R es fs) : ∀f∈fs,∃e,R e f:=by
  induction h with
  | nil=>intro f hf;cases hf
  | @cons e f es fs he ht ih=>
    intro a ha
    rcases List.mem_cons.mp ha with h|h
    · subst a;exact ⟨e,he⟩
    · exact ih a h

theorem oldFreshCodeFamily_untouched (E : Quotient s≃Quotient r⊕J)
    {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (c : Code B s fs) (j : J) : E.symm (.inr j)∉support c:=by
  intro h
  obtain ⟨i,hi,hq|hq⟩:=(mem_support_iff_selected_endpoint c _).mp h
  · obtain ⟨e,he⟩:=endpointList_old hm (fs.get i) (List.get_mem _ _)
    have hh : (Sum.inr j : Quotient r⊕J)=.inl (Quotient.mk r e.1):=
      E.symm.injective (hq.trans he.1.symm)
    cases hh
  · obtain ⟨e,he⟩:=endpointList_old hm (fs.get i) (List.get_mem _ _)
    have hh : (Sum.inr j : Quotient r⊕J)=.inl (Quotient.mk r e.2):=
      E.symm.injective (hq.trans he.2.symm)
    cases hh

theorem classMap_surjective {es : List (A×A)} (c : Code A r es) : Function.Surjective (classMap c):=by
  intro q
  induction q using Quotient.inductionOn with
  | h a=>exact ⟨Quotient.mk r a,classMap_mk c a⟩

theorem oldFresh_retainedSetoid_eq (E : Quotient s≃Quotient r⊕J)
    {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (c : Code A r es) :
    untouchedRetainedSetoid ((oldFreshCodeFamily E hm).equiv c) E=Setoid.ker (classMap c):=by
  let D:=oldFreshCodeFamily E hm
  apply Setoid.ext
  intro q q'
  constructor
  · intro h
    apply (D.terminalEmbedding c).injective
    rw [D.classMap_natural,D.classMap_natural]
    exact h
  · intro h
    have hh:=congrArg (D.terminalEmbedding c) h
    rw [D.classMap_natural,D.classMap_natural] at hh
    exact hh

noncomputable def oldFreshRetainedTerminalEquiv (E : Quotient s≃Quotient r⊕J)
    {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (c : Code A r es) :
    Quotient (untouchedRetainedSetoid ((oldFreshCodeFamily E hm).equiv c) E)≃Quotient (terminal c):=
  (setoidEqQuotientEquiv (oldFresh_retainedSetoid_eq E hm c)).trans
    (kernelQuotientEquiv (classMap c) (classMap_surjective c))

theorem oldFreshRetainedTerminalEquiv_mk (E : Quotient s≃Quotient r⊕J)
    {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (c : Code A r es) (q : Quotient r) :
    oldFreshRetainedTerminalEquiv E hm c (Quotient.mk _ q)=classMap c q:=by
  change kernelQuotientEquiv (classMap c) (classMap_surjective c)
    (setoidEqQuotientEquiv (oldFresh_retainedSetoid_eq E hm c) (Quotient.mk _ q))=_
  rw [setoidEqQuotientEquiv_mk]
  rfl

noncomputable def oldFreshTerminalQuotientEquiv (E : Quotient s≃Quotient r⊕J)
    {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (c : Code A r es) :
    Quotient (terminal ((oldFreshCodeFamily E hm).equiv c))≃Quotient (terminal c)⊕J:=
  (untouchedTerminalQuotientEquiv ((oldFreshCodeFamily E hm).equiv c) E
    (oldFreshCodeFamily_untouched E hm _)).trans
      (Equiv.sumCongr (oldFreshRetainedTerminalEquiv E hm c) (Equiv.refl J))

theorem oldFreshTerminalQuotientEquiv_old (E : Quotient s≃Quotient r⊕J)
    {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (c : Code A r es) (q : Quotient r) :
    oldFreshTerminalQuotientEquiv E hm c
      (classMap ((oldFreshCodeFamily E hm).equiv c) (E.symm (.inl q)))=.inl (classMap c q):=by
  unfold oldFreshTerminalQuotientEquiv
  rw [Equiv.trans_apply,untouchedTerminalQuotientEquiv_old]
  change Sum.inl (oldFreshRetainedTerminalEquiv E hm c (Quotient.mk _ q))=_
  rw [oldFreshRetainedTerminalEquiv_mk]

theorem oldFreshTerminalQuotientEquiv_fresh (E : Quotient s≃Quotient r⊕J)
    {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (c : Code A r es) (j : J) :
    oldFreshTerminalQuotientEquiv E hm c
      (classMap ((oldFreshCodeFamily E hm).equiv c) (E.symm (.inr j)))=.inr j:=by
  unfold oldFreshTerminalQuotientEquiv
  rw [Equiv.trans_apply,untouchedTerminalQuotientEquiv_fresh]
  rfl

end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `old_fresh_terminal_labels` -/

section

/-! Full numerical label functions on the ACTUAL matched lower code,
with every isolated fresh tag separate and both original class maps
computed literally. No source injection or signed weight is dropped. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A B J C : Type} {r : Setoid A} {s : Setoid B}

noncomputable def oldFreshTerminalLabelsEquiv (E : Quotient s≃Quotient r⊕J)
    {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (c : Code A r es) (C : Type) :
    (Quotient (terminal ((oldFreshCodeFamily E hm).equiv c))→ C)≃
      (Quotient (terminal c)→ C)×(J→ C):=
  (Equiv.arrowCongr (oldFreshTerminalQuotientEquiv E hm c) (Equiv.refl C)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem oldFreshTerminalLabelsEquiv_old (E : Quotient s≃Quotient r⊕J)
    {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (c : Code A r es) (f : Quotient (terminal ((oldFreshCodeFamily E hm).equiv c))→ C)
    (q : Quotient r) :
    (oldFreshTerminalLabelsEquiv E hm c C f).1 (classMap c q)=
      f (classMap ((oldFreshCodeFamily E hm).equiv c) (E.symm (.inl q))):=by
  change f ((oldFreshTerminalQuotientEquiv E hm c).symm (.inl (classMap c q)))=_
  apply congrArg f
  apply (oldFreshTerminalQuotientEquiv E hm c).injective
  rw [Equiv.apply_symm_apply,oldFreshTerminalQuotientEquiv_old]

theorem oldFreshTerminalLabelsEquiv_fresh (E : Quotient s≃Quotient r⊕J)
    {es : List (A×A)} {fs : List (B×B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (c : Code A r es) (f : Quotient (terminal ((oldFreshCodeFamily E hm).equiv c))→ C)
    (j : J) :
    (oldFreshTerminalLabelsEquiv E hm c C f).2 j=
      f (classMap ((oldFreshCodeFamily E hm).equiv c) (E.symm (.inr j))):=by
  change f ((oldFreshTerminalQuotientEquiv E hm c).symm (.inr j))=_
  apply congrArg f
  apply (oldFreshTerminalQuotientEquiv E hm c).injective
  rw [Equiv.apply_symm_apply,oldFreshTerminalQuotientEquiv_fresh]

end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `untouched_append_separation` -/

section

/-! True fresh-support avoidance is a predicate of the actual terminal
partition. A suffix whose pairs each join an old and a fresh initial
class is therefore terminal-separated on the complete untouched family,
and can be erased with a proved Code inverse even after earlier merges. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A B J : Type} {r : Setoid A} {s : Setoid B}

 def TerminalFreshSeparated (E : Quotient s ≃ Quotient r ⊕ J) (t : Setoid B) : Prop :=
  ∀ a b : B, (∃ j : J, E (Quotient.mk s a) = Sum.inr j) → t.r a b → s.r a b

 theorem terminalFreshSeparated_iff_untouched (E : Quotient s ≃ Quotient r ⊕ J)
    {fs : List (B × B)} (c : Code B s fs) :
    TerminalFreshSeparated E (terminal c) ↔ ∀ j : J, E.symm (.inr j) ∉ support c := by
  constructor
  · intro h j
    obtain ⟨a, ha⟩ := Quotient.exists_rep (E.symm (.inr j))
    have hf : ∃ j : J, E (Quotient.mk s a) = Sum.inr j := by
      exact ⟨j, by rw [ha, Equiv.apply_symm_apply]⟩
    have ho : Quotient.mk s a ∉ support c :=
      (mk_not_mem_support_iff c a).mpr (fun b hb => h a b hf hb)
    simpa only [ha] using ho
  · intro h a b hf hab
    obtain ⟨j, hj⟩ := hf
    have ha : Quotient.mk s a = E.symm (.inr j) := by
      apply E.injective
      rw [Equiv.apply_symm_apply]
      exact hj
    have ho : Quotient.mk s a ∉ support c := by rw [ha]; exact h j
    exact (mk_not_mem_support_iff c a).mp ho b hab

 def MixedOldFresh (E : Quotient s ≃ Quotient r ⊕ J) (e : B × B) : Prop :=
  (∃ q : Quotient r, ∃ j : J,
    E (Quotient.mk s e.1) = Sum.inl q ∧ E (Quotient.mk s e.2) = Sum.inr j) ∨
  (∃ j : J, ∃ q : Quotient r,
    E (Quotient.mk s e.1) = Sum.inr j ∧ E (Quotient.mk s e.2) = Sum.inl q)

 theorem mixedOldFresh_terminal_separated (E : Quotient s ≃ Quotient r ⊕ J)
    {t : Setoid B} (ht : TerminalFreshSeparated E t) {e : B × B}
    (he : MixedOldFresh E e) : ¬ t.r e.1 e.2 := by
  intro hrel
  rcases he with ⟨q, j, hq, hj⟩ | ⟨j, q, hj, hq⟩
  · have hb := ht e.2 e.1 ⟨j, hj⟩ (t.symm hrel)
    have hh := congrArg E (Quotient.sound hb)
    rw [hj, hq] at hh
    cases hh
  · have hb := ht e.1 e.2 ⟨j, hj⟩ hrel
    have hh := congrArg E (Quotient.sound hb)
    rw [hj, hq] at hh
    cases hh

 theorem oldFresh_prefix_terminalFreshSeparated (E : Quotient s ≃ Quotient r ⊕ J)
    {es : List (A × A)} {fs : List (B × B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (c : Code B s fs) : TerminalFreshSeparated E (terminal c) :=
  (terminalFreshSeparated_iff_untouched E c).mpr (oldFreshCodeFamily_untouched E hm c)

noncomputable def terminalCodeEraseSuffixEquiv (s : Setoid B) (oldPairs extra : List (B × B))
    (T : Setoid B → Prop) (hT : ∀ t, T t → ∀ e ∈ extra, ¬ t.r e.1 e.2) :
    TerminalCodeEquiv s (oldPairs ++ extra) oldPairs T := by
  induction oldPairs generalizing s with
  | nil =>
    simpa using terminalCodeFilterEquiv s extra (fun _ => False) T
      (fun t ht e he _ => hT t ht e he)
  | cons e oldPairs ih =>
    by_cases he : s.r e.1 e.2
    · exact TerminalCodeEquiv.emptyCons s e (oldPairs ++ extra) oldPairs T he
    · exact TerminalCodeEquiv.cons e he T (ih s) (ih (contract s e.1 e.2 he))

noncomputable def oldFreshTerminalSuffixEquiv (E : Quotient s ≃ Quotient r ⊕ J)
    (oldPairs extra : List (B × B)) (hex : ∀ e ∈ extra, MixedOldFresh E e) :
    TerminalCodeEquiv s (oldPairs ++ extra) oldPairs (TerminalFreshSeparated E) :=
  terminalCodeEraseSuffixEquiv s oldPairs extra (TerminalFreshSeparated E)
    (fun _t ht e he => mixedOldFresh_terminal_separated E ht (hex e he))
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `untouched_append_equiv` -/

section

/-! The COMPLETE actual upper Code family with untouched fresh classes
has a computed inverse onto the actual lower Code family. The literal
old prefix is matched in order; appended old/fresh constraints remain
terminal-separated. Ranks and the actual terminal numerical-label maps
are retained throughout. No branch inverse is supplied as a premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A B J : Type} {r : Setoid A} {s : Setoid B}

abbrev UntouchedFreshCode (E : Quotient s ≃ Quotient r ⊕ J) (ps : List (B × B)) :=
  {c : Code B s ps // ∀ j : J, E.symm (.inr j) ∉ support c}

noncomputable def untouchedAppendTerminalInput (E : Quotient s ≃ Quotient r ⊕ J)
    (ps : List (B × B)) (c : UntouchedFreshCode E ps) :
    {c : Code B s ps // TerminalFreshSeparated E (terminal c)} :=
  ⟨c.val, (terminalFreshSeparated_iff_untouched E c.val).mpr c.property⟩

noncomputable def untouchedAppendPrefix (E : Quotient s ≃ Quotient r ⊕ J)
    (oldPairs extra : List (B × B)) (hex : ∀ e ∈ extra, MixedOldFresh E e)
    (c : UntouchedFreshCode E (oldPairs ++ extra)) :
    {c : Code B s oldPairs // TerminalFreshSeparated E (terminal c)} :=
  (oldFreshTerminalSuffixEquiv E oldPairs extra hex).equiv (untouchedAppendTerminalInput E _ c)

noncomputable def oldFreshPrefixRestrictedEquiv (E : Quotient s ≃ Quotient r ⊕ J)
    {es : List (A × A)} {fs : List (B × B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs) :
    {c : Code B s fs // TerminalFreshSeparated E (terminal c)} ≃ Code A r es where
  toFun c := (oldFreshCodeFamily E hm).equiv.symm c.val
  invFun c := ⟨(oldFreshCodeFamily E hm).equiv c,
    oldFresh_prefix_terminalFreshSeparated E hm _⟩
  left_inv c := by
    apply Subtype.ext
    exact (oldFreshCodeFamily E hm).equiv.apply_symm_apply c.val
  right_inv c := (oldFreshCodeFamily E hm).equiv.symm_apply_apply c

noncomputable def untouchedAppendCodeEquiv (E : Quotient s ≃ Quotient r ⊕ J)
    {es : List (A × A)} {fs : List (B × B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (extra : List (B × B)) (hex : ∀ e ∈ extra, MixedOldFresh E e) :
    UntouchedFreshCode E (fs ++ extra) ≃ Code A r es :=
  (Equiv.subtypeEquivRight (fun c : Code B s (fs ++ extra) =>
    (terminalFreshSeparated_iff_untouched E c).symm)).trans
      ((oldFreshTerminalSuffixEquiv E fs extra hex).equiv.trans (oldFreshPrefixRestrictedEquiv E hm))

 theorem untouchedAppendCodeEquiv_prefix (E : Quotient s ≃ Quotient r ⊕ J)
    {es : List (A × A)} {fs : List (B × B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (extra : List (B × B)) (hex : ∀ e ∈ extra, MixedOldFresh E e)
    (c : UntouchedFreshCode E (fs ++ extra)) :
    (oldFreshCodeFamily E hm).equiv (untouchedAppendCodeEquiv E hm extra hex c) =
      (untouchedAppendPrefix E fs extra hex c).val :=
  (oldFreshCodeFamily E hm).equiv.apply_symm_apply _

 theorem untouchedAppendCodeEquiv_rank (E : Quotient s ≃ Quotient r ⊕ J)
    {es : List (A × A)} {fs : List (B × B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (extra : List (B × B)) (hex : ∀ e ∈ extra, MixedOldFresh E e)
    (c : UntouchedFreshCode E (fs ++ extra)) :
    rank (untouchedAppendCodeEquiv E hm extra hex c) = rank c.val := by
  have hd := (oldFreshCodeFamily E hm).rank_eq (untouchedAppendCodeEquiv E hm extra hex c)
  rw [untouchedAppendCodeEquiv_prefix] at hd
  exact hd.symm.trans ((oldFreshTerminalSuffixEquiv E fs extra hex).rank_eq
    (untouchedAppendTerminalInput E _ c))

 theorem untouchedAppend_terminal_eq (E : Quotient s ≃ Quotient r ⊕ J)
    {es : List (A × A)} {fs : List (B × B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (extra : List (B × B)) (hex : ∀ e ∈ extra, MixedOldFresh E e)
    (c : UntouchedFreshCode E (fs ++ extra)) :
    terminal ((oldFreshCodeFamily E hm).equiv (untouchedAppendCodeEquiv E hm extra hex c)) =
      terminal c.val :=
  (congrArg terminal (untouchedAppendCodeEquiv_prefix E hm extra hex c)).trans
    ((oldFreshTerminalSuffixEquiv E fs extra hex).terminal_eq (untouchedAppendTerminalInput E _ c))

 theorem terminalEqQuotient_classMap {ps qs : List (B × B)}
    (c : Code B s ps) (d : Code B s qs) (h : terminal c = terminal d) (q : Quotient s) :
    setoidEqQuotientEquiv h (classMap c q) = classMap d q := by
  induction q using Quotient.inductionOn with
  | h b => rw [classMap_mk, classMap_mk, setoidEqQuotientEquiv_mk]

noncomputable def untouchedAppendTerminalQuotientEquiv (E : Quotient s ≃ Quotient r ⊕ J)
    {es : List (A × A)} {fs : List (B × B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (extra : List (B × B)) (hex : ∀ e ∈ extra, MixedOldFresh E e)
    (c : UntouchedFreshCode E (fs ++ extra)) :
    Quotient (terminal c.val) ≃ Quotient (terminal (untouchedAppendCodeEquiv E hm extra hex c)) ⊕ J :=
  (setoidEqQuotientEquiv (untouchedAppend_terminal_eq E hm extra hex c).symm).trans
    (oldFreshTerminalQuotientEquiv E hm (untouchedAppendCodeEquiv E hm extra hex c))

 theorem untouchedAppendTerminalQuotientEquiv_old (E : Quotient s ≃ Quotient r ⊕ J)
    {es : List (A × A)} {fs : List (B × B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (extra : List (B × B)) (hex : ∀ e ∈ extra, MixedOldFresh E e)
    (c : UntouchedFreshCode E (fs ++ extra)) (q : Quotient r) :
    untouchedAppendTerminalQuotientEquiv E hm extra hex c (classMap c.val (E.symm (.inl q))) =
      Sum.inl (classMap (untouchedAppendCodeEquiv E hm extra hex c) q) := by
  unfold untouchedAppendTerminalQuotientEquiv
  rw [Equiv.trans_apply, terminalEqQuotient_classMap, oldFreshTerminalQuotientEquiv_old]

 theorem untouchedAppendTerminalQuotientEquiv_fresh (E : Quotient s ≃ Quotient r ⊕ J)
    {es : List (A × A)} {fs : List (B × B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (extra : List (B × B)) (hex : ∀ e ∈ extra, MixedOldFresh E e)
    (c : UntouchedFreshCode E (fs ++ extra)) (j : J) :
    untouchedAppendTerminalQuotientEquiv E hm extra hex c (classMap c.val (E.symm (.inr j))) = Sum.inr j := by
  unfold untouchedAppendTerminalQuotientEquiv
  rw [Equiv.trans_apply, terminalEqQuotient_classMap, oldFreshTerminalQuotientEquiv_fresh]

noncomputable def untouchedAppendTerminalLabelsEquiv (E : Quotient s ≃ Quotient r ⊕ J)
    {es : List (A × A)} {fs : List (B × B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (extra : List (B × B)) (hex : ∀ e ∈ extra, MixedOldFresh E e)
    (c : UntouchedFreshCode E (fs ++ extra)) (C : Type) :
    (Quotient (terminal c.val) → C) ≃
      (Quotient (terminal (untouchedAppendCodeEquiv E hm extra hex c)) → C) × (J → C) :=
  (Equiv.arrowCongr (untouchedAppendTerminalQuotientEquiv E hm extra hex c) (Equiv.refl C)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

 theorem untouchedAppendTerminalLabelsEquiv_old {C : Type} (E : Quotient s ≃ Quotient r ⊕ J)
    {es : List (A × A)} {fs : List (B × B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (extra : List (B × B)) (hex : ∀ e ∈ extra, MixedOldFresh E e)
    (c : UntouchedFreshCode E (fs ++ extra)) (f : Quotient (terminal c.val) → C) (q : Quotient r) :
    (untouchedAppendTerminalLabelsEquiv E hm extra hex c C f).1
      (classMap (untouchedAppendCodeEquiv E hm extra hex c) q) =
        f (classMap c.val (E.symm (.inl q))) := by
  change f ((untouchedAppendTerminalQuotientEquiv E hm extra hex c).symm
    (.inl (classMap (untouchedAppendCodeEquiv E hm extra hex c) q))) = _
  apply congrArg f
  apply (untouchedAppendTerminalQuotientEquiv E hm extra hex c).injective
  rw [Equiv.apply_symm_apply, untouchedAppendTerminalQuotientEquiv_old]

 theorem untouchedAppendTerminalLabelsEquiv_fresh {C : Type} (E : Quotient s ≃ Quotient r ⊕ J)
    {es : List (A × A)} {fs : List (B × B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (extra : List (B × B)) (hex : ∀ e ∈ extra, MixedOldFresh E e)
    (c : UntouchedFreshCode E (fs ++ extra)) (f : Quotient (terminal c.val) → C) (j : J) :
    (untouchedAppendTerminalLabelsEquiv E hm extra hex c C f).2 j =
      f (classMap c.val (E.symm (.inr j))) := by
  change f ((untouchedAppendTerminalQuotientEquiv E hm extra hex c).symm (.inr j)) = _
  apply congrArg f
  apply (untouchedAppendTerminalQuotientEquiv E hm extra hex c).injective
  rw [Equiv.apply_symm_apply, untouchedAppendTerminalQuotientEquiv_fresh]
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `untouched_append_signed_factor` -/

section

/-! Exact signed numerical factorization on the COMPLETE genuine
untouched family. The kernel explicitly retains an arbitrary signed
old-label function and a fresh-label function. Actual source adapters
must prove their own literal numerical kernel split before using this. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A B J C : Type} {r : Setoid A} {s : Setoid B}
variable [Finite A] [Finite B] [Fintype J] [Fintype C]
noncomputable local instance unique_finite_collision_untouched_append_signed_factor_1  (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance unique_finite_collision_untouched_append_signed_factor_2  (s : Setoid B) : Fintype (Quotient s) := Fintype.ofFinite _

 def oldFreshSplitKernel (E : Quotient s ≃ Quotient r ⊕ J)
    (F : (Quotient r → C) → ℝ) (G : (J → C) → ℝ) (f : Quotient s → C) : ℝ :=
  F (fun q => f (E.symm (.inl q))) * G (fun j => f (E.symm (.inr j)))

 theorem signedTerm_untouchedAppend_splitKernel (E : Quotient s ≃ Quotient r ⊕ J)
    {es : List (A × A)} {fs : List (B × B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (extra : List (B × B)) (hex : ∀ e ∈ extra, MixedOldFresh E e)
    (F : (Quotient r → C) → ℝ) (G : (J → C) → ℝ)
    (c : UntouchedFreshCode E (fs ++ extra)) :
    signedTerm (oldFreshSplitKernel E F G) c.val =
      signedTerm F (untouchedAppendCodeEquiv E hm extra hex c) * ∑ g : J → C, G g := by
  have hl :
      (∑ f : Quotient (terminal c.val) → C, oldFreshSplitKernel E F G (f ∘ classMap c.val)) =
      (∑ f : Quotient (terminal (untouchedAppendCodeEquiv E hm extra hex c)) → C,
        F (f ∘ classMap (untouchedAppendCodeEquiv E hm extra hex c))) * ∑ g : J → C, G g := by
    calc
      _ = ∑ z : (Quotient (terminal (untouchedAppendCodeEquiv E hm extra hex c)) → C) × (J → C),
          F (z.1 ∘ classMap (untouchedAppendCodeEquiv E hm extra hex c)) * G z.2 := by
        apply Fintype.sum_equiv (untouchedAppendTerminalLabelsEquiv E hm extra hex c C)
        intro f
        unfold oldFreshSplitKernel
        congr 1
        · apply congrArg F
          funext q
          exact (untouchedAppendTerminalLabelsEquiv_old E hm extra hex c f q).symm
        · apply congrArg G
          funext j
          exact (untouchedAppendTerminalLabelsEquiv_fresh E hm extra hex c f j).symm
      _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  change (-1 : ℝ) ^ rank c.val *
      (∑ f : Quotient (terminal c.val) → C, oldFreshSplitKernel E F G (f ∘ classMap c.val)) =
    ((-1 : ℝ) ^ rank (untouchedAppendCodeEquiv E hm extra hex c) *
      (∑ f : Quotient (terminal (untouchedAppendCodeEquiv E hm extra hex c)) → C,
        F (f ∘ classMap (untouchedAppendCodeEquiv E hm extra hex c)))) * ∑ g : J → C, G g
  rw [hl, ← untouchedAppendCodeEquiv_rank E hm extra hex c]
  ring

 theorem sum_signedTerm_untouchedAppend_splitKernel (E : Quotient s ≃ Quotient r ⊕ J)
    {es : List (A × A)} {fs : List (B × B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (extra : List (B × B)) (hex : ∀ e ∈ extra, MixedOldFresh E e)
    (F : (Quotient r → C) → ℝ) (G : (J → C) → ℝ) :
    (∑ c : UntouchedFreshCode E (fs ++ extra), signedTerm (oldFreshSplitKernel E F G) c.val) =
      (∑ c : Code A r es, signedTerm F c) * ∑ g : J → C, G g := by
  calc
    _ = ∑ c : UntouchedFreshCode E (fs ++ extra),
        signedTerm F (untouchedAppendCodeEquiv E hm extra hex c) * ∑ g : J → C, G g := by
      apply Finset.sum_congr rfl
      intro c _
      exact signedTerm_untouchedAppend_splitKernel E hm extra hex F G c
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      exact (untouchedAppendCodeEquiv E hm extra hex).sum_comp (fun c => signedTerm F c)
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `untouched_append_mass_factor` -/

section

/-! Pre-evaluated fresh masses keep scalar substitution inside the generic
quotient theorem, avoiding repeated elaboration of large actual source
quotient charts. The complete signed family and literal numerical kernel
are exactly those of untouchedAppendCodeEquiv. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A B J C : Type} {r : Setoid A} {s : Setoid B}
variable [Finite A] [Finite B] [Fintype J] [Fintype C]
noncomputable local instance unique_finite_collision_untouched_append_mass_factor_1  (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance unique_finite_collision_untouched_append_mass_factor_2  (s : Setoid B) : Fintype (Quotient s) := Fintype.ofFinite _

theorem sum_signedTerm_untouchedAppend_eval (E : Quotient s ≃ Quotient r ⊕ J)
    {es : List (A × A)} {fs : List (B × B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (extra : List (B × B)) (hex : ∀ e ∈ extra, MixedOldFresh E e)
    (F : (Quotient r → C) → ℝ) (G : (J → C) → ℝ) (a : ℝ)
    (hG : (∑ g : J → C, G g) = a) :
    (∑ c : UntouchedFreshCode E (fs ++ extra), signedTerm (oldFreshSplitKernel E F G) c.val) =
      (∑ c : Code A r es, signedTerm F c) * a := by
  rw [sum_signedTerm_untouchedAppend_splitKernel E hm extra hex F G, hG]

theorem sum_signedTerm_untouchedAppend_eval_left (E : Quotient s ≃ Quotient r ⊕ J)
    {es : List (A × A)} {fs : List (B × B)}
    (hm : List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding E)) es fs)
    (extra : List (B × B)) (hex : ∀ e ∈ extra, MixedOldFresh E e)
    (F : (Quotient r → C) → ℝ) (G : (J → C) → ℝ) (a : ℝ)
    (hG : (∑ g : J → C, G g) = a) :
    (∑ c : UntouchedFreshCode E (fs ++ extra), signedTerm (oldFreshSplitKernel E F G) c.val) =
      a * (∑ c : Code A r es, signedTerm F c) := by
  rw [sum_signedTerm_untouchedAppend_eval E hm extra hex F G a hG, mul_comm]
end EllipsoidFitting.Graph.FiniteCollision

end
