import graph.finite.collision.terminal_kernel_order
import graph.finite.forbidden
import Mathlib.Logic.Equiv.Prod

/-!
# Untouched quotient

This module collects the following parts, each in its own section:

- `joint_terminal_order`: Complete coupled row/circle collision kernels retain arbitrary JOINT terminal predicates and rank weights under separate constraint reorderings. All signs and both pulled-back numerical label families
- `joint_terminal_partition`: Complete nested numerical collision sums are the coupled signed terminal sums. Partitioning by any computed joint terminal invariant is an exact finite identity, retaining all kernels and signs.
- `support_terminal_fibers`: The selected collision support is exactly the set of original classes with a nontrivial actual terminal fiber. Thus untouched-class constraints are genuine predicates of the terminal partition, suitab
- `untouched_quotient`: An untouched fresh class stays separate in the ACTUAL terminal quotient of a collision code. The retained terminal quotient is computed by restricting that same classMap to the literal old side of a s
-/

/-! ## `joint_terminal_order` -/

section

/-! Complete coupled row/circle collision kernels retain arbitrary JOINT
terminal predicates and rank weights under separate constraint reorderings.
All signs and both pulled-back numerical label families remain inside the
identity; no individual collision-code permutation is assumed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
universe u v w x
variable {A : Type u} {B : Type v} {C : Type w} {D : Type x}
variable [Finite A] [Finite B] [Fintype C] [Fintype D]
noncomputable local instance jointOrderRowQuotientFintype (r : Setoid A) : Fintype (Quotient r) :=
  Fintype.ofFinite _
noncomputable local instance jointOrderCircleQuotientFintype (s : Setoid B) : Fintype (Quotient s) :=
  Fintype.ofFinite _

noncomputable def jointTerminalKernelMass (r t : Setoid A) (s v : Setoid B)
    (F : (Quotient r → C) → (Quotient s → D) → ℝ) : ℝ :=
  if hr : r ≤ t then if hs : s ≤ v then
    ∑ f : Quotient t → C, ∑ g : Quotient v → D,
      F (f ∘ Quotient.map id hr) (g ∘ Quotient.map id hs)
  else 0 else 0

noncomputable def jointSignedTerm {r : Setoid A} {s : Setoid B}
    {es : List (A × A)} {fs : List (B × B)}
    (F : (Quotient r → C) → (Quotient s → D) → ℝ)
    (c : Code A r es) (e : Code B s fs) : ℝ :=
  (-1 : ℝ)^rank c * ((-1 : ℝ)^rank e *
    ∑ f : Quotient (terminal c) → C, ∑ g : Quotient (terminal e) → D,
      F (f ∘ classMap c) (g ∘ classMap e))

theorem jointSignedTerm_eq_terminalMass {r : Setoid A} {s : Setoid B}
    {es : List (A × A)} {fs : List (B × B)}
    (F : (Quotient r → C) → (Quotient s → D) → ℝ)
    (c : Code A r es) (e : Code B s fs) :
    jointSignedTerm F c e = (-1 : ℝ)^rank c * ((-1 : ℝ)^rank e *
      jointTerminalKernelMass r (terminal c) s (terminal e) F) := by
  rw [jointTerminalKernelMass, dite_eq_left (initial_le_terminal c),
    dite_eq_left (initial_le_terminal e)]
  unfold jointSignedTerm
  rw [classMap_eq_terminalMap c, classMap_eq_terminalMap e]

noncomputable def jointFilteredSignedSum (r : Setoid A) (s : Setoid B)
    (es : List (A × A)) (fs : List (B × B))
    (T : Setoid A → Setoid B → Prop) (weight : ℕ → ℕ → ℝ)
    (F : (Quotient r → C) → (Quotient s → D) → ℝ) : ℝ :=
  ∑ c : Code A r es, ∑ e : Code B s fs,
    if T (terminal c) (terminal e) then weight (rank c) (rank e) * jointSignedTerm F c e else 0

theorem jointFilteredSignedSum_eq_terminalSums (r : Setoid A) (s : Setoid B)
    (es : List (A × A)) (fs : List (B × B))
    (T : Setoid A → Setoid B → Prop) (weight : ℕ → ℕ → ℝ)
    (F : (Quotient r → C) → (Quotient s → D) → ℝ) :
    jointFilteredSignedSum r s es fs T weight F =
      signedTerminalSum r es (fun t => signedTerminalSum s fs (fun v =>
        if T t v then weight (Nat.card (Quotient r) - Nat.card (Quotient t))
          (Nat.card (Quotient s) - Nat.card (Quotient v)) * jointTerminalKernelMass r t s v F
        else 0)) := by
  classical
  unfold jointFilteredSignedSum signedTerminalSum
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [jointSignedTerm_eq_terminalMass, rank_eq_actual_class_loss c, rank_eq_actual_class_loss e]
  dsimp only
  by_cases ht : T (terminal c) (terminal e) <;> simp only [ht, ite_true, ite_false] <;> ring

theorem jointFilteredSignedSum_perm {es es' : List (A × A)} {fs fs' : List (B × B)}
    (hr : es.Perm es') (hs : fs.Perm fs') (r : Setoid A) (s : Setoid B)
    (T : Setoid A → Setoid B → Prop) (weight : ℕ → ℕ → ℝ)
    (F : (Quotient r → C) → (Quotient s → D) → ℝ) :
    jointFilteredSignedSum r s es fs T weight F = jointFilteredSignedSum r s es' fs' T weight F := by
  rw [jointFilteredSignedSum_eq_terminalSums, jointFilteredSignedSum_eq_terminalSums]
  calc
    _ = signedTerminalSum r es' (fun t => signedTerminalSum s fs (fun v =>
        if T t v then weight (Nat.card (Quotient r) - Nat.card (Quotient t))
          (Nat.card (Quotient s) - Nat.card (Quotient v)) * jointTerminalKernelMass r t s v F
        else 0)) := signedTerminalSum_perm hr r _
    _ = _ := by
      congr 1
      funext t
      exact signedTerminalSum_perm hs s _
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `joint_terminal_partition` -/

section

/-! Complete nested numerical collision sums are the coupled signed
terminal sums. Partitioning by any computed joint terminal invariant is
an exact finite identity, retaining all kernels and signs. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
universe u v w x y
variable {A : Type u} {B : Type v} {C : Type w} {D : Type x} {J : Type y}
variable [Finite A] [Finite B] [Fintype C] [Fintype D]
noncomputable local instance jointPartitionRowQuotientFintype (r : Setoid A) :
    Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance jointPartitionCircleQuotientFintype (s : Setoid B) :
    Fintype (Quotient s) := Fintype.ofFinite _

theorem nested_signedTerm_sum_eq_joint (r : Setoid A) (s : Setoid B)
    (es : List (A × A)) (fs : List (B × B))
    (F : (Quotient r → C) → (Quotient s → D) → ℝ) :
    (∑ c : Code A r es, signedTerm (fun f => ∑ e : Code B s fs, signedTerm (F f) e) c) =
      jointFilteredSignedSum r s es fs (fun _ _ => True) (fun _ _ => 1) F := by
  classical
  unfold jointFilteredSignedSum
  simp only [ite_true, one_mul]
  apply Finset.sum_congr rfl
  intro c hc
  unfold signedTerm jointSignedTerm
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  congr 1
  exact (Finset.mul_sum (Finset.univ : Finset (Quotient (terminal c) → C))
    (fun f => ∑ g : Quotient (terminal e) → D, F (f ∘ classMap c) (g ∘ classMap e))
    ((-1 : ℝ)^rank e)).symm

theorem jointFilteredSignedSum_partition [Fintype J] (r : Setoid A) (s : Setoid B)
    (es : List (A × A)) (fs : List (B × B))
    (mask : Setoid A → Setoid B → J) (weight : ℕ → ℕ → ℝ)
    (F : (Quotient r → C) → (Quotient s → D) → ℝ) :
    jointFilteredSignedSum r s es fs (fun _ _ => True) weight F =
      ∑ j : J, jointFilteredSignedSum r s es fs (fun t v => mask t v = j) weight F := by
  classical
  symm
  unfold jointFilteredSignedSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  simp only [ite_true]
  simp
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `support_terminal_fibers` -/

section

/-! The selected collision support is exactly the set of original classes
with a nontrivial actual terminal fiber. Thus untouched-class constraints
are genuine predicates of the terminal partition, suitable for code filters. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A : Type*}

theorem selected_pair_terminal {r : Setoid A} {es : List (A×A)} (c : Code A r es) :
    ∀i : Fin es.length,word c i=true→(terminal c).r (es.get i).1 (es.get i).2:=by
  induction c with
  | nil r=>intro i;exact Fin.elim0 i
  | @delete r e es h c ih=>
    intro i
    refine Fin.cases ?_ ?_ i
    · intro hh
      change false=true at hh
      cases hh
    · intro j hj
      exact ih j hj
  | @merge r e es h c ih=>
    intro i
    refine Fin.cases ?_ ?_ i
    · intro _
      exact initial_le_terminal c (contract_pair r e.1 e.2 h)
    · intro j hj
      exact ih j hj

theorem mem_support_iff_selected_endpoint {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) (q : Quotient r) :
    q∈support c ↔∃i : Fin es.length,word c i=true ∧
      (q=Quotient.mk r (es.get i).1 ∨q=Quotient.mk r (es.get i).2):=by
  constructor
  · intro hq
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨⟨i,u⟩,hp,rfl⟩:=Finset.mem_image.mp ha
    have hi : word c i=true:=by
      simpa only [selectedPositions,Finset.mem_filter,Finset.mem_univ,true_and] using
        (Finset.mem_product.mp hp).1
    refine ⟨i,hi,?_⟩
    by_cases hu : u=0 <;> simp [hu]
  · rintro ⟨i,hi,hq|hq⟩
    · rw [hq]
      exact Finset.mem_image.mpr ⟨_,selectedVertices_left c i hi,rfl⟩
    · rw [hq]
      exact Finset.mem_image.mpr ⟨_,selectedVertices_right c i hi,rfl⟩

theorem mem_support_iff_nontrivial_terminal_fiber {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) (q : Quotient r) :
    q∈support c ↔∃q',q'≠q ∧classMap c q=classMap c q':=by
  constructor
  · intro hq
    obtain ⟨i,hi,hq|hq⟩:=(mem_support_iff_selected_endpoint c q).mp hq
    · rw [hq]
      have hn:=code_initial_separated c (es.get i) (List.get_mem _ _)
      refine ⟨Quotient.mk r (es.get i).2,fun he=>hn (Quotient.exact he.symm),?_⟩
      rw [classMap_mk,classMap_mk]
      exact Quotient.sound (selected_pair_terminal c i hi)
    · rw [hq]
      have hn:=code_initial_separated c (es.get i) (List.get_mem _ _)
      refine ⟨Quotient.mk r (es.get i).1,fun he=>hn (Quotient.exact he),?_⟩
      rw [classMap_mk,classMap_mk]
      exact Quotient.sound ((terminal c).symm (selected_pair_terminal c i hi))
  · rintro ⟨q',hne,he⟩
    by_contra hq
    exact hne (classMap_eq_of_not_mem_support c q q' hq he).symm

theorem mk_mem_support_iff {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) (a : A) :
    Quotient.mk r a∈support c ↔∃b,¬r.r a b ∧(terminal c).r a b:=by
  constructor
  · intro h
    obtain ⟨q,hq,he⟩:=(mem_support_iff_nontrivial_terminal_fiber c _).mp h
    induction q using Quotient.inductionOn with
    | h b=>
      refine ⟨b,fun hr=>hq (Quotient.sound hr).symm,?_⟩
      rw [classMap_mk,classMap_mk] at he
      exact Quotient.exact he
  · rintro ⟨b,hn,ht⟩
    apply (mem_support_iff_nontrivial_terminal_fiber c _).mpr
    refine ⟨Quotient.mk r b,fun he=>hn (Quotient.exact he.symm),?_⟩
    rw [classMap_mk,classMap_mk]
    exact Quotient.sound ht

theorem mk_not_mem_support_iff {r : Setoid A} {es : List (A×A)}
    (c : Code A r es) (a : A) :
    Quotient.mk r a∉support c ↔∀b,(terminal c).r a b→ r.r a b:=by
  constructor
  · intro h b ht
    by_contra hn
    exact h ((mk_mem_support_iff c a).mpr ⟨b,hn,ht⟩)
  · intro h hs
    obtain ⟨b,hn,ht⟩:=(mk_mem_support_iff c a).mp hs
    exact hn (h b ht)

end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `untouched_quotient` -/

section

/-! An untouched fresh class stays separate in the ACTUAL terminal
quotient of a collision code. The retained terminal quotient is computed
by restricting that same classMap to the literal old side of a supplied
original quotient chart. No lower collision code, numerical injection,
or weight factor is assumed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A V J C : Type} {r : Setoid A} {es : List (A×A)}

noncomputable def untouchedRetainedSetoid (c : Code A r es)
    (E : Quotient r≃V⊕J) : Setoid V:=
  Setoid.ker (fun v=>classMap c (E.symm (.inl v)))

noncomputable def untouchedRetainedClass (c : Code A r es)
    (E : Quotient r≃V⊕J) :
    Quotient (untouchedRetainedSetoid c E)→ Quotient (terminal c):=
  Quotient.lift (fun v=>classMap c (E.symm (.inl v))) (fun _ _ h=>h)

theorem untouchedRetainedClass_injective (c : Code A r es)
    (E : Quotient r≃V⊕J) : Function.Injective (untouchedRetainedClass c E):=by
  intro q q' h
  induction q using Quotient.inductionOn with
  | h v=>
    induction q' using Quotient.inductionOn with
    | h v'=>exact Quotient.sound h

noncomputable def untouchedTerminalMap (c : Code A r es)
    (E : Quotient r≃V⊕J) :
    Quotient (untouchedRetainedSetoid c E)⊕J→ Quotient (terminal c):=
  Sum.elim (untouchedRetainedClass c E) (fun j=>classMap c (E.symm (.inr j)))

theorem untouchedTerminalMap_injective (c : Code A r es)
    (E : Quotient r≃V⊕J)
    (hfresh : ∀j : J,E.symm (.inr j)∉support c) :
    Function.Injective (untouchedTerminalMap c E):=by
  intro x y h
  cases x with
  | inl x=>
    cases y with
    | inl y=>exact congrArg Sum.inl (untouchedRetainedClass_injective c E h)
    | inr j=>
      induction x using Quotient.inductionOn with
      | h v=>
        have he:=classMap_eq_of_not_mem_support c (E.symm (.inr j))
          (E.symm (.inl v)) (hfresh j) h.symm
        have hh:=E.symm.injective he
        cases hh
  | inr i=>
    cases y with
    | inl y=>
      induction y using Quotient.inductionOn with
      | h v=>
        have he:=classMap_eq_of_not_mem_support c (E.symm (.inr i))
          (E.symm (.inl v)) (hfresh i) h
        have hh:=E.symm.injective he
        cases hh
    | inr j=>
      exact congrArg Sum.inr (Sum.inr.inj (E.symm.injective
        (classMap_eq_of_not_mem_support c
          (E.symm (.inr i)) (E.symm (.inr j)) (hfresh i) h)))

theorem untouchedTerminalMap_surjective (c : Code A r es)
    (E : Quotient r≃V⊕J) : Function.Surjective (untouchedTerminalMap c E):=by
  intro q
  induction q using Quotient.inductionOn with
  | h a=>
    cases he : E (Quotient.mk r a) with
    | inl v=>
      refine ⟨.inl (Quotient.mk _ v),?_⟩
      change classMap c (E.symm (.inl v))=Quotient.mk (terminal c) a
      rw [←he,Equiv.symm_apply_apply,classMap_mk]
    | inr j=>
      refine ⟨.inr j,?_⟩
      change classMap c (E.symm (.inr j))=Quotient.mk (terminal c) a
      rw [←he,Equiv.symm_apply_apply,classMap_mk]

/-- The old side carries exactly the equivalence induced by this code;
each fresh class outside its selected support remains one separate tag. -/
noncomputable def untouchedTerminalQuotientEquiv (c : Code A r es)
    (E : Quotient r≃V⊕J) (hfresh : ∀j : J,E.symm (.inr j)∉support c) :
    Quotient (terminal c)≃Quotient (untouchedRetainedSetoid c E)⊕J:=
  (Equiv.ofBijective (untouchedTerminalMap c E)
    ⟨untouchedTerminalMap_injective c E hfresh,untouchedTerminalMap_surjective c E⟩).symm

theorem untouchedTerminalQuotientEquiv_old (c : Code A r es)
    (E : Quotient r≃V⊕J) (hfresh : ∀j : J,E.symm (.inr j)∉support c) (v : V) :
    untouchedTerminalQuotientEquiv c E hfresh (classMap c (E.symm (.inl v)))=
      .inl (Quotient.mk _ v):=
  (Equiv.ofBijective (untouchedTerminalMap c E)
    ⟨untouchedTerminalMap_injective c E hfresh,untouchedTerminalMap_surjective c E⟩).symm_apply_apply
      (.inl (Quotient.mk _ v))

theorem untouchedTerminalQuotientEquiv_fresh (c : Code A r es)
    (E : Quotient r≃V⊕J) (hfresh : ∀j : J,E.symm (.inr j)∉support c) (j : J) :
    untouchedTerminalQuotientEquiv c E hfresh (classMap c (E.symm (.inr j)))=.inr j:=
  (Equiv.ofBijective (untouchedTerminalMap c E)
    ⟨untouchedTerminalMap_injective c E hfresh,untouchedTerminalMap_surjective c E⟩).symm_apply_apply
      (.inr j)

/-- Full numerical label functions split on the genuine terminal
quotient. Any later properness or output kernel must still be evaluated
at this exact product; no predicate has been dropped. -/
noncomputable def untouchedTerminalLabelsEquiv (c : Code A r es)
    (E : Quotient r≃V⊕J) (hfresh : ∀j : J,E.symm (.inr j)∉support c) (C : Type) :
    (Quotient (terminal c)→ C)≃
      (Quotient (untouchedRetainedSetoid c E)→ C)×(J→ C):=
  (Equiv.arrowCongr (untouchedTerminalQuotientEquiv c E hfresh) (Equiv.refl C)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem untouchedTerminalLabelsEquiv_old (c : Code A r es)
    (E : Quotient r≃V⊕J) (hfresh : ∀j : J,E.symm (.inr j)∉support c)
    (f : Quotient (terminal c)→ C) (v : V) :
    (untouchedTerminalLabelsEquiv c E hfresh C f).1 (Quotient.mk _ v)=
      f (classMap c (E.symm (.inl v))):=rfl

theorem untouchedTerminalLabelsEquiv_fresh (c : Code A r es)
    (E : Quotient r≃V⊕J) (hfresh : ∀j : J,E.symm (.inr j)∉support c)
    (f : Quotient (terminal c)→ C) (j : J) :
    (untouchedTerminalLabelsEquiv c E hfresh C f).2 j=
      f (classMap c (E.symm (.inr j))):=rfl

end EllipsoidFitting.Graph.FiniteCollision

end
