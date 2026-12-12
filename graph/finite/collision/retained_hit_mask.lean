import graph.finite.collision.terminal_kernel_order
import graph.finite.collision.inherited_joint_fresh_mass
import graph.finite.collision.untouched_quotient
import Mathlib.Data.Setoid.Basic

/-!
# Retained hit mask

This module collects the following parts, each in its own section:

- `joint_hit_quotient_naturality`: The complete coupled signed collision sum is natural under a genuine initial-class rename matching every ordered pair. Exact tracked hit masks and both ranks are transported by the derived Code invers
- `retained_unit_charts`: Actual unit-subset re-splitting of any given complete terminal/unit class chart. This does not construct the global chart or assume an actual numerical kernel split.
- `retained_unit_support`: The true untouched-fresh condition in the retained-unit chart is exactly containment of the computed hit set in the retained unit mask. Rows and coordinate pairs use the same original intrinsic unit c
- `retained_hit_mask`: Exact unit-hit masks survive the actual inherited Code inverse after splitting off the unhit unit classes. The retained mask includes a unit when its retained row or any retained coordinate class is a
-/

/-! ## `joint_hit_quotient_naturality` -/

section

/-! The complete coupled signed collision sum is natural under a genuine
initial-class rename matching every ordered pair. Exact tracked hit masks
and both ranks are transported by the derived Code inverse. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A B : Type}

theorem codeQuotientEquiv_support_iff {r : Setoid A} {s : Setoid B}
    (E : Quotient r ≃ Quotient s) {es : List (A × A)} {fs : List (B × B)}
    (hm : List.Forall₂ (collisionEndpointsMatch E) es fs) (c : Code A r es) (q : Quotient r) :
    E q ∈ support (codeQuotientEquiv E hm c) ↔ q ∈ support c := by
  let D := codeQuotientTransport E hm c
  change E q ∈ support D.code ↔ q ∈ support c
  rw [mem_support_iff_nontrivial_terminal_fiber, mem_support_iff_nontrivial_terminal_fiber]
  constructor
  · rintro ⟨p, hp, he⟩
    refine ⟨E.symm p, ?_, ?_⟩
    · intro h
      apply hp
      exact (E.apply_symm_apply p).symm.trans (congrArg E h)
    · apply D.quotientEquiv.injective
      rw [D.classMap_natural, D.classMap_natural, Equiv.apply_symm_apply]
      exact he
  · rintro ⟨p, hp, he⟩
    refine ⟨E p, fun h => hp (E.injective h), ?_⟩
    rw [← D.classMap_natural, ← D.classMap_natural, he]

section Joint
variable {AR BR AC BC CR CC U V : Type}
variable [Finite AR] [Finite BR] [Finite AC] [Finite BC]
variable [Fintype CR] [Fintype CC] [Fintype U]
noncomputable local instance jointHitQuotientFintype {Q : Type} [Finite Q]
    (r : Setoid Q) : Fintype (Quotient r) := Fintype.ofFinite _
variable {rR : Setoid AR} {sR : Setoid BR} {rC : Setoid AC} {sC : Setoid BC}
variable (ER : Quotient rR ≃ Quotient sR) (EC : Quotient rC ≃ Quotient sC)
variable {rs : List (AR × AR)} {rs' : List (BR × BR)}
  {cs : List (AC × AC)} {cs' : List (BC × BC)}
variable (hr : List.Forall₂ (collisionEndpointsMatch ER) rs rs')
  (hc : List.Forall₂ (collisionEndpointsMatch EC) cs cs')

 theorem jointSignedTerm_quotient_natural
    (F : (Quotient rR → CR) → (Quotient rC → CC) → ℝ)
    (c : Code AR rR rs) (e : Code AC rC cs) :
    jointSignedTerm (fun f g => F (f ∘ ER) (g ∘ EC))
      (codeQuotientEquiv ER hr c) (codeQuotientEquiv EC hc e) = jointSignedTerm F c e := by
  rw [jointSignedTerm_eq_nested, jointSignedTerm_eq_nested]
  calc
    _ = signedTerm (fun f => signedTerm (F (f ∘ ER)) e) (codeQuotientEquiv ER hr c) := by
      apply congrArg (fun K => signedTerm K (codeQuotientEquiv ER hr c))
      funext f
      exact signedTerm_quotient_natural EC hc (F (f ∘ ER)) e
    _ = _ := signedTerm_quotient_natural ER hr (fun f => signedTerm (F f) e) c

omit [Finite AR] [Finite BR] [Finite AC] [Finite BC] in
noncomputable def jointTrackedHits
    (row : U → Quotient rR) (circle : U × V → Quotient rC)
    (c : Code AR rR rs) (e : Code AC rC cs) : Finset U :=
  Finset.univ.filter (fun u => row u ∈ support c ∨ ∃ v : V, circle (u,v) ∈ support e)

 omit [Finite AR] [Finite BR] [Finite AC] [Finite BC] in
 theorem jointTrackedHits_quotient_natural
    (row : U → Quotient rR) (circle : U × V → Quotient rC)
    (c : Code AR rR rs) (e : Code AC rC cs) :
    jointTrackedHits (ER ∘ row) (EC ∘ circle)
      (codeQuotientEquiv ER hr c) (codeQuotientEquiv EC hc e) = jointTrackedHits row circle c e := by
  ext u
  simp only [jointTrackedHits, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
    codeQuotientEquiv_support_iff]

include hr hc in
/-- Pair-list renaming preserves a computed exact joint hit mask, both
ranks and the full signed numerical kernel together. -/
 theorem sum_jointSignedTerm_rank_mask_quotient_natural
    (row : U → Quotient rR) (circle : U × V → Quotient rC) (H : Finset U)
    (weight : ℕ → ℕ → ℝ)
    (F : (Quotient rR → CR) → (Quotient rC → CC) → ℝ) :
    (∑ c : Code AR rR rs, ∑ e : Code AC rC cs,
      if jointTrackedHits row circle c e = H then weight (rank c) (rank e) * jointSignedTerm F c e else 0) =
      ∑ c : Code BR sR rs', ∑ e : Code BC sC cs',
        if jointTrackedHits (ER ∘ row) (EC ∘ circle) c e = H then
          weight (rank c) (rank e) * jointSignedTerm (fun f g => F (f ∘ ER) (g ∘ EC)) c e else 0 := by
  apply Fintype.sum_equiv (codeQuotientEquiv ER hr)
  intro c
  apply Fintype.sum_equiv (codeQuotientEquiv EC hc)
  intro e
  rw [jointTrackedHits_quotient_natural, codeQuotientEquiv_rank, codeQuotientEquiv_rank,
    jointSignedTerm_quotient_natural]
end Joint
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `retained_unit_charts` -/

section

/-! Actual unit-subset re-splitting of any given complete
terminal/unit class chart. This does not construct the global chart or
assume an actual numerical kernel split. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
universe u v w
variable {U : Type u} [DecidableEq U]

noncomputable def retainedUnitSplit (T : Type v) (H : Finset U) :
    T ⊕ U ≃ (T ⊕ {u : U // u ∈ H}) ⊕ {u : U // u ∉ H} where
  toFun
    | .inl t => .inl (.inl t)
    | .inr u => if h : u ∈ H then .inl (.inr ⟨u,h⟩) else .inr ⟨u,h⟩
  invFun
    | .inl (.inl t) => .inl t
    | .inl (.inr u) => .inr u.val
    | .inr u => .inr u.val
  left_inv := by
    intro x
    cases x with
    | inl t => rfl
    | inr u => by_cases h : u ∈ H <;> simp [h]
  right_inv := by
    intro x
    rcases x with (t|u)|u
    · rfl
    · simp only [dite_eq_left u.property]
    · simp only [dite_eq_right u.property]

noncomputable def retainedCoordinateSplit (T : Type v) (V : Type w) (H : Finset U) :
    T ⊕ (U × V) ≃ (T ⊕ ({u : U // u ∈ H} × V)) ⊕ ({u : U // u ∉ H} × V) where
  toFun
    | .inl t => .inl (.inl t)
    | .inr z => if h : z.1 ∈ H then .inl (.inr (⟨z.1,h⟩,z.2)) else .inr (⟨z.1,h⟩,z.2)
  invFun
    | .inl (.inl t) => .inl t
    | .inl (.inr z) => .inr (z.1.val,z.2)
    | .inr z => .inr (z.1.val,z.2)
  left_inv := by
    intro x
    cases x with
    | inl t => rfl
    | inr z => by_cases h : z.1 ∈ H <;> simp [h]
  right_inv := by
    intro x
    rcases x with (t|z)|z
    · rfl
    · simp only [dite_eq_left z.1.property]
    · simp only [dite_eq_right z.1.property]

variable {A : Type v} {s : Setoid A} {T : Type v}

noncomputable def retainedUnitQuotientChart (E : Quotient s ≃ T ⊕ U) (H : Finset U) :
    Quotient s ≃ Quotient (⊥ : Setoid (T ⊕ {u : U // u ∈ H})) ⊕ {u : U // u ∉ H} :=
  E.trans ((retainedUnitSplit T H).trans
    (Equiv.sumCongr Setoid.quotientBotEquiv.symm (Equiv.refl _)))

noncomputable def retainedCoordinateQuotientChart (V : Type w)
    (E : Quotient s ≃ T ⊕ (U × V)) (H : Finset U) :
    Quotient s ≃ Quotient (⊥ : Setoid (T ⊕ ({u : U // u ∈ H} × V))) ⊕
      ({u : U // u ∉ H} × V) :=
  E.trans ((retainedCoordinateSplit T V H).trans
    (Equiv.sumCongr Setoid.quotientBotEquiv.symm (Equiv.refl _)))

theorem retainedUnitQuotientChart_fresh (E : Quotient s ≃ T ⊕ U) (H : Finset U)
    (u : {u : U // u ∉ H}) :
    retainedUnitQuotientChart E H (E.symm (.inr u.val)) = .inr u := by
  simp [retainedUnitQuotientChart, retainedUnitSplit, u.property]

theorem retainedCoordinateQuotientChart_fresh (V : Type w)
    (E : Quotient s ≃ T ⊕ (U × V)) (H : Finset U)
    (u : {u : U // u ∉ H}) (v : V) :
    retainedCoordinateQuotientChart V E H (E.symm (.inr (u.val,v))) = .inr (u,v) := by
  simp [retainedCoordinateQuotientChart, retainedCoordinateSplit, u.property]
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `retained_unit_support` -/

section

/-! The true untouched-fresh condition in the retained-unit chart is
exactly containment of the computed hit set in the retained unit mask.
Rows and coordinate pairs use the same original intrinsic unit carrier. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A U T V : Type} [Fintype U] [DecidableEq U] {s : Setoid A}

omit [Fintype U] in
theorem retainedUnitQuotientChart_symm_fresh (E : Quotient s ≃ T ⊕ U)
    (H : Finset U) (u : {u : U // u ∉ H}) :
    (retainedUnitQuotientChart E H).symm (.inr u) = E.symm (.inr u.val) := by
  apply (retainedUnitQuotientChart E H).injective
  rw [Equiv.apply_symm_apply, retainedUnitQuotientChart_fresh]

omit [Fintype U] in
theorem retainedCoordinateQuotientChart_symm_fresh (E : Quotient s ≃ T ⊕ (U × V))
    (H : Finset U) (u : {u : U // u ∉ H}) (v : V) :
    (retainedCoordinateQuotientChart V E H).symm (.inr (u,v)) = E.symm (.inr (u.val,v)) := by
  apply (retainedCoordinateQuotientChart V E H).injective
  rw [Equiv.apply_symm_apply, retainedCoordinateQuotientChart_fresh]

noncomputable def chartUnitHits (E : Quotient s ≃ T ⊕ U)
    {ps : List (A × A)} (c : Code A s ps) : Finset U :=
  Finset.univ.filter (fun u => E.symm (.inr u) ∈ support c)

noncomputable def chartCoordinateHits (E : Quotient s ≃ T ⊕ (U × V))
    {ps : List (A × A)} (c : Code A s ps) : Finset U :=
  Finset.univ.filter (fun u => ∃ v : V, E.symm (.inr (u,v)) ∈ support c)

theorem retainedUnitQuotientChart_untouched_iff (E : Quotient s ≃ T ⊕ U)
    (H : Finset U) {ps : List (A × A)} (c : Code A s ps) :
    (∀ j : {u : U // u ∉ H}, (retainedUnitQuotientChart E H).symm (.inr j) ∉ support c) ↔
      chartUnitHits E c ⊆ H := by
  simp only [retainedUnitQuotientChart_symm_fresh]
  constructor
  · intro h u hu
    by_contra hn
    exact h ⟨u,hn⟩ (Finset.mem_filter.mp hu).2
  · intro h u hu
    exact u.property (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩))

theorem retainedCoordinateQuotientChart_untouched_iff (E : Quotient s ≃ T ⊕ (U × V))
    (H : Finset U) {ps : List (A × A)} (c : Code A s ps) :
    (∀ j : {u : U // u ∉ H} × V,
      (retainedCoordinateQuotientChart V E H).symm (.inr j) ∉ support c) ↔
      chartCoordinateHits E c ⊆ H := by
  constructor
  · intro h u hu
    obtain ⟨v,hv⟩ := (Finset.mem_filter.mp hu).2
    by_contra hn
    apply h (⟨u,hn⟩,v)
    rw [retainedCoordinateQuotientChart_symm_fresh]
    exact hv
  · intro h j hj
    rw [retainedCoordinateQuotientChart_symm_fresh] at hj
    exact j.1.property (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨j.2,hj⟩⟩))
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `retained_hit_mask` -/

section

/-! Exact unit-hit masks survive the actual inherited Code inverse after
splitting off the unhit unit classes. The retained mask includes a unit
when its retained row or any retained coordinate class is actually hit. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A U T V : Type} [Fintype U] [DecidableEq U] {s : Setoid A}

omit [Fintype U] in
theorem retainedUnitQuotientChart_retained (E : Quotient s ≃ T ⊕ U)
    (H : Finset U) (u : {u : U // u ∈ H}) :
    retainedUnitQuotientChart E H (E.symm (.inr u.val)) =
      .inl (Quotient.mk (⊥ : Setoid (T ⊕ {u : U // u ∈ H})) (.inr u)) := by
  simp [retainedUnitQuotientChart, retainedUnitSplit, u.property, Setoid.quotientBotEquiv]

omit [Fintype U] in
theorem retainedCoordinateQuotientChart_retained (E : Quotient s ≃ T ⊕ (U × V))
    (H : Finset U) (u : {u : U // u ∈ H}) (v : V) :
    retainedCoordinateQuotientChart V E H (E.symm (.inr (u.val,v))) =
      .inl (Quotient.mk (⊥ : Setoid (T ⊕ ({u : U // u ∈ H} × V))) (.inr (u,v))) := by
  simp [retainedCoordinateQuotientChart, retainedCoordinateSplit, u.property, Setoid.quotientBotEquiv]

omit [Fintype U] in
theorem retainedUnitQuotientChart_symm_retained (E : Quotient s ≃ T ⊕ U)
    (H : Finset U) (u : {u : U // u ∈ H}) :
    (retainedUnitQuotientChart E H).symm
      (.inl (Quotient.mk (⊥ : Setoid (T ⊕ {u : U // u ∈ H})) (.inr u))) = E.symm (.inr u.val) := by
  apply (retainedUnitQuotientChart E H).injective
  rw [Equiv.apply_symm_apply,retainedUnitQuotientChart_retained]

omit [Fintype U] in
theorem retainedCoordinateQuotientChart_symm_retained (E : Quotient s ≃ T ⊕ (U × V))
    (H : Finset U) (u : {u : U // u ∈ H}) (v : V) :
    (retainedCoordinateQuotientChart V E H).symm
      (.inl (Quotient.mk (⊥ : Setoid (T ⊕ ({u : U // u ∈ H} × V))) (.inr (u,v)))) =
      E.symm (.inr (u.val,v)) := by
  apply (retainedCoordinateQuotientChart V E H).injective
  rw [Equiv.apply_symm_apply,retainedCoordinateQuotientChart_retained]

noncomputable def retainedUnitHits (H : Finset U)
    {ps : List ((T ⊕ {u : U // u ∈ H}) × (T ⊕ {u : U // u ∈ H}))}
    (c : Code (T ⊕ {u : U // u ∈ H}) ⊥ ps) : Finset U :=
  Finset.univ.filter (fun u => ∃ hu : u ∈ H, Quotient.mk _ (.inr ⟨u,hu⟩) ∈ support c)

noncomputable def retainedCoordinateHits (H : Finset U)
    {ps : List ((T ⊕ ({u : U // u ∈ H} × V)) × (T ⊕ ({u : U // u ∈ H} × V)))}
    (c : Code (T ⊕ ({u : U // u ∈ H} × V)) ⊥ ps) : Finset U :=
  Finset.univ.filter (fun u => ∃ hu : u ∈ H, ∃ v : V,
    Quotient.mk _ (.inr (⟨u,hu⟩,v)) ∈ support c)

theorem chartUnitHits_inherited (E : Quotient s ≃ T ⊕ U) (H : Finset U)
    (ps : List (A × A))
    (hn : ∀ e ∈ ps, ¬ KeepRetainedPair (retainedUnitQuotientChart E H) e → ¬ s.r e.1 e.2)
    (c : UntouchedFreshCode (retainedUnitQuotientChart E H) ps) :
    chartUnitHits E c.val = retainedUnitHits H
      (inheritedUntouchedCodeEquiv (retainedUnitQuotientChart E H) ps hn c) := by
  ext u
  by_cases hu : u ∈ H
  · simp only [chartUnitHits,retainedUnitHits,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro hs
      refine ⟨hu,?_⟩
      have hi := inheritedUntouched_support_old_iff (retainedUnitQuotientChart E H) ps hn c
        (Quotient.mk _ (.inr (⟨u,hu⟩ : {u : U // u ∈ H})))
      rw [retainedUnitQuotientChart_symm_retained] at hi
      exact hi.mpr hs
    · rintro ⟨hu',hs⟩
      have hi := inheritedUntouched_support_old_iff (retainedUnitQuotientChart E H) ps hn c
        (Quotient.mk _ (.inr (⟨u,hu'⟩ : {u : U // u ∈ H})))
      rw [retainedUnitQuotientChart_symm_retained] at hi
      exact hi.mp hs
  · have ho := c.property (⟨u,hu⟩ : {u : U // u ∉ H})
    rw [retainedUnitQuotientChart_symm_fresh] at ho
    simp [chartUnitHits,retainedUnitHits,hu,ho]

theorem chartCoordinateHits_inherited (E : Quotient s ≃ T ⊕ (U × V)) (H : Finset U)
    (ps : List (A × A))
    (hn : ∀ e ∈ ps, ¬ KeepRetainedPair (retainedCoordinateQuotientChart V E H) e → ¬ s.r e.1 e.2)
    (c : UntouchedFreshCode (retainedCoordinateQuotientChart V E H) ps) :
    chartCoordinateHits E c.val = retainedCoordinateHits H
      (inheritedUntouchedCodeEquiv (retainedCoordinateQuotientChart V E H) ps hn c) := by
  ext u
  by_cases hu : u ∈ H
  · simp only [chartCoordinateHits,retainedCoordinateHits,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨v,hs⟩
      refine ⟨hu,v,?_⟩
      have hi := inheritedUntouched_support_old_iff (retainedCoordinateQuotientChart V E H) ps hn c
        (Quotient.mk _ (.inr ((⟨u,hu⟩ : {u : U // u ∈ H}),v)))
      rw [retainedCoordinateQuotientChart_symm_retained] at hi
      exact hi.mpr hs
    · rintro ⟨hu',v,hs⟩
      refine ⟨v,?_⟩
      have hi := inheritedUntouched_support_old_iff (retainedCoordinateQuotientChart V E H) ps hn c
        (Quotient.mk _ (.inr ((⟨u,hu'⟩ : {u : U // u ∈ H}),v)))
      rw [retainedCoordinateQuotientChart_symm_retained] at hi
      exact hi.mp hs
  · have ho (v : V) : E.symm (.inr (u,v)) ∉ support c.val := by
      have hh := c.property ((⟨u,hu⟩ : {u : U // u ∉ H}),v)
      rw [retainedCoordinateQuotientChart_symm_fresh] at hh
      exact hh
    simp [chartCoordinateHits,retainedCoordinateHits,hu,ho]
end EllipsoidFitting.Graph.FiniteCollision

end
