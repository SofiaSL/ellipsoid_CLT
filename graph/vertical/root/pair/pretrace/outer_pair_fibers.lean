import graph.vertical.root.pair.pretrace.deficit_decomposition

/-!
# Outer pair fibers

This module collects the following parts, each in its own section:

- `label_descent`: Every true terminal invariant descends to literal pretrace circles
- `outer_pair_fibers`: Exact original outer fibers of every pretrace circle class
-/

/-! ## `label_descent` -/

section

/-! # Every true terminal invariant descends to literal pretrace circles

Only invariance under the computed terminal matching is required. Backwards
extension supplies an original P-invariant label constant on the actual
two-slot physical circles, with no component classification assumption.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport InitialRootedWick.RootSkeleton
namespace OuterTransfer
variable {B : Type} [Fintype B]

noncomputable def originalInvariantLabel (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (C : Type) (f : B×Fin 2→ C)
    (_hf : ∀r,f ((actualOuterMatching τ k l hτ P).val r)=f r)
    (z : GlobalSlots (productDegree τ k l)) :
    Option C :=
  prunedLabelExtension (B×Fin 2) _ (Fintype.card (InternalCircle τ k l))
    (normalizedMatching τ k l hτ P) f
    (circleIteratedCoordinates τ k l hτ z)

 theorem originalInvariantLabel_outer (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (C : Type) (f : B×Fin 2→ C)
    (hf : ∀r,f ((actualOuterMatching τ k l hτ P).val r)=f r) (r : B×Fin 2) :
    originalInvariantLabel τ k l hτ P C f hf (outerSlot τ k l r.1 r.2)=
      some (f r) := by
  unfold originalInvariantLabel
  rw [circleIteratedCoordinates_outer,prunedLabelExtension_root]

 theorem originalInvariantLabel_mate (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (C : Type) (f : B×Fin 2→ C)
    (hf : ∀r,f ((actualOuterMatching τ k l hτ P).val r)=f r)
    (z : GlobalSlots (productDegree τ k l)) :
    originalInvariantLabel τ k l hτ P C f hf (P.val z)=originalInvariantLabel τ k l hτ P C f hf z := by
  unfold originalInvariantLabel
  rw [←show (normalizedMatching τ k l hτ P).val (circleIteratedCoordinates τ k l hτ z)=
    circleIteratedCoordinates τ k l hτ (P.val z) from plainMatchingEquiv_apply _ _ z]
  exact prunedLabelExtension_preserves (B×Fin 2) _ _ (normalizedMatching τ k l hτ P)
    f hf _

 theorem originalInvariantLabel_internal_bool (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (C : Type) (f : B×Fin 2→ C)
    (hf : ∀r,f ((actualOuterMatching τ k l hτ P).val r)=f r)
    (c : InternalCircle τ k l) (t u : Bool) :
    originalInvariantLabel τ k l hτ P C f hf ((fullCirclePairCoordinates τ k l hτ).symm (Sum.inr (c,t)))=
      originalInvariantLabel τ k l hτ P C f hf ((fullCirclePairCoordinates τ k l hτ).symm (Sum.inr (c,u))) := by
  unfold originalInvariantLabel
  rw [circleIteratedCoordinates_internal,circleIteratedCoordinates_internal]
  have h:=prunedLabelExtension_internal_bool (B×Fin 2) _ _
    (normalizedMatching τ k l hτ P) f
    hf (internalCircleOrder τ k l c) false
  cases t <;> cases u
  · rfl
  · exact h.symm
  · exact h
  · rfl

 theorem originalInvariantLabel_same_circle (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (C : Type) (f : B×Fin 2→ C)
    (hf : ∀r,f ((actualOuterMatching τ k l hτ P).val r)=f r)
    (z w : GlobalSlots (productDegree τ k l)) (hc : factorCircle τ l z.1=factorCircle τ l w.1) :
    originalInvariantLabel τ k l hτ P C f hf z=originalInvariantLabel τ k l hτ P C f hf w := by
  obtain ⟨x,rfl⟩ := (fullCirclePairCoordinates τ k l hτ).symm.surjective z
  obtain ⟨y,rfl⟩ := (fullCirclePairCoordinates τ k l hτ).symm.surjective w
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      rw [fullCirclePairCoordinates_symm_outer,fullCirclePairCoordinates_symm_outer,
        outerSlot_circle,outerSlot_circle] at hc
      have hxy:=Sum.inl.inj (Sum.inr.inj hc)
      change x=y at hxy
      subst y
      rfl
    | inr y =>
      rw [fullCirclePairCoordinates_symm_outer,outerSlot_circle,
        fullCirclePairCoordinates_symm_internal] at hc
      exact False.elim (internalPhysicalCircle_ne_outer τ k l y.1 x.1 x.2 hc.symm)
  | inr x =>
    cases y with
    | inl y =>
      rw [fullCirclePairCoordinates_symm_internal,fullCirclePairCoordinates_symm_outer,
        outerSlot_circle] at hc
      exact False.elim (internalPhysicalCircle_ne_outer τ k l x.1 y.1 y.2 hc)
    | inr y =>
      rcases x with ⟨c,t⟩
      rcases y with ⟨d,u⟩
      rw [fullCirclePairCoordinates_symm_internal,fullCirclePairCoordinates_symm_internal] at hc
      have hd:=internalPhysicalCircle_injective τ k l hc
      subst d
      exact originalInvariantLabel_internal_bool τ k l hτ P C f hf c t u

noncomputable def physicalInvariantLabel (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (C : Type) (f : B×Fin 2→ C)
    (hf : ∀r,f ((actualOuterMatching τ k l hτ P).val r)=f r) (c : PhysicalCircle τ l) :
    Option C :=
  if h : Nonempty (CircleSlotFiber τ k l c) then originalInvariantLabel τ k l hτ P C f hf (Classical.choice h).val
    else none

 theorem physicalInvariantLabel_factorCircle (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (C : Type) (f : B×Fin 2→ C)
    (hf : ∀r,f ((actualOuterMatching τ k l hτ P).val r)=f r)
    (z : GlobalSlots (productDegree τ k l)) :
    physicalInvariantLabel τ k l hτ P C f hf (factorCircle τ l z.1)=originalInvariantLabel τ k l hτ P C f hf z := by
  unfold physicalInvariantLabel
  split_ifs with h
  · exact originalInvariantLabel_same_circle τ k l hτ P C f hf _ z (Classical.choice h).property
  · exact False.elim (h ⟨⟨z,rfl⟩⟩)

 theorem pretraceCircleSetoid_le_physicalInvariantLabel (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (C : Type) (f : B×Fin 2→ C)
    (hf : ∀r,f ((actualOuterMatching τ k l hτ P).val r)=f r) :
    pretraceCircleSetoid τ k l P≤ Setoid.ker (physicalInvariantLabel τ k l hτ P C f hf) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z =>
    change physicalInvariantLabel τ k l hτ P C f hf (factorCircle τ l (P.val z).1)=
      physicalInvariantLabel τ k l hτ P C f hf (factorCircle τ l z.1)
    rw [physicalInvariantLabel_factorCircle,physicalInvariantLabel_factorCircle]
    exact originalInvariantLabel_mate τ k l hτ P C f hf z

 theorem physicalInvariantLabel_outer (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (C : Type) (f : B×Fin 2→ C)
    (hf : ∀r,f ((actualOuterMatching τ k l hτ P).val r)=f r) (r : B×Fin 2) :
    physicalInvariantLabel τ k l hτ P C f hf (Sum.inr (Sum.inl r))=
      some (f r) := by
  rw [←outerSlot_circle τ k l r.1 r.2,physicalInvariantLabel_factorCircle,originalInvariantLabel_outer]


 theorem pretrace_outer_invariant_label_eq (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (C : Type) (f : B×Fin 2→ C)
    (hf : ∀r,f ((actualOuterMatching τ k l hτ P).val r)=f r)
    (r s : B×Fin 2)
    (h : (pretraceCircleSetoid τ k l P).r (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inl s))) :
    f r=f s := by
  have he:=pretraceCircleSetoid_le_physicalInvariantLabel τ k l hτ P C f hf h
  change physicalInvariantLabel τ k l hτ P C f hf (Sum.inr (Sum.inl r))=
    physicalInvariantLabel τ k l hτ P C f hf (Sum.inr (Sum.inl s)) at he
  rw [physicalInvariantLabel_outer,physicalInvariantLabel_outer] at he
  exact Option.some.inj he

end OuterTransfer
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `outer_pair_fibers` -/

section

/-! # Exact original outer fibers of every pretrace circle class

A terminal matching-pair label descends through the actual original
matching and physical internal circles. Thus every pretrace outer fiber
is precisely its two computed matching endpoints, and the true number of
outer pretrace classes is exactly the original number of copies.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport InitialRootedWick.RootSkeleton
namespace OuterTransfer
variable {B : Type} [Fintype B]

 theorem pretrace_outer_pair_iff (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) (r s : B×Fin 2) :
    (pretraceCircleSetoid τ k l P).r (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inl s)) ↔
      s=r ∨ s=(actualOuterMatching τ k l hτ P).val r := by
  classical
  let M:=actualOuterMatching τ k l hτ P
  let f : B×Fin 2→ Finset (B×Fin 2):=fun x => {x,M.val x}
  have hf (x) : f (M.val x)=f x := by
    dsimp only [f]
    rw [M.property.1]
    exact Finset.pair_comm _ _
  constructor
  · intro h
    have he:=pretrace_outer_invariant_label_eq τ k l hτ P (Finset (B×Fin 2)) f hf r s h
    have hs : s∈f s := Finset.mem_insert_self _ _
    rw [←he] at hs
    simpa only [f,Finset.mem_insert,Finset.mem_singleton,M] using hs
  · rintro (rfl|hs)
    · exact (pretraceCircleSetoid τ k l P).refl _
    · subst s
      exact (pretraceCircleSetoid τ k l P).symm
        (actualOuterMatching_pretrace_related τ k l hτ P r)

noncomputable def outerPretracePorts (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (r : B×Fin 2) : Finset (B×Fin 2) := by
  classical
  exact Finset.univ.filter (fun s =>
    (pretraceCircleSetoid τ k l P).r (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inl s)))

 theorem outerPretracePorts_eq_pair (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) (r : B×Fin 2) :
    outerPretracePorts τ k l P r={r,(actualOuterMatching τ k l hτ P).val r} := by
  classical
  ext s
  simp only [outerPretracePorts,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_insert,Finset.mem_singleton]
  exact pretrace_outer_pair_iff τ k l hτ P r s

 theorem outerPretracePorts_card_two (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) (r : B×Fin 2) :
    (outerPretracePorts τ k l P r).card=2 := by
  classical
  rw [outerPretracePorts_eq_pair τ k l hτ P r]
  exact Finset.card_pair ((actualOuterMatching τ k l hτ P).property.2 r).symm

 theorem pretraceOuterCircleClasses_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    (pretraceOuterCircleClasses τ k l P).card=Fintype.card B := by
  classical
  let f : B×Fin 2→ Quotient (pretraceCircleSetoid τ k l P):=
    fun r => Quotient.mk _ (Sum.inr (Sum.inl r))
  have hfiber (C) (hC : C∈pretraceOuterCircleClasses τ k l P) :
      (Finset.univ.filter (fun r : B×Fin 2 => f r=C)).card=2 := by
    obtain ⟨r,_,hr⟩:=Finset.mem_image.mp hC
    change f r=C at hr
    subst C
    have he : Finset.univ.filter (fun s : B×Fin 2 => f s=f r)=outerPretracePorts τ k l P r := by
      ext s
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,outerPretracePorts]
      constructor
      · intro hs
        exact (pretraceCircleSetoid τ k l P).symm (Quotient.exact hs)
      · intro hs
        exact (Quotient.sound hs).symm
    rw [he]
    exact outerPretracePorts_card_two τ k l hτ P r
  have hmaps : ((Finset.univ : Finset (B×Fin 2)) : Set (B×Fin 2)).MapsTo f
      (pretraceOuterCircleClasses τ k l P) := by
    intro r _
    exact pretrace_outer_mem τ k l P r
  have hh:=Finset.card_eq_sum_card_fiberwise (f:=f) (s:=Finset.univ)
    (t:=pretraceOuterCircleClasses τ k l P) hmaps
  have hsum : (∑C∈pretraceOuterCircleClasses τ k l P,
      (Finset.univ.filter (fun r : B×Fin 2 => f r=C)).card)=
        2*(pretraceOuterCircleClasses τ k l P).card := by
    calc
      _=∑C∈pretraceOuterCircleClasses τ k l P,(2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro C hC
        exact hfiber C hC
      _=_ := by simp [Nat.mul_comm]
  rw [hsum] at hh
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at hh
  omega

end OuterTransfer
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
