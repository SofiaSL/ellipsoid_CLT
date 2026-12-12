import Mathlib.Data.Setoid.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Data.Fintype.Card

/-!
# Permutation

This module collects the following parts, each in its own section:

- `cycle_insertion`: Inserting one position into a permutation edge preserves its cycles
- `cycle_transport`: Exact orbit quotients under conjugacy and invariant-piece assembly
- `bool_potentials`: Exact independent twists on permutation cycles
-/

/-! ## `cycle_insertion` -/

section

/-! # Inserting one position into a permutation edge preserves its cycles

For a target t, the new position none is inserted before t in its existing
cycle. Collapsing none back to t and retaining every old position give an
explicit equivalence of the generated orbit quotients. No finiteness or
cycle-count assumption is used in the construction.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.FinitePermutationCycles

def orbitSetoid {A : Type*} (P : Equiv.Perm A) : Setoid A :=
  Relation.EqvGen.setoid (fun a b => a=P b)

theorem orbit_step {A : Type*} (P : Equiv.Perm A) (a : A) :
    (orbitSetoid P).r (P a) a := Relation.EqvGen.rel _ _ rfl

noncomputable def insertTargetPermutation {A : Type*} (P : Equiv.Perm A) (t : A) :
    Equiv.Perm (Option A) :=
  (Equiv.optionCongr P).trans (Equiv.swap none (some t))

@[simp] theorem insertTargetPermutation_none {A : Type*} (P : Equiv.Perm A) (t : A) :
    insertTargetPermutation P t none=some t := by
  change Equiv.swap none (some t) none=some t
  exact Equiv.swap_apply_left _ _

theorem insertTargetPermutation_some {A : Type*} (P : Equiv.Perm A) (t a : A) :
    insertTargetPermutation P t (some a)=if P a=t then none else some (P a) := by
  classical
  change Equiv.swap none (some t) (some (P a))=_
  rw [Equiv.swap_apply_def]
  simp only [Option.some_ne_none,ite_false,Option.some.injEq]

def collapseTarget {A : Type*} (t : A) : Option A → A
  | none => t
  | some a => a

theorem collapseTarget_preserves_orbit {A : Type*} (P : Equiv.Perm A) (t : A) :
    orbitSetoid (insertTargetPermutation P t)≤ Setoid.comap (collapseTarget t) (orbitSetoid P) := by
  apply Setoid.eqvGen_le
  intro a b h
  subst a
  change (orbitSetoid P).r (collapseTarget t (insertTargetPermutation P t b)) (collapseTarget t b)
  cases b with
  | none => rw [insertTargetPermutation_none];exact (orbitSetoid P).refl _
  | some b =>
    rw [insertTargetPermutation_some]
    split_ifs with h
    · change (orbitSetoid P).r t b
      rw [←h]
      exact orbit_step P b
    · exact orbit_step P b

theorem some_preserves_orbit {A : Type*} (P : Equiv.Perm A) (t : A) :
    orbitSetoid P≤ Setoid.comap Option.some (orbitSetoid (insertTargetPermutation P t)) := by
  classical
  apply Setoid.eqvGen_le
  intro a b h
  subst a
  change (orbitSetoid (insertTargetPermutation P t)).r (some (P b)) (some b)
  have hstep := orbit_step (insertTargetPermutation P t) (some b)
  rw [insertTargetPermutation_some] at hstep
  by_cases h : P b=t
  · rw [ite_eq_left h] at hstep
    have hn := orbit_step (insertTargetPermutation P t) none
    rw [insertTargetPermutation_none] at hn
    rw [h]
    exact (orbitSetoid (insertTargetPermutation P t)).trans hn hstep
  · rw [ite_eq_right h] at hstep
    exact hstep

noncomputable def insertTargetQuotientEquiv {A : Type*} (P : Equiv.Perm A) (t : A) :
    Quotient (orbitSetoid (insertTargetPermutation P t)) ≃ Quotient (orbitSetoid P) where
  toFun := Quotient.map (collapseTarget t) (fun _ _ h => collapseTarget_preserves_orbit P t h)
  invFun := Quotient.map Option.some (fun _ _ h => some_preserves_orbit P t h)
  left_inv C := by
    induction C using Quotient.inductionOn with
    | h a =>
      change Quotient.mk (orbitSetoid (insertTargetPermutation P t))
        (some (collapseTarget t a))=Quotient.mk (orbitSetoid (insertTargetPermutation P t)) a
      apply Quotient.sound
      cases a with
      | none =>
        have hn := orbit_step (insertTargetPermutation P t) none
        simpa only [insertTargetPermutation_none,collapseTarget] using hn
      | some a => exact (orbitSetoid (insertTargetPermutation P t)).refl _
  right_inv C := by
    induction C using Quotient.inductionOn with
    | h a => rfl

/-- Inserting a new point into an existing cycle changes no orbit class. -/
theorem insertTarget_cycle_card {A : Type*} (P : Equiv.Perm A) (t : A) :
    Nat.card (Quotient (orbitSetoid (insertTargetPermutation P t)))=
      Nat.card (Quotient (orbitSetoid P)) :=
  Nat.card_congr (insertTargetQuotientEquiv P t)

end EllipsoidFitting.Graph.FinitePermutationCycles

end

/-! ## `cycle_transport` -/

section

/-! # Exact orbit quotients under conjugacy and invariant-piece assembly

Intertwining equivalences transport generated permutation cycles. A sigma
of independent permutations has exactly the disjoint sum of their actual
orbit classes. These are quotient equivalences before any cardinal bound.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FinitePermutationCycles

private theorem orbit_le_comap_of_intertwines {A B : Type*}
    (P : Equiv.Perm A) (Q : Equiv.Perm B) (f : A → B)
    (h : ∀ a,f (P a)=Q (f a)) : orbitSetoid P≤ Setoid.comap f (orbitSetoid Q) := by
  apply Setoid.eqvGen_le
  intro a b hab
  subst a
  change (orbitSetoid Q).r (f (P b)) (f b)
  rw [h]
  exact orbit_step Q _

noncomputable def orbitQuotientEquivOfIntertwines {A B : Type*}
    (P : Equiv.Perm A) (Q : Equiv.Perm B) (e : A ≃ B)
    (h : ∀ a,e (P a)=Q (e a)) : Quotient (orbitSetoid P) ≃ Quotient (orbitSetoid Q) := by
  have hback (b : B) : e.symm (Q b)=P (e.symm b) := by
    apply e.injective
    rw [e.apply_symm_apply,h,e.apply_symm_apply]
  exact {
    toFun := Quotient.map e (fun _ _ hab => orbit_le_comap_of_intertwines P Q e h hab)
    invFun := Quotient.map e.symm (fun _ _ hab => orbit_le_comap_of_intertwines Q P e.symm hback hab)
    left_inv := by
      intro C
      induction C using Quotient.inductionOn with
      | h a => change Quotient.mk (orbitSetoid P) (e.symm (e a))=_;rw [e.symm_apply_apply]
    right_inv := by
      intro C
      induction C using Quotient.inductionOn with
      | h b => change Quotient.mk (orbitSetoid Q) (e (e.symm b))=_;rw [e.apply_symm_apply] }

theorem orbit_card_of_intertwines {A B : Type*}
    (P : Equiv.Perm A) (Q : Equiv.Perm B) (e : A ≃ B)
    (h : ∀ a,e (P a)=Q (e a)) :
    Nat.card (Quotient (orbitSetoid P))=Nat.card (Quotient (orbitSetoid Q)) :=
  Nat.card_congr (orbitQuotientEquivOfIntertwines P Q e h)

def sigmaOrbitLabel {I : Type*} {A : I → Type*} (P : ∀ i,Equiv.Perm (A i)) :
    (Σ i,A i) → Σ i,Quotient (orbitSetoid (P i)) :=
  fun x => ⟨x.1,Quotient.mk (orbitSetoid (P x.1)) x.2⟩

theorem sigmaOrbitSetoid_eq {I : Type*} {A : I → Type*} (P : ∀ i,Equiv.Perm (A i)) :
    orbitSetoid (Equiv.sigmaCongrRight P)=Setoid.ker (sigmaOrbitLabel P) := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b h
    subst a
    exact congrArg (Sigma.mk b.1) (Quotient.sound (orbit_step (P b.1) b.2))
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    have hij : i=j := congrArg Sigma.fst h
    subst j
    have hq : Quotient.mk (orbitSetoid (P i)) a=Quotient.mk (orbitSetoid (P i)) b :=
      eq_of_heq (Sigma.mk.inj h).2
    have hle : orbitSetoid (P i)≤ Setoid.comap (Sigma.mk i)
        (orbitSetoid (Equiv.sigmaCongrRight P)) := by
      apply Setoid.eqvGen_le
      intro a b hab
      subst a
      exact orbit_step (Equiv.sigmaCongrRight P) ⟨i,b⟩
    exact hle (Quotient.exact hq)

theorem sigmaOrbitLabel_surjective {I : Type*} {A : I → Type*} (P : ∀ i,Equiv.Perm (A i)) :
    Function.Surjective (sigmaOrbitLabel P) := by
  rintro ⟨i,C⟩
  induction C using Quotient.inductionOn with
  | h a => exact ⟨⟨i,a⟩,rfl⟩

noncomputable def sigmaOrbitQuotientEquiv {I : Type*} {A : I → Type*}
    (P : ∀ i,Equiv.Perm (A i)) :
    Quotient (orbitSetoid (Equiv.sigmaCongrRight P)) ≃ Σ i,Quotient (orbitSetoid (P i)) :=
  (Quotient.congrRight (Setoid.ext_iff.mp (sigmaOrbitSetoid_eq P))).trans
    (Setoid.quotientKerEquivOfSurjective (sigmaOrbitLabel P) (sigmaOrbitLabel_surjective P))

theorem sigmaOrbit_card {I : Type*} [Fintype I] {A : I → Type*} [∀ i,Finite (A i)]
    (P : ∀ i,Equiv.Perm (A i)) :
    Nat.card (Quotient (orbitSetoid (Equiv.sigmaCongrRight P)))=
      ∑ i,Nat.card (Quotient (orbitSetoid (P i))) := by
  rw [Nat.card_congr (sigmaOrbitQuotientEquiv P),Nat.card_sigma]

theorem orbit_card_sigma_of_intertwines {I B : Type*} [Fintype I]
    {A : I → Type*} [∀ i,Finite (A i)] (P : ∀ i,Equiv.Perm (A i))
    (Q : Equiv.Perm B) (e : (Σ i,A i) ≃ B)
    (h : ∀ a,e (Equiv.sigmaCongrRight P a)=Q (e a)) :
    Nat.card (Quotient (orbitSetoid Q))=∑ i,Nat.card (Quotient (orbitSetoid (P i))) :=
  (orbit_card_of_intertwines (Equiv.sigmaCongrRight P) Q e h).symm.trans (sigmaOrbit_card P)

end EllipsoidFitting.Graph.FinitePermutationCycles

end

/-! ## `bool_potentials` -/

section

/-! # Exact independent twists on permutation cycles

A potential is fixed to zero at one actual representative of every cycle.
Its edge coboundary is injective on these normalized potentials. The number
of independent literal Bool choices is exactly vertices minus cycles.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.FinitePermutationCycles

noncomputable local instance boolPotentialQuotientFintype {k : ℕ}
    (P : Equiv.Perm (Fin k)) : Fintype (Quotient (orbitSetoid P)) := Fintype.ofFinite _

noncomputable def IsOrbitRoot {k : ℕ} (P : Equiv.Perm (Fin k)) (i : Fin k) : Prop :=
  i=Quotient.out (Quotient.mk (orbitSetoid P) i)

abbrev OrbitFreePosition {k : ℕ} (P : Equiv.Perm (Fin k)) := {i : Fin k // ¬IsOrbitRoot P i}
abbrev NormalizedBoolPotential {k : ℕ} (P : Equiv.Perm (Fin k)) :=
  {t : Fin k → Bool // ∀i,IsOrbitRoot P i → t i=false}

noncomputable def orbitRootQuotientEquiv {k : ℕ} (P : Equiv.Perm (Fin k)) :
    {i : Fin k // IsOrbitRoot P i} ≃ Quotient (orbitSetoid P) where
  toFun i := Quotient.mk (orbitSetoid P) i.val
  invFun C := ⟨Quotient.out C,by unfold IsOrbitRoot;rw [Quotient.out_eq]⟩
  left_inv i := Subtype.ext i.property.symm
  right_inv C := Quotient.out_eq C

theorem orbitFreePosition_card {k : ℕ} (P : Equiv.Perm (Fin k)) :
    Nat.card (OrbitFreePosition P)=k-Nat.card (Quotient (orbitSetoid P)) := by
  classical
  have hroot := Nat.card_congr (orbitRootQuotientEquiv P)
  have hfree := Fintype.card_subtype_compl (IsOrbitRoot P)
  simpa only [←Nat.card_eq_fintype_card,Nat.card_fin,hroot] using hfree

noncomputable def normalizedBoolPotentialEquiv {k : ℕ} (P : Equiv.Perm (Fin k)) :
    NormalizedBoolPotential P ≃ (OrbitFreePosition P → Bool) where
  toFun t i := t.val i.val
  invFun f := ⟨fun i => if h : IsOrbitRoot P i then false else f ⟨i,h⟩,
    by intro i hi;simp only [dite_eq_left hi]⟩
  left_inv t := by
    apply Subtype.ext
    funext i
    by_cases h : IsOrbitRoot P i
    · simp only [dite_eq_left h,t.property i h]
    · simp only [dite_eq_right h]
  right_inv f := by
    funext i
    simp only [dite_eq_right i.property]

theorem normalizedBoolPotential_card {k : ℕ} (P : Equiv.Perm (Fin k)) :
    Nat.card (NormalizedBoolPotential P)=2^(k-Nat.card (Quotient (orbitSetoid P))) := by
  classical
  calc
    _=Nat.card (OrbitFreePosition P → Bool) := Nat.card_congr (normalizedBoolPotentialEquiv P)
    _=2^Nat.card (OrbitFreePosition P) := by
      simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool]
    _=_ := by rw [orbitFreePosition_card]

def boolCoboundary {k : ℕ} (P : Equiv.Perm (Fin k)) (t : Fin k → Bool) (i : Fin k) : Bool :=
  Bool.xor (t i) (t (P i))

private theorem xor_difference (a b c d : Bool) (h : Bool.xor a b=Bool.xor c d) :
    Bool.xor a c=Bool.xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Equal edge twists differ by a constant on each actual permutation
cycle. Fixing the representative removes exactly that cycle ambiguity. -/
theorem boolCoboundary_normalized_injective {k : ℕ} (P : Equiv.Perm (Fin k)) :
    Function.Injective (fun t : NormalizedBoolPotential P => boolCoboundary P t.val) := by
  intro t s h
  have hdiff (i : Fin k) : Bool.xor (t.val i) (s.val i)=Bool.xor (t.val (P i)) (s.val (P i)) :=
    xor_difference _ _ _ _ (congrFun h i)
  have hle : orbitSetoid P≤ Setoid.ker (fun i => Bool.xor (t.val i) (s.val i)) := by
    apply Setoid.eqvGen_le
    intro a b hab
    subst a
    exact (hdiff b).symm
  apply Subtype.ext
  funext i
  let C := Quotient.mk (orbitSetoid P) i
  let j := Quotient.out C
  have hj : IsOrbitRoot P j := by
    unfold IsOrbitRoot
    change Quotient.out C=Quotient.out (Quotient.mk (orbitSetoid P) (Quotient.out C))
    rw [Quotient.out_eq]
  have hij : (orbitSetoid P).r i j := Quotient.exact (Quotient.out_eq C).symm
  have hz : Bool.xor (t.val i) (s.val i)=false := by
    have hh := hle hij
    change Bool.xor (t.val i) (s.val i)=Bool.xor (t.val j) (s.val j) at hh
    simpa only [t.property j hj,s.property j hj,Bool.xor_false] using hh
  have hbool (a b : Bool) (hab : Bool.xor a b=false) : a=b := by
    cases a <;> cases b <;> cases hab <;> rfl
  exact hbool _ _ hz

end EllipsoidFitting.Graph.FinitePermutationCycles

end
