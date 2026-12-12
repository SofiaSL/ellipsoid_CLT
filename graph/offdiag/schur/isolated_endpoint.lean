import graph.offdiag.schur.cyclic.polynomial_moment
import Mathlib.Tactic.FinCases

/-!
# Isolated endpoint

This module collects the following parts, each in its own section:

- `isolated_endpoint_pair_fiber`: Literal isolation of the two original H2 endpoint factors of a Schur path. The retained factors keep all numerical coincidences. Isolation is a sector of the original full Wick pairing, not a claim ab
- `isolated_endpoint_weight`: The isolated original endpoint sector has exactly two H2 orientations and the true signed trace-free covariance. At arbitrary length its retained word is the original closed Gram word; only length zer
-/

/-! ## `isolated_endpoint_pair_fiber` -/

section

/-! Literal isolation of the two original H2 endpoint factors of a Schur
path. The retained factors keep all numerical coincidences. Isolation is
a sector of the original full Wick pairing, not a claim about every path. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPair
open InitialWrapHermite

variable {F : Type*} {d m : ℕ}

def endpointDegree (r : F → ℕ) : F ⊕ Fin 2 → ℕ := Sum.elim r (fun _ => 2)

def endpointLabel (label : F → Fin m × Fin d)
    (root : Fin 2 → Fin m × Fin d) : F ⊕ Fin 2 → Fin m × Fin d :=
  Sum.elim label root

def oldSlot (r : F → ℕ) (z : GlobalSlots r) : GlobalSlots (endpointDegree r) :=
  ⟨.inl z.1,z.2⟩

def rootSlot (r : F → ℕ) (z : GlobalSlots (fun _ : Fin 2 => 2)) :
    GlobalSlots (endpointDegree r) := ⟨.inr z.1,z.2⟩

def slotSumEquiv (r : F → ℕ) :
    GlobalSlots (endpointDegree r) ≃
      GlobalSlots r ⊕ GlobalSlots (fun _ : Fin 2 => 2) where
  toFun z := match z with
    | ⟨.inl f,k⟩ => .inl ⟨f,k⟩
    | ⟨.inr f,k⟩ => .inr ⟨f,k⟩
  invFun z := match z with
    | .inl z => oldSlot r z
    | .inr z => rootSlot r z
  left_inv z := by rcases z with ⟨f,k⟩; cases f <;> rfl
  right_inv z := by cases z <;> rfl

@[simp] theorem slotSumEquiv_old (r : F → ℕ) (z : GlobalSlots r) :
    slotSumEquiv r (oldSlot r z) = .inl z := rfl
@[simp] theorem slotSumEquiv_root (r : F → ℕ)
    (z : GlobalSlots (fun _ : Fin 2 => 2)) :
    slotSumEquiv r (rootSlot r z) = .inr z := rfl

theorem oldSlot_injective (r : F → ℕ) : Function.Injective (oldSlot r) := by
  intro z w h
  exact Sum.inl.inj (congrArg (slotSumEquiv r) h)

theorem rootSlot_injective (r : F → ℕ) : Function.Injective (rootSlot r) := by
  intro z w h
  exact Sum.inr.inj (congrArg (slotSumEquiv r) h)

def endpointTag : F ⊕ Fin 2 → Bool := Sum.elim (fun _ => false) (fun _ => true)

def EndpointClosed (r : F → ℕ) (label : F → Fin m × Fin d)
    (root : Fin 2 → Fin m × Fin d)
    (P : GlobalNumericPairing (endpointDegree r) (endpointLabel label root)) : Prop :=
  ∀ z,endpointTag (P.val.val z).1 = endpointTag z.1

abbrev IsolatedNumericPairing (r : F → ℕ) (label : F → Fin m × Fin d)
    (root : Fin 2 → Fin m × Fin d) :=
  {P : GlobalNumericPairing (endpointDegree r) (endpointLabel label root) //
    EndpointClosed r label root P}

private theorem old_mate_exists (r : F → ℕ) (label : F → Fin m × Fin d)
    (root : Fin 2 → Fin m × Fin d) (P : IsolatedNumericPairing r label root)
    (z : GlobalSlots r) :
    ∃ w : GlobalSlots r,P.val.val.val (oldSlot r z) = oldSlot r w := by
  rcases hm : P.val.val.val (oldSlot r z) with ⟨f,k⟩
  cases f with
  | inl f => exact ⟨⟨f,k⟩,rfl⟩
  | inr f =>
    have h := P.property (oldSlot r z)
    rw [hm] at h
    simp only [oldSlot,endpointTag,Sum.elim_inl,Sum.elim_inr] at h
    contradiction

private theorem root_mate_exists (r : F → ℕ) (label : F → Fin m × Fin d)
    (root : Fin 2 → Fin m × Fin d) (P : IsolatedNumericPairing r label root)
    (z : GlobalSlots (fun _ : Fin 2 => 2)) :
    ∃ w : GlobalSlots (fun _ : Fin 2 => 2),
      P.val.val.val (rootSlot r z) = rootSlot r w := by
  rcases hm : P.val.val.val (rootSlot r z) with ⟨f,k⟩
  cases f with
  | inr f => exact ⟨⟨f,k⟩,rfl⟩
  | inl f =>
    have h := P.property (rootSlot r z)
    rw [hm] at h
    simp only [rootSlot,endpointTag,Sum.elim_inl,Sum.elim_inr] at h
    contradiction

noncomputable def oldMate (r : F → ℕ) (label : F → Fin m × Fin d)
    (root : Fin 2 → Fin m × Fin d) (P : IsolatedNumericPairing r label root)
    (z : GlobalSlots r) : GlobalSlots r :=
  Classical.choose (old_mate_exists r label root P z)

noncomputable def rootMate (r : F → ℕ) (label : F → Fin m × Fin d)
    (root : Fin 2 → Fin m × Fin d) (P : IsolatedNumericPairing r label root)
    (z : GlobalSlots (fun _ : Fin 2 => 2)) : GlobalSlots (fun _ : Fin 2 => 2) :=
  Classical.choose (root_mate_exists r label root P z)

theorem oldMate_eval (r : F → ℕ) (label : F → Fin m × Fin d)
    (root : Fin 2 → Fin m × Fin d) (P : IsolatedNumericPairing r label root)
    (z : GlobalSlots r) :
    P.val.val.val (oldSlot r z) = oldSlot r (oldMate r label root P z) :=
  Classical.choose_spec (old_mate_exists r label root P z)

theorem rootMate_eval (r : F → ℕ) (label : F → Fin m × Fin d)
    (root : Fin 2 → Fin m × Fin d) (P : IsolatedNumericPairing r label root)
    (z : GlobalSlots (fun _ : Fin 2 => 2)) :
    P.val.val.val (rootSlot r z) = rootSlot r (rootMate r label root P z) :=
  Classical.choose_spec (root_mate_exists r label root P z)

private theorem oldMate_involutive (r : F → ℕ) (label : F → Fin m × Fin d)
    (root : Fin 2 → Fin m × Fin d) (P : IsolatedNumericPairing r label root) :
    Function.Involutive (oldMate r label root P) := by
  intro z
  apply oldSlot_injective r
  rw [←oldMate_eval,←oldMate_eval]
  exact P.val.val.property.1 (oldSlot r z)

private theorem rootMate_involutive (r : F → ℕ) (label : F → Fin m × Fin d)
    (root : Fin 2 → Fin m × Fin d) (P : IsolatedNumericPairing r label root) :
    Function.Involutive (rootMate r label root P) := by
  intro z
  apply rootSlot_injective r
  rw [←rootMate_eval,←rootMate_eval]
  exact P.val.val.property.1 (rootSlot r z)

noncomputable def retainedPairing (r : F → ℕ) (label : F → Fin m × Fin d)
    (root : Fin 2 → Fin m × Fin d) (P : IsolatedNumericPairing r label root) :
    GlobalNumericPairing r label := by
  let e : Equiv.Perm (GlobalSlots r) :=
    ⟨oldMate r label root P,oldMate r label root P,
      oldMate_involutive r label root P,oldMate_involutive r label root P⟩
  refine ⟨⟨e,oldMate_involutive r label root P,?_⟩,?_⟩
  · intro z hz
    have h := P.val.val.property.2 (oldSlot r z)
    rw [oldMate_eval] at h
    exact h (congrArg Sum.inl hz)
  · intro z
    have h := P.val.property (oldSlot r z)
    rw [oldMate_eval] at h
    exact h

noncomputable def endpointPairing (r : F → ℕ) (label : F → Fin m × Fin d)
    (root : Fin 2 → Fin m × Fin d) (P : IsolatedNumericPairing r label root) :
    GlobalNumericPairing (fun _ : Fin 2 => 2) root := by
  let e : Equiv.Perm (GlobalSlots (fun _ : Fin 2 => 2)) :=
    ⟨rootMate r label root P,rootMate r label root P,
      rootMate_involutive r label root P,rootMate_involutive r label root P⟩
  refine ⟨⟨e,rootMate_involutive r label root P,?_⟩,?_⟩
  · intro z hz
    have h := P.val.val.property.2 (rootSlot r z)
    rw [rootMate_eval] at h
    exact h (congrArg Sum.inr hz)
  · intro z
    have h := P.val.property (rootSlot r z)
    rw [rootMate_eval] at h
    exact h

noncomputable def gluePairing (r : F → ℕ) (label : F → Fin m × Fin d)
    (root : Fin 2 → Fin m × Fin d)
    (Q : GlobalNumericPairing r label)
    (R : GlobalNumericPairing (fun _ : Fin 2 => 2) root) :
    IsolatedNumericPairing r label root := by
  let e := (slotSumEquiv r).trans
    ((Equiv.sumCongr Q.val.val R.val.val).trans (slotSumEquiv r).symm)
  have hold (z : GlobalSlots r) : e (oldSlot r z) = oldSlot r (Q.val.val z) := rfl
  have hroot (z : GlobalSlots (fun _ : Fin 2 => 2)) :
      e (rootSlot r z) = rootSlot r (R.val.val z) := rfl
  have hi : Function.Involutive e := by
    intro z
    rcases z with ⟨f,k⟩
    cases f with
    | inl f =>
      change e (e (oldSlot r ⟨f,k⟩)) = _
      rw [hold,hold,Q.val.property.1]
      rfl
    | inr f =>
      change e (e (rootSlot r ⟨f,k⟩)) = _
      rw [hroot,hroot,R.val.property.1]
      rfl
  let raw : Wick.Pairing (fun z : GlobalSlots (endpointDegree r) => z.1) :=
    ⟨e,hi,by
      rintro ⟨f,k⟩
      cases f with
      | inl f =>
        change (e (oldSlot r ⟨f,k⟩)).1 ≠ .inl f
        rw [hold]
        exact fun h => Q.val.property.2 ⟨f,k⟩ (Sum.inl.inj h)
      | inr f =>
        change (e (rootSlot r ⟨f,k⟩)).1 ≠ .inr f
        rw [hroot]
        exact fun h => R.val.property.2 ⟨f,k⟩ (Sum.inr.inj h)⟩
  refine ⟨⟨raw,?_⟩,?_⟩
  · rintro ⟨f,k⟩
    cases f with
    | inl f => exact Q.property ⟨f,k⟩
    | inr f => exact R.property ⟨f,k⟩
  · rintro ⟨f,k⟩
    cases f <;> rfl

@[simp] theorem gluePairing_old (r : F → ℕ) (label : F → Fin m × Fin d)
    (root : Fin 2 → Fin m × Fin d) (Q : GlobalNumericPairing r label)
    (R : GlobalNumericPairing (fun _ : Fin 2 => 2) root) (z : GlobalSlots r) :
    (gluePairing r label root Q R).val.val.val (oldSlot r z) =
      oldSlot r (Q.val.val z) := rfl

@[simp] theorem gluePairing_root (r : F → ℕ) (label : F → Fin m × Fin d)
    (root : Fin 2 → Fin m × Fin d) (Q : GlobalNumericPairing r label)
    (R : GlobalNumericPairing (fun _ : Fin 2 => 2) root)
    (z : GlobalSlots (fun _ : Fin 2 => 2)) :
    (gluePairing r label root Q R).val.val.val (rootSlot r z) =
      rootSlot r (R.val.val z) := rfl

/-- Complete restriction/gluing inverse on the original factors. No sample
or coordinate injectivity is imposed on the retained word. -/
noncomputable def isolatedEndpointPairEquiv (r : F → ℕ)
    (label : F → Fin m × Fin d) (root : Fin 2 → Fin m × Fin d) :
    IsolatedNumericPairing r label root ≃
      GlobalNumericPairing r label × GlobalNumericPairing (fun _ : Fin 2 => 2) root where
  toFun P := (retainedPairing r label root P,endpointPairing r label root P)
  invFun Q := gluePairing r label root Q.1 Q.2
  left_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    apply Wick.Pairing.ext
    rintro ⟨f,k⟩
    cases f with
    | inl f =>
      change (gluePairing r label root (retainedPairing r label root P)
        (endpointPairing r label root P)).val.val.val (oldSlot r ⟨f,k⟩) = _
      rw [gluePairing_old]
      change oldSlot r (oldMate r label root P ⟨f,k⟩) = _
      exact (oldMate_eval r label root P ⟨f,k⟩).symm
    | inr f =>
      change (gluePairing r label root (retainedPairing r label root P)
        (endpointPairing r label root P)).val.val.val (rootSlot r ⟨f,k⟩) = _
      rw [gluePairing_root]
      change rootSlot r (rootMate r label root P ⟨f,k⟩) = _
      exact (rootMate_eval r label root P ⟨f,k⟩).symm
  right_inv Q := by
    apply Prod.ext
    · apply Subtype.ext
      apply Wick.Pairing.ext
      intro z
      apply oldSlot_injective r
      change oldSlot r (oldMate r label root (gluePairing r label root Q.1 Q.2) z) = _
      exact (oldMate_eval r label root (gluePairing r label root Q.1 Q.2) z).symm.trans
        (gluePairing_old r label root Q.1 Q.2 z)
    · apply Subtype.ext
      apply Wick.Pairing.ext
      intro z
      apply rootSlot_injective r
      change rootSlot r (rootMate r label root (gluePairing r label root Q.1 Q.2) z) = _
      exact (rootMate_eval r label root (gluePairing r label root Q.1 Q.2) z).symm.trans
        (gluePairing_root r label root Q.1 Q.2 z)

theorem isolatedEndpointPair_card (r : F → ℕ)
    (label : F → Fin m × Fin d) (root : Fin 2 → Fin m × Fin d) :
    Nat.card (IsolatedNumericPairing r label root) =
      Nat.card (GlobalNumericPairing r label) *
        Nat.card (GlobalNumericPairing (fun _ : Fin 2 => 2) root) := by
  rw [Nat.card_congr (isolatedEndpointPairEquiv r label root),Nat.card_prod]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPair

end

/-! ## `isolated_endpoint_weight` -/

section

/-! The isolated original endpoint sector has exactly two H2 orientations
and the true signed trace-free covariance. At arbitrary length its retained
word is the original closed Gram word; only length zero exhausts the full
path. Neither the MP tail nor a leading-family equality is substituted. -/
open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPair
open InitialWrapHermite GramRankOne

variable {d m : ℕ}

private theorem two_ne_eq_rev (a b : Fin 2) (h : b ≠ a) : b = a.rev := by
  fin_cases a <;> fin_cases b <;> simp_all

private theorem endpoint_color (root : Fin 2 → Fin m × Fin d)
    (P : GlobalNumericPairing (fun _ : Fin 2 => 2) root)
    (z : GlobalSlots (fun _ : Fin 2 => 2)) : (P.val.val z).1 = z.1.rev :=
  two_ne_eq_rev z.1 (P.val.val z).1 (P.val.property.2 z)

noncomputable def endpointPort (root : Fin 2 → Fin m × Fin d)
    (P : GlobalNumericPairing (fun _ : Fin 2 => 2) root) (v : Fin 2) : Fin 2 :=
  (P.val.val ⟨0,v⟩).2

private theorem endpoint_mate_zero (root : Fin 2 → Fin m × Fin d)
    (P : GlobalNumericPairing (fun _ : Fin 2 => 2) root) (v : Fin 2) :
    P.val.val ⟨0,v⟩ = ⟨1,endpointPort root P v⟩ := by
  apply Sigma.ext
  · simpa using endpoint_color root P ⟨0,v⟩
  · exact heq_of_eq rfl

private theorem endpointPort_injective (root : Fin 2 → Fin m × Fin d)
    (P : GlobalNumericPairing (fun _ : Fin 2 => 2) root) :
    Function.Injective (endpointPort root P) := by
  intro v w h
  have he : P.val.val ⟨0,v⟩ = P.val.val ⟨0,w⟩ :=
    (endpoint_mate_zero root P v).trans
      ((congrArg (fun t : Fin 2 => (⟨1,t⟩ : GlobalSlots (fun _ : Fin 2 => 2))) h).trans
        (endpoint_mate_zero root P w).symm)
  exact congrArg (fun z : GlobalSlots (fun _ : Fin 2 => 2) => z.2) (P.val.val.injective he)

noncomputable def endpointPermutation (root : Fin 2 → Fin m × Fin d)
    (P : GlobalNumericPairing (fun _ : Fin 2 => 2) root) : Equiv.Perm (Fin 2) :=
  Equiv.ofBijective (endpointPort root P)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨endpointPort_injective root P,rfl⟩)

theorem endpointPermutation_mate_zero (root : Fin 2 → Fin m × Fin d)
    (P : GlobalNumericPairing (fun _ : Fin 2 => 2) root) (v : Fin 2) :
    P.val.val ⟨0,v⟩ = ⟨1,endpointPermutation root P v⟩ := endpoint_mate_zero root P v

theorem endpointPermutation_mate_one (root : Fin 2 → Fin m × Fin d)
    (P : GlobalNumericPairing (fun _ : Fin 2 => 2) root) (v : Fin 2) :
    P.val.val ⟨1,v⟩ = ⟨0,(endpointPermutation root P).symm v⟩ := by
  have h := endpointPermutation_mate_zero root P ((endpointPermutation root P).symm v)
  rw [Equiv.apply_symm_apply] at h
  calc
    _ = P.val.val (P.val.val ⟨0,(endpointPermutation root P).symm v⟩) :=
      congrArg P.val.val h.symm
    _ = _ := P.val.property.1 _

theorem endpoint_labels_eq (root : Fin 2 → Fin m × Fin d)
    (P : GlobalNumericPairing (fun _ : Fin 2 => 2) root) : root 0 = root 1 := by
  have h := P.property (⟨0,0⟩ : GlobalSlots (fun _ : Fin 2 => 2))
  rw [endpointPermutation_mate_zero] at h
  exact h.symm

noncomputable def endpointOfPermutation (root : Fin 2 → Fin m × Fin d)
    (hroot : root 0 = root 1) (π : Equiv.Perm (Fin 2)) :
    GlobalNumericPairing (fun _ : Fin 2 => 2) root := by
  let f : GlobalSlots (fun _ : Fin 2 => 2) → GlobalSlots (fun _ : Fin 2 => 2) :=
    fun z => if z.1 = 0 then ⟨1,π z.2⟩ else ⟨0,π.symm z.2⟩
  have hi : Function.Involutive f := by
    rintro ⟨u,v⟩
    fin_cases u <;> simp [f]
  let e : Equiv.Perm (GlobalSlots (fun _ : Fin 2 => 2)) := ⟨f,f,hi,hi⟩
  refine ⟨⟨e,hi,?_⟩,?_⟩
  · rintro ⟨u,v⟩
    fin_cases u <;> simp [e,f]
  · rintro ⟨u,v⟩
    fin_cases u
    · change root (f ⟨0,v⟩).1 = root 0
      simpa only [f,ite_eq_left rfl] using hroot.symm
    · change root (f ⟨1,v⟩).1 = root 1
      simpa only [f,ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] using hroot

@[simp] theorem endpointOfPermutation_zero (root : Fin 2 → Fin m × Fin d)
    (hroot : root 0 = root 1) (π : Equiv.Perm (Fin 2)) (v : Fin 2) :
    (endpointOfPermutation root hroot π).val.val ⟨0,v⟩ = ⟨1,π v⟩ := rfl

@[simp] theorem endpointOfPermutation_one (root : Fin 2 → Fin m × Fin d)
    (hroot : root 0 = root 1) (π : Equiv.Perm (Fin 2)) (v : Fin 2) :
    (endpointOfPermutation root hroot π).val.val ⟨1,v⟩ = ⟨0,π.symm v⟩ := rfl

/-- Both original endpoint factors and every port orientation are recovered. -/
noncomputable def endpointPermutationEquiv (root : Fin 2 → Fin m × Fin d)
    (hroot : root 0 = root 1) :
    GlobalNumericPairing (fun _ : Fin 2 => 2) root ≃ Equiv.Perm (Fin 2) where
  toFun := endpointPermutation root
  invFun := endpointOfPermutation root hroot
  left_inv P := by
    apply Subtype.ext
    apply Wick.Pairing.ext
    rintro ⟨u,v⟩
    fin_cases u
    · exact (endpointPermutation_mate_zero root P v).symm
    · exact (endpointPermutation_mate_one root P v).symm
  right_inv π := by
    apply Equiv.ext
    intro v
    rfl

noncomputable def isolatedEndpointOrientationEquiv {F : Type*} (r : F → ℕ)
    (label : F → Fin m × Fin d) (root : Fin 2 → Fin m × Fin d)
    (hroot : root 0 = root 1) :
    IsolatedNumericPairing r label root ≃
      GlobalNumericPairing r label × Equiv.Perm (Fin 2) :=
  (isolatedEndpointPairEquiv r label root).trans
    (Equiv.prodCongr (Equiv.refl _) (endpointPermutationEquiv root hroot))

theorem endpointPairing_card (root : Fin 2 → Fin m × Fin d) :
    Nat.card (GlobalNumericPairing (fun _ : Fin 2 => 2) root) =
      if root 0 = root 1 then 2 else 0 := by
  by_cases h : root 0 = root 1
  · rw [ite_eq_left h,Nat.card_congr (endpointPermutationEquiv root h)]
    simp only [Nat.card_perm,Nat.card_fin]
    rfl
  · rw [ite_eq_right h]
    let : IsEmpty (GlobalNumericPairing (fun _ : Fin 2 => 2) root) :=
      ⟨fun P => h (endpoint_labels_eq root P)⟩
    exact Nat.card_of_isEmpty

private theorem endpointPairing_card_real (root : Fin 2 → Fin m × Fin d) :
    (Nat.card (GlobalNumericPairing (fun _ : Fin 2 => 2) root) : ℝ) =
      if root 0 = root 1 then 2 else 0 := by
  rw [endpointPairing_card]
  split_ifs <;> norm_num

private theorem sum_fin_two (f : Fin d → Fin d → ℝ) :
    (∑c : Fin 2 → Fin d,f (c 0) (c 1)) = ∑x : Fin d,∑y : Fin d,f x y := by
  have he := ((finTwoArrowEquiv (Fin d)).symm.sum_comp
    (fun c : Fin 2 → Fin d => f (c 0) (c 1))).symm
  refine he.trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rfl

/-- The full signed output-color sum, before taking any absolute value. -/
theorem endpoint_weighted_card (hd : d ≠ 0) (sample : Fin 2 → Fin m)
    (a b : Fin d) :
    (∑c : Fin 2 → Fin d,
      VerticalTraceFreeDiagonalWick.rootWeight ![a,b] c *
        (Nat.card (GlobalNumericPairing (fun _ : Fin 2 => 2)
          (fun u => (sample u,c u))) : ℝ)) =
      if sample 0 = sample 1 then 2 * diagonalCoordinateProjector d a b else 0 := by
  simp only [VerticalTraceFreeDiagonalWick.rootWeight,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    endpointPairing_card_real,Prod.mk.injEq]
  by_cases hs : sample 0 = sample 1
  · simp only [hs,true_and,ite_true]
    change (∑c : Fin 2 → Fin d,
      traceFreeDiagonalWeight a (c 0) * traceFreeDiagonalWeight b (c 1) *
        (if c 0 = c 1 then 2 else 0)) =
      2 * ((if a = b then 1 else 0) - (d : ℝ)⁻¹)
    have he := sum_fin_two (fun x y : Fin d =>
      traceFreeDiagonalWeight a x * traceFreeDiagonalWeight b y *
        (if x = y then 2 else 0))
    refine he.trans ?_
    have hsum : (∑x : Fin d,∑y : Fin d,
        traceFreeDiagonalWeight a x * traceFreeDiagonalWeight b y *
          (if x = y then 2 else 0)) =
        2 * ∑x : Fin d,traceFreeDiagonalWeight a x * traceFreeDiagonalWeight b x := by
      simp only [mul_ite,mul_zero,Finset.sum_ite_eq,
        Finset.mem_univ,ite_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hsum,sum_traceFreeDiagonalWeight_mul hd]
  · simp only [hs,false_and,ite_false,mul_zero,Finset.sum_const_zero]

abbrev PathIsolatedPairing {l : ℕ} (A : Fin (l+1) → Fin m)
    (D : Fin l → Fin d × Fin d) (c : Fin 2 → Fin d) :=
  IsolatedNumericPairing (fun _ : GramTraceFactor l => 1)
    (gramTraceCoordinate (VerticalRootPairGramWick.pathLabels A D))
    (fun u => (schurPathRootSamples A u,c u))

noncomputable def isolatedEndpointPathMass {l : ℕ} (A : Fin (l+1) → Fin m)
    (D : Fin l → Fin d × Fin d) (a b : Fin d) : ℝ :=
  ∑c : Fin 2 → Fin d,VerticalTraceFreeDiagonalWick.rootWeight ![a,b] c *
    (Nat.card (PathIsolatedPairing A D c) : ℝ) * (d : ℝ)⁻¹^(2*(l+1))

/-- Literal arbitrary-length boundary extraction. The remaining factor is
exactly the original Gram word at its original numerical labels. -/
theorem isolatedEndpointPathMass_eq_closed_gram (hd : d ≠ 0) {l : ℕ}
    (A : Fin (l+1) → Fin m) (D : Fin l → Fin d × Fin d) (a b : Fin d) :
    isolatedEndpointPathMass A D a b =
      if A 0 = A (Fin.last l) then
        (2 * (d : ℝ)⁻¹^2 * diagonalCoordinateProjector d a b) *
          ((Nat.card (GramTracePairing (VerticalRootPairGramWick.pathLabels A D)) : ℝ) *
            (d : ℝ)⁻¹^(2*l))
      else 0 := by
  have hcard (c : Fin 2 → Fin d) :
      (Nat.card (PathIsolatedPairing A D c) : ℝ) =
        (Nat.card (GramTracePairing (VerticalRootPairGramWick.pathLabels A D)) : ℝ) *
          (Nat.card (GlobalNumericPairing (fun _ : Fin 2 => 2)
            (fun u => (schurPathRootSamples A u,c u))) : ℝ) := by
    rw [isolatedEndpointPair_card,Nat.cast_mul]
  unfold isolatedEndpointPathMass
  simp_rw [hcard]
  have hsum := endpoint_weighted_card hd (schurPathRootSamples A) a b
  have hsplit : 2*(l+1) = 2*l+2 := by omega
  rw [hsplit,pow_add]
  calc
    _ = ((Nat.card (GramTracePairing (VerticalRootPairGramWick.pathLabels A D)) : ℝ) *
        (d : ℝ)⁻¹^(2*l) * (d : ℝ)⁻¹^2) *
        (∑c : Fin 2 → Fin d,VerticalTraceFreeDiagonalWick.rootWeight ![a,b] c *
          (Nat.card (GlobalNumericPairing (fun _ : Fin 2 => 2)
            (fun u => (schurPathRootSamples A u,c u))) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = _ := by
      rw [hsum]
      change _ * (if A 0 = A (Fin.last l) then _ else _) = _
      split_ifs <;> first | tauto | ring

theorem endpointClosed_zero_path (A : Fin 1 → Fin m) (D : Fin 0 → Fin d × Fin d)
    (c : Fin 2 → Fin d)
    (P : GlobalNumericPairing (endpointDegree (fun _ : GramTraceFactor 0 => 1))
      (endpointLabel (gramTraceCoordinate (VerticalRootPairGramWick.pathLabels A D))
        (fun u => (schurPathRootSamples A u,c u)))) :
    EndpointClosed (fun _ : GramTraceFactor 0 => 1)
      (gramTraceCoordinate (VerticalRootPairGramWick.pathLabels A D))
      (fun u => (schurPathRootSamples A u,c u)) P := by
  have ht (z : GlobalSlots (endpointDegree (fun _ : GramTraceFactor 0 => 1))) :
      endpointTag z.1 = true := by
    rcases z with ⟨f,k⟩
    cases f with
    | inl f => exact Fin.elim0 f.1
    | inr u => rfl
  intro z
  exact (ht (P.val.val z)).trans (ht z).symm

/-- At length zero the actual isolated endpoint sector exhausts the word. -/
noncomputable def zeroPathEndpointEquiv (A : Fin 1 → Fin m)
    (D : Fin 0 → Fin d × Fin d) (c : Fin 2 → Fin d) :
    GlobalNumericPairing (endpointDegree (fun _ : GramTraceFactor 0 => 1))
      (endpointLabel (gramTraceCoordinate (VerticalRootPairGramWick.pathLabels A D))
        (fun u => (schurPathRootSamples A u,c u))) ≃ PathIsolatedPairing A D c where
  toFun P := ⟨P,endpointClosed_zero_path A D c P⟩
  invFun P := P.val
  left_inv _ := rfl
  right_inv _ := rfl

private theorem traceFreeCoordinate_poly (hd : d ≠ 0) (i : Fin m) (a : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => traceFreeDiagonalCoordinate v i a) := by
  simp_rw [traceFreeDiagonalCoordinate_eq_weighted_centered_square hd]
  exact IsPolyFn.sum Finset.univ (fun c _ =>
    (centeredSquareCoordinate_isPolyFn (i,c)).smul (traceFreeDiagonalWeight a c))

/-- Actual zero-length block covariance, with the original two endpoint
H2 factors and their trace-free output projector. -/
theorem integral_schurCyclicPowerBlock_zero_entry (hd : d ≠ 0) (a b : Fin d) :
    (∫v : Fin m → Fin d → ℝ,schurCyclicPowerBlock v 0 a b ∂gaussianSample d m) =
      (2 * (m : ℝ) * (d : ℝ)⁻¹^2) * diagonalCoordinateProjector d a b := by
  have he (v : Fin m → Fin d → ℝ) : schurCyclicPowerBlock v 0 a b =
      ∑i : Fin m,traceFreeDiagonalCoordinate v i a * traceFreeDiagonalCoordinate v i b := by
    simp only [schurCyclicPowerBlock,pow_zero,Matrix.mul_one,Matrix.mul_apply,
      Matrix.transpose_apply,traceFreeDiagonalCoordinates]
  simp_rw [he]
  rw [integral_finsetSum]
  · simp_rw [integral_traceFreeDiagonalCoordinate_mul hd,ite_true]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      diagonalCoordinateProjector,traceFreeDiagonalWeight,one_div]
    ring
  · intro i _
    exact ((traceFreeCoordinate_poly hd i a).mul (traceFreeCoordinate_poly hd i b)).integrable

theorem integral_schurCyclicPowerBlock_zero_trace (hd : d ≠ 0) :
    (∫v : Fin m → Fin d → ℝ,(schurCyclicPowerBlock v 0).trace ∂gaussianSample d m) =
      (2 * (m : ℝ) * (d : ℝ)⁻¹^2) * ((d : ℝ)-1) := by
  change (∫v : Fin m → Fin d → ℝ,∑a : Fin d,schurCyclicPowerBlock v 0 a a
    ∂gaussianSample d m) = _
  rw [integral_finsetSum]
  · simp_rw [integral_schurCyclicPowerBlock_zero_entry hd]
    simp only [diagonalCoordinateProjector,traceFreeDiagonalWeight,ite_true,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    field_simp [hdR]

  · intro a _
    have he (v : Fin m → Fin d → ℝ) : schurCyclicPowerBlock v 0 a a =
        ∑i : Fin m,traceFreeDiagonalCoordinate v i a * traceFreeDiagonalCoordinate v i a := by
      simp only [schurCyclicPowerBlock,pow_zero,Matrix.mul_one,Matrix.mul_apply,
        Matrix.transpose_apply,traceFreeDiagonalCoordinates]
    simp_rw [he]
    exact (IsPolyFn.sum Finset.univ (fun i _ =>
      (traceFreeCoordinate_poly hd i a).mul (traceFreeCoordinate_poly hd i a))).integrable

/-- Exact one-block original cyclic Wick normalization. It includes the
constant-direction subtraction d-1 and the genuine factor gamma=2m/d². -/
theorem schurCyclicSignedWickMass_zero_one (hd : d ≠ 0) :
    schurCyclicSignedWickMass (fun _ : Fin 1 => 0) d m =
      (2 * (m : ℝ) * (d : ℝ)⁻¹^2) * ((d : ℝ)-1) := by
  have h := integral_schurCyclicPowerBlockProduct_trace_eq_signedWick (m := m) hd
    (fun _ : Fin 1 => 0) (by decide)
  have he : (∫v : Fin m → Fin d → ℝ,
      (List.ofFn (fun _ : Fin 1 => schurCyclicPowerBlock v 0)).prod.trace
      ∂gaussianSample d m) =
      (∫v : Fin m → Fin d → ℝ,(schurCyclicPowerBlock v 0).trace ∂gaussianSample d m) := by
    congr 1
    funext v
    simp
  exact h.symm.trans (he.trans (integral_schurCyclicPowerBlock_zero_trace hd))

theorem schurCyclicSignedWickMass_zero_one_calibrated (hd : d ≠ 0) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ) :
    schurCyclicSignedWickMass (fun _ : Fin 1 => 0) d m = γ*((d : ℝ)-1) := by
  rw [schurCyclicSignedWickMass_zero_one hd]
  have he : 2*(m : ℝ)*(d : ℝ)⁻¹^2 = γ := by
    simpa only [div_eq_mul_inv,inv_pow,mul_assoc] using hcal
  rw [he]


private theorem matrix_closed_open_walk_sum {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (n : ℕ) :
    (∑A : Fin (n+1) → α,
      if A 0 = A (Fin.last n) then matrixOpenWalkWeight M A else 0) = (M^n).trace := by
  rw [fin_function_sum_cons]
  change (∑a : α,∑t : Fin n → α,
    if a = (Fin.cons a t : Fin (n+1) → α) (Fin.last n)
      then matrixOpenWalkWeight M (Fin.cons a t) else 0) = ∑a : α,(M^n) a a
  apply Finset.sum_congr rfl
  intro a _
  have h := matrix_open_walk_fixed_start M (fun b => if b = a then 1 else 0) n a
  have he : ((M^n)*ᵥ(fun b => if b = a then 1 else 0)) a = (M^n) a a := by
    simp only [Matrix.mulVec,dotProduct,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [he] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : a = (Fin.cons a t : Fin (n+1) → α) (Fin.last n)
  · change (if a = (Fin.cons a t : Fin (n+1) → α) (Fin.last n) then _ else _) =
      _ * (if (Fin.cons a t : Fin (n+1) → α) (Fin.last n) = a then _ else _)
    rw [ite_eq_left ht,ite_eq_left ht.symm,mul_one]
  · change (if a = (Fin.cons a t : Fin (n+1) → α) (Fin.last n) then _ else _) =
      _ * (if (Fin.cons a t : Fin (n+1) → α) (Fin.last n) = a then _ else _)
    rw [ite_eq_right ht,ite_eq_right (Ne.symm ht),mul_zero]

noncomputable def closedOriginalGramWordMass (l d m : ℕ) : ℝ :=
  ∑A : Fin (l+1) → Fin m,∑D : Fin l → Fin d × Fin d,
    if A 0 = A (Fin.last l) ∧ (∀e,(D e).1 ≠ (D e).2) then
      (Nat.card (GramTracePairing (VerticalRootPairGramWick.pathLabels A D)) : ℝ) *
        (d : ℝ)⁻¹^(2*l)
    else 0

private theorem closed_gram_integrable {l : ℕ} (A : Fin (l+1) → Fin m)
    (D : Fin l → Fin d × Fin d) :
    Integrable (fun v : Fin m → Fin d → ℝ =>
      if A 0 = A (Fin.last l) ∧ (∀e,(D e).1 ≠ (D e).2) then
        gramTraceMonomial v (VerticalRootPairGramWick.pathLabels A D) else 0)
      (gaussianSample d m) := by
  by_cases h : A 0 = A (Fin.last l) ∧ (∀e,(D e).1 ≠ (D e).2)
  · simpa only [ite_eq_left h] using
      (gramTraceMonomial_isPolyFn (VerticalRootPairGramWick.pathLabels A D)).integrable
  · simp only [ite_eq_right h]
    exact integrable_const 0

/-- The extracted word is the ordinary closed ORIGINAL Gram word, with
no independent-tail replacement and with its zero-length value m. -/
theorem closedOriginalGramWordMass_eq_traceWickMoment (l d m : ℕ) :
    closedOriginalGramWordMass l d m = offdiagGramTraceWickMoment l d m := by
  have he (v : Fin m → Fin d → ℝ) :
      (∑A : Fin (l+1) → Fin m,∑D : Fin l → Fin d × Fin d,
        if A 0 = A (Fin.last l) ∧ (∀e,(D e).1 ≠ (D e).2) then
          gramTraceMonomial v (VerticalRootPairGramWick.pathLabels A D) else 0) =
        (offdiagGram v^l).trace := by
    calc
      _ = ∑A : Fin (l+1) → Fin m,
          if A 0 = A (Fin.last l) then matrixOpenWalkWeight (offdiagGram v) A else 0 := by
        apply Finset.sum_congr rfl
        intro A _
        by_cases hA : A 0 = A (Fin.last l)
        · simp only [hA,true_and,ite_true]
          exact (product_offdiagGram_entries v (fun e : Fin l =>
            (A e.castSucc,A e.succ))).symm
        · simp only [hA,false_and,ite_false,Finset.sum_const_zero]
      _ = _ := matrix_closed_open_walk_sum (offdiagGram v) l
  calc
    _ = ∑A : Fin (l+1) → Fin m,∑D : Fin l → Fin d × Fin d,
        ∫v : Fin m → Fin d → ℝ,
          (if A 0 = A (Fin.last l) ∧ (∀e,(D e).1 ≠ (D e).2) then
            gramTraceMonomial v (VerticalRootPairGramWick.pathLabels A D) else 0)
          ∂gaussianSample d m := by
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro D _
      by_cases h : A 0 = A (Fin.last l) ∧ (∀e,(D e).1 ≠ (D e).2)
      · simp only [ite_eq_left h]
        exact (integral_gramTraceMonomial (VerticalRootPairGramWick.pathLabels A D)).symm
      · simp only [ite_eq_right h,integral_zero]
    _ = ∫v : Fin m → Fin d → ℝ,
        (∑A : Fin (l+1) → Fin m,∑D : Fin l → Fin d × Fin d,
          if A 0 = A (Fin.last l) ∧ (∀e,(D e).1 ≠ (D e).2) then
            gramTraceMonomial v (VerticalRootPairGramWick.pathLabels A D) else 0)
        ∂gaussianSample d m := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro A _
        exact (integral_finsetSum _ (fun D _ => closed_gram_integrable A D)).symm
      · intro A _
        exact integrable_finsetSum _ (fun D _ => closed_gram_integrable A D)
    _ = ∫v : Fin m → Fin d → ℝ,(offdiagGram v^l).trace ∂gaussianSample d m := by
      simp_rw [he]
    _ = _ := integral_offdiagGram_trace_pow_eq l

noncomputable def isolatedEndpointSchurMass (l d m : ℕ) (a b : Fin d) : ℝ :=
  ∑A : Fin (l+1) → Fin m,∑D : Fin l → Fin d × Fin d,
    if ∀e,(D e).1 ≠ (D e).2 then isolatedEndpointPathMass A D a b else 0

/-- Exact isolated-boundary sector at arbitrary length. The retained
Gram factors remain coupled, and the factor 2/d^2 is the original H2
covariance. No exhaustion claim is made when l is positive. -/
theorem isolatedEndpointSchurMass_eq_traceWickMoment (hd : d ≠ 0)
    (l : ℕ) (a b : Fin d) :
    isolatedEndpointSchurMass l d m a b =
      (2 * (d : ℝ)⁻¹^2 * diagonalCoordinateProjector d a b) *
        offdiagGramTraceWickMoment l d m := by
  rw [←closedOriginalGramWordMass_eq_traceWickMoment]
  unfold isolatedEndpointSchurMass closedOriginalGramWordMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D _
  rw [isolatedEndpointPathMass_eq_closed_gram hd]
  split_ifs <;> first | tauto | ring


noncomputable def isolatedEndpointSchurPolynomialMass (p : ℝ[X]) (d m : ℕ)
    (a b : Fin d) : ℝ :=
  ∑l ∈ Finset.range (p.natDegree+1),p.coeff l * isolatedEndpointSchurMass l d m a b

/-- The complete signed polynomial of this ACTUAL endpoint sector is the
ordinary original Gram polynomial trace. Every coefficient is summed
before any bound; this is not an MP-law or independent-family premise. -/
theorem isolatedEndpointSchurPolynomialMass_eq_gram_trace (hd : d ≠ 0)
    (p : ℝ[X]) (a b : Fin d) :
    isolatedEndpointSchurPolynomialMass p d m a b =
      (2 * (d : ℝ)⁻¹^2 * diagonalCoordinateProjector d a b) *
        (∫v : Fin m → Fin d → ℝ,(aeval (offdiagGram v) p).trace ∂gaussianSample d m) := by
  rw [integral_offdiagGram_polynomial_trace_eq]
  unfold isolatedEndpointSchurPolynomialMass
  simp_rw [isolatedEndpointSchurMass_eq_traceWickMoment hd]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPair

end
