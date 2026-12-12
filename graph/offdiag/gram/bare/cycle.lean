import graph.offdiag.gram.fresh.sample

/-!
# Cycle

This module collects the following parts, each in its own section:

- `cycle_raw`: Literal original Gaussian matching of a two-revolution bare cycle
- `cycle_coordinate_kernel`: The genuine coordinate classes of a literal bare cycle
- `cycle_sample_kernel`: Exact sample kernel of the literal two-revolution matching
-/

/-! ## `cycle_raw` -/

section

/-! # Literal original Gaussian matching of a two-revolution bare cycle

Each half-period edge has an independently retained Fin2 permutation.
The same permutation acts at its source and target endpoints; the reverse
half uses its inverse. All four original factor colors are retained.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramBareCyclePortCoordinates (ell : ℕ) := ((Fin ell⊕Fin ell)×Fin 2)×Fin 2

def gramBareCyclePortMate (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2)) :
    GramBareCyclePortCoordinates ell → GramBareCyclePortCoordinates ell
  | ((.inl i,s),u) => ((.inr i,s),π i u)
  | ((.inr i,s),u) => ((.inl i,s),(π i).symm u)

 theorem gramBareCyclePortMate_involutive (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2)) :
    Function.Involutive (gramBareCyclePortMate ell π) := by
  rintro ⟨⟨e,s⟩,u⟩
  cases e <;> simp only [gramBareCyclePortMate,Equiv.symm_apply_apply,Equiv.apply_symm_apply]

def gramBareCycleSlotEquiv (ell : ℕ) : GramBareCyclePortCoordinates ell ≃ GramWickSlot (ell+ell) :=
  (Equiv.prodCongr (Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin 2))) (Equiv.refl (Fin 2))).trans
    (gramEndpointSlotEquiv (ell+ell))

@[simp] theorem gramBareCycleSlotEquiv_left (ell : ℕ) (i : Fin ell) (s u : Fin 2) :
    gramBareCycleSlotEquiv ell ((.inl i,s),u)=gramEndpointSlot (i.castAdd ell,s) u := rfl
@[simp] theorem gramBareCycleSlotEquiv_right (ell : ℕ) (i : Fin ell) (s u : Fin 2) :
    gramBareCycleSlotEquiv ell ((.inr i,s),u)=gramEndpointSlot (i.natAdd ell,s) u := rfl

 theorem gramBareCycleSlotEquiv_edge (ell : ℕ) (x : GramBareCyclePortCoordinates ell) :
    (gramBareCycleSlotEquiv ell x).1.1=finSumFinEquiv x.1.1 := by
  exact gramEndpointSlot_edge (finSumFinEquiv x.1.1,x.1.2) x.2

noncomputable def gramBareCyclePerm (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2)) :
    Equiv.Perm (GramWickSlot (ell+ell)) :=
  (gramBareCycleSlotEquiv ell).symm.trans
    (((gramBareCyclePortMate_involutive ell π).toPerm (gramBareCyclePortMate ell π)).trans
      (gramBareCycleSlotEquiv ell))

 theorem gramBareCyclePerm_apply (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2))
    (x : GramBareCyclePortCoordinates ell) :
    gramBareCyclePerm ell π (gramBareCycleSlotEquiv ell x)=
      gramBareCycleSlotEquiv ell (gramBareCyclePortMate ell π x) := by
  simp only [gramBareCyclePerm,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

noncomputable def gramBareCycleRawPairing (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2)) :
    GramRawPairing (ell+ell) := by
  refine ⟨gramBareCyclePerm ell π,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := (gramBareCycleSlotEquiv ell).surjective x
    rw [gramBareCyclePerm_apply,gramBareCyclePerm_apply,gramBareCyclePortMate_involutive]
  · intro x h
    obtain ⟨y,rfl⟩ := (gramBareCycleSlotEquiv ell).surjective x
    rw [gramBareCyclePerm_apply] at h
    have he := congrArg (fun f : GramTraceFactor (ell+ell) => f.1) h
    rw [gramBareCycleSlotEquiv_edge,gramBareCycleSlotEquiv_edge] at he
    have hh := finSumFinEquiv.injective he
    rcases y with ⟨⟨e,s⟩,u⟩
    cases e <;> cases hh

@[simp] theorem gramBareCycleRawPairing_left (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2))
    (i : Fin ell) (s u : Fin 2) :
    (gramBareCycleRawPairing ell π).val (gramEndpointSlot (i.castAdd ell,s) u)=
      gramEndpointSlot (i.natAdd ell,s) (π i u) := by
  exact gramBareCyclePerm_apply ell π ((.inl i,s),u)

@[simp] theorem gramBareCycleRawPairing_right (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2))
    (i : Fin ell) (s u : Fin 2) :
    (gramBareCycleRawPairing ell π).val (gramEndpointSlot (i.natAdd ell,s) u)=
      gramEndpointSlot (i.castAdd ell,s) ((π i).symm u) := by
  exact gramBareCyclePerm_apply ell π ((.inr i,s),u)

 theorem gramBareCycleRawPairing_injective (ell : ℕ) : Function.Injective (gramBareCycleRawPairing ell) := by
  intro π τ h
  funext i
  apply Equiv.ext
  intro u
  have hm := congrArg (fun P : GramRawPairing (ell+ell) =>
    P.val (gramEndpointSlot (i.castAdd ell,0) u)) h
  rw [gramBareCycleRawPairing_left,gramBareCycleRawPairing_left] at hm
  simpa only [gramEndpointSlot_port] using congrArg gramSlotPort hm

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cycle_coordinate_kernel` -/

section

/-! # The genuine coordinate classes of a literal bare cycle

Each half-period block retains two distinct actual coordinate classes.
The class label normalizes its reverse-half port by the original Fin2
permutation. Both kernel directions follow from the original mate itself.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramBareCycleCoordinateLabel (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2))
    (c : GramCoordinateOccurrence (ell+ell)) : Fin ell×Fin 2 :=
  match finSumFinEquiv.symm c.1 with
  | .inl i => (i,c.2)
  | .inr i => (i,(π i).symm c.2)

@[simp] theorem gramBareCycleCoordinateLabel_left (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2))
    (i : Fin ell) (u : Fin 2) : gramBareCycleCoordinateLabel ell π (i.castAdd ell,u)=(i,u) := by
  simp only [gramBareCycleCoordinateLabel,finSumFinEquiv_symm_apply_castAdd]
@[simp] theorem gramBareCycleCoordinateLabel_right (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2))
    (i : Fin ell) (u : Fin 2) : gramBareCycleCoordinateLabel ell π (i.natAdd ell,u)=(i,(π i).symm u) := by
  simp only [gramBareCycleCoordinateLabel,finSumFinEquiv_symm_apply_natAdd]

 theorem gramBareCycleCoordinateSetoid_le_label_kernel (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2)) :
    gramCoordinateSetoid (gramBareCycleRawPairing ell π)≤ Setoid.ker (gramBareCycleCoordinateLabel ell π) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    obtain ⟨⟨⟨e,s⟩,u⟩,rfl⟩ := (gramBareCycleSlotEquiv ell).surjective x
    cases e with
    | inl i =>
      change gramBareCycleCoordinateLabel ell π
          (gramFactorCoordinate ((gramBareCycleRawPairing ell π).val (gramEndpointSlot (i.castAdd ell,s) u)).1)=
        gramBareCycleCoordinateLabel ell π (gramFactorCoordinate (gramEndpointSlot (i.castAdd ell,s) u).1)
      rw [gramBareCycleRawPairing_left,gramEndpointSlot_coordinate,gramEndpointSlot_coordinate,
        gramBareCycleCoordinateLabel_right,gramBareCycleCoordinateLabel_left,Equiv.symm_apply_apply]
    | inr i =>
      change gramBareCycleCoordinateLabel ell π
          (gramFactorCoordinate ((gramBareCycleRawPairing ell π).val (gramEndpointSlot (i.natAdd ell,s) u)).1)=
        gramBareCycleCoordinateLabel ell π (gramFactorCoordinate (gramEndpointSlot (i.natAdd ell,s) u).1)
      rw [gramBareCycleRawPairing_right,gramEndpointSlot_coordinate,gramEndpointSlot_coordinate,
        gramBareCycleCoordinateLabel_right,gramBareCycleCoordinateLabel_left]

 theorem gramBareCycleCoordinateSetoid_normalize (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2))
    (c : GramCoordinateOccurrence (ell+ell)) :
    (gramCoordinateSetoid (gramBareCycleRawPairing ell π)).r c
      ((gramBareCycleCoordinateLabel ell π c).1.castAdd ell,(gramBareCycleCoordinateLabel ell π c).2) := by
  rcases c with ⟨e,u⟩
  obtain ⟨e,rfl⟩ := (finSumFinEquiv : Fin ell⊕Fin ell≃Fin (ell+ell)).surjective e
  cases e with
  | inl i =>
    rw [finSumFinEquiv_apply_left,gramBareCycleCoordinateLabel_left]
  | inr i =>
    rw [finSumFinEquiv_apply_right,gramBareCycleCoordinateLabel_right]
    have hg := Relation.EqvGen.rel _ _ (GramCoordinateStep.mate
      (P := gramBareCycleRawPairing ell π) (gramEndpointSlot (i.castAdd ell,0) ((π i).symm u)))
    change (gramCoordinateSetoid (gramBareCycleRawPairing ell π)).r
      (gramFactorCoordinate ((gramBareCycleRawPairing ell π).val
        (gramEndpointSlot (i.castAdd ell,0) ((π i).symm u))).1)
      (gramFactorCoordinate (gramEndpointSlot (i.castAdd ell,0) ((π i).symm u)).1) at hg
    rw [gramBareCycleRawPairing_left,gramEndpointSlot_coordinate,gramEndpointSlot_coordinate,
      Equiv.apply_symm_apply] at hg
    exact hg

 theorem gramBareCycleCoordinateLabel_kernel_le (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2)) :
    Setoid.ker (gramBareCycleCoordinateLabel ell π)≤ gramCoordinateSetoid (gramBareCycleRawPairing ell π) := by
  intro a b h
  let R := gramCoordinateSetoid (gramBareCycleRawPairing ell π)
  have he := congrArg (fun c : Fin ell×Fin 2 => (c.1.castAdd ell,c.2)) h
  apply R.trans (gramBareCycleCoordinateSetoid_normalize ell π a)
  rw [he]
  exact R.symm (gramBareCycleCoordinateSetoid_normalize ell π b)

 theorem gramBareCycleCoordinateSetoid_eq_label_kernel (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2)) :
    gramCoordinateSetoid (gramBareCycleRawPairing ell π)=Setoid.ker (gramBareCycleCoordinateLabel ell π) :=
  le_antisymm (gramBareCycleCoordinateSetoid_le_label_kernel ell π)
    (gramBareCycleCoordinateLabel_kernel_le ell π)

noncomputable def gramBareCycleCoordinateQuotientMap (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2)) :
    Quotient (gramCoordinateSetoid (gramBareCycleRawPairing ell π)) → Fin ell×Fin 2 :=
  Quotient.lift (gramBareCycleCoordinateLabel ell π)
    (fun _ _ h => gramBareCycleCoordinateSetoid_le_label_kernel ell π h)

noncomputable def gramBareCycleCoordinateQuotientEquiv (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2)) :
    Quotient (gramCoordinateSetoid (gramBareCycleRawPairing ell π)) ≃ Fin ell×Fin 2 := by
  apply Equiv.ofBijective (gramBareCycleCoordinateQuotientMap ell π)
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b => intro h;exact Quotient.sound (gramBareCycleCoordinateLabel_kernel_le ell π h)
  · rintro ⟨i,u⟩
    exact ⟨Quotient.mk _ (i.castAdd ell,u),gramBareCycleCoordinateLabel_left ell π i u⟩

@[simp] theorem gramBareCycleCoordinateQuotientEquiv_mk (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2))
    (c : GramCoordinateOccurrence (ell+ell)) :
    gramBareCycleCoordinateQuotientEquiv ell π (Quotient.mk _ c)=gramBareCycleCoordinateLabel ell π c := rfl

 theorem gramBareCycleCoordinateClasses_card (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2)) :
    Nat.card (Quotient (gramCoordinateSetoid (gramBareCycleRawPairing ell π)))=2*ell := by
  rw [Nat.card_congr (gramBareCycleCoordinateQuotientEquiv ell π),Nat.card_prod,Nat.card_fin,Nat.card_fin]
  omega

 theorem gramBareCycleCoordinateLabel_port_injective (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2))
    (e : Fin (ell+ell)) : Function.Injective (fun u => gramBareCycleCoordinateLabel ell π (e,u)) := by
  obtain ⟨e,rfl⟩ := (finSumFinEquiv : Fin ell⊕Fin ell≃Fin (ell+ell)).surjective e
  cases e with
  | inl i =>
    intro u v h
    simpa only [finSumFinEquiv_apply_left,gramBareCycleCoordinateLabel_left,Prod.mk.injEq,true_and] using h
  | inr i =>
    intro u v h
    apply (π i).symm.injective
    exact congrArg Prod.snd (by simpa only [finSumFinEquiv_apply_right,gramBareCycleCoordinateLabel_right] using h)

 theorem gramBareCycle_coordinate_distinct (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2))
    (e : Fin (ell+ell)) : ¬(gramCoordinateSetoid (gramBareCycleRawPairing ell π)).r (e,0) (e,1) := by
  intro h
  have hh := gramBareCycleCoordinateLabel_port_injective ell π e
    (gramBareCycleCoordinateSetoid_le_label_kernel ell π h)
  norm_num at hh

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cycle_sample_kernel` -/

section

/-! # Exact sample kernel of the literal two-revolution matching

Actual outgoing mates identify the two half-period copies. The literal
cyclic successor maps have the same half-period residue, so every incoming
mate preserves that residue as well. No sample quotient size is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramBareCycleSampleLabel (ell : ℕ) (hℓ : 0< ell)
    (e : Fin (ell+ell)) : Fin ell := ⟨e.val%ell,Nat.mod_lt _ hℓ⟩

@[simp] theorem gramBareCycleSampleLabel_left (ell : ℕ) (hℓ : 0< ell) (i : Fin ell) :
    gramBareCycleSampleLabel ell hℓ (i.castAdd ell)=i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt
@[simp] theorem gramBareCycleSampleLabel_right (ell : ℕ) (hℓ : 0< ell) (i : Fin ell) :
    gramBareCycleSampleLabel ell hℓ (i.natAdd ell)=i := by
  apply Fin.ext
  change (ell+i.val)%ell=i.val
  simp only [Nat.add_mod_left,Nat.mod_eq_of_lt i.isLt]

 theorem gramBareCycleSampleLabel_next_left (ell : ℕ) (hℓ : 0< ell) (i : Fin ell) :
    gramBareCycleSampleLabel ell hℓ (nextIndex (i.castAdd ell))=nextIndex i := by
  apply Fin.ext
  change ((i.val+1)%(ell+ell))%ell=(i.val+1)%ell
  exact Nat.mod_mod_of_dvd _ (show ell∣ell+ell from ⟨2,by omega⟩)

 theorem gramBareCycleSampleLabel_next_right (ell : ℕ) (hℓ : 0< ell) (i : Fin ell) :
    gramBareCycleSampleLabel ell hℓ (nextIndex (i.natAdd ell))=nextIndex i := by
  apply Fin.ext
  change ((ell+i.val+1)%(ell+ell))%ell=(i.val+1)%ell
  rw [Nat.mod_mod_of_dvd _ (show ell∣ell+ell from ⟨2,by omega⟩),Nat.add_assoc,Nat.add_mod_left]

 theorem gramBareCycleSlot_sampleLabel (ell : ℕ) (hℓ : 0< ell)
    (e : Fin (ell+ell)) (s u : Fin 2) :
    gramBareCycleSampleLabel ell hℓ (gramFactorSample (gramEndpointSlot (e,s) u).1)=
      if s=0 then gramBareCycleSampleLabel ell hℓ e
        else gramBareCycleSampleLabel ell hℓ (nextIndex e) := by
  fin_cases s <;> fin_cases u <;> rfl

 theorem gramBareCycleSampleSetoid_le_label_kernel (ell : ℕ) (hℓ : 0< ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) :
    gramSampleSetoid (gramBareCycleRawPairing ell π)≤ Setoid.ker (gramBareCycleSampleLabel ell hℓ) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    obtain ⟨⟨⟨e,s⟩,u⟩,rfl⟩ := (gramBareCycleSlotEquiv ell).surjective x
    cases e with
    | inl i =>
      change gramBareCycleSampleLabel ell hℓ
          (gramFactorSample ((gramBareCycleRawPairing ell π).val (gramEndpointSlot (i.castAdd ell,s) u)).1)=
        gramBareCycleSampleLabel ell hℓ (gramFactorSample (gramEndpointSlot (i.castAdd ell,s) u).1)
      rw [gramBareCycleRawPairing_left,gramBareCycleSlot_sampleLabel,gramBareCycleSlot_sampleLabel,
        gramBareCycleSampleLabel_left,gramBareCycleSampleLabel_right,
        gramBareCycleSampleLabel_next_left,gramBareCycleSampleLabel_next_right]
    | inr i =>
      change gramBareCycleSampleLabel ell hℓ
          (gramFactorSample ((gramBareCycleRawPairing ell π).val (gramEndpointSlot (i.natAdd ell,s) u)).1)=
        gramBareCycleSampleLabel ell hℓ (gramFactorSample (gramEndpointSlot (i.natAdd ell,s) u).1)
      rw [gramBareCycleRawPairing_right,gramBareCycleSlot_sampleLabel,gramBareCycleSlot_sampleLabel,
        gramBareCycleSampleLabel_left,gramBareCycleSampleLabel_right,
        gramBareCycleSampleLabel_next_left,gramBareCycleSampleLabel_next_right]

 theorem gramBareCycleSampleSetoid_normalize (ell : ℕ) (hℓ : 0< ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) (e : Fin (ell+ell)) :
    (gramSampleSetoid (gramBareCycleRawPairing ell π)).r e
      ((gramBareCycleSampleLabel ell hℓ e).castAdd ell) := by
  obtain ⟨e,rfl⟩ := (finSumFinEquiv : Fin ell⊕Fin ell≃Fin (ell+ell)).surjective e
  cases e with
  | inl i =>
    rw [finSumFinEquiv_apply_left,gramBareCycleSampleLabel_left]
  | inr i =>
    rw [finSumFinEquiv_apply_right,gramBareCycleSampleLabel_right]
    have hg := Relation.EqvGen.rel _ _ (GramSampleStep.mate
      (P := gramBareCycleRawPairing ell π) (gramEndpointSlot (i.castAdd ell,0) 0))
    change (gramSampleSetoid (gramBareCycleRawPairing ell π)).r
      (gramFactorSample ((gramBareCycleRawPairing ell π).val (gramEndpointSlot (i.castAdd ell,0) 0)).1)
      (gramFactorSample (gramEndpointSlot (i.castAdd ell,0) 0).1) at hg
    rw [gramBareCycleRawPairing_left] at hg
    simpa only [gramEndpointSlot,ite_true,gramOutgoingSlot_sample] using hg

 theorem gramBareCycleSampleLabel_kernel_le (ell : ℕ) (hℓ : 0< ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) :
    Setoid.ker (gramBareCycleSampleLabel ell hℓ)≤ gramSampleSetoid (gramBareCycleRawPairing ell π) := by
  intro a b h
  let R := gramSampleSetoid (gramBareCycleRawPairing ell π)
  have he := congrArg (fun i : Fin ell => i.castAdd ell) h
  apply R.trans (gramBareCycleSampleSetoid_normalize ell hℓ π a)
  rw [he]
  exact R.symm (gramBareCycleSampleSetoid_normalize ell hℓ π b)

 theorem gramBareCycleSampleSetoid_eq_label_kernel (ell : ℕ) (hℓ : 0< ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) :
    gramSampleSetoid (gramBareCycleRawPairing ell π)=Setoid.ker (gramBareCycleSampleLabel ell hℓ) :=
  le_antisymm (gramBareCycleSampleSetoid_le_label_kernel ell hℓ π)
    (gramBareCycleSampleLabel_kernel_le ell hℓ π)

noncomputable def gramBareCycleSampleQuotientMap (ell : ℕ) (hℓ : 0< ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) :
    Quotient (gramSampleSetoid (gramBareCycleRawPairing ell π)) → Fin ell :=
  Quotient.lift (gramBareCycleSampleLabel ell hℓ)
    (fun _ _ h => gramBareCycleSampleSetoid_le_label_kernel ell hℓ π h)

noncomputable def gramBareCycleSampleQuotientEquiv (ell : ℕ) (hℓ : 0< ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) :
    Quotient (gramSampleSetoid (gramBareCycleRawPairing ell π)) ≃ Fin ell := by
  apply Equiv.ofBijective (gramBareCycleSampleQuotientMap ell hℓ π)
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b => intro h;exact Quotient.sound (gramBareCycleSampleLabel_kernel_le ell hℓ π h)
  · intro i
    exact ⟨Quotient.mk _ (i.castAdd ell),gramBareCycleSampleLabel_left ell hℓ i⟩

@[simp] theorem gramBareCycleSampleQuotientEquiv_mk (ell : ℕ) (hℓ : 0< ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) (e : Fin (ell+ell)) :
    gramBareCycleSampleQuotientEquiv ell hℓ π (Quotient.mk _ e)=gramBareCycleSampleLabel ell hℓ e := rfl

 theorem gramBareCycleSampleClasses_card (ell : ℕ) (hℓ : 0< ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) :
    Nat.card (Quotient (gramSampleSetoid (gramBareCycleRawPairing ell π)))=ell := by
  rw [Nat.card_congr (gramBareCycleSampleQuotientEquiv ell hℓ π),Nat.card_fin]

noncomputable def gramBareCyclePattern (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2)) :
    GramWickPattern (ell+ell) where
  sample := gramSampleSetoid (gramBareCycleRawPairing ell π)
  coordinate := gramCoordinateSetoid (gramBareCycleRawPairing ell π)
  coordinate_distinct := gramBareCycle_coordinate_distinct ell π

noncomputable def gramBareCyclePairing (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2)) :
    GramPatternPairing (gramBareCyclePattern ell π) := by
  refine ⟨gramBareCycleRawPairing ell π,?_⟩
  intro x
  apply Prod.ext
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramSampleStep.mate x))
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate x))

@[simp] theorem gramBareCyclePattern_minimal (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2)) :
    gramMinimalPattern (gramBareCyclePairing ell π)=gramBareCyclePattern ell π := rfl

 theorem gramBareCyclePattern_deficit (ell : ℕ) (hℓ : 0< ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) : gramDimensionDeficit (gramBareCyclePattern ell π)=2 := by
  unfold gramDimensionDeficit
  change 2*((ell+ell : ℕ) : ℤ)+2-
    (2*(Nat.card (Quotient (gramSampleSetoid (gramBareCycleRawPairing ell π))) : ℤ)+
      (Nat.card (Quotient (gramCoordinateSetoid (gramBareCycleRawPairing ell π))) : ℤ))=2
  rw [gramBareCycleSampleClasses_card ell hℓ π,gramBareCycleCoordinateClasses_card]
  push_cast
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end
