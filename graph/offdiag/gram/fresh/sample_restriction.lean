import graph.offdiag.gram.fresh.sample

/-!
# Sample restriction

This module collects the following parts, each in its own section:

- `coordinate_kernel`: Exact unchanged coordinate quotient under fresh-sample insertion
- `sample_restriction`: Exact original-mate restriction at a singleton last sample
-/

/-! ## `coordinate_kernel` -/

section

/-! # Exact unchanged coordinate quotient under fresh-sample insertion

The new coordinate ports are identified with the two old last-edge ports by
the actual inserted mates. All other old coordinate relations are transported
through the unchanged original old mate permutation.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

noncomputable def gramFreshCoordinateLabel (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (c : GramCoordinateOccurrence (n+2)) :
    Quotient (gramCoordinateSetoid P) :=
  Quotient.mk _ (gramFreshCoordinateCollapse n π c)

@[simp] theorem gramFreshCoordinateLabel_section (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (c : GramCoordinateOccurrence (n+1)) :
    gramFreshCoordinateLabel n π P (gramFreshCoordinateSection n c)=Quotient.mk _ c := by
  simp only [gramFreshCoordinateLabel,gramFreshCoordinateCollapse_section]

theorem gramFreshCoordinateSetoid_le_label_kernel (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) :
    gramCoordinateSetoid (gramFreshInsert n π P)≤ Setoid.ker (gramFreshCoordinateLabel n π P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    obtain ⟨y,rfl⟩ := (gramFreshSlotEquiv n π).surjective x
    cases y with
    | inl y =>
      change Quotient.mk _ (gramFreshCoordinateCollapse n π
        (gramFactorCoordinate ((gramFreshInsert n π P).val (gramFreshOldSlot n π y)).1))=
          Quotient.mk _ (gramFreshCoordinateCollapse n π
            (gramFactorCoordinate (gramFreshOldSlot n π y).1))
      rw [gramFreshInsert_old,gramFreshOldSlot_coordinate_collapse,gramFreshOldSlot_coordinate_collapse]
      exact Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate y))
    | inr y =>
      change Quotient.mk _ (gramFreshCoordinateCollapse n π
        (gramFactorCoordinate ((gramFreshInsert n π P).val (gramFreshNewSlot n π y)).1))=
          Quotient.mk _ (gramFreshCoordinateCollapse n π
            (gramFactorCoordinate (gramFreshNewSlot n π y).1))
      rw [gramFreshInsert_new,gramFreshNewSlot_coordinate_collapse,gramFreshNewSlot_coordinate_collapse]
      have hp := gramCanonicalRawPairing_coordinate_port (⊤ : Setoid (Fin 1)) y
      change (gramFactorCoordinate (gramOneLoopRawPairing.val y).1).2=
        (gramFactorCoordinate y.1).2 at hp
      rw [hp]

/-- The literal new singleton-sample mate supplies the sole new coordinate relation. -/
theorem gramFreshCoordinateSetoid_new_edge (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (u : Fin 2) :
    (gramCoordinateSetoid (gramFreshInsert n π P)).r
      ((Fin.last n).castSucc,u) (Fin.last (n+1),π u) := by
  have hg := Relation.EqvGen.rel _ _ (GramCoordinateStep.mate
    (P := gramFreshInsert n π P) (gramFreshNewSlot n π (gramOutgoingSlot (0 : Fin 1) u)))
  change (gramCoordinateSetoid (gramFreshInsert n π P)).r
    (gramFactorCoordinate ((gramFreshInsert n π P).val
      (gramFreshNewSlot n π (gramOutgoingSlot (0 : Fin 1) u))).1)
    (gramFactorCoordinate (gramFreshNewSlot n π (gramOutgoingSlot (0 : Fin 1) u)).1) at hg
  rw [gramFreshInsert_new,gramOneLoopRawPairing_outgoing,gramFreshNewSlot_incoming,
    gramFreshNewSlot_outgoing,gramIncomingSlot_coordinate,gramOutgoingSlot_coordinate] at hg
  exact hg

theorem gramFreshCoordinateSetoid_normalize (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (c : GramCoordinateOccurrence (n+2)) :
    (gramCoordinateSetoid (gramFreshInsert n π P)).r c
      (gramFreshCoordinateSection n (gramFreshCoordinateCollapse n π c)) := by
  rcases c with ⟨e,u⟩
  induction e using Fin.lastCases with
  | last =>
    simp only [gramFreshCoordinateCollapse_last]
    change (gramCoordinateSetoid (gramFreshInsert n π P)).r (Fin.last (n+1),u)
      ((Fin.last n).castSucc,π.symm u)
    simpa only [Equiv.apply_symm_apply] using
      (gramCoordinateSetoid _).symm (gramFreshCoordinateSetoid_new_edge n π P (π.symm u))
  | cast e =>
    simp only [gramFreshCoordinateCollapse,Fin.lastCases_castSucc]
    exact (gramCoordinateSetoid _).refl _

theorem gramFreshCoordinateSetoid_old_lift (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) :
    gramCoordinateSetoid P≤ Setoid.comap (gramFreshCoordinateSection n)
      (gramCoordinateSetoid (gramFreshInsert n π P)) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    let R := gramCoordinateSetoid (gramFreshInsert n π P)
    have hleft := gramFreshCoordinateSetoid_normalize n π P
      (gramFactorCoordinate (gramFreshOldSlot n π (P.val x)).1)
    have hright := gramFreshCoordinateSetoid_normalize n π P
      (gramFactorCoordinate (gramFreshOldSlot n π x).1)
    rw [gramFreshOldSlot_coordinate_collapse] at hleft hright
    have hg := Relation.EqvGen.rel _ _
      (GramCoordinateStep.mate (P := gramFreshInsert n π P) (gramFreshOldSlot n π x))
    change R.r (gramFactorCoordinate ((gramFreshInsert n π P).val (gramFreshOldSlot n π x)).1)
      (gramFactorCoordinate (gramFreshOldSlot n π x).1) at hg
    rw [gramFreshInsert_old] at hg
    change R.r (gramFreshCoordinateSection n (gramFactorCoordinate (P.val x).1))
      (gramFreshCoordinateSection n (gramFactorCoordinate x.1))
    exact R.trans (R.symm hleft) (R.trans hg hright)

theorem gramFreshCoordinateLabel_kernel_le (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) :
    Setoid.ker (gramFreshCoordinateLabel n π P)≤ gramCoordinateSetoid (gramFreshInsert n π P) := by
  intro a b h
  let R := gramCoordinateSetoid (gramFreshInsert n π P)
  have hold : (gramCoordinateSetoid P).r
      (gramFreshCoordinateCollapse n π a) (gramFreshCoordinateCollapse n π b) := Quotient.exact h
  exact R.trans (gramFreshCoordinateSetoid_normalize n π P a)
    (R.trans (gramFreshCoordinateSetoid_old_lift n π P hold)
      (R.symm (gramFreshCoordinateSetoid_normalize n π P b)))

theorem gramFreshCoordinateSetoid_eq_label_kernel (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) :
    gramCoordinateSetoid (gramFreshInsert n π P)=Setoid.ker (gramFreshCoordinateLabel n π P) :=
  le_antisymm (gramFreshCoordinateSetoid_le_label_kernel n π P)
    (gramFreshCoordinateLabel_kernel_le n π P)

noncomputable def gramFreshCoordinateQuotientMap (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) :
    Quotient (gramCoordinateSetoid (gramFreshInsert n π P)) → Quotient (gramCoordinateSetoid P) :=
  Quotient.lift (gramFreshCoordinateLabel n π P)
    (fun _ _ h => gramFreshCoordinateSetoid_le_label_kernel n π P h)

noncomputable def gramFreshCoordinateQuotientEquiv (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) :
    Quotient (gramCoordinateSetoid (gramFreshInsert n π P)) ≃ Quotient (gramCoordinateSetoid P) := by
  apply Equiv.ofBijective (gramFreshCoordinateQuotientMap n π P)
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b => intro h;exact Quotient.sound (gramFreshCoordinateLabel_kernel_le n π P h)
  · intro C
    induction C using Quotient.inductionOn with
    | h c => exact ⟨Quotient.mk _ (gramFreshCoordinateSection n c),gramFreshCoordinateLabel_section n π P c⟩

@[simp] theorem gramFreshCoordinateQuotientEquiv_mk (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (c : GramCoordinateOccurrence (n+2)) :
    gramFreshCoordinateQuotientEquiv n π P (Quotient.mk _ c)=
      Quotient.mk _ (gramFreshCoordinateCollapse n π c) := rfl

@[simp] theorem gramFreshCoordinateQuotientEquiv_section (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (c : GramCoordinateOccurrence (n+1)) :
    gramFreshCoordinateQuotientEquiv n π P (Quotient.mk _ (gramFreshCoordinateSection n c))=
      Quotient.mk _ c := by simp only [gramFreshCoordinateQuotientEquiv_mk,gramFreshCoordinateCollapse_section]

theorem gramFreshCoordinateClasses_card (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) :
    Nat.card (Quotient (gramCoordinateSetoid (gramFreshInsert n π P)))=
      Nat.card (Quotient (gramCoordinateSetoid P)) :=
  Nat.card_congr (gramFreshCoordinateQuotientEquiv n π P)

private theorem freshCoordinatePort_ne {n : ℕ} (P : GramRawPairing (n+1))
    (hP : ∀ e,¬(gramCoordinateSetoid P).r (e,0) (e,1))
    (e : Fin (n+1)) (u v : Fin 2) (huv : u≠v) :
    ¬(gramCoordinateSetoid P).r (e,u) (e,v) := by
  fin_cases u <;> fin_cases v
  · exact False.elim (huv rfl)
  · exact hP e
  · exact fun h => hP e ((gramCoordinateSetoid P).symm h)
  · exact False.elim (huv rfl)

theorem gramFreshInsert_coordinate_distinct (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (hP : ∀ e,¬(gramCoordinateSetoid P).r (e,0) (e,1))
    (e : Fin (n+2)) : ¬(gramCoordinateSetoid (gramFreshInsert n π P)).r (e,0) (e,1) := by
  intro h
  have hh := Quotient.exact (gramFreshCoordinateSetoid_le_label_kernel n π P h)
  induction e using Fin.lastCases with
  | last =>
    simp only [gramFreshCoordinateCollapse_last] at hh
    exact freshCoordinatePort_ne P hP (Fin.last n) (π.symm 0) (π.symm 1)
      (fun he => by have he':(0 : Fin 2)=1:=π.symm.injective he;norm_num at he') hh
  | cast e =>
    simp only [gramFreshCoordinateCollapse,Fin.lastCases_castSucc] at hh
    exact hP e hh

/-- The actual generated minimum exists for every valid original pairing. -/
noncomputable def gramFreshInsertedPattern {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) : GramWickPattern (n+2) where
  sample := gramSampleSetoid (gramFreshInsert n π W.val)
  coordinate := gramCoordinateSetoid (gramFreshInsert n π W.val)
  coordinate_distinct := gramFreshInsert_coordinate_distinct n π W.val
    (fun e h => p.coordinate_distinct e (gramCoordinateSetoid_le W h))

noncomputable def gramFreshInsertedPairing {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) :
    GramPatternPairing (gramFreshInsertedPattern p W π) := by
  refine ⟨gramFreshInsert n π W.val,?_⟩
  intro x
  apply Prod.ext
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramSampleStep.mate x))
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate x))

theorem gramFreshInsert_deficit {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) :
    gramDimensionDeficit (gramFreshInsertedPattern p W π)=gramDimensionDeficit (gramMinimalPattern W) := by
  unfold gramDimensionDeficit
  change 2*((n+2 : ℕ) : ℤ)+2-
    (2*(Nat.card (Quotient (gramSampleSetoid (gramFreshInsert n π W.val))) : ℤ)+
      (Nat.card (Quotient (gramCoordinateSetoid (gramFreshInsert n π W.val)))) )=_
  rw [gramFreshSampleClasses_card,gramFreshCoordinateClasses_card]
  simp only [gramMinimalPattern,Nat.cast_add,Nat.cast_ofNat]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `sample_restriction` -/

section

/-! # Exact original-mate restriction at a singleton last sample

The actual singleton-sample port permutation supplies the inverse of the
literal insertion. Restriction retains the same colored Gaussian mates;
it does not replace them by another pairing with compatible labels.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

/-- A literal condition on the four inserted original mates. -/
def GramFreshNewClosed (n : ℕ) (π : Equiv.Perm (Fin 2)) (Q : GramRawPairing (n+2)) : Prop :=
  ∀x : GramWickSlot 1,Q.val (gramFreshNewSlot n π x)=
    gramFreshNewSlot n π (gramOneLoopRawPairing.val x)

theorem gramFreshNewClosed_insert (n : ℕ) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing (n+1)) :
    GramFreshNewClosed n π (gramFreshInsert n π P) := gramFreshInsert_new n π P

theorem gramFreshOldMate_exists (n : ℕ) (π : Equiv.Perm (Fin 2))
    (Q : GramRawPairing (n+2)) (hQ : GramFreshNewClosed n π Q) (x : GramWickSlot (n+1)) :
    ∃y : GramWickSlot (n+1),Q.val (gramFreshOldSlot n π x)=gramFreshOldSlot n π y := by
  obtain ⟨y,hy⟩ := (gramFreshSlotEquiv n π).surjective (Q.val (gramFreshOldSlot n π x))
  cases y with
  | inl y => exact ⟨y,hy.symm⟩
  | inr y =>
    have hy' : gramFreshNewSlot n π y=Q.val (gramFreshOldSlot n π x) := hy
    have hi : Q.val (gramFreshNewSlot n π y)=gramFreshOldSlot n π x := by
      rw [hy',Q.property.1]
    rw [hQ] at hi
    have hn : (Sum.inr (gramOneLoopRawPairing.val y) : GramWickSlot (n+1) ⊕ GramWickSlot 1)=.inl x :=
      (gramFreshSlotEquiv n π).injective hi
    cases hn

noncomputable def gramFreshRestrictedMate (n : ℕ) (π : Equiv.Perm (Fin 2))
    (Q : GramRawPairing (n+2)) (hQ : GramFreshNewClosed n π Q) (x : GramWickSlot (n+1)) :
    GramWickSlot (n+1) := Classical.choose (gramFreshOldMate_exists n π Q hQ x)

theorem gramFreshRestrictedMate_spec (n : ℕ) (π : Equiv.Perm (Fin 2))
    (Q : GramRawPairing (n+2)) (hQ : GramFreshNewClosed n π Q) (x : GramWickSlot (n+1)) :
    Q.val (gramFreshOldSlot n π x)=gramFreshOldSlot n π (gramFreshRestrictedMate n π Q hQ x) :=
  Classical.choose_spec (gramFreshOldMate_exists n π Q hQ x)

theorem gramFreshRestrictedMate_involutive (n : ℕ) (π : Equiv.Perm (Fin 2))
    (Q : GramRawPairing (n+2)) (hQ : GramFreshNewClosed n π Q) :
    Function.Involutive (gramFreshRestrictedMate n π Q hQ) := by
  intro x
  apply (gramFreshOldSlot n π).injective
  rw [←gramFreshRestrictedMate_spec,←gramFreshRestrictedMate_spec,Q.property.1]

noncomputable def gramFreshRestrict (n : ℕ) (π : Equiv.Perm (Fin 2))
    (Q : GramRawPairing (n+2)) (hQ : GramFreshNewClosed n π Q) : GramRawPairing (n+1) := by
  let f := gramFreshRestrictedMate n π Q hQ
  let hf := gramFreshRestrictedMate_involutive n π Q hQ
  refine ⟨hf.toPerm f,hf,?_⟩
  intro x h
  have hx : f x=x := (gramFreshFactorSlotEquiv (n+1)).symm.injective h
  have hm := gramFreshRestrictedMate_spec n π Q hQ x
  change Q.val (gramFreshOldSlot n π x)=gramFreshOldSlot n π (f x) at hm
  rw [hx] at hm
  exact Q.property.2 (gramFreshOldSlot n π x) (congrArg (fun z : GramWickSlot (n+2) => z.1) hm)

@[simp] theorem gramFreshRestrict_original (n : ℕ) (π : Equiv.Perm (Fin 2))
    (Q : GramRawPairing (n+2)) (hQ : GramFreshNewClosed n π Q) (x : GramWickSlot (n+1)) :
    Q.val (gramFreshOldSlot n π x)=gramFreshOldSlot n π ((gramFreshRestrict n π Q hQ).val x) :=
  gramFreshRestrictedMate_spec n π Q hQ x

theorem gramFreshRestrict_insert (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) :
    gramFreshRestrict n π (gramFreshInsert n π P) (gramFreshNewClosed_insert n π P)=P := by
  apply Wick.Pairing.ext
  intro x
  apply (gramFreshOldSlot n π).injective
  rw [←gramFreshRestrict_original,gramFreshInsert_old]

theorem gramFreshInsert_restrict (n : ℕ) (π : Equiv.Perm (Fin 2))
    (Q : GramRawPairing (n+2)) (hQ : GramFreshNewClosed n π Q) :
    gramFreshInsert n π (gramFreshRestrict n π Q hQ)=Q := by
  apply Wick.Pairing.ext
  intro x
  obtain ⟨y,rfl⟩ := (gramFreshSlotEquiv n π).surjective x
  cases y with
  | inl y =>
    change (gramFreshInsert n π (gramFreshRestrict n π Q hQ)).val (gramFreshOldSlot n π y)=_
    rw [gramFreshInsert_old,←gramFreshRestrict_original]
    rfl
  | inr y =>
    change (gramFreshInsert n π (gramFreshRestrict n π Q hQ)).val (gramFreshNewSlot n π y)=_
    rw [gramFreshInsert_new,←hQ]
    rfl

private theorem freshPrevLast (n : ℕ) :
    gramPrevIndex (Fin.last (n+1))=Fin.castSucc (Fin.last n) := by
  apply traceNextIndex_injective
  rw [gram_next_prev]
  apply Fin.ext
  change n+1=(n+1)%(n+2)
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- The retained orientation is read from the actual singleton-sample mates. -/
noncomputable def gramFreshRestrictionOrientation {n : ℕ} (p : GramWickPattern (n+2))
    (W : GramPatternPairing p)
    (hsingle : ∀j,p.sample.r (Fin.last (n+1)) j → j=Fin.last (n+1)) :
    Equiv.Perm (Fin 2) := (gramSingletonPortEquiv p W (Fin.last (n+1)) hsingle).symm

theorem gramFreshOriginalSingleton_closed {n : ℕ} (p : GramWickPattern (n+2))
    (W : GramPatternPairing p)
    (hsingle : ∀j,p.sample.r (Fin.last (n+1)) j → j=Fin.last (n+1)) :
    GramFreshNewClosed n (gramFreshRestrictionOrientation p W hsingle) W.val := by
  let E := gramSingletonPortEquiv p W (Fin.last (n+1)) hsingle
  let π := gramFreshRestrictionOrientation p W hsingle
  have hOut (u : Fin 2) :
      W.val.val (gramFreshNewSlot n π (gramOutgoingSlot (0 : Fin 1) u))=
        gramFreshNewSlot n π (gramOneLoopRawPairing.val (gramOutgoingSlot (0 : Fin 1) u)) := by
    rw [gramOneLoopRawPairing_outgoing,gramFreshNewSlot_outgoing,gramFreshNewSlot_incoming]
    have hm := gram_singleton_outgoing_mate p W (Fin.last (n+1)) hsingle (π u)
    change W.val.val (gramOutgoingSlot (Fin.last (n+1)) (π u))=
      gramIncomingSlot (gramPrevIndex (Fin.last (n+1))) (E (π u)) at hm
    rw [freshPrevLast] at hm
    exact hm.trans (congrArg (gramIncomingSlot (Fin.castSucc (Fin.last n))) (E.apply_symm_apply u))
  have hIn (u : Fin 2) :
      W.val.val (gramFreshNewSlot n π (gramIncomingSlot (0 : Fin 1) u))=
        gramFreshNewSlot n π (gramOneLoopRawPairing.val (gramIncomingSlot (0 : Fin 1) u)) := by
    rw [gramOneLoopRawPairing_incoming,gramFreshNewSlot_incoming,gramFreshNewSlot_outgoing]
    have hm := gram_singleton_incoming_mate p W (Fin.last (n+1)) hsingle u
    rw [freshPrevLast] at hm
    exact hm
  intro x
  rcases x with ⟨⟨e,u⟩,j⟩
  have he : e=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst e
  subst j
  fin_cases u
  · exact hOut 0
  · exact hOut 1
  · exact hIn 0
  · exact hIn 1

/-- Every actual singleton last sample is exactly erased and reinserted. -/
theorem gramFreshOriginalSingleton_reinsert {n : ℕ} (p : GramWickPattern (n+2))
    (W : GramPatternPairing p)
    (hsingle : ∀j,p.sample.r (Fin.last (n+1)) j → j=Fin.last (n+1)) :
    gramFreshInsert n (gramFreshRestrictionOrientation p W hsingle)
      (gramFreshRestrict n (gramFreshRestrictionOrientation p W hsingle) W.val
        (gramFreshOriginalSingleton_closed p W hsingle))=W.val :=
  gramFreshInsert_restrict n _ W.val (gramFreshOriginalSingleton_closed p W hsingle)

end EllipsoidFitting.Graph.CompressedLiftGram

end
