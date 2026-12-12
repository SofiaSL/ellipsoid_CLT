import graph.stationary.two_walk_clean_row_fibers
import graph.finite.quotient.boundary_merge
import graph.stationary.two_walk_clean
import graph.finite.row_slot_substitution_no_return

/-!
# Two walk clean reverse

This module collects the following parts, each in its own section:

- `two_walk_clean_reverse_eligibility`: Genuine reverse eligibility from the actual upper physical row support. The two fresh rows exhaust their class; all old selected mates therefore stay selected. Actual coordinate properness excludes pa
- `two_walk_clean_reverse_no_return`: Canonical reverse eligibility uses the genuine no-return guard at the shared physical row. Thus the raw reader does not need a numerical coordinate-label oracle or a source-specific circle model.
-/

/-! ## `two_walk_clean_reverse_eligibility` -/

section

/-! Genuine reverse eligibility from the actual upper physical row
support. The two fresh rows exhaust their class; all old selected mates
therefore stay selected. Actual coordinate properness excludes pairing
within the same selected endpoint. No forward row kernel is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open InitialWrapHermite CompressedLiftGram
variable {F R C : Type} [Fintype R] {n m : ℕ}

 theorem fresh_support_eq_pair (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2))
    (e : Fin n) (f : Fin m) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : RawPairing r n m)
    (hcard : (quotientPhysicalSupport (rowSetoid r a (n+1) (m+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P))
        (Quotient.mk _ (rowEquiv e f (.inr 0)))).card=2) :
    quotientPhysicalSupport (rowSetoid r a (n+1) (m+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P))
        (Quotient.mk _ (rowEquiv e f (.inr 0)))=
      {rowEquiv e f (.inr 0),rowEquiv e f (.inr 1)}:=by
  classical
  have hne : rowEquiv (R:=R) e f (.inr 0)≠rowEquiv e f (.inr 1):=by
    intro h
    have hh:=Sum.inr.inj ((rowEquiv e f).injective h)
    exact (by decide : (0 : Fin 2)≠1) hh
  have hm (j : Fin 2) : rowEquiv (R:=R) e f (.inr j)∈
      quotientPhysicalSupport (rowSetoid r a (n+1) (m+1)
        (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P))
          (Quotient.mk _ (rowEquiv e f (.inr 0))):=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound (fresh_rows_related r a e f side π P j 0)⟩
  have hsub : ({rowEquiv (R:=R) e f (.inr 0),rowEquiv e f (.inr 1)} : Finset _)⊆
      quotientPhysicalSupport (rowSetoid r a (n+1) (m+1)
        (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P))
          (Quotient.mk _ (rowEquiv e f (.inr 0))):=by
    intro x hx
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hx) with rfl|rfl
    · exact hm 0
    · exact hm 1
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard,Finset.card_pair hne])).symm

 theorem selected_mate_selected_of_fresh_support_two (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2))
    (e : Fin n) (f : Fin m) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : RawPairing r n m)
    (hcard : (quotientPhysicalSupport (rowSetoid r a (n+1) (m+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P))
        (Quotient.mk _ (rowEquiv e f (.inr 0)))).card=2) (j u : Fin 2) :
    Selected r e f side (P.val (selectedSlot r e f side j u)):=by
  classical
  by_contra hn
  have hg:=rowSetoid_mate r a (n+1) (m+1)
    (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)
      (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1))
        (.inl (selectedSlot r e f side j u)))
  rw [rawInsert_old,slotRow_old_selected,slotRow_old_not_selected r a e f side _ hn] at hg
  have hh:=(rowSetoid r a (n+1) (m+1)
    (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)).trans hg
      (fresh_rows_related r a e f side π P j 0)
  have hm : rowEquiv e f (.inl (factorRow a n m (P.val (selectedSlot r e f side j u)).1))∈
      quotientPhysicalSupport (rowSetoid r a (n+1) (m+1)
        (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P))
          (Quotient.mk _ (rowEquiv e f (.inr 0))):=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound hh⟩
  rw [fresh_support_eq_pair r a e f side π P hcard] at hm
  rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hm) with he|he
  · have hbad:=(rowEquiv e f).injective he
    cases hbad
  · have hbad:=(rowEquiv e f).injective he
    cases hbad

private theorem factorCircle_endpoint (r : F→ℕ) (fc : F→ C) (ed : Edge n m) (t u : Fin 2) :
    factorCircle fc n m (endpointSlot r ed t u).1=.inr (ed,u):=by
  cases ed <;> fin_cases t <;> fin_cases u <;> rfl

private theorem factorCircle_selected (r : F→ℕ) (fc : F→ C) (e : Fin n) (f : Fin m)
    (side : Fin 2→ Fin 2) (j u : Fin 2) :
    factorCircle fc n m (selectedSlot r e f side j u).1=.inr ((if j=0 then .inl e else .inr f),u):=
  factorCircle_endpoint r fc _ _ _

 theorem crossMates_of_fresh_support_two (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2))
    (fc : F→ C) (V : Setoid C) (e : Fin n) (f : Fin m) (side : Fin 2→ Fin 2)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n m)
    (hcard : (quotientPhysicalSupport (rowSetoid r a (n+1) (m+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P))
        (Quotient.mk _ (rowEquiv e f (.inr 0)))).card=2)
    (hp : ∀(ed : Edge (n+1) (m+1)) (u v : Fin 2),
      (circleSetoid r fc (n+1) (m+1) V
        (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)).r
          (.inr (ed,u)) (.inr (ed,v))→ u=v) : CrossMates r e f side P:=by
  classical
  apply crossMates_of_left
  intro u
  obtain ⟨j,v,hv⟩:=selected_mate_selected_of_fresh_support_two r a e f side π P hcard 0 u
  fin_cases j
  · have hc:=circleSetoid_mate r fc n m V P (selectedSlot r e f side 0 u)
    rw [←hv,factorCircle_selected,factorCircle_selected] at hc
    simp only [ite_true] at hc
    have hh:=circleSetoid_old_lift r fc V (endpointIndex e (side 0))
      (endpointIndex f (side 1)) side π P hc
    change (circleSetoid r fc (n+1) (m+1) V
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)).r
        (circleEquiv (endpointIndex e (side 0)) (endpointIndex f (side 1)) (.inl (.inr (.inl e,v))))
        (circleEquiv (endpointIndex e (side 0)) (endpointIndex f (side 1)) (.inl (.inr (.inl e,u)))) at hh
    rw [circleEquiv_old,circleEquiv_old] at hh
    have hvu:=hp _ v u hh
    subst v
    exact False.elim (P.property.2 (selectedSlot r e f side 0 u)
      (congrArg (fun z : GlobalSlots (degree r n m)=>z.1) hv.symm))
  · exact ⟨v,hv.symm⟩

end EllipsoidFitting.Graph.StationaryTwoWalkSource

end

/-! ## `two_walk_clean_reverse_no_return` -/

section

/-! Canonical reverse eligibility uses the genuine no-return guard at
the shared physical row. Thus the raw reader does not need a numerical
coordinate-label oracle or a source-specific circle model. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open InitialWrapHermite CompressedLiftGram
variable {F R : Type} [Fintype R] {n m : ℕ}

theorem crossMates_of_fresh_support_two_noReturn (r : F→ℕ)
    (a : F→ R ⊕ (Fin 2×Fin 2)) (e : Fin n) (f : Fin m) (side : Fin 2→ Fin 2)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n m)
    (hcard : (quotientPhysicalSupport (rowSetoid r a (n+1) (m+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P))
        (Quotient.mk _ (rowEquiv e f (.inr 0)))).card=2)
    (hnr : RowSlotSubstitution.NoReturnAt
      (fun z : GlobalSlots (degree r (n+1) (m+1))=>factorRow a (n+1) (m+1) z.1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P).val
      (rowEquiv e f (.inr 0))) : CrossMates r e f side P := by
  classical
  apply crossMates_of_left
  intro u
  obtain ⟨j,v,hv⟩:=selected_mate_selected_of_fresh_support_two r a e f side π P hcard 0 u
  fin_cases j
  · let z:=slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1))
      (.inl (selectedSlot r e f side 0 u))
    have hz : factorRow a (n+1) (m+1) z.1=rowEquiv e f (.inr 0):=
      slotRow_old_selected r a e f side 0 u
    have hm : factorRow a (n+1) (m+1)
        ((rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P).val z).1=
          rowEquiv e f (.inr 0) := by
      dsimp only [z]
      rw [rawInsert_old,←hv,slotRow_old_selected]
      rfl
    exact (hnr z hz hm).elim
  · exact ⟨v,hv.symm⟩

/-- An arbitrary genuine upper word with the eight actual fresh mates
and the actual shared-row guard has an eligible genuine restriction. -/
theorem rawEraseClean_crossMates_of_noReturn (r : F→ℕ)
    (a : F→ R ⊕ (Fin 2×Fin 2)) (e : Fin n) (f : Fin m) (side : Fin 2→ Fin 2)
    (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+1) (m+1))
    (hnew : CleanFreshMates r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π U)
    (hcard : (quotientPhysicalSupport (rowSetoid r a (n+1) (m+1) U)
        (Quotient.mk _ (rowEquiv e f (.inr 0)))).card=2)
    (hnr : RowSlotSubstitution.NoReturnAt
      (fun z : GlobalSlots (degree r (n+1) (m+1))=>factorRow a (n+1) (m+1) z.1)
      U.val (rowEquiv e f (.inr 0))) :
    CrossMates r e f side
      (rawEraseClean r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π U hnew) := by
  have hraw:=rawEraseClean_rebuild r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π U hnew
  apply crossMates_of_fresh_support_two_noReturn
    r a e f side π (rawEraseClean r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π U hnew)
  · rw [hraw]
    exact hcard
  · rw [hraw]
    exact hnr
end EllipsoidFitting.Graph.StationaryTwoWalkSource

end
