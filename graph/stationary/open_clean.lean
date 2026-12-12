import graph.finite.open.layout_length_cast
import graph.stationary.one_walk_clean_raw
import graph.stationary.source
import graph.offdiag.gram.core.path
import graph.finite.open.adjacent_boundary
import graph.stationary.source_leading

/-!
# Open clean

This module collects the following parts, each in its own section:

- `open_clean_raw`: Actual original-factor insertion in two OPEN gaps, including the terminal gap and the empty lower walk. All retained mates and the one common fresh permutation are recovered in the fixed genuine chart
- `open_clean_circles`: Actual generated circle quotient for a genuine OPEN two-gap clean insertion. Retained classes are arbitrary and two fresh colors are split by the exact original mate generators, with no supplied kerne
- `open_clean_erasure`: Genuine reverse restriction of an arbitrary original upper word. The eight literal fresh mates determine a closed block; involutivity then forces every old mate to remain old. No row or quotient premi
- `open_clean_rows`: Exact original endpoint-slot and physical-row transport for one open walk. The eligibility condition below is literal original cross-mates; no generated row kernel or old-clean status occurs as a prem
- `open_clean_interval_closure`: A literal closed Gram interval cannot contain just one of the two fresh clean edges. This uses original mates, including equal/open gaps; there is no leading, generated-kernel or source-position premi
-/

/-! ## `open_clean_raw` -/

section

/-! Actual original-factor insertion in two OPEN gaps, including the
terminal gap and the empty lower walk. All retained mates and the one
common fresh permutation are recovered in the fixed genuine chart. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean
open CompressedLiftGram InitialWrapHermite
variable {F : Type} {n : ℕ}

noncomputable def cleanFactorEquiv (L : FiniteOpenDoubleGap.Layout n) :
    Factor F n ⊕ GramTraceFactor 2 ≃ Factor F (n+2) :=
  (Equiv.sumAssoc F (Fin n × Fin 4) (Fin 2 × Fin 4)).trans
    ((Equiv.sumCongr (Equiv.refl F) (Equiv.sumProdDistrib (Fin n) (Fin 2) (Fin 4)).symm).trans
      (Equiv.sumCongr (Equiv.refl F) (Equiv.prodCongr (FiniteOpenDoubleGap.edgeEquiv L) (Equiv.refl _))))

@[simp] theorem cleanFactorEquiv_source (L : FiniteOpenDoubleGap.Layout n) (f : F) :
    cleanFactorEquiv L (.inl (.inl f))=.inl f := rfl
@[simp] theorem cleanFactorEquiv_old (L : FiniteOpenDoubleGap.Layout n) (e : Fin n) (u : Fin 4) :
    cleanFactorEquiv (F:=F) L (.inl (.inr (e,u)))=.inr (FiniteOpenDoubleGap.edgeEquiv L (.inl e),u) := rfl
@[simp] theorem cleanFactorEquiv_new (L : FiniteOpenDoubleGap.Layout n) (j : Fin 2) (u : Fin 4) :
    cleanFactorEquiv (F:=F) L (.inr (j,u))=.inr (FiniteOpenDoubleGap.edgeEquiv L (.inr j),u) := rfl

 theorem cleanFactorEquiv_degree (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (f : Factor F n ⊕ GramTraceFactor 2) :
    degree r (n+2) (cleanFactorEquiv L f)=Sum.elim (degree r n) (fun _=>1) f := by
  cases f with
  | inl f=>cases f <;> rfl
  | inr f=>rfl

noncomputable def cleanSlotEquiv (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n) :
    GlobalSlots (degree r n) ⊕ GramWickSlot 2 ≃ GlobalSlots (degree r (n+2)) :=
  (Equiv.sumSigmaDistrib (fun f : Factor F n ⊕ GramTraceFactor 2 =>
    Fin (Sum.elim (degree r n) (fun _=>1) f))).symm.trans
      (Equiv.sigmaCongr (cleanFactorEquiv L)
        (fun f=>finCongr (cleanFactorEquiv_degree r L f).symm))

 theorem cleanSlotEquiv_old_factor (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (z : GlobalSlots (degree r n)) :
    (cleanSlotEquiv r L (.inl z)).1=cleanFactorEquiv L (.inl z.1) := rfl
 theorem cleanSlotEquiv_new_factor (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (z : GramWickSlot 2) :
    (cleanSlotEquiv r L (.inr z)).1=cleanFactorEquiv (F:=F) L (.inr z.1) := rfl
@[simp] theorem cleanSlotEquiv_source (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (f : F) (u : Fin (r f)) : cleanSlotEquiv r L (.inl ⟨.inl f,u⟩)=⟨.inl f,u⟩ := rfl

open CompressedLiftGram InitialWrapHermite
variable {F : Type} {n : ℕ}

noncomputable def cleanInsertedPerm (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) :
    Equiv.Perm (GlobalSlots (degree r (n+2))) :=
  (cleanSlotEquiv r L).symm.trans
    ((Equiv.sumCongr P.val (gramCorePathNewRawPairing side π).val).trans (cleanSlotEquiv r L))

@[simp] theorem cleanInsertedPerm_old (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (z : GlobalSlots (degree r n)) :
    cleanInsertedPerm r L side π P (cleanSlotEquiv r L (.inl z))=
      cleanSlotEquiv r L (.inl (P.val z)) := by
  simp only [cleanInsertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]

@[simp] theorem cleanInsertedPerm_new (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (z : GramWickSlot 2) :
    cleanInsertedPerm r L side π P (cleanSlotEquiv r L (.inr z))=
      cleanSlotEquiv r L (.inr ((gramCorePathNewRawPairing side π).val z)) := by
  simp only [cleanInsertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr]

noncomputable def cleanRawInsert (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) :
    RawPairing r (n+2) := by
  refine ⟨cleanInsertedPerm r L side π P,?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩:=(cleanSlotEquiv r L).surjective z
    cases x with
    | inl x=>rw [cleanInsertedPerm_old,cleanInsertedPerm_old,P.property.1]
    | inr x=>rw [cleanInsertedPerm_new,cleanInsertedPerm_new,(gramCorePathNewRawPairing side π).property.1]
  · intro z h
    obtain ⟨x,rfl⟩:=(cleanSlotEquiv r L).surjective z
    cases x with
    | inl x=>
      rw [cleanInsertedPerm_old] at h
      have he:=(cleanSlotEquiv_old_factor r L (P.val x)).symm.trans
        (h.trans (cleanSlotEquiv_old_factor r L x))
      exact P.property.2 x (Sum.inl.inj ((cleanFactorEquiv (F:=F) L).injective he))
    | inr x=>
      rw [cleanInsertedPerm_new] at h
      have he:=(cleanSlotEquiv_new_factor r L ((gramCorePathNewRawPairing side π).val x)).symm.trans
        (h.trans (cleanSlotEquiv_new_factor r L x))
      exact (gramCorePathNewRawPairing side π).property.2 x
        (Sum.inr.inj ((cleanFactorEquiv (F:=F) L).injective he))

@[simp] theorem cleanRawInsert_old (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (z : GlobalSlots (degree r n)) :
    (cleanRawInsert r L side π P).val (cleanSlotEquiv r L (.inl z))=
      cleanSlotEquiv r L (.inl (P.val z)) := cleanInsertedPerm_old r L side π P z

@[simp] theorem cleanRawInsert_new (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (z : GramWickSlot 2) :
    (cleanRawInsert r L side π P).val (cleanSlotEquiv r L (.inr z))=
      cleanSlotEquiv r L (.inr ((gramCorePathNewRawPairing side π).val z)) :=
  cleanInsertedPerm_new r L side π P z

theorem cleanRawInsert_old_recover (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π σ : Equiv.Perm (Fin 2)) (P Q : RawPairing r n)
    (h : cleanRawInsert r L side π P=cleanRawInsert r L side σ Q) : P=Q := by
  apply Wick.Pairing.ext
  intro z
  have he:=congrArg (fun R : RawPairing r (n+2)=>R.val (cleanSlotEquiv r L (.inl z))) h
  rw [cleanRawInsert_old,cleanRawInsert_old] at he
  exact Sum.inl.inj ((cleanSlotEquiv r L).injective he)

theorem cleanRawInsert_orientation_recover (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π σ : Equiv.Perm (Fin 2)) (P Q : RawPairing r n)
    (h : cleanRawInsert r L side π P=cleanRawInsert r L side σ Q) : π=σ := by
  apply Equiv.ext
  intro u
  let z : GramCorePathNewCoordinates:=((0,0),u)
  have he:=congrArg (fun R : RawPairing r (n+2)=>
    R.val (cleanSlotEquiv r L (.inr (gramCorePathNewSlotEquiv side z)))) h
  rw [cleanRawInsert_new,cleanRawInsert_new] at he
  have hm:=Sum.inr.inj ((cleanSlotEquiv r L).injective he)
  rw [gramCorePathNewRawPairing_apply,gramCorePathNewRawPairing_apply] at hm
  have hz:=(gramCorePathNewSlotEquiv side).injective hm
  have hu:=congrArg Prod.snd hz
  simpa only [z,gramCorePathNewMate,ite_true] using hu

/-- Joint recovery keeps one orientation for both ends, and recovers the
entire retained original word without storing it in an auxiliary record. -/
theorem cleanRawInsert_data_injective (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) :
    Function.Injective (fun x : Equiv.Perm (Fin 2) × RawPairing r n=>
      cleanRawInsert r L side x.1 x.2) := by
  rintro ⟨π,P⟩ ⟨σ,Q⟩ h
  exact Prod.ext (cleanRawInsert_orientation_recover r L side π σ P Q h)
    (cleanRawInsert_old_recover r L side π σ P Q h)

end EllipsoidFitting.Graph.StationaryGramSource.OpenClean

end

/-! ## `open_clean_circles` -/

section

/-! Actual generated circle quotient for a genuine OPEN two-gap clean
insertion. Retained classes are arbitrary and two fresh colors are split
by the exact original mate generators, with no supplied kernel premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean
open InitialWrapHermite CompressedLiftGram
variable {F C : Type} {n : ℕ}

noncomputable def circleEquiv (L : FiniteOpenDoubleGap.Layout n) :
    PhysicalCircle C n ⊕ GramCoordinateOccurrence 2 ≃ PhysicalCircle C (n+2) :=
  (Equiv.sumAssoc C (Fin n × Fin 2) (Fin 2 × Fin 2)).trans
    ((Equiv.sumCongr (Equiv.refl C) (Equiv.sumProdDistrib (Fin n) (Fin 2) (Fin 2)).symm).trans
      (Equiv.sumCongr (Equiv.refl C) (Equiv.prodCongr (FiniteOpenDoubleGap.edgeEquiv L) (Equiv.refl _))))

@[simp] theorem circleEquiv_source (L : FiniteOpenDoubleGap.Layout n) (c : C) :
    circleEquiv L (.inl (.inl c))=.inl c := rfl
@[simp] theorem circleEquiv_old (L : FiniteOpenDoubleGap.Layout n) (e : Fin n) (u : Fin 2) :
    circleEquiv (C:=C) L (.inl (.inr (e,u)))=.inr (FiniteOpenDoubleGap.edgeEquiv L (.inl e),u) := rfl
@[simp] theorem circleEquiv_new (L : FiniteOpenDoubleGap.Layout n) (j u : Fin 2) :
    circleEquiv (C:=C) L (.inr (j,u))=.inr (FiniteOpenDoubleGap.edgeEquiv L (.inr j),u) := rfl

theorem slotCircle_old (r : F → ℕ) (fc : F → C) (L : FiniteOpenDoubleGap.Layout n)
    (z : GlobalSlots (degree r n)) :
    factorCircle fc (n+2) (cleanSlotEquiv r L (.inl z)).1=
      circleEquiv L (.inl (factorCircle fc n z.1)) := by
  rw [cleanSlotEquiv_old_factor]
  rcases z with ⟨f,u⟩
  cases f <;> rfl

theorem slotCircle_new (r : F → ℕ) (fc : F → C) (L : FiniteOpenDoubleGap.Layout n)
    (z : GramWickSlot 2) :
    factorCircle fc (n+2) (cleanSlotEquiv r L (.inr z)).1=
      circleEquiv L (.inr (gramFactorCoordinate z.1)) := by
  rw [cleanSlotEquiv_new_factor]
  rcases z with ⟨⟨e,u⟩,a⟩
  fin_cases u <;> rfl

private theorem freshLabel_mate (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
    (z : GramWickSlot 2) :
    gramCorePathNewCoordinateLabel π (gramFactorCoordinate ((gramCorePathNewRawPairing side π).val z).1)=
      gramCorePathNewCoordinateLabel π (gramFactorCoordinate z.1) := by
  obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩:=(gramCorePathNewSlotEquiv side).surjective z
  rw [gramCorePathNewRawPairing_apply]
  fin_cases j <;> simp [gramCorePathNewMate,gramCorePathNewCoordinateLabel,
    gramCorePathNewSlotEquiv_apply,gramEndpointSlot_coordinate]

private theorem freshCoordinate_pair (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    (gramCoordinateSetoid (gramCorePathNewRawPairing side π)).r (1,π u) (0,u) := by
  have h:=Relation.EqvGen.rel _ _ (GramCoordinateStep.mate
    (P:=gramCorePathNewRawPairing side π) (gramCorePathNewSlotEquiv side ((0,0),u)))
  change (gramCoordinateSetoid (gramCorePathNewRawPairing side π)).r
    (gramFactorCoordinate ((gramCorePathNewRawPairing side π).val
      (gramCorePathNewSlotEquiv side ((0,0),u))).1)
    (gramFactorCoordinate (gramCorePathNewSlotEquiv side ((0,0),u)).1) at h
  rw [gramCorePathNewRawPairing_apply] at h
  simpa only [gramCorePathNewMate,ite_true,gramCorePathNewSlotEquiv_apply,
    gramEndpointSlot_coordinate] using h

private theorem freshCoordinate_normalize (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
    (c : GramCoordinateOccurrence 2) :
    (gramCoordinateSetoid (gramCorePathNewRawPairing side π)).r
      c (0,gramCorePathNewCoordinateLabel π c) := by
  rcases c with ⟨j,u⟩
  fin_cases j
  · exact (gramCoordinateSetoid _).refl _
  · change (gramCoordinateSetoid (gramCorePathNewRawPairing side π)).r (1,u) (0,π.symm u)
    simpa only [Equiv.apply_symm_apply] using freshCoordinate_pair side π (π.symm u)

section Kernel
variable (r : F → ℕ) (fc : F → C) (U : Setoid C)
  (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2 → Fin 2)
  (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)

noncomputable def quotientCircleLabel (c : PhysicalCircle C (n+2)) :
    Quotient (circleSetoid r fc n U P) ⊕ Fin 2 :=
  match (circleEquiv L).symm c with
  | .inl c=>.inl (Quotient.mk _ c)
  | .inr c=>.inr (gramCorePathNewCoordinateLabel π c)

@[simp] theorem quotientCircleLabel_old (c : PhysicalCircle C n) :
    quotientCircleLabel r fc U L π P (circleEquiv L (.inl c))=.inl (Quotient.mk _ c) := by
  simp only [quotientCircleLabel,Equiv.symm_apply_apply]
@[simp] theorem quotientCircleLabel_new (c : GramCoordinateOccurrence 2) :
    quotientCircleLabel r fc U L π P (circleEquiv L (.inr c))=
      .inr (gramCorePathNewCoordinateLabel π c) := by
  simp only [quotientCircleLabel,Equiv.symm_apply_apply]

theorem circleSetoid_le_label :
    circleSetoid r fc (n+2) U (cleanRawInsert r L side π P) ≤
      Setoid.ker (quotientCircleLabel r fc U L π P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    obtain ⟨z,rfl⟩:=(cleanSlotEquiv r L).surjective z
    cases z with
    | inl z=>
      change quotientCircleLabel r fc U L π P
        (factorCircle fc (n+2) ((cleanRawInsert r L side π P).val (cleanSlotEquiv r L (.inl z))).1)=_
      rw [cleanRawInsert_old,slotCircle_old,slotCircle_old,quotientCircleLabel_old,quotientCircleLabel_old]
      exact congrArg Sum.inl (Quotient.sound (circleSetoid_mate r fc n U P z))
    | inr z=>
      change quotientCircleLabel r fc U L π P
        (factorCircle fc (n+2) ((cleanRawInsert r L side π P).val (cleanSlotEquiv r L (.inr z))).1)=_
      rw [cleanRawInsert_new,slotCircle_new,slotCircle_new,quotientCircleLabel_new,quotientCircleLabel_new]
      exact congrArg Sum.inr (freshLabel_mate side π z)
  | retained a b h=>
    have ha:=quotientCircleLabel_old r fc U L π P (.inl a)
    have hb:=quotientCircleLabel_old r fc U L π P (.inl b)
    rw [circleEquiv_source] at ha hb
    change quotientCircleLabel r fc U L π P (.inl a)=quotientCircleLabel r fc U L π P (.inl b)
    rw [ha,hb]
    exact congrArg Sum.inl (Quotient.sound (circleSetoid_retained r fc n U P a b h))

theorem circleSetoid_old_lift : circleSetoid r fc n U P ≤
    Setoid.comap (fun c=>circleEquiv L (.inl c))
      (circleSetoid r fc (n+2) U (cleanRawInsert r L side π P)) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    have hh:=circleSetoid_mate r fc (n+2) U (cleanRawInsert r L side π P)
      (cleanSlotEquiv r L (.inl z))
    rw [cleanRawInsert_old,slotCircle_old,slotCircle_old] at hh
    exact hh
  | retained a b h=>
    change (circleSetoid r fc (n+2) U (cleanRawInsert r L side π P)).r
      (circleEquiv L (.inl (.inl a))) (circleEquiv L (.inl (.inl b)))
    rw [circleEquiv_source,circleEquiv_source]
    exact circleSetoid_retained r fc (n+2) U (cleanRawInsert r L side π P) a b h

theorem circleSetoid_new_lift : gramCoordinateSetoid (gramCorePathNewRawPairing side π) ≤
    Setoid.comap (fun c=>circleEquiv L (.inr c))
      (circleSetoid r fc (n+2) U (cleanRawInsert r L side π P)) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    have hh:=circleSetoid_mate r fc (n+2) U (cleanRawInsert r L side π P)
      (cleanSlotEquiv r L (.inr z))
    rw [cleanRawInsert_new,slotCircle_new,slotCircle_new] at hh
    exact hh

theorem quotientCircleLabel_kernel_le : Setoid.ker (quotientCircleLabel r fc U L π P) ≤
    circleSetoid r fc (n+2) U (cleanRawInsert r L side π P) := by
  intro a b h
  obtain ⟨a,rfl⟩:=(circleEquiv L).surjective a
  obtain ⟨b,rfl⟩:=(circleEquiv L).surjective b
  change quotientCircleLabel r fc U L π P (circleEquiv L a)=
    quotientCircleLabel r fc U L π P (circleEquiv L b) at h
  cases a with
  | inl a=>
    cases b with
    | inl b=>
      rw [quotientCircleLabel_old,quotientCircleLabel_old] at h
      exact circleSetoid_old_lift r fc U L side π P (Quotient.exact (Sum.inl.inj h))
    | inr b=>rw [quotientCircleLabel_old,quotientCircleLabel_new] at h;cases h
  | inr a=>
    cases b with
    | inl b=>rw [quotientCircleLabel_new,quotientCircleLabel_old] at h;cases h
    | inr b=>
      rw [quotientCircleLabel_new,quotientCircleLabel_new] at h
      have he:=Sum.inr.inj h
      have hr : (gramCoordinateSetoid (gramCorePathNewRawPairing side π)).r a b := by
        have ha:=freshCoordinate_normalize side π a
        rw [he] at ha
        exact (gramCoordinateSetoid (gramCorePathNewRawPairing side π)).trans ha
          ((gramCoordinateSetoid (gramCorePathNewRawPairing side π)).symm
            (freshCoordinate_normalize side π b))
      exact circleSetoid_new_lift r fc U L side π P hr

noncomputable def circleQuotientMap :
    Quotient (circleSetoid r fc (n+2) U (cleanRawInsert r L side π P)) →
      Quotient (circleSetoid r fc n U P) ⊕ Fin 2 :=
  Quotient.lift (quotientCircleLabel r fc U L π P)
    (fun _ _ h=>circleSetoid_le_label r fc U L side π P h)

/-- The actual generated circle quotient, with its complete old factor
and two fresh proper coordinate colors separated literally. -/
noncomputable def circleQuotientEquiv :
    Quotient (circleSetoid r fc (n+2) U (cleanRawInsert r L side π P)) ≃
      Quotient (circleSetoid r fc n U P) ⊕ Fin 2 := by
  apply Equiv.ofBijective (circleQuotientMap r fc U L side π P)
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h a=>
      induction b using Quotient.inductionOn with
      | h b=>intro h;exact Quotient.sound (quotientCircleLabel_kernel_le r fc U L side π P h)
  · intro a
    cases a with
    | inl a=>
      induction a using Quotient.inductionOn with
      | h a=>exact ⟨Quotient.mk _ (circleEquiv L (.inl a)),quotientCircleLabel_old r fc U L π P a⟩
    | inr u=>
      refine ⟨Quotient.mk _ (circleEquiv L (.inr (0,u))),?_⟩
      change quotientCircleLabel r fc U L π P (circleEquiv L (.inr (0,u)))=.inr u
      rw [quotientCircleLabel_new]
      rfl

@[simp] theorem circleQuotientEquiv_old (c : PhysicalCircle C n) :
    circleQuotientEquiv r fc U L side π P (Quotient.mk _ (circleEquiv L (.inl c)))=
      .inl (Quotient.mk _ c) := quotientCircleLabel_old r fc U L π P c
@[simp] theorem circleQuotientEquiv_new (c : GramCoordinateOccurrence 2) :
    circleQuotientEquiv r fc U L side π P (Quotient.mk _ (circleEquiv L (.inr c)))=
      .inr (gramCorePathNewCoordinateLabel π c) := quotientCircleLabel_new r fc U L π P c
end Kernel

end EllipsoidFitting.Graph.StationaryGramSource.OpenClean

end

/-! ## `open_clean_erasure` -/

section

/-! Genuine reverse restriction of an arbitrary original upper word.
The eight literal fresh mates determine a closed block; involutivity
then forces every old mate to remain old. No row or quotient premise is
required, and rebuilding recovers the entire original upper pairing. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean
open CompressedLiftGram InitialWrapHermite
variable {F : Type} {n : ℕ}

 def CleanFreshMates (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+2)) : Prop:=
  ∀z : GramWickSlot 2,U.val (cleanSlotEquiv r L (.inr z))=
    cleanSlotEquiv r L (.inr ((gramCorePathNewRawPairing side π).val z))

 theorem cleanFreshMates_old_exists (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+2))
    (hnew : CleanFreshMates r L side π U) (z : GlobalSlots (degree r n)) :
    ∃w : GlobalSlots (degree r n),U.val (cleanSlotEquiv r L (.inl z))=cleanSlotEquiv r L (.inl w):=by
  obtain ⟨x,hx⟩:=(cleanSlotEquiv r L).surjective (U.val (cleanSlotEquiv r L (.inl z)))
  cases x with
  | inl w=>exact ⟨w,hx.symm⟩
  | inr y=>
    have hh : U.val (cleanSlotEquiv r L (.inr y))=cleanSlotEquiv r L (.inl z):=by
      rw [hx,U.property.1]
    rw [hnew y] at hh
    have he:=(cleanSlotEquiv r L).injective hh
    cases he

noncomputable def cleanOldMate (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+2))
    (hnew : CleanFreshMates r L side π U) (z : GlobalSlots (degree r n)) :
    GlobalSlots (degree r n):=Classical.choose (cleanFreshMates_old_exists r L side π U hnew z)

 theorem cleanOldMate_spec (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+2))
    (hnew : CleanFreshMates r L side π U) (z : GlobalSlots (degree r n)) :
    U.val (cleanSlotEquiv r L (.inl z))=
      cleanSlotEquiv r L (.inl (cleanOldMate r L side π U hnew z)):=
  Classical.choose_spec (cleanFreshMates_old_exists r L side π U hnew z)

 theorem cleanOldMate_involutive (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+2))
    (hnew : CleanFreshMates r L side π U) :
    Function.Involutive (cleanOldMate r L side π U hnew):=by
  intro z
  apply Sum.inl.inj
  apply (cleanSlotEquiv r L).injective
  calc
    _=U.val (cleanSlotEquiv r L (.inl (cleanOldMate r L side π U hnew z))):=
      (cleanOldMate_spec r L side π U hnew _).symm
    _=U.val (U.val (cleanSlotEquiv r L (.inl z))):=
      congrArg U.val (cleanOldMate_spec r L side π U hnew z).symm
    _=_:=U.property.1 _

noncomputable def rawEraseClean (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+2))
    (hnew : CleanFreshMates r L side π U) : RawPairing r n:=by
  let f:=cleanOldMate r L side π U hnew
  have hf : Function.Involutive f:=cleanOldMate_involutive r L side π U hnew
  refine ⟨⟨f,f,hf,hf⟩,hf,?_⟩
  intro z hz
  have hc : (U.val (cleanSlotEquiv r L (.inl z))).1=(cleanSlotEquiv r L (.inl z)).1:=by
    rw [cleanOldMate_spec r L side π U hnew z,cleanSlotEquiv_old_factor,cleanSlotEquiv_old_factor]
    exact congrArg (fun a=>cleanFactorEquiv (F:=F) L (.inl a)) hz
  exact U.property.2 _ hc

 theorem rawEraseClean_old (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+2))
    (hnew : CleanFreshMates r L side π U) (z : GlobalSlots (degree r n)) :
    U.val (cleanSlotEquiv r L (.inl z))=
      cleanSlotEquiv r L (.inl ((rawEraseClean r L side π U hnew).val z)):=
  cleanOldMate_spec r L side π U hnew z

 theorem rawEraseClean_rebuild (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+2))
    (hnew : CleanFreshMates r L side π U) :
    cleanRawInsert r L side π (rawEraseClean r L side π U hnew)=U:=by
  apply Wick.Pairing.ext
  intro z
  obtain ⟨x,rfl⟩:=(cleanSlotEquiv r L).surjective z
  cases x with
  | inl z=>exact (cleanRawInsert_old r L side π _ z).trans (rawEraseClean_old r L side π U hnew z).symm
  | inr z=>exact (cleanRawInsert_new r L side π _ z).trans (hnew z).symm

 theorem rawEraseClean_insert (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) :
    rawEraseClean r L side π (cleanRawInsert r L side π P)
      (fun z=>cleanRawInsert_new r L side π P z)=P:=by
  apply cleanRawInsert_old_recover r L side π π
  exact rawEraseClean_rebuild r L side π (cleanRawInsert r L side π P) _

 theorem rawEraseClean_orientation_unique (r : F → ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π σ : Equiv.Perm (Fin 2)) (U : RawPairing r (n+2))
    (hπ : CleanFreshMates r L side π U) (hσ : CleanFreshMates r L side σ U) : π=σ:=by
  apply cleanRawInsert_orientation_recover r L side π σ
    (rawEraseClean r L side π U hπ) (rawEraseClean r L side σ U hσ)
  exact (rawEraseClean_rebuild r L side π U hπ).trans (rawEraseClean_rebuild r L side σ U hσ).symm

end EllipsoidFitting.Graph.StationaryGramSource.OpenClean

end

/-! ## `open_clean_rows` -/

section

/-! Exact original endpoint-slot and physical-row transport for one open
walk. The eligibility condition below is literal original cross-mates;
no generated row kernel or old-clean status occurs as a premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean
open InitialWrapHermite CompressedLiftGram
variable {F R : Type} {n : ℕ}

abbrev Boundary := FiniteOpenDoubleGap.Boundary

def endpointSlot (r : F→ℕ) (a : Fin n×Fin 2) (u : Fin 2) : GlobalSlots (degree r n) :=
  ⟨.inr (gramEndpointSlot a u).1,⟨0,by change 0<1;omega⟩⟩

theorem factorRow_endpoint (r : F→ℕ) (a : F→ R⊕Fin 2) (b : Fin n×Fin 2) (u : Fin 2) :
    factorRow a n (endpointSlot r b u).1=.inr (FiniteOpenDoubleGap.endpointIndex b) := by
  rcases b with ⟨e,s⟩
  fin_cases s <;> fin_cases u <;> rfl

theorem endpointSlot_injective (r : F→ℕ) :
    Function.Injective (fun z : (Fin n×Fin 2)×Fin 2=>endpointSlot r z.1 z.2) := by
  intro z w h
  have hf:=Sum.inr.inj (congrArg (fun x : GlobalSlots (degree r n)=>x.1) h)
  have hslot : gramEndpointSlot z.1 z.2=gramEndpointSlot w.1 w.2 :=
    (gramFreshFactorSlotEquiv n).symm.injective hf
  exact (gramEndpointSlotEquiv n).injective hslot

theorem cleanSlotEquiv_old_endpoint (r : F→ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (b : Fin n×Fin 2) (u : Fin 2) :
    cleanSlotEquiv r L (.inl (endpointSlot r b u))=
      endpointSlot r (FiniteOpenDoubleGap.old L b.1,b.2) u := by
  rcases b with ⟨e,s⟩
  fin_cases s <;> fin_cases u <;> rfl

noncomputable def rowMap (B : Boundary n) : PhysicalRow R n→ PhysicalRow R (n+2) :=
  Sum.map id B.oldPosition

noncomputable def rowEquiv (B : Boundary n) : PhysicalRow R n⊕Fin 2≃PhysicalRow R (n+2) :=
  (Equiv.sumAssoc R (Fin (n+1)) (Fin 2)).trans
    (Equiv.sumCongr (Equiv.refl R) B.rowEquiv)

@[simp] theorem rowEquiv_old (B : Boundary n) (v : PhysicalRow R n) :
    rowEquiv B (.inl v)=rowMap B v := by cases v <;> rfl
@[simp] theorem rowEquiv_new (B : Boundary n) (j : Fin 2) :
    rowEquiv (R:=R) B (.inr j)=.inr (B.fresh j) := rfl

theorem cleanSlotRow_source (r : F→ℕ) (a : F→ R⊕Fin 2) (B : Boundary n)
    (f : F) (u : Fin (r f)) :
    factorRow a (n+2) (cleanSlotEquiv r B.layout (.inl ⟨.inl f,u⟩)).1=
      rowMap B (factorRow a n (.inl f)) := by
  rw [cleanSlotEquiv_source]
  cases h : a f with
  | inl v=>simp [factorRow,h,rowMap]
  | inr t=>fin_cases t <;> simp [factorRow,h,rowMap,endpoint]

theorem cleanSlotRow_selected (r : F→ℕ) (a : F→ R⊕Fin 2) (B : Boundary n) (j u : Fin 2) :
    factorRow a (n+2) (cleanSlotEquiv r B.layout (.inl (endpointSlot r (B.endpoint j) u))).1=
      .inr (B.fresh j) := by
  rw [cleanSlotEquiv_old_endpoint,factorRow_endpoint,B.old_endpoint_selected]

theorem cleanSlotRow_unselected (r : F→ℕ) (a : F→ R⊕Fin 2) (B : Boundary n)
    (b : Fin n×Fin 2) (u : Fin 2) (hb : ∀j,b≠B.endpoint j) :
    factorRow a (n+2) (cleanSlotEquiv r B.layout (.inl (endpointSlot r b u))).1=
      rowMap B (factorRow a n (endpointSlot r b u).1) := by
  rw [cleanSlotEquiv_old_endpoint,factorRow_endpoint,B.old_endpoint_unselected b hb,factorRow_endpoint]
  rfl

theorem cleanSlotEquiv_new_endpoint (r : F→ℕ) (B : Boundary n) (j t u : Fin 2) :
    cleanSlotEquiv r B.layout (.inr (gramCorePathNewSlotEquiv B.side ((j,t),u)))=
      endpointSlot r (FiniteOpenDoubleGap.edgeEquiv B.layout (.inr j),
        gramCorePathSidePerm (B.side j) t) u := by
  change cleanSlotEquiv r B.layout (.inr (gramEndpointSlot (j,gramCorePathSidePerm (B.side j) t) u))=_
  generalize h : gramCorePathSidePerm (B.side j) t=s
  fin_cases s <;> fin_cases u <;> fin_cases j <;> rfl

theorem cleanSlotRow_new (r : F→ℕ) (a : F→ R⊕Fin 2) (B : Boundary n) (j t u : Fin 2) :
    factorRow a (n+2) (cleanSlotEquiv r B.layout
      (.inr (gramCorePathNewSlotEquiv B.side ((j,t),u)))).1=
      if t=0 then rowMap B (.inr (FiniteOpenDoubleGap.endpointIndex (B.endpoint j)))
      else .inr (B.fresh j) := by
  rw [cleanSlotEquiv_new_endpoint,factorRow_endpoint,B.new_endpoint_state]
  split_ifs <;> rfl

def SelectedSlot (r : F→ℕ) (B : Boundary n) (z : GlobalSlots (degree r n)) : Prop :=
  ∃j u,z=endpointSlot r (B.endpoint j) u

theorem cleanSlotRow_not_selected (r : F→ℕ) (a : F→ R⊕Fin 2) (B : Boundary n)
    (z : GlobalSlots (degree r n)) (hz : ¬SelectedSlot r B z) :
    factorRow a (n+2) (cleanSlotEquiv r B.layout (.inl z)).1=
      rowMap B (factorRow a n z.1) := by
  rcases z with ⟨g,v⟩
  cases g with
  | inl g=>exact cleanSlotRow_source r a B g v
  | inr g=>
    have hv : v=(0 : Fin 1) := by
      apply Fin.ext
      have h:=v.isLt
      change v.val<1 at h
      change v.val=0
      omega
    subst v
    rcases g with ⟨e,w⟩
    have hw : ∃t u : Fin 2,w.val=2*t.val+u.val := by
      fin_cases w
      · exact ⟨0,0,rfl⟩
      · exact ⟨0,1,rfl⟩
      · exact ⟨1,0,rfl⟩
      · exact ⟨1,1,rfl⟩
    obtain ⟨t,u,hw⟩:=hw
    have hw' : w=⟨2*t.val+u.val,by have ht:=t.isLt;have hu:=u.isLt;omega⟩ := Fin.ext hw
    rw [hw'] at hz ⊢
    have hslot : (⟨.inr (e,⟨2*t.val+u.val,by have ht:=t.isLt;have hu:=u.isLt;omega⟩),⟨0,by change 0<1;omega⟩⟩ :
        GlobalSlots (degree r n))=endpointSlot r (e,t) u := by
      fin_cases t <;> fin_cases u <;> rfl
    have hz' : ¬SelectedSlot r B (endpointSlot r (e,t) u) := by
      intro h
      exact hz ((congrArg (SelectedSlot r B) hslot).mpr h)
    have hn : ∀j,(e,t)≠B.endpoint j := by
      intro j hj
      exact hz' ⟨j,u,congrArg (fun b=>endpointSlot r b u) hj⟩
    have hgoal:=congrArg (fun z : GlobalSlots (degree r n)=>
      factorRow a (n+2) (cleanSlotEquiv r B.layout (.inl z)).1=
        rowMap B (factorRow a n z.1)) hslot
    exact hgoal.mpr (cleanSlotRow_unselected r a B (e,t) u hn)

def CrossMates (r : F→ℕ) (B : Boundary n) (P : RawPairing r n) : Prop :=
  ∀j u,∃v,P.val (endpointSlot r (B.endpoint j) u)=endpointSlot r (B.endpoint j.rev) v

theorem crossMates_selected (r : F→ℕ) (B : Boundary n) (P : RawPairing r n)
    (h : CrossMates r B P) (z : GlobalSlots (degree r n)) :
    SelectedSlot r B (P.val z) ↔ SelectedSlot r B z := by
  have hf : ∀x,SelectedSlot r B x→ SelectedSlot r B (P.val x) := by
    intro x hx
    obtain ⟨j,u,rfl⟩:=hx
    obtain ⟨v,hv⟩:=h j u
    exact ⟨j.rev,v,hv⟩
  constructor
  · intro hz
    have hh:=hf (P.val z) hz
    rw [P.property.1] at hh
    exact hh
  · exact hf z

theorem crossMates_row (r : F→ℕ) (a : F→ R⊕Fin 2) (B : Boundary n) (P : RawPairing r n)
    (h : CrossMates r B P) :
    (rowSetoid r a n P).r (.inr (FiniteOpenDoubleGap.endpointIndex (B.endpoint 0)))
      (.inr (FiniteOpenDoubleGap.endpointIndex (B.endpoint 1))) := by
  obtain ⟨v,hv⟩:=h 0 0
  have hh:=rowSetoid_mate r a n P (endpointSlot r (B.endpoint 0) 0)
  rw [hv,factorRow_endpoint,factorRow_endpoint] at hh
  exact (rowSetoid r a n P).symm hh

end EllipsoidFitting.Graph.StationaryGramSource.OpenClean

end

/-! ## `open_clean_interval_closure` -/

section

/-! A literal closed Gram interval cannot contain just one of the two
fresh clean edges. This uses original mates, including equal/open gaps;
there is no leading, generated-kernel or source-position premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean
open InitialWrapHermite CompressedLiftGram
namespace Interval
variable {F : Type} {n N : ℕ}

def ContainsEdge (I : LeadingInterval.Site N) (e : Fin N) : Prop :=
  ∃i : Fin I.length,LeadingInterval.edge I i=e

theorem containsEdge_iff (I : LeadingInterval.Site N) (e : Fin N) :
    ContainsEdge I e ↔ I.start≤ e.val ∧ e.val< I.stop := by
  constructor
  · rintro ⟨i,rfl⟩
    have hi:=i.isLt
    have hI:=LeadingInterval.start_add_length I
    change I.start≤ I.start+i.val ∧ I.start+i.val< I.stop
    omega
  · rintro ⟨h0,h1⟩
    have hI:=LeadingInterval.start_add_length I
    refine ⟨⟨e.val-I.start,by omega⟩,?_⟩
    apply Fin.ext
    change I.start+(e.val-I.start)=e.val
    omega

private theorem originalSlot_ext {r : F→ℕ} {M : ℕ}
    (z w : GlobalSlots (degree r M)) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨z,a⟩
  rcases w with ⟨w,b⟩
  change z=w at hf
  subst w
  have he : a=b := Fin.ext hv
  subst b
  rfl

/-- Every actual mate of a Gaussian factor on a closed interval remains
on an actual edge of that same interval. -/
theorem closed_mate_contains (r : F→ℕ) (I : LeadingInterval.Site N)
    (P : RawPairing r N) (h : LeadingInterval.Closed r I P)
    (z : GlobalSlots (degree r N)) (e e' : Fin N) (u v : Fin 4)
    (hz : z.1=.inr (e,u)) (hm : (P.val z).1=.inr (e',v))
    (he : ContainsEdge I e) : ContainsEdge I e' := by
  obtain ⟨i,hi⟩:=he
  let w : GramWickSlot I.length:=⟨(i,u),0⟩
  have hw : LeadingInterval.slot r I w=z := by
    apply originalSlot_ext
    · change Sum.inr (LeadingInterval.edge I i,u)=z.1
      rw [hi,hz]
    · have hd : degree r N z.1=1 := congrArg (degree r N) hz
      have hh : z.2.val<1 := by simpa only [hd] using z.2.isLt
      change 0=z.2.val
      omega
  obtain ⟨w',hh⟩:=h w
  rw [hw] at hh
  have hf:=congrArg Sigma.fst hh
  rw [hm] at hf
  change Sum.inr (LeadingInterval.edge I w'.1.1,w'.1.2)=Sum.inr (e',v) at hf
  exact ⟨w'.1.1,congrArg Prod.fst (Sum.inr.inj hf)⟩

theorem newSlot_factor (r : F→ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2→ Fin 2) (j t u : Fin 2) :
    (cleanSlotEquiv r L (.inr (gramCorePathNewSlotEquiv side ((j,t),u)))).1=
      .inr (FiniteOpenDoubleGap.edgeEquiv L (.inr j),
        (gramCorePathNewSlotEquiv side ((j,t),u)).1.2) := by
  rw [cleanSlotEquiv_new_factor,cleanFactorEquiv_new]
  simp only [gramCorePathNewSlotEquiv_apply,gramEndpointSlot_edge]

/-- Both fresh edges occur together in every actual mate-closed interval. -/
theorem closed_contains_fresh_reverse (r : F→ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (I : LeadingInterval.Site (n+2))
    (h : LeadingInterval.Closed r I (cleanRawInsert r L side π P)) (j : Fin 2)
    (hj : ContainsEdge I (FiniteOpenDoubleGap.edgeEquiv L (.inr j))) :
    ContainsEdge I (FiniteOpenDoubleGap.edgeEquiv L (.inr j.rev)) := by
  let a : GramCorePathNewCoordinates:=((j,0),0)
  let z:=cleanSlotEquiv r L (.inr (gramCorePathNewSlotEquiv side a))
  have hrev : (gramCorePathNewMate π a).1.1=j.rev := by
    fin_cases j <;> rfl
  have hm : ((cleanRawInsert r L side π P).val z).1=
      .inr (FiniteOpenDoubleGap.edgeEquiv L (.inr j.rev),
        (gramCorePathNewSlotEquiv side (gramCorePathNewMate π a)).1.2) := by
    dsimp only [z]
    rw [cleanRawInsert_new,gramCorePathNewRawPairing_apply,newSlot_factor]
    apply congrArg Sum.inr
    apply Prod.ext
    · exact congrArg (fun j : Fin 2=>FiniteOpenDoubleGap.edgeEquiv L (.inr j)) hrev
    · rfl
  exact closed_mate_contains r I _ h z _ _ _ _
    (newSlot_factor r L side j 0 0) hm hj

theorem closed_contains_fresh_iff (r : F→ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (I : LeadingInterval.Site (n+2))
    (h : LeadingInterval.Closed r I (cleanRawInsert r L side π P)) :
    ContainsEdge I (FiniteOpenDoubleGap.left L) ↔ ContainsEdge I (FiniteOpenDoubleGap.right L) := by
  constructor
  · exact closed_contains_fresh_reverse r L side π P I h 0
  · exact closed_contains_fresh_reverse r L side π P I h 1

end Interval
end EllipsoidFitting.Graph.StationaryGramSource.OpenClean

end
