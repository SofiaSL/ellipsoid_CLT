import graph.offdiag.gram.core.source_root_slices
import graph.offdiag.gram.core.path

/-!
# Two walk clean

This module collects the following parts, each in its own section:

- `two_walk_clean_slots`: A literal one-edge gap in each of two distinct open walks.  Arbitrary retained original Hermite factors keep their degrees and identities.
- `two_walk_clean_raw`: Full original-color raw clean insertion in two distinct walks.  The only fresh symbol is the common two-port permutation; both it and every old original mate are recoverable from the output in the fix
- `two_walk_clean_circles`: The actual circle relation of a two-walk clean insertion has two fresh classes. Retained original circle relations remain arbitrary and all old/new original mate generators are accounted for literally
- `two_walk_clean_erasure`: Genuine reverse restriction of an arbitrary original upper word. The eight literal fresh mates determine a closed block; involutivity then forces every old mate to remain old. No row or quotient premi
- `two_walk_clean_port_pairs`: Literal proper-port pairs in an arbitrary retained source. All retained pair constraints are preserved; fresh clean coordinates supply exactly one unequal pair. There is no source-injection assumption
-/

/-! ## `two_walk_clean_slots` -/

section

/-! A literal one-edge gap in each of two distinct open walks.  Arbitrary
retained original Hermite factors keep their degrees and identities. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open CompressedLiftGram InitialWrapHermite
variable {F : Type} {n m : ℕ}

abbrev Edge (n m : ℕ) := Fin n ⊕ Fin m
abbrev Factor (F : Type) (n m : ℕ) := F ⊕ (Edge n m × Fin 4)
def degree (r : F → ℕ) (n m : ℕ) : Factor F n m → ℕ := Sum.elim r (fun _=>1)
abbrev RawPairing (r : F → ℕ) (n m : ℕ) :=
  Wick.Pairing (fun z : GlobalSlots (degree r n m)=>z.1)

def edgeForward (p : Fin (n+1)) (q : Fin (m+1)) :
    Edge n m ⊕ Fin 2 → Edge (n+1) (m+1)
  | .inl (.inl e)=>.inl (p.succAbove e)
  | .inl (.inr e)=>.inr (q.succAbove e)
  | .inr j=>if j=0 then .inl p else .inr q

theorem edgeForward_injective (p : Fin (n+1)) (q : Fin (m+1)) :
    Function.Injective (edgeForward p q) := by
  intro x y h
  cases x with
  | inl x=>
    cases x with
    | inl e=>
      cases y with
      | inl y=>
        cases y with
        | inl f=>
          exact congrArg (fun a : Fin n=>(Sum.inl (Sum.inl a) : Edge n m ⊕ Fin 2))
            (Fin.succAbove_right_injective (Sum.inl.inj h))
        | inr f=>cases h
      | inr j=>
        fin_cases j
        · exact False.elim (Fin.succAbove_ne p e (Sum.inl.inj h))
        · cases h
    | inr e=>
      cases y with
      | inl y=>
        cases y with
        | inl f=>cases h
        | inr f=>
          exact congrArg (fun a : Fin m=>(Sum.inl (Sum.inr a) : Edge n m ⊕ Fin 2))
            (Fin.succAbove_right_injective (Sum.inr.inj h))
      | inr j=>
        fin_cases j
        · cases h
        · exact False.elim (Fin.succAbove_ne q e (Sum.inr.inj h))
  | inr i=>
    cases y with
    | inl y=>
      cases y with
      | inl e=>
        fin_cases i
        · exact False.elim (Fin.succAbove_ne p e (Sum.inl.inj h.symm))
        · cases h
      | inr e=>
        fin_cases i
        · cases h
        · exact False.elim (Fin.succAbove_ne q e (Sum.inr.inj h.symm))
    | inr j=>
      fin_cases i <;> fin_cases j <;> simp [edgeForward] at h ⊢

theorem edgeForward_surjective (p : Fin (n+1)) (q : Fin (m+1)) :
    Function.Surjective (edgeForward p q) := by
  intro x
  cases x with
  | inl e=>
    by_cases he : e=p
    · subst e
      exact ⟨.inr 0,rfl⟩
    · obtain ⟨a,ha⟩:=Fin.exists_succAbove_eq he
      exact ⟨.inl (.inl a),congrArg Sum.inl ha⟩
  | inr e=>
    by_cases he : e=q
    · subst e
      exact ⟨.inr 1,rfl⟩
    · obtain ⟨a,ha⟩:=Fin.exists_succAbove_eq he
      exact ⟨.inl (.inr a),congrArg Sum.inr ha⟩

noncomputable def edgeEquiv (p : Fin (n+1)) (q : Fin (m+1)) :
    Edge n m ⊕ Fin 2 ≃ Edge (n+1) (m+1) :=
  Equiv.ofBijective (edgeForward p q) ⟨edgeForward_injective p q,edgeForward_surjective p q⟩

@[simp] theorem edgeEquiv_old_left (p : Fin (n+1)) (q : Fin (m+1)) (e : Fin n) :
    edgeEquiv p q (.inl (.inl e))=.inl (p.succAbove e) := rfl
@[simp] theorem edgeEquiv_old_right (p : Fin (n+1)) (q : Fin (m+1)) (e : Fin m) :
    edgeEquiv p q (.inl (.inr e))=.inr (q.succAbove e) := rfl
@[simp] theorem edgeEquiv_new_zero (p : Fin (n+1)) (q : Fin (m+1)) :
    edgeEquiv p q (.inr 0)=.inl p := rfl
@[simp] theorem edgeEquiv_new_one (p : Fin (n+1)) (q : Fin (m+1)) :
    edgeEquiv p q (.inr 1)=.inr q := rfl

noncomputable def factorEquiv (p : Fin (n+1)) (q : Fin (m+1)) :
    Factor F n m ⊕ GramTraceFactor 2 ≃ Factor F (n+1) (m+1) :=
  (Equiv.sumAssoc F (Edge n m × Fin 4) (Fin 2 × Fin 4)).trans
    ((Equiv.sumCongr (Equiv.refl F) (Equiv.sumProdDistrib (Edge n m) (Fin 2) (Fin 4)).symm).trans
      (Equiv.sumCongr (Equiv.refl F) (Equiv.prodCongr (edgeEquiv p q) (Equiv.refl _))))

@[simp] theorem factorEquiv_source (p : Fin (n+1)) (q : Fin (m+1)) (f : F) :
    factorEquiv p q (.inl (.inl f))=.inl f := rfl
@[simp] theorem factorEquiv_old (p : Fin (n+1)) (q : Fin (m+1)) (e : Edge n m) (u : Fin 4) :
    factorEquiv (F:=F) p q (.inl (.inr (e,u)))=.inr (edgeEquiv p q (.inl e),u) := rfl
@[simp] theorem factorEquiv_new (p : Fin (n+1)) (q : Fin (m+1)) (j : Fin 2) (u : Fin 4) :
    factorEquiv (F:=F) p q (.inr (j,u))=.inr (edgeEquiv p q (.inr j),u) := rfl

theorem factorEquiv_degree (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (f : Factor F n m ⊕ GramTraceFactor 2) :
    degree r (n+1) (m+1) (factorEquiv p q f)=Sum.elim (degree r n m) (fun _=>1) f := by
  cases f with
  | inl f=>cases f <;> rfl
  | inr f=>rfl

/-- Every old original slot and all eight new original slots are present
exactly once.  The retained source is untouched by this literal map. -/
noncomputable def slotEquiv (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1)) :
    GlobalSlots (degree r n m) ⊕ GramWickSlot 2 ≃ GlobalSlots (degree r (n+1) (m+1)) :=
  (Equiv.sumSigmaDistrib (fun f : Factor F n m ⊕ GramTraceFactor 2 =>
    Fin (Sum.elim (degree r n m) (fun _=>1) f))).symm.trans
      (Equiv.sigmaCongr (factorEquiv p q)
        (fun f=>finCongr (factorEquiv_degree r p q f).symm))

theorem slotEquiv_old_factor (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (z : GlobalSlots (degree r n m)) :
    (slotEquiv r p q (.inl z)).1=factorEquiv p q (.inl z.1) := rfl

theorem slotEquiv_new_factor (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (z : GramWickSlot 2) :
    (slotEquiv r p q (.inr z)).1=factorEquiv (F:=F) p q (.inr z.1) := rfl

@[simp] theorem slotEquiv_source (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (f : F) (u : Fin (r f)) : slotEquiv r p q (.inl ⟨.inl f,u⟩)=⟨.inl f,u⟩ := rfl

end EllipsoidFitting.Graph.StationaryTwoWalkSource

end

/-! ## `two_walk_clean_raw` -/

section

/-! Full original-color raw clean insertion in two distinct walks.  The
only fresh symbol is the common two-port permutation; both it and every
old original mate are recoverable from the output in the fixed chart. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open CompressedLiftGram InitialWrapHermite
variable {F : Type} {n m : ℕ}

noncomputable def insertedPerm (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n m) :
    Equiv.Perm (GlobalSlots (degree r (n+1) (m+1))) :=
  (slotEquiv r p q).symm.trans
    ((Equiv.sumCongr P.val (gramCorePathNewRawPairing side π).val).trans (slotEquiv r p q))

@[simp] theorem insertedPerm_old (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n m)
    (z : GlobalSlots (degree r n m)) :
    insertedPerm r p q side π P (slotEquiv r p q (.inl z))=
      slotEquiv r p q (.inl (P.val z)) := by
  simp only [insertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]

@[simp] theorem insertedPerm_new (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n m)
    (z : GramWickSlot 2) :
    insertedPerm r p q side π P (slotEquiv r p q (.inr z))=
      slotEquiv r p q (.inr ((gramCorePathNewRawPairing side π).val z)) := by
  simp only [insertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr]

noncomputable def rawInsert (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n m) :
    RawPairing r (n+1) (m+1) := by
  refine ⟨insertedPerm r p q side π P,?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩:=(slotEquiv r p q).surjective z
    cases x with
    | inl x=>rw [insertedPerm_old,insertedPerm_old,P.property.1]
    | inr x=>rw [insertedPerm_new,insertedPerm_new,(gramCorePathNewRawPairing side π).property.1]
  · intro z h
    obtain ⟨x,rfl⟩:=(slotEquiv r p q).surjective z
    cases x with
    | inl x=>
      rw [insertedPerm_old] at h
      have he:=(slotEquiv_old_factor r p q (P.val x)).symm.trans
        (h.trans (slotEquiv_old_factor r p q x))
      exact P.property.2 x (Sum.inl.inj ((factorEquiv (F:=F) p q).injective he))
    | inr x=>
      rw [insertedPerm_new] at h
      have he:=(slotEquiv_new_factor r p q ((gramCorePathNewRawPairing side π).val x)).symm.trans
        (h.trans (slotEquiv_new_factor r p q x))
      exact (gramCorePathNewRawPairing side π).property.2 x
        (Sum.inr.inj ((factorEquiv (F:=F) p q).injective he))

@[simp] theorem rawInsert_old (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n m)
    (z : GlobalSlots (degree r n m)) :
    (rawInsert r p q side π P).val (slotEquiv r p q (.inl z))=
      slotEquiv r p q (.inl (P.val z)) := insertedPerm_old r p q side π P z

@[simp] theorem rawInsert_new (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n m)
    (z : GramWickSlot 2) :
    (rawInsert r p q side π P).val (slotEquiv r p q (.inr z))=
      slotEquiv r p q (.inr ((gramCorePathNewRawPairing side π).val z)) :=
  insertedPerm_new r p q side π P z

theorem rawInsert_old_recover (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π σ : Equiv.Perm (Fin 2)) (P Q : RawPairing r n m)
    (h : rawInsert r p q side π P=rawInsert r p q side σ Q) : P=Q := by
  apply Wick.Pairing.ext
  intro z
  have he:=congrArg (fun R : RawPairing r (n+1) (m+1)=>R.val (slotEquiv r p q (.inl z))) h
  rw [rawInsert_old,rawInsert_old] at he
  exact Sum.inl.inj ((slotEquiv r p q).injective he)

theorem rawInsert_orientation_recover (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π σ : Equiv.Perm (Fin 2)) (P Q : RawPairing r n m)
    (h : rawInsert r p q side π P=rawInsert r p q side σ Q) : π=σ := by
  apply Equiv.ext
  intro u
  let z : GramCorePathNewCoordinates:=((0,0),u)
  have he:=congrArg (fun R : RawPairing r (n+1) (m+1)=>
    R.val (slotEquiv r p q (.inr (gramCorePathNewSlotEquiv side z)))) h
  rw [rawInsert_new,rawInsert_new] at he
  have hm:=Sum.inr.inj ((slotEquiv r p q).injective he)
  rw [gramCorePathNewRawPairing_apply,gramCorePathNewRawPairing_apply] at hm
  have hz:=(gramCorePathNewSlotEquiv side).injective hm
  have hu:=congrArg Prod.snd hz
  simpa only [z,gramCorePathNewMate,ite_true] using hu

/-- Joint recovery keeps one orientation for both ends, and recovers the
entire retained original word without storing it in an auxiliary record. -/
theorem rawInsert_data_injective (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) :
    Function.Injective (fun x : Equiv.Perm (Fin 2) × RawPairing r n m=>
      rawInsert r p q side x.1 x.2) := by
  rintro ⟨π,P⟩ ⟨σ,Q⟩ h
  exact Prod.ext (rawInsert_orientation_recover r p q side π σ P Q h)
    (rawInsert_old_recover r p q side π σ P Q h)

end EllipsoidFitting.Graph.StationaryTwoWalkSource

end

/-! ## `two_walk_clean_circles` -/

section

/-! The actual circle relation of a two-walk clean insertion has two
fresh classes. Retained original circle relations remain arbitrary and
all old/new original mate generators are accounted for literally. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open InitialWrapHermite CompressedLiftGram
variable {F C : Type} {n m : ℕ}

abbrev PhysicalCircle (C : Type) (n m : ℕ) := C ⊕ (Edge n m × Fin 2)
def factorCircle (fc : F → C) (n m : ℕ) : Factor F n m → PhysicalCircle C n m
  | .inl f=>.inl (fc f)
  | .inr (e,u)=>.inr (e,⟨u.val%2,Nat.mod_lt _ (by omega)⟩)

noncomputable def circleEquiv (p : Fin (n+1)) (q : Fin (m+1)) :
    PhysicalCircle C n m ⊕ GramCoordinateOccurrence 2 ≃ PhysicalCircle C (n+1) (m+1) :=
  (Equiv.sumAssoc C (Edge n m × Fin 2) (Fin 2 × Fin 2)).trans
    ((Equiv.sumCongr (Equiv.refl C) (Equiv.sumProdDistrib (Edge n m) (Fin 2) (Fin 2)).symm).trans
      (Equiv.sumCongr (Equiv.refl C) (Equiv.prodCongr (edgeEquiv p q) (Equiv.refl _))))

@[simp] theorem circleEquiv_source (p : Fin (n+1)) (q : Fin (m+1)) (c : C) :
    circleEquiv p q (.inl (.inl c))=.inl c := rfl
@[simp] theorem circleEquiv_old (p : Fin (n+1)) (q : Fin (m+1)) (e : Edge n m) (u : Fin 2) :
    circleEquiv (C:=C) p q (.inl (.inr (e,u)))=.inr (edgeEquiv p q (.inl e),u) := rfl
@[simp] theorem circleEquiv_new (p : Fin (n+1)) (q : Fin (m+1)) (j u : Fin 2) :
    circleEquiv (C:=C) p q (.inr (j,u))=.inr (edgeEquiv p q (.inr j),u) := rfl

theorem slotCircle_old (r : F → ℕ) (fc : F → C) (p : Fin (n+1)) (q : Fin (m+1))
    (z : GlobalSlots (degree r n m)) :
    factorCircle fc (n+1) (m+1) (slotEquiv r p q (.inl z)).1=
      circleEquiv p q (.inl (factorCircle fc n m z.1)) := by
  rw [slotEquiv_old_factor]
  rcases z with ⟨f,u⟩
  cases f <;> rfl

theorem slotCircle_new (r : F → ℕ) (fc : F → C) (p : Fin (n+1)) (q : Fin (m+1))
    (z : GramWickSlot 2) :
    factorCircle fc (n+1) (m+1) (slotEquiv r p q (.inr z)).1=
      circleEquiv p q (.inr (gramFactorCoordinate z.1)) := by
  rw [slotEquiv_new_factor]
  rcases z with ⟨⟨e,u⟩,a⟩
  fin_cases u <;> rfl

inductive CircleStep (r : F → ℕ) (fc : F → C) (n m : ℕ) (U : Setoid C)
    (P : RawPairing r n m) : PhysicalCircle C n m → PhysicalCircle C n m → Prop
  | mate (z : GlobalSlots (degree r n m)) : CircleStep r fc n m U P
      (factorCircle fc n m (P.val z).1) (factorCircle fc n m z.1)
  | retained (a b : C) (h : U a b) : CircleStep r fc n m U P (.inl a) (.inl b)

def circleSetoid (r : F → ℕ) (fc : F → C) (n m : ℕ) (U : Setoid C)
    (P : RawPairing r n m) : Setoid (PhysicalCircle C n m) :=
  Relation.EqvGen.setoid (CircleStep r fc n m U P)

theorem circleSetoid_mate (r : F → ℕ) (fc : F → C) (n m : ℕ) (U : Setoid C)
    (P : RawPairing r n m) (z : GlobalSlots (degree r n m)) :
    (circleSetoid r fc n m U P).r (factorCircle fc n m (P.val z).1) (factorCircle fc n m z.1) :=
  Relation.EqvGen.rel _ _ (CircleStep.mate z)

theorem circleSetoid_retained (r : F → ℕ) (fc : F → C) (n m : ℕ) (U : Setoid C)
    (P : RawPairing r n m) (a b : C) (h : U a b) :
    (circleSetoid r fc n m U P).r (.inl a) (.inl b) :=
  Relation.EqvGen.rel _ _ (CircleStep.retained a b h)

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
  (p : Fin (n+1)) (q : Fin (m+1)) (side : Fin 2 → Fin 2)
  (π : Equiv.Perm (Fin 2)) (P : RawPairing r n m)

noncomputable def quotientCircleLabel (c : PhysicalCircle C (n+1) (m+1)) :
    Quotient (circleSetoid r fc n m U P) ⊕ Fin 2 :=
  match (circleEquiv p q).symm c with
  | .inl c=>.inl (Quotient.mk _ c)
  | .inr c=>.inr (gramCorePathNewCoordinateLabel π c)

@[simp] theorem quotientCircleLabel_old (c : PhysicalCircle C n m) :
    quotientCircleLabel r fc U p q π P (circleEquiv p q (.inl c))=.inl (Quotient.mk _ c) := by
  simp only [quotientCircleLabel,Equiv.symm_apply_apply]
@[simp] theorem quotientCircleLabel_new (c : GramCoordinateOccurrence 2) :
    quotientCircleLabel r fc U p q π P (circleEquiv p q (.inr c))=
      .inr (gramCorePathNewCoordinateLabel π c) := by
  simp only [quotientCircleLabel,Equiv.symm_apply_apply]

theorem circleSetoid_le_label :
    circleSetoid r fc (n+1) (m+1) U (rawInsert r p q side π P) ≤
      Setoid.ker (quotientCircleLabel r fc U p q π P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    obtain ⟨z,rfl⟩:=(slotEquiv r p q).surjective z
    cases z with
    | inl z=>
      change quotientCircleLabel r fc U p q π P
        (factorCircle fc (n+1) (m+1) ((rawInsert r p q side π P).val (slotEquiv r p q (.inl z))).1)=_
      rw [rawInsert_old,slotCircle_old,slotCircle_old,quotientCircleLabel_old,quotientCircleLabel_old]
      exact congrArg Sum.inl (Quotient.sound (circleSetoid_mate r fc n m U P z))
    | inr z=>
      change quotientCircleLabel r fc U p q π P
        (factorCircle fc (n+1) (m+1) ((rawInsert r p q side π P).val (slotEquiv r p q (.inr z))).1)=_
      rw [rawInsert_new,slotCircle_new,slotCircle_new,quotientCircleLabel_new,quotientCircleLabel_new]
      exact congrArg Sum.inr (freshLabel_mate side π z)
  | retained a b h=>
    have ha:=quotientCircleLabel_old r fc U p q π P (.inl a)
    have hb:=quotientCircleLabel_old r fc U p q π P (.inl b)
    rw [circleEquiv_source] at ha hb
    change quotientCircleLabel r fc U p q π P (.inl a)=quotientCircleLabel r fc U p q π P (.inl b)
    rw [ha,hb]
    exact congrArg Sum.inl (Quotient.sound (circleSetoid_retained r fc n m U P a b h))

theorem circleSetoid_old_lift : circleSetoid r fc n m U P ≤
    Setoid.comap (fun c=>circleEquiv p q (.inl c))
      (circleSetoid r fc (n+1) (m+1) U (rawInsert r p q side π P)) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    have hh:=circleSetoid_mate r fc (n+1) (m+1) U (rawInsert r p q side π P)
      (slotEquiv r p q (.inl z))
    rw [rawInsert_old,slotCircle_old,slotCircle_old] at hh
    exact hh
  | retained a b h=>
    change (circleSetoid r fc (n+1) (m+1) U (rawInsert r p q side π P)).r
      (circleEquiv p q (.inl (.inl a))) (circleEquiv p q (.inl (.inl b)))
    rw [circleEquiv_source,circleEquiv_source]
    exact circleSetoid_retained r fc (n+1) (m+1) U (rawInsert r p q side π P) a b h

theorem circleSetoid_new_lift : gramCoordinateSetoid (gramCorePathNewRawPairing side π) ≤
    Setoid.comap (fun c=>circleEquiv p q (.inr c))
      (circleSetoid r fc (n+1) (m+1) U (rawInsert r p q side π P)) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    have hh:=circleSetoid_mate r fc (n+1) (m+1) U (rawInsert r p q side π P)
      (slotEquiv r p q (.inr z))
    rw [rawInsert_new,slotCircle_new,slotCircle_new] at hh
    exact hh

theorem quotientCircleLabel_kernel_le : Setoid.ker (quotientCircleLabel r fc U p q π P) ≤
    circleSetoid r fc (n+1) (m+1) U (rawInsert r p q side π P) := by
  intro a b h
  obtain ⟨a,rfl⟩:=(circleEquiv p q).surjective a
  obtain ⟨b,rfl⟩:=(circleEquiv p q).surjective b
  change quotientCircleLabel r fc U p q π P (circleEquiv p q a)=
    quotientCircleLabel r fc U p q π P (circleEquiv p q b) at h
  cases a with
  | inl a=>
    cases b with
    | inl b=>
      rw [quotientCircleLabel_old,quotientCircleLabel_old] at h
      exact circleSetoid_old_lift r fc U p q side π P (Quotient.exact (Sum.inl.inj h))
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
      exact circleSetoid_new_lift r fc U p q side π P hr

noncomputable def circleQuotientMap :
    Quotient (circleSetoid r fc (n+1) (m+1) U (rawInsert r p q side π P)) →
      Quotient (circleSetoid r fc n m U P) ⊕ Fin 2 :=
  Quotient.lift (quotientCircleLabel r fc U p q π P)
    (fun _ _ h=>circleSetoid_le_label r fc U p q side π P h)

/-- The actual generated circle quotient, with its complete old factor
and two fresh proper coordinate colors separated literally. -/
noncomputable def circleQuotientEquiv :
    Quotient (circleSetoid r fc (n+1) (m+1) U (rawInsert r p q side π P)) ≃
      Quotient (circleSetoid r fc n m U P) ⊕ Fin 2 := by
  apply Equiv.ofBijective (circleQuotientMap r fc U p q side π P)
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h a=>
      induction b using Quotient.inductionOn with
      | h b=>intro h;exact Quotient.sound (quotientCircleLabel_kernel_le r fc U p q side π P h)
  · intro a
    cases a with
    | inl a=>
      induction a using Quotient.inductionOn with
      | h a=>exact ⟨Quotient.mk _ (circleEquiv p q (.inl a)),quotientCircleLabel_old r fc U p q π P a⟩
    | inr u=>
      refine ⟨Quotient.mk _ (circleEquiv p q (.inr (0,u))),?_⟩
      change quotientCircleLabel r fc U p q π P (circleEquiv p q (.inr (0,u)))=.inr u
      rw [quotientCircleLabel_new]
      rfl

@[simp] theorem circleQuotientEquiv_old (c : PhysicalCircle C n m) :
    circleQuotientEquiv r fc U p q side π P (Quotient.mk _ (circleEquiv p q (.inl c)))=
      .inl (Quotient.mk _ c) := quotientCircleLabel_old r fc U p q π P c
@[simp] theorem circleQuotientEquiv_new (c : GramCoordinateOccurrence 2) :
    circleQuotientEquiv r fc U p q side π P (Quotient.mk _ (circleEquiv p q (.inr c)))=
      .inr (gramCorePathNewCoordinateLabel π c) := quotientCircleLabel_new r fc U p q π P c
end Kernel

end EllipsoidFitting.Graph.StationaryTwoWalkSource

end

/-! ## `two_walk_clean_erasure` -/

section

/-! Genuine reverse restriction of an arbitrary original upper word.
The eight literal fresh mates determine a closed block; involutivity
then forces every old mate to remain old. No row or quotient premise is
required, and rebuilding recovers the entire original upper pairing. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open CompressedLiftGram InitialWrapHermite
variable {F : Type} {n m : ℕ}

 def CleanFreshMates (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+1) (m+1)) : Prop:=
  ∀z : GramWickSlot 2,U.val (slotEquiv r p q (.inr z))=
    slotEquiv r p q (.inr ((gramCorePathNewRawPairing side π).val z))

 theorem cleanFreshMates_old_exists (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+1) (m+1))
    (hnew : CleanFreshMates r p q side π U) (z : GlobalSlots (degree r n m)) :
    ∃w : GlobalSlots (degree r n m),U.val (slotEquiv r p q (.inl z))=slotEquiv r p q (.inl w):=by
  obtain ⟨x,hx⟩:=(slotEquiv r p q).surjective (U.val (slotEquiv r p q (.inl z)))
  cases x with
  | inl w=>exact ⟨w,hx.symm⟩
  | inr y=>
    have hh : U.val (slotEquiv r p q (.inr y))=slotEquiv r p q (.inl z):=by
      rw [hx,U.property.1]
    rw [hnew y] at hh
    have he:=(slotEquiv r p q).injective hh
    cases he

noncomputable def cleanOldMate (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+1) (m+1))
    (hnew : CleanFreshMates r p q side π U) (z : GlobalSlots (degree r n m)) :
    GlobalSlots (degree r n m):=Classical.choose (cleanFreshMates_old_exists r p q side π U hnew z)

 theorem cleanOldMate_spec (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+1) (m+1))
    (hnew : CleanFreshMates r p q side π U) (z : GlobalSlots (degree r n m)) :
    U.val (slotEquiv r p q (.inl z))=
      slotEquiv r p q (.inl (cleanOldMate r p q side π U hnew z)):=
  Classical.choose_spec (cleanFreshMates_old_exists r p q side π U hnew z)

 theorem cleanOldMate_involutive (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+1) (m+1))
    (hnew : CleanFreshMates r p q side π U) :
    Function.Involutive (cleanOldMate r p q side π U hnew):=by
  intro z
  apply Sum.inl.inj
  apply (slotEquiv r p q).injective
  calc
    _=U.val (slotEquiv r p q (.inl (cleanOldMate r p q side π U hnew z))):=
      (cleanOldMate_spec r p q side π U hnew _).symm
    _=U.val (U.val (slotEquiv r p q (.inl z))):=
      congrArg U.val (cleanOldMate_spec r p q side π U hnew z).symm
    _=_:=U.property.1 _

noncomputable def rawEraseClean (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+1) (m+1))
    (hnew : CleanFreshMates r p q side π U) : RawPairing r n m:=by
  let f:=cleanOldMate r p q side π U hnew
  have hf : Function.Involutive f:=cleanOldMate_involutive r p q side π U hnew
  refine ⟨⟨f,f,hf,hf⟩,hf,?_⟩
  intro z hz
  have hc : (U.val (slotEquiv r p q (.inl z))).1=(slotEquiv r p q (.inl z)).1:=by
    rw [cleanOldMate_spec r p q side π U hnew z,slotEquiv_old_factor,slotEquiv_old_factor]
    exact congrArg (fun a=>factorEquiv (F:=F) p q (.inl a)) hz
  exact U.property.2 _ hc

 theorem rawEraseClean_old (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+1) (m+1))
    (hnew : CleanFreshMates r p q side π U) (z : GlobalSlots (degree r n m)) :
    U.val (slotEquiv r p q (.inl z))=
      slotEquiv r p q (.inl ((rawEraseClean r p q side π U hnew).val z)):=
  cleanOldMate_spec r p q side π U hnew z

 theorem rawEraseClean_rebuild (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (U : RawPairing r (n+1) (m+1))
    (hnew : CleanFreshMates r p q side π U) :
    rawInsert r p q side π (rawEraseClean r p q side π U hnew)=U:=by
  apply Wick.Pairing.ext
  intro z
  obtain ⟨x,rfl⟩:=(slotEquiv r p q).surjective z
  cases x with
  | inl z=>exact (rawInsert_old r p q side π _ z).trans (rawEraseClean_old r p q side π U hnew z).symm
  | inr z=>exact (rawInsert_new r p q side π _ z).trans (hnew z).symm

 theorem rawEraseClean_insert (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n m) :
    rawEraseClean r p q side π (rawInsert r p q side π P)
      (fun z=>rawInsert_new r p q side π P z)=P:=by
  apply rawInsert_old_recover r p q side π π
  exact rawEraseClean_rebuild r p q side π (rawInsert r p q side π P) _

 theorem rawEraseClean_orientation_unique (r : F → ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π σ : Equiv.Perm (Fin 2)) (U : RawPairing r (n+1) (m+1))
    (hπ : CleanFreshMates r p q side π U) (hσ : CleanFreshMates r p q side σ U) : π=σ:=by
  apply rawInsert_orientation_recover r p q side π σ
    (rawEraseClean r p q side π U hπ) (rawEraseClean r p q side σ U hσ)
  exact (rawEraseClean_rebuild r p q side π U hπ).trans (rawEraseClean_rebuild r p q side σ U hσ).symm

end EllipsoidFitting.Graph.StationaryTwoWalkSource

end

/-! ## `two_walk_clean_port_pairs` -/

section

/-! Literal proper-port pairs in an arbitrary retained source. All
retained pair constraints are preserved; fresh clean coordinates supply
exactly one unequal pair. There is no source-injection assumption. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open InitialWrapHermite CompressedLiftGram
variable {F C : Type} {n k d : ℕ}

abbrev PortCircleLabels (r : F→ℕ) (fc : F→ C) (U : Setoid C) (n k : ℕ)
    (P : RawPairing r n k) (d : ℕ):=
  Quotient (circleSetoid r fc n k U P)→ Fin d

def CirclePortPairs (r : F→ℕ) (fc : F→ C) (U : Setoid C) (n k : ℕ)
    (P : RawPairing r n k) (pairs : List (C×C)) (g : PortCircleLabels r fc U n k P d) : Prop:=
  (∀a∈pairs,g (Quotient.mk _ (.inl a.1))≠g (Quotient.mk _ (.inl a.2)))∧
  ∀e : Edge n k,g (Quotient.mk _ (.inr (e,0)))≠g (Quotient.mk _ (.inr (e,1)))

section Clean
variable (r : F→ℕ) (fc : F→ C) (U : Setoid C)
  (p : Fin (n+1)) (q : Fin (k+1)) (side : Fin 2→ Fin 2)
  (π : Equiv.Perm (Fin 2)) (P : RawPairing r n k) (pairs : List (C×C))
local notation "Q"=>rawInsert r p q side π P
local notation "E"=>circleQuotientEquiv r fc U p q side π P

theorem circlePortPairs_clean_iff (g : PortCircleLabels r fc U (n+1) (k+1) Q d) :
    CirclePortPairs r fc U (n+1) (k+1) Q pairs g↔
      CirclePortPairs r fc U n k P pairs (fun z=>g ((E).symm (.inl z)))∧
      Function.Injective (fun u : Fin 2=>g ((E).symm (.inr u))):=by
  let old : PortCircleLabels r fc U n k P d:=fun z=>g ((E).symm (.inl z))
  let fresh : Fin 2→ Fin d:=fun u=>g ((E).symm (.inr u))
  have hold (a : PhysicalCircle C n k) :
      old (Quotient.mk _ a)=g (Quotient.mk _ (circleEquiv p q (.inl a))):=by
    change g ((E).symm (.inl (Quotient.mk _ a)))=_
    rw [←circleQuotientEquiv_old r fc U p q side π P a,Equiv.symm_apply_apply]
  have hret (a : C) : old (Quotient.mk _ (.inl a))=g (Quotient.mk _ (.inl a)):=hold _
  have hed (a : Edge n k) (u : Fin 2) :
      old (Quotient.mk _ (.inr (a,u)))=
        g (Quotient.mk _ (.inr (edgeEquiv p q (.inl a),u))):=hold _
  have hnew (j u : Fin 2) : fresh (gramCorePathNewCoordinateLabel π (j,u))=
      g (Quotient.mk _ (circleEquiv p q (.inr (j,u)))):=by
    change g ((E).symm (.inr (gramCorePathNewCoordinateLabel π (j,u))))=_
    rw [←circleQuotientEquiv_new r fc U p q side π P (j,u),Equiv.symm_apply_apply]
  constructor
  · rintro ⟨hr,hg⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a ha h
      exact hr a ha ((hret a.1).symm.trans (h.trans (hret a.2)))
    · intro a h
      exact hg (edgeEquiv p q (.inl a)) ((hed a 0).symm.trans (h.trans (hed a 1)))
    · intro u v h
      have hh : fresh (gramCorePathNewCoordinateLabel π (0,u))=
          fresh (gramCorePathNewCoordinateLabel π (0,v)):=h
      rw [hnew,hnew] at hh
      fin_cases u <;> fin_cases v
      · rfl
      · exact False.elim (hg (edgeEquiv p q (.inr 0)) hh)
      · exact False.elim (hg (edgeEquiv p q (.inr 0)) hh.symm)
      · rfl
  · rintro ⟨⟨hr,hg⟩,hf⟩
    refine ⟨?_,?_⟩
    · intro a ha h
      exact hr a ha ((hret a.1).trans (h.trans (hret a.2).symm))
    · intro a h
      obtain ⟨z,rfl⟩:=(edgeEquiv p q).surjective a
      cases z with
      | inl a=>exact hg a ((hed a 0).trans (h.trans (hed a 1).symm))
      | inr j=>
        have hh:=hf (show fresh (gramCorePathNewCoordinateLabel π (j,0))=
          fresh (gramCorePathNewCoordinateLabel π (j,1)) by rw [hnew,hnew];exact h)
        fin_cases j
        · change (0 : Fin 2)=1 at hh
          norm_num at hh
        · change π.symm 0=π.symm 1 at hh
          have h01:=π.symm.injective hh
          norm_num at h01
end Clean
end EllipsoidFitting.Graph.StationaryTwoWalkSource

end
