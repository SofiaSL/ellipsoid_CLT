import graph.offdiag.schur.collision.trace
import graph.offdiag.schur.source.ordinary_source_budget
import graph.offdiag.schur.mixed.copy_connectivity
import graph.three
import graph.matching.fiber_uncut_row_label
import graph.finite.surjection_anchors
import graph.finite.quotient.boundary_merge
import graph.two.slot_row_mate_recovery

/-!
# Trace fault geometry

This module collects the following parts, each in its own section:

- `trace_collision_palette`
- `trace_fault_geometry`: Actual H1 trace geometry. The two output colors are never merged. Only the bare slot chart is used to import local angular/source geometry. The cyclic output owner contributes ONE face, not one face p
-/

/-! ## `trace_collision_palette` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {K d m : ℕ}

/-- An equality at two distinct class addresses removes one actual
function coordinate. No independence of the proper-label palette is used. -/
private noncomputable def equalValuesEquiv {A B : Type*} (a b : A) (hab : a ≠ b) :
    {f : A → B //f a=f b} ≃ ({x : A //x ≠ a} → B) where
  toFun f x := f.val x.val
  invFun g := ⟨fun x => if h : x=a then g ⟨b,Ne.symm hab⟩ else g ⟨x,h⟩,by
    simp [Ne.symm hab]⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases hx : x=a
    · subst x
      simpa using f.property.symm
    · simp only [dite_eq_right hx]
  right_inv g := by
    funext x
    exact dite_eq_right x.property

private theorem equalValues_card {A : Type*} [Fintype A] (a b : A) (hab : a ≠ b) (d : ℕ) :
    Nat.card {f : A → Fin d //f a=f b}=d^(Nat.card A-1) := by
  rw [Nat.card_congr (equalValuesEquiv a b hab),Nat.card_fun,Nat.card_fin]
  have hc : Nat.card {x : A //x ≠ a}=Nat.card A-1 := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun x : A => x=a),Fintype.card_subtype_eq]
  rw [hc]

section Actual
variable (τ : Fin K → FramedShape) (l : Fin K → ℕ) (P : RawPairing τ l)

abbrev RowClass := Quotient (rowSetoid τ l P)
abbrev CircleClass := Quotient (circleSetoid τ l P)

noncomputable local instance collisionRowClassFintype : Fintype (RowClass τ l P) := Fintype.ofFinite _
noncomputable local instance collisionCircleClassFintype : Fintype (CircleClass τ l P) := Fintype.ofFinite _

abbrev EqualCircleLabels (c e : Circle τ l) (d m : ℕ) :=
  {X : GeneratedLabels τ l P d m //X.circle (Quotient.mk _ c)=X.circle (Quotient.mk _ e)}

/-- Absolute class-function count. Proper constraints may correlate
classes, so this is deliberately not card(full palette)/d. -/
theorem equalCircleLabels_card_le (c e : Circle τ l)
    (hce : (Quotient.mk (circleSetoid τ l P) c) ≠ Quotient.mk _ e) :
    Nat.card (EqualCircleLabels τ l P c e d m)  ≤ 
      m^Nat.card (RowClass τ l P)*d^(Nat.card (CircleClass τ l P)-1) := by
  let enc : EqualCircleLabels τ l P c e d m →
      (RowClass τ l P → Fin m) ×
        {f : CircleClass τ l P → Fin d //f (Quotient.mk _ c)=f (Quotient.mk _ e)} :=
    fun X => (X.val.row,⟨X.val.circle,X.property⟩)
  have hi : Function.Injective enc := by
    intro X Y h
    apply Subtype.ext
    exact GeneratedLabels.ext (congrArg Prod.fst h)
      (congrArg Subtype.val (congrArg Prod.snd h))
  have h := Nat.card_le_card_of_injective enc hi
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin,equalValues_card _ _ hce] using h

/-- The visible one-over-d form of the SAME absolute count. -/
theorem equalCircleLabels_card_cast_le (c e : Circle τ l)
    (hce : (Quotient.mk (circleSetoid τ l P) c) ≠ Quotient.mk _ e) (hd : 0 < d) :
    (Nat.card (EqualCircleLabels τ l P c e d m) : ℝ)  ≤ 
      (m : ℝ)^Nat.card (RowClass τ l P)*(d : ℝ)^Nat.card (CircleClass τ l P)/(d : ℝ) := by
  have hn : 1  ≤  Nat.card (CircleClass τ l P) := by
    have hpos : 0 < Nat.card (CircleClass τ l P) :=
      Nat.card_pos_iff.mpr ⟨⟨Quotient.mk (circleSetoid τ l P) c⟩,inferInstance⟩
    omega
  have hp : (d : ℝ)^(Nat.card (CircleClass τ l P)-1)=
      (d : ℝ)^Nat.card (CircleClass τ l P)/(d : ℝ) := by
    apply (eq_div_iff (by exact_mod_cast (Nat.ne_of_gt hd))).mpr
    rw [←pow_succ,Nat.sub_add_cancel hn]
  have h := equalCircleLabels_card_le (d := d) (m := m) τ l P c e hce
  have hh : (Nat.card (EqualCircleLabels τ l P c e d m) : ℝ)  ≤ 
      (m : ℝ)^Nat.card (RowClass τ l P)*(d : ℝ)^(Nat.card (CircleClass τ l P)-1) := by
    exact_mod_cast h
  rw [hp] at hh
  simpa only [mul_div_assoc] using hh

/-- This address is a literal incoming head slot, even when l b=0 and
its other physical-circle port belongs to the preceding trace copy. -/
noncomputable def headCircle (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (u : Fin 2) : Circle τ l :=
  slotCircle τ l (headSlot τ l hshape b (0,u))

theorem head_source_collision_iff (hshape : ∀b,ProperHorizontalShape (τ b))
    (X : GeneratedLabels τ l P d m) (b : Fin K) (u : Fin 2) (c : Fin ((τ b).interior+2)) :
    (coordinate τ l X.data X.query (headSlot τ l hshape b (0,u)).1).2=
        Terminal.circles (X.data b) c  ↔ 
      X.circle (Quotient.mk _ (headCircle τ l hshape b u))=
        X.circle (Quotient.mk _ (.inl ⟨b,c⟩)) := by
  have h := (congrArg Prod.snd (labels_factor τ l X.data X.query (headSlot τ l hshape b (0,u)))).symm
  rw [X.circleLabel] at h
  change _=X.circle (Quotient.mk _ (headCircle τ l hshape b u)) at h
  rw [h]
  rfl

/-- Only a genuinely distinct generated-class equality is in this
branch; identified collisions are retained for the separate receiver theorem. -/
def DistinctHeadSourceCollision (hshape : ∀b,ProperHorizontalShape (τ b))
    (b : Fin K) (X : GeneratedLabels τ l P d m) : Prop :=
  ∃u : Fin 2,∃c : Fin ((τ b).interior+2),
    (Quotient.mk (circleSetoid τ l P) (headCircle τ l hshape b u)) ≠ Quotient.mk _ (.inl ⟨b,c⟩) ∧
    (coordinate τ l X.data X.query (headSlot τ l hshape b (0,u)).1).2=Terminal.circles (X.data b) c

noncomputable def distinctCollisionCode (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K)
    (X : {X : GeneratedLabels τ l P d m //DistinctHeadSourceCollision τ l P hshape b X}) :
    Σu : Fin 2,Σc : Fin ((τ b).interior+2),
      {Y : GeneratedLabels τ l P d m //
        (Quotient.mk (circleSetoid τ l P) (headCircle τ l hshape b u)) ≠ Quotient.mk _ (.inl ⟨b,c⟩) ∧
        Y.circle (Quotient.mk _ (headCircle τ l hshape b u))=Y.circle (Quotient.mk _ (.inl ⟨b,c⟩))} := by
  let u := Classical.choose X.property
  let c := Classical.choose (Classical.choose_spec X.property)
  have h := Classical.choose_spec (Classical.choose_spec X.property)
  exact ⟨u,c,X.val,h.1,(head_source_collision_iff τ l P hshape X.val b u c).mp h.2⟩

theorem distinctHeadSourceCollision_card_le (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) :
    Nat.card {X : GeneratedLabels τ l P d m //DistinctHeadSourceCollision τ l P hshape b X}  ≤ 
      (2*((τ b).interior+2))*
        (m^Nat.card (RowClass τ l P)*d^(Nat.card (CircleClass τ l P)-1)) := by
  have hi : Function.Injective (distinctCollisionCode (d := d) (m := m) τ l P hshape b) := by
    intro X Y h
    exact Subtype.ext (congrArg (fun z => z.2.2.val) h)
  have hcard := Nat.card_le_card_of_injective _ hi
  have hf (u : Fin 2) (c : Fin ((τ b).interior+2)) :
      Nat.card {Y : GeneratedLabels τ l P d m //
        (Quotient.mk (circleSetoid τ l P) (headCircle τ l hshape b u)) ≠ Quotient.mk _ (.inl ⟨b,c⟩) ∧
        Y.circle (Quotient.mk _ (headCircle τ l hshape b u))=Y.circle (Quotient.mk _ (.inl ⟨b,c⟩))}  ≤ 
      m^Nat.card (RowClass τ l P)*d^(Nat.card (CircleClass τ l P)-1) := by
    by_cases hc : (Quotient.mk (circleSetoid τ l P) (headCircle τ l hshape b u))=Quotient.mk _ (.inl ⟨b,c⟩)
    · have he : IsEmpty {Y : GeneratedLabels τ l P d m //
          (Quotient.mk (circleSetoid τ l P) (headCircle τ l hshape b u)) ≠ Quotient.mk _ (.inl ⟨b,c⟩) ∧
          Y.circle (Quotient.mk _ (headCircle τ l hshape b u))=Y.circle (Quotient.mk _ (.inl ⟨b,c⟩))} :=
        ⟨fun Y => Y.property.1 hc⟩
      let := he
      simp only [Nat.card_of_isEmpty,Nat.zero_le]
    · have hi' := Nat.card_le_card_of_injective
        (fun Y : {Y : GeneratedLabels τ l P d m //
          (Quotient.mk (circleSetoid τ l P) (headCircle τ l hshape b u)) ≠ Quotient.mk _ (.inl ⟨b,c⟩) ∧
          Y.circle (Quotient.mk _ (headCircle τ l hshape b u))=Y.circle (Quotient.mk _ (.inl ⟨b,c⟩))} =>
          (⟨Y.val,Y.property.2⟩ : EqualCircleLabels τ l P (headCircle τ l hshape b u) (.inl ⟨b,c⟩) d m))
        (by
          intro X Y h
          have hh : X.val=Y.val := congrArg
            (fun Z : EqualCircleLabels τ l P (headCircle τ l hshape b u) (.inl ⟨b,c⟩) d m => Z.val) h
          exact Subtype.ext hh)
      exact hi'.trans (equalCircleLabels_card_le τ l P _ _ hc)
  calc
    _  ≤  ∑u : Fin 2,∑c : Fin ((τ b).interior+2),
        Nat.card {Y : GeneratedLabels τ l P d m //
          (Quotient.mk (circleSetoid τ l P) (headCircle τ l hshape b u)) ≠ Quotient.mk _ (.inl ⟨b,c⟩) ∧
          Y.circle (Quotient.mk _ (headCircle τ l hshape b u))=Y.circle (Quotient.mk _ (.inl ⟨b,c⟩))} := by
      simpa only [Nat.card_sigma] using hcard
    _  ≤  ∑u : Fin 2,∑c : Fin ((τ b).interior+2),
        m^Nat.card (RowClass τ l P)*d^(Nat.card (CircleClass τ l P)-1) :=
      Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun c _ => hf u c))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id];ring

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical

end

/-! ## `trace_fault_geometry` -/

section

/-! Actual H1 trace geometry. The two output colors are never merged.
Only the bare slot chart is used to import local angular/source geometry.
The cyclic output owner contributes ONE face, not one face per copy. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.FaultGeometry
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber OriginalEstimatesProof
variable {K d m : ℕ}

noncomputable local instance faultGeometryQuotientFintype {A : Type*} [Finite A] (r : Setoid A) :
    Fintype (Quotient r) := Fintype.ofFinite _

noncomputable abbrev physicalRowCount (τ : Fin K → FramedShape) (l : Fin K → ℕ) : ℕ := Nat.card (Row τ l)
noncomputable def rawTraceDeficit (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing τ l) : ℤ :=
  2*(physicalRowCount τ l : ℤ)-2*(Nat.card (Quotient (rowSetoid τ l P)) : ℤ)-
    (Nat.card (Quotient (circleSetoid τ l P)) : ℤ)
noncomputable def pairSlack (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) : ℤ :=
  (physicalRowCount τ l : ℤ)-
    (Nat.card (Quotient (pairSetoid (rawMatching τ l P) (angularMatching τ l hshape))) : ℤ)

abbrev TraceFaceOwner (τ : Fin K → FramedShape) (l : Fin K → ℕ) :=
  (Σb : Fin K,Option (Fin (τ b).squares) ⊕ Fin (l b)) ⊕ Unit

def compressFaceOwner (τ : Fin K → FramedShape) (l : Fin K → ℕ) :
    SchurSourcePhysical.AngularFaceOwner τ l → TraceFaceOwner τ l
  | ⟨b,.inl q⟩ => .inl ⟨b,.inl q⟩
  | ⟨b,.inr (.inl e)⟩ => .inl ⟨b,.inr e⟩
  | ⟨_,.inr (.inr _)⟩ => .inr ()

noncomputable def traceCircleOwner (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Circle τ l → TraceFaceOwner τ l
  | .inl ⟨b,c⟩ => .inl ⟨b,.inl ((SchurSourcePhysical.sourceAngularOwnership (hshape b)).owner c)⟩
  | .inr (.inl ⟨b,e,_⟩) => .inl ⟨b,.inr e⟩
  | .inr (.inr _) => .inr ()

noncomputable def traceSlotOwner (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : Slot τ l) : TraceFaceOwner τ l :=
  compressFaceOwner τ l (SchurSourcePhysical.slotAngularFaceOwner τ l hshape (geometrySlotEquiv τ l z))

theorem traceSlotOwner_eq_circleOwner (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : Slot τ l) :
    traceSlotOwner τ l hshape z=traceCircleOwner τ l hshape (slotCircle τ l z) := by
  rcases z with ⟨⟨b,u|f⟩,v⟩
  · rfl
  · rcases f with (⟨q,c⟩|u)|⟨e,u⟩ <;> rfl

theorem traceSlotOwner_angular (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : Slot τ l) :
    traceSlotOwner τ l hshape ((angularMatching τ l hshape).val z)=traceSlotOwner τ l hshape z := by
  unfold traceSlotOwner
  simp only [angularMatching,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact congrArg (compressFaceOwner τ l) (SchurSourcePhysical.sourceAngularMatching_faceOwner τ l hshape _)

private theorem trace90_card_option_fin (n : ℕ) : Nat.card (Option (Fin n))=n+1 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin]

theorem traceFaceOwner_card (τ : Fin K → FramedShape) (l : Fin K → ℕ) :
    Nat.card (TraceFaceOwner τ l)=physicalRowCount τ l+1 := by
  simp only [TraceFaceOwner,physicalRowCount,Nat.card_sum,Nat.card_sigma,
    trace90_card_option_fin,Nat.card_fin,Nat.card_unique,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one]; omega

theorem traceSlotOwner_surjective (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hK : 0 < K) :
    Function.Surjective (traceSlotOwner τ l hshape) := by
  intro o
  have hpre : ∃a : SchurSourcePhysical.AngularFaceOwner τ l,compressFaceOwner τ l a=o := by
    cases o with
    | inl o =>
        rcases o with ⟨b,q|e⟩
        · exact ⟨⟨b,.inl q⟩,rfl⟩
        · exact ⟨⟨b,.inr (.inl e)⟩,rfl⟩
    | inr u => cases u;exact ⟨⟨⟨0,hK⟩,.inr (.inr ())⟩,rfl⟩
  obtain ⟨a,ha⟩ := hpre
  obtain ⟨z,hz⟩ := SchurSourcePhysical.slotAngularFaceOwner_surjective τ l hshape a
  refine ⟨(geometrySlotEquiv τ l).symm z,?_⟩
  unfold traceSlotOwner
  rw [Equiv.apply_symm_apply,hz,ha]

noncomputable def traceFaceOwnerMap (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Quotient (pairSetoid (circleMatching τ l hshape) (angularMatching τ l hshape)) → TraceFaceOwner τ l :=
  Quotient.lift (traceSlotOwner τ l hshape) (by
    change pairSetoid (circleMatching τ l hshape) (angularMatching τ l hshape)  ≤ 
      Setoid.ker (traceSlotOwner τ l hshape)
    unfold pairSetoid
    rw [circleMatching_setoid]
    apply sup_le
    · intro z w h
      change traceSlotOwner τ l hshape z=traceSlotOwner τ l hshape w
      change slotCircle τ l z=slotCircle τ l w at h
      rw [traceSlotOwner_eq_circleOwner,traceSlotOwner_eq_circleOwner,h]
    · intro z w h
      change traceSlotOwner τ l hshape z=traceSlotOwner τ l hshape w
      rcases h with h|h
      · exact congrArg (traceSlotOwner τ l hshape) h
      · change z=(angularMatching τ l hshape).val w at h
        exact (congrArg (traceSlotOwner τ l hshape) h).trans (traceSlotOwner_angular τ l hshape w))

theorem qt_faces_ge_rows_add_one (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hK : 0 < K) :
    physicalRowCount τ l+1  ≤  Nat.card (Quotient
      (pairSetoid (circleMatching τ l hshape) (angularMatching τ l hshape))) := by
  rw [←traceFaceOwner_card]
  apply Nat.card_le_card_of_surjective (traceFaceOwnerMap τ l hshape)
  intro o
  obtain ⟨z,hz⟩ := traceSlotOwner_surjective τ l hshape hK o
  exact ⟨Quotient.mk _ z,hz⟩

noncomputable def wholeSetoid (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) : Setoid (Slot τ l) :=
  (pairSetoid (rawMatching τ l P) (angularMatching τ l hshape) ⊔
    matchingSetoid (circleMatching τ l hshape)) ⊔ Setoid.ker (slotRow τ l)

noncomputable def boundaryAnchor (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K) : Slot τ l :=
  (geometrySlotEquiv τ l).symm (SchurSourcePhysical.copyBoundaryAnchor τ l (fun _=>0) b)

private theorem old_output_row (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (z : GlobalSlots (SchurSourcePhysical.sectorDegree τ l (fun _=>0))) (b : Fin K)
    (hc : SchurSourcePhysical.factorCircle τ l z.1=.inr (.inr b)) : SchurSourcePhysical.factorRow τ l z.1=.inr ⟨b,0⟩ := by
  rcases z with ⟨f,v⟩
  cases f with
  | inr c => have he : c=b := Sum.inr.inj (Sum.inr.inj hc);subst c;rfl
  | inl f => rcases f with ⟨c,f⟩;rcases f with (⟨q,t⟩|u)|g <;> cases hc

private theorem old_circle_kernel_le (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (A : Setoid (Slot τ l)) (hR : Setoid.ker (slotRow τ l)  ≤  A)
    (hC : Setoid.ker (slotCircle τ l)  ≤  A) :
    Setoid.ker (fun z : GlobalSlots (SchurSourcePhysical.sectorDegree τ l (fun _=>0))=>SchurSourcePhysical.factorCircle τ l z.1)  ≤ 
      Setoid.comap (geometrySlotEquiv τ l).symm A := by
  intro z w h
  cases hc : SchurSourcePhysical.factorCircle τ l z.1 with
  | inl c =>
      apply hC
      have hz := (geometry_source_circle_iff τ l ((geometrySlotEquiv τ l).symm z) c).mpr
        (by simpa only [Equiv.apply_symm_apply] using hc)
      have hw := (geometry_source_circle_iff τ l ((geometrySlotEquiv τ l).symm w) c).mpr
        (by simpa only [Equiv.apply_symm_apply] using h.symm.trans hc)
      exact hz.trans hw.symm
  | inr c => cases c with
    | inl c =>
        apply hC
        have hz := (geometry_gram_circle_iff τ l ((geometrySlotEquiv τ l).symm z) c).mpr
          (by simpa only [Equiv.apply_symm_apply] using hc)
        have hw := (geometry_gram_circle_iff τ l ((geometrySlotEquiv τ l).symm w) c).mpr
          (by simpa only [Equiv.apply_symm_apply] using h.symm.trans hc)
        exact hz.trans hw.symm
    | inr b =>
        apply hR
        change slotRow τ l ((geometrySlotEquiv τ l).symm z)=slotRow τ l ((geometrySlotEquiv τ l).symm w)
        simpa only [slotRow,Equiv.apply_symm_apply] using
          (old_output_row τ l z b hc).trans (old_output_row τ l w b (h.symm.trans hc)).symm

private theorem slot_class_eq_anchor (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (A : Setoid (Slot τ l))
    (hR : Setoid.ker (slotRow τ l)  ≤  A) (hC : Setoid.ker (slotCircle τ l)  ≤  A) (z : Slot τ l) :
    Quotient.mk A z=Quotient.mk A (boundaryAnchor τ l z.1.1) := by
  let B := Setoid.comap (geometrySlotEquiv τ l).symm A
  have hR' : Setoid.ker (fun z : GlobalSlots (SchurSourcePhysical.sectorDegree τ l (fun _=>0))=>SchurSourcePhysical.factorRow τ l z.1)  ≤  B := by
    intro u v h
    change SchurSourcePhysical.factorRow τ l u.1=SchurSourcePhysical.factorRow τ l v.1 at h
    apply hR
    change slotRow τ l ((geometrySlotEquiv τ l).symm u)=slotRow τ l ((geometrySlotEquiv τ l).symm v)
    simpa only [slotRow,Equiv.apply_symm_apply] using h
  have he := SchurSourcePhysical.mixedOriginalSlot_class_eq_anchor τ l (fun _=>0) hshape B hR'
    (old_circle_kernel_le τ l A hR hC) (geometrySlotEquiv τ l z)
  have hcopy : SchurSourcePhysical.factorCopy τ l (geometrySlotEquiv τ l z).1=z.1.1 := by
    rcases z with ⟨⟨b,u|f⟩,v⟩ <;> rfl
  apply Quotient.sound
  have hh := Quotient.exact he
  change A.r ((geometrySlotEquiv τ l).symm (geometrySlotEquiv τ l z))
    ((geometrySlotEquiv τ l).symm (SchurSourcePhysical.copyBoundaryAnchor τ l (fun _=>0)
      (SchurSourcePhysical.factorCopy τ l (geometrySlotEquiv τ l z).1))) at hh
  simpa only [Equiv.symm_apply_apply,hcopy,boundaryAnchor] using hh

theorem wholeComponents_eq_one (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) (hK : 0 < K) :
    Nat.card (Quotient (wholeSetoid τ l hshape P))=1 := by
  let A := wholeSetoid τ l hshape P
  have hR : Setoid.ker (slotRow τ l)  ≤  A := le_sup_right
  have hC : Setoid.ker (slotCircle τ l)  ≤  A := by
    rw [←circleMatching_setoid τ l hshape]
    exact le_trans le_sup_right le_sup_left
  let f : Fin K → Quotient A := fun b=>Quotient.mk A (boundaryAnchor τ l b)
  have hf : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | h z => exact ⟨z.1.1,(slot_class_eq_anchor τ l hshape A hR hC z).symm⟩
  have hs (b : Fin K) : f (nextIndex b)=f b := by
    have h0 := slot_class_eq_anchor τ l hshape A hR hC (outputSlot τ l (nextIndex b) 0)
    have h1 := slot_class_eq_anchor τ l hshape A hR hC (outputSlot τ l b 1)
    have hc : slotCircle τ l (outputSlot τ l (nextIndex b) 0)=slotCircle τ l (outputSlot τ l b 1) := by
      simp only [outputSlot_circle,ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false]
    exact h0.symm.trans ((Quotient.sound (hC hc)).trans h1)
  have hu := CyclicPartitionJoin.card_le_inactive_add_one_of_successor_eq hK f hf Finset.univ
    (fun b _=>hs b)
  have hpos : 0 < Nat.card (Quotient A) := by
    let : Nonempty (Quotient A) := ⟨f ⟨0,hK⟩⟩
    exact Nat.card_pos
  simp only [Finset.sdiff_self,Finset.card_empty,zero_add] at hu
  change Nat.card (Quotient A)=1
  omega

theorem physical_slots_card (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Nat.card (Slot τ l)=4*physicalRowCount τ l := by
  rw [slot_card τ l hshape]
  simp only [physicalRowCount,SchurSourcePhysical.schurPhysicalRow_card
    ,Fintype.card_fin]

theorem physical_circles_card (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Nat.card (Circle τ l)=2*physicalRowCount τ l := by
  have hs := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Slot τ l))
    (Finset.univ : Finset (Circle τ l)) (slotCircle τ l)
  have hp (c : Circle τ l) : (Finset.univ.filter (fun z : Slot τ l=>slotCircle τ l z=c)).card=2 := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using slotCircle_fiber_card_two τ l hshape c
  simp only [Finset.mem_univ,Finset.filter_true] at hs
  simp_rw [hp] at hs
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  have hs' : Nat.card (Circle τ l)*2=Nat.card (Slot τ l) := by
    simpa only [Nat.card_eq_fintype_card,Nat.cast_id] using hs
  rw [physical_slots_card τ l hshape] at hs'
  omega

theorem row_join_classes_card (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) :
    Nat.card (Quotient (rowFiberJoin (rawMatching τ l P) (angularMatching τ l hshape) (slotRow τ l)))=
      Nat.card (Quotient (rowSetoid τ l P)) :=
  rowFiberQuotient_card _ _ _ (fun r=>⟨(rowSlotsEquiv τ l hshape r (0,0)).val,
    (rowSlotsEquiv τ l hshape r (0,0)).property⟩) (angularMatching_row τ l hshape)

theorem circle_pair_classes_card (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) :
    Nat.card (Quotient (pairSetoid (rawMatching τ l P) (circleMatching τ l hshape)))=
      Nat.card (Quotient (circleSetoid τ l P)) := by
  have hj : rowFiberJoin (rawMatching τ l P) (circleMatching τ l hshape) (slotCircle τ l)=
      pairSetoid (rawMatching τ l P) (circleMatching τ l hshape) := by
    unfold rowFiberJoin
    rw [←circleMatching_setoid τ l hshape]
    exact sup_eq_left.mpr le_sup_right
  rw [←hj]
  apply rowFiberQuotient_card
  · intro c
    obtain ⟨z,_,_,_⟩ := (Nat.card_eq_two_iff).mp (slotCircle_fiber_card_two τ l hshape c)
    exact ⟨z.val,z.property⟩
  · intro z
    exact (circleMate_spec τ l hshape z).1

/-- The true one-trace allowance is retained. No half-order gain is
asserted from a coarse set of faulty head ports. -/
theorem rawTraceDeficit_add_one_ge_pairSlack
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) (hK : 0 < K) :
    pairSlack τ l hshape P  ≤  rawTraceDeficit τ l P+1 := by
  have he := ThreeMatching.row_join_euler (rawMatching τ l P) (circleMatching τ l hshape)
    (angularMatching τ l hshape) (Setoid.ker (slotRow τ l))
  have hr := row_join_classes_card τ l hshape P
  change Nat.card (Quotient (pairSetoid (rawMatching τ l P) (angularMatching τ l hshape) ⊔
    Setoid.ker (slotRow τ l)))=Nat.card (Quotient (rowSetoid τ l P)) at hr
  have hg := wholeComponents_eq_one τ l hshape P hK
  change Nat.card (Quotient ((pairSetoid (rawMatching τ l P) (angularMatching τ l hshape) ⊔
    matchingSetoid (circleMatching τ l hshape)) ⊔ Setoid.ker (slotRow τ l)))=1 at hg
  rw [hr,circle_pair_classes_card τ l hshape P,physical_slots_card τ l hshape,hg] at he
  have hf := qt_faces_ge_rows_add_one τ l hshape hK
  have hn : physicalRowCount τ l+1+2*Nat.card (Quotient (rowSetoid τ l P))+
      Nat.card (Quotient (circleSetoid τ l P))  ≤  2*physicalRowCount τ l+
        Nat.card (Quotient (pairSetoid (rawMatching τ l P) (angularMatching τ l hshape)))+2 := by omega
  have hi := Int.ofNat_le.mpr hn
  push_cast at hi
  unfold pairSlack rawTraceDeficit
  omega

theorem pairExcess_eq_four_pairSlack (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) :
    matchingPairExcess (rawMatching τ l P) (angularMatching τ l hshape)=4*pairSlack τ l hshape P := by
  unfold matchingPairExcess pairSlack
  rw [physical_slots_card τ l hshape]
  push_cast
  ring

theorem numeric_pairSlack_nonneg (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) (X : SameRawLabels τ l P d m) :
    0  ≤  pairSlack τ l hshape P := by
  have h := four_mul_matching_join_classes_le_slots (rawMatching τ l P) (angularMatching τ l hshape)
    (X.no_common_mate hshape)
  rw [physical_slots_card τ l hshape] at h
  unfold pairSlack pairSetoid
  omega

/-- Both singleton corrections are actual physical classes. No inactive
output ghosts exist in this H1 trace chart, and no singleton is discarded. -/
theorem continuation_ledger (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) :
    2*rawTraceDeficit τ l P=
      2*(quotientContinuationCost (rowSetoid τ l P) : ℤ)+
        (quotientContinuationCost (circleSetoid τ l P) : ℤ)-
        2*((quotientSingletonClasses (rowSetoid τ l P)).card : ℤ)-
        ((quotientSingletonClasses (circleSetoid τ l P)).card : ℤ) := by
  have hr := quotientContinuationCost_identity (rowSetoid τ l P)
  have hc := quotientContinuationCost_identity (circleSetoid τ l P)
  rw [←Nat.card_eq_fintype_card] at hr hc
  rw [physical_circles_card τ l hshape] at hc
  have hr' := congrArg (fun n : ℕ=>(n : ℤ)) hr
  have hc' := congrArg (fun n : ℕ=>(n : ℤ)) hc
  push_cast at hr' hc'
  unfold rawTraceDeficit
  dsimp only [physicalRowCount] at *
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.FaultGeometry

end
