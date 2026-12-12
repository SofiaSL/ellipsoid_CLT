import graph.offdiag.schur.retained.lift
import graph.offdiag.schur.source.two_h2_circles
import graph.offdiag.schur.endpoint.pt_count
import graph.core.physical_circle
import graph.projection_obstruction

/-!
# Lift physical matchings

This module collects the following parts, each in its own section:

- `lift_arm_component_bridge`: Computed physical row/circle/P components equal the strict92 arm quotient. A paths connect through the ORIGINAL cyclic H1 outputs; each B/source path uses its genuine old scalar-H2 connectivity locall
- `lift_generated_labels`: The complete original numerical palette is equivalent to functions on its computed row and circle quotients, subject only to the original gates. Both source embeddings, both Gram paths and both middle
- `lift_physical_matchings`: The actual two-slot physical circles and the actual P/T exclusion. The cyclic output consists of its TWO original H1 colors. Only the two middle factors are H2 colors. No restriction of P to an arm is
-/

/-! ## `lift_arm_component_bridge` -/

section

/-! Computed physical row/circle/P components equal the strict92 arm
quotient. A paths connect through the ORIGINAL cyclic H1 outputs; each
B/source path uses its genuine old scalar-H2 connectivity locally.
The resulting number is G, never asserted to be1. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.Physical
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingEdges
variable {K : ℕ}

private noncomputable def endpointRowSection (r : Fin K → ℕ) (q : SchurEndpointPhysical.Row r) :
    SchurEndpointPhysical.Slot r := Classical.choose (SchurEndpointPhysical.slotRow_surjective r q)
private theorem endpointRowSection_row (r : Fin K → ℕ) (q : SchurEndpointPhysical.Row r) :
    SchurEndpointPhysical.slotRow r (endpointRowSection r q)=q :=
  Classical.choose_spec (SchurEndpointPhysical.slotRow_surjective r q)

private theorem endpoint_class_constant (r : Fin K → ℕ) (U : Setoid (SchurEndpointPhysical.Slot r))
    (hR : Setoid.ker (SchurEndpointPhysical.slotRow r) ≤ U)
    (hC : Setoid.ker (SchurEndpointPhysical.slotCircle r) ≤ U) (z : SchurEndpointPhysical.Slot r) :
    Quotient.mk U z=Quotient.mk U (SchurEndpointPhysical.endpointSlot r (SchurEndpointPhysical.slotCopy r z) 0 0) := by
  have step (b : Fin K) (e : Fin (r b)) :
      Quotient.mk U (endpointRowSection r ⟨b,e.succ⟩)=
        Quotient.mk U (endpointRowSection r ⟨b,e.castSucc⟩) := by
    calc
      _=Quotient.mk U (SchurEndpointPhysical.gramSlot r b e 0 1) := Quotient.sound (hR (by
        change SchurEndpointPhysical.slotRow r (endpointRowSection r ⟨b,e.succ⟩)=
          SchurEndpointPhysical.slotRow r (SchurEndpointPhysical.gramSlot r b e 0 1)
        rw [endpointRowSection_row,SchurEndpointPhysical.slotRow_gramSlot];rfl))
      _=Quotient.mk U (SchurEndpointPhysical.gramSlot r b e 0 0) := Quotient.sound (hC (by
        change SchurEndpointPhysical.slotCircle r (SchurEndpointPhysical.gramSlot r b e 0 1)=
          SchurEndpointPhysical.slotCircle r (SchurEndpointPhysical.gramSlot r b e 0 0)
        rw [SchurEndpointPhysical.slotCircle_gramSlot,SchurEndpointPhysical.slotCircle_gramSlot]))
      _=_ := Quotient.sound (hR (by
        change SchurEndpointPhysical.slotRow r (SchurEndpointPhysical.gramSlot r b e 0 0)=
          SchurEndpointPhysical.slotRow r (endpointRowSection r ⟨b,e.castSucc⟩)
        rw [endpointRowSection_row,SchurEndpointPhysical.slotRow_gramSlot];rfl))
  have rows (b : Fin K) (q : Fin (r b+1)) :
      Quotient.mk U (endpointRowSection r ⟨b,q⟩)=Quotient.mk U (endpointRowSection r ⟨b,0⟩) := by
    induction q using Fin.induction with
    | zero => rfl
    | succ q ih => exact (step b q).trans ih
  rcases hr : SchurEndpointPhysical.slotRow r z with ⟨b,q⟩
  have hb : SchurEndpointPhysical.slotCopy r z=b :=
    (SchurEndpointPhysical.slotRow_copy r z).symm.trans (congrArg Sigma.fst hr)
  rw [hb]
  calc
    _=Quotient.mk U (endpointRowSection r ⟨b,q⟩) := Quotient.sound (hR (by
      change SchurEndpointPhysical.slotRow r z=SchurEndpointPhysical.slotRow r (endpointRowSection r ⟨b,q⟩)
      rw [endpointRowSection_row,hr]))
    _=Quotient.mk U (endpointRowSection r ⟨b,0⟩) := rows b q
    _=_ := Quotient.sound (hR (by
      change SchurEndpointPhysical.slotRow r (endpointRowSection r ⟨b,0⟩)=
        SchurEndpointPhysical.slotRow r (SchurEndpointPhysical.endpointSlot r b 0 0)
      rw [endpointRowSection_row,SchurEndpointPhysical.slotRow_endpointSlot];rfl))

def rowArm (τ : Fin K → FramedShape) (r s : Fin K → ℕ) : Row τ r s → ComponentPalette.Arm K :=
  Sum.elim (fun _=>none) (fun q=>some (SchurSourcePhysical.rowCopy τ s q))
def circleArm (τ : Fin K → FramedShape) (r s : Fin K → ℕ) : Circle τ r s → ComponentPalette.Arm K :=
  Sum.elim (fun _=>none) (fun c=>some (SchurSourcePhysical.circleCopy τ s c))

theorem rowArm_slot (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (z : Slot τ r s) :
    rowArm τ r s (slotRow τ r s z)=ComponentPalette.factorArm τ r s z.1 := by
  obtain ⟨a|b,rfl⟩ := (splitSlotEquiv τ r s).symm.surjective z
  · rw [arm_split_inl]
    simp only [rowArm,slotRow,Equiv.apply_symm_apply,Sum.elim_inl]
  · rw [arm_split_inr]
    simp only [rowArm,slotRow,Equiv.apply_symm_apply,Sum.elim_inr,SchurSourcePhysical.rowCopy_factorRow]
theorem circleArm_slot (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (z : Slot τ r s) :
    circleArm τ r s (slotCircle τ r s z)=ComponentPalette.factorArm τ r s z.1 := by
  obtain ⟨a|b,rfl⟩ := (splitSlotEquiv τ r s).symm.surjective z
  · rw [arm_split_inl]
    simp only [circleArm,slotCircle,Equiv.apply_symm_apply,Sum.elim_inl]
  · rw [arm_split_inr]
    simp only [circleArm,slotCircle,Equiv.apply_symm_apply,Sum.elim_inr,SchurSourcePhysical.circleCopy_factorCircle]

noncomputable def rawMatching (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : ComponentPalette.RawPairing τ r s) : Wick.Pairing (id : Slot τ r s → _) :=
  ⟨P.val,P.property.1,fun z h=>P.property.2 z (congrArg Sigma.fst h)⟩
noncomputable def wholeSetoid (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : ComponentPalette.RawPairing τ r s) : Setoid (Slot τ r s) :=
  (matchingSetoid (rawMatching τ r s P) ⊔ Setoid.ker (slotRow τ r s)) ⊔ Setoid.ker (slotCircle τ r s)

noncomputable def armAnchor (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (hK : 0 < K) :
    ComponentPalette.Arm K → Slot τ r s
  | none => (splitSlotEquiv τ r s).symm (.inl (SchurEndpointPhysical.endpointSlot r ⟨0,hK⟩ 0 0))
  | some b => (splitSlotEquiv τ r s).symm (.inr (SchurSourcePhysical.copyBoundaryAnchor τ s (fun _=>0) b))

theorem armAnchor_arm (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (hK : 0 < K) (a : ComponentPalette.Arm K) :
    ComponentPalette.factorArm τ r s (armAnchor τ r s hK a).1=a := by
  cases a with
  | none => exact arm_split_inl τ r s _
  | some b => rw [armAnchor,arm_split_inr];rfl

private theorem physical_arms_connected
    (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (hK : 0 < K) (U : Setoid (Slot τ r s))
    (hR : Setoid.ker (slotRow τ r s) ≤ U) (hC : Setoid.ker (slotCircle τ r s) ≤ U)
    (z : Slot τ r s) :
    Quotient.mk U z=Quotient.mk U (armAnchor τ r s hK (ComponentPalette.factorArm τ r s z.1)) := by
  let jA := fun a : SchurEndpointPhysical.Slot r=>(splitSlotEquiv τ r s).symm (.inl a)
  let jB := fun b : BSlot τ s=>(splitSlotEquiv τ r s).symm (.inr b)
  let UA := Setoid.comap jA U
  let UB := Setoid.comap jB U
  have hAR : Setoid.ker (SchurEndpointPhysical.slotRow r) ≤ UA := by
    intro a b h
    change SchurEndpointPhysical.slotRow r a=SchurEndpointPhysical.slotRow r b at h
    apply hR
    change slotRow τ r s (jA a)=slotRow τ r s (jA b)
    simpa only [jA,slotRow,Equiv.apply_symm_apply,Sum.elim_inl] using congrArg Sum.inl h
  have hAC : Setoid.ker (SchurEndpointPhysical.slotCircle r) ≤ UA := by
    intro a b h
    change SchurEndpointPhysical.slotCircle r a=SchurEndpointPhysical.slotCircle r b at h
    obtain ⟨⟨c,u⟩,rfl⟩ := (SchurEndpointPhysical.circleSlotEquiv r).surjective a
    obtain ⟨⟨c',v⟩,rfl⟩ := (SchurEndpointPhysical.circleSlotEquiv r).surjective b
    rw [SchurEndpointPhysical.circleSlotEquiv_circle,SchurEndpointPhysical.circleSlotEquiv_circle] at h
    subst c'
    cases c with
    | inl c =>
        rcases c with ⟨b,e,w⟩
        apply hC
        change slotCircle τ r s (jA (SchurEndpointPhysical.circleSlotEquiv r (.inl ⟨b,e,w⟩,u)))=
          slotCircle τ r s (jA (SchurEndpointPhysical.circleSlotEquiv r (.inl ⟨b,e,w⟩,v)))
        simp only [jA,slotCircle,Equiv.apply_symm_apply,Sum.elim_inl,
          SchurEndpointPhysical.circleSlotEquiv,Equiv.coe_fn_mk,aCircle_gram]
    | inr c =>
        rcases c with ⟨b,t⟩
        fin_cases t
        · exact hAR rfl
        · apply hC
          change slotCircle τ r s (jA (SchurEndpointPhysical.circleSlotEquiv r (.inr (b,1),u)))=
            slotCircle τ r s (jA (SchurEndpointPhysical.circleSlotEquiv r (.inr (b,1),v)))
          simp only [jA,slotCircle,Equiv.apply_symm_apply,Sum.elim_inl,
            SchurEndpointPhysical.circleSlotEquiv,Equiv.coe_fn_mk,aCircle_middle]
  have hBR : Setoid.ker (fun b : BSlot τ s=>SchurSourcePhysical.factorRow τ s b.1) ≤ UB := by
    intro a b h
    change SchurSourcePhysical.factorRow τ s a.1=SchurSourcePhysical.factorRow τ s b.1 at h
    apply hR
    change slotRow τ r s (jB a)=slotRow τ r s (jB b)
    simpa only [jB,slotRow,Equiv.apply_symm_apply,Sum.elim_inr] using congrArg Sum.inr h
  have hBC : Setoid.ker (fun b : BSlot τ s=>SchurSourcePhysical.factorCircle τ s b.1) ≤ UB := by
    intro a b h
    change SchurSourcePhysical.factorCircle τ s a.1=SchurSourcePhysical.factorCircle τ s b.1 at h
    apply hC
    change slotCircle τ r s (jB a)=slotCircle τ r s (jB b)
    simpa only [jB,slotCircle,Equiv.apply_symm_apply,Sum.elim_inr] using congrArg Sum.inr h
  have ha (a : SchurEndpointPhysical.Slot r) :
      Quotient.mk U (jA a)=Quotient.mk U (jA (SchurEndpointPhysical.endpointSlot r (SchurEndpointPhysical.slotCopy r a) 0 0)) := by
    have he : UA.r a (SchurEndpointPhysical.endpointSlot r (SchurEndpointPhysical.slotCopy r a) 0 0) :=
      Quotient.exact (endpoint_class_constant r UA hAR hAC a)
    change U.r (jA a) (jA (SchurEndpointPhysical.endpointSlot r (SchurEndpointPhysical.slotCopy r a) 0 0)) at he
    exact Quotient.sound he
  let f := fun b : Fin K=>Quotient.mk U (jA (SchurEndpointPhysical.endpointSlot r b 0 0))
  have hnext (b : Fin K) : f (nextIndex b)=f b := by
    calc
      _=Quotient.mk U (jA (SchurEndpointPhysical.endpointSlot r b 0 1)) := Quotient.sound (hC (by
        change slotCircle τ r s (jA (SchurEndpointPhysical.endpointSlot r (nextIndex b) 0 0))=
          slotCircle τ r s (jA (SchurEndpointPhysical.endpointSlot r b 0 1))
        simp only [jA,slotCircle,Equiv.apply_symm_apply,Sum.elim_inl,aCircle_output,ite_true,
          show (1 : Fin 2) ≠ 0 by decide,ite_false]))
      _=_ := Quotient.sound (hR (by
        change slotRow τ r s (jA (SchurEndpointPhysical.endpointSlot r b 0 1))=
          slotRow τ r s (jA (SchurEndpointPhysical.endpointSlot r b 0 0))
        simp only [jA,slotRow,Equiv.apply_symm_apply,Sum.elim_inl,SchurEndpointPhysical.slotRow_endpointSlot]))
  have hf (b : Fin K) : f b=f ⟨0,hK⟩ := by
    cases K with
    | zero => omega
    | succ n =>
        induction b using Fin.induction with
        | zero => rfl
        | succ b ih =>
            have hn : nextIndex b.castSucc=b.succ := by
              apply Fin.ext
              change (b.val+1)%(n+1)=b.val+1
              exact Nat.mod_eq_of_lt (by omega)
            exact (congrArg f hn).symm.trans ((hnext b.castSucc).trans ih)
  obtain ⟨a|b,rfl⟩ := (splitSlotEquiv τ r s).symm.surjective z
  · rw [arm_split_inl]
    exact (ha a).trans (hf (SchurEndpointPhysical.slotCopy r a))
  · rw [arm_split_inr]
    have he : UB.r b (SchurSourcePhysical.copyBoundaryAnchor τ s (fun _=>0)
      (SchurSourcePhysical.factorCopy τ s b.1)) := Quotient.exact
        (SchurSourcePhysical.mixedOriginalSlot_class_eq_anchor τ s (fun _=>0) hshape UB hBR hBC b)
    change U.r (jB b) (jB (SchurSourcePhysical.copyBoundaryAnchor τ s (fun _=>0)
      (SchurSourcePhysical.factorCopy τ s b.1))) at he
    exact Quotient.sound he

theorem wholeSetoid_le_armClass (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : ComponentPalette.RawPairing τ r s) :
    wholeSetoid τ r s P ≤ Setoid.ker (fun z : Slot τ r s=>
      ComponentPalette.armClass τ r s P (ComponentPalette.factorArm τ r s z.1)) := by
  apply sup_le
  · apply sup_le
    · rintro z w (h|h)
      · exact congrArg (fun z : Slot τ r s=>
          ComponentPalette.armClass τ r s P (ComponentPalette.factorArm τ r s z.1)) h
      · rw [h]
        exact ComponentPalette.armClass_mate τ r s P w
    · intro z w h
      exact congrArg (ComponentPalette.armClass τ r s P)
        ((rowArm_slot τ r s z).symm.trans ((congrArg (rowArm τ r s) h).trans (rowArm_slot τ r s w)))
  · intro z w h
    exact congrArg (ComponentPalette.armClass τ r s P)
      ((circleArm_slot τ r s z).symm.trans ((congrArg (circleArm τ r s) h).trans (circleArm_slot τ r s w)))

theorem slot_class_eq_armAnchor (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hK : 0 < K)
    (P : ComponentPalette.RawPairing τ r s) (z : Slot τ r s) :
    Quotient.mk (wholeSetoid τ r s P) z=
      Quotient.mk (wholeSetoid τ r s P) (armAnchor τ r s hK (ComponentPalette.factorArm τ r s z.1)) :=
  physical_arms_connected τ r s hshape hK _ (le_trans le_sup_right le_sup_left) le_sup_right z

noncomputable def wholeComponentEquiv (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hK : 0 < K) (P : ComponentPalette.RawPairing τ r s) :
    Quotient (wholeSetoid τ r s P) ≃ ComponentPalette.Component τ r s P where
  toFun := Quotient.lift (fun z=>ComponentPalette.armClass τ r s P (ComponentPalette.factorArm τ r s z.1))
    (fun _ _ h=>wholeSetoid_le_armClass τ r s P h)
  invFun := Quotient.lift (fun a=>Quotient.mk _ (armAnchor τ r s hK a)) (by
    change ComponentPalette.armSetoid τ r s P ≤ Setoid.ker
      (fun a=>Quotient.mk (wholeSetoid τ r s P) (armAnchor τ r s hK a))
    apply Setoid.eqvGen_le
    rintro a b ⟨z,rfl,rfl⟩
    change Quotient.mk (wholeSetoid τ r s P) (armAnchor τ r s hK (ComponentPalette.factorArm τ r s (P.val z).1))=
      Quotient.mk (wholeSetoid τ r s P) (armAnchor τ r s hK (ComponentPalette.factorArm τ r s z.1))
    have hm : (wholeSetoid τ r s P).r (P.val z) z :=
      (show matchingSetoid (rawMatching τ r s P) ≤ wholeSetoid τ r s P from
        le_trans le_sup_left le_sup_left) (Or.inr rfl)
    exact (slot_class_eq_armAnchor τ r s hshape hK P (P.val z)).symm.trans
      ((Quotient.sound hm).trans (slot_class_eq_armAnchor τ r s hshape hK P z)))
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h z => exact (slot_class_eq_armAnchor τ r s hshape hK P z).symm
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h a => exact congrArg (ComponentPalette.armClass τ r s P) (armAnchor_arm τ r s hK a)

theorem wholeComponents_card_eq_armComponents (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hK : 0 < K) (P : ComponentPalette.RawPairing τ r s) :
    Nat.card (Quotient (wholeSetoid τ r s P))=Nat.card (ComponentPalette.Component τ r s P) :=
  Nat.card_congr (wholeComponentEquiv τ r s hshape hK P)

end EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.Physical

end

/-! ## `lift_generated_labels` -/

section

/-! The complete original numerical palette is equivalent to functions on
its computed row and circle quotients, subject only to the original gates.
Both source embeddings, both Gram paths and both middle coordinates survive. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.Physical
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber FiniteIncidence
variable {K d m : ℕ}

noncomputable local instance retainedQuotientFintype {A : Type*} [Finite A] (t : Setoid A) :
    Fintype (Quotient t) := Fintype.ofFinite _

structure GeneratedLabels (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : ComponentPalette.RawPairing τ r s) (d m : ℕ) where
  row : Quotient (rowSetoid τ r s P) → Fin m
  circle : Quotient (circleSetoid τ r s P) → Fin d
  sourceRow_injective : ∀b,Function.Injective
    (fun q : Fin (τ b).squares=>row (Quotient.mk _ (.inr (.inl ⟨b,q⟩))))
  sourceCircle_injective : ∀b,Function.Injective
    (fun c : Fin ((τ b).interior+2)=>circle (Quotient.mk _ (.inr (.inl ⟨b,c⟩))))
  leftGram_distinct : ∀b e,circle (Quotient.mk _ (.inl (.inl ⟨b,e,(0 : Fin 2)⟩)))  ≠ 
    circle (Quotient.mk _ (.inl (.inl ⟨b,e,(1 : Fin 2)⟩)))
  rightGram_distinct : ∀b e,circle (Quotient.mk _ (.inr (.inr (.inl ⟨b,e,(0 : Fin 2)⟩))))  ≠ 
    circle (Quotient.mk _ (.inr (.inr (.inl ⟨b,e,(1 : Fin 2)⟩))))
  output_distinct : ∀b,circle (Quotient.mk _ (.inl (.inr (.inr b))))  ≠ 
    circle (Quotient.mk _ (.inl (.inr (.inr (OriginalEstimatesProof.nextIndex b)))))

section Labels
variable {τ : Fin K → FramedShape} {r s : Fin K → ℕ}
variable {P : ComponentPalette.RawPairing τ r s}

@[ext] theorem GeneratedLabels.ext {X Y : GeneratedLabels τ r s P d m}
    (hr : X.row=Y.row) (hc : X.circle=Y.circle) : X=Y := by
  cases X;cases Y;cases hr;cases hc;rfl

noncomputable instance generatedLabelsFintype : Fintype (GeneratedLabels τ r s P d m) :=
  Fintype.ofInjective (fun X=>(X.row,X.circle))
    (fun _ _ h=>GeneratedLabels.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

theorem rowSetoid_mate (z : Slot τ r s) :
    (rowSetoid τ r s P).r (slotRow τ r s (P.val z)) (slotRow τ r s z) :=
  Relation.EqvGen.rel _ _ (EdgeStep.edge z)
theorem circleSetoid_mate (z : Slot τ r s) :
    (circleSetoid τ r s P).r (slotCircle τ r s (P.val z)) (slotCircle τ r s z) :=
  Relation.EqvGen.rel _ _ (EdgeStep.edge z)

theorem numeric_rowSetoid_le (X : ComponentPalette.SameRawLabels τ r s P d m) :
    rowSetoid τ r s P  ≤  Setoid.ker (rowLabel τ r s X.data) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | edge z =>
      exact (congrArg Prod.fst (labels_factor τ r s X.data X.query (P.val z))).trans
        ((congrArg Prod.fst (X.preserving z)).trans
          (congrArg Prod.fst (labels_factor τ r s X.data X.query z)).symm)

theorem numeric_circleSetoid_le (X : ComponentPalette.SameRawLabels τ r s P d m) :
    circleSetoid τ r s P  ≤  Setoid.ker (circleLabel τ r s X.data X.query) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | edge z =>
      exact (congrArg Prod.snd (labels_factor τ r s X.data X.query (P.val z))).trans
        ((congrArg Prod.snd (X.preserving z)).trans
          (congrArg Prod.snd (labels_factor τ r s X.data X.query z)).symm)

noncomputable def numericToGenerated (X : ComponentPalette.SameRawLabels τ r s P d m) :
    GeneratedLabels τ r s P d m where
  row := Quotient.lift (rowLabel τ r s X.data) (fun _ _ h=>numeric_rowSetoid_le X h)
  circle := Quotient.lift (circleLabel τ r s X.data X.query) (fun _ _ h=>numeric_circleSetoid_le X h)
  sourceRow_injective := fun b=>(X.data b).2.2.2.2.2.2.1.injective
  sourceCircle_injective := fun b=>(X.data b).2.2.2.2.2.2.2.injective
  leftGram_distinct := fun b=>(X.valid b).2.1
  rightGram_distinct := fun b=>(X.valid b).2.2
  output_distinct := fun b=>(X.valid b).1

noncomputable def GeneratedLabels.data (X : GeneratedLabels τ r s P d m) :
    ComponentPalette.Data τ r s d m := fun b=>
  ((fun q=>X.row (Quotient.mk _ (.inl ⟨b,q⟩))),
   (fun q=>X.row (Quotient.mk _ (.inr (.inr ⟨b,q⟩)))),
   (fun e=>(X.circle (Quotient.mk _ (.inl (.inl ⟨b,e,(0 : Fin 2)⟩))),
     X.circle (Quotient.mk _ (.inl (.inl ⟨b,e,(1 : Fin 2)⟩))))),
   X.circle (Quotient.mk _ (.inl (.inr (.inl b)))),
   X.circle (Quotient.mk _ (.inr (.inr (.inr b)))),
   (fun e=>(X.circle (Quotient.mk _ (.inr (.inr (.inl ⟨b,e,(0 : Fin 2)⟩)))),
     X.circle (Quotient.mk _ (.inr (.inr (.inl ⟨b,e,(1 : Fin 2)⟩)))))),
   (⟨fun q=>X.row (Quotient.mk _ (.inr (.inl ⟨b,q⟩))),X.sourceRow_injective b⟩),
   (⟨fun c=>X.circle (Quotient.mk _ (.inr (.inl ⟨b,c⟩))),X.sourceCircle_injective b⟩))
noncomputable def GeneratedLabels.query (X : GeneratedLabels τ r s P d m) : Fin K → Fin d :=
  fun b=>X.circle (Quotient.mk _ (.inl (.inr (.inr b))))

theorem GeneratedLabels.rowLabel (X : GeneratedLabels τ r s P d m) (q : Row τ r s) :
    rowLabel τ r s X.data q=X.row (Quotient.mk _ q) := by
  rcases q with q|(q|q) <;> rfl

theorem GeneratedLabels.circleLabel (X : GeneratedLabels τ r s P d m) (c : Circle τ r s) :
    circleLabel τ r s X.data X.query c=X.circle (Quotient.mk _ c) := by
  rcases c with (⟨b,e,u⟩|(b|b))|(c|(⟨b,e,u⟩|b))
  all_goals first | (fin_cases u <;> rfl) | rfl

noncomputable def GeneratedLabels.toNumeric (X : GeneratedLabels τ r s P d m) :
    ComponentPalette.SameRawLabels τ r s P d m where
  data := X.data
  query := X.query
  valid := fun b=>⟨X.output_distinct b,X.leftGram_distinct b,X.rightGram_distinct b⟩
  preserving := by
    intro z
    rw [←labels_factor τ r s X.data X.query (P.val z),←labels_factor τ r s X.data X.query z]
    rw [X.rowLabel,X.rowLabel,X.circleLabel,X.circleLabel]
    exact Prod.ext (congrArg X.row (Quotient.sound (rowSetoid_mate z)))
      (congrArg X.circle (Quotient.sound (circleSetoid_mate z)))

/-- This is a full equivalence of the actual palette, including every
allowed coincidence of numerical labels and every original source gate. -/
noncomputable def generatedLabelsEquiv :
    GeneratedLabels τ r s P d m ≃ ComponentPalette.SameRawLabels τ r s P d m where
  toFun := GeneratedLabels.toNumeric
  invFun := numericToGenerated
  left_inv X := by
    apply GeneratedLabels.ext
    · funext q
      induction q using Quotient.inductionOn with
      | h q => exact X.rowLabel q
    · funext c
      induction c using Quotient.inductionOn with
      | h c => exact X.circleLabel c
  right_inv X := by
    apply ComponentPalette.SameRawLabels.ext
    · funext b
      apply Prod.ext
      · funext q;rfl
      · apply Prod.ext
        · funext q;rfl
        · apply Prod.ext
          · funext e;apply Prod.ext <;> rfl
          · apply Prod.ext
            · rfl
            · apply Prod.ext
              · rfl
              · apply Prod.ext
                · funext e;apply Prod.ext <;> rfl
                · apply Prod.ext
                  · apply Function.Embedding.ext;intro q;rfl
                  · apply Function.Embedding.ext;intro c;rfl
    · rfl

theorem generatedLabels_card_le :
    Nat.card (GeneratedLabels τ r s P d m)  ≤ 
      m^Nat.card (Quotient (rowSetoid τ r s P))*d^Nat.card (Quotient (circleSetoid τ r s P)) := by
  have h := Nat.card_le_card_of_injective (f:=fun X : GeneratedLabels τ r s P d m=>(X.row,X.circle))
    (fun _ _ h=>GeneratedLabels.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin] using h

theorem sameRawLabels_card_le :
    Nat.card (ComponentPalette.SameRawLabels τ r s P d m)  ≤ 
      m^Nat.card (Quotient (rowSetoid τ r s P))*d^Nat.card (Quotient (circleSetoid τ r s P)) := by
  rw [←Nat.card_congr (generatedLabelsEquiv (τ:=τ) (r:=r) (s:=s) (P:=P) (d:=d) (m:=m))]
  exact generatedLabels_card_le

end Labels
end EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.Physical

end

/-! ## `lift_physical_matchings` -/

section

/-! The actual two-slot physical circles and the actual P/T exclusion.
The cyclic output consists of its TWO original H1 colors. Only the two
middle factors are H2 colors. No restriction of P to an arm is made. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.Physical
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingEdges
variable {K d m : ℕ}

private noncomputable def aCircleSlots (r : Fin K → ℕ) : ACircle r × Fin 2 → SchurEndpointPhysical.Slot r
  | (.inl ⟨b,e,u⟩,t) => SchurEndpointPhysical.gramSlot r b e u t
  | (.inr (.inl b),v) => SchurEndpointPhysical.endpointSlot r b 1 v
  | (.inr (.inr b),v) => Fin.cases (SchurEndpointPhysical.endpointSlot r b 0 0)
      (fun _ : Fin 1=>SchurEndpointPhysical.endpointSlot r ((CorePhysical.successorEquiv K).symm b) 0 1) v

private noncomputable def aCircleRead (r : Fin K → ℕ) : SchurEndpointPhysical.Slot r → ACircle r × Fin 2
  | ⟨.inl ⟨b,e,u⟩,_⟩ => (.inl ⟨b,e,((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm u).2⟩,((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm u).1)
  | ⟨.inr (b,t),v⟩ => Fin.cases
      (Fin.cases ((Sum.inr (Sum.inr b) : ACircle r),(0 : Fin 2))
        (fun _ : Fin 1=>(Sum.inr (Sum.inr (nextIndex b)),(1 : Fin 2))) v)
      (fun _ : Fin 1=>(Sum.inr (Sum.inl b),v)) t

private noncomputable def aCircleSlotEquiv (r : Fin K → ℕ) :
    ACircle r × Fin 2 ≃ SchurEndpointPhysical.Slot r where
  toFun:=aCircleSlots r
  invFun:=aCircleRead r
  left_inv z:=by
    rcases z with ⟨c,v⟩
    rcases c with ⟨b,e,u⟩|(b|b)
    · fin_cases u <;> fin_cases v <;> rfl
    · fin_cases v <;> rfl
    · fin_cases v
      · rfl
      · change ((Sum.inr (Sum.inr (nextIndex ((CorePhysical.successorEquiv K).symm b))) : ACircle r),
          (1 : Fin 2))=(Sum.inr (Sum.inr b),1)
        rw [show nextIndex ((CorePhysical.successorEquiv K).symm b)=b from
          (CorePhysical.successorEquiv K).apply_symm_apply b]
  right_inv z:=by
    rcases z with ⟨⟨b,e,u⟩|⟨b,t⟩,v⟩
    · change Fin 1 at v
      have hv : v=0:=Subsingleton.elim _ _
      subst v
      fin_cases u <;> rfl
    · change Fin 2 at v
      fin_cases t <;> fin_cases v
      · rfl
      · change SchurEndpointPhysical.endpointSlot r
          ((CorePhysical.successorEquiv K).symm (nextIndex b)) 0 1=
            SchurEndpointPhysical.endpointSlot r b 0 1
        rw [show (CorePhysical.successorEquiv K).symm (nextIndex b)=b from
          (CorePhysical.successorEquiv K).symm_apply_apply b]
      · rfl
      · rfl

private theorem aCircleSlotEquiv_circle (r : Fin K → ℕ) (c : ACircle r) (v : Fin 2) :
    aCircle r (aCircleSlotEquiv r (c,v))=c := by
  rcases c with ⟨b,e,u⟩|(b|b)
  · exact aCircle_gram r b e u v
  · exact aCircle_middle r b v
  · fin_cases v
    · exact aCircle_output r b 0
    · change aCircle r (SchurEndpointPhysical.endpointSlot r
        ((CorePhysical.successorEquiv K).symm b) 0 1)=.inr (.inr b)
      rw [aCircle_output]
      simpa only [show (1 : Fin 2) ≠ 0 by decide,ite_false,CorePhysical.successorEquiv_apply] using
        congrArg (fun a : Fin K => (Sum.inr (Sum.inr a) : ACircle r))
          ((CorePhysical.successorEquiv K).apply_symm_apply b)

private noncomputable def aCircleFiberEquiv (r : Fin K → ℕ) (c : ACircle r) :
    Fin 2 ≃ {z : SchurEndpointPhysical.Slot r // aCircle r z=c} where
  toFun v:=⟨aCircleSlotEquiv r (c,v),aCircleSlotEquiv_circle r c v⟩
  invFun z:=((aCircleSlotEquiv r).symm z.val).2
  left_inv v:=congrArg Prod.snd ((aCircleSlotEquiv r).symm_apply_apply (c,v))
  right_inv z:=by
    apply Subtype.ext
    have hc : ((aCircleSlotEquiv r).symm z.val).1=c := by
      have h:=aCircleSlotEquiv_circle r ((aCircleSlotEquiv r).symm z.val).1
        ((aCircleSlotEquiv r).symm z.val).2
      rw [Prod.mk.eta,Equiv.apply_symm_apply] at h
      exact h.symm.trans z.property
    change aCircleSlotEquiv r (c,((aCircleSlotEquiv r).symm z.val).2)=z.val
    have hp : (c,((aCircleSlotEquiv r).symm z.val).2)=(aCircleSlotEquiv r).symm z.val :=
      Prod.ext hc.symm rfl
    exact (congrArg (aCircleSlotEquiv r) hp).trans ((aCircleSlotEquiv r).apply_symm_apply z.val)

theorem slotCircle_fiber_card_two (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (c : Circle τ r s) :
    Nat.card {z : Slot τ r s // slotCircle τ r s z=c}=2 := by
  let f : SchurEndpointPhysical.Slot r ⊕ BSlot τ s → Circle τ r s :=
    Sum.elim (fun a=>.inl (aCircle r a)) (fun b=>.inr (SchurSourcePhysical.factorCircle τ s b.1))
  let E : {z : Slot τ r s // slotCircle τ r s z=c} ≃
      {a : SchurEndpointPhysical.Slot r // f (.inl a)=c} ⊕
        {b : BSlot τ s // f (.inr b)=c} :=
    (Equiv.subtypeEquiv (p:=fun z=>slotCircle τ r s z=c) (q:=fun z=>f z=c)
      (splitSlotEquiv τ r s) (fun _=>Iff.rfl)).trans
        (Equiv.subtypeSum (p:=fun z=>f z=c))
  rw [Nat.card_congr E,Nat.card_sum]
  cases c with
  | inl c =>
      have ha : Nat.card {a : SchurEndpointPhysical.Slot r // aCircle r a=c}=2 :=
        (Nat.card_congr (aCircleFiberEquiv r c)).symm.trans (Nat.card_fin 2)
      simpa only [f,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr_ne_inl,
        Nat.card_of_isEmpty,add_zero] using ha
  | inr c =>
      simpa only [f,Sum.elim_inl,Sum.elim_inr,Sum.inr.injEq,Sum.inl_ne_inr,
        Nat.card_of_isEmpty,zero_add] using SchurSourcePhysical.physicalCircleFiber_card_two τ s hshape c

theorem slotCircle_surjective (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Function.Surjective (slotCircle τ r s) := by
  intro c
  obtain ⟨z⟩ := (Nat.card_pos_iff.mp (by rw [slotCircle_fiber_card_two τ r s hshape c];omega)).1
  exact ⟨z.val,z.property⟩

noncomputable def circleMate (τ : Fin K → FramedShape) (r s : Fin K → ℕ) : Slot τ r s → Slot τ r s :=
  VerticalRootPairGramWick.normalFiberPartner (slotCircle τ r s)

theorem circleMate_spec (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : Slot τ r s) :
    slotCircle τ r s (circleMate τ r s z)=slotCircle τ r s z ∧ circleMate τ r s z ≠ z ∧
      ∀w,slotCircle τ r s w=slotCircle τ r s z → w=z ∨ w=circleMate τ r s z :=
  VerticalRootPairGramWick.normalFiberPartner_spec _ z (slotCircle_fiber_card_two τ r s hshape _)

noncomputable def circleMatching (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Wick.Pairing (id : Slot τ r s → _) :=
  let hi:=VerticalRootPairGramWick.normalFiberPartner_involutive (slotCircle τ r s)
  ⟨hi.toPerm _,hi,fun z=> (circleMate_spec τ r s hshape z).2.1⟩

theorem circleMatching_setoid (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    matchingSetoid (circleMatching τ r s hshape)=Setoid.ker (slotCircle τ r s) := by
  apply Setoid.ext
  intro x y
  have h:=circleMate_spec τ r s hshape y
  constructor
  · rintro (rfl|he)
    · rfl
    · exact (congrArg (slotCircle τ r s) he).trans h.1
  · exact h.2.2 x

set_option quotPrecheck false
section Numeric
variable (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
  (hshape : ∀b,ProperHorizontalShape (τ b)) (P : ComponentPalette.RawPairing τ r s)
  (X : ComponentPalette.SameRawLabels τ r s P d m)
include X
local notation "jA" => fun a : SchurEndpointPhysical.Slot r => (splitSlotEquiv τ r s).symm (.inl a)
local notation "jB" => fun b : BSlot τ s => (splitSlotEquiv τ r s).symm (.inr b)
local notation "S" => fun b => (X.data b).2.2.2.2.2.2.1
local notation "C" => fun b => (X.data b).2.2.2.2.2.2.2
local notation "B" => fun b => (X.data b).2.1
local notation "D" => fun b => (X.data b).2.2.2.2.2.1
local notation "c'" => fun b => (X.data b).2.2.2.2.1

private theorem numeric_circle_mate (z : Slot τ r s) :
    circleLabel τ r s X.data X.query (slotCircle τ r s (P.val z))=
      circleLabel τ r s X.data X.query (slotCircle τ r s z) :=
  (congrArg Prod.snd (labels_factor τ r s X.data X.query (P.val z))).trans
    ((congrArg Prod.snd (X.preserving z)).trans
      (congrArg Prod.snd (labels_factor τ r s X.data X.query z)).symm)

private theorem numeric_source_mate_row_ne (b : Fin K) (q : Fin (τ b).squares)
    (u : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
    slotRow τ r s (P.val (jB (SchurSourcePhysical.sourceRawSlot τ s (fun _=>0) b q u))) ≠ .inr (.inl ⟨b,q⟩) := by
  let z : Slot τ r s:=⟨⟨b,.inr (.inr (.inr (.inl (.inl (q,u.1)))))⟩,u.2⟩
  change slotRow τ r s (P.val z) ≠ .inr (.inl ⟨b,q⟩)
  intro hr
  have hc:=numeric_circle_mate τ r s P X z
  have hcolor:=P.property.2 z
  rcases hm : P.val z with ⟨⟨b',f⟩,v⟩
  rw [hm] at hr hc hcolor
  rcases f with w|g|w|((⟨q',c⟩|w)|g)
  · cases hr
  · cases hr
  · fin_cases w <;> cases hr
  · change (Sum.inr (Sum.inl (⟨b',q'⟩ : VerticalRootPairGramWick.SourceRows τ)) : Row τ r s)=.inr (.inl ⟨b,q⟩) at hr
    have hh:=Sum.inl.inj (Sum.inr.inj hr)
    have hb : b'=b:=congrArg Sigma.fst hh
    subst b'
    have hq : q'=q:=eq_of_heq (Sigma.mk.inj hh).2
    subst q'
    change C b c=C b u.1 at hc
    have hcc : c=u.1 := (C b).injective hc
    subst c
    exact hcolor rfl
  · cases hr
  · cases hr

private theorem b_coordinate (z : BSlot τ s) :
    ComponentPalette.coordinate τ r s X.data X.query (jB z).1=
      VerticalDiagonalMixedRootWick.coordinate
        (schurSourceProductCoordinate τ s S C B D) (fun b=>B b 0) (fun b=>(0,c' b)) z.1 := by
  rcases z with ⟨⟨b,f⟩|b,v⟩
  · rcases hy : X.data b with ⟨aa,bb,dd,cc,cc',ee,ss,cs⟩
    rcases f with (⟨q,c⟩|u)|g
    all_goals first | rfl | simpa only [hy]
  · rcases hy : X.data b with ⟨aa,bb,dd,cc,cc',ee,ss,cs⟩
    first | rfl | simpa only [hy]

private theorem b_gram_distinct : ∀b e,(D b e).1 ≠ (D b e).2 := by
  intro b
  exact (X.valid b).2.2

/-- P is the ORIGINAL colored matching and X the actual full palette.
The middle-H2 cases are excluded by original color, not by freshness. -/
theorem no_common_mate (z : Slot τ r s) :
    (rawMatching τ r s P).val z ≠ (angularMatching τ r s hshape).val z := by
  obtain ⟨a|b,rfl⟩ := (splitSlotEquiv τ r s).symm.surjective z
  · obtain ⟨⟨e,v⟩,rfl⟩ := (SchurEndpointPhysical.angleSlotEquiv r).surjective a
    cases e with
    | inl e =>
        rcases e with ⟨b,e,t⟩
        change P.val (jA (SchurEndpointPhysical.gramSlot r b e v t)) ≠
          (angularMatching τ r s hshape).val (jA (SchurEndpointPhysical.gramSlot r b e v t))
        rw [angularMatching_inl,SchurEndpointPhysical.angularMatching_gramSlot]
        intro he
        have hc:=numeric_circle_mate τ r s P X (jA (SchurEndpointPhysical.gramSlot r b e v t))
        rw [he] at hc
        simp only [slotCircle,Equiv.apply_symm_apply,Sum.elim_inl,aCircle_gram,circleLabel] at hc
        fin_cases v
        · exact (X.valid b).2.1 e hc.symm
        · exact (X.valid b).2.1 e hc
    | inr e =>
        rcases e with ⟨b,t⟩
        change P.val (jA (SchurEndpointPhysical.endpointSlot r b t v)) ≠
          (angularMatching τ r s hshape).val (jA (SchurEndpointPhysical.endpointSlot r b t v))
        rw [angularMatching_inl,SchurEndpointPhysical.angularMatching_endpointSlot]
        intro he
        fin_cases t
        · change P.val (jA (SchurEndpointPhysical.endpointSlot r b 0 v))=
            jA (SchurEndpointPhysical.endpointSlot r b 0 v.rev) at he
          have hc:=numeric_circle_mate τ r s P X (jA (SchurEndpointPhysical.endpointSlot r b 0 v))
          rw [he] at hc
          simp only [slotCircle,Equiv.apply_symm_apply,Sum.elim_inl,aCircle_output,circleLabel] at hc
          fin_cases v
          · exact (X.valid b).1 hc.symm
          · exact (X.valid b).1 hc
        · change P.val (jA (SchurEndpointPhysical.endpointSlot r b 1 v))=
            jA (SchurEndpointPhysical.endpointSlot r b 1 v.rev) at he
          apply P.property.2 (jA (SchurEndpointPhysical.endpointSlot r b 1 v))
          exact (congrArg (fun z : Slot τ r s=>z.1) he).trans rfl
  · intro he
    change P.val (jB b)=(angularMatching τ r s hshape).val (jB b) at he
    cases hr : SchurSourcePhysical.factorRow τ s b.1 with
    | inl q =>
        rcases q with ⟨c,q⟩
        obtain ⟨u,hu⟩:=SchurSourcePhysical.sourceRawSlot_covers τ s (fun _=>0) c q ⟨b,hr⟩
        have hn:=numeric_source_mate_row_ne τ r s P X c q u
        rw [hu,he,angularMatching_row] at hn
        apply hn
        simpa only [slotRow,Equiv.apply_symm_apply,Sum.elim_inr] using congrArg Sum.inr hr
    | inr q =>
        rcases q with ⟨c,q⟩
        obtain ⟨⟨e,v⟩,hu⟩:=SchurSourcePhysical.rowEndpointSlot_covers τ s hshape b
        rw [hr] at hu
        rw [←hu,angularMatching_inr,SchurSourcePhysical.sourceAngularMatching_walk_rev] at he
        have hc:=congrArg Prod.snd (X.preserving (jB (SchurSourcePhysical.rowEndpointSlot τ s hshape (.inr ⟨c,q⟩) e v)))
        rw [he,b_coordinate,b_coordinate] at hc
        induction q using Fin.cases with
        | zero =>
            fin_cases e
            · change P.val (jB (SchurSourcePhysical.outputRowEndpointSlot τ s c 0 v))=
                jB (SchurSourcePhysical.outputRowEndpointSlot τ s c 0 v.rev) at he
              apply P.property.2 (jB (SchurSourcePhysical.outputRowEndpointSlot τ s c 0 v))
              exact (congrArg (fun z : Slot τ r s=>z.1) he).trans rfl
            · have hv : v.rev=v := SchurSourcePhysical.outputNeighborFactor_coordinate_injective τ s
                S C B D (fun b=>(0,c' b)) (b_gram_distinct τ r s P X) c hc
              fin_cases v <;> contradiction
        | succ q =>
            have hv : v.rev=v := SchurSourcePhysical.freeRowEndpointFactor_coordinate_injective τ s
              S C B D c' (b_gram_distinct τ r s P X) c q e hc
            fin_cases v <;> contradiction
end Numeric

noncomputable def ptClassCount (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : ComponentPalette.RawPairing τ r s) : ℕ :=
  Nat.card (Quotient (MatchingFiber.pairSetoid (rawMatching τ r s P) (angularMatching τ r s hshape)))

noncomputable def angularPairSlack (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : ComponentPalette.RawPairing τ r s) : ℕ :=
  physicalRowCount τ r s-ptClassCount τ r s hshape P

theorem ptClassCount_le_rows (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : ComponentPalette.RawPairing τ r s)
    (X : ComponentPalette.SameRawLabels τ r s P d m) :
    ptClassCount τ r s hshape P ≤ physicalRowCount τ r s := by
  have h:=four_mul_matching_join_classes_le_slots (rawMatching τ r s P) (angularMatching τ r s hshape)
    (no_common_mate τ r s hshape P X)
  rw [slot_card τ r s hshape] at h
  change 4*ptClassCount τ r s hshape P ≤ 4*physicalRowCount τ r s at h
  omega

theorem angularPairSlack_add_ptClassCount (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : ComponentPalette.RawPairing τ r s)
    (X : ComponentPalette.SameRawLabels τ r s P d m) :
    angularPairSlack τ r s hshape P+ptClassCount τ r s hshape P=physicalRowCount τ r s :=
  Nat.sub_add_cancel (ptClassCount_le_rows τ r s hshape P X)

end EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.Physical

end
