import graph.offdiag.schur.collision.terminal
import graph.offdiag.schur.source.boundary_angular_pair
import graph.offdiag.schur.source.two_h2_circles
import graph.offdiag.schur.endpoint.pt_count
import graph.matching.fiber_uncut_row_label
import graph.core.physical_circle
import graph.projection_obstruction

/-!
# Trace

This module collects the following parts, each in its own section:

- `trace_physical_chart`
- `trace_generated_labels`
-/

/-! ## `trace_physical_chart` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber OriginalEstimatesProof
variable {K d m : ℕ}

abbrev Factor (τ : Fin K → FramedShape) (l : Fin K → ℕ) :=
  Σb, Terminal.Factor (τ b) (l b)
def degree (τ : Fin K → FramedShape) (l : Fin K → ℕ) : Factor τ l → ℕ :=
  fun f => Terminal.degree (τ f.1) (l f.1) f.2
abbrev Slot (τ : Fin K → FramedShape) (l : Fin K → ℕ) := GlobalSlots (degree τ l)
abbrev Row (τ : Fin K → FramedShape) (l : Fin K → ℕ) := SchurSourcePhysical.Row τ l
abbrev Circle (τ : Fin K → FramedShape) (l : Fin K → ℕ) := SchurSourcePhysical.Circle τ l
abbrev RawPairing (τ : Fin K → FramedShape) (l : Fin K → ℕ) :=
  Wick.Pairing (fun z : Slot τ l => z.1)

/-- This is only a slot chart. The two output H1 colors are never merged
in RawPairing, numerical pairings, or a Wick product. -/
def geometrySlotEquiv (τ : Fin K → FramedShape) (l : Fin K → ℕ) :
    Slot τ l ≃ GlobalSlots (SchurSourcePhysical.sectorDegree τ l (fun _ => 0)) where
  toFun
    | ⟨⟨b,.inl u⟩,_⟩ => ⟨.inr b,u⟩
    | ⟨⟨b,.inr f⟩,v⟩ => ⟨.inl ⟨b,f⟩,v⟩
  invFun
    | ⟨.inr b,u⟩ => ⟨⟨b,.inl u⟩,⟨0,by change 0 < 1;omega⟩⟩
    | ⟨.inl ⟨b,f⟩,v⟩ => ⟨⟨b,.inr f⟩,v⟩
  left_inv z := by
    rcases z with ⟨⟨b,u|f⟩,v⟩
    · change (⟨⟨b,.inl u⟩,⟨0,by change 0 < 1;omega⟩⟩ : Slot τ l)=⟨⟨b,.inl u⟩,v⟩
      apply congrArg (fun w : Fin (degree τ l ⟨b,.inl u⟩) => (⟨⟨b,.inl u⟩,w⟩ : Slot τ l))
      exact Fin.ext (by change 0=v.val;have ht:=v.isLt;change v.val < 1 at ht;omega)
    · rfl
  right_inv z := by rcases z with ⟨(⟨b,f⟩|b),v⟩ <;> rfl

def slotRow (τ : Fin K → FramedShape) (l : Fin K → ℕ) (z : Slot τ l) : Row τ l :=
  SchurSourcePhysical.factorRow τ l (geometrySlotEquiv τ l z).1

def slotCircle (τ : Fin K → FramedShape) (l : Fin K → ℕ) : Slot τ l → Circle τ l
  | ⟨⟨b,.inl u⟩,_⟩ => .inr (.inr (if u=0 then b else nextIndex b))
  | ⟨⟨b,.inr f⟩,_⟩ => SchurSourcePhysical.factorCircle τ l (.inl ⟨b,f⟩)

def outputSlot (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (u : Fin 2) : Slot τ l := ⟨⟨b,.inl u⟩,⟨0,by change 0 < 1;omega⟩⟩

theorem outputSlot_row (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (u : Fin 2) : slotRow τ l (outputSlot τ l b u)=.inr ⟨b,0⟩ := rfl

theorem outputSlot_circle (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (u : Fin 2) :
    slotCircle τ l (outputSlot τ l b u)=.inr (.inr (if u=0 then b else nextIndex b)) := rfl

theorem geometry_source_circle_iff (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (z : Slot τ l) (c : SchurSourcePhysical.SourceCircles τ) :
    slotCircle τ l z=.inl c  ↔  SchurSourcePhysical.factorCircle τ l (geometrySlotEquiv τ l z).1=.inl c := by
  rcases z with ⟨⟨b,u|f⟩,v⟩
  · simp only [slotCircle,geometrySlotEquiv,Equiv.coe_fn_mk,SchurSourcePhysical.factorCircle,Sum.inr_ne_inl]
  · rfl

theorem geometry_gram_circle_iff (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (z : Slot τ l) (c : VerticalRootPairGramWick.GramCircles l) :
    slotCircle τ l z=.inr (.inl c)  ↔ 
      SchurSourcePhysical.factorCircle τ l (geometrySlotEquiv τ l z).1=.inr (.inl c) := by
  rcases z with ⟨⟨b,u|f⟩,v⟩
  · simp only [slotCircle,geometrySlotEquiv,Equiv.coe_fn_mk,SchurSourcePhysical.factorCircle,Sum.inr.injEq,Sum.inr_ne_inl]
  · rfl

noncomputable def sourceCircleSlotEquiv (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (c : Fin ((τ b).interior+2)) :
    SchurSourcePhysical.SourcePhysicalCircleSlots (τ b) c ≃ {z : Slot τ l //slotCircle τ l z=.inl ⟨b,c⟩} :=
  (SchurSourcePhysical.sourcePhysicalCircleSlotsEquiv τ l (fun _ => 0) b c).trans
    ((Equiv.subtypeEquiv (geometrySlotEquiv τ l)
      (fun z => geometry_source_circle_iff τ l z ⟨b,c⟩)).symm)

noncomputable def traceOutputSlot (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (u : Fin 2) : Slot τ l :=
  if u=0 then outputSlot τ l b 0 else
    outputSlot τ l ((CorePhysical.successorEquiv K).symm b) 1

theorem traceOutputSlot_circle (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (u : Fin 2) : slotCircle τ l (traceOutputSlot τ l b u)=.inr (.inr b) := by
  fin_cases u
  · rfl
  · change (Sum.inr (.inr (nextIndex ((CorePhysical.successorEquiv K).symm b))) : Circle τ l)=_
    exact congrArg (fun a => (Sum.inr (.inr a) : Circle τ l))
      ((CorePhysical.successorEquiv K).apply_symm_apply b)

private theorem outputSlot_injective (τ : Fin K → FramedShape) (l : Fin K → ℕ) :
    Function.Injective (fun p : Fin K × Fin 2 => outputSlot τ l p.1 p.2) := by
  intro p q h
  exact congrArg (fun z : Slot τ l => match z.1 with
    | ⟨b,.inl u⟩ => (b,u)
    | ⟨b,.inr _⟩ => (b,(0 : Fin 2))) h

noncomputable def traceOutputSlotEquiv (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) : Fin 2 ≃ {z : Slot τ l //slotCircle τ l z=.inr (.inr b)} :=
  Equiv.ofBijective (fun u => ⟨traceOutputSlot τ l b u,traceOutputSlot_circle τ l b u⟩) (by
    constructor
    · intro u v h
      fin_cases u <;> fin_cases v
      · rfl
      · exact False.elim (by
          have hh := congrArg Subtype.val h
          change outputSlot τ l b 0=outputSlot τ l ((CorePhysical.successorEquiv K).symm b) 1 at hh
          have he : (b,(0 : Fin 2))=((CorePhysical.successorEquiv K).symm b,1) :=
            outputSlot_injective τ l hh
          have hv := congrArg Prod.snd he
          norm_num at hv)
      · exact False.elim (by
          have hh := congrArg Subtype.val h
          change outputSlot τ l ((CorePhysical.successorEquiv K).symm b) 1=outputSlot τ l b 0 at hh
          have he : ((CorePhysical.successorEquiv K).symm b,(1 : Fin 2))=(b,0) :=
            outputSlot_injective τ l hh
          have hv := congrArg Prod.snd he
          norm_num at hv)
      · rfl
    · rintro ⟨⟨⟨c,u|f⟩,v⟩,hz⟩
      · have hv : outputSlot τ l c u=(⟨⟨c,.inl u⟩,v⟩ : Slot τ l) := by
          change (⟨⟨c,.inl u⟩,⟨0,by change 0 < 1;omega⟩⟩ : Slot τ l)=⟨⟨c,.inl u⟩,v⟩
          apply congrArg (fun w : Fin (degree τ l ⟨c,.inl u⟩) => (⟨⟨c,.inl u⟩,w⟩ : Slot τ l))
          exact Fin.ext (by change 0=v.val;have ht:=v.isLt;change v.val < 1 at ht;omega)
        fin_cases u
        · have hc : c=b := Sum.inr.inj (Sum.inr.inj hz)
          subst c
          exact ⟨0,Subtype.ext hv⟩
        · have hc : nextIndex c=b := Sum.inr.inj (Sum.inr.inj hz)
          have he : (CorePhysical.successorEquiv K).symm b=c := by
            apply (CorePhysical.successorEquiv K).injective
            exact ((CorePhysical.successorEquiv K).apply_symm_apply b).trans hc.symm
          refine ⟨1,Subtype.ext ?_⟩
          change outputSlot τ l ((CorePhysical.successorEquiv K).symm b) 1=⟨⟨c,.inl 1⟩,v⟩
          rw [he]
          exact hv
      · rcases f with (⟨q,c'⟩|u)|g <;> cases hz)

theorem slotCircle_fiber_card_two (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (c : Circle τ l) :
    Nat.card {z : Slot τ l //slotCircle τ l z=c}=2 := by
  cases c with
  | inl c =>
      rw [←Nat.card_congr (sourceCircleSlotEquiv τ l c.1 c.2),Nat.card_eq_fintype_card]
      exact SchurSourcePhysical.sourcePhysicalCircleSlots_card _ _ (hshape c.1)
  | inr c => cases c with
    | inl c =>
        let E : {z : Slot τ l //slotCircle τ l z=.inr (.inl c)} ≃
            {z : GlobalSlots (SchurSourcePhysical.sectorDegree τ l (fun _ => 0)) //
              SchurSourcePhysical.factorCircle τ l z.1=.inr (.inl c)} :=
          Equiv.subtypeEquiv (geometrySlotEquiv τ l) (fun z => geometry_gram_circle_iff τ l z c)
        rw [Nat.card_congr E]
        exact SchurSourcePhysical.gramCircleSlots_card τ l (fun _ => 0) c.1 c.2.1 c.2.2
    | inr b =>
        rw [←Nat.card_congr (traceOutputSlotEquiv τ l b),Nat.card_fin]

noncomputable def circleMate (τ : Fin K → FramedShape) (l : Fin K → ℕ) : Slot τ l → Slot τ l :=
  VerticalRootPairGramWick.normalFiberPartner (slotCircle τ l)

theorem circleMate_spec (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : Slot τ l) :
    slotCircle τ l (circleMate τ l z)=slotCircle τ l z ∧ circleMate τ l z ≠ z ∧
      ∀w,slotCircle τ l w=slotCircle τ l z → w=z ∨ w=circleMate τ l z :=
  VerticalRootPairGramWick.normalFiberPartner_spec _ z (slotCircle_fiber_card_two τ l hshape _)

noncomputable def circleMatching (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Wick.Pairing (id : Slot τ l → _) :=
  let hi := VerticalRootPairGramWick.normalFiberPartner_involutive (slotCircle τ l)
  ⟨hi.toPerm _,⟨hi,fun z => (circleMate_spec τ l hshape z).2.1⟩⟩

theorem circleMatching_setoid (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    matchingSetoid (circleMatching τ l hshape)=Setoid.ker (slotCircle τ l) := by
  apply Setoid.ext
  intro x y
  have h := circleMate_spec τ l hshape y
  constructor
  · rintro (rfl|he)
    · rfl
    · exact (congrArg (slotCircle τ l) he).trans h.1
  · exact h.2.2 x

noncomputable def rowSlotsEquiv (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : Row τ l) :
    (Fin 2 × Fin 2) ≃ {z : Slot τ l //slotRow τ l z=r} :=
  (SchurSourcePhysical.angularRowSlotsEquiv τ l hshape r).trans
    ((Equiv.subtypeEquiv (geometrySlotEquiv τ l) (fun _ => Iff.rfl)).symm)

noncomputable def angularMatching (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Wick.Pairing (id : Slot τ l → _) := by
  let E := geometrySlotEquiv τ l
  let T := SchurSourcePhysical.sourceAngularMatching τ l hshape
  exact ⟨E.trans (T.val.trans E.symm),⟨by intro z;simp only [Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.symm_apply_apply,T.property.1],
    by
      intro z h
      apply T.property.2 (E z)
      change T.val (E z)=E z
      have he := congrArg E h
      change E (E.symm (T.val (E z)))=E z at he
      simpa only [Equiv.apply_symm_apply] using he⟩⟩

theorem angularMatching_row (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : Slot τ l) :
    slotRow τ l ((angularMatching τ l hshape).val z)=slotRow τ l z := by
  simp only [slotRow,angularMatching,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact SchurSourcePhysical.sourceAngularMatching_row τ l hshape _

noncomputable def headSlot (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (u : Fin 2 × Fin 2) : Slot τ l :=
  (rowSlotsEquiv τ l hshape (.inr ⟨b,Fin.last (l b)⟩) u).val

theorem headSlot_row (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (u : Fin 2 × Fin 2) :
    slotRow τ l (headSlot τ l hshape b u)=.inr ⟨b,Fin.last (l b)⟩ :=
  (rowSlotsEquiv τ l hshape _ u).property

theorem headSlot_injective (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) :
    Function.Injective (headSlot τ l hshape b) := by
  intro u v h
  exact (rowSlotsEquiv τ l hshape _).injective (Subtype.ext h)

theorem headSlot_covers (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (z : Slot τ l)
    (hz : slotRow τ l z=.inr ⟨b,Fin.last (l b)⟩) :
    ∃u,headSlot τ l hshape b u=z :=
  ⟨(rowSlotsEquiv τ l hshape _).symm ⟨z,hz⟩,
    congrArg Subtype.val ((rowSlotsEquiv τ l hshape _).apply_symm_apply ⟨z,hz⟩)⟩

theorem angularMatching_headSlot (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (e u : Fin 2) :
    (angularMatching τ l hshape).val (headSlot τ l hshape b (e,u))=
      headSlot τ l hshape b (e,u.rev) := by
  change (geometrySlotEquiv τ l).symm
      ((SchurSourcePhysical.sourceAngularMatching τ l hshape).val
        (geometrySlotEquiv τ l ((geometrySlotEquiv τ l).symm
          (SchurSourcePhysical.rowEndpointSlot τ l hshape (.inr ⟨b,Fin.last (l b)⟩) e u))))=
    (geometrySlotEquiv τ l).symm
      (SchurSourcePhysical.rowEndpointSlot τ l hshape (.inr ⟨b,Fin.last (l b)⟩) e u.rev)
  rw [Equiv.apply_symm_apply,SchurSourcePhysical.sourceAngularMatching_walk_rev]

noncomputable def rawMatching (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing τ l) : Wick.Pairing (id : Slot τ l → _) :=
  ⟨P.val,⟨P.property.1,fun z h => P.property.2 z (congrArg Sigma.fst h)⟩⟩

def headMark (τ : Fin K → FramedShape) (l : Fin K → ℕ) (z : Slot τ l) : Option (Fin K) :=
  match slotRow τ l z with
  | .inl _ => none
  | .inr ⟨b,q⟩ => if q=Fin.last (l b) then some b else none

theorem headMark_some_iff (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (z : Slot τ l) (b : Fin K) :
    headMark τ l z=some b  ↔  slotRow τ l z=.inr ⟨b,Fin.last (l b)⟩ := by
  cases hr : slotRow τ l z with
  | inl r => simp [headMark,hr]
  | inr r =>
      rcases r with ⟨c,q⟩
      by_cases hq : q=Fin.last (l c)
      · subst q
        simp only [headMark,hr,ite_true,Option.some.injEq,Sum.inr.injEq]
        constructor
        · intro h;cases h;rfl
        · intro h;exact congrArg Sigma.fst h
      · simp only [headMark,hr,ite_eq_right hq,Sum.inr.injEq]
        constructor
        · intro h;cases h
        · intro h
          have hc : c=b := congrArg Sigma.fst h
          subst b
          exact False.elim (hq (eq_of_heq (Sigma.ext_iff.mp h).2))

theorem headSlot_headMark (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (u : Fin 2 × Fin 2) :
    headMark τ l (headSlot τ l hshape b u)=some b :=
  (headMark_some_iff τ l _ b).mpr (headSlot_row τ l hshape b u)


theorem headSlot_incoming_circle_not_source (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (u : Fin 2)
    (c : SchurSourcePhysical.SourceCircles τ) : slotCircle τ l (headSlot τ l hshape b (0,u)) ≠ .inl c := by
  change slotCircle τ l ((geometrySlotEquiv τ l).symm
    (SchurSourcePhysical.rowEndpointSlot τ l hshape (.inr ⟨b,Fin.last (l b)⟩) 0 u))≠.inl c
  by_cases hl : l b=0
  ·
      have h0 : Fin.last (l b)=(0 : Fin (l b+1)) := Fin.ext hl
      rw [h0]
      change slotCircle τ l ((geometrySlotEquiv τ l).symm
        (SchurSourcePhysical.outputRowEndpointSlot τ l b 0 u))≠.inl c
      fin_cases u <;> simp [SchurSourcePhysical.outputRowEndpointSlot,geometrySlotEquiv,slotCircle]
  · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hl
    let q : Fin (l b) := ⟨n,by omega⟩
    have hq : Fin.last (l b)=q.succ := Fin.ext (by dsimp [q];omega)
    rw [hq]
    change slotCircle τ l ((geometrySlotEquiv τ l).symm
      (SchurSourcePhysical.freeRowSlot τ l (fun _ => 0) b q (finProdFinEquiv ((0 : Fin 2),u))))≠.inl c
    fin_cases u <;> simp [SchurSourcePhysical.freeRowSlot,SchurSourcePhysical.freeRowFactor,
      finProdFinEquiv,geometrySlotEquiv,slotCircle,SchurSourcePhysical.factorCircle]

private def localHead (σ : FramedShape) (n : ℕ) : Terminal.Factor σ n → Prop
  | .inl _ => n=0
  | .inr (.inl (.inl _)) => False
  | .inr (.inl (.inr _)) => True
  | .inr (.inr (e,u)) => e.val+1=n ∧ 2 ≤ u.val

private theorem headMark_eq_local (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (z : Slot τ l) :
    headMark τ l z=(if localHead (τ z.1.1) (l z.1.1) z.1.2 then some z.1.1 else none) := by
  rcases z with ⟨⟨b,u|((⟨q,c⟩|u)|⟨e,u⟩)⟩,v⟩
  · by_cases hl : l b=0 <;>
      simp [headMark,slotRow,geometrySlotEquiv,Equiv.coe_fn_mk,SchurSourcePhysical.factorRow,
        localHead,Fin.ext_iff,hl,eq_comm]
  · simp [headMark,slotRow,geometrySlotEquiv,Equiv.coe_fn_mk,SchurSourcePhysical.factorRow,localHead]
  · simp [headMark,slotRow,geometrySlotEquiv,Equiv.coe_fn_mk,SchurSourcePhysical.factorRow,localHead]
  · by_cases hu : u.val < 2
    · have he : e.val≠l b := by have hh:=e.isLt;omega
      have hn : ¬2 ≤ u.val := by omega
      simp [headMark,slotRow,geometrySlotEquiv,Equiv.coe_fn_mk,SchurSourcePhysical.factorRow,
        localHead,hu,hn,Fin.ext_iff,he]
    · have hle : 2 ≤ u.val := by omega
      simp [headMark,slotRow,geometrySlotEquiv,Equiv.coe_fn_mk,SchurSourcePhysical.factorRow,
        localHead,hu,hle,Fin.ext_iff]

private theorem localHead_quartet (σ : FramedShape) (p : Polynomial ℝ)
    (x : Terminal.AtomIndex σ p d m) (f : Terminal.Factor σ (Terminal.length p x.1)) :
    localHead σ (Terminal.length p x.1) f ↔ Terminal.quartet σ p x f := by
  rcases x with ⟨k,x⟩
  cases k with
  | inl t =>
      rcases f with u|((⟨q,c⟩|u)|g)
      · simp [localHead,Terminal.length,Terminal.quartet,Terminal.headQuartet]
      · rfl
      · rfl
      · exact Fin.elim0 g.1
  | inr k =>
      rcases f with u|((⟨q,c⟩|u)|⟨e,u⟩)
      · simp [localHead,Terminal.length,Terminal.quartet,Terminal.pathQuartet]
      · rfl
      · rfl
      · simp [localHead,Terminal.length,Terminal.quartet,Terminal.pathQuartet]

/-- The literal quartets of the released terminal arrays are exactly the
last physical rows, including the constant branch. -/
theorem headMark_eq_familyMark (τ : Fin K → FramedShape) (p : Fin K → Polynomial ℝ)
    (y : Terminal.FamilyIndex τ p d m)
    (z : Slot τ (fun b => Terminal.length (p b) (y b).1)) :
    headMark τ (fun b => Terminal.length (p b) (y b).1) z=Terminal.familyMark y z.1 := by
  rw [headMark_eq_local]
  unfold Terminal.familyMark
  rw [localHead_quartet]

theorem slot_card (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Nat.card (Slot τ l)=4*((∑b,(τ b).squares)+(∑b,l b)+K) := by
  rw [Nat.card_congr (geometrySlotEquiv τ l),SchurSourcePhysical.schurOriginalSlots_card τ l hshape]
  simp only [SchurSourcePhysical.Row,VerticalRootPairGramWick.SourceRows,VerticalRootPairGramWick.WalkRows,Nat.card_sum,Nat.card_sigma,Nat.card_fin,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical

end

/-! ## `trace_generated_labels` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber FiniteIncidence OriginalEstimatesProof
variable {K d m : ℕ}

noncomputable local instance traceQuotientFintype {A : Type*} [Finite A] (r : Setoid A) :
    Fintype (Quotient r) := Fintype.ofFinite _

abbrev Data (τ : Fin K → FramedShape) (l : Fin K → ℕ) (d m : ℕ) :=
  ∀b,Terminal.Data (τ b) (l b) d m

def rowLabel (τ : Fin K → FramedShape) (l : Fin K → ℕ) (y : Data τ l d m) : Row τ l → Fin m :=
  SchurSourcePhysical.rowLabel τ l (fun b => Terminal.rows (y b)) (fun b => Terminal.path (y b))

def circleLabel (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (y : Data τ l d m) (i : Fin K → Fin d) : Circle τ l → Fin d :=
  SchurSourcePhysical.circleLabel τ l (fun b => Terminal.circles (y b)) (fun b => Terminal.pairs (y b))
    (fun b => (0,i b))

def coordinate (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (y : Data τ l d m) (i : Fin K → Fin d) (f : Factor τ l) : Fin m × Fin d :=
  Terminal.coordinate (y f.1) (i f.1) (i (nextIndex f.1)) f.2

theorem labels_factor (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (y : Data τ l d m) (i : Fin K → Fin d) (z : Slot τ l) :
    (rowLabel τ l y (slotRow τ l z),circleLabel τ l y i (slotCircle τ l z))=
      coordinate τ l y i z.1 := by
  rcases z with ⟨⟨b,u|f⟩,v⟩
  · fin_cases u <;> rfl
  · rcases f with (⟨q,c⟩|u)|⟨e,u⟩
    · rfl
    · rfl
    · fin_cases u <;> norm_num [rowLabel,slotRow,geometrySlotEquiv,Equiv.coe_fn_mk,
        circleLabel,slotCircle,coordinate,Terminal.coordinate,OccupiedSourcePath.coordinate,
        SchurSourcePhysical.rowLabel,SchurSourcePhysical.circleLabel,SchurSourcePhysical.factorRow,
        SchurSourcePhysical.factorCircle,schurSourceCoordinate,gramTraceCoordinate,
        VerticalRootPairGramWick.pathLabels]

noncomputable def rowSetoid (τ : Fin K → FramedShape) (l : Fin K → ℕ) (P : RawPairing τ l) : Setoid (Row τ l) :=
  imageSetoid (rawMatching τ l P) (slotRow τ l)
noncomputable def circleSetoid (τ : Fin K → FramedShape) (l : Fin K → ℕ) (P : RawPairing τ l) : Setoid (Circle τ l) :=
  imageSetoid (rawMatching τ l P) (slotCircle τ l)

theorem rowSetoid_mate (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing τ l) (z : Slot τ l) :
    (rowSetoid τ l P).r (slotRow τ l (P.val z)) (slotRow τ l z) :=
  Relation.EqvGen.rel _ _ (EdgeStep.edge z)
theorem circleSetoid_mate (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing τ l) (z : Slot τ l) :
    (circleSetoid τ l P).r (slotCircle τ l (P.val z)) (slotCircle τ l z) :=
  Relation.EqvGen.rel _ _ (EdgeStep.edge z)

structure SameRawLabels (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing τ l) (d m : ℕ) where
  data : Data τ l d m
  query : Fin K → Fin d
  gram_distinct : ∀b e,(Terminal.pairs (data b) e).1 ≠ (Terminal.pairs (data b) e).2
  output_distinct : ∀b,query b ≠ query (nextIndex b)
  preserving : ∀z : Slot τ l,coordinate τ l data query (P.val z).1=coordinate τ l data query z.1

structure GeneratedLabels (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing τ l) (d m : ℕ) where
  row : Quotient (rowSetoid τ l P) → Fin m
  circle : Quotient (circleSetoid τ l P) → Fin d
  sourceRow_injective : ∀b,Function.Injective
    (fun q : Fin (τ b).squares => row (Quotient.mk _ (.inl ⟨b,q⟩)))
  sourceCircle_injective : ∀b,Function.Injective
    (fun c : Fin ((τ b).interior+2) => circle (Quotient.mk _ (.inl ⟨b,c⟩)))
  gram_distinct : ∀b e,circle (Quotient.mk _ (.inr (.inl ⟨b,(e,0)⟩))) ≠ 
    circle (Quotient.mk _ (.inr (.inl ⟨b,(e,1)⟩)))
  output_distinct : ∀b,circle (Quotient.mk _ (.inr (.inr b))) ≠ 
    circle (Quotient.mk _ (.inr (.inr (nextIndex b))))

section Labels
variable {τ : Fin K → FramedShape} {l : Fin K → ℕ} {P : RawPairing τ l}

@[ext] theorem SameRawLabels.ext {X Y : SameRawLabels τ l P d m}
    (hy : X.data=Y.data) (hi : X.query=Y.query) : X=Y := by
  cases X;cases Y;cases hy;cases hi;rfl
@[ext] theorem GeneratedLabels.ext {X Y : GeneratedLabels τ l P d m}
    (hr : X.row=Y.row) (hc : X.circle=Y.circle) : X=Y := by
  cases X;cases Y;cases hr;cases hc;rfl

noncomputable instance generatedLabelsFintype : Fintype (GeneratedLabels τ l P d m) :=
  Fintype.ofInjective (fun X => (X.row,X.circle))
    (fun _ _ h => GeneratedLabels.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
noncomputable instance sameRawLabelsFintype : Fintype (SameRawLabels τ l P d m) :=
  Fintype.ofInjective (fun X => (X.data,X.query))
    (fun _ _ h => SameRawLabels.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

theorem SameRawLabels.rowSetoid_le (X : SameRawLabels τ l P d m) :
    rowSetoid τ l P  ≤  Setoid.ker (rowLabel τ l X.data) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | edge z =>
      exact (congrArg Prod.fst (labels_factor τ l X.data X.query (P.val z))).trans
        ((congrArg Prod.fst (X.preserving z)).trans
          (congrArg Prod.fst (labels_factor τ l X.data X.query z)).symm)

theorem SameRawLabels.circleSetoid_le (X : SameRawLabels τ l P d m) :
    circleSetoid τ l P  ≤  Setoid.ker (circleLabel τ l X.data X.query) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | edge z =>
      exact (congrArg Prod.snd (labels_factor τ l X.data X.query (P.val z))).trans
        ((congrArg Prod.snd (X.preserving z)).trans
          (congrArg Prod.snd (labels_factor τ l X.data X.query z)).symm)

noncomputable def SameRawLabels.toGenerated (X : SameRawLabels τ l P d m) :
    GeneratedLabels τ l P d m where
  row := Quotient.lift (rowLabel τ l X.data) (fun _ _ h => X.rowSetoid_le h)
  circle := Quotient.lift (circleLabel τ l X.data X.query) (fun _ _ h => X.circleSetoid_le h)
  sourceRow_injective := fun b _q _r h => (Terminal.rows (X.data b)).injective h
  sourceCircle_injective := fun b _c _e h => (Terminal.circles (X.data b)).injective h
  gram_distinct := X.gram_distinct
  output_distinct := X.output_distinct

noncomputable def GeneratedLabels.data (X : GeneratedLabels τ l P d m) : Data τ l d m :=
  fun b =>
    ((fun q => X.row (Quotient.mk _ (.inr ⟨b,q⟩))),
      (fun e => (X.circle (Quotient.mk _ (.inr (.inl ⟨b,(e,0)⟩))),
        X.circle (Quotient.mk _ (.inr (.inl ⟨b,(e,1)⟩))))),
      (⟨fun q => X.row (Quotient.mk _ (.inl ⟨b,q⟩)),X.sourceRow_injective b⟩),
      (⟨fun c => X.circle (Quotient.mk _ (.inl ⟨b,c⟩)),X.sourceCircle_injective b⟩))
noncomputable def GeneratedLabels.query (X : GeneratedLabels τ l P d m) : Fin K → Fin d :=
  fun b => X.circle (Quotient.mk _ (.inr (.inr b)))

theorem GeneratedLabels.rowLabel (X : GeneratedLabels τ l P d m) (r : Row τ l) :
    rowLabel τ l X.data r=X.row (Quotient.mk _ r) := by cases r <;> rfl
theorem GeneratedLabels.circleLabel (X : GeneratedLabels τ l P d m) (c : Circle τ l) :
    circleLabel τ l X.data X.query c=X.circle (Quotient.mk _ c) := by
  cases c with
  | inl c => rfl
  | inr c => cases c with
    | inr b => rfl
    | inl c => rcases c with ⟨b,e,u⟩;fin_cases u <;> rfl

noncomputable def GeneratedLabels.toNumeric (X : GeneratedLabels τ l P d m) :
    SameRawLabels τ l P d m where
  data := X.data
  query := X.query
  gram_distinct := X.gram_distinct
  output_distinct := X.output_distinct
  preserving := by
    intro z
    rw [←labels_factor τ l X.data X.query (P.val z),←labels_factor τ l X.data X.query z]
    rw [X.rowLabel,X.rowLabel,X.circleLabel,X.circleLabel]
    exact Prod.ext (congrArg X.row (Quotient.sound (rowSetoid_mate τ l P z)))
      (congrArg X.circle (Quotient.sound (circleSetoid_mate τ l P z)))

noncomputable def generatedLabelsEquiv : GeneratedLabels τ l P d m ≃ SameRawLabels τ l P d m where
  toFun := GeneratedLabels.toNumeric
  invFun := SameRawLabels.toGenerated
  left_inv X := by
    apply GeneratedLabels.ext
    · funext r
      induction r using Quotient.inductionOn with
      | h r => exact X.rowLabel r
    · funext c
      induction c using Quotient.inductionOn with
      | h c => exact X.circleLabel c
  right_inv X := by
    apply SameRawLabels.ext
    · funext b
      apply Prod.ext
      · funext q;rfl
      · apply Prod.ext
        · funext e;apply Prod.ext <;> rfl
        · apply Prod.ext
          · apply Function.Embedding.ext;intro q;rfl
          · apply Function.Embedding.ext;intro c;rfl
    · rfl

theorem generatedLabels_card_le :
    Nat.card (GeneratedLabels τ l P d m)  ≤ 
      m^Nat.card (Quotient (rowSetoid τ l P))*d^Nat.card (Quotient (circleSetoid τ l P)) := by
  have h := Nat.card_le_card_of_injective (f := fun X : GeneratedLabels τ l P d m => (X.row,X.circle))
    (fun _ _ h => GeneratedLabels.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin] using h

private theorem numeric_source_mate_row_ne (X : SameRawLabels τ l P d m)
    (b : Fin K) (q : Fin (τ b).squares) (u : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
    slotRow τ l (P.val ((geometrySlotEquiv τ l).symm
      (SchurSourcePhysical.sourceRawSlot τ l (fun _ => 0) b q u))) ≠ .inl ⟨b,q⟩ := by
  let z : Slot τ l := ⟨⟨b,.inr (.inl (.inl (q,u.1)))⟩,u.2⟩
  change slotRow τ l (P.val z) ≠ .inl ⟨b,q⟩
  intro hr
  have hc := congrArg Prod.snd (X.preserving z)
  have hcolor := P.property.2 z
  rcases hm : P.val z with ⟨⟨b',f⟩,v⟩
  rw [hm] at hr hc hcolor
  cases f with
  | inl w => cases hr
  | inr f => cases f with
    | inr g => cases hr
    | inl f => cases f with
      | inr w => cases hr
      | inl f =>
          rcases f with ⟨q',c'⟩
          change (Sum.inl (⟨b',q'⟩ : VerticalRootPairGramWick.SourceRows τ) : Row τ l)=.inl ⟨b,q⟩ at hr
          have he := Sum.inl.inj hr
          have hb : b'=b := congrArg Sigma.fst he
          subst b'
          have hq : q'=q := Fin.ext (congrArg (fun r : VerticalRootPairGramWick.SourceRows τ => r.2.val) he)
          subst q'
          have hec : c'=u.1 := (Terminal.circles (X.data b)).injective hc
          subst c'
          exact hcolor rfl

private theorem nonoutput_geometry_coordinate (y : Data τ l d m) (i : Fin K → Fin d)
    (z : GlobalSlots (SchurSourcePhysical.sectorDegree τ l (fun _ => 0)))
    (hn : ∀b,z.1≠.inr b) :
    coordinate τ l y i ((geometrySlotEquiv τ l).symm z).1=
      VerticalDiagonalMixedRootWick.coordinate
        (schurSourceProductCoordinate τ l (fun c => Terminal.rows (y c))
          (fun c => Terminal.circles (y c)) (fun c => Terminal.path (y c))
          (fun c => Terminal.pairs (y c)))
        (fun c => Terminal.path (y c) 0) (fun c => (0,i c)) z.1 := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f => rcases f with ⟨b,f⟩;rfl
  | inr b => exact False.elim (hn b rfl)

private theorem numeric_endpoint_column_injective (X : SameRawLabels τ l P d m)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (l b+1)) (e : Fin 2) :
    Function.Injective (fun u : Fin 2 =>
      (coordinate τ l X.data X.query
        ((geometrySlotEquiv τ l).symm (SchurSourcePhysical.rowEndpointSlot τ l hshape (.inr ⟨b,q⟩) e u)).1).2) := by
  intro u v h
  induction q using Fin.cases with
  | zero =>
      change (coordinate τ l X.data X.query
        ((geometrySlotEquiv τ l).symm (SchurSourcePhysical.outputRowEndpointSlot τ l b e u)).1).2=
        (coordinate τ l X.data X.query
        ((geometrySlotEquiv τ l).symm (SchurSourcePhysical.outputRowEndpointSlot τ l b e v)).1).2 at h
      fin_cases e
      · fin_cases u <;> fin_cases v
        · rfl
        · exact False.elim (X.output_distinct b h)
        · exact False.elim (X.output_distinct b h.symm)
        · rfl
      · have he (w : Fin 2) :
            (coordinate τ l X.data X.query
              ((geometrySlotEquiv τ l).symm (SchurSourcePhysical.outputRowEndpointSlot τ l b 1 w)).1).2=
            (VerticalDiagonalMixedRootWick.coordinate
              (schurSourceProductCoordinate τ l (fun c => Terminal.rows (X.data c))
                (fun c => Terminal.circles (X.data c)) (fun c => Terminal.path (X.data c))
                (fun c => Terminal.pairs (X.data c)))
              (fun c => Terminal.path (X.data c) 0) (fun c => (0,X.query c))
              (SchurSourcePhysical.outputNeighborFactor τ l b w)).2 := by
          exact congrArg Prod.snd (nonoutput_geometry_coordinate X.data X.query
            (SchurSourcePhysical.outputRowEndpointSlot τ l b 1 w) (by
              intro c
              unfold SchurSourcePhysical.outputRowEndpointSlot
              simp only [show (1 : Fin 2)≠0 by decide,ite_false]
              unfold SchurSourcePhysical.outputNeighborFactor
              split_ifs <;> intro h <;> cases h))
        have hh := (he u).symm.trans (h.trans (he v))
        exact SchurSourcePhysical.outputNeighborFactor_coordinate_injective τ l
          (fun c => Terminal.rows (X.data c)) (fun c => Terminal.circles (X.data c))
          (fun c => Terminal.path (X.data c)) (fun c => Terminal.pairs (X.data c))
          (fun c => (0,X.query c)) X.gram_distinct b hh
  | succ q =>
      have he (w : Fin 2) :
          (coordinate τ l X.data X.query
            ((geometrySlotEquiv τ l).symm
              (SchurSourcePhysical.freeRowSlot τ l (fun _ => 0) b q (finProdFinEquiv (e,w)))).1).2=
          (VerticalDiagonalMixedRootWick.coordinate
            (schurSourceProductCoordinate τ l (fun c => Terminal.rows (X.data c))
              (fun c => Terminal.circles (X.data c)) (fun c => Terminal.path (X.data c))
              (fun c => Terminal.pairs (X.data c)))
            (fun c => Terminal.path (X.data c) 0) (fun c => (0,X.query c))
            (SchurSourcePhysical.freeRowFactor τ l b q (finProdFinEquiv (e,w)))).2 := by
        exact congrArg Prod.snd (nonoutput_geometry_coordinate X.data X.query
          (SchurSourcePhysical.freeRowSlot τ l (fun _ => 0) b q (finProdFinEquiv (e,w))) (by
            intro c
            change SchurSourcePhysical.freeRowFactor τ l b q (finProdFinEquiv (e,w))≠.inr c
            unfold SchurSourcePhysical.freeRowFactor
            split_ifs <;> intro h <;> cases h))
      change (coordinate τ l X.data X.query
        ((geometrySlotEquiv τ l).symm
          (SchurSourcePhysical.freeRowSlot τ l (fun _ => 0) b q (finProdFinEquiv (e,u)))).1).2=
        (coordinate τ l X.data X.query
        ((geometrySlotEquiv τ l).symm
          (SchurSourcePhysical.freeRowSlot τ l (fun _ => 0) b q (finProdFinEquiv (e,v)))).1).2 at h
      rw [he u,he v] at h
      exact SchurSourcePhysical.freeRowEndpointFactor_coordinate_injective τ l
        (fun c => Terminal.rows (X.data c)) (fun c => Terminal.circles (X.data c))
        (fun c => Terminal.path (X.data c)) (fun c => Terminal.pairs (X.data c))
        X.query X.gram_distinct b q e h

theorem SameRawLabels.no_common_mate (X : SameRawLabels τ l P d m)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : Slot τ l) :
    P.val z ≠ (angularMatching τ l hshape).val z := by
  intro he
  cases hr : slotRow τ l z with
  | inl r =>
      rcases r with ⟨b,q⟩
      obtain ⟨u,hu⟩ := SchurSourcePhysical.sourceRawSlot_covers τ l (fun _ => 0) b q
        ⟨geometrySlotEquiv τ l z,hr⟩
      have hz : (geometrySlotEquiv τ l).symm (SchurSourcePhysical.sourceRawSlot τ l (fun _ => 0) b q u)=z :=
        (congrArg (geometrySlotEquiv τ l).symm hu).trans
          ((geometrySlotEquiv τ l).symm_apply_apply z)
      have hn := numeric_source_mate_row_ne X b q u
      rw [hz,he,angularMatching_row,hr] at hn
      exact hn rfl
  | inr r =>
      rcases r with ⟨b,q⟩
      obtain ⟨⟨e,u⟩,hu⟩ := SchurSourcePhysical.rowEndpointSlot_covers τ l hshape (geometrySlotEquiv τ l z)
      change SchurSourcePhysical.factorRow τ l (geometrySlotEquiv τ l z).1=.inr ⟨b,q⟩ at hr
      rw [hr] at hu
      have hz : z=(geometrySlotEquiv τ l).symm (SchurSourcePhysical.rowEndpointSlot τ l hshape (.inr ⟨b,q⟩) e u) :=
        ((geometrySlotEquiv τ l).symm_apply_apply z).symm.trans (congrArg (geometrySlotEquiv τ l).symm hu.symm)
      have hT : (angularMatching τ l hshape).val z=
          (geometrySlotEquiv τ l).symm (SchurSourcePhysical.rowEndpointSlot τ l hshape (.inr ⟨b,q⟩) e u.rev) := by
        rw [hz]
        change (geometrySlotEquiv τ l).symm
          ((SchurSourcePhysical.sourceAngularMatching τ l hshape).val
            (geometrySlotEquiv τ l ((geometrySlotEquiv τ l).symm _)))=_
        rw [Equiv.apply_symm_apply,SchurSourcePhysical.sourceAngularMatching_walk_rev]
      have hc := congrArg Prod.snd (X.preserving z)
      rw [he,hT,hz] at hc
      have hu' : u.rev=u := numeric_endpoint_column_injective X hshape b q e hc
      fin_cases u <;> contradiction

/-- The actual numerical Wick carrier, before any generated-class regroup. -/
def ValidAssignment (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (y : Data τ l d m) (i : Fin K → Fin d) : Prop :=
  (∀b e,(Terminal.pairs (y b) e).1 ≠ (Terminal.pairs (y b) e).2) ∧
    ∀b,i b ≠ i (nextIndex b)
abbrev NumericAssignment (τ : Fin K → FramedShape) (l : Fin K → ℕ) (d m : ℕ) :=
  {x : Data τ l d m × (Fin K → Fin d) //ValidAssignment τ l x.1 x.2}
abbrev NumericConfiguration (τ : Fin K → FramedShape) (l : Fin K → ℕ) (d m : ℕ) :=
  Σx : NumericAssignment τ l d m,GlobalNumericPairing (degree τ l)
    (coordinate τ l x.val.1 x.val.2)

/-- Reassociation retains the literal original-colored mate permutation. -/
noncomputable def numericPairingLabelsEquiv (τ : Fin K → FramedShape) (l : Fin K → ℕ) :
    NumericConfiguration τ l d m ≃ ΣP : RawPairing τ l,SameRawLabels τ l P d m where
  toFun x := ⟨x.2.val,⟨x.1.val.1,x.1.val.2,x.1.property.1,x.1.property.2,x.2.property⟩⟩
  invFun x := ⟨⟨(x.2.data,x.2.query),⟨x.2.gram_distinct,x.2.output_distinct⟩⟩,
    ⟨x.1,x.2.preserving⟩⟩
  left_inv x := by rcases x with ⟨⟨⟨y,i⟩,hv⟩,⟨P,hP⟩⟩;rfl
  right_inv x := by rcases x with ⟨P,⟨y,i,hD,hi,hP⟩⟩;rfl

theorem numericPairingLabelsEquiv_raw (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (x : NumericConfiguration τ l d m) : (numericPairingLabelsEquiv τ l x).1=x.2.val := rfl

end Labels
end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical

end
