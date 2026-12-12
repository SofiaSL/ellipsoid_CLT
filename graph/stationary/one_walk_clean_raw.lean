import graph.stationary.source_terminal_singleton_labels
import graph.stationary.source
import graph.offdiag.gram.core.source_root_slices

/-!
# One walk clean raw

This module collects the following parts, each in its own section:

- `source_terminal_singleton_classification`: The terminal generated singleton determines one genuine boundary orientation and a proper original-color raw restriction, including an empty lower path. Boundary attachment exhaustion is literal sourc
- `one_walk_clean_slots`: Literal two-edge clean insertion in ONE open walk. The actual sorted double-gap layout handles equal gaps and both terminal gaps; arbitrary retained original factors and their degrees stay literal.
- `one_walk_clean_raw`: Full original-color raw clean insertion at two genuine gaps in ONE walk.  The only fresh symbol is the common two-port permutation; both it and every old original mate are recoverable from the output 
-/

/-! ## `source_terminal_singleton_classification` -/

section

/-! The terminal generated singleton determines one genuine boundary
orientation and a proper original-color raw restriction, including an
empty lower path. Boundary attachment exhaustion is literal source data;
the local mate law and raw reconstruction are consequences. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
variable {F R C : Type} {n d m : ℕ}
section Classification
variable (r : F→ℕ) (a : F→ R⊕Fin 2) (fc : F→ C) (U : Setoid C)
  (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
  (ha : ∀u,a (b u)=.inr (1 : Fin 2))
  (hex : ∀f,a f=.inr (1 : Fin 2)→ f∈Set.range b)
  (Q : RawPairing r (n+1)) (Y : NumericalLabels r a fc U (n+1) Q d m)
  (hsingle : ∀v,(rowSetoid r a (n+1) Q).r v
    (terminalRowEquiv R n (.inr (0 : Fin 1)))→ v=terminalRowEquiv R n (.inr (0 : Fin 1)))
  (hdistinct : Y.2 (Quotient.mk _ (.inl (fc (b 0))))≠Y.2 (Quotient.mk _ (.inl (fc (b 1)))))

include ha hex hsingle in
 theorem terminalActualLocalMate_exists (z : GramWickSlot 1) :
    ∃w : GramWickSlot 1,Q.val (terminalSlotEquiv r b hb (Equiv.refl _) (.inr z))=
      terminalSlotEquiv r b hb (Equiv.refl _) (.inr w):=by
  have hr:=rowSetoid_mate r a (n+1) Q (terminalSlotEquiv r b hb (Equiv.refl _) (.inr z))
  rw [terminalSlotRow_new r a b hb ha (Equiv.refl _)] at hr
  have hm:=hsingle _ hr
  obtain ⟨v,hv⟩:=(terminalSlotEquiv r b hb (Equiv.refl _)).surjective
    (Q.val (terminalSlotEquiv r b hb (Equiv.refl _) (.inr z)))
  cases v with
  | inr w=>exact ⟨w,hv.symm⟩
  | inl w=>
    rw [←hv,terminalSlotRow_old r a b hb ha hex (Equiv.refl _)] at hm
    have hh:=(terminalRowEquiv R n).injective hm
    cases hh

private theorem terminalActualOutgoing_injective : Function.Injective
    (terminalBoundarySlot r b hb (n+1)):=by
  intro u v h
  have hh:=congrArg (fun z : GlobalSlots (degree r (n+1))=>z.1) h
  change Sum.inl (b u)=Sum.inl (b v) at hh
  exact b.injective (Sum.inl.inj hh)

include hdistinct in
private theorem terminalActualOutgoing_values_injective : Function.Injective
    (fun u : Fin 2=>Y.2 (Quotient.mk _
      (factorCircle fc (n+1) (terminalBoundarySlot r b hb (n+1) u).1))):=by
  intro u v h
  fin_cases u <;> fin_cases v
  · rfl
  · exact False.elim (hdistinct h)
  · exact False.elim (hdistinct h.symm)
  · rfl

include hdistinct in
private theorem terminalActualOutgoing_mate_ne_outgoing (u v : Fin 2) :
    Q.val (terminalBoundarySlot r b hb (n+1) u)≠terminalBoundarySlot r b hb (n+1) v:=by
  intro h
  have hc:=congrArg Y.2 (Quotient.sound (circleSetoid_mate r fc (n+1) U Q
    (terminalBoundarySlot r b hb (n+1) u)))
  rw [h] at hc
  have huv:=terminalActualOutgoing_values_injective r a fc U b hb Q Y hdistinct hc
  apply Q.property.2 (terminalBoundarySlot r b hb (n+1) u)
  rw [h,huv]

include ha hex hsingle hdistinct in
 theorem terminalActualOutgoingMate_exists (u : Fin 2) :
    ∃v : Fin 2,Q.val (terminalBoundarySlot r b hb (n+1) u)=
      gramSlot r (gramIncomingSlot (Fin.last n) v):=by
  have hl:=terminalActualLocalMate_exists r a b hb ha hex Q hsingle (gramOutgoingSlot 0 u)
  rw [terminalSlotEquiv_new_outgoing] at hl
  obtain ⟨z,hz⟩:=hl
  obtain ⟨⟨⟨j,t⟩,v⟩,rfl⟩:=(gramEndpointSlotEquiv 1).surjective z
  have hj : j=0:=Subsingleton.elim _ _
  subst j
  fin_cases t
  · change Q.val (terminalBoundarySlot r b hb (n+1) u)=
      terminalSlotEquiv r b hb (Equiv.refl _) (.inr (gramOutgoingSlot 0 v)) at hz
    rw [terminalSlotEquiv_new_outgoing] at hz
    exact False.elim (terminalActualOutgoing_mate_ne_outgoing r a fc U b hb Q Y hdistinct u v hz)
  · change Q.val (terminalBoundarySlot r b hb (n+1) u)=
      terminalSlotEquiv r b hb (Equiv.refl _) (.inr (gramIncomingSlot 0 v)) at hz
    rw [terminalSlotEquiv_new_incoming] at hz
    exact ⟨v,hz⟩

noncomputable def terminalActualPortMap (u : Fin 2) : Fin 2:=
  Classical.choose (terminalActualOutgoingMate_exists r a fc U b hb ha hex Q Y hsingle hdistinct u)

 theorem terminalActualPortMap_mate (u : Fin 2) :
    Q.val (terminalBoundarySlot r b hb (n+1) u)=
      gramSlot r (gramIncomingSlot (Fin.last n)
        (terminalActualPortMap r a fc U b hb ha hex Q Y hsingle hdistinct u)):=
  Classical.choose_spec (terminalActualOutgoingMate_exists r a fc U b hb ha hex Q Y hsingle hdistinct u)

noncomputable def terminalActualPortEquiv : Equiv.Perm (Fin 2):=
  Equiv.ofBijective (terminalActualPortMap r a fc U b hb ha hex Q Y hsingle hdistinct)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro u v h
      have hm : Q.val (terminalBoundarySlot r b hb (n+1) u)=
          Q.val (terminalBoundarySlot r b hb (n+1) v):=by
        rw [terminalActualPortMap_mate r a fc U b hb ha hex Q Y hsingle hdistinct u,
          terminalActualPortMap_mate r a fc U b hb ha hex Q Y hsingle hdistinct v,h]
      exact terminalActualOutgoing_injective r b hb (Q.val.injective hm),rfl⟩)

 theorem terminalActualPortEquiv_reverse_mate (u : Fin 2) :
    Q.val (gramSlot r (gramIncomingSlot (Fin.last n) u))=
      terminalBoundarySlot r b hb (n+1)
        ((terminalActualPortEquiv r a fc U b hb ha hex Q Y hsingle hdistinct).symm u):=by
  let E:=terminalActualPortEquiv r a fc U b hb ha hex Q Y hsingle hdistinct
  have h:=terminalActualPortMap_mate r a fc U b hb ha hex Q Y hsingle hdistinct (E.symm u)
  change Q.val (terminalBoundarySlot r b hb (n+1) (E.symm u))=
    gramSlot r (gramIncomingSlot (Fin.last n) (E (E.symm u))) at h
  rw [E.apply_symm_apply] at h
  rw [←h]
  exact Q.property.1 _

 theorem terminalActualPortEquiv_local_mates (z : GramWickSlot 1) :
    Q.val (terminalSlotEquiv r b hb (terminalActualPortEquiv r a fc U b hb ha hex Q Y hsingle hdistinct) (.inr z))=
      terminalSlotEquiv r b hb (terminalActualPortEquiv r a fc U b hb ha hex Q Y hsingle hdistinct)
        (.inr (gramOneLoopRawPairing.val z)):=by
  let E:=terminalActualPortEquiv r a fc U b hb ha hex Q Y hsingle hdistinct
  obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩:=(gramEndpointSlotEquiv 1).surjective z
  have hj : j=0:=Subsingleton.elim _ _
  subst j
  fin_cases t
  · change Q.val (terminalSlotEquiv r b hb E (.inr (gramOutgoingSlot 0 u)))=
      terminalSlotEquiv r b hb E (.inr (gramOneLoopRawPairing.val (gramOutgoingSlot 0 u)))
    rw [terminalSlotEquiv_new_outgoing,gramOneLoopRawPairing_outgoing,terminalSlotEquiv_new_incoming]
    have h:=terminalActualPortMap_mate r a fc U b hb ha hex Q Y hsingle hdistinct (E.symm u)
    change Q.val (terminalBoundarySlot r b hb (n+1) (E.symm u))=
      gramSlot r (gramIncomingSlot (Fin.last n) (E (E.symm u))) at h
    rw [E.apply_symm_apply] at h
    exact h
  · change Q.val (terminalSlotEquiv r b hb E (.inr (gramIncomingSlot 0 u)))=
      terminalSlotEquiv r b hb E (.inr (gramOneLoopRawPairing.val (gramIncomingSlot 0 u)))
    rw [terminalSlotEquiv_new_incoming,gramOneLoopRawPairing_incoming,terminalSlotEquiv_new_outgoing]
    exact terminalActualPortEquiv_reverse_mate r a fc U b hb ha hex Q Y hsingle hdistinct u

noncomputable def terminalActualErasedRaw : RawPairing r n:=
  terminalRestrictedRaw r b hb (terminalActualPortEquiv r a fc U b hb ha hex Q Y hsingle hdistinct) Q
    (terminalActualPortEquiv_local_mates r a fc U b hb ha hex Q Y hsingle hdistinct)

 theorem terminalActualErasedRaw_rebuild :
    terminalRawInsert r b hb (terminalActualPortEquiv r a fc U b hb ha hex Q Y hsingle hdistinct)
      (terminalActualErasedRaw r a fc U b hb ha hex Q Y hsingle hdistinct)=Q:=
  terminalRestrictedRaw_rebuild r b hb _ Q _
end Classification
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `one_walk_clean_slots` -/

section

/-! Literal two-edge clean insertion in ONE open walk. The actual
sorted double-gap layout handles equal gaps and both terminal gaps;
arbitrary retained original factors and their degrees stay literal. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open CompressedLiftGram InitialWrapHermite
variable {F : Type} {n : ℕ}

noncomputable def cleanFactorEquiv (L : FiniteDoubleGap.Layout n) :
    Factor F n ⊕ GramTraceFactor 2 ≃ Factor F (n+2) :=
  (Equiv.sumAssoc F (Fin n × Fin 4) (Fin 2 × Fin 4)).trans
    ((Equiv.sumCongr (Equiv.refl F) (Equiv.sumProdDistrib (Fin n) (Fin 2) (Fin 4)).symm).trans
      (Equiv.sumCongr (Equiv.refl F) (Equiv.prodCongr (FiniteDoubleGap.edgeEquiv L) (Equiv.refl _))))

@[simp] theorem cleanFactorEquiv_source (L : FiniteDoubleGap.Layout n) (f : F) :
    cleanFactorEquiv L (.inl (.inl f))=.inl f := rfl
@[simp] theorem cleanFactorEquiv_old (L : FiniteDoubleGap.Layout n) (e : Fin n) (u : Fin 4) :
    cleanFactorEquiv (F:=F) L (.inl (.inr (e,u)))=.inr (FiniteDoubleGap.edgeEquiv L (.inl e),u) := rfl
@[simp] theorem cleanFactorEquiv_new (L : FiniteDoubleGap.Layout n) (j : Fin 2) (u : Fin 4) :
    cleanFactorEquiv (F:=F) L (.inr (j,u))=.inr (FiniteDoubleGap.edgeEquiv L (.inr j),u) := rfl

 theorem cleanFactorEquiv_degree (r : F → ℕ) (L : FiniteDoubleGap.Layout n)
    (f : Factor F n ⊕ GramTraceFactor 2) :
    degree r (n+2) (cleanFactorEquiv L f)=Sum.elim (degree r n) (fun _=>1) f := by
  cases f with
  | inl f=>cases f <;> rfl
  | inr f=>rfl

noncomputable def cleanSlotEquiv (r : F → ℕ) (L : FiniteDoubleGap.Layout n) :
    GlobalSlots (degree r n) ⊕ GramWickSlot 2 ≃ GlobalSlots (degree r (n+2)) :=
  (Equiv.sumSigmaDistrib (fun f : Factor F n ⊕ GramTraceFactor 2 =>
    Fin (Sum.elim (degree r n) (fun _=>1) f))).symm.trans
      (Equiv.sigmaCongr (cleanFactorEquiv L)
        (fun f=>finCongr (cleanFactorEquiv_degree r L f).symm))

 theorem cleanSlotEquiv_old_factor (r : F → ℕ) (L : FiniteDoubleGap.Layout n)
    (z : GlobalSlots (degree r n)) :
    (cleanSlotEquiv r L (.inl z)).1=cleanFactorEquiv L (.inl z.1) := rfl
 theorem cleanSlotEquiv_new_factor (r : F → ℕ) (L : FiniteDoubleGap.Layout n)
    (z : GramWickSlot 2) :
    (cleanSlotEquiv r L (.inr z)).1=cleanFactorEquiv (F:=F) L (.inr z.1) := rfl
@[simp] theorem cleanSlotEquiv_source (r : F → ℕ) (L : FiniteDoubleGap.Layout n)
    (f : F) (u : Fin (r f)) : cleanSlotEquiv r L (.inl ⟨.inl f,u⟩)=⟨.inl f,u⟩ := rfl

end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `one_walk_clean_raw` -/

section

/-! Full original-color raw clean insertion at two genuine gaps in ONE walk.  The
only fresh symbol is the common two-port permutation; both it and every
old original mate are recoverable from the output in the fixed chart. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open CompressedLiftGram InitialWrapHermite
variable {F : Type} {n : ℕ}

noncomputable def cleanInsertedPerm (r : F → ℕ) (L : FiniteDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) :
    Equiv.Perm (GlobalSlots (degree r (n+2))) :=
  (cleanSlotEquiv r L).symm.trans
    ((Equiv.sumCongr P.val (gramCorePathNewRawPairing side π).val).trans (cleanSlotEquiv r L))

@[simp] theorem cleanInsertedPerm_old (r : F → ℕ) (L : FiniteDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (z : GlobalSlots (degree r n)) :
    cleanInsertedPerm r L side π P (cleanSlotEquiv r L (.inl z))=
      cleanSlotEquiv r L (.inl (P.val z)) := by
  simp only [cleanInsertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]

@[simp] theorem cleanInsertedPerm_new (r : F → ℕ) (L : FiniteDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (z : GramWickSlot 2) :
    cleanInsertedPerm r L side π P (cleanSlotEquiv r L (.inr z))=
      cleanSlotEquiv r L (.inr ((gramCorePathNewRawPairing side π).val z)) := by
  simp only [cleanInsertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr]

noncomputable def cleanRawInsert (r : F → ℕ) (L : FiniteDoubleGap.Layout n)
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

@[simp] theorem cleanRawInsert_old (r : F → ℕ) (L : FiniteDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (z : GlobalSlots (degree r n)) :
    (cleanRawInsert r L side π P).val (cleanSlotEquiv r L (.inl z))=
      cleanSlotEquiv r L (.inl (P.val z)) := cleanInsertedPerm_old r L side π P z

@[simp] theorem cleanRawInsert_new (r : F → ℕ) (L : FiniteDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (z : GramWickSlot 2) :
    (cleanRawInsert r L side π P).val (cleanSlotEquiv r L (.inr z))=
      cleanSlotEquiv r L (.inr ((gramCorePathNewRawPairing side π).val z)) :=
  cleanInsertedPerm_new r L side π P z

theorem cleanRawInsert_old_recover (r : F → ℕ) (L : FiniteDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) (π σ : Equiv.Perm (Fin 2)) (P Q : RawPairing r n)
    (h : cleanRawInsert r L side π P=cleanRawInsert r L side σ Q) : P=Q := by
  apply Wick.Pairing.ext
  intro z
  have he:=congrArg (fun R : RawPairing r (n+2)=>R.val (cleanSlotEquiv r L (.inl z))) h
  rw [cleanRawInsert_old,cleanRawInsert_old] at he
  exact Sum.inl.inj ((cleanSlotEquiv r L).injective he)

theorem cleanRawInsert_orientation_recover (r : F → ℕ) (L : FiniteDoubleGap.Layout n)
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
theorem cleanRawInsert_data_injective (r : F → ℕ) (L : FiniteDoubleGap.Layout n)
    (side : Fin 2 → Fin 2) :
    Function.Injective (fun x : Equiv.Perm (Fin 2) × RawPairing r n=>
      cleanRawInsert r L side x.1 x.2) := by
  rintro ⟨π,P⟩ ⟨σ,Q⟩ h
  exact Prod.ext (cleanRawInsert_orientation_recover r L side π σ P Q h)
    (cleanRawInsert_old_recover r L side π σ P Q h)

end EllipsoidFitting.Graph.StationaryGramSource

end
