import graph.offdiag.gram.core.path_sample_relations
import graph.offdiag.gram.one_edge_loop
import graph.offdiag.gram.fresh.core_source_ports
import graph.stationary.source
import graph.stationary.open_clean_row_fibers
import graph.stationary.open_clean
import graph.offdiag.gram.opened

/-!
# Open

This module collects the following parts, each in its own section:

- `clean_cap_minimum`: The equal-gap two-edge fresh block is an actual leading minimum. Its raw word is literally fresh insertion into the one-edge loop, so the zero deficit is derived from generated minimum transport.
- `clean_generated_kernels`: The pure local version of the OPEN clean insertion. The old/fresh sample split follows from actual raw endpoint mates and a genuine opened root connection; endpoints at gap n are retained literally ra
- `clean_original_slots`: The source-empty open kernel is attached to its literal original Gaussian slots. The eligibility condition is exactly the two-endpoint raw mate condition; it contains no generated sample/kernel premis
-/

/-! ## `clean_cap_minimum` -/

section

/-! The equal-gap two-edge fresh block is an actual leading minimum.
Its raw word is literally fresh insertion into the one-edge loop, so the
zero deficit is derived from generated minimum transport. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

def gramOpenCleanCapSide (j : Fin 2) : Fin 2:=if j=0 then 1 else 0

private theorem fresh_cap_outgoing_zero (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    (gramFreshInsert 0 π gramOneLoopRawPairing).val (gramOutgoingSlot (0 : Fin 2) u)=
      gramIncomingSlot (1 : Fin 2) (π u) := by
  have h:=gramFreshInsert_old 0 π gramOneLoopRawPairing (gramOutgoingSlot (0 : Fin 1) u)
  rw [gramFreshOldSlot_outgoing,gramOneLoopRawPairing_outgoing] at h
  have hin : gramFreshOldSlot 0 π (gramIncomingSlot (0 : Fin 1) u)=gramIncomingSlot (1 : Fin 2) (π u) :=
    gramFreshOldSlot_incoming_last 0 π u
  rw [hin] at h
  exact h

private theorem fresh_cap_incoming_zero (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    (gramFreshInsert 0 π gramOneLoopRawPairing).val (gramIncomingSlot (0 : Fin 2) u)=
      gramOutgoingSlot (1 : Fin 2) (π u) := by
  have h:=gramFreshInsert_new 0 π gramOneLoopRawPairing (gramIncomingSlot (0 : Fin 1) u)
  rw [gramFreshNewSlot_incoming,gramOneLoopRawPairing_incoming,gramFreshNewSlot_outgoing] at h
  exact h

private theorem fresh_cap_outgoing_one (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    (gramFreshInsert 0 π gramOneLoopRawPairing).val (gramOutgoingSlot (1 : Fin 2) u)=
      gramIncomingSlot (0 : Fin 2) (π.symm u) := by
  have h:=gramFreshInsert_new 0 π gramOneLoopRawPairing (gramOutgoingSlot (0 : Fin 1) (π.symm u))
  rw [gramFreshNewSlot_outgoing,gramOneLoopRawPairing_outgoing,gramFreshNewSlot_incoming] at h
  simp only [Equiv.apply_symm_apply] at h
  exact h

private theorem fresh_cap_incoming_one (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    (gramFreshInsert 0 π gramOneLoopRawPairing).val (gramIncomingSlot (1 : Fin 2) u)=
      gramOutgoingSlot (0 : Fin 2) (π.symm u) := by
  have h:=gramFreshInsert_old 0 π gramOneLoopRawPairing (gramIncomingSlot (0 : Fin 1) (π.symm u))
  have hin : gramFreshOldSlot 0 π (gramIncomingSlot (0 : Fin 1) (π.symm u))=gramIncomingSlot (1 : Fin 2) u := by
    have hh:=gramFreshOldSlot_incoming_last 0 π (π.symm u)
    simp only [Equiv.apply_symm_apply] at hh
    exact hh
  rw [hin,gramOneLoopRawPairing_incoming,gramFreshOldSlot_outgoing] at h
  exact h

theorem gramOpenCleanCap_raw_eq_fresh (π : Equiv.Perm (Fin 2)) :
    gramCorePathNewRawPairing gramOpenCleanCapSide π=gramFreshInsert 0 π gramOneLoopRawPairing := by
  apply Wick.Pairing.ext
  intro z
  obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩:=(gramCorePathNewSlotEquiv gramOpenCleanCapSide).surjective z
  rw [gramCorePathNewRawPairing_apply]
  fin_cases j <;> fin_cases t
  · change gramOutgoingSlot (1 : Fin 2) (π u)=
      (gramFreshInsert 0 π gramOneLoopRawPairing).val (gramIncomingSlot (0 : Fin 2) u)
    exact (fresh_cap_incoming_zero π u).symm
  · change gramIncomingSlot (1 : Fin 2) (π u)=
      (gramFreshInsert 0 π gramOneLoopRawPairing).val (gramOutgoingSlot (0 : Fin 2) u)
    exact (fresh_cap_outgoing_zero π u).symm
  · change gramIncomingSlot (0 : Fin 2) (π.symm u)=
      (gramFreshInsert 0 π gramOneLoopRawPairing).val (gramOutgoingSlot (1 : Fin 2) u)
    exact (fresh_cap_outgoing_one π u).symm
  · change gramOutgoingSlot (0 : Fin 2) (π.symm u)=
      (gramFreshInsert 0 π gramOneLoopRawPairing).val (gramIncomingSlot (1 : Fin 2) u)
    exact (fresh_cap_incoming_one π u).symm

noncomputable def gramOpenCleanCapConfiguration (π : Equiv.Perm (Fin 2)) : GramMinimalConfiguration 2 :=
  (gramFreshSingletonConfiguration 0 (π,gramOneLoopMinimalConfiguration)).val

@[simp] theorem gramOpenCleanCapConfiguration_raw (π : Equiv.Perm (Fin 2)) :
    gramMinimalConfigurationRaw (gramOpenCleanCapConfiguration π)=gramCorePathNewRawPairing gramOpenCleanCapSide π :=
  (gramFreshSingletonConfiguration_raw 0 (π,gramOneLoopMinimalConfiguration)).trans
    (gramOpenCleanCap_raw_eq_fresh π).symm

theorem gramOpenCleanCapConfiguration_deficit (π : Equiv.Perm (Fin 2)) :
    gramDimensionDeficit (gramOpenCleanCapConfiguration π).1=0 :=
  (gramFreshSingletonConfiguration_deficit 0 (π,gramOneLoopMinimalConfiguration)).trans gramOneLoop_deficit

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_generated_kernels` -/

section

/-! The pure local version of the OPEN clean insertion. The old/fresh
sample split follows from actual raw endpoint mates and a genuine opened
root connection; endpoints at gap n are retained literally rather than
being silently identified with cyclic gap zero. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite StationaryGramSource
variable {n : ℕ}

noncomputable def gramOpenCleanRawPairing (B : FiniteOpenDoubleGap.Boundary n)
    (π : Equiv.Perm (Fin 2)) (P : GramRawPairing n) : GramRawPairing (n+2) :=
  NoSource.rawEquiv (n+2) (OpenClean.cleanRawInsert NoSource.sourceDegree B.layout B.side π
    ((NoSource.rawEquiv n).symm P))

section Kernels
variable (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing n)
  (hP : OpenClean.CrossMates NoSource.sourceDegree B ((NoSource.rawEquiv n).symm P))

noncomputable def gramOpenCleanOpenedQuotientEquiv :
    Quotient (gramOpenedSampleSetoid (gramOpenCleanRawPairing B π P))≃
      Quotient (gramOpenedSampleSetoid P)⊕Fin 1 := by
  let O:=(NoSource.rawEquiv n).symm P
  let Q:=OpenClean.cleanRawInsert NoSource.sourceDegree B.layout B.side π O
  let E : Quotient (rowSetoid NoSource.sourceDegree NoSource.sourceAttachment n O)≃
      Quotient (gramOpenedSampleSetoid P) := by
    simpa only [O,Equiv.apply_symm_apply] using NoSource.rowQuotientEquiv O
  exact (NoSource.rowQuotientEquiv Q).symm.trans
    ((OpenClean.rowQuotientEquiv NoSource.sourceDegree NoSource.sourceAttachment B π O hP).trans
      (Equiv.sumCongr E (Equiv.refl _)))

include hP in
theorem gramOpenClean_root_connected
    (hr : (gramOpenedSampleSetoid P).r 0 (Fin.last n)) :
    (gramOpenedSampleSetoid (gramOpenCleanRawPairing B π P)).r 0 (Fin.last (n+2)) := by
  let O:=(NoSource.rawEquiv n).symm P
  let Q:=OpenClean.cleanRawInsert NoSource.sourceDegree B.layout B.side π O
  have hold : (rowSetoid NoSource.sourceDegree NoSource.sourceAttachment n O).r
      (.inr 0) (.inr (Fin.last n)) := by
    apply (NoSource.rowSetoid_iff O _ _).mpr
    change (gramOpenedSampleSetoid (NoSource.rawEquiv n O)).r 0 (Fin.last n)
    have hO : NoSource.rawEquiv n O=P := (NoSource.rawEquiv n).apply_symm_apply P
    rw [hO]
    exact hr
  have hnew:=OpenClean.rowSetoid_old_lift NoSource.sourceDegree NoSource.sourceAttachment B π O hP hold
  change (rowSetoid NoSource.sourceDegree NoSource.sourceAttachment (n+2) Q).r
    (.inr (B.oldPosition 0)) (.inr (B.oldPosition (Fin.last n))) at hnew
  rw [B.section_zero,B.section_last] at hnew
  exact (NoSource.rowSetoid_iff Q _ _).mp hnew

include hP in
theorem gramOpenClean_root_connected_iff :
    (gramOpenedSampleSetoid (gramOpenCleanRawPairing B π P)).r 0 (Fin.last (n+2))↔
      (gramOpenedSampleSetoid P).r 0 (Fin.last n) := by
  constructor
  · intro hr
    let O:=(NoSource.rawEquiv n).symm P
    let Q:=OpenClean.cleanRawInsert NoSource.sourceDegree B.layout B.side π O
    have hn : (rowSetoid NoSource.sourceDegree NoSource.sourceAttachment (n+2) Q).r
        (.inr 0) (.inr (Fin.last (n+2))) := (NoSource.rowSetoid_iff Q _ _).mpr hr
    have h0 : OpenClean.rowMap (R:=Empty) B (.inr 0)=.inr 0 := by
      change Sum.inr (B.oldPosition 0)=Sum.inr 0
      rw [B.section_zero]
    have h1 : OpenClean.rowMap (R:=Empty) B (.inr (Fin.last n))=.inr (Fin.last (n+2)) := by
      change Sum.inr (B.oldPosition (Fin.last n))=Sum.inr (Fin.last (n+2))
      rw [B.section_last]
    rw [←h0,←h1] at hn
    have he:=congrArg (OpenClean.rowQuotientEquiv NoSource.sourceDegree NoSource.sourceAttachment B π O hP)
      (Quotient.sound hn)
    rw [OpenClean.rowQuotientEquiv_old,OpenClean.rowQuotientEquiv_old] at he
    have ho : (rowSetoid NoSource.sourceDegree NoSource.sourceAttachment n O).r
        (.inr 0) (.inr (Fin.last n)) := Quotient.exact (Sum.inl.inj he)
    have hh:=(NoSource.rowSetoid_iff O _ _).mp ho
    change (gramOpenedSampleSetoid (NoSource.rawEquiv n O)).r 0 (Fin.last n) at hh
    have hO : NoSource.rawEquiv n O=P := (NoSource.rawEquiv n).apply_symm_apply P
    rw [hO] at hh
    exact hh
  · exact gramOpenClean_root_connected B π P hP

noncomputable def gramOpenCleanSampleQuotientEquiv (hn : 0< n)
    (hr : (gramOpenedSampleSetoid P).r 0 (Fin.last n)) :
    Quotient (gramSampleSetoid (gramOpenCleanRawPairing B π P))≃
      Quotient (gramSampleSetoid P)⊕Fin 1 :=
  (gramOpenedGeneratedSampleQuotientEquiv (gramOpenCleanRawPairing B π P) (by omega)
    (gramOpenClean_root_connected B π P hP hr)).symm.trans
      ((gramOpenCleanOpenedQuotientEquiv B π P hP).trans
        (Equiv.sumCongr (gramOpenedGeneratedSampleQuotientEquiv P hn hr) (Equiv.refl _)))

include hP in
theorem gramOpenClean_sample_card (hn : 0< n)
    (hr : (gramOpenedSampleSetoid P).r 0 (Fin.last n)) :
    Nat.card (Quotient (gramSampleSetoid (gramOpenCleanRawPairing B π P)))=
      Nat.card (Quotient (gramSampleSetoid P))+1 := by
  rw [Nat.card_congr (gramOpenCleanSampleQuotientEquiv B π P hP hn hr),Nat.card_sum]
  simp

noncomputable def gramOpenCleanCoordinateQuotientEquiv :
    Quotient (gramCoordinateSetoid (gramOpenCleanRawPairing B π P))≃
      Quotient (gramCoordinateSetoid P)⊕Fin 2 := by
  let O:=(NoSource.rawEquiv n).symm P
  let Q:=OpenClean.cleanRawInsert NoSource.sourceDegree B.layout B.side π O
  let E : Quotient (circleSetoid NoSource.sourceDegree NoSource.sourceCircle n ⊥ O)≃
      Quotient (gramCoordinateSetoid P) := by
    simpa only [O,Equiv.apply_symm_apply] using NoSource.circleQuotientEquiv O
  exact (NoSource.circleQuotientEquiv Q).symm.trans
    ((OpenClean.circleQuotientEquiv NoSource.sourceDegree NoSource.sourceCircle ⊥ B.layout B.side π O).trans
      (Equiv.sumCongr E (Equiv.refl _)))

theorem gramOpenClean_coordinate_card :
    Nat.card (Quotient (gramCoordinateSetoid (gramOpenCleanRawPairing B π P)))=
      Nat.card (Quotient (gramCoordinateSetoid P))+2 := by
  rw [Nat.card_congr (gramOpenCleanCoordinateQuotientEquiv B π P),Nat.card_sum]
  simp

end Kernels

/-- Deficit invariance is a consequence of the generated kernels and an
actual local raw reconstruction. Both pattern minima are genuine. -/
theorem gramOpenClean_minimal_deficit (B : FiniteOpenDoubleGap.Boundary n)
    (π : Equiv.Perm (Fin 2)) (p : GramWickPattern n) (W : GramPatternPairing p)
    (hmin : gramMinimalPattern W=p) (q : GramWickPattern (n+2)) (V : GramPatternPairing q)
    (hminV : gramMinimalPattern V=q) (hraw : V.val=gramOpenCleanRawPairing B π W.val)
    (hP : OpenClean.CrossMates NoSource.sourceDegree B ((NoSource.rawEquiv n).symm W.val))
    (hn : 0< n) (hr : (gramOpenedSampleSetoid W.val).r 0 (Fin.last n)) :
    gramDimensionDeficit q=gramDimensionDeficit p := by
  have hs:=gramOpenClean_sample_card B π W.val hP hn hr
  have hc:=gramOpenClean_coordinate_card B π W.val
  have hsP : gramSampleSetoid W.val=p.sample:=congrArg GramWickPattern.sample hmin
  have hcP : gramCoordinateSetoid W.val=p.coordinate:=congrArg GramWickPattern.coordinate hmin
  have hsQ : gramSampleSetoid (gramOpenCleanRawPairing B π W.val)=q.sample := by
    rw [←hraw]
    exact congrArg GramWickPattern.sample hminV
  have hcQ : gramCoordinateSetoid (gramOpenCleanRawPairing B π W.val)=q.coordinate := by
    rw [←hraw]
    exact congrArg GramWickPattern.coordinate hminV
  rw [hsP,hsQ] at hs
  rw [hcP,hcQ] at hc
  unfold gramDimensionDeficit
  rw [hs,hc]
  push_cast
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_original_slots` -/

section

/-! The source-empty open kernel is attached to its literal original
Gaussian slots. The eligibility condition is exactly the two-endpoint
raw mate condition; it contains no generated sample/kernel premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite StationaryGramSource
variable {n : ℕ}

noncomputable def gramOpenCleanOriginalSlotEquiv (L : FiniteOpenDoubleGap.Layout n) :
    GramWickSlot n⊕GramWickSlot 2≃GramWickSlot (n+2) :=
  (Equiv.sumCongr (NoSource.slotEquiv n).symm (Equiv.refl _)).trans
    ((OpenClean.cleanSlotEquiv NoSource.sourceDegree L).trans (NoSource.slotEquiv (n+2)))

theorem gramOpenCleanOriginalSlot_old_factor (L : FiniteOpenDoubleGap.Layout n) (z : GramWickSlot n) :
    (gramOpenCleanOriginalSlotEquiv L (.inl z)).1=
      (FiniteOpenDoubleGap.old L z.1.1,z.1.2) := rfl

theorem gramOpenCleanOriginalSlot_new_factor (L : FiniteOpenDoubleGap.Layout n) (z : GramWickSlot 2) :
    (gramOpenCleanOriginalSlotEquiv L (.inr z)).1=
      (FiniteOpenDoubleGap.edgeEquiv L (.inr z.1.1),z.1.2) := rfl

theorem gramOpenCleanRawPairing_old (B : FiniteOpenDoubleGap.Boundary n)
    (π : Equiv.Perm (Fin 2)) (P : GramRawPairing n) (z : GramWickSlot n) :
    (gramOpenCleanRawPairing B π P).val (gramOpenCleanOriginalSlotEquiv B.layout (.inl z))=
      gramOpenCleanOriginalSlotEquiv B.layout (.inl (P.val z)) := by
  let O:=(NoSource.rawEquiv n).symm P
  let Q:=OpenClean.cleanRawInsert NoSource.sourceDegree B.layout B.side π O
  change (NoSource.rawEquiv (n+2) Q).val
    (NoSource.slotEquiv (n+2) (OpenClean.cleanSlotEquiv NoSource.sourceDegree B.layout
      (.inl ((NoSource.slotEquiv n).symm z))))=_
  rw [NoSource.rawEquiv_mate,OpenClean.cleanRawInsert_old]
  change NoSource.slotEquiv (n+2) (OpenClean.cleanSlotEquiv NoSource.sourceDegree B.layout
    (.inl (O.val ((NoSource.slotEquiv n).symm z))))=
      NoSource.slotEquiv (n+2) (OpenClean.cleanSlotEquiv NoSource.sourceDegree B.layout
        (.inl ((NoSource.slotEquiv n).symm (P.val z))))
  apply congrArg (fun w=>NoSource.slotEquiv (n+2)
    (OpenClean.cleanSlotEquiv NoSource.sourceDegree B.layout (.inl w)))
  apply (NoSource.slotEquiv n).injective
  have h:=NoSource.rawEquiv_mate O ((NoSource.slotEquiv n).symm z)
  simpa only [O,Equiv.apply_symm_apply,Equiv.symm_apply_apply] using h.symm

theorem gramOpenCleanRawPairing_new (B : FiniteOpenDoubleGap.Boundary n)
    (π : Equiv.Perm (Fin 2)) (P : GramRawPairing n) (z : GramWickSlot 2) :
    (gramOpenCleanRawPairing B π P).val (gramOpenCleanOriginalSlotEquiv B.layout (.inr z))=
      gramOpenCleanOriginalSlotEquiv B.layout (.inr ((gramCorePathNewRawPairing B.side π).val z)) := by
  let O:=(NoSource.rawEquiv n).symm P
  let Q:=OpenClean.cleanRawInsert NoSource.sourceDegree B.layout B.side π O
  change (NoSource.rawEquiv (n+2) Q).val
    (NoSource.slotEquiv (n+2) (OpenClean.cleanSlotEquiv NoSource.sourceDegree B.layout (.inr z)))=_
  rw [NoSource.rawEquiv_mate,OpenClean.cleanRawInsert_new]
  rfl

@[simp] theorem gramOpenCleanNoSource_endpoint (a : GramSampleEndpoint n) (u : Fin 2) :
    NoSource.slotEquiv n (OpenClean.endpointSlot NoSource.sourceDegree a u)=gramEndpointSlot a u := by
  apply (gramFreshFactorSlotEquiv n).symm.injective
  rfl

/-- Literal crossing at the selected original endpoints is the complete
eligibility condition used by the sample kernel. -/
theorem gramOpenClean_crossMates_iff (B : FiniteOpenDoubleGap.Boundary n) (P : GramRawPairing n) :
    OpenClean.CrossMates NoSource.sourceDegree B ((NoSource.rawEquiv n).symm P)↔
      ∀j u : Fin 2,∃v : Fin 2,
        P.val (gramEndpointSlot (B.endpoint j) u)=gramEndpointSlot (B.endpoint j.rev) v := by
  let O:=(NoSource.rawEquiv n).symm P
  have hm (z : GlobalSlots (degree NoSource.sourceDegree n)) :
      P.val (NoSource.slotEquiv n z)=NoSource.slotEquiv n (O.val z) := by
    simpa only [O,Equiv.apply_symm_apply] using NoSource.rawEquiv_mate O z
  constructor
  · intro h j u
    obtain ⟨v,hv⟩:=h j u
    refine ⟨v,?_⟩
    have hh:=congrArg (NoSource.slotEquiv n) hv
    rw [←hm,gramOpenCleanNoSource_endpoint,gramOpenCleanNoSource_endpoint] at hh
    exact hh
  · intro h j u
    obtain ⟨v,hv⟩:=h j u
    refine ⟨v,?_⟩
    apply (NoSource.slotEquiv n).injective
    rw [←hm,gramOpenCleanNoSource_endpoint,gramOpenCleanNoSource_endpoint]
    exact hv

end EllipsoidFitting.Graph.CompressedLiftGram

end
