import graph.offdiag.schur.endpoint.unbounded_recovery_record
import graph.offdiag.schur.endpoint.decoder_address_bound
import graph.alternating.matching
import Mathlib.Basic.Finite.Sigma

/-!
# Finite recovery

This module collects the following parts, each in its own section:

- `finite_recovery_record`
- `finite_recovery_count`: Cardinal cost of the literal finite recovery record. No count of the infinite unbounded-list record is used.
-/

/-! ## `finite_recovery_record` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder
open InitialWrapHermite MatchingEdges MatchingFiber FiniteIncidence
open MatchingEdges.AlternatingSlots
open Canonical Canonical.QuarticComponent Canonical.WholeComponent
variable {j : ℕ} {l : Fin j → ℕ}

noncomputable local instance (priority := 2000) endpointFiniteRecoverySlotDecidableEq
    (l : Fin j → ℕ) : DecidableEq (Slot l) := fun a b => Classical.propDecidable (a = b)

/-- Actual packet counts are bounded by the genuine finite decoder fuel.
This private proof adds no independent interleaving/control field. -/
private theorem wholeEncode_packet_count_le {X R : Type*} [Fintype X] [Fintype R]
    (D : Data X R) (hD : Covered D) (fuel : ℕ)
    (P : Wick.Pairing (id : X → X)) (K : Finset X) (hA : anchors D ⊆ K)
    (hAP : anchoredRowDomain D P ⊆ K) (hKP : MateClosed P K) :
    (WholeComponent.rowControls (WholeComponent.encode D hD fuel P K hA hAP hKP)).length +
      (WholeComponent.circleLengths (WholeComponent.encode D hD fuel P K hA hAP hKP)).length ≤ fuel := by
  induction fuel generalizing K with
  | zero => simp only [WholeComponent.encode,WholeComponent.rowControls,WholeComponent.circleLengths,List.length_nil,Nat.zero_add,Nat.le_refl]
  | succ fuel ih =>
    by_cases hK : K = Finset.univ
    · simp only [WholeComponent.encode,dite_eq_left hK,WholeComponent.rowControls,WholeComponent.circleLengths,List.length_nil,Nat.zero_add,Nat.zero_le]
    · by_cases hr : D.row (frontier D hD K hA hK).1 = D.row (frontier D hD K hA hK).2
      · have hi := ih (rowClassUpdate D P K (frontier D hD K hA hK).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (rowClassUpdate_mateClosed D P K hKP _)
        simp only [WholeComponent.encode,dite_eq_right hK,dite_eq_left hr,WholeComponent.rowControls,WholeComponent.circleLengths,List.length_cons]
        omega
      · have hi := ih (circleUpdate P D.circle K (frontier D hD K hA hK).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (circleUpdate_mateClosed P D.circle K hKP _)
        simp only [WholeComponent.encode,dite_eq_right hK,dite_eq_right hr,WholeComponent.rowControls,WholeComponent.circleLengths,List.length_cons]
        omega

private theorem final_packet_count_le (P : SchurEndpointRawPairing l) :
    (WholeComponent.rowControls (h2FinalRun P)).length + (WholeComponent.circleLengths (h2FinalRun P)).length ≤
      Fintype.card (Slot l) := by
  exact wholeEncode_packet_count_le (endpointData l P) (endpointData_covered P)
    (Fintype.card (Slot l)) (rawSlotMatching l P) (h2PrefixFromFault P).1
    (h2PrefixFromFault_anchors P) (h2PrefixFromFault_domain P)
    (h2PrefixFromFault_mateClosed P)

private theorem final_address_statistics (P : SchurEndpointRawPairing l) :
    (WholeComponent.rowTargets (h2FinalRun P)).length = ((WholeComponent.rowControls (h2FinalRun P)).map Prod.fst).sum ∧
      (WholeComponent.circleTargets (h2FinalRun P)).length = (WholeComponent.circleLengths (h2FinalRun P)).sum :=
  encode_address_statistics (endpointData l P) (endpointData_covered P)
    (Fintype.card (Slot l)) (rawSlotMatching l P) (h2PrefixFromFault P).1
    (h2PrefixFromFault_anchors P) (h2PrefixFromFault_domain P) (h2PrefixFromFault_mateClosed P)

private theorem prefix_address_sum (L : List (H2RowPacket l))
    (hL : ∀a ∈ L, a.2.1.length = a.1) :
    (h2RowTargets L).length = (L.map Prod.fst).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ha := hL a List.mem_cons_self
    have ht := ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))
    simp only [h2RowTargets,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    exact congrArg₂ (· + ·) ha ht

/-- Seven genuine scalar counters: three packet counts and four target
lengths. Their sum gate is exactly the actual joint address count. -/
noncomputable def endpointQueueIndex (P : SchurEndpointRawPairing l) (A : ℕ)
    (hA : endpointDecoderAddressCount P ≤ A) :
    BoundedQueueIndex (Nat.card (Slot l)) A := by
  let B := Nat.card (Slot l)
  have hp : (h2PrefixFromFault P).2.length ≤ Nat.card (Slot l) := by
    have hh := h2RowPrefix_packet_count_le (faultRows l P) (Fintype.card (Slot l))
      P (faultStart P) (Finset.subset_of_eq (faultStart_domain P).symm)
    change (h2PrefixFromFault P).2.length ≤ Fintype.card (Slot l) at hh
    simpa only [Nat.card_eq_fintype_card] using hh
  have hf : (WholeComponent.rowControls (h2FinalRun P)).length + (WholeComponent.circleLengths (h2FinalRun P)).length ≤
      Nat.card (Slot l) := by
    simpa only [Nat.card_eq_fintype_card] using final_packet_count_le P
  let rb : Fin (B+1) := ⟨(h2PrefixFromFault P).2.length,by omega⟩
  let rf : Fin (B+1) := ⟨(WholeComponent.rowControls (h2FinalRun P)).length,by omega⟩
  let cf : Fin (B+1) := ⟨(WholeComponent.circleLengths (h2FinalRun P)).length,by omega⟩
  have ha := hA
  unfold endpointDecoderAddressCount at ha
  let aA : Fin (A+1) := ⟨(faultClosureWord P).length,by omega⟩
  let aB : Fin (A+1) := ⟨(h2RowTargets (h2PrefixFromFault P).2).length,by omega⟩
  let aR : Fin (A+1) := ⟨(WholeComponent.rowTargets (h2FinalRun P)).length,by omega⟩
  let aC : Fin (A+1) := ⟨(WholeComponent.circleTargets (h2FinalRun P)).length,by omega⟩
  refine ⟨(![rb,rf,cf],![aA,aB,aR,aC]),?_⟩
  simpa only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.sum_univ_zero,Nat.add_zero,Nat.add_assoc] using ha

/-- Complete actual queue values at those counters. Prefix profile sums
use the proved targets.length=continuation law; final sums use checked
WholeComponent address statistics. No queue coherence is postulated. -/
noncomputable def endpointBoundedQueues (P : SchurEndpointRawPairing l) (A : ℕ)
    (hA : endpointDecoderAddressCount P ≤ A) :
    BoundedMixedQueueRecord (Slot l) (Nat.card (Slot l)) A := by
  refine ⟨endpointQueueIndex P A hA,?_⟩
  change MixedQueueRecord (Slot l) (h2PrefixFromFault P).2.length
    (WholeComponent.rowControls (h2FinalRun P)).length (WholeComponent.circleLengths (h2FinalRun P)).length
    (faultClosureWord P).length (h2RowTargets (h2PrefixFromFault P).2).length
    (WholeComponent.rowTargets (h2FinalRun P)).length (WholeComponent.circleTargets (h2FinalRun P)).length
  have hp := prefix_address_sum (h2PrefixFromFault P).2
    (h2PrefixFromFault_packet_targets_length P)
  have hf := final_address_statistics P
  exact (⟨faultClosureWord P,rfl⟩,
    ((⟨(h2PrefixFromFault P).2.map Prod.fst,by simp only [List.length_map],hp.symm⟩,
       (⟨(h2PrefixFromFault P).2.map (fun a => a.2.2),by simp only [List.length_map]⟩,
         ⟨h2RowTargets (h2PrefixFromFault P).2,rfl⟩)),
     ((⟨(WholeComponent.rowControls (h2FinalRun P)).map Prod.fst,by simp only [List.length_map],hf.1.symm⟩,
        (⟨(WholeComponent.rowControls (h2FinalRun P)).map Prod.snd,by simp only [List.length_map]⟩,
          ⟨WholeComponent.rowTargets (h2FinalRun P),rfl⟩)),
       (⟨WholeComponent.circleLengths (h2FinalRun P),rfl,hf.2.symm⟩,
         ⟨WholeComponent.circleTargets (h2FinalRun P),rfl⟩))))

abbrev EndpointFaultMask (l : Fin j → ℕ) (t : ℕ) :=
  {E : Finset (Row l) // E.card ≤ 20*t}

abbrev EndpointFiniteRecoveryRecord (l : Fin j → ℕ) (t A : ℕ) :=
  ΣE : EndpointFaultMask l t,
    EndpointAnchorRecord l t × ((EndpointFaultSlot l E.val → Slot l) ×
      BoundedMixedQueueRecord (Slot l) (Nat.card (Slot l)) A)

noncomputable instance endpointFiniteRecoveryRecordFinite (l : Fin j → ℕ) (t A : ℕ) :
    Finite (EndpointFiniteRecoveryRecord l t A) := by
  let : Finite (EndpointAnchorRecord l t) := by
    unfold EndpointAnchorRecord EndpointAnchorMask EndpointAnchorData
    infer_instance
  let : Finite (BoundedMixedQueueRecord (Slot l) (Nat.card (Slot l)) A) := by
    unfold BoundedMixedQueueRecord MixedQueueRecord EnteredPacketRecord
    infer_instance
  unfold EndpointFiniteRecoveryRecord EndpointFaultMask
  infer_instance

/-- The count cap is a literal computed selector. The final actual
centered wrapper discharges it by the proved numerical/deficit theorem. -/
abbrev EndpointBoundedRecoveryFamily (l : Fin j → ℕ) (S : Finset (Fin j))
    (d m t A : ℕ) :=
  {P : EndpointReducedNumericalFamily l S d m t // endpointDecoderAddressCount P.val ≤ A}

noncomputable def endpointFiniteRecoveryEncode (l : Fin j → ℕ)
    (S : Finset (Fin j)) (d m t A : ℕ)
    (P : EndpointBoundedRecoveryFamily l S d m t A) :
    EndpointFiniteRecoveryRecord l t A :=
  ⟨⟨faultRows l P.val.val,
      faultRows_card_le_nat_layer P.val.val S (Classical.choice P.val.property.1)
        t P.val.property.2.2⟩,
    (endpointAnchorEncode P.val.val S (Classical.choice P.val.property.1) t P.val.property.2.2,
      ((fun z => P.val.val.val z.val), endpointBoundedQueues P.val.val A P.property))⟩

/-- Again this is only a computed observer, not an extra encoded mate map. -/
noncomputable def endpointFiniteRecoveryMateView (l : Fin j → ℕ) (t A : ℕ)
    (R : EndpointFiniteRecoveryRecord l t A) (z : Slot l) : Option (Slot l) :=
  if h : slotRow l z ∈ R.1.val then some (R.2.2.1 ⟨z,h⟩) else none

private theorem unbounded_record_ext (l : Fin j → ℕ) (t : ℕ)
    (R Q : EndpointUnboundedRecoveryRecord l t)
    (hm : R.1 = Q.1) (hs : R.2.1 = Q.2.1)
    (hv : ∀z, endpointUnboundedRecoveryMateView l t R z = endpointUnboundedRecoveryMateView l t Q z)
    (hw : R.2.2.2.1 = Q.2.2.2.1)
    (hp : R.2.2.2.2.1 = Q.2.2.2.2.1)
    (hf : R.2.2.2.2.2 = Q.2.2.2.2.2) : R = Q := by
  rcases R with ⟨E,s,f,w,p,r⟩
  rcases Q with ⟨F,s',g,w',p',r'⟩
  change E = F at hm
  subst F
  apply congrArg (fun D : EndpointUnboundedRecoveryData l t E =>
    (⟨E,D⟩ : EndpointUnboundedRecoveryRecord l t))
  refine Prod.ext hs (Prod.ext ?_ (Prod.ext hw (Prod.ext hp hf)))
  funext z
  have h := hv z.val
  have hz : slotRow l z.val ∈ E := z.property
  dsimp only [endpointUnboundedRecoveryMateView] at h
  split_ifs at h
  simp_all

private theorem h2_packets_ext (L M : List (H2RowPacket l))
    (hL : ∀a ∈ L, a.2.1.length = a.1) (hM : ∀a ∈ M, a.2.1.length = a.1)
    (hn : L.map Prod.fst = M.map Prod.fst)
    (hb : L.map (fun a => a.2.2) = M.map (fun a => a.2.2))
    (ht : h2RowTargets L = h2RowTargets M) : L = M := by
  induction L generalizing M with
  | nil => cases M with
    | nil => rfl
    | cons b M => cases hn
  | cons a L ih => cases M with
    | nil => cases hn
    | cons b M =>
      have hn := List.cons.inj hn
      have hb := List.cons.inj hb
      have ha := hL a List.mem_cons_self
      have hc := hM b List.mem_cons_self
      change a.2.1 ++ h2RowTargets L = b.2.1 ++ h2RowTargets M at ht
      have hh := List.append_inj ht (ha.trans (hn.1.trans hc.symm))
      exact congrArg₂ List.cons (Prod.ext hn.1 (Prod.ext hh.1 hb.1))
        (ih M (fun x hx => hL x (List.mem_cons_of_mem _ hx))
          (fun x hx => hM x (List.mem_cons_of_mem _ hx)) hn.2 hb.2 hh.2)

private theorem row_controls_ext (L M : List (ℕ × Fin 2))
    (hn : L.map Prod.fst = M.map Prod.fst) (hb : L.map Prod.snd = M.map Prod.snd) : L = M := by
  induction L generalizing M with
  | nil => cases M with
    | nil => rfl
    | cons b M => cases hn
  | cons a L ih => cases M with
    | nil => cases hn
    | cons b M =>
      have hn := List.cons.inj hn
      have hb := List.cons.inj hb
      exact congrArg₂ List.cons (Prod.ext hn.1 hb.1) (ih M hn.2 hb.2)

/-- Equality of the REAL finite codes recovers the unbounded original
recovery WholeComponent.record. No decoder, normalization oracle or queue inverse is an input. -/
theorem endpointFiniteRecoveryEncode_record_recovery (l : Fin j → ℕ)
    (S : Finset (Fin j)) (d m t A : ℕ)
    (P G : EndpointBoundedRecoveryFamily l S d m t A)
    (h : endpointFiniteRecoveryEncode l S d m t A P = endpointFiniteRecoveryEncode l S d m t A G) :
    endpointUnboundedRecoveryEncode l S d m t P.val =
      endpointUnboundedRecoveryEncode l S d m t G.val := by
  have hm : faultRows l P.val.val = faultRows l G.val.val :=
    congrArg (fun R : EndpointFiniteRecoveryRecord l t A => R.1.val) h
  have hs :
      endpointAnchorEncode P.val.val S (Classical.choice P.val.property.1) t P.val.property.2.2 =
        endpointAnchorEncode G.val.val S (Classical.choice G.val.property.1) t G.val.property.2.2 :=
    congrArg (fun R : EndpointFiniteRecoveryRecord l t A => R.2.1) h
  have hv : ∀z,
      endpointUnboundedRecoveryMateView l t (endpointUnboundedRecoveryEncode l S d m t P.val) z =
        endpointUnboundedRecoveryMateView l t (endpointUnboundedRecoveryEncode l S d m t G.val) z := by
    intro z
    exact congrArg (fun R : EndpointFiniteRecoveryRecord l t A => endpointFiniteRecoveryMateView l t A R z) h
  have hw : faultClosureWord P.val.val = faultClosureWord G.val.val :=
    congrArg (fun R : EndpointFiniteRecoveryRecord l t A => let q := R.2.2.2.2; q.1.val) h
  have hpn : (h2PrefixFromFault P.val.val).2.map Prod.fst = (h2PrefixFromFault G.val.val).2.map Prod.fst :=
    congrArg (fun R : EndpointFiniteRecoveryRecord l t A => let q := R.2.2.2.2; q.2.1.1.val) h
  have hpb : (h2PrefixFromFault P.val.val).2.map (fun a => a.2.2) =
      (h2PrefixFromFault G.val.val).2.map (fun a => a.2.2) :=
    congrArg (fun R : EndpointFiniteRecoveryRecord l t A => let q := R.2.2.2.2; q.2.1.2.1.val) h
  have hpt : h2RowTargets (h2PrefixFromFault P.val.val).2 = h2RowTargets (h2PrefixFromFault G.val.val).2 :=
    congrArg (fun R : EndpointFiniteRecoveryRecord l t A => let q := R.2.2.2.2; q.2.1.2.2.val) h
  have hp := h2_packets_ext _ _ (h2PrefixFromFault_packet_targets_length P.val.val)
    (h2PrefixFromFault_packet_targets_length G.val.val) hpn hpb hpt
  have hrn : (WholeComponent.rowControls (h2FinalRun P.val.val)).map Prod.fst =
      (WholeComponent.rowControls (h2FinalRun G.val.val)).map Prod.fst :=
    congrArg (fun R : EndpointFiniteRecoveryRecord l t A => let q := R.2.2.2.2; q.2.2.1.1.val) h
  have hrb : (WholeComponent.rowControls (h2FinalRun P.val.val)).map Prod.snd =
      (WholeComponent.rowControls (h2FinalRun G.val.val)).map Prod.snd :=
    congrArg (fun R : EndpointFiniteRecoveryRecord l t A => let q := R.2.2.2.2; q.2.2.1.2.1.val) h
  have hrt : WholeComponent.rowTargets (h2FinalRun P.val.val) = WholeComponent.rowTargets (h2FinalRun G.val.val) :=
    congrArg (fun R : EndpointFiniteRecoveryRecord l t A => let q := R.2.2.2.2; q.2.2.1.2.2.val) h
  have hcn : WholeComponent.circleLengths (h2FinalRun P.val.val) = WholeComponent.circleLengths (h2FinalRun G.val.val) :=
    congrArg (fun R : EndpointFiniteRecoveryRecord l t A => let q := R.2.2.2.2; q.2.2.2.1.val) h
  have hct : WholeComponent.circleTargets (h2FinalRun P.val.val) = WholeComponent.circleTargets (h2FinalRun G.val.val) :=
    congrArg (fun R : EndpointFiniteRecoveryRecord l t A => let q := R.2.2.2.2; q.2.2.2.2.val) h
  have hf : WholeComponent.record (h2FinalRun P.val.val) = WholeComponent.record (h2FinalRun G.val.val) :=
    Prod.ext (row_controls_ext _ _ hrn hrb) (Prod.ext hrt (Prod.ext hcn hct))
  exact unbounded_record_ext l t _ _ hm hs hv hw hp hf

theorem endpointFiniteRecoveryEncode_injective (l : Fin j → ℕ)
    (S : Finset (Fin j)) (d m t A : ℕ) :
    Function.Injective (endpointFiniteRecoveryEncode l S d m t A) := by
  intro P G h
  apply Subtype.ext
  exact endpointUnboundedRecoveryEncode_injective l S d m t
    (endpointFiniteRecoveryEncode_record_recovery l S d m t A P G h)

/-- The actual centered reduced layer keeps all original selectors; the
finite joint-cap premise is discharged from these SAME original objects. -/
abbrev EndpointCenteredRecoveryFamily (l : Fin j → ℕ) (S : Finset (Fin j))
    (d m q u : ℕ) :=
  {P : EndpointReducedNumericalFamily l S d m (2*u) //
    EverySchurEndpointGroupCrosses P.val ∧
      MultiWalkSource.AllNoLeading (endpointSourceDegree j) l (multiWalkRawEquiv l P.val) ∧
        endpointSectorTraceDeficit P.val S = (q : ℤ)+(u : ℤ)}

noncomputable def endpointCenteredRecoveryInclusion (l : Fin j → ℕ)
    (S : Finset (Fin j)) (d m q u : ℕ) (hj : 0 < j) (hjq : j = 2*q)
    (P : EndpointCenteredRecoveryFamily l S d m q u) :
    EndpointBoundedRecoveryFamily l S d m (2*u) (j+82*u) :=
  ⟨P.val,endpointDecoderAddressCount_le_half_order_surplus P.val.val S
    (Classical.choice P.val.property.1) P.val.property.2.1 P.property.2.1
    hj P.property.1 q u hjq P.property.2.2⟩

noncomputable def endpointCenteredFiniteRecoveryEncode (l : Fin j → ℕ)
    (S : Finset (Fin j)) (d m q u : ℕ) (hj : 0 < j) (hjq : j = 2*q) :
    EndpointCenteredRecoveryFamily l S d m q u → EndpointFiniteRecoveryRecord l (2*u) (j+82*u) :=
  fun P => endpointFiniteRecoveryEncode l S d m (2*u) (j+82*u)
    (endpointCenteredRecoveryInclusion l S d m q u hj hjq P)

theorem endpointCenteredFiniteRecoveryEncode_injective (l : Fin j → ℕ)
    (S : Finset (Fin j)) (d m q u : ℕ) (hj : 0 < j) (hjq : j = 2*q) :
    Function.Injective (endpointCenteredFiniteRecoveryEncode l S d m q u hj hjq) := by
  intro P G h
  have hi := endpointFiniteRecoveryEncode_injective l S d m (2*u) (j+82*u) h
  apply Subtype.ext
  exact congrArg (fun R : EndpointBoundedRecoveryFamily l S d m (2*u) (j+82*u) => R.val) hi

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder

end

/-! ## `finite_recovery_count` -/

section

/-! Cardinal cost of the literal finite recovery record. No count of
the infinite unbounded-list record is used. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder
open InitialWrapHermite MatchingEdges MatchingFiber FiniteIncidence
open MatchingEdges.AlternatingSlots Canonical
variable {j : ℕ} {l : Fin j → ℕ}

theorem endpointFaultMask_card_le (l : Fin j → ℕ) (t : ℕ) :
    Nat.card (EndpointFaultMask l t) ≤ 2^((∑b,l b)+j) := by
  have hi := Nat.card_le_card_of_injective
    (Subtype.val : EndpointFaultMask l t → Finset (Row l)) Subtype.val_injective
  have hc : Nat.card (Finset (Row l)) = 2^((∑b,l b)+j) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_finset,←Nat.card_eq_fintype_card,row_card]
  exact hi.trans_eq hc

theorem endpointFiniteRecoveryRecord_card_le (l : Fin j → ℕ) (hj : 0 < j) (t A : ℕ) :
    Nat.card (EndpointFiniteRecoveryRecord l t A) ≤
      (2^((∑b,l b)+j)*(32*j)^j) *
        ((((4*((∑b,l b)+j)+1)^3*(A+1)^4)*2^(A+5*(4*((∑b,l b)+j))))) *
          (4*((∑b,l b)+j))^(120*t+A) := by
  let N := (∑b,l b)+j
  let K := 4*N
  let C := ((K+1)^3*(A+1)^4)*2^(A+5*K)
  have hK : 1 ≤ Nat.card (Slot l) := by rw [slot_card]; omega
  let : Fintype (EndpointFaultMask l t) := Fintype.ofFinite _
  let : Finite (EndpointAnchorRecord l t) := by
    unfold EndpointAnchorRecord EndpointAnchorMask EndpointAnchorData
    infer_instance
  let : Finite (BoundedMixedQueueRecord (Slot l) (Nat.card (Slot l)) A) := by
    unfold BoundedMixedQueueRecord MixedQueueRecord EnteredPacketRecord
    infer_instance
  have hf (E : EndpointFaultMask l t) :
      Nat.card (EndpointAnchorRecord l t × ((EndpointFaultSlot l E.val → Slot l) ×
        BoundedMixedQueueRecord (Slot l) (Nat.card (Slot l)) A)) ≤
      (32*j)^j*C*K^(120*t+A) := by
    have hm : Nat.card (EndpointFaultSlot l E.val → Slot l) ≤ K^(80*t) := by
      rw [Nat.card_fun,endpointRowsSlot_card,slot_card]
      exact Nat.pow_le_pow_right (by omega) (by have hh:=E.property; omega)
    have hkcard : Nat.card (Slot l)=K := by dsimp [K,N]; exact slot_card l
    have hq0 := boundedMixedQueueRecord_card_le (X:=Slot l) (Nat.card (Slot l)) A hK
    have hq : Nat.card (BoundedMixedQueueRecord (Slot l) (Nat.card (Slot l)) A) ≤ C*K^A := by
      calc
        _ ≤ (((Nat.card (Slot l)+1)^3*(A+1)^4)*
            2^(A+5*Nat.card (Slot l)))*Nat.card (Slot l)^A := hq0
        _ = C*K^A := by rw [hkcard]
    rw [Nat.card_prod,Nat.card_prod]
    calc
      _ ≤ ((32*j)^j*K^(40*t))*(K^(80*t)*(C*K^A)) :=
        Nat.mul_le_mul (endpointAnchorRecord_card_le l hj t) (Nat.mul_le_mul hm hq)
      _ = (32*j)^j*C*(K^(40*t)*K^(80*t)*K^A) := by ring
      _ = _ := by
        rw [←pow_add,←pow_add,show 40*t+80*t+A=120*t+A by omega]
  change Nat.card (ΣE : EndpointFaultMask l t,
    EndpointAnchorRecord l t × ((EndpointFaultSlot l E.val → Slot l) ×
      BoundedMixedQueueRecord (Slot l) (Nat.card (Slot l)) A)) ≤ _
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑_E : EndpointFaultMask l t, (32*j)^j*C*K^(120*t+A) :=
      Finset.sum_le_sum (fun E _ => hf E)
    _ = Nat.card (EndpointFaultMask l t)*((32*j)^j*C*K^(120*t+A)) := by simp
    _ ≤ 2^N*((32*j)^j*C*K^(120*t+A)) :=
      Nat.mul_le_mul_right _ (endpointFaultMask_card_le l t)
    _ = _ := by dsimp [C,K,N]; ring

/-- At a genuine half-order surplus layer the explicit record bound has
only j baseline slot addresses. Every other slot exponent is defect-funded. -/
theorem endpointFiniteRecoveryRecord_card_le_surplus
    (l : Fin j → ℕ) (hj : 0 < j) (u : ℕ)
    (hu : u ≤ 4*((∑b,l b)+j)) :
    Nat.card (EndpointFiniteRecoveryRecord l (2*u) (j+82*u)) ≤
      2^(399*((∑b,l b)+j))*(32*j)^j*(4*((∑b,l b)+j))^(j+322*u) := by
  let N := (∑b,l b)+j
  let K := 4*N
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hA : j+82*u ≤ 329*N := by dsimp [N] at *; omega
  have hc := mixedQueue_control_le N (j+82*u) hN hA
  have hr := endpointFiniteRecoveryRecord_card_le l hj (2*u) (j+82*u)
  change Nat.card (EndpointFiniteRecoveryRecord l (2*u) (j+82*u)) ≤
    (2^N*(32*j)^j)*((((4*N+1)^3*(j+82*u+1)^4)*2^(j+82*u+5*(4*N))))*
      K^(120*(2*u)+(j+82*u)) at hr
  calc
    _ ≤ (2^N*(32*j)^j)*2^(398*N)*K^(120*(2*u)+(j+82*u)) :=
      hr.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc))
    _ = _ := by
      have he : 120*(2*u)+(j+82*u)=j+322*u := by omega
      rw [he]
      have hp : 2^N*2^(398*N)=2^(399*N) := by rw [←pow_add]; congr 1; omega
      dsimp [K,N] at hp ⊢
      calc
        _ = (2^((∑b,l b)+j)*2^(398*((∑b,l b)+j)))*(32*j)^j*
            (4*((∑b,l b)+j))^(j+322*u) := by ring
        _ = _ := by rw [hp]

/-- Actual centered/nonsingleton/noLeading layer: injectivity is proved
from the literal finite code and all counter caps are derived. -/
theorem endpointCenteredRecoveryFamily_card_le
    (l : Fin j → ℕ) (S : Finset (Fin j)) (d m q u : ℕ)
    (hj : 0 < j) (hjq : j=2*q) :
    Nat.card (EndpointCenteredRecoveryFamily l S d m q u) ≤
      2^(399*((∑b,l b)+j))*(32*j)^j*(4*((∑b,l b)+j))^(j+322*u) := by
  classical
  by_cases hF : Nonempty (EndpointCenteredRecoveryFamily l S d m q u)
  · let P := Classical.choice hF
    have hu := endpointSurplus_le_four_size P.val.val S hj q u P.property.2.2
    have hi := Nat.card_le_card_of_injective
      (endpointCenteredFiniteRecoveryEncode l S d m q u hj hjq)
      (endpointCenteredFiniteRecoveryEncode_injective l S d m q u hj hjq)
    exact hi.trans (endpointFiniteRecoveryRecord_card_le_surplus l hj u hu)
  · let : IsEmpty (EndpointCenteredRecoveryFamily l S d m q u) :=
      not_nonempty_iff.mp hF
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- The true raw numerical-support layer, without a supplied slack or
record-size bound. All other selectors refer to this SAME original P. -/
abbrev EndpointCenteredReducedLayer (l : Fin j → ℕ) (S : Finset (Fin j))
    (d m q u : ℕ) :=
  {P : SchurEndpointRawPairing l // Nonempty (NumericSectorLabels P S d m) ∧
    physicalNoSingletonRows l P ∧ EverySchurEndpointGroupCrosses P ∧
      MultiWalkSource.AllNoLeading (endpointSourceDegree j) l (multiWalkRawEquiv l P) ∧
        endpointSectorTraceDeficit P S=(q : ℤ)+(u : ℤ)}

noncomputable def endpointCenteredReducedLayerInclusion
    (l : Fin j → ℕ) (S : Finset (Fin j)) (d m q u : ℕ)
    (hj : 0 < j) (hjq : j=2*q)
    (P : EndpointCenteredReducedLayer l S d m q u) :
    EndpointCenteredRecoveryFamily l S d m q u := by
  let X := Classical.choice P.property.1
  have ht : endpointPairSlack l P.val ≤ ((2*u : ℕ) : ℤ) := by
    have hc := endpointSectorTraceDeficit_twice_ge_blocks_add_pairSlack
      hj l P.val X.samples X.gram X.root X.preserving X.gram_distinct P.property.2.2.1 S
    have hjZ : (j : ℤ)=2*(q : ℤ) := by exact_mod_cast hjq
    have hΔ := P.property.2.2.2.2
    push_cast
    omega
  exact ⟨⟨P.val,P.property.1,P.property.2.1,ht⟩,
    P.property.2.2.1,P.property.2.2.2.1,P.property.2.2.2.2⟩

/-- Sharp in the baseline half-order exponent; every surplus address is
funded by the actual same-terminal integer deficit. The finite record
contains no colors, normalization histories, or recovery oracle fields. -/
theorem endpointCenteredReducedLayer_card_le
    (l : Fin j → ℕ) (S : Finset (Fin j)) (d m q u : ℕ)
    (hj : 0 < j) (hjq : j=2*q) :
    Nat.card (EndpointCenteredReducedLayer l S d m q u) ≤
      2^(399*((∑b,l b)+j))*(32*j)^j*(4*((∑b,l b)+j))^(j+322*u) := by
  have hinj : Function.Injective (endpointCenteredReducedLayerInclusion l S d m q u hj hjq) := by
    intro P G h
    apply Subtype.ext
    exact congrArg (fun R : EndpointCenteredRecoveryFamily l S d m q u => R.val.val) h
  exact (Nat.card_le_card_of_injective _ hinj).trans
    (endpointCenteredRecoveryFamily_card_le l S d m q u hj hjq)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder

end
