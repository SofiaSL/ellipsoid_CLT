import graph.offdiag.schur.endpoint.singleton_circle_sharp
import graph.offdiag.schur.endpoint.interior_singleton_crossing
import graph.vertical.root.pair.single.edge_mate_exclusion
import graph.offdiag.schur.endpoint.normal_factor_matching
import graph.offdiag.schur.endpoint.reduced_terminal_bound
import graph.offdiag.schur.endpoint.unbounded_recovery_record
import graph.alternating.matching_whole_component_recovery

/-!
# Decoder address bound

This module collects the following parts, each in its own section:

- `no_leading_no_loop`: The actual no-leading selector excludes the native full one-edge loop. Its closed interval raw is LITERALLY the one-edge same-port matching, with one generated sample class and two coordinate classes.
- `centered_reduced_resources`: Normal original H2 mates in the genuine partially centered family must belong to distinct copies. This does not assert cross-copy escaping for arbitrary mates: the normal-factor companion law is essen
- `decoder_address_bound`
-/

/-! ## `no_leading_no_loop` -/

section

/-! The actual no-leading selector excludes the native full one-edge loop.
Its closed interval raw is LITERALLY the one-edge same-port matching, with
one generated sample class and two coordinate classes. No external circle
chart, numerical injection or unproved family reduction is required. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite CompressedLiftGram StationaryGramSource.LeadingInterval
variable {F I : Type} [Fintype I]

/-- The literal four local slots survive the true length-one cast. -/
theorem singleEdgeLocalSlot_lengthCast {n : ℕ} (e : Fin n) (u t : Fin 2) :
    gramWickSlotLengthCast (singleEdgeSite_length e) (singleEdgeLocalSlot e u t) =
      gramEndpointSlot ((0 : Fin 1),t) u := by
  have hf : (gramWickSlotLengthCast (singleEdgeSite_length e) (singleEdgeLocalSlot e u t)).1 =
      (gramEndpointSlot ((0 : Fin 1),t) u).1 := by
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · rw [gramWickSlotLengthCast_port]
      fin_cases u <;> fin_cases t <;> rfl
  exact Sigma.ext hf (heq_of_eq (Subsingleton.elim _ _))

omit [Fintype I] in
/-- Full same-port selfmates identify the ACTUAL local raw with the
canonical one-edge loop. A merely closed arbitrary raw is not substituted. -/
theorem singleEdge_intrinsicLeading_of_selfmates (r : F → ℕ) (l : I → ℕ)
    (P : RawPairing r l) (a : Edge l)
    (hm : ∀u t : Fin 2,P.val (gramSlot r l a u t)=gramSlot r l a u t.rev) :
    StationaryGramSource.IntrinsicLeading.Leading (OpenClean.retainedDegree r l a.1)
      (singleEdgeSite a.2) (OpenClean.selfRaw r l a.1 P) := by
  let rp := OpenClean.retainedDegree r l a.1
  let J := singleEdgeSite a.2
  let S := OpenClean.selfRaw r l a.1 P
  let hc := singleEdge_closed_of_selfmates r l P a hm
  let Q := StationaryGramSource.LeadingInterval.raw rp J S hc
  let H : GramWickSlot J.length → GlobalSlots (MultiWalkSource.degree r l) := fun z =>
    OpenClean.selfSlots r l a.1 (StationaryGramSource.LeadingInterval.slot rp J z)
  have hHi : Function.Injective H := by
    intro z w he
    apply StationaryGramSource.LeadingInterval.slot_injective rp J
    exact (OpenClean.selfSlots r l a.1).injective he
  have hH (z : GramWickSlot J.length) : H (Q.val z)=P.val (H z) := by
    have hh := congrArg (OpenClean.selfSlots r l a.1)
      (StationaryGramSource.LeadingInterval.raw_original rp J S hc z)
    exact hh.trans (OpenClean.selfSlots_mate r l a.1 P
      (StationaryGramSource.LeadingInterval.slot rp J z)).symm
  have hHL (u t : Fin 2) : H (singleEdgeLocalSlot a.2 u t)=gramSlot r l a u t :=
    (OpenClean.selfSlots_interval r l a.1 J (singleEdgeLocalSlot a.2 u t)).trans
      (singleEdgeLocalSlot_eval r l a u t)
  have hmQ (u t : Fin 2) : Q.val (singleEdgeLocalSlot a.2 u t)=singleEdgeLocalSlot a.2 u t.rev := by
    apply hHi
    rw [hH,hHL,hHL,hm]
  let Q1 := gramRawLengthCast (singleEdgeSite_length a.2) Q
  have hQ1 (u t : Fin 2) : Q1.val (gramEndpointSlot ((0 : Fin 1),t) u)=
      gramEndpointSlot ((0 : Fin 1),t.rev) u := by
    change (gramRawLengthCast (singleEdgeSite_length a.2) Q).val
      (gramEndpointSlot ((0 : Fin 1),t) u)=gramEndpointSlot ((0 : Fin 1),t.rev) u
    rw [←singleEdgeLocalSlot_lengthCast a.2 u t,gramRawLengthCast_mate,hmQ,
      singleEdgeLocalSlot_lengthCast]
  have hloop (u t : Fin 2) : gramOneLoopRawPairing.val (gramEndpointSlot ((0 : Fin 1),t) u)=
      gramEndpointSlot ((0 : Fin 1),t.rev) u := by
    fin_cases t
    · change gramOneLoopRawPairing.val (gramOutgoingSlot (0 : Fin 1) u)=gramIncomingSlot 0 u
      exact gramOneLoopRawPairing_outgoing u
    · change gramOneLoopRawPairing.val (gramIncomingSlot (0 : Fin 1) u)=gramOutgoingSlot 0 u
      exact gramOneLoopRawPairing_incoming u
  have heq : Q1=gramOneLoopRawPairing := by
    apply Wick.Pairing.ext
    intro z
    obtain ⟨⟨⟨e,t⟩,u⟩,rfl⟩ := (gramEndpointSlotEquiv 1).surjective z
    have he : e=(0 : Fin 1) := Subsingleton.elim _ _
    subst e
    exact (hQ1 u t).trans (hloop u t).symm
  refine ⟨hc,?_⟩
  change StationaryGramSource.IntrinsicLeading.rawDeficit Q=0
  have hz : StationaryGramSource.IntrinsicLeading.rawDeficit gramOneLoopRawPairing=0 := by
    unfold StationaryGramSource.IntrinsicLeading.rawDeficit
    rw [gramOneLoopGenerated_sample_card,gramOneLoopGenerated_coordinate_card]
    norm_num
  exact (StationaryGramSource.IntrinsicLeading.rawDeficit_lengthCast
    (singleEdgeSite_length a.2) Q).symm.trans
      ((congrArg StationaryGramSource.IntrinsicLeading.rawDeficit heq).trans hz)

end EllipsoidFitting.Graph.MultiWalkSource

namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite StationaryGramSource.LeadingInterval
variable {j d m : ℕ} {l : Fin j → ℕ}

/-- The actual original no-leading domain excludes native one-edge loops.
All original H2 colors, numerical samples and projector sectors are retained. -/
theorem endpoint_noLeading_no_original_loop (P : SchurEndpointRawPairing l)
    (hn : MultiWalkSource.AllNoLeading (endpointSourceDegree j) l (multiWalkRawEquiv l P)) :
    ∀a,¬endpointGramInternalLoop l P a := by
  intro a hloop
  let Q := multiWalkRawEquiv l P
  have hm (u t : Fin 2) : Q.val (MultiWalkSource.gramSlot (endpointSourceDegree j) l a u t)=
      MultiWalkSource.gramSlot (endpointSourceDegree j) l a u t.rev := by
    have hh := multiWalkRawEquiv_mate l P (gramSlot l a.1 a.2 u t)
    rw [multiWalkSlotEquiv_gramSlot,hloop u t,multiWalkSlotEquiv_gramSlot] at hh
    exact hh
  have hl := MultiWalkSource.singleEdge_intrinsicLeading_of_selfmates
    (endpointSourceDegree j) l Q a hm
  have hno : StationaryGramSource.IntrinsicLeading.NoLeading
      (MultiWalkSource.OpenClean.retainedDegree (endpointSourceDegree j) l a.1)
      (MultiWalkSource.OpenClean.selfRaw (endpointSourceDegree j) l a.1 Q) := hn a.1
  exact hno (singleEdgeSite a.2) hl

/-- The sharp native singleton resource applies to the GENUINE actual
no-leading selector, with no extra hidden no-loop filter. -/
theorem endpointSingletonCircleClasses_card_le_twenty_slack_of_noLeading
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j)) (X : NumericSectorLabels P S d m)
    (hn : MultiWalkSource.AllNoLeading (endpointSourceDegree j) l (multiWalkRawEquiv l P)) :
    ((quotientSingletonClasses (sectorCircleSetoid P S)).card : ℤ) ≤
      20*endpointPairSlack l P :=
  endpointSingletonCircleClasses_card_le_twenty_slack_sharp P S X
    (endpoint_noLeading_no_original_loop P hn)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `centered_reduced_resources` -/

section

/-! Normal original H2 mates in the genuine partially centered family
must belong to distinct copies. This does not assert cross-copy escaping
for arbitrary mates: the normal-factor companion law is essential. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite
variable {j d m : ℕ} {l : Fin j→ℕ}

theorem endpointNormalMate_factor (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m)
    (f : endpointNormalFactor l P) (v : Fin 2) :
    (P.val (endpointSlot l f.val.1 f.val.2 v)).1=
      Sum.inr (endpointNormalMate P S X f).val := by
  fin_cases v
  · have h := congrArg (fun z : Slot l => z.1) (endpointNormalMate_spec P S X f)
    exact h
  · have h := congrArg (fun z : Slot l => z.1) (endpointNormalMate_complement P S X f)
    exact h

private theorem endpoint_two_covered (a b t : Fin 2) (hne : a≠b) :
    t=a ∨ t=b := by
  fin_cases a <;> fin_cases b <;> fin_cases t <;> simp_all

/-- Pairing the two normal H2 colors of the SAME block would close its
entire original endpoint group, which the true centered filter removes. -/
theorem endpointNormalMate_copy_ne (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m)
    (hc : EverySchurEndpointGroupCrosses P) (f : endpointNormalFactor l P) :
    (endpointNormalMate P S X f).val.1≠f.val.1 := by
  intro hcopy
  let g := endpointNormalMate P S X f
  change g.val.1=f.val.1 at hcopy
  have ht : f.val.2≠g.val.2 := by
    intro he
    have hh : f.val=g.val := Prod.ext hcopy.symm he
    exact endpointNormalMate_ne P S X f (Subtype.ext hh.symm)
  have hf (v : Fin 2) :
      schurEndpointGroup l (P.val (endpointSlot l f.val.1 f.val.2 v)).1=some f.val.1 := by
    rw [endpointNormalMate_factor P S X f v]
    change some g.val.1=some f.val.1
    rw [hcopy]
  have hg (v : Fin 2) :
      schurEndpointGroup l (P.val (endpointSlot l g.val.1 g.val.2 v)).1=some f.val.1 := by
    rw [endpointNormalMate_factor P S X g v,endpointNormalMate_involutive P S X f]
    rfl
  obtain ⟨⟨a,v⟩,ha,hout⟩ := hc f.val.1
  cases a with
  | inl a => change (none : Option (Fin j))=some f.val.1 at ha;cases ha
  | inr a =>
    rcases a with ⟨b,t⟩
    change some b=some f.val.1 at ha
    have hb : b=f.val.1 := Option.some.inj ha
    subst b
    rcases endpoint_two_covered f.val.2 g.val.2 t ht with ht|ht
    · subst t
      exact hout (hf v)
    · subst t
      have hgv := hg v
      change schurEndpointGroup l (P.val ⟨Sum.inr (g.val.1,g.val.2),v⟩).1=some f.val.1 at hgv
      rw [hcopy] at hgv
      exact hout hgv

/-- The two source row anchors are genuinely distinct physical rows;
no numerical sample-label injectivity is used. -/
theorem endpointNormalMate_row_ne (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m)
    (hc : EverySchurEndpointGroupCrosses P) (f : endpointNormalFactor l P) :
    slotRow l (endpointSlot l (endpointNormalMate P S X f).val.1
      (endpointNormalMate P S X f).val.2 0) ≠
        slotRow l (endpointSlot l f.val.1 f.val.2 0) := by
  intro he
  exact endpointNormalMate_copy_ne P S X hc f (congrArg Sigma.fst he)

open MultiWalkSource.RawCleanUnitState

/-- The true leading-free selector supplies the loop exclusion. The
sharper original singleton count removes the former additive copy cost. -/
theorem endpoint_cleanStream_terminal_size_le_noLeading_deficit
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m) (hrows : physicalNoSingletonRows l P)
    (hleading : MultiWalkSource.AllNoLeading (endpointSourceDegree j) l (multiWalkRawEquiv l P))
    {N : ℕ} (E : MultiWalkSource.CleanRunLabels (endpointSourceDegree j)
      (endpointSourceAttachment j) l (multiWalkRawEquiv l P) N) :
    ((∑b,(cleanStreamEquiv (endpointCleanState P E hrows)).1.val.length b : ℕ) : ℤ) ≤
      12*endpointSectorTraceDeficit P S+9*(j : ℤ)+200*endpointPairSlack l P := by
  have ht := cleanStreamEquiv_terminal_size_le_original_charge (endpointCleanState P E hrows)
  have hk : quotientContinuationCost
      (MultiWalkSource.rowSetoid (endpointSourceDegree j) (endpointSourceAttachment j)
        (endpointCleanState P E hrows).length (endpointCleanState P E hrows).raw)=
          quotientContinuationCost (rowSetoid P) := multiWalkRow_continuationCost_eq l P
  rw [hk] at ht
  have hdirty : Nat.card (MultiWalkSource.DirtyEdge (endpointSourceDegree j)
      (endpointCleanState P E hrows).length (endpointCleanState P E hrows).raw)=
        Nat.card (MultiWalkSource.DirtyEdge (endpointSourceDegree j) l
          (multiWalkRawEquiv l P)) := rfl
  rw [hdirty] at ht
  have htZ : ((∑b,(cleanStreamEquiv (endpointCleanState P E hrows)).1.val.length b : ℕ) : ℤ) ≤
      2*(Nat.card (MultiWalkSource.DirtyEdge (endpointSourceDegree j) l
        (multiWalkRawEquiv l P)) : ℤ)+(j : ℤ)+
          3*(quotientContinuationCost (rowSetoid P) : ℤ) := by
    simp only [Fintype.card_fin] at ht
    exact_mod_cast ht
  have hd := endpointDirtyEdges_card_le_continuation_singletons_slack P S X
  have hs := endpointSingletonCircleClasses_card_le_twenty_slack_of_noLeading P S X hleading
  have hl := endpointContinuation_le_deficit_singletons P S hrows
  omega

/-- A quantitative terminal bound on the genuine reduced selector.
This is a resource size; the sharp whole-pairing count is still separate. -/
theorem endpoint_cleanStream_terminal_size_le_noLeading_half_order_surplus
    (hj : 0 < j) (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m) (hc : EverySchurEndpointGroupCrosses P)
    (hrows : physicalNoSingletonRows l P)
    (hleading : MultiWalkSource.AllNoLeading (endpointSourceDegree j) l (multiWalkRawEquiv l P))
    {N : ℕ} (E : MultiWalkSource.CleanRunLabels (endpointSourceDegree j)
      (endpointSourceAttachment j) l (multiWalkRawEquiv l P) N)
    {q : ℕ} (hjq : j=2*q) :
    ((∑b,(cleanStreamEquiv (endpointCleanState P E hrows)).1.val.length b : ℕ) : ℤ) ≤
      30*(q : ℤ)+412*(endpointSectorTraceDeficit P S-(q : ℤ)) := by
  have ht := endpoint_cleanStream_terminal_size_le_noLeading_deficit P S X hrows hleading E
  have hs := endpointSectorTraceDeficit_twice_ge_blocks_add_pairSlack hj l P X.samples X.gram
    X.root X.preserving X.gram_distinct hc S
  have hjZ : (j : ℤ)=2*(q : ℤ) := by exact_mod_cast hjq
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `decoder_address_bound` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder
open InitialWrapHermite MatchingEdges MatchingFiber FiniteIncidence
open MatchingEdges.AlternatingSlots
open Canonical Canonical.QuarticComponent Canonical.WholeComponent
variable {j d m : ℕ} {l : Fin j → ℕ}

/-- All original address queues of the actual endpoint decoder. -/
noncomputable def endpointDecoderAddressCount (P : SchurEndpointRawPairing l) : ℕ :=
  (faultClosureWord P).length + (h2RowTargets (h2PrefixFromFault P).2).length +
    (rowTargets (h2FinalRun P)).length + (circleTargets (h2FinalRun P)).length

/-- Fault closure pays one exception per actual fault row, in addition
to its genuine row continuation. No endpoint row is charged as a fault. -/
theorem faultClosureWord_length_le (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m) :
    (faultClosureWord P).length ≤
      quotientContinuationCost (rowSetoid P) + (faultRows l P).card := by
  have h := initial_closeRows_word_le_continuation_exception
    (faultData l P) (rawSlotMatching l P) (faultRows l P) (by exact Finset.Subset.refl _)
    (raw_ne_angular l X.samples X.gram X.root P X.preserving X.gram_distinct)
    (angularMatching_row l) (fun z hz => slotRow_mem_faultRows P z hz)
    (by intro r hr hn; exact False.elim (hn hr))
  change (faultClosureWord P).length ≤
    quotientContinuationCost (imageSetoid (rawSlotMatching l P) (slotRow l)) +
      (faultRows l P).card at h
  rw [← rowSetoid_eq_image] at h
  exact h

theorem h2FinalRun_circle_targets_le (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) :
    (circleTargets (h2FinalRun P)).length ≤
      quotientContinuationCost (sectorCircleSetoid P S) := by
  have h := encode_circle_addresses_le_continuation (endpointData l P)
    (endpointData_covered P) (Fintype.card (Slot l)) (rawSlotMatching l P)
    (h2PrefixFromFault P).1 (h2PrefixFromFault_anchors P)
    (h2PrefixFromFault_domain P) (h2PrefixFromFault_mateClosed P)
  exact h.trans (endpointCircleEdge_continuationCost_le_sector l P S)

theorem endpointDecoderAddressCount_le_resources (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m) :
    endpointDecoderAddressCount P ≤
      2*quotientContinuationCost (rowSetoid P) +
        quotientContinuationCost (sectorCircleSetoid P S) + (faultRows l P).card := by
  have hA := faultClosureWord_length_le P S X
  have hR := h2Prefix_then_final_row_targets_le P
  have hC := h2FinalRun_circle_targets_le P S
  unfold endpointDecoderAddressCount
  omega

/-- The SAME numerical terminal and sector supply the complete decoder
address cap. The actual inactive-sector cost remains nonnegative. -/
theorem endpointDecoderAddressCount_le_deficit (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m)
    (hrows : physicalNoSingletonRows l P)
    (hn : MultiWalkSource.AllNoLeading (endpointSourceDegree j) l (multiWalkRawEquiv l P))
    (t : ℕ) (ht : endpointPairSlack l P ≤ (t : ℤ)) :
    (endpointDecoderAddressCount P : ℤ) ≤ 2*endpointSectorTraceDeficit P S+40*(t : ℤ) := by
  have hA := endpointDecoderAddressCount_le_resources P S X
  have hE := faultRows_card_le_nat_layer P S X t ht
  have hL := endpointContinuation_le_deficit_singletons P S hrows
  have hC := endpointSingletonCircleClasses_card_le_twenty_slack_of_noLeading P S X hn
  omega

/-- At deficit q+u and copy count 2q all target queues together cost at
most j+82u. No row resource is separately reused for the H2 prefix. -/
theorem endpointDecoderAddressCount_le_half_order_surplus
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m) (hrows : physicalNoSingletonRows l P)
    (hn : MultiWalkSource.AllNoLeading (endpointSourceDegree j) l (multiWalkRawEquiv l P))
    (hj : 0 < j) (hc : EverySchurEndpointGroupCrosses P)
    (q u : ℕ) (hjq : j=2*q) (hΔ : endpointSectorTraceDeficit P S=(q : ℤ)+(u : ℤ)) :
    endpointDecoderAddressCount P ≤ j+82*u := by
  have hcharge := endpointSectorTraceDeficit_twice_ge_blocks_add_pairSlack
    hj l P X.samples X.gram X.root X.preserving X.gram_distinct hc S
  have ht : endpointPairSlack l P ≤ ((2*u : ℕ) : ℤ) := by
    have hjZ : (j : ℤ)=2*(q : ℤ) := by exact_mod_cast hjq
    push_cast
    omega
  have ha := endpointDecoderAddressCount_le_deficit P S X hrows hn (2*u) ht
  have hjZ : (j : ℤ)=2*(q : ℤ) := by exact_mod_cast hjq
  push_cast at ha
  omega

/-- A genuine nonnegative deficit layer has surplus bounded by the
size of its OWN endpoint diagram, before any clean reduction. -/
theorem endpointSurplus_le_four_size (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (hj : 0 < j) (q u : ℕ)
    (hΔ : endpointSectorTraceDeficit P S=(q : ℤ)+(u : ℤ)) :
    u ≤ 4*((∑b,l b)+j) := by
  have hN : 1 ≤ (∑b,l b)+j := by omega
  have hs : j-S.card ≤ j := Nat.sub_le _ _
  unfold endpointSectorTraceDeficit at hΔ
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder

end
