import graph.offdiag.schur.collision.trace_fault_geometry
import graph.offdiag.schur.collision.fresh_head
import graph.finite.quotient.singleton_sector_counts
import graph.offdiag.schur.mixed.scalar_excess_charges
import graph.offdiag.schur.collision.identified_source_receiver

/-!
# Normal receiver quartet

This module collects the following parts, each in its own section:

- `fault_head_resource`: Genuine support accounting for the89 raw head faults. The full physical singleton terms are retained; this is not a sharp moment-rate claim and does not multiply numerical collision gains across heads
- `normal_receiver_quartet`: A normal entered port and the actual marked survivor determine the whole four-port receiver. The receiver is an ORIGINAL source row. The port permutation is computed from the SAME colored raw pairing.
-/

/-! ## `fault_head_resource` -/

section

/-! Genuine support accounting for the89 raw head faults. The full
physical singleton terms are retained; this is not a sharp moment-rate
claim and does not multiply numerical collision gains across heads. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.FaultGeometry
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber FreshHead
variable {K d m : ℕ}

noncomputable def faultHeads (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) : Finset (Fin K) :=
  Finset.univ.filter (HeadFault τ l hshape P)
noncomputable def largeIncomingHeads (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) : Finset (Fin K) :=
  Finset.univ.filter (fun b=>∃u : Fin 2,headSlot τ l hshape b (0,u)∈
    largePairSlots (rawMatching τ l P) (angularMatching τ l hshape))
noncomputable def nonregularIncomingHeads (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) : Finset (Fin K) :=
  Finset.univ.filter (fun b=>∃u : Fin 2,incomingCircleClassCard τ l hshape P b u ≠ 2)
noncomputable def nonregularCircleSlots (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing τ l) : Finset (Slot τ l) :=
  Finset.univ.filter (fun z=>slotCircle τ l z∈QuotientNormalCut.nonregularRows (circleSetoid τ l P))

theorem faultHeads_eq_union (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) :
    faultHeads τ l hshape P=largeIncomingHeads τ l hshape P∪nonregularIncomingHeads τ l hshape P := by
  ext b
  simp only [faultHeads,largeIncomingHeads,nonregularIncomingHeads,Finset.mem_filter,
    Finset.mem_univ,true_and,Finset.mem_union,HeadFault,PortFault,exists_or]

private theorem head_copy_eq_of_slot_eq
    (τ : Fin K → FramedShape) (l : Fin K → ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (b c : Fin K) (u v : Fin 2)
    (h : headSlot τ l hshape b (0,u)=headSlot τ l hshape c (0,v)) : b=c := by
  have hr := congrArg (slotRow τ l) h
  rw [headSlot_row,headSlot_row] at hr
  exact congrArg Sigma.fst (Sum.inr.inj hr)

/-- One actual bad incoming slot is chosen per head. Physical row
incidence recovers its head address, so the choice is injective. -/
theorem largeIncomingHeads_card_le (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) :
    (largeIncomingHeads τ l hshape P).card  ≤ 
      (largePairSlots (rawMatching τ l P) (angularMatching τ l hshape)).card := by
  let L := largePairSlots (rawMatching τ l P) (angularMatching τ l hshape)
  have hw (b : largeIncomingHeads τ l hshape P) : ∃u : Fin 2,headSlot τ l hshape b.val (0,u)∈L :=
    (Finset.mem_filter.mp b.property).2
  let enc : largeIncomingHeads τ l hshape P → L := fun b=>
    ⟨headSlot τ l hshape b.val (0,Classical.choose (hw b)),Classical.choose_spec (hw b)⟩
  have hi : Function.Injective enc := by
    intro b c h
    apply Subtype.ext
    exact head_copy_eq_of_slot_eq τ l hshape b.val c.val _ _
      (congrArg (fun z : L=>z.val) h)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective enc hi

private theorem incomingClassCard_eq_support (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) (b : Fin K) (u : Fin 2) :
    incomingCircleClassCard τ l hshape P b u=
      (quotientPhysicalSupport (circleSetoid τ l P) (Quotient.mk _ (headCircle τ l hshape b u))).card := by
  simp only [incomingCircleClassCard,quotientPhysicalSupport,Nat.card_eq_fintype_card,Fintype.card_subtype]

/-- The circle support is genuinely occupied. Every one of these
physical circles has exactly two original H1/source/Gram slots. -/
theorem nonregularCircleSlots_card (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) :
    (nonregularCircleSlots τ l P).card=2*(QuotientNormalCut.nonregularRows (circleSetoid τ l P)).card := by
  have hs := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Slot τ l))
    (QuotientNormalCut.nonregularRows (circleSetoid τ l P)) (slotCircle τ l)
  have hp (c : Circle τ l) : (Finset.univ.filter (fun z : Slot τ l=>slotCircle τ l z=c)).card=2 := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using slotCircle_fiber_card_two τ l hshape c
  simp_rw [hp] at hs
  simp only [Finset.sum_const,nsmul_eq_mul] at hs
  exact hs.symm.trans (Nat.mul_comm _ _)

theorem nonregularIncomingHeads_card_le (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) :
    (nonregularIncomingHeads τ l hshape P).card  ≤ 
      2*(QuotientNormalCut.nonregularRows (circleSetoid τ l P)).card := by
  have hw (b : nonregularIncomingHeads τ l hshape P) :
      ∃u : Fin 2,incomingCircleClassCard τ l hshape P b.val u ≠ 2 :=
    (Finset.mem_filter.mp b.property).2
  let enc : nonregularIncomingHeads τ l hshape P → nonregularCircleSlots τ l P := fun b=>
    ⟨headSlot τ l hshape b.val (0,Classical.choose (hw b)),by
      have hn := Classical.choose_spec (hw b)
      rw [incomingClassCard_eq_support] at hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩⟩
  have hi : Function.Injective enc := by
    intro b c h
    apply Subtype.ext
    exact head_copy_eq_of_slot_eq τ l hshape b.val c.val _ _
      (congrArg (fun z : nonregularCircleSlots τ l P=>z.val) h)
  have hc := Nat.card_le_card_of_injective enc hi
  have hc' : (nonregularIncomingHeads τ l hshape P).card  ≤  (nonregularCircleSlots τ l P).card := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hc
  exact hc'.trans_eq (nonregularCircleSlots_card τ l hshape P)

theorem faultHeads_card_le_largePT_add_nonregular
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) :
    (faultHeads τ l hshape P).card  ≤ 
      (largePairSlots (rawMatching τ l P) (angularMatching τ l hshape)).card+
        2*(QuotientNormalCut.nonregularRows (circleSetoid τ l P)).card := by
  rw [faultHeads_eq_union]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    (largeIncomingHeads_card_le τ l hshape P) (nonregularIncomingHeads_card_le τ l hshape P))

theorem faultHeads_card_le_continuation
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) :
    (faultHeads τ l hshape P).card  ≤ 
      (largePairSlots (rawMatching τ l P) (angularMatching τ l hshape)).card+
        6*quotientContinuationCost (circleSetoid τ l P)+
          2*(quotientSingletonClasses (circleSetoid τ l P)).card := by
  have hc := QuotientNormalCut.nonregularRows_card_le (circleSetoid τ l P)
  have hh := faultHeads_card_le_largePT_add_nonregular τ l hshape P
  omega

/-- No independence or new support premise: the SAME numerical palette
supplies the only no-common-mate condition needed for the PT excess. -/
theorem numeric_faultHeads_card_le
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) (X : SameRawLabels τ l P d m) :
    ((faultHeads τ l hshape P).card : ℤ)  ≤  20*pairSlack τ l hshape P+
      6*(quotientContinuationCost (circleSetoid τ l P) : ℤ)+
        2*((quotientSingletonClasses (circleSetoid τ l P)).card : ℤ) := by
  have hl := largePairSlots_card_le_five_pair_excess (rawMatching τ l P) (angularMatching τ l hshape)
    (X.no_common_mate hshape)
  rw [pairExcess_eq_four_pairSlack τ l hshape P] at hl
  have hh := Int.ofNat_le.mpr (faultHeads_card_le_continuation τ l hshape P)
  push_cast at hh
  omega

/-- This is the actual all-head consequence, with every singleton term
visible. In particular it does not claim the sharp q−1 trace deficit. -/
theorem numeric_all_heads_fault_charge
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) (X : SameRawLabels τ l P d m)
    (hall : ∀b,HeadFault τ l hshape P b) :
    (K : ℤ)  ≤  20*pairSlack τ l hshape P+
      6*(quotientContinuationCost (circleSetoid τ l P) : ℤ)+
        2*((quotientSingletonClasses (circleSetoid τ l P)).card : ℤ) := by
  have he : faultHeads τ l hshape P=Finset.univ := by
    ext b
    simp only [faultHeads,Finset.mem_filter,Finset.mem_univ,true_and,hall b]
  simpa only [he,Finset.card_univ,Fintype.card_fin] using numeric_faultHeads_card_le τ l hshape P X

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.FaultGeometry

end

/-! ## `normal_receiver_quartet` -/

section

/-! A normal entered port and the actual marked survivor determine the
whole four-port receiver. The receiver is an ORIGINAL source row. The
port permutation is computed from the SAME colored raw pairing. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {K d m : ℕ}

abbrev ReceiverPort := Fin 2 × Fin 2

private theorem receiver89_finTwo_eq_or_rev (u v : Fin 2) : u=v ∨ u=v.rev := by
  fin_cases u <;> fin_cases v <;> decide

private theorem receiver89_two_pairs_cover (e f : Fin 2) (hef : e  ≠  f) (g : Fin 2) :
    g=e ∨ g=f := by
  fin_cases e <;> fin_cases f <;> fin_cases g <;> simp_all

/-- Only ONE entered head port is required to be nonlarge. Commutation
makes its angular partner external as well; neither of the other two
slots can then mate internally without a fixed or common-angular mate. -/
theorem normal_surviving_head_all_mates_ne_terminal_row
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (hPT : ∀z,P.val z  ≠  (angularMatching τ l hshape).val z)
    (b : Fin K) (e u : Fin 2)
    (hsurv : ¬Wick.CopyIsolated (headMark τ l) P (some b))
    (hn : headSlot τ l hshape b (e,u)∉largePairSlots
      (rawMatching τ l P) (angularMatching τ l hshape)) :
    ∀w : ReceiverPort,
      slotRow τ l (P.val (headSlot τ l hshape b w))  ≠  .inr ⟨b,Fin.last (l b)⟩ := by
  have hfirst := normal_surviving_head_mate_ne_terminal_row
    τ l hshape P hPT b e u hsurv hn
  have hc := pairMatchings_commute_of_not_mem_largePairSlots
    (rawMatching τ l P) (angularMatching τ l hshape) hPT
    (headSlot τ l hshape b (e,u)) hn
  change P.val ((angularMatching τ l hshape).val (headSlot τ l hshape b (e,u)))=
    (angularMatching τ l hshape).val (P.val (headSlot τ l hshape b (e,u))) at hc
  rw [angularMatching_headSlot] at hc
  have hpair (v : Fin 2) :
      slotRow τ l (P.val (headSlot τ l hshape b (e,v)))  ≠  .inr ⟨b,Fin.last (l b)⟩ := by
    rcases receiver89_finTwo_eq_or_rev v u with hv|hv
    · subst v
      exact hfirst
    · subst v
      rw [hc,angularMatching_row]
      exact hfirst
  rintro ⟨g,w⟩
  by_cases hg : g=e
  · subst g
    exact hpair w
  · intro hr
    obtain ⟨⟨f,v⟩,hf⟩ := headSlot_covers τ l hshape b
      (P.val (headSlot τ l hshape b (g,w))) hr
    have hp : P.val (headSlot τ l hshape b (g,w))=headSlot τ l hshape b (f,v) := hf.symm
    by_cases hfe : f=e
    · subst f
      have hb := congrArg P.val hp
      rw [P.property.1] at hb
      exact hpair v ((congrArg (slotRow τ l) hb).symm.trans
        (headSlot_row τ l hshape b (g,w)))
    · have hfg : f=g := (receiver89_two_pairs_cover e g (Ne.symm hg) f).resolve_left hfe
      subst f
      rcases receiver89_finTwo_eq_or_rev v w with hv|hv
      · subst v
        exact (rawMatching τ l P).property.2 _ hp
      · subst v
        exact hPT _ (hp.trans (angularMatching_headSlot τ l hshape b g w).symm)

/-- The actual numerical witness supplies P ≠ angular on all original H1
colors. All retained mates in the SAME copy remain admissible. -/
theorem normal_numeric_head_all_mates_ne_terminal_row
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : SameRawLabels τ l P d m) (b : Fin K) (e u : Fin 2)
    (hsurv : ¬Wick.CopyIsolated (headMark τ l) P (some b))
    (hn : headSlot τ l hshape b (e,u)∉largePairSlots
      (rawMatching τ l P) (angularMatching τ l hshape)) :
    ∀w : ReceiverPort,
      slotRow τ l (P.val (headSlot τ l hshape b w))  ≠  .inr ⟨b,Fin.last (l b)⟩ :=
  normal_surviving_head_all_mates_ne_terminal_row τ l hshape P
    (X.no_common_mate hshape) b e u hsurv hn

noncomputable def sourceRowSlot (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K)
    (q : Fin (τ b).squares) (u : ReceiverPort) : Slot τ l :=
  (rowSlotsEquiv τ l hshape (.inl ⟨b,q⟩) u).val

theorem sourceRowSlot_row (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K)
    (q : Fin (τ b).squares) (u : ReceiverPort) :
    slotRow τ l (sourceRowSlot τ l hshape b q u)=.inl ⟨b,q⟩ :=
  (rowSlotsEquiv τ l hshape _ u).property

theorem sourceRowSlot_injective (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares) :
    Function.Injective (sourceRowSlot τ l hshape b q) := by
  intro u v h
  exact (rowSlotsEquiv τ l hshape _).injective (Subtype.ext h)

theorem sourceRowSlot_covers (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares)
    (z : Slot τ l) (hz : slotRow τ l z=.inl ⟨b,q⟩) :
    ∃u,sourceRowSlot τ l hshape b q u=z :=
  ⟨(rowSlotsEquiv τ l hshape _).symm ⟨z,hz⟩,
    congrArg Subtype.val ((rowSlotsEquiv τ l hshape _).apply_symm_apply ⟨z,hz⟩)⟩

def HeadSourceReceiver (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (b : Fin K) (q : Fin (τ b).squares) : Prop :=
  ∀w : ReceiverPort,slotRow τ l (P.val (headSlot τ l hshape b w))=.inl ⟨b,q⟩

/-- The genuine R2 quotient class makes the receiver of one entered
port the receiver of ALL four. No independent row-address tag is added. -/
theorem normal_head_receiver_of_entered_source_row
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : SameRawLabels τ l P d m) (b : Fin K) (e u : Fin 2)
    (q : Fin (τ b).squares)
    (hsurv : ¬Wick.CopyIsolated (headMark τ l) P (some b))
    (hn : headSlot τ l hshape b (e,u)∉largePairSlots
      (rawMatching τ l P) (angularMatching τ l hshape))
    (hentry : slotRow τ l (P.val (headSlot τ l hshape b (e,u)))=.inl ⟨b,q⟩)
    (hrow : Nat.card {r : Row τ l //Quotient.mk (rowSetoid τ l P) r=
      Quotient.mk (rowSetoid τ l P) (.inr ⟨b,Fin.last (l b)⟩)}=2) :
    HeadSourceReceiver τ l hshape P b q := by
  let R := rowSetoid τ l P
  let V := {r : Row τ l //Quotient.mk R r=Quotient.mk R (.inr ⟨b,Fin.last (l b)⟩)}
  let v0 : V := ⟨.inr ⟨b,Fin.last (l b)⟩,rfl⟩
  have hsource : Quotient.mk R (.inl ⟨b,q⟩)=Quotient.mk R (.inr ⟨b,Fin.last (l b)⟩) := by
    have hh := Quotient.sound (rowSetoid_mate τ l P (headSlot τ l hshape b (e,u)))
    rw [hentry,headSlot_row] at hh
    exact hh
  let v1 : V := ⟨.inl ⟨b,q⟩,hsource⟩
  have hv1 : v1 ≠ v0 := by intro h;cases congrArg Subtype.val h
  obtain ⟨v,hv,hu⟩ := (Nat.card_eq_two_iff' v0).mp hrow
  intro w
  have hw : Quotient.mk R (slotRow τ l (P.val (headSlot τ l hshape b w)))=
      Quotient.mk R (.inr ⟨b,Fin.last (l b)⟩) := by
    have hh := Quotient.sound (rowSetoid_mate τ l P (headSlot τ l hshape b w))
    rw [headSlot_row] at hh
    exact hh
  let v2 : V := ⟨slotRow τ l (P.val (headSlot τ l hshape b w)),hw⟩
  have hv2 : v2 ≠ v0 := fun h => normal_numeric_head_all_mates_ne_terminal_row
    τ l hshape P X b e u hsurv hn w (congrArg Subtype.val h)
  exact congrArg Subtype.val ((hu v2 hv2).trans (hu v1 hv1).symm)

/-- This consumes the checked identified-circle receiver theorem. The
circle and row normality hypotheses are ACTUAL cards on this SAME P. -/
theorem normal_identified_source_head_receiver
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : SameRawLabels τ l P d m) (b : Fin K) (u : Fin 2)
    (t : Fin ((τ b).interior+2))
    (hsurv : ¬Wick.CopyIsolated (headMark τ l) P (some b))
    (hn : headSlot τ l hshape b (0,u)∉largePairSlots
      (rawMatching τ l P) (angularMatching τ l hshape))
    (hident : Quotient.mk (circleSetoid τ l P) (.inl ⟨b,t⟩)=
      Quotient.mk (circleSetoid τ l P) (slotCircle τ l (headSlot τ l hshape b (0,u))))
    (hcircle : Nat.card {c : Circle τ l //Quotient.mk (circleSetoid τ l P) c=
      Quotient.mk (circleSetoid τ l P) (slotCircle τ l (headSlot τ l hshape b (0,u)))}=2)
    (hrow : Nat.card {r : Row τ l //Quotient.mk (rowSetoid τ l P) r=
      Quotient.mk (rowSetoid τ l P) (.inr ⟨b,Fin.last (l b)⟩)}=2) :
    ∃q : Fin (τ b).squares,HeadSourceReceiver τ l hshape P b q := by
  obtain ⟨q,hq⟩ := normal_identified_source_head_mate_is_source_row
    τ l hshape P X b u t hsurv hn hident hcircle
  exact ⟨q,normal_head_receiver_of_entered_source_row
    τ l hshape P X b 0 u q hsurv hn hq hrow⟩

/-- The four-port permutation is READ from P through the actual source
row chart; it is not an additional decoder or receiver hypothesis. -/
noncomputable def receiverPortEquiv
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (b : Fin K) (q : Fin (τ b).squares) (hR : HeadSourceReceiver τ l hshape P b q) :
    Equiv.Perm ReceiverPort := by
  let H := rowSlotsEquiv τ l hshape (.inl ⟨b,q⟩)
  let f : ReceiverPort → ReceiverPort :=
    fun u => H.symm ⟨P.val (headSlot τ l hshape b u),hR u⟩
  have hi : Function.Injective f := by
    intro u v he
    have hh := congrArg (fun w : ReceiverPort => (H w).val) he
    simp only [f,Equiv.apply_symm_apply] at hh
    exact headSlot_injective τ l hshape b (P.val.injective hh)
  exact Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩

theorem receiverPortEquiv_mate
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (b : Fin K) (q : Fin (τ b).squares) (hR : HeadSourceReceiver τ l hshape P b q)
    (u : ReceiverPort) :
    P.val (headSlot τ l hshape b u)=
      sourceRowSlot τ l hshape b q (receiverPortEquiv τ l hshape P b q hR u) := by
  exact (congrArg Subtype.val ((rowSlotsEquiv τ l hshape (.inl ⟨b,q⟩)).apply_symm_apply
    ⟨P.val (headSlot τ l hshape b u),hR u⟩)).symm

theorem receiverPortEquiv_reverse_mate
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (b : Fin K) (q : Fin (τ b).squares) (hR : HeadSourceReceiver τ l hshape P b q)
    (v : ReceiverPort) :
    P.val (sourceRowSlot τ l hshape b q v)=
      headSlot τ l hshape b ((receiverPortEquiv τ l hshape P b q hR).symm v) := by
  have hh := congrArg P.val (receiverPortEquiv_mate τ l hshape P b q hR
    ((receiverPortEquiv τ l hshape P b q hR).symm v))
  rw [P.property.1,Equiv.apply_symm_apply] at hh
  exact hh.symm

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical

end
