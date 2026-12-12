import graph.offdiag.schur.source.dirty_gram_run_bound
import graph.offdiag.schur.scalar.exceptional_rows_bound
import graph.offdiag.schur.mixed.singleton_h2_receiver
import graph.offdiag.schur.source.clean_numeric_state
import graph.multi.walk.clean.terminal_size_bound

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I] {d m : ℕ}

namespace ScalarSourceRecord
noncomputable def scalarOwnExcess (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (q : ℕ) : ℕ :=
  (mixedRawDimensionDeficit τ l s P+(q : ℤ)).toNat

theorem scalarOwnExcess_spec (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (Y : GeneratedLabels τ l s P d m)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q : ℕ) (hcopies : Fintype.card I=2*q) :
    (scalarOwnExcess τ l s P q : ℤ)=mixedRawDimensionDeficit τ l s P+(q : ℤ) := by
  let Z := Y.toNumeric
  have h := mixedLargePairSlots_and_activeCopies_charge τ l Z.sourceRows Z.sourceCircles
    Z.walkRows Z.gramCircles (fun b => (s b,Z.rootCircle b)) Z.pairing hshape Z.gram_distinct q hcopies
  have hL : (0 : ℤ)  ≤  ((largePairSlots (rawSlotMatching τ l s P)
      (mixedAngularMatching τ l s hshape)).card : ℤ) := by exact_mod_cast Nat.zero_le _
  change ((largePairSlots (rawSlotMatching τ l s P)
    (mixedAngularMatching τ l s hshape)).card : ℤ)+
      10*(Nat.card {b : I //s b=0} : ℤ)  ≤  60*(mixedRawDimensionDeficit τ l s P+(q : ℤ)) at h
  have ha : (0 : ℤ)  ≤  (Nat.card {b : I //s b=0} : ℤ) := by exact_mod_cast Nat.zero_le _
  unfold scalarOwnExcess
  exact Int.toNat_of_nonneg (by omega)
end ScalarSourceRecord

namespace ScalarSourceDirty
open ScalarSourceRecord
abbrev NativeRaw (τ : I  →  FramedShape) (l : I → ℕ) (s : I → Fin 2) :=
  MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ s) l
abbrev RetainedSlots (τ : I → FramedShape) (s : I → Fin 2) :=
  GlobalSlots (MultiWalkChart.sourceDegree τ s)
noncomputable def actualRaw (τ : I  →  FramedShape) (l : I → ℕ) (s : I → Fin 2) (Q : NativeRaw τ l s) :=
  MultiWalkChart.rawPairingEquiv τ s l Q

def retainedSlot (τ : I  →  FramedShape) (l : I → ℕ) (s : I → Fin 2) (z : RetainedSlots τ s) :
    GlobalSlots (MultiWalkSource.degree (MultiWalkChart.sourceDegree τ s) l) :=
  ⟨.inl z.1,z.2⟩

private def retainedZeroSlotEquiv (τ : I → FramedShape) (s : I → Fin 2) :
    RetainedSlots τ s ≃ GlobalSlots (MultiWalkSource.degree
      (MultiWalkChart.sourceDegree τ s) (fun _ : I => 0)) where
  toFun := retainedSlot τ (fun _ => 0) s
  invFun z := match z with
    | ⟨.inl f,t⟩ => ⟨f,t⟩
    | ⟨.inr ⟨_,(e,_)⟩,_⟩ => Fin.elim0 e
  left_inv z := rfl
  right_inv z := by
    rcases z with ⟨f,t⟩
    cases f with
    | inl f => rfl
    | inr f => rcases f with ⟨b,e,u⟩;exact Fin.elim0 e

/-- Only actual retained Gaussian slots are counted, including no slot
on an inactive output circle. -/
theorem retainedSlots_card_le (τ : I → FramedShape) (s : I → Fin 2)
    (hshape : ∀ b, ProperHorizontalShape (τ b)) :
    Nat.card (RetainedSlots τ s)  ≤  4*(∑ b : I,(τ b).squares)+4*Fintype.card I := by
  have he := Nat.card_congr ((retainedZeroSlotEquiv τ s).trans
    (MultiWalkChart.slotEquiv τ s (fun _ => 0)))
  have hs := mixedOriginalSlots_card_add_inactive τ (fun _ => 0) s hshape
  rw [←he,schurPhysicalRow_card] at hs
  simp only [Finset.sum_const_zero,Nat.add_zero] at hs
  omega

def probe (τ : I  →  FramedShape) (l : I → ℕ) (s : I → Fin 2) (a : MultiWalkSource.Edge l) :
    GlobalSlots (sectorDegree τ l s) :=
  gramEdgeSlot τ l s a 0 0

noncomputable def badCircleEdges (τ : I  →  FramedShape) (l : I → ℕ) (s : I → Fin 2) (Q : NativeRaw τ l s) :
    Finset (MultiWalkSource.Edge l) :=
  Finset.univ.filter (fun a => ∃ u : Fin 2,
    (quotientPhysicalSupport (circleSetoid τ l s (actualRaw τ l s Q))
      (Quotient.mk _ (.inr (.inl ⟨a.1,(a.2,u)⟩)))).card   ≠   2)

noncomputable def retainedHitEdges (τ : I  →  FramedShape) (l : I → ℕ) (s : I → Fin 2) (Q : NativeRaw τ l s) :
    Finset (MultiWalkSource.Edge l) :=
  Finset.univ.filter (fun a => ∃ z : RetainedSlots τ s,
    Q.val (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ s) l a 0 0)=
      retainedSlot τ l s z)

noncomputable def largeProbeEdges (τ : I  →  FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀ b, ProperHorizontalShape (τ b)) (Q : NativeRaw τ l s) :
    Finset (MultiWalkSource.Edge l) :=
  Finset.univ.filter (fun a => probe τ l s a ∈ largePairSlots
    (rawSlotMatching τ l s (actualRaw τ l s Q))
    (mixedAngularMatching τ l s hshape))

omit [Fintype I] in
private theorem slot_retained_or_gram (τ : I  →  FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (z : GlobalSlots (MultiWalkSource.degree (MultiWalkChart.sourceDegree τ s) l)) :
    (∃ w : RetainedSlots τ s,z=retainedSlot τ l s w) ∨
      ∃ a : MultiWalkSource.Edge l, ∃ u t : Fin 2,
        z=MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ s) l a u t := by
  rcases z with ⟨f,t⟩
  cases f with
  | inl f => exact Or.inl ⟨⟨f,t⟩,rfl⟩
  | inr f =>
    rcases f with ⟨b,e,v⟩
    have ht : t=(0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance t 0
    subst t
    refine Or.inr ⟨⟨b,e⟩,((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm v).2,
      ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm v).1,?_⟩
    fin_cases v <;> rfl

private theorem normal_entered_ne_self
    (τ : I  →  FramedShape) (l : I → ℕ) (s : I → Fin 2) (P : RawPairing τ l s)
    (Y : GeneratedLabels τ l s P d m)
    (a b : MultiWalkSource.Edge l) (v t : Fin 2)
    (hC : ∀ u : Fin 2,(quotientPhysicalSupport (circleSetoid τ l s P)
      (Quotient.mk _ (.inr (.inl ⟨a.1,(a.2,u)⟩)))).card=2)
    (hm : P.val (gramEdgeSlot τ l s a 0 0)=
      gramEdgeSlot τ l s b v t) : a   ≠   b := by
  intro hab
  subst b
  have hq := Quotient.sound (circleSetoid_mate τ l s P
    (gramEdgeSlot τ l s a 0 0))
  rw [hm] at hq
  simp only [gramEdgeSlot,gramCircleSlot_circle] at hq
  fin_cases v
  · apply normalGramCircle_mate_ne τ l s P a.1 a.2 0 (hC 0)
      (gramCircleSlot τ l s a.1 a.2 0 0)
      (gramCircleSlot_circle τ l s a.1 a.2 0 0)
    change factorCircle τ l (P.val (gramEdgeSlot τ l s a 0 0)).1=
      (.inr (.inl ⟨a.1,(a.2,0)⟩) : Circle τ l)
    have hm0 : P.val (gramEdgeSlot τ l s a 0 0)=
        gramEdgeSlot τ l s a 0 t := hm
    rw [hm0]
    exact gramCircleSlot_circle τ l s a.1 a.2 0 t
  · change Quotient.mk (circleSetoid τ l s P) (.inr (.inl ⟨a.1,(a.2,1)⟩))=
      Quotient.mk _ (.inr (.inl ⟨a.1,(a.2,0)⟩)) at hq
    exact Y.gram_distinct a.1 a.2 (congrArg Y.circle hq.symm)

private theorem clean_of_normal_probe
    (τ : I  →  FramedShape) (l : I → ℕ) (s : I → Fin 2) (Q : NativeRaw τ l s)
    (Y : GeneratedLabels τ l s (actualRaw τ l s Q) d m)
    (hshape : ∀ b, ProperHorizontalShape (τ b))
    (a b : MultiWalkSource.Edge l) (v t : Fin 2)
    (hC : ∀ u : Fin 2,(quotientPhysicalSupport (circleSetoid τ l s (actualRaw τ l s Q))
      (Quotient.mk _ (.inr (.inl ⟨a.1,(a.2,u)⟩)))).card=2)
    (hn : probe τ l s a ∉ largePairSlots
      (rawSlotMatching τ l s (actualRaw τ l s Q))
      (mixedAngularMatching τ l s hshape))
    (hm : Q.val (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ s) l a 0 0)=
      MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ s) l b v t) :
    MultiWalkSource.CleanPartner (MultiWalkChart.sourceDegree τ s) l Q a b := by
  let Z := Y.toNumeric
  have hPT := mixedAngular_no_common_mate τ l Z.sourceRows Z.sourceCircles Z.walkRows
    Z.gramCircles (fun b => (s b,Z.rootCircle b)) Z.pairing hshape Z.gram_distinct
  have hactual := MultiWalkChart.rawPairingEquiv_mate τ s l Q
    (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ s) l a 0 0)
  rw [MultiWalkChart.slotEquiv_gramSlot,hm,MultiWalkChart.slotEquiv_gramSlot] at hactual
  have hab := normal_entered_ne_self τ l s (actualRaw τ l s Q) Y a b v t hC hactual
  have hclean := cleanGramPartner_of_normal_entered τ l s hshape
    (actualRaw τ l s Q) hPT a.1 b.1 a.2 b.2 hab 0 v 0 t hn hC hactual
  exact (MultiWalkChart.cleanPartner_iff τ s l Q a b).mpr hclean

/-- ACTUAL original dirty-edge cover. Normality and the one genuine
probe reconstruct the complete clean cell; no decoder is supplied. -/
theorem dirtyEdge_failure_cover
    (τ : I  →  FramedShape) (l : I → ℕ) (s : I → Fin 2) (Q : NativeRaw τ l s)
    (Y : GeneratedLabels τ l s (actualRaw τ l s Q) d m)
    (hshape : ∀ b, ProperHorizontalShape (τ b)) (a : MultiWalkSource.Edge l)
    (hd : ¬∃ b,MultiWalkSource.CleanPartner (MultiWalkChart.sourceDegree τ s) l Q a b) :
    a ∈ badCircleEdges τ l s Q ∨ a ∈ retainedHitEdges τ l s Q ∨ a ∈ largeProbeEdges τ l s hshape Q := by
  by_cases hC : ∀ u : Fin 2,(quotientPhysicalSupport
    (circleSetoid τ l s (actualRaw τ l s Q))
    (Quotient.mk _ (.inr (.inl ⟨a.1,(a.2,u)⟩)))).card=2
  · rcases slot_retained_or_gram τ l s
      (Q.val (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ s) l a 0 0)) with
      ⟨z,hz⟩|⟨b,v,t,hm⟩
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz⟩))
    · by_cases hn : a ∈ largeProbeEdges τ l s hshape Q
      · exact Or.inr (Or.inr hn)
      · have hp : probe τ l s a ∉ largePairSlots
          (rawSlotMatching τ l s (actualRaw τ l s Q))
          (mixedAngularMatching τ l s hshape) := by
          intro h
          exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        exact False.elim (hd ⟨b,clean_of_normal_probe τ l s Q Y hshape a b v t hC hp hm⟩)
  · push Not at hC
    exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hC⟩)

private theorem circleFiberCard_eq_support (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (P : RawPairing τ l s) (c : Circle τ l) :
    circleFiberCard τ l s P c=(quotientPhysicalSupport (circleSetoid τ l s P)
      (Quotient.mk _ c)).card := by
  simp only [circleFiberCard,quotientPhysicalSupport,Nat.card_eq_fintype_card,Fintype.card_subtype]

/-- The chosen Gram circle is occupied. Inactive ghost circles never enter
this encoder or its singleton branch. -/
theorem badCircleEdges_card_le_resources (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (Q : NativeRaw τ l s)
    (Y : GeneratedLabels τ l s (actualRaw τ l s Q) d m)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (hloop : ∀b (e : Fin (l b)),¬GramInternalLoop τ l s (actualRaw τ l s Q) b e) :
    (badCircleEdges τ l s Q).card  ≤ 
      3*quotientContinuationCost (circleSetoid τ l s (actualRaw τ l s Q))+
      (largePairSlots (rawSlotMatching τ l s (actualRaw τ l s Q))
        (mixedAngularMatching τ l s hshape)).card := by
  let K := circleSetoid τ l s (actualRaw τ l s Q)
  let C := QuotientNormalCut.largeRows K ∪
    ScalarSourceRecord.occupiedSingletonCircles τ l s (actualRaw τ l s Q)
  let ports : {a //a∈badCircleEdges τ l s Q} → Fin 2 :=
    fun a => Classical.choose (Finset.mem_filter.mp a.property).2
  have hc (a : {a //a∈badCircleEdges τ l s Q}) :
      (.inr (.inl ⟨a.val.1,(a.val.2,ports a)⟩) : Circle τ l)∈C := by
    let c : Circle τ l := .inr (.inl ⟨a.val.1,(a.val.2,ports a)⟩)
    have hn : (quotientPhysicalSupport K (Quotient.mk K c)).card  ≠  2 :=
      Classical.choose_spec (Finset.mem_filter.mp a.property).2
    by_cases h1 : (quotientPhysicalSupport K (Quotient.mk K c)).card=1
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_,?_⟩
      · exact (circleFiberCard_eq_support τ l s (actualRaw τ l s Q) c).trans h1
      · exact ⟨gramCircleSlot τ l s a.val.1 a.val.2 (ports a) 0,
          gramCircleSlot_circle τ l s a.val.1 a.val.2 (ports a) 0⟩
    · apply Finset.mem_union_left
      apply (QuotientNormalCut.mem_largeRows K c).mpr
      have hp := Finset.card_pos.mpr (quotientPhysicalSupport_nonempty K (Quotient.mk K c))
      omega
  let enc : {a //a∈badCircleEdges τ l s Q} → C :=
    fun a => ⟨.inr (.inl ⟨a.val.1,(a.val.2,ports a)⟩),hc a⟩
  have hi : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    have hh := Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h))
    exact congrArg (fun c : VerticalRootPairGramWick.GramCircles l => (⟨c.1,c.2.1⟩ : MultiWalkSource.Edge l)) hh
  have henc := Nat.card_le_card_of_injective enc hi
  have hcard : (badCircleEdges τ l s Q).card  ≤  C.card := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using henc
  have hu := Finset.card_union_le (QuotientNormalCut.largeRows K)
    (ScalarSourceRecord.occupiedSingletonCircles τ l s (actualRaw τ l s Q))
  have hlarge := QuotientNormalCut.largeRows_card_le K
  have hsingle := ScalarSourceRecord.occupiedSingletonCircles_card_le_largePairSlots
    τ l s hshape (actualRaw τ l s Q) Y hloop
  dsimp only [C,K] at *
  omega

/-- Each entered retained receiver is its actual original Gaussian slot.
Pairing injectivity recovers the original Gram edge from that receiver. -/
theorem retainedHitEdges_card_le_original_slots
    (τ : I  →  FramedShape) (l : I → ℕ) (s : I → Fin 2) (Q : NativeRaw τ l s) :
    (retainedHitEdges τ l s Q).card   ≤   Nat.card (RetainedSlots τ s) := by
  let enc : {a // a ∈ retainedHitEdges τ l s Q}  →  RetainedSlots τ s :=
    fun a => Classical.choose (Finset.mem_filter.mp a.property).2
  have hi : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    have ha := Classical.choose_spec (Finset.mem_filter.mp a.property).2
    have hb := Classical.choose_spec (Finset.mem_filter.mp b.property).2
    have hq : Q.val (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ s) l a.val 0 0)=
        Q.val (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ s) l b.val 0 0) :=
      ha.trans ((congrArg (retainedSlot τ l s) h).trans hb.symm)
    exact (MultiWalkSource.gramSlot_injective (MultiWalkChart.sourceDegree τ s) l
      (Q.val.injective hq)).1
  have h := Nat.card_le_card_of_injective enc hi
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

/-- The probe itself is the actual large-PT witness. Distinct edges have
distinct probes, so there is no independent address multiplicity. -/
theorem largeProbeEdges_card_le_largePairSlots
    (τ : I  →  FramedShape) (l : I → ℕ) (s : I → Fin 2) (hshape : ∀ b, ProperHorizontalShape (τ b))
    (Q : NativeRaw τ l s) :
    (largeProbeEdges τ l s hshape Q).card   ≤  
      (largePairSlots (rawSlotMatching τ l s (actualRaw τ l s Q))
        (mixedAngularMatching τ l s hshape)).card := by
  let enc : {a // a ∈ largeProbeEdges τ l s hshape Q}  → 
      {z // z ∈ largePairSlots (rawSlotMatching τ l s (actualRaw τ l s Q))
        (mixedAngularMatching τ l s hshape)} :=
    fun a => ⟨probe τ l s a.val,(Finset.mem_filter.mp a.property).2⟩
  have hi : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    have hh : MultiWalkChart.slotEquiv τ s l
        (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ s) l a.val 0 0)=
        MultiWalkChart.slotEquiv τ s l
          (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ s) l b.val 0 0) :=
      congrArg Subtype.val h
    exact (MultiWalkSource.gramSlot_injective (MultiWalkChart.sourceDegree τ s) l
      ((MultiWalkChart.slotEquiv τ s l).injective hh)).1
  have h := Nat.card_le_card_of_injective enc hi
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

theorem dirtyEdges_card_le_failure_cards
    (τ : I  →  FramedShape) (l : I → ℕ) (s : I → Fin 2) (Q : NativeRaw τ l s)
    (Y : GeneratedLabels τ l s (actualRaw τ l s Q) d m)
    (hshape : ∀ b, ProperHorizontalShape (τ b)) :
    Nat.card (MultiWalkSource.DirtyEdge (MultiWalkChart.sourceDegree τ s) l Q)   ≤  
      (badCircleEdges τ l s Q).card+(retainedHitEdges τ l s Q).card+(largeProbeEdges τ l s hshape Q).card := by
  let D := Finset.univ.filter (fun a : MultiWalkSource.Edge l =>
    ¬∃ b,MultiWalkSource.CleanPartner (MultiWalkChart.sourceDegree τ s) l Q a b)
  have hD : Nat.card (MultiWalkSource.DirtyEdge (MultiWalkChart.sourceDegree τ s) l Q)=D.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hs : D ⊆ badCircleEdges τ l s Q ∪ retainedHitEdges τ l s Q ∪ largeProbeEdges τ l s hshape Q := by
    intro a ha
    rcases dirtyEdge_failure_cover τ l s Q Y hshape a (Finset.mem_filter.mp ha).2 with h|h|h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  rw [hD]
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

/-- The complete actual dirty cover retains the original source-slot
coefficient and excludes empty inactive circles from its fault count. -/
theorem dirtyEdges_card_le_resources (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (Q : NativeRaw τ l s)
    (Y : GeneratedLabels τ l s (actualRaw τ l s Q) d m)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (hNL : Stationary.ActualNoLeadingOn τ l s Finset.univ (actualRaw τ l s Q)) :
    Nat.card (MultiWalkSource.DirtyEdge (MultiWalkChart.sourceDegree τ s) l Q)  ≤ 
      4*(∑b : I,(τ b).squares)+4*Fintype.card I+
      3*quotientContinuationCost (circleSetoid τ l s (actualRaw τ l s Q))+
      2*(largePairSlots (rawSlotMatching τ l s (actualRaw τ l s Q))
        (mixedAngularMatching τ l s hshape)).card := by
  have hD := dirtyEdges_card_le_failure_cards τ l s Q Y hshape
  have hloop := Stationary.GeneratedLabels.no_gramInternalLoop_of_noLeading
    τ l s (actualRaw τ l s Q) Y hNL
  have hC := badCircleEdges_card_le_resources τ l s Q Y hshape hloop
  have hR := (retainedHitEdges_card_le_original_slots τ l s Q).trans
    (retainedSlots_card_le τ s hshape)
  have hA := largeProbeEdges_card_le_largePairSlots τ l s hshape Q
  omega

private theorem native_noSingletonRows (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (Q : NativeRaw τ l s)
    (Y : GeneratedLabels τ l s (actualRaw τ l s Q) d m)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (hNL : Stationary.ActualNoLeadingOn τ l s Finset.univ (actualRaw τ l s Q))
    (hR : Stationary.ActualNoLaterSingletonOn τ l s Finset.univ (actualRaw τ l s Q)) :
    MultiWalkSource.NoSingletonRows (MultiWalkChart.sourceDegree τ s)
      (MultiWalkChart.sourceAttachment τ) l Q := by
  have h := (Stationary.GeneratedLabels.common_reduced_domain
    τ l s (actualRaw τ l s Q) Y hshape hNL hR).1
  unfold MultiWalkSource.NoSingletonRows NoSingletonPhysicalRows at *
  rw [MultiWalkChart.rowSetoid_eq]
  exact h

private theorem mixed_run_start_charge (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (Q : NativeRaw τ l s)
    (Y : GeneratedLabels τ l s (actualRaw τ l s Q) d m)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (hNL : Stationary.ActualNoLeadingOn τ l s Finset.univ (actualRaw τ l s Q))
    (hR : Stationary.ActualNoLaterSingletonOn τ l s Finset.univ (actualRaw τ l s Q))
    (q : ℕ) (hcopies : Fintype.card I=2*q) :
    (Fintype.card I : ℤ)+
      (Nat.card (MultiWalkSource.DirtyEdge (MultiWalkChart.sourceDegree τ s) l Q) : ℤ)+
      3*(quotientContinuationCost (MultiWalkSource.rowSetoid (MultiWalkChart.sourceDegree τ s)
        (MultiWalkChart.sourceAttachment τ) l Q) : ℤ)  ≤ 
      4*((∑b : I,(τ b).squares) : ℤ)+5*(Fintype.card I : ℤ)+
        306*(scalarOwnExcess τ l s (actualRaw τ l s Q) q : ℤ) := by
  let Z := Y.toNumeric
  have hD := dirtyEdges_card_le_resources τ l s Q Y hshape hNL
  have hcont := Stationary.GeneratedLabels.common_reduced_continuation_le
    τ l s (actualRaw τ l s Q) Y hshape hNL hR q hcopies
  have hL := mixedLargePairSlots_and_activeCopies_charge τ l Z.sourceRows Z.sourceCircles
    Z.walkRows Z.gramCircles (fun b => (s b,Z.rootCircle b)) Z.pairing hshape Z.gram_distinct q hcopies
  change ((largePairSlots (rawSlotMatching τ l s (actualRaw τ l s Q))
    (mixedAngularMatching τ l s hshape)).card : ℤ)+10*(Nat.card {b : I //s b=0} : ℤ)  ≤ 
      60*(mixedRawDimensionDeficit τ l s (actualRaw τ l s Q)+(q : ℤ)) at hL
  have hv := scalarOwnExcess_spec τ l s (actualRaw τ l s Q) Y hshape q hcopies
  have hr : (0 : ℤ)  ≤  quotientContinuationCost (rowSetoid τ l s (actualRaw τ l s Q)) := by
    exact_mod_cast Nat.zero_le _
  have ha : (0 : ℤ)  ≤  (Nat.card {b : I //s b=0} : ℤ) := by exact_mod_cast Nat.zero_le _
  have hDi : (Nat.card (MultiWalkSource.DirtyEdge (MultiWalkChart.sourceDegree τ s) l Q) : ℤ)  ≤ 
      4*((∑b : I,(τ b).squares) : ℤ)+4*(Fintype.card I : ℤ)+
      3*(quotientContinuationCost (circleSetoid τ l s (actualRaw τ l s Q)) : ℤ)+
      2*((largePairSlots (rawSlotMatching τ l s (actualRaw τ l s Q))
        (mixedAngularMatching τ l s hshape)).card : ℤ) := by exact_mod_cast hD
  have hsum : (∑b : I,((τ b).squares : ℤ))=(((∑b : I,(τ b).squares) : ℕ) : ℤ) := by
    simp only [Nat.cast_sum]
  rw [MultiWalkChart.rowSetoid_eq]
  dsimp only [actualRaw] at *
  omega

theorem cleanRunLabels_le_scalar_excess (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (Q : NativeRaw τ l s)
    (Y : GeneratedLabels τ l s (actualRaw τ l s Q) d m)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (hNL : Stationary.ActualNoLeadingOn τ l s Finset.univ (actualRaw τ l s Q))
    (hR : Stationary.ActualNoLaterSingletonOn τ l s Finset.univ (actualRaw τ l s Q))
    (q : ℕ) (hcopies : Fintype.card I=2*q) {N : ℕ}
    (E : MultiWalkSource.CleanRunLabels (MultiWalkChart.sourceDegree τ s)
      (MultiWalkChart.sourceAttachment τ) l Q N) :
    N  ≤  2*(∑b : I,(τ b).squares)+3*Fintype.card I+
      153*scalarOwnExcess τ l s (actualRaw τ l s Q) q := by
  have hrows := native_noSingletonRows τ l s Q Y hshape hNL hR
  have hs := MultiWalkSource.two_mul_cleanRunLabels_le_dirty_row_charge
    (MultiWalkChart.sourceDegree τ s) (MultiWalkChart.sourceAttachment τ) l Q hrows E
  have hc := mixed_run_start_charge τ l s Q Y hshape hNL hR q hcopies
  have hsum : (∑b : I,((τ b).squares : ℤ))=(((∑b : I,(τ b).squares) : ℕ) : ℤ) := by
    simp only [Nat.cast_sum]
  omega

/-- The length bound is proved on the SAME actual zero-unit terminal,
not by assuming excess is invariant under stripping. -/
theorem no_units_length_le_scalar_excess (τ : I → FramedShape) (s : I → Fin 2)
    {N : ℕ} (X : SourceClean.State τ s N) (Y : SourceClean.Numeric τ s X d m)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hR : SourceClean.Reduced τ s X)
    (q : ℕ) (hcopies : Fintype.card I=2*q) (hz : ∀i,X.units i=0) :
    (∑b : I,X.length b)  ≤  8*(∑b : I,(τ b).squares)+9*Fintype.card I+
      612*scalarOwnExcess τ X.length s (SourceClean.actualRaw τ s X) q := by
  let P := SourceClean.actualRaw τ s X
  let Z := Y.toNumeric
  have hb := MultiWalkSource.RawCleanUnitState.no_units_total_le_dirty_row_charge X hz
  rw [MultiWalkChart.rowSetoid_eq] at hb
  have hD := dirtyEdges_card_le_resources τ X.length s X.raw Y hshape hR.1
  have hcont := Stationary.GeneratedLabels.common_reduced_continuation_le
    τ X.length s P Y hshape hR.1 hR.2 q hcopies
  have hL := mixedLargePairSlots_and_activeCopies_charge τ X.length Z.sourceRows Z.sourceCircles
    Z.walkRows Z.gramCircles (fun b => (s b,Z.rootCircle b)) Z.pairing hshape Z.gram_distinct q hcopies
  change ((largePairSlots (rawSlotMatching τ X.length s P)
    (mixedAngularMatching τ X.length s hshape)).card : ℤ)+10*(Nat.card {b : I //s b=0} : ℤ)  ≤ 
      60*(mixedRawDimensionDeficit τ X.length s P+(q : ℤ)) at hL
  have hv := scalarOwnExcess_spec τ X.length s P Y hshape q hcopies
  have hr : (0 : ℤ)  ≤  quotientContinuationCost (rowSetoid τ X.length s P) := by
    exact_mod_cast Nat.zero_le _
  have ha : (0 : ℤ)  ≤  (Nat.card {b : I //s b=0} : ℤ) := by exact_mod_cast Nat.zero_le _
  have hDi : (Nat.card (MultiWalkSource.DirtyEdge (MultiWalkChart.sourceDegree τ s) X.length X.raw) : ℤ)  ≤ 
      4*((∑b : I,(τ b).squares) : ℤ)+4*(Fintype.card I : ℤ)+
      3*(quotientContinuationCost (circleSetoid τ X.length s P) : ℤ)+
      2*((largePairSlots (rawSlotMatching τ X.length s P)
        (mixedAngularMatching τ X.length s hshape)).card : ℤ) := by exact_mod_cast hD
  have hbi : (((∑b : I,X.length b) : ℕ) : ℤ)  ≤ 
      2*(Nat.card (MultiWalkSource.DirtyEdge (MultiWalkChart.sourceDegree τ s) X.length X.raw) : ℤ)+
        (Fintype.card I : ℤ)+3*(quotientContinuationCost (rowSetoid τ X.length s P) : ℤ) := by
    exact_mod_cast hb
  have hh : (((∑b : I,X.length b) : ℕ) : ℤ)  ≤ 
      8*((∑b : I,(τ b).squares) : ℤ)+9*(Fintype.card I : ℤ)+
      612*(scalarOwnExcess τ X.length s P q : ℤ) := by
    dsimp only [P,actualRaw,SourceClean.actualRaw] at *
    omega
  exact_mod_cast hh

end ScalarSourceDirty
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
