import graph.offdiag.schur.multi_walk_clean_chart
import graph.offdiag.schur.actual.reduced_domain
import graph.offdiag.schur.endpoint.pt_count
import graph.finite.quotient.singleton_sector_counts
import graph.multi.walk.clean.terminal_size_bound

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.OriginalSourceDirty
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I] {d m : ℕ}

abbrev NativeRaw (τ : I  →  FramedShape) (l : I  →  ℕ) :=
  MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ (fun _ => 0)) l
abbrev RetainedSlots (τ : I  →  FramedShape) :=
  GlobalSlots (MultiWalkChart.sourceDegree τ (fun _ => 0))
noncomputable def actualRaw (τ : I  →  FramedShape) (l : I  →  ℕ) (Q : NativeRaw τ l) :=
  MultiWalkChart.rawPairingEquiv τ (fun _ => 0) l Q

def retainedSlot (τ : I  →  FramedShape) (l : I  →  ℕ) (z : RetainedSlots τ) :
    GlobalSlots (MultiWalkSource.degree (MultiWalkChart.sourceDegree τ (fun _ => 0)) l) :=
  ⟨.inl z.1,z.2⟩

private def retainedZeroSlotEquiv (τ : I  →  FramedShape) :
    RetainedSlots τ ≃ GlobalSlots (MultiWalkSource.degree
      (MultiWalkChart.sourceDegree τ (fun _ => 0)) (fun _ : I => 0)) where
  toFun := retainedSlot τ (fun _ => 0)
  invFun z := match z with
    | ⟨.inl f,t⟩ => ⟨f,t⟩
    | ⟨.inr ⟨_,(e,_)⟩,_⟩ => Fin.elim0 e
  left_inv z := rfl
  right_inv z := by
    rcases z with ⟨f,t⟩
    cases f with
    | inl f => rfl
    | inr f => rcases f with ⟨b,e,u⟩;exact Fin.elim0 e

/-- Exactly the original source slots, two H1 boundary factors and the
active H2 output factor. Free walk lengths do not enter this carrier. -/
theorem retainedSlots_card (τ : I  →  FramedShape)
    (hshape : ∀ b, ProperHorizontalShape (τ b)) :
    Nat.card (RetainedSlots τ)=4*(∑ b : I,(τ b).squares)+4*Fintype.card I := by
  have h := Nat.card_congr ((retainedZeroSlotEquiv τ).trans
    (MultiWalkChart.slotEquiv τ (fun _ => 0) (fun _ => 0)))
  rw [schurOriginalSlots_card τ (fun _ => 0) hshape,
    schurPhysicalRow_card] at h
  simpa only [Finset.sum_const_zero,Nat.add_zero,Nat.mul_add] using h

def probe (τ : I  →  FramedShape) (l : I  →  ℕ) (a : MultiWalkSource.Edge l) :
    GlobalSlots (sectorDegree τ l (fun _ => 0)) :=
  gramEdgeSlot τ l (fun _ => 0) a 0 0

noncomputable def badCircleEdges (τ : I  →  FramedShape) (l : I  →  ℕ) (Q : NativeRaw τ l) :
    Finset (MultiWalkSource.Edge l) :=
  Finset.univ.filter (fun a => ∃ u : Fin 2,
    (quotientPhysicalSupport (circleSetoid τ l (fun _ => 0) (actualRaw τ l Q))
      (Quotient.mk _ (.inr (.inl ⟨a.1,(a.2,u)⟩)))).card  ≠  2)

noncomputable def retainedHitEdges (τ : I  →  FramedShape) (l : I  →  ℕ) (Q : NativeRaw τ l) :
    Finset (MultiWalkSource.Edge l) :=
  Finset.univ.filter (fun a => ∃ z : RetainedSlots τ,
    Q.val (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ (fun _ => 0)) l a 0 0)=
      retainedSlot τ l z)

noncomputable def largeProbeEdges (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀ b, ProperHorizontalShape (τ b)) (Q : NativeRaw τ l) :
    Finset (MultiWalkSource.Edge l) :=
  Finset.univ.filter (fun a => probe τ l a ∈ largePairSlots
    (rawSlotMatching τ l (fun _ => 0) (actualRaw τ l Q))
    (mixedAngularMatching τ l (fun _ => 0) hshape))

omit [Fintype I] in
private theorem slot_retained_or_gram (τ : I  →  FramedShape) (l : I  →  ℕ)
    (z : GlobalSlots (MultiWalkSource.degree (MultiWalkChart.sourceDegree τ (fun _ => 0)) l)) :
    (∃ w : RetainedSlots τ,z=retainedSlot τ l w) ∨
      ∃ a : MultiWalkSource.Edge l, ∃ u t : Fin 2,
        z=MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ (fun _ => 0)) l a u t := by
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
    (τ : I  →  FramedShape) (l : I  →  ℕ) (P : RawPairing τ l (fun _ => 0))
    (Y : GeneratedLabels τ l (fun _ => 0) P d m)
    (a b : MultiWalkSource.Edge l) (v t : Fin 2)
    (hC : ∀ u : Fin 2,(quotientPhysicalSupport (circleSetoid τ l (fun _ => 0) P)
      (Quotient.mk _ (.inr (.inl ⟨a.1,(a.2,u)⟩)))).card=2)
    (hm : P.val (gramEdgeSlot τ l (fun _ => 0) a 0 0)=
      gramEdgeSlot τ l (fun _ => 0) b v t) : a  ≠  b := by
  intro hab
  subst b
  have hq := Quotient.sound (circleSetoid_mate τ l (fun _ => 0) P
    (gramEdgeSlot τ l (fun _ => 0) a 0 0))
  rw [hm] at hq
  simp only [gramEdgeSlot,gramCircleSlot_circle] at hq
  fin_cases v
  · apply normalGramCircle_mate_ne τ l (fun _ => 0) P a.1 a.2 0 (hC 0)
      (gramCircleSlot τ l (fun _ => 0) a.1 a.2 0 0)
      (gramCircleSlot_circle τ l (fun _ => 0) a.1 a.2 0 0)
    change factorCircle τ l (P.val (gramEdgeSlot τ l (fun _ => 0) a 0 0)).1=
      (.inr (.inl ⟨a.1,(a.2,0)⟩) : Circle τ l)
    have hm0 : P.val (gramEdgeSlot τ l (fun _ => 0) a 0 0)=
        gramEdgeSlot τ l (fun _ => 0) a 0 t := hm
    rw [hm0]
    exact gramCircleSlot_circle τ l (fun _ => 0) a.1 a.2 0 t
  · change Quotient.mk (circleSetoid τ l (fun _ => 0) P) (.inr (.inl ⟨a.1,(a.2,1)⟩))=
      Quotient.mk _ (.inr (.inl ⟨a.1,(a.2,0)⟩)) at hq
    exact Y.gram_distinct a.1 a.2 (congrArg Y.circle hq.symm)

private theorem clean_of_normal_probe
    (τ : I  →  FramedShape) (l : I  →  ℕ) (Q : NativeRaw τ l)
    (Y : GeneratedLabels τ l (fun _ => 0) (actualRaw τ l Q) d m)
    (hshape : ∀ b, ProperHorizontalShape (τ b))
    (a b : MultiWalkSource.Edge l) (v t : Fin 2)
    (hC : ∀ u : Fin 2,(quotientPhysicalSupport (circleSetoid τ l (fun _ => 0) (actualRaw τ l Q))
      (Quotient.mk _ (.inr (.inl ⟨a.1,(a.2,u)⟩)))).card=2)
    (hn : probe τ l a ∉ largePairSlots
      (rawSlotMatching τ l (fun _ => 0) (actualRaw τ l Q))
      (mixedAngularMatching τ l (fun _ => 0) hshape))
    (hm : Q.val (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ (fun _ => 0)) l a 0 0)=
      MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ (fun _ => 0)) l b v t) :
    MultiWalkSource.CleanPartner (MultiWalkChart.sourceDegree τ (fun _ => 0)) l Q a b := by
  let Z := Y.toNumeric
  have hPT := mixedAngular_no_common_mate τ l Z.sourceRows Z.sourceCircles Z.walkRows
    Z.gramCircles (fun b => (0,Z.rootCircle b)) Z.pairing hshape Z.gram_distinct
  have hactual := MultiWalkChart.rawPairingEquiv_mate τ (fun _ => 0) l Q
    (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ (fun _ => 0)) l a 0 0)
  rw [MultiWalkChart.slotEquiv_gramSlot,hm,MultiWalkChart.slotEquiv_gramSlot] at hactual
  have hab := normal_entered_ne_self τ l (actualRaw τ l Q) Y a b v t hC hactual
  have hclean := cleanGramPartner_of_normal_entered τ l (fun _ => 0) hshape
    (actualRaw τ l Q) hPT a.1 b.1 a.2 b.2 hab 0 v 0 t hn hC hactual
  exact (MultiWalkChart.cleanPartner_iff τ (fun _ => 0) l Q a b).mpr hclean

/-- ACTUAL original dirty-edge cover. Normality and the one genuine
probe reconstruct the complete clean cell; no decoder is supplied. -/
theorem dirtyEdge_failure_cover
    (τ : I  →  FramedShape) (l : I  →  ℕ) (Q : NativeRaw τ l)
    (Y : GeneratedLabels τ l (fun _ => 0) (actualRaw τ l Q) d m)
    (hshape : ∀ b, ProperHorizontalShape (τ b)) (a : MultiWalkSource.Edge l)
    (hd : ¬∃ b,MultiWalkSource.CleanPartner (MultiWalkChart.sourceDegree τ (fun _ => 0)) l Q a b) :
    a ∈ badCircleEdges τ l Q ∨ a ∈ retainedHitEdges τ l Q ∨ a ∈ largeProbeEdges τ l hshape Q := by
  by_cases hC : ∀ u : Fin 2,(quotientPhysicalSupport
    (circleSetoid τ l (fun _ => 0) (actualRaw τ l Q))
    (Quotient.mk _ (.inr (.inl ⟨a.1,(a.2,u)⟩)))).card=2
  · rcases slot_retained_or_gram τ l
      (Q.val (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ (fun _ => 0)) l a 0 0)) with
      ⟨z,hz⟩|⟨b,v,t,hm⟩
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz⟩))
    · by_cases hn : a ∈ largeProbeEdges τ l hshape Q
      · exact Or.inr (Or.inr hn)
      · have hp : probe τ l a ∉ largePairSlots
          (rawSlotMatching τ l (fun _ => 0) (actualRaw τ l Q))
          (mixedAngularMatching τ l (fun _ => 0) hshape) := by
          intro h
          exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        exact False.elim (hd ⟨b,clean_of_normal_probe τ l Q Y hshape a b v t hC hp hm⟩)
  · push Not at hC
    exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hC⟩)

theorem badCircleEdges_card_le_nonregular (τ : I  →  FramedShape) (l : I  →  ℕ) (Q : NativeRaw τ l) :
    (badCircleEdges τ l Q).card  ≤ 
      (QuotientNormalCut.nonregularRows (circleSetoid τ l (fun _ => 0) (actualRaw τ l Q))).card := by
  let ports : {a // a ∈ badCircleEdges τ l Q}  →  Fin 2 :=
    fun a => Classical.choose (Finset.mem_filter.mp a.property).2
  let enc : {a // a ∈ badCircleEdges τ l Q}  → 
      {c // c ∈ QuotientNormalCut.nonregularRows
        (circleSetoid τ l (fun _ => 0) (actualRaw τ l Q))} := fun a =>
    ⟨.inr (.inl ⟨a.val.1,(a.val.2,ports a)⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Classical.choose_spec (Finset.mem_filter.mp a.property).2⟩⟩
  have hi : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    have hh := Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h))
    exact congrArg (fun c : VerticalRootPairGramWick.GramCircles l => (⟨c.1,c.2.1⟩ : MultiWalkSource.Edge l)) hh
  have h := Nat.card_le_card_of_injective enc hi
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

/-- Each entered retained receiver is its actual original Gaussian slot.
Pairing injectivity recovers the original Gram edge from that receiver. -/
theorem retainedHitEdges_card_le_original_slots
    (τ : I  →  FramedShape) (l : I  →  ℕ) (Q : NativeRaw τ l) :
    (retainedHitEdges τ l Q).card  ≤  Nat.card (RetainedSlots τ) := by
  let enc : {a // a ∈ retainedHitEdges τ l Q}  →  RetainedSlots τ :=
    fun a => Classical.choose (Finset.mem_filter.mp a.property).2
  have hi : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    have ha := Classical.choose_spec (Finset.mem_filter.mp a.property).2
    have hb := Classical.choose_spec (Finset.mem_filter.mp b.property).2
    have hq : Q.val (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ (fun _ => 0)) l a.val 0 0)=
        Q.val (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ (fun _ => 0)) l b.val 0 0) :=
      ha.trans ((congrArg (retainedSlot τ l) h).trans hb.symm)
    exact (MultiWalkSource.gramSlot_injective (MultiWalkChart.sourceDegree τ (fun _ => 0)) l
      (Q.val.injective hq)).1
  have h := Nat.card_le_card_of_injective enc hi
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

/-- The probe itself is the actual large-PT witness. Distinct edges have
distinct probes, so there is no independent address multiplicity. -/
theorem largeProbeEdges_card_le_largePairSlots
    (τ : I  →  FramedShape) (l : I  →  ℕ) (hshape : ∀ b, ProperHorizontalShape (τ b))
    (Q : NativeRaw τ l) :
    (largeProbeEdges τ l hshape Q).card  ≤ 
      (largePairSlots (rawSlotMatching τ l (fun _ => 0) (actualRaw τ l Q))
        (mixedAngularMatching τ l (fun _ => 0) hshape)).card := by
  let enc : {a // a ∈ largeProbeEdges τ l hshape Q}  → 
      {z // z ∈ largePairSlots (rawSlotMatching τ l (fun _ => 0) (actualRaw τ l Q))
        (mixedAngularMatching τ l (fun _ => 0) hshape)} :=
    fun a => ⟨probe τ l a.val,(Finset.mem_filter.mp a.property).2⟩
  have hi : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    have hh : MultiWalkChart.slotEquiv τ (fun _ => 0) l
        (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ (fun _ => 0)) l a.val 0 0)=
        MultiWalkChart.slotEquiv τ (fun _ => 0) l
          (MultiWalkSource.gramSlot (MultiWalkChart.sourceDegree τ (fun _ => 0)) l b.val 0 0) :=
      congrArg Subtype.val h
    exact (MultiWalkSource.gramSlot_injective (MultiWalkChart.sourceDegree τ (fun _ => 0)) l
      ((MultiWalkChart.slotEquiv τ (fun _ => 0) l).injective hh)).1
  have h := Nat.card_le_card_of_injective enc hi
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

theorem dirtyEdges_card_le_failure_cards
    (τ : I  →  FramedShape) (l : I  →  ℕ) (Q : NativeRaw τ l)
    (Y : GeneratedLabels τ l (fun _ => 0) (actualRaw τ l Q) d m)
    (hshape : ∀ b, ProperHorizontalShape (τ b)) :
    Nat.card (MultiWalkSource.DirtyEdge (MultiWalkChart.sourceDegree τ (fun _ => 0)) l Q)  ≤ 
      (badCircleEdges τ l Q).card+(retainedHitEdges τ l Q).card+(largeProbeEdges τ l hshape Q).card := by
  let D := Finset.univ.filter (fun a : MultiWalkSource.Edge l =>
    ¬∃ b,MultiWalkSource.CleanPartner (MultiWalkChart.sourceDegree τ (fun _ => 0)) l Q a b)
  have hD : Nat.card (MultiWalkSource.DirtyEdge (MultiWalkChart.sourceDegree τ (fun _ => 0)) l Q)=D.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hs : D ⊆ badCircleEdges τ l Q ∪ retainedHitEdges τ l Q ∪ largeProbeEdges τ l hshape Q := by
    intro a ha
    rcases dirtyEdge_failure_cover τ l Q Y hshape a (Finset.mem_filter.mp ha).2 with h|h|h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  rw [hD]
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

/-- All source-size dependence is exactly the real retained slot count.
The large-PT term and singleton circles are still explicit. -/
theorem dirtyEdges_card_le_continuation_singletons_original_slots
    (τ : I  →  FramedShape) (l : I  →  ℕ) (Q : NativeRaw τ l)
    (Y : GeneratedLabels τ l (fun _ => 0) (actualRaw τ l Q) d m)
    (hshape : ∀ b, ProperHorizontalShape (τ b)) :
    Nat.card (MultiWalkSource.DirtyEdge (MultiWalkChart.sourceDegree τ (fun _ => 0)) l Q)  ≤ 
      3*quotientContinuationCost (circleSetoid τ l (fun _ => 0) (actualRaw τ l Q))+
      (quotientSingletonClasses (circleSetoid τ l (fun _ => 0) (actualRaw τ l Q))).card+
      4*(∑ b : I,(τ b).squares)+4*Fintype.card I+
      (largePairSlots (rawSlotMatching τ l (fun _ => 0) (actualRaw τ l Q))
        (mixedAngularMatching τ l (fun _ => 0) hshape)).card := by
  have hD := dirtyEdges_card_le_failure_cards τ l Q Y hshape
  have hC := (badCircleEdges_card_le_nonregular τ l Q).trans
    (QuotientNormalCut.nonregularRows_card_le _)
  have hR := retainedHitEdges_card_le_original_slots τ l Q
  rw [retainedSlots_card τ hshape] at hR
  have hA := largeProbeEdges_card_le_largePairSlots τ l hshape Q
  omega

private theorem largePairSlots_le_twenty_slack
    (τ : I  →  FramedShape) (l : I  →  ℕ) (Q : NativeRaw τ l)
    (Y : GeneratedLabels τ l (fun _ => 0) (actualRaw τ l Q) d m)
    (hshape : ∀ b, ProperHorizontalShape (τ b)) :
    ((largePairSlots (rawSlotMatching τ l (fun _ => 0) (actualRaw τ l Q))
      (mixedAngularMatching τ l (fun _ => 0) hshape)).card : ℤ)  ≤ 
      20*(sourceAngularPairSlack τ l hshape (actualRaw τ l Q) : ℤ) := by
  let Z := Y.toNumeric
  have hL := mixedLargePairSlots_card_le_ten_slack τ l Z.sourceRows Z.sourceCircles Z.walkRows
    Z.gramCircles (fun b => (0,Z.rootCircle b)) Z.pairing hshape Z.gram_distinct
  change ((largePairSlots (rawSlotMatching τ l (fun _ => 0) (actualRaw τ l Q))
    (mixedAngularMatching τ l (fun _ => 0) hshape)).card : ℤ)  ≤ 
      10*mixedPairSlackTwice τ l (fun _ => 0) hshape (actualRaw τ l Q) at hL
  have ht := sourceAngularPairSlack_eq_half_mixedTwice τ l Z.sourceRows Z.sourceCircles Z.walkRows
    Z.gramCircles Z.rootCircle Z.pairing hshape Z.gram_distinct
  change mixedPairSlackTwice τ l (fun _ => 0) hshape (actualRaw τ l Q)=
    2*(sourceAngularPairSlack τ l hshape (actualRaw τ l Q) : ℤ) at ht
  rw [ht] at hL
  linarith

theorem dirtyEdges_card_le_original_squares_slack
    (τ : I  →  FramedShape) (l : I  →  ℕ) (Q : NativeRaw τ l)
    (Y : GeneratedLabels τ l (fun _ => 0) (actualRaw τ l Q) d m)
    (hshape : ∀ b, ProperHorizontalShape (τ b))
    (hNL : Stationary.ActualNoLeadingOn τ l (fun _ => 0) Finset.univ (actualRaw τ l Q)) :
    (Nat.card (MultiWalkSource.DirtyEdge (MultiWalkChart.sourceDegree τ (fun _ => 0)) l Q) : ℤ)  ≤ 
      3*(quotientContinuationCost (circleSetoid τ l (fun _ => 0) (actualRaw τ l Q)) : ℤ)+
      4*((∑ b : I,(τ b).squares) : ℤ)+4*(Fintype.card I : ℤ)+
      40*(sourceAngularPairSlack τ l hshape (actualRaw τ l Q) : ℤ) := by
  let Z := Y.toNumeric
  have hloop := Stationary.GeneratedLabels.no_gramInternalLoop_of_noLeading
    τ l (fun _ => 0) (actualRaw τ l Q) Y hNL
  have hC := mixed_singletonCircles_card_le_largePairSlots_add_inactive τ l (fun _ => 0)
    Z.sourceRows Z.sourceCircles Z.walkRows Z.gramCircles Z.rootCircle Z.pairing hshape Z.gram_distinct hloop
  change (quotientSingletonClasses (circleSetoid τ l (fun _ => 0) (actualRaw τ l Q))).card  ≤ 
    (largePairSlots (rawSlotMatching τ l (fun _ => 0) (actualRaw τ l Q))
      (mixedAngularMatching τ l (fun _ => 0) hshape)).card+
        Nat.card {b : I // (fun _ : I => (0 : Fin 2)) b  ≠  0} at hC
  have hz : Nat.card {b : I // (fun _ : I => (0 : Fin 2)) b  ≠  0}=0 := by
    apply Nat.card_eq_zero.mpr
    exact Or.inl ⟨fun b => b.property rfl⟩
  rw [hz,Nat.add_zero] at hC
  have hD := dirtyEdges_card_le_continuation_singletons_original_slots τ l Q Y hshape
  have hL := largePairSlots_le_twenty_slack τ l Q Y hshape
  have hsum : (∑ b : I,((τ b).squares : ℤ))=(((∑ b : I,(τ b).squares) : ℕ) : ℤ) := by
    simp only [Nat.cast_sum]
  omega

noncomputable def surplus (τ : I  →  FramedShape) (l : I  →  ℕ) (Q : NativeRaw τ l) (q : ℕ) : ℕ :=
  (generatedComponentDeficit τ l (fun _ => 0) (actualRaw τ l Q)-(q : ℤ)-1).toNat

theorem surplus_spec
    (τ : I  →  FramedShape) (l : I  →  ℕ) (Q : NativeRaw τ l)
    (Y : GeneratedLabels τ l (fun _ => 0) (actualRaw τ l Q) d m)
    (hshape : ∀ b, ProperHorizontalShape (τ b)) (q : ℕ) (hcopies : Fintype.card I=2*q)
    (hP : ¬HasSingleRootConstraintComponent τ l (fun _ => 0) (actualRaw τ l Q)) :
    (surplus τ l Q q : ℤ)=generatedComponentDeficit τ l (fun _ => 0) (actualRaw τ l Q)-(q : ℤ)-1 := by
  let Z := Y.toNumeric
  have h := schurSource_surviving_component_gap_add_pair_slack τ l Z.sourceRows Z.sourceCircles
    Z.walkRows Z.gramCircles Z.rootCircle Z.pairing hshape Z.gram_distinct q hcopies hP
  change (q : ℤ)+1+(sourceAngularPairSlack τ l hshape (actualRaw τ l Q) : ℤ)  ≤ 
    generatedComponentDeficit τ l (fun _ => 0) (actualRaw τ l Q) at h
  have hn : 0  ≤  generatedComponentDeficit τ l (fun _ => 0) (actualRaw τ l Q)-(q : ℤ)-1 := by omega
  unfold surplus
  exact Int.toNat_of_nonneg hn

private theorem original_run_start_charge
    (τ : I  →  FramedShape) (l : I  →  ℕ) (Q : NativeRaw τ l)
    (Y : GeneratedLabels τ l (fun _ => 0) (actualRaw τ l Q) d m)
    (hshape : ∀ b, ProperHorizontalShape (τ b))
    (hNL : Stationary.ActualNoLeadingOn τ l (fun _ => 0) Finset.univ (actualRaw τ l Q))
    (hR : Stationary.ActualNoLaterSingletonOn τ l (fun _ => 0) Finset.univ (actualRaw τ l Q))
    (q : ℕ) (hcopies : Fintype.card I=2*q)
    (hP : ¬HasSingleRootConstraintComponent τ l (fun _ => 0) (actualRaw τ l Q)) :
    (Fintype.card I : ℤ)+
      (Nat.card (MultiWalkSource.DirtyEdge (MultiWalkChart.sourceDegree τ (fun _ => 0)) l Q) : ℤ)+
      3*(quotientContinuationCost (MultiWalkSource.rowSetoid (MultiWalkChart.sourceDegree τ (fun _ => 0))
        (MultiWalkChart.sourceAttachment τ) l Q) : ℤ)  ≤ 
      4*((∑ b : I,(τ b).squares) : ℤ)+5*(Fintype.card I : ℤ)+106*(surplus τ l Q q : ℤ) := by
  let Z := Y.toNumeric
  have hD := dirtyEdges_card_le_original_squares_slack τ l Q Y hshape hNL
  have hcont := Stationary.GeneratedLabels.common_tracefree_reduced_continuation_le
    τ l (actualRaw τ l Q) Y hshape hNL hR q hcopies hP
  have ht := schurSource_surviving_component_gap_add_pair_slack τ l Z.sourceRows Z.sourceCircles
    Z.walkRows Z.gramCircles Z.rootCircle Z.pairing hshape Z.gram_distinct q hcopies hP
  change (q : ℤ)+1+(sourceAngularPairSlack τ l hshape (actualRaw τ l Q) : ℤ)  ≤ 
    generatedComponentDeficit τ l (fun _ => 0) (actualRaw τ l Q) at ht
  have hu := surplus_spec τ l Q Y hshape q hcopies hP
  have hr : 0  ≤  (quotientContinuationCost (rowSetoid τ l (fun _ => 0) (actualRaw τ l Q)) : ℤ) := by
    exact_mod_cast Nat.zero_le _
  rw [MultiWalkChart.rowSetoid_eq]
  dsimp only [actualRaw] at *
  omega

private theorem native_noSingletonRows
    (τ : I  →  FramedShape) (l : I  →  ℕ) (Q : NativeRaw τ l)
    (Y : GeneratedLabels τ l (fun _ => 0) (actualRaw τ l Q) d m)
    (hshape : ∀ b, ProperHorizontalShape (τ b))
    (hNL : Stationary.ActualNoLeadingOn τ l (fun _ => 0) Finset.univ (actualRaw τ l Q))
    (hR : Stationary.ActualNoLaterSingletonOn τ l (fun _ => 0) Finset.univ (actualRaw τ l Q)) :
    MultiWalkSource.NoSingletonRows (MultiWalkChart.sourceDegree τ (fun _ => 0))
      (MultiWalkChart.sourceAttachment τ) l Q := by
  have h := (Stationary.GeneratedLabels.common_reduced_domain
    τ l (fun _ => 0) (actualRaw τ l Q) Y hshape hNL hR).1
  unfold MultiWalkSource.NoSingletonRows NoSingletonPhysicalRows at *
  rw [MultiWalkChart.rowSetoid_eq]
  exact h

/-- Sharp ORIGINAL-source coefficient: two times the original total
source squares, not a larger constant times that source size. -/
theorem cleanRunCount_le_two_original_squares
    (τ : I  →  FramedShape) (l : I  →  ℕ) (Q : NativeRaw τ l)
    (Y : GeneratedLabels τ l (fun _ => 0) (actualRaw τ l Q) d m)
    (hshape : ∀ b, ProperHorizontalShape (τ b))
    (hNL : Stationary.ActualNoLeadingOn τ l (fun _ => 0) Finset.univ (actualRaw τ l Q))
    (hR : Stationary.ActualNoLaterSingletonOn τ l (fun _ => 0) Finset.univ (actualRaw τ l Q))
    (q : ℕ) (hcopies : Fintype.card I=2*q)
    (hP : ¬HasSingleRootConstraintComponent τ l (fun _ => 0) (actualRaw τ l Q)) :
    MultiWalkSource.cleanRunCount (MultiWalkChart.sourceDegree τ (fun _ => 0))
      (MultiWalkChart.sourceAttachment τ) l Q  ≤ 
      2*(∑ b : I,(τ b).squares)+3*Fintype.card I+53*surplus τ l Q q := by
  have hrows := native_noSingletonRows τ l Q Y hshape hNL hR
  have hstart := MultiWalkSource.two_mul_cleanRunCount_le_dirty_row_charge
    (MultiWalkChart.sourceDegree τ (fun _ => 0)) (MultiWalkChart.sourceAttachment τ) l Q hrows
  have hcharge := original_run_start_charge τ l Q Y hshape hNL hR q hcopies hP
  have hsum : (∑ b : I,((τ b).squares : ℤ))=(((∑ b : I,(τ b).squares) : ℕ) : ℤ) := by
    simp only [Nat.cast_sum]
  omega

/-- The SAME bound applies to every genuine oriented run-label family,
with its actual N; no separate cardinality or labeling oracle is used. -/
theorem cleanRunLabels_le_two_original_squares
    (τ : I  →  FramedShape) (l : I  →  ℕ) (Q : NativeRaw τ l)
    (Y : GeneratedLabels τ l (fun _ => 0) (actualRaw τ l Q) d m)
    (hshape : ∀ b, ProperHorizontalShape (τ b))
    (hNL : Stationary.ActualNoLeadingOn τ l (fun _ => 0) Finset.univ (actualRaw τ l Q))
    (hR : Stationary.ActualNoLaterSingletonOn τ l (fun _ => 0) Finset.univ (actualRaw τ l Q))
    (q : ℕ) (hcopies : Fintype.card I=2*q)
    (hP : ¬HasSingleRootConstraintComponent τ l (fun _ => 0) (actualRaw τ l Q))
    {N : ℕ} (E : MultiWalkSource.CleanRunLabels (MultiWalkChart.sourceDegree τ (fun _ => 0))
      (MultiWalkChart.sourceAttachment τ) l Q N) :
    N  ≤  2*(∑ b : I,(τ b).squares)+3*Fintype.card I+53*surplus τ l Q q := by
  have hrows := native_noSingletonRows τ l Q Y hshape hNL hR
  have hstart := MultiWalkSource.two_mul_cleanRunLabels_le_dirty_row_charge
    (MultiWalkChart.sourceDegree τ (fun _ => 0)) (MultiWalkChart.sourceAttachment τ) l Q hrows E
  have hcharge := original_run_start_charge τ l Q Y hshape hNL hR q hcopies hP
  have hsum : (∑ b : I,((τ b).squares : ℤ))=(((∑ b : I,(τ b).squares) : ℕ) : ℤ) := by
    simp only [Nat.cast_sum]
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.OriginalSourceDirty
