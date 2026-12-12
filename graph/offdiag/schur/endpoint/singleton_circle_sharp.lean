import graph.offdiag.schur.endpoint.quartic_row_chart
import graph.offdiag.schur.endpoint.normal_factor_matching
import graph.offdiag.schur.endpoint.angular_fault_budget

/-!
# Singleton circle sharp

This module collects the following parts, each in its own section:

- `anchor_encoding`: Computed original H2 endpoint seeds on genuine numerical support. The seed is not asserted to determine the remaining original Gram mates.
- `retained_hit_budget`: Actual retained-endpoint hits have a finite original-slot budget. All 4j H2 slots are counted separately, even when their physical rows or numerical coordinates coincide. No source label injection is 
- `singleton_circle_count`: Native singleton circles of the actual centered Schur endpoint family. A singleton Gram circle is allowed numerically. Its original two sides must be mates; actual PT commutation then closes the OTHER
- `singleton_circle_sharp`: No endpoint physical circle can be singleton: its two original slots have the SAME H2 factor color. Removing that branch from the native65 class encoding gives the sharper sC<=20*t resource.
-/

/-! ## `anchor_encoding` -/

section

/-! Computed original H2 endpoint seeds on genuine numerical support.
The seed is not asserted to determine the remaining original Gram mates. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
variable {j d m : ℕ} {l : Fin j → ℕ}

/-- Every target is an actual original Wick slot, including both H2 ordinals. -/
def endpointMateMap (l : Fin j → ℕ) (P : SchurEndpointRawPairing l) :
    SchurCyclicRoot j × Fin 2 → Slot l :=
  fun a => P.val (endpointSlot l a.1.1 a.1.2 a.2)

/-- The signed original PT slack is compared to a specified Nat layer
before it is used as a cardinal exponent. -/
theorem endpointBrokenFactors_card_le_of_slack_le (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m)
    (t : ℕ) (ht : endpointPairSlack l P ≤ (t : ℤ)) :
    (endpointBrokenFactors l P).card ≤ 20*t := by
  have h := endpointBrokenFactors_card_le_twenty_slack P S X
  omega

/-- The same numerical word supplies the normal factor pairing and twist.
The Nat layer t is related explicitly to the actual integer PT slack. -/
noncomputable def endpointAnchorEncode (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m)
    (t : ℕ) (ht : endpointPairSlack l P ≤ (t : ℤ)) : EndpointAnchorRecord l t := by
  classical
  have hB := endpointBrokenFactors_card_le_of_slack_le P S X t ht
  exact ⟨⟨endpointBrokenFactors l P,hB⟩,
    endpointNormalPairing P S X,
    (fun f => if h : f ∈ endpointBrokenFactors l P then 0
      else endpointNormalTwist P S X ⟨f,h⟩),
    (fun a => P.val (endpointSlot l a.1.val.1 a.1.val.2 a.2))⟩

/-- Recovery covers every original H2 endpoint slot; it does not claim full
original pairing recovery. -/
theorem endpointAnchorEncode_recovers (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m)
    (t : ℕ) (ht : endpointPairSlack l P ≤ (t : ℤ))
    (a : SchurCyclicRoot j × Fin 2) :
    endpointAnchorRecordDecode l t (endpointAnchorEncode P S X t ht) a =
      endpointMateMap l P a := by
  classical
  rcases a with ⟨f,u⟩
  by_cases hf : f ∈ endpointBrokenFactors l P
  · simp only [endpointAnchorRecordDecode,endpointAnchorEncode,endpointAnchorDecode,hf,
      dite_true,endpointMateMap]
  · simp only [endpointAnchorRecordDecode,endpointAnchorEncode,endpointAnchorDecode,hf,
      dite_false,endpointMateMap]
    change endpointSlot l (endpointNormalMate P S X ⟨f,hf⟩).val.1
        (endpointNormalMate P S X ⟨f,hf⟩).val.2
        (if u = 0 then endpointNormalTwist P S X ⟨f,hf⟩
         else (endpointNormalTwist P S X ⟨f,hf⟩).rev) =
      P.val (endpointSlot l f.1 f.2 u)
    fin_cases u
    · exact (endpointNormalMate_spec P S X ⟨f,hf⟩).symm
    · exact (endpointNormalMate_complement P S X ⟨f,hf⟩).symm

abbrev EndpointNumericalFamily (l : Fin j → ℕ) (S : Finset (Fin j))
    (d m t : ℕ) :=
  {P : SchurEndpointRawPairing l //
    Nonempty (NumericSectorLabels P S d m) ∧ endpointPairSlack l P ≤ (t : ℤ)}

/-- The actual image of the original endpoint-mate restriction. It may have
many original Gram matchings over a single seed. -/
abbrev EndpointMateSeed (l : Fin j → ℕ) (S : Finset (Fin j)) (d m t : ℕ) :=
  Set.range (fun P : EndpointNumericalFamily l S d m t => endpointMateMap l P.val)

private noncomputable def endpointSeedWitness (S : Finset (Fin j)) (d m t : ℕ)
    (a : EndpointMateSeed l S d m t) : EndpointNumericalFamily l S d m t :=
  Classical.choose a.property

private theorem endpointSeedWitness_spec (S : Finset (Fin j)) (d m t : ℕ)
    (a : EndpointMateSeed l S d m t) :
    endpointMateMap l (endpointSeedWitness S d m t a).val = a.val :=
  Classical.choose_spec a.property

private noncomputable def endpointSeedEncode (S : Finset (Fin j)) (d m t : ℕ)
    (a : EndpointMateSeed l S d m t) : EndpointAnchorRecord l t :=
  let P := endpointSeedWitness S d m t a
  endpointAnchorEncode P.val S (Classical.choice P.property.1) t P.property.2

private theorem endpointSeedEncode_recovers (S : Finset (Fin j)) (d m t : ℕ)
    (a : EndpointMateSeed l S d m t) :
    endpointAnchorRecordDecode l t (endpointSeedEncode S d m t a) = a.val := by
  funext z
  exact (endpointAnchorEncode_recovers (endpointSeedWitness S d m t a).val S
    (Classical.choice (endpointSeedWitness S d m t a).property.1) t
    (endpointSeedWitness S d m t a).property.2 z).trans
      (congrFun (endpointSeedWitness_spec S d m t a) z)

private theorem endpointSeedEncode_injective (S : Finset (Fin j)) (d m t : ℕ) :
    Function.Injective (endpointSeedEncode (l := l) S d m t) := by
  intro a b h
  apply Subtype.ext
  exact (endpointSeedEncode_recovers S d m t a).symm.trans
    ((congrArg (endpointAnchorRecordDecode l t) h).trans
      (endpointSeedEncode_recovers S d m t b))

/-- A finite range bound for genuine numerically supported original H2 seeds.
No universal reconstruction hypothesis on nonnumerical pairings is used. -/
theorem endpointMateSeed_card_le (l : Fin j → ℕ) (hj : 0 < j)
    (S : Finset (Fin j)) (d m t : ℕ) :
    Nat.card (EndpointMateSeed l S d m t) ≤
      (32*j)^j * (4*((∑ b, l b)+j))^(40*t) := by
  exact (Nat.card_le_card_of_injective (endpointSeedEncode S d m t)
    (endpointSeedEncode_injective S d m t)).trans (endpointAnchorRecord_card_le l hj t)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `retained_hit_budget` -/

section

/-! Actual retained-endpoint hits have a finite original-slot budget.
All 4j H2 slots are counted separately, even when their physical rows or
numerical coordinates coincide. No source label injection is imposed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
variable {j : ℕ} {l : Fin j → ℕ}

noncomputable def endpointRetainedHitEdges (l : Fin j → ℕ)
    (P : SchurEndpointRawPairing l) : Finset (AngularGramEdge l) :=
  Finset.univ.filter (fun a => ∃w : SchurCyclicRoot j × Fin 2,
    P.val (gramSlot l a.1 a.2 0 0)=endpointSlot l w.1.1 w.1.2 w.2)

private noncomputable def retainedHitWitness (l : Fin j → ℕ)
    (P : SchurEndpointRawPairing l) (a : {a // a ∈ endpointRetainedHitEdges l P}) :
    SchurCyclicRoot j × Fin 2 := Classical.choose (Finset.mem_filter.mp a.property).2

private theorem retainedHitWitness_spec (l : Fin j → ℕ)
    (P : SchurEndpointRawPairing l) (a : {a // a ∈ endpointRetainedHitEdges l P}) :
    P.val (gramSlot l a.val.1 a.val.2 0 0)=
      endpointSlot l (retainedHitWitness l P a).1.1
        (retainedHitWitness l P a).1.2 (retainedHitWitness l P a).2 :=
  Classical.choose_spec (Finset.mem_filter.mp a.property).2

/-- Different original Gram edges have different selected original mates.
The complete target carrier is the actual4j endpoint slots. -/
theorem endpointRetainedHitEdges_card_le_four_blocks (l : Fin j → ℕ)
    (P : SchurEndpointRawPairing l) : (endpointRetainedHitEdges l P).card ≤ 4*j := by
  have hi : Function.Injective (retainedHitWitness l P) := by
    intro a b h
    apply Subtype.ext
    have hz : P.val (gramSlot l a.val.1 a.val.2 0 0)=
        P.val (gramSlot l b.val.1 b.val.2 0 0) :=
      (retainedHitWitness_spec l P a).trans
        ((congrArg (fun w : SchurCyclicRoot j × Fin 2 => endpointSlot l w.1.1 w.1.2 w.2) h).trans
          (retainedHitWitness_spec l P b).symm)
    have he := congrArg (angularSlotEdge l) (P.val.injective hz)
    simpa only [angularSlotEdge_gram,Option.some.injEq] using he
  have hc := Nat.card_le_card_of_injective (retainedHitWitness l P) hi
  have ht : Nat.card (SchurCyclicRoot j × Fin 2)=4*j := by
    simp only [SchurCyclicRoot,Nat.card_prod,Nat.card_fin]
    omega
  rw [ht] at hc
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hc

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `singleton_circle_count` -/

section

/-! Native singleton circles of the actual centered Schur endpoint family.
A singleton Gram circle is allowed numerically. Its original two sides
must be mates; actual PT commutation then closes the OTHER coordinate too.
Only an explicit no-original-one-edge-loop predicate excludes that case.
Every singleton quotient class uses a literal endpoint circle or one of
its own original large PT slots. No framed source is substituted. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite MatchingEdges MatchingFiber
variable {j d m : ℕ} {l : Fin j → ℕ}

noncomputable local instance round65EndpointSingletonQuotientFintype
    {V : Type*} [Finite V] (r : Setoid V) : Fintype (Quotient r) := Fintype.ofFinite _

/-- The literal full one-edge loop on all four original Gram factors. -/
def endpointGramInternalLoop (l : Fin j → ℕ) (P : SchurEndpointRawPairing l)
    (a : EndpointGramEdge l) : Prop :=
  ∀u t : Fin 2,P.val (gramSlot l a.1 a.2 u t) = gramSlot l a.1 a.2 u t.rev

private theorem endpointSingleton_two_eq_or_rev (u v : Fin 2) : u=v ∨ u=v.rev := by
  fin_cases u <;> fin_cases v <;> decide

/-- A physical singleton Gram circle forces its true two original H1
slots to be mates. This is compatible with original numerical properness. -/
theorem endpointSingletonGramCircle_selfmates (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (a : EndpointGramEdge l) (u t : Fin 2)
    (hC : (quotientPhysicalSupport (sectorCircleSetoid P S)
      (Quotient.mk _ (endpointGramCircle l a u))).card=1) :
    P.val (gramSlot l a.1 a.2 u t) = gramSlot l a.1 a.2 u t.rev := by
  let R := sectorCircleSetoid P S
  have hr : R (slotCircle l (P.val (gramSlot l a.1 a.2 u t)))
      (endpointGramCircle l a u) := by
    have hh := (le_sup_left : circleSetoid P ≤ sectorCircleSetoid P S)
      (circleSetoid_mate P (gramSlot l a.1 a.2 u t))
    rw [slotCircle_gramSlot] at hh
    exact hh
  have hc : slotCircle l (P.val (gramSlot l a.1 a.2 u t)) = endpointGramCircle l a u :=
    (quotientPhysicalSupport_card_one_iff R (endpointGramCircle l a u)).mp hC _ hr
  obtain ⟨v,hv⟩ := endpointGramCircle_slots_cover a u _ hc
  have hne : v≠t := by
    intro he
    subst v
    exact P.property.2 _ (congrArg Sigma.fst hv)
  have hrev : v=t.rev := by
    rcases endpointSingleton_two_eq_or_rev v t with h | h
    · exact False.elim (hne h)
    · exact h
  exact hv.trans (congrArg (gramSlot l a.1 a.2 u) hrev)

/-- A single actual off-largePT witness at a singleton Gram circle
recovers the full original one-edge loop, including both coordinate ports. -/
theorem endpointSingletonGramCircle_off_large_loop (l : Fin j → ℕ)
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d) (P : SchurEndpointRawPairing l)
    (hnum : Wick.PreservesPartition (fun z : Slot l => schurEndpointCoordinate A D c z.1) P)
    (hD : SchurCyclicCoordinateValid D) (S : Finset (Fin j))
    (a : EndpointGramEdge l) (u t : Fin 2)
    (hC : (quotientPhysicalSupport (sectorCircleSetoid P S)
      (Quotient.mk _ (endpointGramCircle l a u))).card=1)
    (hoff : gramSlot l a.1 a.2 u t ∉ largePairSlots (rawSlotMatching l P) (angularMatching l)) :
    endpointGramInternalLoop l P a := by
  have h0 := endpointSingletonGramCircle_selfmates P S a u t hC
  have hcomm := pairMatchings_commute_of_not_mem_largePairSlots
    (rawSlotMatching l P) (angularMatching l) (raw_ne_angular l A D c P hnum hD)
    (gramSlot l a.1 a.2 u t) hoff
  change P.val ((angularMatching l).val (gramSlot l a.1 a.2 u t)) =
    (angularMatching l).val (P.val (gramSlot l a.1 a.2 u t)) at hcomm
  have h1 : P.val (gramSlot l a.1 a.2 u.rev t) = gramSlot l a.1 a.2 u.rev t.rev := by
    simpa only [h0,angularMatching_gramSlot] using hcomm
  have hf (v : Fin 2) : P.val (gramSlot l a.1 a.2 v t) = gramSlot l a.1 a.2 v t.rev := by
    rcases endpointSingleton_two_eq_or_rev v u with rfl | rfl
    · exact h0
    · exact h1
  intro v s
  rcases endpointSingleton_two_eq_or_rev s t with rfl | rfl
  · exact hf v
  · have hh := congrArg P.val (hf v)
    rw [P.property.1] at hh
    rw [Fin.rev_rev]
    exact hh.symm

/-- Excluding original loops makes every fixed side0 slot of a singleton
Gram circle an ACTUAL original large PT slot. -/
theorem endpointSingletonGramCircle_mem_large (l : Fin j → ℕ)
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d) (P : SchurEndpointRawPairing l)
    (hnum : Wick.PreservesPartition (fun z : Slot l => schurEndpointCoordinate A D c z.1) P)
    (hD : SchurCyclicCoordinateValid D) (S : Finset (Fin j))
    (hloop : ∀a,¬endpointGramInternalLoop l P a) (a : EndpointGramEdge l) (u : Fin 2)
    (hC : (quotientPhysicalSupport (sectorCircleSetoid P S)
      (Quotient.mk _ (endpointGramCircle l a u))).card=1) :
    gramSlot l a.1 a.2 u 0 ∈ largePairSlots (rawSlotMatching l P) (angularMatching l) := by
  by_contra hn
  exact hloop a (endpointSingletonGramCircle_off_large_loop l A D c P hnum hD S a u 0 hC hn)

/-- Each actual singleton quotient class injects into one of the TWO
original endpoint circles per block or its own selected large PT slot. -/
theorem endpointSingletonCircleClasses_card_le_largePairSlots
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m) (hloop : ∀a,¬endpointGramInternalLoop l P a) :
    (quotientSingletonClasses (sectorCircleSetoid P S)).card ≤
      2*j+(largePairSlots (rawSlotMatching l P) (angularMatching l)).card := by
  let R := sectorCircleSetoid P S
  let L := largePairSlots (rawSlotMatching l P) (angularMatching l)
  let Q := {q : Quotient R // q∈quotientSingletonClasses R}
  let Z := SchurCyclicRoot j ⊕ {z : Slot l // z∈L}
  let anchor : Z → Quotient R := Sum.elim
    (fun b => Quotient.mk R (Sum.inr b))
    (fun z => Quotient.mk R (slotCircle l z.val))
  have ha (q : Q) : ∃z : Z,anchor z=q.val := by
    have hs : (quotientPhysicalSupport R q.val).card=1 := (Finset.mem_filter.mp q.property).2
    cases hq : q.val.out with
    | inr b =>
      refine ⟨Sum.inl b,?_⟩
      change Quotient.mk R (Sum.inr b)=q.val
      rw [←hq]
      exact Quotient.out_eq q.val
    | inl a =>
      rcases a with ⟨b,e,u⟩
      have hc : (quotientPhysicalSupport R (Quotient.mk R
          (endpointGramCircle l (⟨b,e⟩ : EndpointGramEdge l) u))).card=1 := by
        change (quotientPhysicalSupport R (Quotient.mk R (Sum.inl ⟨b,e,u⟩))).card=1
        rw [←hq,Quotient.out_eq]
        exact hs
      have hl : gramSlot l b e u 0 ∈ L :=
        endpointSingletonGramCircle_mem_large l X.samples X.gram X.root P X.preserving
          X.gram_distinct S hloop ⟨b,e⟩ u hc
      refine ⟨Sum.inr ⟨gramSlot l b e u 0,hl⟩,?_⟩
      change Quotient.mk R (slotCircle l (gramSlot l b e u 0))=q.val
      rw [slotCircle_gramSlot,←hq]
      exact Quotient.out_eq q.val
  let enc : Q → Z := fun q => Classical.choose (ha q)
  have hi : Function.Injective enc := by
    intro q z he
    apply Subtype.ext
    exact (Classical.choose_spec (ha q)).symm.trans
      ((congrArg anchor he).trans (Classical.choose_spec (ha z)))
  have hc := Nat.card_le_card_of_injective enc hi
  change Nat.card Q ≤ Nat.card Z at hc
  have hQ : Nat.card Q=(quotientSingletonClasses R).card := by
    simp only [Q,Nat.card_eq_fintype_card,Fintype.card_coe]
  have hZ : Nat.card Z=2*j+L.card := by
    change Nat.card (SchurCyclicRoot j ⊕ {z : Slot l // z∈L})=2*j+L.card
    rw [Nat.card_sum]
    have hL : Nat.card {z : Slot l // z∈L}=L.card := by
      simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
    rw [hL]
    change Nat.card (Fin j × Fin 2)+L.card=2*j+L.card
    rw [Nat.card_prod,Nat.card_fin,Nat.card_fin]
    omega
  rw [hQ,hZ] at hc
  exact hc

/-- Quantitative singleton-circle resource in the ORIGINAL Schur sector.
The explicit no-loop premise is not replaced by an unproved family filter. -/
theorem endpointSingletonCircleClasses_card_le_twenty_slack
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m) (hloop : ∀a,¬endpointGramInternalLoop l P a) :
    ((quotientSingletonClasses (sectorCircleSetoid P S)).card : ℤ) ≤
      2*(j : ℤ)+20*endpointPairSlack l P := by
  have hn := endpointSingletonCircleClasses_card_le_largePairSlots P S X hloop
  have hb := endpointLargePairSlots_card_le_twenty_slack l X.samples X.gram X.root
    P X.preserving X.gram_distinct
  have hi : ((quotientSingletonClasses (sectorCircleSetoid P S)).card : ℤ) ≤
      2*(j : ℤ)+((largePairSlots (rawSlotMatching l P) (angularMatching l)).card : ℤ) := by
    exact_mod_cast hn
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `singleton_circle_sharp` -/

section

/-! No endpoint physical circle can be singleton:
its two original slots have the SAME H2 factor color. Removing that branch
from the native65 class encoding gives the sharper sC<=20*t resource. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite MatchingEdges MatchingFiber
variable {j d m : ℕ} {l : Fin j → ℕ}

noncomputable local instance round66EndpointCircleQuotientFintype
    {V : Type*} [Finite V] (r : Setoid V) : Fintype (Quotient r) := Fintype.ofFinite _

theorem endpointCircle_slots_cover (b : SchurCyclicRoot j) (z : Slot l)
    (hz : slotCircle l z=Sum.inr b) :
    ∃v : Fin 2,z=endpointSlot l b.1 b.2 v := by
  obtain ⟨⟨c,v⟩,rfl⟩ := (circleSlotEquiv l).surjective z
  have hc : c=Sum.inr b := by simpa only [circleSlotEquiv_circle] using hz
  subst c
  rcases b with ⟨a,t⟩
  exact ⟨v,rfl⟩

/-- Entirely original-color exclusion: no numerical labels or centered
endpoint-group condition is needed, and every cyclic projector sector stays. -/
theorem endpointCircle_support_card_ne_one (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (b : SchurCyclicRoot j) :
    (quotientPhysicalSupport (sectorCircleSetoid P S)
      (Quotient.mk _ (Sum.inr b : Circle l))).card≠1 := by
  intro hC
  let R := sectorCircleSetoid P S
  have hr : R (slotCircle l (P.val (endpointSlot l b.1 b.2 0))) (Sum.inr b) := by
    change (circleSetoid P ⊔ projectorSetoid S).r
      (slotCircle l (P.val (endpointSlot l b.1 b.2 0))) (Sum.inr b)
    have hh := (le_sup_left : circleSetoid P ≤ sectorCircleSetoid P S)
      (circleSetoid_mate P (endpointSlot l b.1 b.2 0))
    simpa only [slotCircle_endpointSlot,Prod.eta] using hh
  have hc : slotCircle l (P.val (endpointSlot l b.1 b.2 0))=Sum.inr b :=
    (quotientPhysicalSupport_card_one_iff R (Sum.inr b)).mp hC _ hr
  obtain ⟨v,hv⟩ := endpointCircle_slots_cover b _ hc
  exact P.property.2 _ (by rw [hv];rfl)

theorem endpointCircle_support_card_ge_two (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (b : SchurCyclicRoot j) :
    2 ≤ (quotientPhysicalSupport (sectorCircleSetoid P S)
      (Quotient.mk _ (Sum.inr b : Circle l))).card := by
  have hp := Finset.card_pos.mpr (quotientPhysicalSupport_nonempty
    (sectorCircleSetoid P S) (Quotient.mk _ (Sum.inr b : Circle l)))
  have hn := endpointCircle_support_card_ne_one P S b
  omega

/-- Each actual singleton quotient class now uses only its own large
original PT slot. The endpoint-circle branch is impossible by factor color. -/
theorem endpointSingletonCircleClasses_card_le_largePairSlots_sharp
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m) (hloop : ∀a,¬endpointGramInternalLoop l P a) :
    (quotientSingletonClasses (sectorCircleSetoid P S)).card ≤
      (largePairSlots (rawSlotMatching l P) (angularMatching l)).card := by
  let R := sectorCircleSetoid P S
  let L := largePairSlots (rawSlotMatching l P) (angularMatching l)
  let Q := {q : Quotient R // q∈quotientSingletonClasses R}
  let Z := {z : Slot l // z∈L}
  let anchor : Z → Quotient R := fun z => Quotient.mk R (slotCircle l z.val)
  have ha (q : Q) : ∃z : Z,anchor z=q.val := by
    have hs : (quotientPhysicalSupport R q.val).card=1 := (Finset.mem_filter.mp q.property).2
    cases hq : q.val.out with
    | inr b =>
      apply False.elim
      apply endpointCircle_support_card_ne_one P S b
      change (quotientPhysicalSupport R (Quotient.mk R (Sum.inr b))).card=1
      rw [←hq,Quotient.out_eq]
      exact hs
    | inl a =>
      rcases a with ⟨b,e,u⟩
      have hc : (quotientPhysicalSupport R (Quotient.mk R
          (endpointGramCircle l (⟨b,e⟩ : EndpointGramEdge l) u))).card=1 := by
        change (quotientPhysicalSupport R (Quotient.mk R (Sum.inl ⟨b,e,u⟩))).card=1
        rw [←hq,Quotient.out_eq]
        exact hs
      have hl : gramSlot l b e u 0 ∈ L :=
        endpointSingletonGramCircle_mem_large l X.samples X.gram X.root P X.preserving
          X.gram_distinct S hloop ⟨b,e⟩ u hc
      refine ⟨⟨gramSlot l b e u 0,hl⟩,?_⟩
      change Quotient.mk R (slotCircle l (gramSlot l b e u 0))=q.val
      rw [slotCircle_gramSlot,←hq]
      exact Quotient.out_eq q.val
  let enc : Q → Z := fun q => Classical.choose (ha q)
  have hi : Function.Injective enc := by
    intro q z he
    apply Subtype.ext
    exact (Classical.choose_spec (ha q)).symm.trans
      ((congrArg anchor he).trans (Classical.choose_spec (ha z)))
  have hc := Nat.card_le_card_of_injective enc hi
  change Nat.card Q ≤ Nat.card Z at hc
  simpa only [Q,Z,Nat.card_eq_fintype_card,Fintype.card_coe] using hc

/-- The native strengthened resource has NO endpoint exception term. -/
theorem endpointSingletonCircleClasses_card_le_twenty_slack_sharp
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m) (hloop : ∀a,¬endpointGramInternalLoop l P a) :
    ((quotientSingletonClasses (sectorCircleSetoid P S)).card : ℤ) ≤
      20*endpointPairSlack l P := by
  have hn := endpointSingletonCircleClasses_card_le_largePairSlots_sharp P S X hloop
  have hi : ((quotientSingletonClasses (sectorCircleSetoid P S)).card : ℤ) ≤
      ((largePairSlots (rawSlotMatching l P) (angularMatching l)).card : ℤ) := by
    exact_mod_cast hn
  exact hi.trans (endpointLargePairSlots_card_le_twenty_slack l X.samples X.gram X.root
    P X.preserving X.gram_distinct)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end
