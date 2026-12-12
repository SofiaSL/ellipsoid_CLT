import graph.offdiag.schur.endpoint.physical
import graph.offdiag.schur.endpoint.whole_copy_quotient
import graph.offdiag.schur.endpoint.quartic_row_chart
import graph.offdiag.schur.endpoint.singleton_slack
import graph.matching.fiber_uncut_row_label
import graph.three
import graph.offdiag.schur.endpoint.sector_dimension_mass
import graph.offdiag.schur.centered.sector_pairing_sum
import graph.two.slot_row_mate_recovery

/-!
# Angular fault budget

This module collects the following parts, each in its own section:

- `angular_row_charge`: The genuine original-slot Euler row charge. The whole quotient is the actual P-generated block quotient, and QT faces are counted exactly. This is a signed integer inequality; no bare half-order defic
- `centered_trace_charge`: Genuine half-order dimension gain for the actual centered Schur endpoint family, including SAME-block Gram escapes. Cyclic projector joins and original singleton-block PT excess fund the charge togeth
- `angular_fault_budget`: Actual angular-fault Gram edges are paid by the original PT slack. A selected fault stays on its own original edge, so the injection counts edges once without an auxiliary cap or a supplied classifier
-/

/-! ## `angular_row_charge` -/

section

/-! The genuine original-slot Euler row charge. The whole quotient is the
actual P-generated block quotient, and QT faces are counted exactly.
This is a signed integer inequality; no bare half-order deficit is claimed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite MatchingEdges MatchingFiber
variable {j : ℕ}

theorem rowSetoid_eq_image (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :
    rowSetoid P=imageSetoid (rawSlotMatching l P) (slotRow l) := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | mate z=>exact Relation.EqvGen.rel _ _ (FiniteIncidence.EdgeStep.edge z)
  · apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | edge z=>exact rowSetoid_mate P z

theorem circleSetoid_eq_image (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :
    circleSetoid P=imageSetoid (rawSlotMatching l P) (slotCircle l) := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | mate z=>exact Relation.EqvGen.rel _ _ (FiniteIncidence.EdgeStep.edge z)
  · apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | edge z=>exact circleSetoid_mate P z

theorem circleMatchingSetoid_eq_kernel (l : Fin j→ℕ) :
    matchingSetoid (circleMatching l)=Setoid.ker (slotCircle l) := by
  apply le_antisymm
  · intro x y h
    rcases h with h|h
    · exact congrArg (slotCircle l) h
    · rw [h]
      exact circleMatching_circle l y
  · intro x y h
    obtain ⟨⟨a,u⟩,rfl⟩:=(circleSlotEquiv l).surjective x
    obtain ⟨⟨b,v⟩,rfl⟩:=(circleSlotEquiv l).surjective y
    have hab : a=b := by
      change slotCircle l (circleSlotEquiv l (a,u))=slotCircle l (circleSlotEquiv l (b,v)) at h
      simpa only [circleSlotEquiv_circle] using h
    subst b
    by_cases huv : u=v
    · exact Or.inl (congrArg (fun w : Fin 2=>circleSlotEquiv l (a,w)) huv)
    · have hrev : v.rev=u := by
        fin_cases u <;> fin_cases v <;> first | exact False.elim (huv rfl) | decide
      exact Or.inr ((circleMatching_chart l a v).trans
        (congrArg (fun w : Fin 2=>circleSlotEquiv l (a,w)) hrev)).symm

theorem row_join_classes_card (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :
    Nat.card (Quotient (pairSetoid (rawSlotMatching l P) (angularMatching l) ⊔ Setoid.ker (slotRow l)))=
      Nat.card (Quotient (rowSetoid P)) := by
  have hh:=rowFiberQuotient_card (rawSlotMatching l P) (angularMatching l) (slotRow l)
    (slotRow_surjective l) (angularMatching_row l)
  exact hh.trans (congrArg (fun s : Setoid (Row l)=>Nat.card (Quotient s))
    (rowSetoid_eq_image l P).symm)

theorem circle_pair_classes_card (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :
    Nat.card (Quotient (pairSetoid (rawSlotMatching l P) (circleMatching l)))=
      Nat.card (Quotient (circleSetoid P)) := by
  have hj : rowFiberJoin (rawSlotMatching l P) (circleMatching l) (slotCircle l)=
      pairSetoid (rawSlotMatching l P) (circleMatching l) := by
    unfold rowFiberJoin
    rw [←circleMatchingSetoid_eq_kernel]
    exact sup_eq_left.mpr le_sup_right
  have hh:=rowFiberQuotient_card (rawSlotMatching l P) (circleMatching l) (slotCircle l)
    (slotCircle_surjective l) (circleMatching_circle l)
  exact (congrArg (fun s : Setoid (Slot l)=>Nat.card (Quotient s)) hj.symm).trans
    (hh.trans (congrArg (fun s : Setoid (Circle l)=>Nat.card (Quotient s))
      (circleSetoid_eq_image l P).symm))

/-- The actual Euler charge before the signed cyclic projector joins.
Endpoint centering and numerical labels enter the later singleton-slack
bound, and are not hypotheses of this original-slot identity. -/
theorem raw_deficit_ge_copy_slack (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :
    2*((((∑b,l b)+j : ℕ) : ℤ))-
        2*(Nat.card (Quotient (rowSetoid P)) : ℤ)-
        (Nat.card (Quotient (circleSetoid P)) : ℤ) ≥
      (j : ℤ)-2*(Nat.card (Quotient (endpointCopySetoid l P)) : ℤ)+endpointPairSlack l P := by
  classical
  let : Fintype (Slot l):=Fintype.ofFinite _
  have he:=ThreeMatching.row_join_euler (rawSlotMatching l P) (circleMatching l)
    (angularMatching l) (Setoid.ker (slotRow l))
  have hqt:=qtClasses_card l
  change Nat.card (Quotient (pairSetoid (circleMatching l) (angularMatching l)))=(∑b,l b)+2*j at hqt
  have hw:=wholeCopyQuotient_card l P
  change Nat.card (Quotient ((pairSetoid (rawSlotMatching l P) (angularMatching l) ⊔
    matchingSetoid (circleMatching l)) ⊔ Setoid.ker (slotRow l)))=
      Nat.card (Quotient (endpointCopySetoid l P)) at hw
  rw [row_join_classes_card,circle_pair_classes_card,hqt,hw,slot_card] at he
  have hhalf : 4*((∑b,l b)+j)/2=2*((∑b,l b)+j) := by omega
  rw [hhalf] at he
  have hei:=Int.ofNat_le.mpr he
  unfold endpointPairSlack
  push_cast at hei ⊢
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `centered_trace_charge` -/

section

/-! Genuine half-order dimension gain for the actual centered Schur
endpoint family, including SAME-block Gram escapes. Cyclic projector joins
and original singleton-block PT excess fund the charge together. -/
open Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite OriginalEstimatesProof
variable {j d m : ℕ} {l : Fin j → ℕ}

noncomputable local instance finalChargeRawPairingFintype (l : Fin j → ℕ) :
    Fintype (SchurCenteredRawPairing l) := Fintype.ofFinite _

/-- The stronger integer charge retains half the genuine PT slack. -/
theorem endpointSectorTraceDeficit_twice_ge_blocks_add_pairSlack
    (hj : 0 < j) (l : Fin j → ℕ) (P : SchurEndpointRawPairing l)
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d)
    (hnum : Wick.PreservesPartition (fun z : Slot l => schurEndpointCoordinate A D c z.1) P)
    (hD : SchurCyclicCoordinateValid D) (hc : EverySchurEndpointGroupCrosses P)
    (S : Finset (Fin j)) :
    (j : ℤ)+endpointPairSlack l P ≤ 2*endpointSectorTraceDeficit P S := by
  have he := raw_deficit_ge_copy_slack l P
  have hp := sectorCircle_loss_add_inactive_ge_copy_components hj l P S
  have hs := endpointPairSlack_ge_singletonClasses l A D c P hnum hD hc
  have hb := twice_endpointCopyClasses_le_blocks_add_singletons l P
  have hi : ((Finset.univ : Finset (Fin j)) \ S).card=j-S.card := by
    simp only [Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ,Fintype.card_fin]
  rw [hi] at hp
  unfold endpointSectorTraceDeficit
  omega

/-- At 2q copies the actual signed-projector sector pays at least q
inverse dimensions beyond the one-trace allowance. -/
theorem endpointSectorTraceDeficit_ge_half_order
    (hj : 0 < j) (l : Fin j → ℕ) (P : SchurEndpointRawPairing l)
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d)
    (hnum : Wick.PreservesPartition (fun z : Slot l => schurEndpointCoordinate A D c z.1) P)
    (hD : SchurCyclicCoordinateValid D) (hc : EverySchurEndpointGroupCrosses P)
    (S : Finset (Fin j)) {q : ℕ} (hjq : j=2*q) :
    (q : ℤ) ≤ endpointSectorTraceDeficit P S := by
  have h := endpointSectorTraceDeficit_twice_ge_blocks_add_pairSlack hj l P A D c hnum hD hc S
  have hs := endpointPairSlack_ge_singletonClasses l A D c P hnum hD hc
  omega

/-- Empty improper sectors remain zero. Every nonempty literal numerical
sector supplies the true Gram-port and partition hypotheses of the charge. -/
theorem endpointNumericSectorMass_le_half_order
    (hj : 0 < j) (l : Fin j → ℕ) (P : SchurEndpointRawPairing l)
    (hc : EverySchurEndpointGroupCrosses P) (S : Finset (Fin j))
    (d m : ℕ) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) {q : ℕ} (hjq : j=2*q) :
    endpointNumericSectorMass P S d m ≤
      (γ/2)^(Nat.card (Quotient (rowSetoid P)))*(d : ℝ)^(1-(q : ℤ)) := by
  have hγ : 0 ≤ γ/2 := by rw [←hcal];positivity
  by_cases h : Nonempty (NumericSectorLabels P S d m)
  · obtain ⟨X⟩ := h
    have hδ := endpointSectorTraceDeficit_ge_half_order hj l P X.samples X.gram X.root
      X.preserving X.gram_distinct hc S hjq
    apply (endpointNumericSectorMass_le_dimension P S d m hd hcal).trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hγ _)
    apply zpow_le_zpow_right₀ (by exact_mod_cast (show 1 ≤ d by omega) : (1 : ℝ) ≤ d)
    omega
  · let : IsEmpty (NumericSectorLabels P S d m) := not_nonempty_iff.mp h
    unfold endpointNumericSectorMass
    simp only [Nat.card_of_isEmpty,Nat.cast_zero,mul_zero,zero_mul]
    exact mul_nonneg (pow_nonneg hγ _) (zpow_nonneg (by positivity) _)

/-- This genuine fixed-power moment bound isolates the remaining weighted
finite pairing count. It asserts no unsupported uniform long-cap count. -/
theorem abs_integral_endpointCenteredPower_trace_le_half_order_pairing_sum
    (l : Fin j → ℕ) (hj : 0 < j) (d m : ℕ) (hd : 0 < d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    {q : ℕ} (hjq : j=2*q) :
    |∫v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => schurEndpointCenteredPowerBlock v (l b))).prod.trace
        ∂gaussianSample d m| ≤
      (d : ℝ)^(1-(q : ℤ))*
        ∑_S : Finset (Fin j),∑P : SchurCenteredRawPairing l,
          (γ/2)^(Nat.card (Quotient (rowSetoid P.val))) := by
  rw [integral_schurEndpointCenteredPowerBlockProduct_trace_eq_surviving hd.ne' l hj]
  apply (abs_schurRandomCenteredCyclicWickMass_le_pairing_counts l hj).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro P _
  exact (endpointNumericSectorMass_le_half_order hj l P.val P.property S d m hd hcal hjq).trans_eq
    (mul_comm _ _)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `angular_fault_budget` -/

section

/-! Actual angular-fault Gram edges are paid by the original PT slack.
A selected fault stays on its own original edge, so the injection counts
edges once without an auxiliary cap or a supplied classifier. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite MatchingEdges MatchingFiber
variable {j d m : ℕ} {l : Fin j → ℕ}

abbrev AngularGramEdge (l : Fin j → ℕ) := Σb : Fin j,Fin (l b)

def angularSlotEdge (l : Fin j → ℕ) : Slot l → Option (AngularGramEdge l)
  | ⟨Sum.inl ⟨b,e,_⟩,_⟩ => some ⟨b,e⟩
  | ⟨Sum.inr _,_⟩ => none

@[simp] theorem angularSlotEdge_gram (l : Fin j → ℕ)
    (a : AngularGramEdge l) (u t : Fin 2) :
    angularSlotEdge l (gramSlot l a.1 a.2 u t)=some a := rfl

noncomputable def endpointAngularFaultEdges (l : Fin j → ℕ)
    (P : SchurEndpointRawPairing l) : Finset (AngularGramEdge l) :=
  Finset.univ.filter (fun a => ∃u t : Fin 2,
    P.val ((angularMatching l).val (gramSlot l a.1 a.2 u t)) ≠
      (angularMatching l).val (P.val (gramSlot l a.1 a.2 u t)))

private noncomputable def angularFaultPorts (l : Fin j → ℕ)
    (P : SchurEndpointRawPairing l) (a : {a // a ∈ endpointAngularFaultEdges l P}) :
    Fin 2 × Fin 2 :=
  ⟨Classical.choose (Finset.mem_filter.mp a.property).2,
    Classical.choose (Classical.choose_spec (Finset.mem_filter.mp a.property).2)⟩

private theorem angularFaultPorts_spec (l : Fin j → ℕ)
    (P : SchurEndpointRawPairing l) (a : {a // a ∈ endpointAngularFaultEdges l P}) :
    P.val ((angularMatching l).val
      (gramSlot l a.val.1 a.val.2 (angularFaultPorts l P a).1 (angularFaultPorts l P a).2)) ≠
      (angularMatching l).val (P.val
        (gramSlot l a.val.1 a.val.2 (angularFaultPorts l P a).1 (angularFaultPorts l P a).2)) :=
  Classical.choose_spec (Classical.choose_spec (Finset.mem_filter.mp a.property).2)

/-- Every original large PT slot has its exact conservative excess cost. -/
theorem endpointLargePairSlots_card_le_twenty_slack (l : Fin j → ℕ)
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d) (P : SchurEndpointRawPairing l)
    (hnum : Wick.PreservesPartition (fun z : Slot l => schurEndpointCoordinate A D c z.1) P)
    (hD : SchurCyclicCoordinateValid D) :
    ((largePairSlots (rawSlotMatching l P) (angularMatching l)).card : ℤ) ≤
      20*endpointPairSlack l P := by
  have hb := largePairSlots_card_add_twenty_components_le_five_slots
    (rawSlotMatching l P) (angularMatching l) (raw_ne_angular l A D c P hnum hD)
  rw [slot_card] at hb
  unfold endpointPairSlack
  omega

/-- A literal fault edge selects one of its own four original Gram slots.
Different edges cannot select the same slot, and any noncommuting slot
belongs to a genuinely larger PT component. -/
theorem endpointAngularFaultEdges_card_le_largePairSlots (l : Fin j → ℕ)
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d) (P : SchurEndpointRawPairing l)
    (hnum : Wick.PreservesPartition (fun z : Slot l => schurEndpointCoordinate A D c z.1) P)
    (hD : SchurCyclicCoordinateValid D) :
    (endpointAngularFaultEdges l P).card ≤
      (largePairSlots (rawSlotMatching l P) (angularMatching l)).card := by
  let enc : {a // a ∈ endpointAngularFaultEdges l P} →
      {z // z ∈ largePairSlots (rawSlotMatching l P) (angularMatching l)} := fun a =>
    ⟨gramSlot l a.val.1 a.val.2 (angularFaultPorts l P a).1 (angularFaultPorts l P a).2,by
      by_contra hn
      exact angularFaultPorts_spec l P a
        (pairMatchings_commute_of_not_mem_largePairSlots (rawSlotMatching l P)
          (angularMatching l) (raw_ne_angular l A D c P hnum hD) _ hn)⟩
  have hi : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    have he := congrArg (fun z => angularSlotEdge l z.val) h
    simp only [enc,angularSlotEdge_gram,Option.some.injEq] at he
    exact he
  have hc := Nat.card_le_card_of_injective enc hi
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hc

/-- This is the actual quantitative angular-fault resource for the
centered endpoint family; original Gram properness is explicit. -/
theorem endpointAngularFaultEdges_card_le_twenty_slack (l : Fin j → ℕ)
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d) (P : SchurEndpointRawPairing l)
    (hnum : Wick.PreservesPartition (fun z : Slot l => schurEndpointCoordinate A D c z.1) P)
    (hD : SchurCyclicCoordinateValid D) :
    ((endpointAngularFaultEdges l P).card : ℤ) ≤ 20*endpointPairSlack l P := by
  have he := endpointAngularFaultEdges_card_le_largePairSlots l A D c P hnum hD
  have hb := endpointLargePairSlots_card_le_twenty_slack l A D c P hnum hD
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end
