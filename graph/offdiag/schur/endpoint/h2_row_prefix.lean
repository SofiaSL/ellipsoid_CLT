import graph.offdiag.schur.endpoint.quartic_row_chart
import graph.offdiag.schur.endpoint.angular_fault_budget
import graph.offdiag.schur.endpoint.whole_copy_quotient
import graph.alternating.matching
import graph.offdiag.schur.endpoint.singleton_circle_sharp
import graph.alternating.matching_sharp_profile_count

/-!
# H2 row prefix

This module collects the following parts, each in its own section:

- `row_decoder_data`
- `h2_row_prefix`
-/

/-! ## `row_decoder_data` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite MatchingEdges MatchingFiber
namespace EndpointRowDecoder
open MatchingEdges.AlternatingSlots
variable {j d m : ℕ} {l : Fin j → ℕ}

/-- Every original slot on a selected physical row has its actual row
and quartic port; this includes both original H2 rows at path length0. -/
noncomputable def endpointRowsSlotEquiv (l : Fin j → ℕ) (E : Finset (Row l)) :
    E × QuarticRowPort ≃ {z : Slot l // slotRow l z ∈ E} :=
  Equiv.ofBijective (fun a => ⟨rowSlotsEquiv l (a.1.val,a.2),by
    rw [rowSlotsEquiv_row]
    exact a.1.property⟩) ⟨by
    intro a b h
    have hh := (rowSlotsEquiv l).injective (congrArg Subtype.val h)
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst hh)
    · exact congrArg (fun z : Row l × QuarticRowPort => z.2) hh,by
    intro z
    obtain ⟨⟨r,p⟩,hrp⟩ := (rowSlotsEquiv l).surjective z.val
    have hr : r ∈ E := by
      have hh := congrArg (slotRow l) hrp
      rw [rowSlotsEquiv_row] at hh
      rw [hh]
      exact z.property
    exact ⟨(⟨r,hr⟩,p),Subtype.ext hrp⟩⟩

/-- EXACT fault-slot domain cardinality. No source injectivity or
numerical support hypothesis is needed to count original physical slots. -/
theorem endpointRowsSlot_card (l : Fin j → ℕ) (E : Finset (Row l)) :
    Nat.card {z : Slot l // slotRow l z ∈ E} = 4*E.card := by
  have hE : Nat.card E = E.card := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
  have hp : Nat.card QuarticRowPort = 4 := by
    simp only [QuarticRowPort,Nat.card_prod,Nat.card_fin]
  exact (Nat.card_congr (endpointRowsSlotEquiv l E).symm).trans (by
    rw [Nat.card_prod,hE,hp]
    omega)

noncomputable def faultRows (l : Fin j → ℕ) (P : SchurEndpointRawPairing l) :
    Finset (Row l) :=
  (largePairSlots (rawSlotMatching l P) (angularMatching l)).image (slotRow l)

noncomputable def endpointRows (l : Fin j → ℕ) : Finset (Row l) :=
  (Finset.univ : Finset (SchurCyclicRoot j)).image
    (fun f => slotRow l (endpointSlot l f.1 f.2 0))

noncomputable def rowData (l : Fin j → ℕ) (B : Finset (Row l)) :
    Canonical.Data (Slot l) (Row l) where
  row := slotRow l
  angular := angularMatching l
  circle := circleMatching l
  badRows := B
  chart := fun r _ => endpointRowPortEquiv l r
  chart_flip := fun r _ p => endpointRowPortEquiv_flip l r p

noncomputable def faultData (l : Fin j → ℕ) (P : SchurEndpointRawPairing l) :
    Canonical.Data (Slot l) (Row l) := rowData l (faultRows l P)

noncomputable def endpointData (l : Fin j → ℕ) (P : SchurEndpointRawPairing l) :
    Canonical.Data (Slot l) (Row l) := rowData l (faultRows l P ∪ endpointRows l)

theorem slotRow_mem_faultRows (P : SchurEndpointRawPairing l) (z : Slot l)
    (hz : z ∈ largePairSlots (rawSlotMatching l P) (angularMatching l)) :
    slotRow l z ∈ faultRows l P :=
  Finset.mem_image.mpr ⟨z,hz,rfl⟩

theorem faultRows_card_le_largePairSlots (P : SchurEndpointRawPairing l) :
    (faultRows l P).card ≤
      (largePairSlots (rawSlotMatching l P) (angularMatching l)).card :=
  Finset.card_image_le

theorem faultRows_card_le_twenty_slack (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m) :
    ((faultRows l P).card : ℤ) ≤ 20*endpointPairSlack l P := by
  have h := faultRows_card_le_largePairSlots P
  have hb := endpointLargePairSlots_card_le_twenty_slack l X.samples X.gram X.root
    P X.preserving X.gram_distinct
  omega

theorem faultRows_card_le_nat_layer (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m)
    (t : ℕ) (ht : endpointPairSlack l P ≤ (t : ℤ)) :
    (faultRows l P).card ≤ 20*t := by
  have h := faultRows_card_le_twenty_slack P S X
  omega

/-- Validity is proved only on actual original numerical support. -/
theorem faultData_valid (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m) :
    Canonical.Valid (faultData l P) (rawSlotMatching l P) := by
  intro z hz
  have hoff : z ∉ largePairSlots (rawSlotMatching l P) (angularMatching l) := by
    intro hl
    exact hz (slotRow_mem_faultRows P z hl)
  exact pairMatchings_commute_of_not_mem_largePairSlots
    (rawSlotMatching l P) (angularMatching l)
    (raw_ne_angular l X.samples X.gram X.root P X.preserving X.gram_distinct) z hoff

theorem endpointData_valid (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m) :
    Canonical.Valid (endpointData l P) (rawSlotMatching l P) := by
  intro z hz
  apply faultData_valid P S X z
  intro he
  exact hz (Finset.mem_union_left _ he)

theorem endpointData_no_common_mate (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m) (z : Slot l) :
    (rawSlotMatching l P).val z ≠ (endpointData l P).angular.val z :=
  raw_ne_angular l X.samples X.gram X.root P X.preserving X.gram_distinct z

theorem endpoint_row_mem (l : Fin j → ℕ) (f : SchurCyclicRoot j) (u : Fin 2) :
    slotRow l (endpointSlot l f.1 f.2 u) ∈ endpointRows l := by
  apply Finset.mem_image.mpr
  refine ⟨f,Finset.mem_univ _,?_⟩
  rw [slotRow_endpointSlot,slotRow_endpointSlot]

theorem endpointSlot_mem_anchors (P : SchurEndpointRawPairing l)
    (f : SchurCyclicRoot j) (u : Fin 2) :
    endpointSlot l f.1 f.2 u ∈ Canonical.anchors (endpointData l P) := by
  simp only [Canonical.anchors,Finset.mem_filter,Finset.mem_univ,true_and]
  exact Finset.mem_union_right _ (endpoint_row_mem l f u)

/-- The larger data is genuinely covered by its original H2 rows, even
at zero path length. No EveryCross/numerical witness is needed for reach. -/
theorem endpointData_covered (P : SchurEndpointRawPairing l) :
    Canonical.Covered (endpointData l P) := by
  intro y
  refine ⟨copyAnchor l (slotCopy l y),?_,?_⟩
  · exact endpointSlot_mem_anchors P (slotCopy l y,0) 0
  · have hle : rowCircleSlotSetoid l ≤
        Setoid.ker (slotRow l) ⊔ matchingSetoid (circleMatching l) :=
      sup_le le_sup_right le_sup_left
    exact hle (copyAnchor_rowCircle_related l y)

end EndpointRowDecoder
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `h2_row_prefix` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder
open InitialWrapHermite MatchingEdges MatchingFiber FiniteIncidence
open MatchingEdges.AlternatingSlots
open Canonical Canonical.QuarticComponent Canonical.WholeComponent
variable {j : ℕ} {l : Fin j → ℕ}

noncomputable local instance (priority := 2000) endpointH2PrefixSlotDecidableEq
    (l : Fin j → ℕ) : DecidableEq (Slot l) := fun a b => Classical.propDecidable (a = b)

abbrev H2RowPacket (l : Fin j → ℕ) := ℕ × (List (Slot l) × Fin 2)

def h2RowTargets (L : List (H2RowPacket l)) : List (Slot l) :=
  L.flatMap (fun a => a.2.1)

def HasH2Frontier (l : Fin j → ℕ) (K : Finset (Slot l)) : Prop :=
  ∃a : SchurCyclicRoot j × Fin 2, endpointSlot l a.1.1 a.1.2 a.2 ∉ K

noncomputable def h2FrontierIndex (l : Fin j → ℕ) (K : Finset (Slot l))
    (h : HasH2Frontier l K) : SchurCyclicRoot j × Fin 2 := Classical.choose h

noncomputable def h2Frontier (l : Fin j → ℕ) (K : Finset (Slot l))
    (h : HasH2Frontier l K) : Slot l :=
  endpointSlot l (h2FrontierIndex l K h).1.1 (h2FrontierIndex l K h).1.2
    (h2FrontierIndex l K h).2

theorem h2Frontier_not_mem (l : Fin j → ℕ) (K : Finset (Slot l))
    (h : HasH2Frontier l K) : h2Frontier l K h ∉ K := Classical.choose_spec h

noncomputable def h2RowPrefix (l : Fin j → ℕ) (E : Finset (Row l)) :
    (fuel : ℕ) → (P : SchurEndpointRawPairing l) → (K : Finset (Slot l)) →
    anchoredRowDomain (rowData l E) (rawSlotMatching l P) ⊆ K →
    Finset (Slot l) × List (H2RowPacket l)
  | 0,_,K,_ => (K,[])
  | fuel+1,P,K,hAP =>
    if h : HasH2Frontier l K then
      let x := h2Frontier l K h
      let ha := unseen_row_class_avoids_bad (rowData l E) (rawSlotMatching l P)
        K hAP x (h2Frontier_not_mem l K h)
      let n := rowSize (rowData l E) (rawSlotMatching l P) x - 2
      let U := rowClassUpdate (rowData l E) (rawSlotMatching l P) K x
      let Z := h2RowPrefix l E fuel P U (hAP.trans Finset.subset_union_left)
      (Z.1,(n,(originalEnteredTargets n (rowData l E) (rawSlotMatching l P) x ha,
        originalEnteredBit n (rowData l E) (rawSlotMatching l P) x ha))::Z.2)
    else (K,[])

theorem h2RowPrefix_contains (E : Finset (Row l)) (fuel : ℕ)
    (P : SchurEndpointRawPairing l) (K : Finset (Slot l))
    (hAP : anchoredRowDomain (rowData l E) (rawSlotMatching l P) ⊆ K) :
    K ⊆ (h2RowPrefix l E fuel P K hAP).1 := by
  induction fuel generalizing K with
  | zero => exact Finset.Subset.refl _
  | succ fuel ih =>
    by_cases h : HasH2Frontier l K
    · simpa only [h2RowPrefix,dite_eq_left h] using
        Finset.subset_union_left.trans
          (ih (rowClassUpdate (rowData l E) (rawSlotMatching l P) K (h2Frontier l K h))
            (hAP.trans Finset.subset_union_left))
    · simp only [h2RowPrefix,dite_eq_right h]
      exact Finset.Subset.refl _

theorem h2RowPrefix_mateClosed (E : Finset (Row l)) (fuel : ℕ)
    (P : SchurEndpointRawPairing l) (K : Finset (Slot l))
    (hAP : anchoredRowDomain (rowData l E) (rawSlotMatching l P) ⊆ K)
    (hK : MateClosed (rawSlotMatching l P) K) :
    MateClosed (rawSlotMatching l P) (h2RowPrefix l E fuel P K hAP).1 := by
  induction fuel generalizing K with
  | zero => exact hK
  | succ fuel ih =>
    by_cases h : HasH2Frontier l K
    · simpa only [h2RowPrefix,dite_eq_left h] using
        ih (rowClassUpdate (rowData l E) (rawSlotMatching l P) K (h2Frontier l K h))
          (hAP.trans Finset.subset_union_left)
          (rowClassUpdate_mateClosed (rowData l E) (rawSlotMatching l P) K hK (h2Frontier l K h))
    · simpa only [h2RowPrefix,dite_eq_right h] using hK

private theorem rowClassUpdate_rowClosed (E : Finset (Row l))
    (P : SchurEndpointRawPairing l) (K : Finset (Slot l))
    (hK : RowClosed (rowData l E) K) (x : Slot l) :
    RowClosed (rowData l E) (rowClassUpdate (rowData l E) (rawSlotMatching l P) K x) := by
  intro z hz y hzy
  rcases Finset.mem_union.mp hz with hz|hz
  · exact Finset.mem_union_left _ (hK z hz y hzy)
  · apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hh := (Finset.mem_filter.mp hz).2
    change (imageSetoid (rawSlotMatching l P) (slotRow l)).r (slotRow l y) (slotRow l x)
    change slotRow l z = slotRow l y at hzy
    change (imageSetoid (rawSlotMatching l P) (slotRow l)).r (slotRow l z) (slotRow l x) at hh
    exact hzy ▸ hh

theorem h2RowPrefix_rowClosed (E : Finset (Row l)) (fuel : ℕ)
    (P : SchurEndpointRawPairing l) (K : Finset (Slot l))
    (hAP : anchoredRowDomain (rowData l E) (rawSlotMatching l P) ⊆ K)
    (hK : RowClosed (rowData l E) K) :
    RowClosed (rowData l E) (h2RowPrefix l E fuel P K hAP).1 := by
  induction fuel generalizing K with
  | zero => exact hK
  | succ fuel ih =>
    by_cases h : HasH2Frontier l K
    · simpa only [h2RowPrefix,dite_eq_left h] using
        ih (rowClassUpdate (rowData l E) (rawSlotMatching l P) K (h2Frontier l K h))
          (hAP.trans Finset.subset_union_left) (rowClassUpdate_rowClosed E P K hK (h2Frontier l K h))
    · simpa only [h2RowPrefix,dite_eq_right h] using hK

theorem h2RowPrefix_packet_count_le (E : Finset (Row l)) (fuel : ℕ)
    (P : SchurEndpointRawPairing l) (K : Finset (Slot l))
    (hAP : anchoredRowDomain (rowData l E) (rawSlotMatching l P) ⊆ K) :
    (h2RowPrefix l E fuel P K hAP).2.length ≤ fuel := by
  induction fuel generalizing K with
  | zero => simp only [h2RowPrefix,List.length_nil,Nat.le_refl]
  | succ fuel ih =>
    by_cases h : HasH2Frontier l K
    · have hh := ih (rowClassUpdate (rowData l E) (rawSlotMatching l P) K (h2Frontier l K h))
        (hAP.trans Finset.subset_union_left)
      simpa only [h2RowPrefix,dite_eq_left h,List.length_cons] using Nat.succ_le_succ hh
    · simp only [h2RowPrefix,dite_eq_right h,List.length_nil,Nat.zero_le]

/-- Every computed relative row packet stores exactly its continuation
number of original-slot targets, including the genuine size2 zero case. -/
theorem h2RowPrefix_packet_targets_length (E : Finset (Row l)) (fuel : ℕ)
    (P : SchurEndpointRawPairing l) (K : Finset (Slot l))
    (hAP : anchoredRowDomain (rowData l E) (rawSlotMatching l P) ⊆ K) :
    ∀a ∈ (h2RowPrefix l E fuel P K hAP).2, a.2.1.length = a.1 := by
  induction fuel generalizing K with
  | zero => intro a ha; simp only [h2RowPrefix,List.not_mem_nil] at ha
  | succ fuel ih =>
    by_cases h : HasH2Frontier l K
    · intro a ha
      simp only [h2RowPrefix,dite_eq_left h,List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact originalEnteredTargets_length _ _ _ _ _
      · exact ih (rowClassUpdate (rowData l E) (rawSlotMatching l P) K (h2Frontier l K h))
          (hAP.trans Finset.subset_union_left) a ha
    · intro a ha
      simp only [h2RowPrefix,dite_eq_right h,List.not_mem_nil] at ha

theorem h2RowPrefix_covers_endpoints (E : Finset (Row l)) (fuel : ℕ)
    (P : SchurEndpointRawPairing l) (K : Finset (Slot l))
    (hAP : anchoredRowDomain (rowData l E) (rawSlotMatching l P) ⊆ K)
    (hcap : Fintype.card (Slot l) ≤ K.card+fuel) :
    ∀a : SchurCyclicRoot j × Fin 2,
      endpointSlot l a.1.1 a.1.2 a.2 ∈ (h2RowPrefix l E fuel P K hAP).1 := by
  induction fuel generalizing K with
  | zero =>
    have hu : K=Finset.univ := by
      apply Finset.eq_univ_of_card
      have hh := Finset.card_le_univ K
      omega
    intro a
    simpa only [h2RowPrefix,hu] using Finset.mem_univ (endpointSlot l a.1.1 a.1.2 a.2)
  | succ fuel ih =>
    by_cases h : HasH2Frontier l K
    · have hg := rowClassUpdate_card_gt (rowData l E) (rawSlotMatching l P) K
        (h2Frontier l K h) (h2Frontier l K h) (h2Frontier_not_mem l K h) rfl
      have hh := ih (rowClassUpdate (rowData l E) (rawSlotMatching l P) K (h2Frontier l K h))
        (hAP.trans Finset.subset_union_left) (by omega)
      simpa only [h2RowPrefix,dite_eq_left h] using hh
    · intro a
      have ha : endpointSlot l a.1.1 a.1.2 a.2 ∈ K := by
        by_contra hn
        exact h ⟨a,hn⟩
      simpa only [h2RowPrefix,dite_eq_right h] using ha

/-- The original H2 seed is used only as proved known original mates.
The whole selected row class/domain is reconstructed from the computed
relative packet; no corresponding class or inverse premise is supplied. -/
theorem h2RowPrefix_recovery (E : Finset (Row l)) (fuel : ℕ)
    (P G : SchurEndpointRawPairing l)
    (hP : Valid (rowData l E) (rawSlotMatching l P))
    (hG : Valid (rowData l E) (rawSlotMatching l G))
    (hPT : ∀z,(rawSlotMatching l P).val z ≠ (angularMatching l).val z)
    (hGT : ∀z,(rawSlotMatching l G).val z ≠ (angularMatching l).val z)
    (hPS : Supported (rowData l E) (rawSlotMatching l P))
    (hGS : Supported (rowData l E) (rawSlotMatching l G))
    (hH : ∀a : SchurCyclicRoot j × Fin 2,
      P.val (endpointSlot l a.1.1 a.1.2 a.2)=G.val (endpointSlot l a.1.1 a.1.2 a.2))
    (K : Finset (Slot l))
    (hAP : anchoredRowDomain (rowData l E) (rawSlotMatching l P) ⊆ K)
    (hAG : anchoredRowDomain (rowData l E) (rawSlotMatching l G) ⊆ K)
    (hKP : MateClosed (rawSlotMatching l P) K) (hKG : MateClosed (rawSlotMatching l G) K)
    (hknown : ∀z ∈ K,P.val z=G.val z)
    (hcode : (h2RowPrefix l E fuel P K hAP).2=(h2RowPrefix l E fuel G K hAG).2) :
    (h2RowPrefix l E fuel P K hAP).1=(h2RowPrefix l E fuel G K hAG).1 ∧
      ∀z ∈ (h2RowPrefix l E fuel P K hAP).1,P.val z=G.val z := by
  induction fuel generalizing K with
  | zero => exact ⟨rfl,hknown⟩
  | succ fuel ih =>
    by_cases h : HasH2Frontier l K
    · let x := h2Frontier l K h
      have hx : x ∉ K := h2Frontier_not_mem l K h
      let haP := unseen_row_class_avoids_bad (rowData l E) (rawSlotMatching l P) K hAP x hx
      let haG := unseen_row_class_avoids_bad (rowData l E) (rawSlotMatching l G) K hAG x hx
      have hsP := hPS (slotRow l x)
      have hsG := hGS (slotRow l x)
      change 2 ≤ rowSize (rowData l E) (rawSlotMatching l P) x at hsP
      change 2 ≤ rowSize (rowData l E) (rawSlotMatching l G) x at hsG
      have hh := hcode
      simp only [h2RowPrefix,dite_eq_left h,List.cons.injEq] at hh
      have hn := congrArg (fun a : H2RowPacket l => a.1) hh.1
      have ht0 := congrArg (fun a : H2RowPacket l => a.2.1) hh.1
      have hb0 := congrArg (fun a : H2RowPacket l => a.2.2) hh.1
      change rowSize (rowData l E) (rawSlotMatching l P) x-2 =
        rowSize (rowData l E) (rawSlotMatching l G) x-2 at hn
      change originalEnteredTargets (rowSize (rowData l E) (rawSlotMatching l P) x-2)
          (rowData l E) (rawSlotMatching l P) x haP =
        originalEnteredTargets (rowSize (rowData l E) (rawSlotMatching l G) x-2)
          (rowData l E) (rawSlotMatching l G) x haG at ht0
      change originalEnteredBit (rowSize (rowData l E) (rawSlotMatching l P) x-2)
          (rowData l E) (rawSlotMatching l P) x haP =
        originalEnteredBit (rowSize (rowData l E) (rawSlotMatching l G) x-2)
          (rowData l E) (rawSlotMatching l G) x haG at hb0
      have hs : rowSize (rowData l E) (rawSlotMatching l P) x =
          rowSize (rowData l E) (rawSlotMatching l G) x := by omega
      have hPc : rowSize (rowData l E) (rawSlotMatching l P) x =
          (rowSize (rowData l E) (rawSlotMatching l P) x-2)+2 := by omega
      have hGc : rowSize (rowData l E) (rawSlotMatching l G) x =
          (rowSize (rowData l E) (rawSlotMatching l P) x-2)+2 := by omega
      have ht : originalEnteredTargets
          (rowSize (rowData l E) (rawSlotMatching l P) x-2) (rowData l E) (rawSlotMatching l P) x haP =
          originalEnteredTargets (rowSize (rowData l E) (rawSlotMatching l P) x-2)
            (rowData l E) (rawSlotMatching l G) x haG := by
        simpa only [← hn] using ht0
      have hb : originalEnteredBit
          (rowSize (rowData l E) (rawSlotMatching l P) x-2) (rowData l E) (rawSlotMatching l P) x haP =
          originalEnteredBit (rowSize (rowData l E) (rawSlotMatching l P) x-2)
            (rowData l E) (rawSlotMatching l G) x haG := by
        simpa only [← hn] using hb0
      have hall : ∀z,(imageSetoid (rawSlotMatching l P) (slotRow l)).r
          (slotRow l z) (slotRow l x) → P.val z=G.val z :=
        original_entered_row_record_ext _ (rowData l E) (rawSlotMatching l P) (rawSlotMatching l G)
          hP hG hPT hGT x haP haG hPc hGc (hH (h2FrontierIndex l K h)) ht hb
      have hdom := original_row_component_domain_eq (rawSlotMatching l P)
        (rawSlotMatching l G) (slotRow l) (slotRow l x) hall hs
      have hupdate : rowClassUpdate (rowData l E) (rawSlotMatching l P) K x =
          rowClassUpdate (rowData l E) (rawSlotMatching l G) K x :=
        congrArg (fun U => K ∪ U) hdom
      have hnew : ∀z ∈ rowClassUpdate (rowData l E) (rawSlotMatching l P) K x,
          P.val z=G.val z := by
        intro z hz
        rcases Finset.mem_union.mp hz with hz|hz
        · exact hknown z hz
        · exact hall z (Finset.mem_filter.mp hz).2
      have hKG' : MateClosed (rawSlotMatching l G)
          (rowClassUpdate (rowData l E) (rawSlotMatching l P) K x) := by
        rw [hupdate]
        exact rowClassUpdate_mateClosed (rowData l E) (rawSlotMatching l G) K hKG x
      have htail :
          (h2RowPrefix l E fuel P (rowClassUpdate (rowData l E) (rawSlotMatching l P) K x)
            (hAP.trans Finset.subset_union_left)).2 =
          (h2RowPrefix l E fuel G (rowClassUpdate (rowData l E) (rawSlotMatching l P) K x)
            (hAG.trans Finset.subset_union_left)).2 := by
        have htt := hh.2
        change (h2RowPrefix l E fuel P (rowClassUpdate (rowData l E) (rawSlotMatching l P) K x)
            (hAP.trans Finset.subset_union_left)).2 =
          (h2RowPrefix l E fuel G (rowClassUpdate (rowData l E) (rawSlotMatching l G) K x)
            (hAG.trans Finset.subset_union_left)).2 at htt
        simpa only [← hupdate] using htt
      have hr := ih (rowClassUpdate (rowData l E) (rawSlotMatching l P) K x)
        (hAP.trans Finset.subset_union_left) (hAG.trans Finset.subset_union_left)
        (rowClassUpdate_mateClosed (rowData l E) (rawSlotMatching l P) K hKP x) hKG' hnew htail
      have hupdate0 := hupdate
      dsimp only [x] at hupdate0 hr
      simpa only [h2RowPrefix,dite_eq_left h,hupdate0] using hr
    · exact ⟨by simp only [h2RowPrefix,dite_eq_right h],by
        simpa only [h2RowPrefix,dite_eq_right h] using hknown⟩

/-- The continuation cost spent by this prefix is EXACTLY the drop of
the SAME original row potential later used by the whole decoder. -/
theorem h2RowPrefix_potential_balance (E : Finset (Row l)) (fuel : ℕ)
    (P : SchurEndpointRawPairing l) (K : Finset (Slot l))
    (hAP : anchoredRowDomain (rowData l E) (rawSlotMatching l P) ⊆ K) :
    (h2RowTargets (h2RowPrefix l E fuel P K hAP).2).length +
        rowPotential (rowData l E) (rawSlotMatching l P) id (h2RowPrefix l E fuel P K hAP).1 =
      rowPotential (rowData l E) (rawSlotMatching l P) id K := by
  induction fuel generalizing K with
  | zero => simp only [h2RowPrefix,h2RowTargets,List.flatMap_nil,List.length_nil,Nat.zero_add]
  | succ fuel ih =>
    by_cases h : HasH2Frontier l K
    · have ht := ih (rowClassUpdate (rowData l E) (rawSlotMatching l P) K (h2Frontier l K h))
        (hAP.trans Finset.subset_union_left)
      have hd := rowPotential_drop (rowData l E) (rawSlotMatching l P) id K
        (h2Frontier l K h) (h2Frontier l K h) (h2Frontier_not_mem l K h) rfl
      simp only [id_eq] at hd
      simp only [h2RowTargets] at ht
      simp only [h2RowPrefix,dite_eq_left h,h2RowTargets,List.flatMap_cons,List.length_append,
        originalEnteredTargets_length]
      omega
    · simp only [h2RowPrefix,dite_eq_right h,h2RowTargets,List.flatMap_nil,List.length_nil,Nat.zero_add]

noncomputable def faultStart (P : SchurEndpointRawPairing l) : Finset (Slot l) :=
  (closeRows (faultData l P) (Fintype.card (Slot l)) (rawSlotMatching l P)
    (initial (rawSlotMatching l P) (anchors (faultData l P)))
    (initial_contains _ _) (initial_mateClosed _ _)).1

theorem faultStart_domain (P : SchurEndpointRawPairing l) :
    faultStart P=anchoredRowDomain (faultData l P) (rawSlotMatching l P) :=
  initial_closeRows_domain (faultData l P) (rawSlotMatching l P)

theorem faultStart_mateClosed (P : SchurEndpointRawPairing l) :
    MateClosed (rawSlotMatching l P) (faultStart P) :=
  closeRows_mateClosed (faultData l P) _ _ _ _ _

theorem faultStart_rowClosed (P : SchurEndpointRawPairing l) :
    RowClosed (faultData l P) (faultStart P) :=
  closeRows_rowClosed (faultData l P) _ _ _ _ _ (by omega)

noncomputable def h2PrefixFromFault (P : SchurEndpointRawPairing l) :
    Finset (Slot l) × List (H2RowPacket l) :=
  h2RowPrefix l (faultRows l P) (Fintype.card (Slot l)) P (faultStart P)
    (by
      change anchoredRowDomain (faultData l P) (rawSlotMatching l P) ⊆ faultStart P
      exact (faultStart_domain P).symm.subset)

theorem h2PrefixFromFault_packet_targets_length (P : SchurEndpointRawPairing l) :
    ∀a ∈ (h2PrefixFromFault P).2, a.2.1.length = a.1 :=
  h2RowPrefix_packet_targets_length _ _ P _ _

theorem h2PrefixFromFault_mateClosed (P : SchurEndpointRawPairing l) :
    MateClosed (rawSlotMatching l P) (h2PrefixFromFault P).1 :=
  h2RowPrefix_mateClosed _ _ P _ _ (faultStart_mateClosed P)

theorem h2PrefixFromFault_rowClosed (P : SchurEndpointRawPairing l) :
    RowClosed (faultData l P) (h2PrefixFromFault P).1 :=
  h2RowPrefix_rowClosed _ _ P _ _ (faultStart_rowClosed P)

theorem h2PrefixFromFault_covers_endpoints (P : SchurEndpointRawPairing l)
    (a : SchurCyclicRoot j × Fin 2) :
    endpointSlot l a.1.1 a.1.2 a.2 ∈ (h2PrefixFromFault P).1 :=
  h2RowPrefix_covers_endpoints _ _ P _ _ (by omega) a

theorem h2PrefixFromFault_anchors (P : SchurEndpointRawPairing l) :
    anchors (endpointData l P) ⊆ (h2PrefixFromFault P).1 := by
  intro z hz
  have hb := hz
  simp only [anchors,Finset.mem_filter,Finset.mem_univ,true_and] at hb
  change slotRow l z ∈ faultRows l P ∪ endpointRows l at hb
  rcases Finset.mem_union.mp hb with he|he
  · apply h2RowPrefix_contains (faultRows l P) (Fintype.card (Slot l)) P (faultStart P) _
    rw [faultStart_domain]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨slotRow l z,he,
      (imageSetoid (rawSlotMatching l P) (slotRow l)).refl _⟩⟩
  · obtain ⟨f,hf,hr⟩ := Finset.mem_image.mp he
    exact h2PrefixFromFault_rowClosed P (endpointSlot l f.1 f.2 0)
      (h2PrefixFromFault_covers_endpoints P (f,0)) z hr

theorem h2PrefixFromFault_domain (P : SchurEndpointRawPairing l) :
    anchoredRowDomain (endpointData l P) (rawSlotMatching l P) ⊆ (h2PrefixFromFault P).1 :=
  anchoredDomain_le_of_closed (endpointData l P) (rawSlotMatching l P) _
    (h2PrefixFromFault_anchors P) (h2PrefixFromFault_mateClosed P) (h2PrefixFromFault_rowClosed P)

noncomputable def h2FinalRun (P : SchurEndpointRawPairing l) :
    List (Canonical.WholeComponent.Packet (Slot l)) :=
  encode (endpointData l P) (endpointData_covered P) (Fintype.card (Slot l)) (rawSlotMatching l P)
    (h2PrefixFromFault P).1 (h2PrefixFromFault_anchors P)
      (h2PrefixFromFault_domain P) (h2PrefixFromFault_mateClosed P)

/-- The prefix and the remaining whole-row queue share ONE kappa_R
allowance. The separate Stage-A fault closure has its own existing bound. -/
theorem h2Prefix_then_final_row_targets_le (P : SchurEndpointRawPairing l) :
    (h2RowTargets (h2PrefixFromFault P).2).length +
        (rowTargets (h2FinalRun P)).length ≤ quotientContinuationCost (rowSetoid P) := by
  have hb := h2RowPrefix_potential_balance (faultRows l P) (Fintype.card (Slot l))
    P (faultStart P) (by
      change anchoredRowDomain (faultData l P) (rawSlotMatching l P) ⊆ faultStart P
      exact (faultStart_domain P).symm.subset)
  have hf : (rowTargets (h2FinalRun P)).length ≤
      rowPotential (endpointData l P) (rawSlotMatching l P) id (h2PrefixFromFault P).1 := by
    unfold h2FinalRun
    rw [(encode_address_statistics (endpointData l P) (endpointData_covered P)
      (Fintype.card (Slot l)) (rawSlotMatching l P) (h2PrefixFromFault P).1
      (h2PrefixFromFault_anchors P) (h2PrefixFromFault_domain P) (h2PrefixFromFault_mateClosed P)).1]
    exact encode_row_measure_le (endpointData l P) (endpointData_covered P)
      (Fintype.card (Slot l)) (rawSlotMatching l P) (h2PrefixFromFault P).1
      (h2PrefixFromFault_anchors P) (h2PrefixFromFault_domain P) (h2PrefixFromFault_mateClosed P) id
  have hp : rowPotential (faultData l P) (rawSlotMatching l P) id (faultStart P) ≤
      quotientContinuationCost (imageSetoid (rawSlotMatching l P) (slotRow l)) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hh : (h2RowTargets (h2PrefixFromFault P).2).length + (rowTargets (h2FinalRun P)).length ≤
      rowPotential (faultData l P) (rawSlotMatching l P) id (faultStart P) := by
    change (h2RowTargets (h2PrefixFromFault P).2).length +
      rowPotential (faultData l P) (rawSlotMatching l P) id (h2PrefixFromFault P).1 =
        rowPotential (faultData l P) (rawSlotMatching l P) id (faultStart P) at hb
    change (rowTargets (h2FinalRun P)).length ≤
      rowPotential (faultData l P) (rawSlotMatching l P) id (h2PrefixFromFault P).1 at hf
    omega
  rw [rowSetoid_eq_image]
  exact hh.trans hp

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder

end
