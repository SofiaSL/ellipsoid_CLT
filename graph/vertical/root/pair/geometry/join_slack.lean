import graph.alternating.matching_slot_frontier
import graph.vertical.root.pair.trace.row_connectivity
import graph.vertical.root.pair.trace.circle
import graph.vertical.root.pair.geometry.gram_slot_transport
import graph.vertical.root.pair.angular.dimension_gap
import graph.three
import graph.two.slot_row_mate_recovery

/-!
# Join slack

This module collects the following parts, each in its own section:

- `alternating_frontier`: Genuine source/root entries anchor the alternating original-slot graph
- `dimension_gap`: Actual root-pair dimension gap for cactus sources and introduced stems
- `excess_charges`: Genuine excess charges retain the exact source-ghost baseline
- `join_slack`: Actual row/contour incidence cycles consume the original excess
-/

/-! ## `alternating_frontier` -/

section

/-! # Genuine source/root entries anchor the alternating original-slot graph

All literal anchored-root slots are protected entries. Actual constructed
source geometry, including introduced stems, proves that every original
slot is connected to one of these entries through original physical rows
and the true cyclic circle matching. No coverage premise is supplied to
the actual frontier theorem.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {N : ℕ}

noncomputable def originalRootEntries (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3)
    (l : Fin N→ℕ) : Finset (GlobalSlots (productDegree τ k l)):=
  Finset.univ.filter (fun z=>∃b : Fin N,factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩)

 theorem originalRootEntries_cover (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3)
    (l : Fin N→ℕ) (G : ∀b,SourceGeometry (τ b)) (hN : 0< N)
    (y : GlobalSlots (productDegree τ k l)) :
    ∃a∈originalRootEntries τ k l,
      (Setoid.ker (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1) ⊔
        matchingSetoid (circleMatching τ k l G)).r a y:=by
  let J:=Setoid.ker (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1) ⊔
    matchingSetoid (circleMatching τ k l G)
  have hC : Setoid.ker (tracedSlotCircle τ k l)≤ J:=by
    intro x z hxz
    exact (le_sup_right : matchingSetoid (circleMatching τ k l G)≤ J)
      ((tracedSlotCircle_eq_iff_matching τ k l G x z).mp hxz)
  let b : Fin N:=⟨0,hN⟩
  let a:=lastIncomingSlot τ k l b 0
  have ha : a∈originalRootEntries τ k l:=Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,⟨b,lastIncomingSlot_row τ k l b 0⟩⟩
  refine ⟨a,ha,?_⟩
  have hA:=Connectivity.original_slot_class_eq_zero τ k l G J le_sup_left hC hN a
  have hY:=Connectivity.original_slot_class_eq_zero τ k l G J le_sup_left hC hN y
  exact Quotient.exact (hA.trans hY.symm)

 theorem exists_original_rooted_slot_frontier (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3)
    (l : Fin N→ℕ) (G : ∀b,SourceGeometry (τ b)) (hN : 0< N)
    (U : Finset (GlobalSlots (productDegree τ k l)))
    (hroots : originalRootEntries τ k l⊆U) (hU : U≠Finset.univ) :
    ∃x∈U,∃y∉U,factorRow τ l x.1=factorRow τ l y.1 ∨ y=(circleMatching τ k l G).val x:=
  AlternatingSlots.exists_original_frontier (circleMatching τ k l G)
    (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)
    (originalRootEntries τ k l) U hroots (originalRootEntries_cover τ k l G hN) hU

 theorem exists_stem_original_rooted_slot_frontier (σ : Fin N→ FramedShape) (r : Fin N→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (k : Fin N→ Fin 3) (l : Fin N→ℕ) (hN : 0< N)
    (U : Finset (GlobalSlots (productDegree (stemFamily σ r) k l)))
    (hroots : originalRootEntries (stemFamily σ r) k l⊆U) (hU : U≠Finset.univ) :
    ∃x∈U,∃y∉U,factorRow (stemFamily σ r) l x.1=factorRow (stemFamily σ r) l y.1 ∨
      y=(circleMatching (stemFamily σ r) k l (stemFamilySourceGeometry σ r hσ)).val x:=
  exists_original_rooted_slot_frontier (stemFamily σ r) k l (stemFamilySourceGeometry σ r hσ) hN U hroots hU

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace

end

/-! ## `dimension_gap` -/

section

/-! # Actual root-pair dimension gap for cactus sources and introduced stems

The genuine cyclic circle matching includes the original trace joins.
Actual source/walk connectivity makes the full row join connected.  The
literal QT owner count and original slot count therefore give the whole
signed deficit gap, including for the constructed source stem family.
No horizontal-shape premise is imposed on an introduced stem.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber MatchingEdges ThreeMatching

 theorem angular_pair_exact_charge {K : ℕ} (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l) (hK : 0< K) :
    (generatedClassEdgeCount τ l : ℤ)+(K : ℤ)-(Nat.card (SourceGhost τ k) : ℤ)-
      (Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (matching τ k l G))) : ℤ)≤
        generatedClassDeficit τ k l nextIndex P:=by
  have he:=row_join_euler (rawSlotMatching τ k l P) (circleMatching τ k l G) (matching τ k l G)
    (Setoid.ker (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1))
  rw [row_join_card τ k l G P (matching τ k l G) (matching_row τ k l G)] at he
  have hg:=full_join_card_le_one τ k l G P (matching τ k l G) hK
  have hc:=generatedCircleCount_eq_pair_add_ghost τ k l G P
  have hs:=SourceGeometry.originalSlot_card_add_ghosts τ k l G
  have hf:=angularFace_count_add_ghost_ge τ k l G hK
  unfold generatedClassDeficit
  omega

 theorem angular_pair_slack_charge {K : ℕ} (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l) (hK : 0< K) :
    2*(generatedClassEdgeCount τ l : ℤ)-(Nat.card (SourceGhost τ k) : ℤ)-
      2*(Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (matching τ k l G))) : ℤ)≤
        2*generatedClassDeficit τ k l nextIndex P-(K : ℤ):=by
  have he:=angular_pair_exact_charge τ k l G P hK
  have hg:=sourceGhost_card_le_copies τ k
  simp only [Fintype.card_fin] at hg
  omega

 theorem sameRaw_dimension_gap_twice_with_ghost {K d m : ℕ}
    (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l) (hK : 0< K)
    (hn : Nonempty (SameRawNumericLabels τ k l nextIndex P d m)) :
    2*(K : ℤ)-(Nat.card (SourceGhost τ k) : ℤ)≤2*generatedClassDeficit τ k l nextIndex P:=by
  obtain ⟨Y⟩:=hn
  let W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l Y.sourceRows Y.sourceCircles (walkOutput l Y.walkRows)
        Y.outerLeft Y.outerRight (fun b=>pathLabels (Y.walkRows b) (Y.gramCircles b))):=⟨P,Y.preserving⟩
  have he:=angular_pair_exact_charge τ k l G P hK
  have hp:=angular_pair_components_card_bound τ k l Y.sourceRows Y.sourceCircles Y.walkRows
    Y.gramCircles Y.outerLeft Y.outerRight W G Y.outer_distinct Y.gram_distinct
  change 2*Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (matching τ k l G)))+
    Nat.card (SourceGhost τ k)≤2*generatedClassEdgeCount τ l at hp
  omega

 theorem sameRaw_dimension_gap {q d m : ℕ} (τ : Fin (2*q)→ FramedShape)
    (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ) (G : ∀b,SourceGeometry (τ b))
    (P : RawPairing τ k l) (hq : 0< q)
    (hn : Nonempty (SameRawNumericLabels τ k l nextIndex P d m)) :
    (q : ℤ)≤ generatedClassDeficit τ k l nextIndex P:=by
  have he:=sameRaw_dimension_gap_twice_with_ghost τ k l G P (by omega : 0<2*q) hn
  have hg:=sourceGhost_card_le_copies τ k
  simp only [Fintype.card_fin] at hg
  push_cast at he
  omega

/-- The original source supplies the entire introduced-stem certificate.
The conclusion concerns the unchanged actual original Wick pairing. -/
 theorem sameRaw_stem_dimension_gap {q d m : ℕ} (σ : Fin (2*q)→ FramedShape)
    (r : Fin (2*q)→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b))
    (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ) (P : RawPairing (stemFamily σ r) k l)
    (hq : 0< q) (hn : Nonempty (SameRawNumericLabels (stemFamily σ r) k l nextIndex P d m)) :
    (q : ℤ)≤ generatedClassDeficit (stemFamily σ r) k l nextIndex P:=
  sameRaw_dimension_gap (stemFamily σ r) k l (stemFamilySourceGeometry σ r hσ) P hq hn

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace

end

/-! ## `excess_charges` -/

section

/-! # Genuine excess charges retain the exact source-ghost baseline

All inequalities concern the original slot matchings.  The whole angular
slot surplus is paid by delta-q, and the computed eight-slot root copies
are counted exactly by copies minus actual source ghosts.  In particular
introduced stems incur no auxiliary length cost in these budgets.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber MatchingEdges

noncomputable def actualRoot8Copies {K : ℕ} (k : Fin K→ Fin 3) : Finset (Fin K):=
  Finset.univ.filter (fun b=>k b=0)

 theorem root8_copies_add_ghost_eq {K : ℕ} (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) :
    (actualRoot8Copies k).card+Nat.card (SourceGhost τ k)=K:=by
  unfold actualRoot8Copies
  rw [Finset.card_filter,sourceGhost_card_sum,←Finset.sum_add_distrib]
  calc
    _=∑_b : Fin K,1:=by
      apply Finset.sum_congr rfl
      intro b _
      generalize k b=v
      fin_cases v <;> decide
    _=_:=by simp

 theorem original_slot_surplus_le_four_excess {q : ℕ} (τ : Fin (2*q)→ FramedShape)
    (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ) (G : ∀b,SourceGeometry (τ b))
    (P : RawPairing τ k l) (hq : 0< q) :
    (Nat.card (GlobalSlots (productDegree τ k l)) : ℤ)-
      4*(Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (matching τ k l G))) : ℤ)≤
        4*(generatedClassDeficit τ k l nextIndex P-(q : ℤ)):=by
  have he:=angular_pair_slack_charge τ k l G P (by omega : 0<2*q)
  have hs:=SourceGeometry.originalSlot_card_add_ghosts τ k l G
  push_cast at he
  omega

 theorem original_slot_surplus_nonneg {K d m : ℕ} (τ : Fin K→ FramedShape)
    (k : Fin K→ Fin 3) (l : Fin K→ℕ) (G : ∀b,SourceGeometry (τ b))
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l nextIndex P d m) :
    0≤(Nat.card (GlobalSlots (productDegree τ k l)) : ℤ)-
      4*(Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (matching τ k l G))) : ℤ):=by
  let W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l Y.sourceRows Y.sourceCircles (walkOutput l Y.walkRows)
        Y.outerLeft Y.outerRight (fun b=>pathLabels (Y.walkRows b) (Y.gramCircles b))):=⟨P,Y.preserving⟩
  have hp:=angular_pair_components_card_bound τ k l Y.sourceRows Y.sourceCircles Y.walkRows
    Y.gramCircles Y.outerLeft Y.outerRight W G Y.outer_distinct Y.gram_distinct
  have hs:=SourceGeometry.originalSlot_card_add_ghosts τ k l G
  change 2*Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (matching τ k l G)))+
    Nat.card (SourceGhost τ k)≤2*generatedClassEdgeCount τ l at hp
  omega

 theorem root8_copies_card_le_twice_excess {q d m : ℕ} (τ : Fin (2*q)→ FramedShape)
    (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ) (G : ∀b,SourceGeometry (τ b))
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l nextIndex P d m) (hq : 0< q) :
    ((actualRoot8Copies k).card : ℤ)≤2*(generatedClassDeficit τ k l nextIndex P-(q : ℤ)):=by
  have he:=sameRaw_dimension_gap_twice_with_ghost τ k l G P (by omega : 0<2*q) ⟨Y⟩
  have hg:=root8_copies_add_ghost_eq τ k
  push_cast at he
  omega

 theorem large_pair_slots_card_le_twenty_excess {q d m : ℕ} (τ : Fin (2*q)→ FramedShape)
    (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ) (G : ∀b,SourceGeometry (τ b))
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l nextIndex P d m) (hq : 0< q) :
    ((largePairSlots (rawSlotMatching τ k l P) (matching τ k l G)).card : ℤ)≤
      20*(generatedClassDeficit τ k l nextIndex P-(q : ℤ)):=by
  let W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l Y.sourceRows Y.sourceCircles (walkOutput l Y.walkRows)
        Y.outerLeft Y.outerRight (fun b=>pathLabels (Y.walkRows b) (Y.gramCircles b))):=⟨P,Y.preserving⟩
  have hb:=largePairSlots_card_add_twenty_components_le_five_slots (rawSlotMatching τ k l P)
    (matching τ k l G) (matching_no_common_original_mate τ k l Y.sourceRows Y.sourceCircles Y.walkRows
      Y.gramCircles Y.outerLeft Y.outerRight W G Y.outer_distinct Y.gram_distinct)
  have he:=original_slot_surplus_le_four_excess τ k l G P hq
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace

end

/-! ## `join_slack` -/

section

/-! # Actual row/contour incidence cycles consume the original excess

The integer is the cycle rank of the genuine bipartite incidence graph:
PT components are edges, actual row and PQT classes are vertices. Its
nonnegativity follows from finite partition rank loss. The original
three-matching Euler inequality pays it jointly with large-component
surplus and the computed eight-slot root copies.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber MatchingEdges
open ThreeMatching FinitePartitionLoss

noncomputable def angularJoinSlack {K : ℕ} (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l) : ℤ:=
  (Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (matching τ k l G))) : ℤ)-
    (generatedRowCount τ k l P : ℤ)-
    (Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (matching τ k l G) ⊔
      matchingSetoid (circleMatching τ k l G))) : ℤ)+
    (Nat.card (Quotient ((pairSetoid (rawSlotMatching τ k l P) (matching τ k l G) ⊔
      matchingSetoid (circleMatching τ k l G)) ⊔
      Setoid.ker (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1))) : ℤ)

 theorem angularJoinSlack_nonneg {K : ℕ} (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l) :
    0≤ angularJoinSlack τ k l G P:=by
  have hl:=quotient_join_loss_le_of_base_le
    (pairSetoid (rawSlotMatching τ k l P) (matching τ k l G))
    (pairSetoid (rawSlotMatching τ k l P) (matching τ k l G) ⊔
      matchingSetoid (circleMatching τ k l G))
    (Setoid.ker (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)) le_sup_left
  rw [row_join_card τ k l G P (matching τ k l G) (matching_row τ k l G)] at hl
  unfold angularJoinSlack
  omega

 theorem angular_pair_exact_charge_with_join_slack {K : ℕ}
    (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l) (hK : 0< K) :
    (generatedClassEdgeCount τ l : ℤ)+(K : ℤ)-(Nat.card (SourceGhost τ k) : ℤ)-
      (Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (matching τ k l G))) : ℤ)+
        2*angularJoinSlack τ k l G P≤ generatedClassDeficit τ k l nextIndex P:=by
  have he:=pair_components_euler (rawSlotMatching τ k l P) (circleMatching τ k l G)
    (matching τ k l G)
  rw [globalSetoid_triple_eq_row_joins] at he
  have hg:=full_join_card_le_one τ k l G P (matching τ k l G) hK
  have hc:=generatedCircleCount_eq_pair_add_ghost τ k l G P
  have hs:=SourceGeometry.originalSlot_card_add_ghosts τ k l G
  have hf:=angularFace_count_add_ghost_ge τ k l G hK
  change Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (circleMatching τ k l G)))+
    Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (matching τ k l G)))+
    Nat.card (Quotient (pairSetoid (circleMatching τ k l G) (matching τ k l G)))≤
      Nat.card (GlobalSlots (productDegree τ k l))/2+
      2*Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (matching τ k l G) ⊔
        matchingSetoid (circleMatching τ k l G))) at he
  unfold angularJoinSlack generatedClassDeficit
  omega

 theorem original_slot_root_join_joint_charge {q : ℕ}
    (τ : Fin (2*q)→ FramedShape) (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l) (hq : 0< q) :
    (Nat.card (GlobalSlots (productDegree τ k l)) : ℤ)-
      4*(Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (matching τ k l G))) : ℤ)+
      2*((actualRoot8Copies k).card : ℤ)+8*angularJoinSlack τ k l G P≤
        4*(generatedClassDeficit τ k l nextIndex P-(q : ℤ)):=by
  have he:=angular_pair_exact_charge_with_join_slack τ k l G P (by omega : 0<2*q)
  have hs:=SourceGeometry.originalSlot_card_add_ghosts τ k l G
  have hr:=root8_copies_add_ghost_eq τ k
  omega

 theorem sameRaw_angularJoinSlack_le_half_excess {q d m : ℕ}
    (τ : Fin (2*q)→ FramedShape) (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (Y : SameRawNumericLabels τ k l nextIndex P d m) (hq : 0< q) :
    2*angularJoinSlack τ k l G P≤ generatedClassDeficit τ k l nextIndex P-(q : ℤ):=by
  have he:=original_slot_root_join_joint_charge τ k l G P hq
  have hn:=original_slot_surplus_nonneg τ k l G P Y
  have hr : 0≤((actualRoot8Copies k).card : ℤ):=Int.natCast_nonneg _
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace

end
