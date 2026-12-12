import graph.vertical.root.pair.masked.alternating_count
import graph.vertical.root.pair.trace.circle

/-! # Actual queue resources omit the already recorded anchored classes

The genuine initial full row union removes its entire anchored continuation
cost from the row queue. Circle queues spend only their actual generated
physical-circle continuation cost. Thus the joint seed/address exponent
retains the sharp weighted row/circle ledger and pays degree padding only
through the computed noncubic exception count.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical.WholeComponent
open MatchingFiber QuotientAnchorLedger
variable {X R : Type} [Fintype X] [Fintype R]
noncomputable local instance remainingCostQuotientFintype (s : Setoid R) : Fintype (Quotient s):=Fintype.ofFinite _

 theorem missingClasses_anchoredRows_subset (s : Setoid R) (f : X→ R) (B : Finset R) :
    missingClasses s f (Finset.univ.filter (fun x=>f x∈anchoredSupport s B))⊆
      Finset.univ\anchorClasses s B:=by
  intro C hC
  obtain ⟨z,hz,hzC⟩:=(Finset.mem_filter.mp hC).2
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  intro hB
  apply hz
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzC.symm ▸ hB⟩

 theorem rowPotential_le_unanchored (D : Data X R) (P : Wick.Pairing (id : X→ X)) (B : Finset R)
    (hH : D.badRows=anchoredSupport (imageSetoid P D.row) B) :
    rowPotential D P id (anchors D)≤ unanchoredContinuationCost (imageSetoid P D.row) B:=by
  let S:=imageSetoid P D.row
  let w : Quotient S→ℕ:=fun C=>(quotientPhysicalSupport S C).card-2
  have hK : anchors D=Finset.univ.filter (fun x=>D.row x∈anchoredSupport S B):=
    congrArg (fun H : Finset R=>Finset.univ.filter (fun x=>D.row x∈H)) hH
  change missingCost S D.row w (anchors D)≤ unanchoredContinuationCost S B
  calc
    _=missingCost S D.row w (Finset.univ.filter (fun x=>D.row x∈anchoredSupport S B)):=
      congrArg (missingCost S D.row w) hK
    _≤_:=Finset.sum_le_sum_of_subset (missingClasses_anchoredRows_subset S D.row B)

 theorem wholeRun_row_targets_le_unanchored (D : Data X R) (hD : Covered D)
    (P : Wick.Pairing (id : X→ X)) (B : Finset R)
    (hH : D.badRows=anchoredSupport (imageSetoid P D.row) B) :
    (rowTargets (wholeRun D hD P)).length≤ unanchoredContinuationCost (imageSetoid P D.row) B:=by
  have hstat:=encode_address_statistics D hD (Fintype.card X) P (anchoredState D P).1
    (anchoredState_contains D P) (anchoredState_domain D P) (anchoredState_closed D P)
  have hmeas:=encode_row_measure_le D hD (Fintype.card X) P (anchoredState D P).1
    (anchoredState_contains D P) (anchoredState_domain D P) (anchoredState_closed D P) id
  have hrow : (rowTargets (wholeRun D hD P)).length≤ rowPotential D P id (anchoredState D P).1:=by
    calc
      _=((rowControls (wholeRun D hD P)).map Prod.fst).sum:=hstat.1
      _≤_:=hmeas
  have hmono : rowPotential D P id (anchoredState D P).1≤ rowPotential D P id (anchors D):=
    missingCost_antitone (imageSetoid P D.row) D.row
      (fun C=>(quotientPhysicalSupport (imageSetoid P D.row) C).card-2) (anchoredState_contains D P)
  exact hrow.trans (hmono.trans (rowPotential_le_unanchored D P B hH))

 theorem profileLengths_sum_eq_targets (D : Data X R) (hD : Covered D) (P : Wick.Pairing (id : X→ X)) :
    (profileLengths D hD P).sum=(rowTargets (wholeRun D hD P)).length+(circleTargets (wholeRun D hD P)).length:=by
  have h:=encode_address_statistics D hD (Fintype.card X) P (anchoredState D P).1
    (anchoredState_contains D P) (anchoredState_domain D P) (anchoredState_closed D P)
  calc
    _=((rowControls (wholeRun D hD P)).map Prod.fst).sum+(circleLengths (wholeRun D hD P)).sum:=List.sum_append
    _=_:=congrArg₂ (fun a b : ℕ=>a+b) h.1.symm h.2.symm

end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical.WholeComponent

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedAlternating.Profile
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber MatchingEdges RootPairAngular QuotientAnchorLedger
open AlternatingSlots AlternatingSlots.Canonical AlternatingSlots.Canonical.WholeComponent
variable {N : ℕ}
noncomputable local instance resourceEdgeFintype {X : Type} [Finite X]
    (T : Wick.Pairing (id : X→ X)) : Fintype (Edge T):=Fintype.ofFinite _

noncomputable def rowTargetsCount (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (hN : 0< N) (P : Pattern τ k l G s M κ) : ℕ:=
  (rowTargets (wholeRun (datum τ k l G s M κ (code τ k l G s M κ P))
    (covered τ k l G s M κ (code τ k l G s M κ P) hN) (rawSlotMatching τ k l P.raw))).length
noncomputable def circleTargetsCount (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (hN : 0< N) (P : Pattern τ k l G s M κ) : ℕ:=
  (circleTargets (wholeRun (datum τ k l G s M κ (code τ k l G s M κ P))
    (covered τ k l G s M κ (code τ k l G s M κ P) hN) (rawSlotMatching τ k l P.raw))).length
noncomputable def profileAddressCount (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (hN : 0< N) (P : Pattern τ k l G s M κ) : ℕ:=
  (profileLengths (datum τ k l G s M κ (code τ k l G s M κ P))
    (covered τ k l G s M κ (code τ k l G s M κ P) hN) (rawSlotMatching τ k l P.raw)).sum

 theorem rowTargetsCount_le_unanchored (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (hN : 0< N) (P : Pattern τ k l G s M κ) :
    rowTargetsCount τ k l G s M κ hN P≤
      unanchoredContinuationCost (imageSetoid (rawSlotMatching τ k l P.raw) (AnchoredSeed.slotRow τ k l))
        (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P.raw)):=by
  apply wholeRun_row_targets_le_unanchored
  exact MaskedSeed.kappaCode_selectedRows τ k l G P.raw P.noCommon P.rows s M κ
    P.maskCard P.added P.continuation

 theorem circleTargetsCount_le_generated (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (hN : 0< N) (P : Pattern τ k l G s M κ) :
    circleTargetsCount τ k l G s M κ hN P≤ generatedCircleContinuationCost τ k l nextIndex P.raw:=by
  let D:=datum τ k l G s M κ (code τ k l G s M κ P)
  let hD:=covered τ k l G s M κ (code τ k l G s M κ P) hN
  have h:=encode_circle_addresses_le_continuation D hD (Fintype.card (GlobalSlots (productDegree τ k l)))
    (rawSlotMatching τ k l P.raw) (anchoredState D (rawSlotMatching τ k l P.raw)).1
    (anchoredState_contains D _) (anchoredState_domain D _) (anchoredState_closed D _)
  exact h.trans (circle_edge_continuation_le_generated τ k l G P.raw)

 theorem profileAddressCount_le_unanchored_add_circle (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (hN : 0< N) (P : Pattern τ k l G s M κ) :
    profileAddressCount τ k l G s M κ hN P≤
      unanchoredContinuationCost (imageSetoid (rawSlotMatching τ k l P.raw) (AnchoredSeed.slotRow τ k l))
        (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P.raw))+
      generatedCircleContinuationCost τ k l nextIndex P.raw:=by
  have hi:=profileLengths_sum_eq_targets (datum τ k l G s M κ (code τ k l G s M κ P))
    (covered τ k l G s M κ (code τ k l G s M κ P) hN) (rawSlotMatching τ k l P.raw)
  exact hi.le.trans (Nat.add_le_add (rowTargetsCount_le_unanchored τ k l G s M κ hN P)
    (circleTargetsCount_le_generated τ k l G s M κ hN P))

 theorem joint_anchored_profile_resource (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (hN : 0< N) (P : Pattern τ k l G s M κ) :
    κ+M+profileAddressCount τ k l G s M κ hN P≤
      2*generatedRowContinuationCost τ k l P.raw+generatedCircleContinuationCost τ k l nextIndex P.raw+
      3*AnchoredSubset.noncubicCount
        (MaskedSeed.angleRow τ k l G (MaskedSeed.actualMask τ k l G P.raw)
          (MaskedSeed.actual_mask_angular_closed τ k l G P.raw))
        (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P.raw)):=by
  let S:=imageSetoid (rawSlotMatching τ k l P.raw) (AnchoredSeed.slotRow τ k l)
  let C:=MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P.raw)
  let e:=AnchoredSubset.noncubicCount
    (MaskedSeed.angleRow τ k l G (MaskedSeed.actualMask τ k l G P.raw)
      (MaskedSeed.actual_mask_angular_closed τ k l G P.raw)) C
  have ha:=profileAddressCount_le_unanchored_add_circle τ k l G s M κ hN P
  have hs : anchoredContinuationCost S C+unanchoredContinuationCost S C=quotientContinuationCost S:=
    continuationCost_split S C
  have heq : quotientContinuationCost S=generatedRowContinuationCost τ k l P.raw:=
    congrArg quotientContinuationCost (rawSlotMatching_row_imageSetoid τ k l P.raw)
  have hk : anchoredContinuationCost S C=κ:=P.continuation
  have hsplit : κ+unanchoredContinuationCost
      (imageSetoid (rawSlotMatching τ k l P.raw) (AnchoredSeed.slotRow τ k l))
      (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P.raw))=
      generatedRowContinuationCost τ k l P.raw:=by
    calc
      _=anchoredContinuationCost S C+unanchoredContinuationCost S C:=
        congrArg (fun n : ℕ=>n+unanchoredContinuationCost S C) hk.symm
      _=quotientContinuationCost S:=hs
      _=generatedRowContinuationCost τ k l P.raw:=heq
  have hm : M≤κ+3*e:=by
    have hb : addedRows S C≤ anchoredContinuationCost S C+3*e:=
      MaskedSeed.actual_addedRows_le_anchored_cost τ k l G P.raw P.noCommon P.rows
    calc
      M=addedRows S C:=P.added.symm
      _≤ anchoredContinuationCost S C+3*e:=hb
      _=κ+3*e:=congrArg (fun n : ℕ=>n+3*e) hk
  change κ+M+profileAddressCount τ k l G s M κ hN P≤
    2*generatedRowContinuationCost τ k l P.raw+generatedCircleContinuationCost τ k l nextIndex P.raw+3*e
  omega

 theorem fiber_joint_anchored_profile_resource (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (C : MaskedSeed.KappaSeed τ k l G s M κ)
    (hN : 0< N) (r c a : ℕ) (P : Fiber τ k l G s M κ C hN r c a) :
    κ+M+a≤2*generatedRowContinuationCost τ k l P.val.raw+
      generatedCircleContinuationCost τ k l nextIndex P.val.raw+
      3*AnchoredSubset.noncubicCount
        (MaskedSeed.angleRow τ k l G (MaskedSeed.actualMask τ k l G P.val.raw)
          (MaskedSeed.actual_mask_angular_closed τ k l G P.val.raw))
        (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P.val.raw)):=by
  have hC:=congrArg
    (fun J : MaskedSeed.KappaSeed τ k l G s M κ=>
      (profileLengths (datum τ k l G s M κ J) (covered τ k l G s M κ J hN)
        (rawSlotMatching τ k l P.val.raw)).sum) P.property.1
  have ha : profileAddressCount τ k l G s M κ hN P.val=a:=hC.trans P.property.2.2.2.2
  exact (congrArg (fun n : ℕ=>κ+M+n) ha.symm).le.trans
    (joint_anchored_profile_resource τ k l G s M κ hN P.val)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedAlternating.Profile
