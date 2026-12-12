import graph.root.fixed_finite_label_schedule_transport
import graph.vertical.fresh.row_lift
import graph.vertical.root.pair.generated.continuation_ledger
import graph.vertical.root.pair.source.geometry
import graph.vertical.root.pair.geometry.singleton_circle_count
import graph.vertical.root.pair.geometry.join_slack
import graph.offdiag.schur.multi_walk_clean_chart

/-!
# Reduced continuation charge

This module collects the following parts, each in its own section:

- `norm_split`: Exact common norm factor and retained source-column response
- `balanced_continuation`: The true row/circle continuation ledger needs only actual balance of the source. Introduced stems retain that balance without being declared proper horizontal concatenations.
- `reduced_continuation_charge`: Joint genuine root-pair continuation resources at the original copy budget, including actual introduced stems. After true singleton-row and one-edge-loop removal, row/circle continuations, eight-slot 
-/

/-! ## `norm_split` -/

section

/-! # Exact common norm factor and retained source-column response

The actual root-pair sample vector is split into its common sample-norm
multiplier and an exact source-column polynomial vector. The fresh sample
vector is the original fresh-row lift, with no free source-weight oracle.
-/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairWick
open PairLinearization VerticalRepeatedRowSplit CompressedLiftGram WrapProductBridge

noncomputable def rootPairFreshSampleWeight {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  ∑ S : Fin (τ.squares+1) ↪ Fin m,
    (∑ c : Fin (τ.interior+2) ↪ Fin d, rootPairFreshScalar τ v S c) • Pi.single (S 0) 1

noncomputable def rootPairSourceExclusionWeight {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  ∑ S : Fin (τ.squares+1) ↪ Fin m,
    (∑ c : Fin (τ.interior+2) ↪ Fin d,
      rootPairSourceExclusion (v (S 0)) c * rootPairFreshScalar τ v S c) • Pi.single (S 0) 1

private theorem weighted_single_sum {I J : Type*} [Fintype I] [DecidableEq J]
    (a : I → J) (r : J → ℝ) (w : I → ℝ) :
    (∑ i : I, (r (a i)*w i) • Pi.single (a i) 1) =
      (fun j => r j * (∑ i : I, w i • Pi.single (a i) 1) j) := by
  classical
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : a i=j
  · simp only [h,Pi.single_eq_same,mul_one]
  · simp [h]

 theorem rootPairSampleWeight_eq_norm_add_source {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    rootPairSampleWeight τ v =
      (fun a => rootPairUnrestrictedFactor (v a)*rootPairFreshSampleWeight τ v a)+
        rootPairSourceExclusionWeight τ v := by
  rw [rootPairSampleWeight_eq_complement_response]
  simp only [rootPairComplementFactor_eq_unrestricted_add_source,add_mul,
    Finset.sum_add_distrib,←Finset.mul_sum,add_smul,Finset.sum_add_distrib]
  rw [weighted_single_sum (fun S : Fin (τ.squares+1) ↪ Fin m => S 0)
    (fun a => rootPairUnrestrictedFactor (v a))
    (fun S => ∑ c : Fin (τ.interior+2) ↪ Fin d, rootPairFreshScalar τ v S c)]
  rfl

 theorem rootPairFreshSampleWeight_lift {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    offdiagLift v (rootPairFreshSampleWeight τ v)=freshRowLift τ v := by
  have hs (a : Fin m) : offdiagLift v (Pi.single a 1)=offdiagFeature v a := by
    rw [offdiagLift_eq_sum]
    simp [Pi.single_apply]
  unfold rootPairFreshSampleWeight
  rw [map_sum]
  simp only [map_smul,hs]
  ext i j
  by_cases hij : i=j
  · simp [freshRowLift,Matrix.sum_apply,Matrix.smul_apply,offdiagFeature,
      offdiagProjection_apply,SeedAlgebra.seedOffDiag,hij]
  · simp only [freshRowLift,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,
      ite_eq_right hij,vecMulVec_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro c _
    have hl : τ.toShape.left=(0 : Fin (τ.interior+2)) := rfl
    have hr : τ.toShape.right=(1 : Fin (τ.interior+2)) := by
      apply Fin.ext
      change 1=1%(τ.interior+2)
      rw [Nat.mod_eq_of_lt (by omega : 1 < τ.interior+2)]
    unfold rootPairFreshScalar interaction
    rw [hl,hr]
    ac_rfl

end EllipsoidFitting.Graph.VerticalRootPairWick

end

/-! ## `balanced_continuation` -/

section

/-! The true row/circle continuation ledger needs only actual balance of
the source. Introduced stems retain that balance without being declared
proper horizontal concatenations. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type} [Fintype B]

 omit [Fintype B] in
 theorem stemFamily_balanced (σ : B → FramedShape) (r : B → ℕ)
    (hσ : ∀ b,ProperHorizontalShape (σ b)) (b : B) : (stemFamily σ r b).Balanced:=
  FramedShape.stem_balanced (r b) (FramedShape.wrap_balanced (properHorizontalShape_balanced (hσ b)))

 theorem physicalCircle_card_of_balanced (τ : B → FramedShape) (l : B → ℕ)
    (hbal : ∀ b,(τ b).Balanced) :
    Fintype.card (PhysicalCircle τ l)=2*generatedClassEdgeCount τ l+Fintype.card B:=by
  have hlocal (b : B) : (τ b).interior+4=2*(τ b).squares+3:=by
    have h:=hbal b
    unfold FramedShape.Balanced at h
    omega
  simp only [PhysicalCircle,SourceCircles,OuterCircles,GramCircles,Fintype.card_sum,
    Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,hlocal,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum,←Finset.sum_mul,
    generatedClassEdgeCount_eq]
  omega

 theorem generatedClassDeficit_continuation_identity_of_balanced
    (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
    (P : RawPairing τ k l) (hbal : ∀ b,(τ b).Balanced) :
    2*generatedClassDeficit τ k l next P=(Fintype.card B : ℤ)+2+
      2*(generatedRowContinuationCost τ k l P : ℤ)+(generatedCircleContinuationCost τ k l next P : ℤ)-
        2*((generatedSingletonRows τ k l P).card : ℤ)-
          ((generatedSingletonCircles τ k l next P).card : ℤ):=by
  have hr:=quotientContinuationCost_identity (generatedRowSetoid τ k l P)
  have hc:=quotientContinuationCost_identity (generatedCircleSetoid τ k l next P)
  rw [physicalRow_card τ l] at hr
  rw [physicalCircle_card_of_balanced τ l hbal,generatedClassEdgeCount_eq] at hc
  have hri:=congrArg (fun n : ℕ => (n : ℤ)) hr
  have hci:=congrArg (fun n : ℕ => (n : ℤ)) hc
  unfold generatedClassDeficit
  rw [generatedClassEdgeCount_eq]
  dsimp only [generatedRowContinuationCost,generatedCircleContinuationCost,
    generatedSingletonRows,generatedSingletonCircles,generatedRowCount,generatedCircleCount] at *
  push_cast at hri hci ⊢
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `reduced_continuation_charge` -/

section

/-! Joint genuine root-pair continuation resources at the original copy
budget, including actual introduced stems. After true singleton-row and
one-edge-loop removal, row/circle continuations, eight-slot roots and
angular join cycles share the same real excess. The remaining baseline
is exactly 2q-2 original-copy units, with no free-length term. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingEdges MatchingFiber

 theorem reduced_joint_continuation_root_join_charge {q d m : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 3) (l : Fin (2*q) → ℕ)
    (G : ∀ b,SourceGeometry (τ b)) (hbal : ∀ b,(τ b).Balanced)
    (X : ProtectedFreeEar.Word τ k nextIndex d m l) (hq : 0< q)
    (hrows : ∀ a : PhysicalRow τ l,∃ b : PhysicalRow τ l,b≠a ∧(generatedRowSetoid τ k l X.1).r b a)
    (hloop : ∀ b (e : Fin (l b)),¬ProtectedFreeEar.loopAt τ k nextIndex X b e) :
    2*(generatedRowContinuationCost τ k l X.1 : ℤ)+
      (generatedCircleContinuationCost τ k l nextIndex X.1 : ℤ)+
        10*((actualRoot8Copies k).card : ℤ)+40*angularJoinSlack τ k l G X.1≤
          22*(generatedClassDeficit τ k l nextIndex X.1-(q : ℤ))+2*(q : ℤ)-2:=by
  let Y:=X.2
  let W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l Y.sourceRows Y.sourceCircles (walkOutput l Y.walkRows)
        Y.outerLeft Y.outerRight (fun b => pathLabels (Y.walkRows b) (Y.gramCircles b))):=⟨X.1,Y.preserving⟩
  have hPT:=matching_no_common_original_mate τ k l Y.sourceRows Y.sourceCircles Y.walkRows
    Y.gramCircles Y.outerLeft Y.outerRight W G Y.outer_distinct Y.gram_distinct
  have hL:=largePairSlots_card_le_five_pair_excess
    (rawSlotMatching τ k l X.1) (matching τ k l G) hPT
  have hJ:=original_slot_root_join_joint_charge τ k l G X.1 hq
  have hC:=singletonCircles_card_le_largePairSlots_add_sourceGhost τ k l nextIndex G X hloop
  have hG:=root8_copies_add_ghost_eq τ k
  have hI:=generatedClassDeficit_continuation_identity_of_balanced τ k l nextIndex X.1 hbal
  have hR : generatedSingletonRows τ k l X.1=∅:=
    quotientSingletonClasses_eq_empty_of_no_singletons (generatedRowSetoid τ k l X.1) hrows
  rw [hR,Finset.card_empty] at hI
  simp only [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at hI
  unfold matchingPairExcess at hL
  omega

 theorem reduced_stem_joint_continuation_root_join_charge {q d m : ℕ}
    (σ : Fin (2*q) → FramedShape) (r l : Fin (2*q) → ℕ) (k : Fin (2*q) → Fin 3)
    (hσ : ∀ b,ProperHorizontalShape (σ b))
    (X : ProtectedFreeEar.Word (stemFamily σ r) k nextIndex d m l) (hq : 0< q)
    (hrows : ∀ a : PhysicalRow (stemFamily σ r) l,∃ b : PhysicalRow (stemFamily σ r) l,
      b≠a ∧(generatedRowSetoid (stemFamily σ r) k l X.1).r b a)
    (hloop : ∀ b (e : Fin (l b)),¬ProtectedFreeEar.loopAt (stemFamily σ r) k nextIndex X b e) :
    2*(generatedRowContinuationCost (stemFamily σ r) k l X.1 : ℤ)+
      (generatedCircleContinuationCost (stemFamily σ r) k l nextIndex X.1 : ℤ)+
        10*((actualRoot8Copies k).card : ℤ)+
          40*angularJoinSlack (stemFamily σ r) k l (stemFamilySourceGeometry σ r hσ) X.1≤
            22*(generatedClassDeficit (stemFamily σ r) k l nextIndex X.1-(q : ℤ))+2*(q : ℤ)-2:=
  reduced_joint_continuation_root_join_charge (stemFamily σ r) k l (stemFamilySourceGeometry σ r hσ)
    (stemFamily_balanced σ r hσ) X hq hrows hloop

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace

end
