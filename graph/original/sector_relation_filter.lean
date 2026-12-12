import graph.original.local_pair_centering
import graph.original.interval_sector_regrouping

/-!
# Sector relation filter

This module collects the following parts, each in its own section:

- `actual_sector_filter`: The literal actual local-label filter is the original partition filter
- `sector_relation_filter`: Actual local collision support is a pure original-occurrence relation
-/

/-! ## `actual_sector_filter` -/

section

/-! # The literal actual local-label filter is the original partition filter -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape HorizontalChainGeometry HorizontalChainMoments
  OriginalEstimatesProof

theorem PairLabeling.originalHeadSector_iff {n d m : ℕ} {σ : FramedShape}
    {τ : Fin (n+1) → FramedShape}
    (L : PairLabeling σ (chain (List.ofFn τ)) d m) (centered : Bool) :
    originalHeadSector σ τ centered L.originalFactorLabels ↔
      if centered then L.BacktracksHead else ¬L.Fresh ∧ ¬L.BacktracksHead := by
  let R := (sourceTailLabelingEquiv σ τ) L
  have hU : L.originalFactorLabels=(sourceTailOriginalLabelEquiv σ τ) R.val := rfl
  rw [hU]
  simp only [originalHeadSector,Equiv.symm_apply_apply,dite_eq_left R.property]
  have hR : (sourceTailLabelingEquiv σ τ).symm ⟨R.val,R.property⟩=L :=
    (sourceTailLabelingEquiv σ τ).symm_apply_apply L
  rw [hR]

end EllipsoidFitting.Graph.HorizontalJoin

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.HorizontalInterval

open BipartiteShape FramedShape EllipsoidFitting.Graph.HorizontalJoin HorizontalChainMoments HorizontalChainLabelsExact

variable {K d m : ℕ} (ts : Fin K → Quantitative.DerivationTree)
  (l : TraceOccurrenceLabeling (fun i => (Cactus.encode (ts i)).toShape) d m)
  (start n : ℕ) (hend : start+n+1 < K)

/-- Restriction to the literal original source and every original tail factor. -/
noncomputable def originalIntervalFactorLabels :
    OriginalFactorLabels (Fin.cons (Cactus.encode (ts (sourceBlock start n hend))).toShape
      (fun i => (tailShapes ts start n hend i).toShape)) d m :=
  Fin.cases (l.originalFactorLabels (sourceBlock start n hend))
    (fun i => l.originalFactorLabels (tailBlock start n hend i))

theorem IntervalLabeling.originalFactorLabels_eq_interval
    (L : IntervalLabeling ts l start n hend) :
    L.labels.originalFactorLabels=originalIntervalFactorLabels ts l start n hend := by
  funext i
  refine Fin.cases ?_ (fun t => ?_) i
  · apply Prod.ext
    · exact Function.Embedding.ext L.sourceSquare
    · exact Function.Embedding.ext L.sourceCircle
  · apply Prod.ext
    · exact Function.Embedding.ext (L.tailSquare t)
    · exact Function.Embedding.ext (L.tailCircle t)

theorem originalIntervalFactorLabels_compatible_iff :
    SourceTailCompatible (tailShapes ts start n hend)
      ((sourceTailOriginalLabelEquiv (Cactus.encode (ts (sourceBlock start n hend)))
        (tailShapes ts start n hend)).symm (originalIntervalFactorLabels ts l start n hend)) ↔
      OriginalTailKernel ts start n hend l.pattern := by
  change (HasChainKernel (tailShapes ts start n hend) (originalTailLabels ts l start n hend) ∧
    l.circle ⟨sourceBlock start n hend,(Cactus.encode (ts (sourceBlock start n hend))).toShape.right⟩=
      l.circle ⟨firstBlock start n hend,(Cactus.encode (ts (firstBlock start n hend))).toShape.left⟩) ↔ _
  rw [originalTailLabels_kernel_iff]
  constructor
  · exact And.left
  · intro hk
    refine ⟨hk,?_⟩
    have hn : nextIndex (sourceBlock start n hend)=firstBlock start n hend := by
      apply Fin.ext
      change (start+1)%K=start+1
      exact Nat.mod_eq_of_lt (by omega)
    exact (l.trace_boundary (sourceBlock start n hend)).trans
      (congrArg (fun i : Fin K => l.circle ⟨i,(Cactus.encode (ts i)).toShape.left⟩) hn)

/-- This closes the actual local finite-label support to the original
partition support, including construction of its injective chain witness. -/
theorem originalHeadSector_interval_iff (centered : Bool) :
    originalHeadSector (Cactus.encode (ts (sourceBlock start n hend)))
      (tailShapes ts start n hend) centered (originalIntervalFactorLabels ts l start n hend) ↔
      (OriginalCollisionInterval.mk start n hend centered).Sector ts l.pattern := by
  classical
  by_cases hk : OriginalTailKernel ts start n hend l.pattern
  · let L := IntervalLabeling.of_originalTailKernel ts l start n hend hk
    rw [← L.originalFactorLabels_eq_interval ts l start n hend,
      L.labels.originalHeadSector_iff]
    cases hc : centered
    · simp only [Bool.false_eq_true,ite_false,OriginalCollisionInterval.Sector,hk,
        true_and]
      exact and_congr L.nonfresh_iff (not_congr L.backtracksHead_iff)
    · simp only [ite_true,OriginalCollisionInterval.Sector,hk,true_and]
      exact L.backtracksHead_iff
  · have hn : ¬SourceTailCompatible (tailShapes ts start n hend)
        ((sourceTailOriginalLabelEquiv (Cactus.encode (ts (sourceBlock start n hend)))
          (tailShapes ts start n hend)).symm (originalIntervalFactorLabels ts l start n hend)) :=
      fun h => hk ((originalIntervalFactorLabels_compatible_iff ts l start n hend).mp h)
    simp only [originalHeadSector,dite_eq_right hn,OriginalCollisionInterval.Sector,hk,false_and]

end EllipsoidFitting.Graph.OriginalEstimatesProof.HorizontalInterval

end

/-! ## `sector_relation_filter` -/

section

/-!
# Actual local collision support is a pure original-occurrence relation

This description also works after a reversed encoded copy is placed inside
an otherwise forward trace. Its only data are the literal original vertex
maps; the random labels and their ambient dimensions do not occur in the
partition predicate.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape HorizontalChainGeometry HorizontalChainMoments
  HorizontalChainLabelsExact OriginalEstimatesProof

abbrev headOriginalShapes {n : ℕ} (σ : FramedShape) (τ : Fin (n+1) → FramedShape) :
    Fin (n+2) → BipartiteShape := Fin.cons σ.toShape (fun i => (τ i).toShape)

def headRelationKernel {n : ℕ} (σ : FramedShape) (τ : Fin (n+1) → FramedShape)
    (sq : SquareOccurrence (headOriginalShapes σ τ) → SquareOccurrence (headOriginalShapes σ τ) → Prop)
    (ci : CircleOccurrence (headOriginalShapes σ τ) → CircleOccurrence (headOriginalShapes σ τ) → Prop) : Prop :=
  ((∀ a b : SquareOccurrence (fun i => (τ i).toShape),
      sq ⟨a.1.succ,a.2⟩ ⟨b.1.succ,b.2⟩ ↔ squarePlacement n τ a=squarePlacement n τ b) ∧
    (∀ a b : CircleOccurrence (fun i => (τ i).toShape),
      ci ⟨a.1.succ,a.2⟩ ⟨b.1.succ,b.2⟩ ↔ circlePlacement n τ a=circlePlacement n τ b)) ∧
    ci ⟨0,σ.toShape.right⟩ ⟨1,(τ 0).toShape.left⟩

def headRelationBacktracks {n : ℕ} (σ : FramedShape) (τ : Fin (n+1) → FramedShape)
    (sq : SquareOccurrence (headOriginalShapes σ τ) → SquareOccurrence (headOriginalShapes σ τ) → Prop)
    (ci : CircleOccurrence (headOriginalShapes σ τ) → CircleOccurrence (headOriginalShapes σ τ) → Prop) : Prop :=
  ∃ e : Iso σ.toShape.transpose (τ 0).toShape,
    (∀ a,sq ⟨0,a⟩ ⟨1,e.square a⟩) ∧ (∀ b,ci ⟨0,b⟩ ⟨1,e.circle b⟩)

def headRelationNonfresh {n : ℕ} (σ : FramedShape) (τ : Fin (n+1) → FramedShape)
    (sq : SquareOccurrence (headOriginalShapes σ τ) → SquareOccurrence (headOriginalShapes σ τ) → Prop)
    (ci : CircleOccurrence (headOriginalShapes σ τ) → CircleOccurrence (headOriginalShapes σ τ) → Prop) : Prop :=
  (∃ i : Fin (n+1),∃ a : Fin σ.toShape.squares,∃ b : Fin (τ i).toShape.squares,
    sq ⟨0,a⟩ ⟨i.succ,b⟩) ∨
  (∃ i : Fin (n+1),∃ a : Fin σ.toShape.circles,∃ b : Fin (τ i).toShape.circles,
    ci ⟨0,a⟩ ⟨i.succ,b⟩ ∧ (a ≠ σ.toShape.right ∨ i ≠ 0 ∨ b ≠ (τ i).toShape.left))

def headRelationSector {n : ℕ} (σ : FramedShape) (τ : Fin (n+1) → FramedShape)
    (centered : Bool)
    (sq : SquareOccurrence (headOriginalShapes σ τ) → SquareOccurrence (headOriginalShapes σ τ) → Prop)
    (ci : CircleOccurrence (headOriginalShapes σ τ) → CircleOccurrence (headOriginalShapes σ τ) → Prop) : Prop :=
  headRelationKernel σ τ sq ci ∧ if centered then headRelationBacktracks σ τ sq ci else
    headRelationNonfresh σ τ sq ci ∧ ¬headRelationBacktracks σ τ sq ci

noncomputable def originalSquareRelation {k d m : ℕ} {τ : Fin k → BipartiteShape}
    (U : OriginalFactorLabels τ d m) (a b : SquareOccurrence τ) : Prop :=
  (U a.1).1 a.2=(U b.1).1 b.2

noncomputable def originalCircleRelation {k d m : ℕ} {τ : Fin k → BipartiteShape}
    (U : OriginalFactorLabels τ d m) (a b : CircleOccurrence τ) : Prop :=
  (U a.1).2 a.2=(U b.1).2 b.2

/-- The native labeling kernel is exactly the literal relation kernel. -/
theorem headRelationKernel_iff_compatible {n d m : ℕ} (σ : FramedShape)
    (τ : Fin (n+1) → FramedShape) (U : OriginalFactorLabels (headOriginalShapes σ τ) d m) :
    headRelationKernel σ τ (originalSquareRelation U) (originalCircleRelation U) ↔
      SourceTailCompatible τ ((sourceTailOriginalLabelEquiv σ τ).symm U) := Iff.rfl

theorem PairLabeling.headRelationBacktracks_iff {n d m : ℕ} {σ : FramedShape}
    {τ : Fin (n+1) → FramedShape} (L : PairLabeling σ (chain (List.ofFn τ)) d m) :
    headRelationBacktracks σ τ (originalSquareRelation L.originalFactorLabels)
      (originalCircleRelation L.originalFactorLabels) ↔ L.BacktracksHead := Iff.rfl

theorem PairLabeling.headRelationNonfresh_iff {n d m : ℕ} {σ : FramedShape}
    {τ : Fin (n+1) → FramedShape} (L : PairLabeling σ (chain (List.ofFn τ)) d m) :
    headRelationNonfresh σ τ (originalSquareRelation L.originalFactorLabels)
      (originalCircleRelation L.originalFactorLabels) ↔ ¬L.Fresh :=
  L.not_fresh_iff_chainNonfresh.symm

/-- The actual zero/one sector filter depends only on equalities of the
individual original labels. This includes its complete injective tail. -/
theorem originalHeadSector_iff_relationSector {n d m : ℕ} (σ : FramedShape)
    (τ : Fin (n+1) → FramedShape) (centered : Bool)
    (U : OriginalFactorLabels (headOriginalShapes σ τ) d m) :
    originalHeadSector σ τ centered U ↔
      headRelationSector σ τ centered (originalSquareRelation U) (originalCircleRelation U) := by
  classical
  let R := (sourceTailOriginalLabelEquiv σ τ).symm U
  by_cases h : SourceTailCompatible τ R
  · dsimp only [R] at h
    let L := (sourceTailLabelingEquiv σ τ).symm ⟨R,h⟩
    have hU : L.originalFactorLabels=U := by
      change sourceTailOriginalLabels σ τ
        (((sourceTailLabelingEquiv σ τ) ((sourceTailLabelingEquiv σ τ).symm ⟨R,h⟩)).val)=U
      rw [Equiv.apply_symm_apply]
      exact (sourceTailOriginalLabelEquiv σ τ).apply_symm_apply U
    have hk : headRelationKernel σ τ (originalSquareRelation U) (originalCircleRelation U) :=
      (headRelationKernel_iff_compatible σ τ U).mpr h
    have hb : headRelationBacktracks σ τ (originalSquareRelation U) (originalCircleRelation U) ↔
        L.BacktracksHead := by
      rw [← hU]
      exact L.headRelationBacktracks_iff
    have hn : headRelationNonfresh σ τ (originalSquareRelation U) (originalCircleRelation U) ↔
        ¬L.Fresh := by
      rw [← hU]
      exact L.headRelationNonfresh_iff
    simp only [originalHeadSector,dite_eq_left h,headRelationSector,hk,true_and,hb,hn]
    rfl
  · dsimp only [R] at h
    have hk : ¬headRelationKernel σ τ (originalSquareRelation U) (originalCircleRelation U) :=
      fun hk => h ((headRelationKernel_iff_compatible σ τ U).mp hk)
    simp only [originalHeadSector,dite_eq_right h,headRelationSector,hk,false_and]

/-- Pull any original native factors from their actual global occurrences.
The embeddings may include the concrete encoded boundary reversal. -/
noncomputable def pullOriginalFactorLabels {k K d m : ℕ}
    {σ : Fin k → BipartiteShape} {τ : Fin K → BipartiteShape}
    (block : Fin k → Fin K)
    (sq : ∀ i,Fin (σ i).squares ↪ Fin (τ (block i)).squares)
    (ci : ∀ i,Fin (σ i).circles ↪ Fin (τ (block i)).circles)
    (l : TraceOccurrenceLabeling τ d m) : OriginalFactorLabels σ d m :=
  fun i => ((sq i).trans (l.originalFactorLabels (block i)).1,
    (ci i).trans (l.originalFactorLabels (block i)).2)

/-- A directly usable original-pattern filter, with all native occurrence
maps explicit. Its final pattern remains the actual original encoded word. -/
theorem originalHeadSector_pull_iff {n K d m : ℕ}
    (σ : FramedShape) (τ : Fin (n+1) → FramedShape) (centered : Bool)
    {T : Fin K → BipartiteShape} (block : Fin (n+2) → Fin K)
    (sq : ∀ i,Fin (headOriginalShapes σ τ i).squares ↪ Fin (T (block i)).squares)
    (ci : ∀ i,Fin (headOriginalShapes σ τ i).circles ↪ Fin (T (block i)).circles)
    (l : TraceOccurrenceLabeling T d m) :
    originalHeadSector σ τ centered (pullOriginalFactorLabels block sq ci l) ↔
      headRelationSector σ τ centered
        (fun a b => l.pattern.square.r ⟨block a.1,sq a.1 a.2⟩ ⟨block b.1,sq b.1 b.2⟩)
        (fun a b => l.pattern.circle.r ⟨block a.1,ci a.1 a.2⟩ ⟨block b.1,ci b.1 b.2⟩) :=
  originalHeadSector_iff_relationSector σ τ centered _

end EllipsoidFitting.Graph.HorizontalJoin

end
