import graph.original.oriented_sector_assembly

/-!
# Mixed collision

This module collects the following parts, each in its own section:

- `mixed_collision_wick`: Actual mixed collision-copy trace equals the original encoded Wick sum
- `mixed_collision_encoded_word`: The concrete original encoded word for arbitrary actual CC* sector copies
-/

/-! ## `mixed_collision_wick` -/

section

/-!
# Actual mixed collision-copy trace equals the original encoded Wick sum

This theorem begins with the defined positive-tail collision matrices in
arbitrary CC* orientations. It ends with surviving original marked-group
Wick terms on a literal encoded derivation-tree word. The per-factor graph
isomorphisms explicitly identify that word; no expansion or moment formula
is an assumption.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision

open BipartiteShape FramedShape _root_.EllipsoidFitting.Graph.HorizontalJoin

variable {c n d m : ℕ}

abbrev blockShapes (ts : Fin (c*(n+2)) → Quantitative.DerivationTree) (i : Fin c) :=
  fun j : Fin (n+2) => (Cactus.encode (ts (finProdFinEquiv (i,j)))).toShape

variable (ts : Fin (c*(n+2)) → Quantitative.DerivationTree)
  (σ : Fin c → FramedShape) (τ : Fin c → Fin (n+1) → FramedShape)
  (flip : Fin c → Bool)
  (e : ∀ i j,Iso (orientedShapes (headOriginalShapes (σ i) (τ i)) (flip i) j)
    (blockShapes ts i j))

noncomputable def nativeLabels (i : Fin c) (U : OriginalFactorLabels (blockShapes ts i) d m) :
    OriginalFactorLabels (headOriginalShapes (σ i) (τ i)) d m :=
  (orientedLabelEquiv (headOriginalShapes (σ i) (τ i)) (flip i)).symm
    ((originalLabelsAlongIso (e i)) U)

noncomputable def squareMap (i : Fin c)
    (a : SquareOccurrence (headOriginalShapes (σ i) (τ i))) :
    SquareOccurrence (CorePhysical.Shapes ts) :=
  let z := (orientedSquareEquiv (headOriginalShapes (σ i) (τ i)) (flip i)) a
  ⟨finProdFinEquiv (i,z.1),(e i z.1).square z.2⟩

noncomputable def circleMap (i : Fin c)
    (a : CircleOccurrence (headOriginalShapes (σ i) (τ i))) :
    CircleOccurrence (CorePhysical.Shapes ts) :=
  let z := (orientedCircleEquiv (headOriginalShapes (σ i) (τ i)) (flip i)) a
  ⟨finProdFinEquiv (i,z.1),(e i z.1).circle z.2⟩

theorem nativeLabels_square_value (i : Fin c)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m)
    (a : SquareOccurrence (headOriginalShapes (σ i) (τ i))) :
    originalSquareValue
      (nativeLabels ts σ τ flip e i ((uniformBlockLabelEquiv (CorePhysical.Shapes ts))
        l.originalFactorLabels i)) a=l.square (squareMap ts σ τ flip e i a) := by
  calc
    _ = originalSquareValue
        ((originalLabelsAlongIso (e i))
          ((uniformBlockLabelEquiv (CorePhysical.Shapes ts)) l.originalFactorLabels i))
        ((orientedSquareEquiv (headOriginalShapes (σ i) (τ i)) (flip i)) a) :=
      orientedLabelEquiv_inverse_square _ _ _ _
    _ = _ := rfl

theorem nativeLabels_circle_value (i : Fin c)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m)
    (a : CircleOccurrence (headOriginalShapes (σ i) (τ i))) :
    originalCircleValue
      (nativeLabels ts σ τ flip e i ((uniformBlockLabelEquiv (CorePhysical.Shapes ts))
        l.originalFactorLabels i)) a=l.circle (circleMap ts σ τ flip e i a) := by
  calc
    _ = originalCircleValue
        ((originalLabelsAlongIso (e i))
          ((uniformBlockLabelEquiv (CorePhysical.Shapes ts)) l.originalFactorLabels i))
        ((orientedCircleEquiv (headOriginalShapes (σ i) (τ i)) (flip i)) a) :=
      orientedLabelEquiv_inverse_circle _ _ _ _
    _ = _ := rfl

/-- This filter is solely a predicate of the actual original encoded
partition and the concrete native factor/vertex maps. -/
noncomputable def patternSector (centered : Fin c → Bool)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) : Prop :=
  ∀ i,headRelationSector (σ i) (τ i) (centered i)
    (fun a b => p.square.r (squareMap ts σ τ flip e i a) (squareMap ts σ τ flip e i b))
    (fun a b => p.circle.r (circleMap ts σ τ flip e i a) (circleMap ts σ τ flip e i b))

theorem nativeLabels_sector_iff (i : Fin c) (centered : Bool)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m) :
    originalHeadSector (σ i) (τ i) centered
      (nativeLabels ts σ τ flip e i ((uniformBlockLabelEquiv (CorePhysical.Shapes ts))
        l.originalFactorLabels i)) ↔
      headRelationSector (σ i) (τ i) centered
        (fun a b => l.pattern.square.r (squareMap ts σ τ flip e i a) (squareMap ts σ τ flip e i b))
        (fun a b => l.pattern.circle.r (circleMap ts σ τ flip e i a) (circleMap ts σ τ flip e i b)) := by
  rw [originalHeadSector_iff_relationSector]
  have hs : originalSquareRelation
        (nativeLabels ts σ τ flip e i ((uniformBlockLabelEquiv (CorePhysical.Shapes ts))
          l.originalFactorLabels i))=
      (fun a b => l.pattern.square.r (squareMap ts σ τ flip e i a) (squareMap ts σ τ flip e i b)) := by
    funext a b
    change (originalSquareValue _ a=originalSquareValue _ b)=
      (l.square (squareMap ts σ τ flip e i a)=l.square (squareMap ts σ τ flip e i b))
    rw [nativeLabels_square_value,nativeLabels_square_value]
  have hc : originalCircleRelation
        (nativeLabels ts σ τ flip e i ((uniformBlockLabelEquiv (CorePhysical.Shapes ts))
          l.originalFactorLabels i))=
      (fun a b => l.pattern.circle.r (circleMap ts σ τ flip e i a) (circleMap ts σ τ flip e i b)) := by
    funext a b
    change (originalCircleValue _ a=originalCircleValue _ b)=
      (l.circle (circleMap ts σ τ flip e i a)=l.circle (circleMap ts σ τ flip e i b))
    rw [nativeLabels_circle_value,nativeLabels_circle_value]
  rw [hs,hc]

/-- Exact actual mixed-copy integral. For CC* choose alternating `flip`
and `c=2*q`. All surviving marks and all original tail factors are retained. -/
theorem integral_trace_actual_mixed_sectors
    (centered : Fin c → Bool) (hμ : ∀ i a b,((τ i) 0).toShape.index a b ≤ 2)
    (hK : 0 < c*(n+2)) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun i : Fin c =>
        orientedMatrix (headCollisionSectorMatrix (σ i) (τ i) (centered i) v) (flip i))).prod.trace
      ∂gaussianSample d m)=
      ∑ p ∈ (Finset.univ : Finset (TraceOverlapPattern (CorePhysical.Shapes ts))).filter
          (patternSector ts σ τ flip e centered),
        partiallyCenteredOverlapWeight d m
          (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i)))
          (uniformBlockMarks (fun i => if centered i then {none} else ∅)) p := by
  classical
  let sector (i : Fin c) (U : OriginalFactorLabels (blockShapes ts i) d m) :=
    originalHeadSector (σ i) (τ i) (centered i) (nativeLabels ts σ τ flip e i U)
  have hsector (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m) :
      (∀ i,sector i ((uniformBlockLabelEquiv (CorePhysical.Shapes ts)) l.originalFactorLabels i)) ↔
        patternSector ts σ τ flip e centered l.pattern := by
    constructor
    · intro hl i
      exact (nativeLabels_sector_iff ts σ τ flip e i (centered i) l).mp (hl i)
    · intro hl i
      exact (nativeLabels_sector_iff ts σ τ flip e i (centered i) l).mpr (hl i)
  calc
    _ = ∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun i : Fin c =>
        ∑ U : OriginalFactorLabels (blockShapes ts i) d m,
          (if sector i U then originalPartiallyCenteredProduct U
            (orientedGroup headPairGroup (flip i)) (if centered i then {none} else ∅) v
          else 0) • originalUnitWord (blockShapes ts i) U)).prod.trace ∂gaussianSample d m := by
      apply integral_congr_ae
      filter_upwards [] with v
      apply congrArg (fun F : Fin c → Mat d => (List.ofFn F).prod.trace)
      funext i
      exact oriented_headCollisionSectorMatrix_eq_marked_units (σ i) (τ i) (hμ i)
        (centered i) (flip i) (blockShapes ts i) (e i) v
    _ = _ := integral_trace_product_original_uniform_centered_sectors
      (CorePhysical.Shapes ts) (fun i => orientedGroup headPairGroup (flip i))
      (fun i => if centered i then {none} else ∅) sector
      (patternSector ts σ τ flip e centered) hsector hK

end EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision

end

/-! ## `mixed_collision_encoded_word` -/

section

/-!
# The concrete original encoded word for arbitrary actual CC* sector copies

The structural factor isomorphisms in the exact Wick assembly are now
constructed explicitly from the source/tail trees and the concrete encoded
boundary reversal. No isomorphism or expansion is an input to this endpoint.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision

open BipartiteShape FramedShape _root_.EllipsoidFitting.Graph.HorizontalJoin

variable {c n d m : ℕ}

abbrev nativeTrees (source : Fin c → Quantitative.DerivationTree)
    (tail : Fin c → Fin (n+1) → Quantitative.DerivationTree) (i : Fin c) :
    Fin (n+2) → Quantitative.DerivationTree := Fin.cons (source i) (tail i)

def encodedWord (source : Fin c → Quantitative.DerivationTree)
    (tail : Fin c → Fin (n+1) → Quantitative.DerivationTree) (flip : Fin c → Bool)
    (a : Fin (c*(n+2))) : Quantitative.DerivationTree :=
  let z := finProdFinEquiv.symm a
  if flip z.1 then nativeTrees source tail z.1 z.2.rev else nativeTrees source tail z.1 z.2

theorem encodedWord_place (source : Fin c → Quantitative.DerivationTree)
    (tail : Fin c → Fin (n+1) → Quantitative.DerivationTree) (flip : Fin c → Bool)
    (i : Fin c) (j : Fin (n+2)) :
    encodedWord source tail flip (finProdFinEquiv (i,j))=
      if flip i then nativeTrees source tail i j.rev else nativeTrees source tail i j := by
  exact congrArg (fun z : Fin c × Fin (n+2) =>
    if flip z.1 then nativeTrees source tail z.1 z.2.rev else nativeTrees source tail z.1 z.2)
    (finProdFinEquiv.symm_apply_apply (i,j))

private def shapeEqualityIso {σ ρ : BipartiteShape} (h : σ=ρ) : Iso σ ρ := by
  cases h
  exact Iso.refl _

private theorem shapeEqualityIso_square_val {σ ρ : BipartiteShape} (h : σ=ρ)
    (a : Fin σ.squares) : ((shapeEqualityIso h).square a).val=a.val := by
  cases h
  rfl

private theorem shapeEqualityIso_circle_val {σ ρ : BipartiteShape} (h : σ=ρ)
    (a : Fin σ.circles) : ((shapeEqualityIso h).circle a).val=a.val := by
  cases h
  rfl

/-- The numerical coordinate of the concrete outer-boundary swap. -/
def boundarySwapIndex (a : ℕ) : ℕ := if a=0 then 1 else if a=1 then 0 else a

theorem transposeIso_circle_val (τ : FramedShape) (hτ : τ.BoundarySymmetric)
    (a : Fin τ.toShape.circles) :
    ((τ.transposeIso hτ).circle a).val=boundarySwapIndex a.val := by
  change (Equiv.swap τ.toShape.left τ.toShape.right a).val=_
  by_cases h0 : a=τ.toShape.left
  · subst a
    rw [Equiv.swap_apply_left]
    simp [boundarySwapIndex,FramedShape.toShape]
  · by_cases h1 : a=τ.toShape.right
    · subst a
      rw [Equiv.swap_apply_right]
      simp [boundarySwapIndex,FramedShape.toShape]
    · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
      have hv0 : a.val≠0 := fun h => h0 (Fin.ext h)
      have hv1 : a.val≠1 := fun h => h1 (Fin.ext h)
      simp [boundarySwapIndex,hv0,hv1]

theorem nativeShapes_eq (source : Fin c → Quantitative.DerivationTree)
    (tail : Fin c → Fin (n+1) → Quantitative.DerivationTree) (i : Fin c) (j : Fin (n+2)) :
    headOriginalShapes (Cactus.encode (source i)) (fun a => Cactus.encode (tail i a)) j=
      (Cactus.encode (nativeTrees source tail i j)).toShape := by
  refine Fin.cases ?_ (fun a => ?_) j <;> rfl

/-- The local native factor transport, before its literal word address is
identified. Keeping equality transports explicit preserves its coordinates. -/
noncomputable def encodedLocalFactorIso (source : Fin c → Quantitative.DerivationTree)
    (tail : Fin c → Fin (n+1) → Quantitative.DerivationTree) (b : Bool)
    (i : Fin c) (j : Fin (n+2)) :
    Iso (orientedShapes
      (headOriginalShapes (Cactus.encode (source i)) (fun a => Cactus.encode (tail i a))) b j)
      (Cactus.encode (if b then nativeTrees source tail i j.rev else nativeTrees source tail i j)).toShape := by
  cases b
  · exact shapeEqualityIso (nativeShapes_eq source tail i j)
  · exact (shapeEqualityIso (congrArg BipartiteShape.transpose (nativeShapes_eq source tail i j.rev))).trans
      ((Cactus.encode (nativeTrees source tail i j.rev)).transposeIso
        (Cactus.encode_boundarySymmetric (nativeTrees source tail i j.rev))).symm

/-- The transpose copy uses the genuine encoded outer-boundary swap, so
its final factors are literal `Cactus.encode` derivation trees. -/
noncomputable def encodedFactorIso (source : Fin c → Quantitative.DerivationTree)
    (tail : Fin c → Fin (n+1) → Quantitative.DerivationTree) (flip : Fin c → Bool)
    (i : Fin c) (j : Fin (n+2)) :
    Iso (orientedShapes
      (headOriginalShapes (Cactus.encode (source i)) (fun a => Cactus.encode (tail i a)))
        (flip i) j) (blockShapes (encodedWord source tail flip) i j) :=
  (encodedLocalFactorIso source tail (flip i) i j).trans
    (shapeEqualityIso (congrArg (fun t : Quantitative.DerivationTree => (Cactus.encode t).toShape)
      (encodedWord_place source tail flip i j).symm))

private theorem encodedLocalFactorIso_square_val (source : Fin c → Quantitative.DerivationTree)
    (tail : Fin c → Fin (n+1) → Quantitative.DerivationTree) (b : Bool)
    (i : Fin c) (j : Fin (n+2))
    (a : Fin (orientedShapes (headOriginalShapes (Cactus.encode (source i))
      (fun a => Cactus.encode (tail i a))) b j).squares) :
    ((encodedLocalFactorIso source tail b i j).square a).val=a.val := by
  cases b
  · exact shapeEqualityIso_square_val _ a
  · change ((shapeEqualityIso (congrArg BipartiteShape.transpose
      (nativeShapes_eq source tail i j.rev))).square a).val=a.val
    exact shapeEqualityIso_square_val _ a

private theorem encodedLocalFactorIso_circle_val (source : Fin c → Quantitative.DerivationTree)
    (tail : Fin c → Fin (n+1) → Quantitative.DerivationTree) (b : Bool)
    (i : Fin c) (j : Fin (n+2))
    (a : Fin (orientedShapes (headOriginalShapes (Cactus.encode (source i))
      (fun a => Cactus.encode (tail i a))) b j).circles) :
    ((encodedLocalFactorIso source tail b i j).circle a).val=
      if b then boundarySwapIndex a.val else a.val := by
  cases b
  · exact shapeEqualityIso_circle_val _ a
  · simp only [encodedLocalFactorIso,Iso.trans,Iso.symm,ite_true]
    let y := (shapeEqualityIso (congrArg BipartiteShape.transpose
      (nativeShapes_eq source tail i j.rev))).circle a
    have hh := transposeIso_circle_val (Cactus.encode (nativeTrees source tail i j.rev))
      (Cactus.encode_boundarySymmetric _) y
    change (Equiv.swap _ _ y).val=boundarySwapIndex a.val
    exact hh.trans (congrArg boundarySwapIndex (shapeEqualityIso_circle_val _ a))

/-- Every encoded factor retains its literal square coordinate. -/
theorem encodedFactorIso_square_val (source : Fin c → Quantitative.DerivationTree)
    (tail : Fin c → Fin (n+1) → Quantitative.DerivationTree) (flip : Fin c → Bool)
    (i : Fin c) (j : Fin (n+2))
    (a : Fin (orientedShapes (headOriginalShapes (Cactus.encode (source i))
      (fun a => Cactus.encode (tail i a))) (flip i) j).squares) :
    ((encodedFactorIso source tail flip i j).square a).val=a.val := by
  simp only [encodedFactorIso,Iso.trans,Equiv.trans_apply,shapeEqualityIso_square_val,
    encodedLocalFactorIso_square_val]

/-- The only numerical circle change is the genuine boundary swap in a
transposed copy. -/
theorem encodedFactorIso_circle_val (source : Fin c → Quantitative.DerivationTree)
    (tail : Fin c → Fin (n+1) → Quantitative.DerivationTree) (flip : Fin c → Bool)
    (i : Fin c) (j : Fin (n+2))
    (a : Fin (orientedShapes (headOriginalShapes (Cactus.encode (source i))
      (fun a => Cactus.encode (tail i a))) (flip i) j).circles) :
    ((encodedFactorIso source tail flip i j).circle a).val=
      if flip i then boundarySwapIndex a.val else a.val := by
  simp only [encodedFactorIso,Iso.trans,Equiv.trans_apply,shapeEqualityIso_circle_val,
    encodedLocalFactorIso_circle_val]

/-- Concrete actual mixed-copy Wick expansion with no expansion, graph
isomorphism, mean identity, or moment bound supplied by the caller. -/
theorem integral_trace_actual_encoded_mixed_sectors
    (source : Fin c → Quantitative.DerivationTree)
    (tail : Fin c → Fin (n+1) → Quantitative.DerivationTree)
    (centered flip : Fin c → Bool) (hK : 0 < c*(n+2)) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun i : Fin c =>
        orientedMatrix (headCollisionSectorMatrix (Cactus.encode (source i))
          (fun a => Cactus.encode (tail i a)) (centered i) v) (flip i))).prod.trace
      ∂gaussianSample d m)=
      ∑ p ∈ (Finset.univ : Finset (TraceOverlapPattern
          (CorePhysical.Shapes (encodedWord source tail flip)))).filter
          (patternSector (encodedWord source tail flip)
            (fun i => Cactus.encode (source i)) (fun i a => Cactus.encode (tail i a)) flip
            (encodedFactorIso source tail flip) centered),
        partiallyCenteredOverlapWeight d m
          (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i)))
          (uniformBlockMarks (fun i => if centered i then {none} else ∅)) p :=
  integral_trace_actual_mixed_sectors (encodedWord source tail flip)
    (fun i => Cactus.encode (source i)) (fun i a => Cactus.encode (tail i a)) flip
    (encodedFactorIso source tail flip) centered
    (fun i => Cactus.encode_index_le_two (tail i 0)) hK

end EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision

end
