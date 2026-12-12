import graph.oriented.supported_word_equiv
import graph.oriented.sector_eventual_mass
import graph.actual.oriented
import graph.actual.wick_finite_label_realization

/-!
# Recovered

This module collects the following parts, each in its own section:

- `native_collision_word`: Native source and tail recovery from the complete chronological word
- `oriented_interval_labels`: The recovered native sector supplies actual oriented interval labels
- `oriented_survivor_property`: Every nonzero actual recovered Wick survivor is counted
-/

/-! ## `native_collision_word` -/

section

/-! # Native source and tail recovery from the complete chronological word -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision
open Quantitative BipartiteShape
open _root_.EllipsoidFitting.Graph.HorizontalJoin

abbrev recoveredSource {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree)
    (flip : Fin c → Bool) (i : Fin c) := unflattenOriented flip ts i 0
abbrev recoveredTail {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree)
    (flip : Fin c → Bool) (i : Fin c) (j : Fin (n+1)) := unflattenOriented flip ts i j.succ

 theorem recovered_encodedWord_eq {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree)
    (flip : Fin c → Bool) : encodedWord (recoveredSource ts flip) (recoveredTail ts flip) flip = ts := by
  rw [encodedWord_eq_flattenOriented]
  exact (orientedWordEquiv flip).apply_symm_apply ts

private def equalityShapeIso {σ ρ : BipartiteShape} (h : σ=ρ) : Iso σ ρ := by
  cases h
  exact Iso.refl _

private theorem equalityShapeIso_square_val {σ ρ : BipartiteShape} (h : σ=ρ)
    (a : Fin σ.squares) : ((equalityShapeIso h).square a).val=a.val := by
  cases h
  rfl

private theorem equalityShapeIso_circle_val {σ ρ : BipartiteShape} (h : σ=ρ)
    (a : Fin σ.circles) : ((equalityShapeIso h).circle a).val=a.val := by
  cases h
  rfl

/-- The recovered factor isomorphism is the actual native isomorphism
followed only by the proved equality of the full original word. -/
noncomputable def recoveredFactorIso {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree)
    (flip : Fin c → Bool) (i : Fin c) (j : Fin (n+2)) :
    Iso (orientedShapes (headOriginalShapes (Cactus.encode (recoveredSource ts flip i))
      (fun a => Cactus.encode (recoveredTail ts flip i a))) (flip i) j) (blockShapes ts i j) :=
  (encodedFactorIso (recoveredSource ts flip) (recoveredTail ts flip) flip i j).trans
    (equalityShapeIso (congrArg (fun word : Fin (c*(n+2)) → DerivationTree =>
      (Cactus.encode (word (finProdFinEquiv (i,j)))).toShape) (recovered_encodedWord_eq ts flip)))

theorem recoveredFactorIso_square_val {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree)
    (flip : Fin c → Bool) (i : Fin c) (j : Fin (n+2))
    (a : Fin (orientedShapes (headOriginalShapes (Cactus.encode (recoveredSource ts flip i))
      (fun a => Cactus.encode (recoveredTail ts flip i a))) (flip i) j).squares) :
    ((recoveredFactorIso ts flip i j).square a).val=a.val := by
  simp only [recoveredFactorIso,Iso.trans,Equiv.trans_apply,equalityShapeIso_square_val,
    encodedFactorIso_square_val]

theorem recoveredFactorIso_circle_val {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree)
    (flip : Fin c → Bool) (i : Fin c) (j : Fin (n+2))
    (a : Fin (orientedShapes (headOriginalShapes (Cactus.encode (recoveredSource ts flip i))
      (fun a => Cactus.encode (recoveredTail ts flip i a))) (flip i) j).circles) :
    ((recoveredFactorIso ts flip i j).circle a).val=
      if flip i then boundarySwapIndex a.val else a.val := by
  simp only [recoveredFactorIso,Iso.trans,Equiv.trans_apply,equalityShapeIso_circle_val,
    encodedFactorIso_circle_val]

noncomputable def recoveredPatternSector {c n : ℕ}
    (ts : Fin (c*(n+2)) → DerivationTree) (centered flip : Fin c → Bool)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) : Prop :=
  patternSector ts (fun i => Cactus.encode (recoveredSource ts flip i))
    (fun i a => Cactus.encode (recoveredTail ts flip i a)) flip (recoveredFactorIso ts flip) centered p

/-- An arbitrary full original word has an exact native mixed-sector
Wick expansion, with its recovered source endpoints and original labels. -/
theorem integral_trace_recovered_mixed_sectors {c n d m : ℕ}
    (ts : Fin (c*(n+2)) → DerivationTree) (centered flip : Fin c → Bool) (hK : 0 < c*(n+2)) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun i : Fin c => orientedMatrix
        (headCollisionSectorMatrix (Cactus.encode (recoveredSource ts flip i))
          (fun a => Cactus.encode (recoveredTail ts flip i a)) (centered i) v) (flip i))).prod.trace
        ∂gaussianSample d m) =
      ∑ p ∈ (Finset.univ : Finset (TraceOverlapPattern (CorePhysical.Shapes ts))).filter
          (recoveredPatternSector ts centered flip),
        partiallyCenteredOverlapWeight d m
          (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i)))
          (uniformBlockMarks (fun i => if centered i then {none} else ∅)) p :=
  integral_trace_actual_mixed_sectors ts
    (fun i => Cactus.encode (recoveredSource ts flip i))
    (fun i a => Cactus.encode (recoveredTail ts flip i a)) flip (recoveredFactorIso ts flip) centered
    (fun i => Cactus.encode_index_le_two (recoveredTail ts flip i 0)) hK

end EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision

end

/-! ## `oriented_interval_labels` -/

section

/-! # The recovered native sector supplies actual oriented interval labels -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ActualOrientedIntervals
open Quantitative BipartiteShape FramedShape HorizontalInterval _root_.EllipsoidFitting.Graph.HorizontalJoin
  HorizontalChainMoments ActualMixedCollision TraceReflection

/-- Every source and tail address, in the order seen by the native copy. -/
def intervalBlock {K : ℕ} (start n : ℕ) (hend : start+n+1< K) (j : Fin (n+2)) : Fin K :=
  ⟨start+j.val,by have := j.isLt;omega⟩

theorem intervalBlock_zero {K : ℕ} (start n : ℕ) (hend : start+n+1< K) :
    intervalBlock start n hend 0=sourceBlock start n hend := Fin.ext (by simp [intervalBlock,sourceBlock])

theorem intervalBlock_succ {K : ℕ} (start n : ℕ) (hend : start+n+1< K) (j : Fin (n+1)) :
    intervalBlock start n hend j.succ=tailBlock start n hend j := by
  apply Fin.ext
  change start+(j.val+1)=start+1+j.val
  omega

theorem native_intervalBlock {c n : ℕ} (i : Fin c) (b : Bool) (j : Fin (n+2)) :
    nativeBlock b (intervalBlock (copyStart i b) n (copyEnd i b) j)=
      finProdFinEquiv (i,if b then j.rev else j) := by
  cases b
  · apply Fin.ext
    change i.val*(n+2)+j.val=j.val+(n+2)*i.val
    ring
  · apply Fin.ext
    change c*(n+2)-(i.rev.val*(n+2)+j.val+1)=j.rev.val+(n+2)*i.val
    have hi : i.rev.val+i.val+1=c := by simp only [Fin.val_rev];have := i.isLt;omega
    have hj : j.rev.val+j.val=n+1 := by simp only [Fin.val_rev];have := j.isLt;omega
    have hp := congrArg (fun v : ℕ => v*(n+2)) hi
    simp only [Nat.add_mul,Nat.one_mul] at hp
    rw [Nat.mul_comm (n+2) i.val]
    omega

theorem native_interval_tree {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree)
    (flip : Fin c → Bool) (i : Fin c) (j : Fin (n+2)) :
    trees ts (flip i) (intervalBlock (copyStart i (flip i)) n (copyEnd i (flip i)) j)=
      unflattenOriented flip ts i j := by
  have h := congrArg ts (native_intervalBlock i (flip i) j)
  cases hf : flip i <;> simpa only [hf,trees,nativeBlock,Bool.false_eq_true,ite_false,
    ite_true,reverseTrees,unflattenOriented] using h

theorem recovered_source_interval {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree)
    (flip : Fin c → Bool) (i : Fin c) :
    recoveredSource ts flip i=trees ts (flip i) (sourceBlock (copyStart i (flip i)) n (copyEnd i (flip i))) := by
  simpa only [intervalBlock_zero] using (native_interval_tree ts flip i 0).symm

theorem recovered_tail_interval {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree)
    (flip : Fin c → Bool) (i : Fin c) (j : Fin (n+1)) :
    recoveredTail ts flip i j=trees ts (flip i) (tailBlock (copyStart i (flip i)) n (copyEnd i (flip i)) j) := by
  simpa only [intervalBlock_succ] using (native_interval_tree ts flip i j.succ).symm

private theorem nativeTrees_recovered {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree)
    (flip : Fin c → Bool) (i : Fin c) (j : Fin (n+2)) :
    nativeTrees (recoveredSource ts flip) (recoveredTail ts flip) i j=unflattenOriented flip ts i j := by
  refine Fin.cases rfl (fun _ => rfl) j

theorem recovered_interval_shape {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree)
    (flip : Fin c → Bool) (i : Fin c) (j : Fin (n+2)) :
    headOriginalShapes (Cactus.encode (recoveredSource ts flip i))
      (fun a => Cactus.encode (recoveredTail ts flip i a)) j=
      CorePhysical.Shapes (trees ts (flip i)) (intervalBlock (copyStart i (flip i)) n (copyEnd i (flip i)) j) := by
  rw [nativeShapes_eq,nativeTrees_recovered,← native_interval_tree ts flip i j]

private theorem sigma_fin_eq {ι : Type*} {N : ι → ℕ} {a b : Sigma (fun i => Fin (N i))}
    (hi : a.1=b.1) (hv : a.2.val=b.2.val) : a=b := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  cases hi
  exact congrArg (Sigma.mk i) (Fin.ext hv)

private theorem orientedSquareEquiv_block {B : ℕ} (τ : Fin B → BipartiteShape)
    (b : Bool) (a : SquareOccurrence τ) :
    ((orientedSquareEquiv τ b) a).1=(if b then a.1.rev else a.1) := by
  cases b <;> cases a <;> rfl

private theorem orientedCircleEquiv_block {B : ℕ} (τ : Fin B → BipartiteShape)
    (b : Bool) (a : CircleOccurrence τ) :
    ((orientedCircleEquiv τ b) a).1=(if b then a.1.rev else a.1) := by
  cases b <;> cases a <;> rfl

private theorem orientedSquareEquiv_val {B : ℕ} (τ : Fin B → BipartiteShape)
    (b : Bool) (a : SquareOccurrence τ) : ((orientedSquareEquiv τ b) a).2.val=a.2.val := by
  cases b
  · rfl
  · exact congrArg (fun z : SquareOccurrence τ => z.2.val)
      ((reindexSquareOccurrence τ Fin.revPerm).apply_symm_apply a)

private theorem orientedCircleEquiv_val {B : ℕ} (τ : Fin B → BipartiteShape)
    (b : Bool) (a : CircleOccurrence τ) : ((orientedCircleEquiv τ b) a).2.val=a.2.val := by
  cases b
  · rfl
  · exact congrArg (fun z : CircleOccurrence τ => z.2.val)
      ((reindexCircleOccurrence τ Fin.revPerm).apply_symm_apply a)

/-- A total numerical reader isolates harmless dependent finite casts. -/
noncomputable def squareLabelNat {K d m : ℕ} {τ : Fin K → BipartiteShape}
    (l : TraceOccurrenceLabeling τ d m) (i : Fin K) (v : ℕ) : ℕ :=
  if h : v<(τ i).squares then (l.square ⟨i,⟨v,h⟩⟩).val else 0

noncomputable def circleLabelNat {K d m : ℕ} {τ : Fin K → BipartiteShape}
    (l : TraceOccurrenceLabeling τ d m) (i : Fin K) (v : ℕ) : ℕ :=
  if h : v<(τ i).circles then (l.circle ⟨i,⟨v,h⟩⟩).val else 0

private theorem squareLabelNat_at {K d m : ℕ} {τ : Fin K → BipartiteShape}
    (l : TraceOccurrenceLabeling τ d m) (a : SquareOccurrence τ) :
    squareLabelNat l a.1 a.2.val=(l.square a).val := by
  simp only [squareLabelNat,dite_eq_left a.2.isLt]

private theorem circleLabelNat_at {K d m : ℕ} {τ : Fin K → BipartiteShape}
    (l : TraceOccurrenceLabeling τ d m) (a : CircleOccurrence τ) :
    circleLabelNat l a.1 a.2.val=(l.circle a).val := by
  simp only [circleLabelNat,dite_eq_left a.2.isLt]

noncomputable def nativeIntervalSquare {c n : ℕ}
    (ts : Fin (c*(n+2)) → DerivationTree) (flip : Fin c → Bool) (i : Fin c)
    (a : SquareOccurrence (headOriginalShapes (Cactus.encode (recoveredSource ts flip i))
      (fun a => Cactus.encode (recoveredTail ts flip i a)))) :
    SquareOccurrence (CorePhysical.Shapes (trees ts (flip i))) :=
  ⟨intervalBlock (copyStart i (flip i)) n (copyEnd i (flip i)) a.1,
    ⟨a.2.val,by rw [← recovered_interval_shape ts flip i a.1];exact a.2.isLt⟩⟩

noncomputable def nativeIntervalCircle {c n : ℕ}
    (ts : Fin (c*(n+2)) → DerivationTree) (flip : Fin c → Bool) (i : Fin c)
    (a : CircleOccurrence (headOriginalShapes (Cactus.encode (recoveredSource ts flip i))
      (fun a => Cactus.encode (recoveredTail ts flip i a)))) :
    CircleOccurrence (CorePhysical.Shapes (trees ts (flip i))) :=
  ⟨intervalBlock (copyStart i (flip i)) n (copyEnd i (flip i)) a.1,
    ⟨a.2.val,by rw [← recovered_interval_shape ts flip i a.1];exact a.2.isLt⟩⟩

noncomputable def nativeSquareMap {K : ℕ} (ts : Fin K → DerivationTree) (b : Bool) :
    SquareOccurrence (CorePhysical.Shapes (trees ts b)) → SquareOccurrence (CorePhysical.Shapes ts) := by
  cases b
  · exact id
  · exact fun a => squareEquiv ts a

noncomputable def nativeCircleMap {K : ℕ} (ts : Fin K → DerivationTree) (b : Bool) :
    CircleOccurrence (CorePhysical.Shapes (trees ts b)) → CircleOccurrence (CorePhysical.Shapes ts) := by
  cases b
  · exact id
  · exact fun a => circleEquiv ts a

private theorem nativeSquareMap_block {K : ℕ} (ts : Fin K → DerivationTree) (b : Bool)
    (a : SquareOccurrence (CorePhysical.Shapes (trees ts b))) :
    (nativeSquareMap ts b a).1=nativeBlock b a.1 := by
  cases b <;> rfl

private theorem nativeCircleMap_block {K : ℕ} (ts : Fin K → DerivationTree) (b : Bool)
    (a : CircleOccurrence (CorePhysical.Shapes (trees ts b))) :
    (nativeCircleMap ts b a).1=nativeBlock b a.1 := by
  cases b <;> rfl

private theorem nativeSquareMap_val {K : ℕ} (ts : Fin K → DerivationTree) (b : Bool)
    (a : SquareOccurrence (CorePhysical.Shapes (trees ts b))) :
    (nativeSquareMap ts b a).2.val=a.2.val := by
  cases b <;> rfl

private theorem nativeCircleMap_val {K : ℕ} (ts : Fin K → DerivationTree) (b : Bool)
    (a : CircleOccurrence (CorePhysical.Shapes (trees ts b))) :
    (nativeCircleMap ts b a).2.val=if b then boundarySwapIndex a.2.val else a.2.val := by
  cases b
  · rfl
  · exact transposeIso_circle_val _ (Cactus.encode_boundarySymmetric _) a.2

private theorem nativeSquareMap_label {K d m : ℕ} (ts : Fin K → DerivationTree)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m) (b : Bool)
    (a : SquareOccurrence (CorePhysical.Shapes (trees ts b))) :
    l.square (nativeSquareMap ts b a)=(labels ts l b).square a := by
  cases b <;> rfl

private theorem nativeCircleMap_label {K d m : ℕ} (ts : Fin K → DerivationTree)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m) (b : Bool)
    (a : CircleOccurrence (CorePhysical.Shapes (trees ts b))) :
    l.circle (nativeCircleMap ts b a)=(labels ts l b).circle a := by
  cases b <;> rfl

theorem recovered_squareMap_interval {c n : ℕ}
    (ts : Fin (c*(n+2)) → DerivationTree) (flip : Fin c → Bool) (i : Fin c)
    (a : SquareOccurrence (headOriginalShapes (Cactus.encode (recoveredSource ts flip i))
      (fun a => Cactus.encode (recoveredTail ts flip i a)))) :
    squareMap ts (fun i => Cactus.encode (recoveredSource ts flip i))
      (fun i a => Cactus.encode (recoveredTail ts flip i a)) flip (recoveredFactorIso ts flip) i a=
      nativeSquareMap ts (flip i) (nativeIntervalSquare ts flip i a) := by
  apply sigma_fin_eq
  · change finProdFinEquiv (i,((orientedSquareEquiv _ (flip i)) a).1)=_
    rw [orientedSquareEquiv_block,← native_intervalBlock i (flip i) a.1]
    exact (nativeSquareMap_block ts (flip i) (nativeIntervalSquare ts flip i a)).symm
  · change ((recoveredFactorIso ts flip i _).square ((orientedSquareEquiv _ (flip i)) a).2).val=_
    rw [recoveredFactorIso_square_val,orientedSquareEquiv_val,nativeSquareMap_val]
    rfl

theorem recovered_circleMap_interval {c n : ℕ}
    (ts : Fin (c*(n+2)) → DerivationTree) (flip : Fin c → Bool) (i : Fin c)
    (a : CircleOccurrence (headOriginalShapes (Cactus.encode (recoveredSource ts flip i))
      (fun a => Cactus.encode (recoveredTail ts flip i a)))) :
    circleMap ts (fun i => Cactus.encode (recoveredSource ts flip i))
      (fun i a => Cactus.encode (recoveredTail ts flip i a)) flip (recoveredFactorIso ts flip) i a=
      nativeCircleMap ts (flip i) (nativeIntervalCircle ts flip i a) := by
  apply sigma_fin_eq
  · change finProdFinEquiv (i,((orientedCircleEquiv _ (flip i)) a).1)=_
    rw [orientedCircleEquiv_block,← native_intervalBlock i (flip i) a.1]
    exact (nativeCircleMap_block ts (flip i) (nativeIntervalCircle ts flip i a)).symm
  · change ((recoveredFactorIso ts flip i _).circle ((orientedCircleEquiv _ (flip i)) a).2).val=_
    rw [recoveredFactorIso_circle_val,orientedCircleEquiv_val,nativeCircleMap_val]
    rfl

/-- Actual source and tail labels in the recovered native sector are exactly
the actual forward or globally reflected interval labels. -/
theorem recovered_native_square_value {c n d m : ℕ}
    (ts : Fin (c*(n+2)) → DerivationTree) (flip : Fin c → Bool) (i : Fin c)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m)
    (a : SquareOccurrence (headOriginalShapes (Cactus.encode (recoveredSource ts flip i))
      (fun a => Cactus.encode (recoveredTail ts flip i a)))) :
    (originalSquareValue (nativeLabels ts (fun i => Cactus.encode (recoveredSource ts flip i))
      (fun i a => Cactus.encode (recoveredTail ts flip i a)) flip (recoveredFactorIso ts flip) i
      ((uniformBlockLabelEquiv (CorePhysical.Shapes ts)) l.originalFactorLabels i)) a).val=
      squareLabelNat (labels ts l (flip i))
        (intervalBlock (copyStart i (flip i)) n (copyEnd i (flip i)) a.1) a.2.val := by
  rw [nativeLabels_square_value,recovered_squareMap_interval]
  change _=squareLabelNat (labels ts l (flip i)) (nativeIntervalSquare ts flip i a).1
    (nativeIntervalSquare ts flip i a).2.val
  rw [squareLabelNat_at,nativeSquareMap_label]

theorem recovered_native_circle_value {c n d m : ℕ}
    (ts : Fin (c*(n+2)) → DerivationTree) (flip : Fin c → Bool) (i : Fin c)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m)
    (a : CircleOccurrence (headOriginalShapes (Cactus.encode (recoveredSource ts flip i))
      (fun a => Cactus.encode (recoveredTail ts flip i a)))) :
    (originalCircleValue (nativeLabels ts (fun i => Cactus.encode (recoveredSource ts flip i))
      (fun i a => Cactus.encode (recoveredTail ts flip i a)) flip (recoveredFactorIso ts flip) i
      ((uniformBlockLabelEquiv (CorePhysical.Shapes ts)) l.originalFactorLabels i)) a).val=
      circleLabelNat (labels ts l (flip i))
        (intervalBlock (copyStart i (flip i)) n (copyEnd i (flip i)) a.1) a.2.val := by
  rw [nativeLabels_circle_value,recovered_circleMap_interval]
  change _=circleLabelNat (labels ts l (flip i)) (nativeIntervalCircle ts flip i a).1
    (nativeIntervalCircle ts flip i a).2.val
  rw [circleLabelNat_at,nativeCircleMap_label]

private theorem originalInterval_square_val {K d m : ℕ}
    (ts : Fin K → DerivationTree) (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m)
    (start n : ℕ) (hend : start+n+1< K)
    (a : SquareOccurrence (headOriginalShapes (Cactus.encode (ts (sourceBlock start n hend)))
      (tailShapes ts start n hend))) :
    (originalSquareValue (originalIntervalFactorLabels ts l start n hend) a).val=
      squareLabelNat l (intervalBlock start n hend a.1) a.2.val := by
  rcases a with ⟨j,a⟩
  revert a
  refine Fin.cases (fun a => ?_) (fun t a => ?_) j
  · rw [intervalBlock_zero]
    exact (squareLabelNat_at l ⟨sourceBlock start n hend,a⟩).symm
  · rw [intervalBlock_succ]
    exact (squareLabelNat_at l ⟨tailBlock start n hend t,a⟩).symm

private theorem originalInterval_circle_val {K d m : ℕ}
    (ts : Fin K → DerivationTree) (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m)
    (start n : ℕ) (hend : start+n+1< K)
    (a : CircleOccurrence (headOriginalShapes (Cactus.encode (ts (sourceBlock start n hend)))
      (tailShapes ts start n hend))) :
    (originalCircleValue (originalIntervalFactorLabels ts l start n hend) a).val=
      circleLabelNat l (intervalBlock start n hend a.1) a.2.val := by
  rcases a with ⟨j,a⟩
  revert a
  refine Fin.cases (fun a => ?_) (fun t a => ?_) j
  · rw [intervalBlock_zero]
    exact (circleLabelNat_at l ⟨sourceBlock start n hend,a⟩).symm
  · rw [intervalBlock_succ]
    exact (circleLabelNat_at l ⟨tailBlock start n hend t,a⟩).symm

/-- The original recovered partition sector constructs the genuine finite
injective source/tail labeling, in either actual endpoint orientation. -/
theorem recoveredPatternSector_actual_interval {c n d m : ℕ}
    (ts : Fin (c*(n+2)) → DerivationTree) (centered flip : Fin c → Bool)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m)
    (hsector : recoveredPatternSector ts centered flip l.pattern) (i : Fin c) :
    ∃ L : IntervalLabeling (trees ts (flip i)) (labels ts l (flip i))
        (copyStart i (flip i)) n (copyEnd i (flip i)),
      if centered i then L.labels.BacktracksHead else ¬L.labels.Fresh ∧ ¬L.labels.BacktracksHead := by
  let U := nativeLabels ts (fun i => Cactus.encode (recoveredSource ts flip i))
    (fun i a => Cactus.encode (recoveredTail ts flip i a)) flip (recoveredFactorIso ts flip) i
    ((uniformBlockLabelEquiv (CorePhysical.Shapes ts)) l.originalFactorLabels i)
  have hn : originalHeadSector (Cactus.encode (recoveredSource ts flip i))
      (fun a => Cactus.encode (recoveredTail ts flip i a)) (centered i) U :=
    (nativeLabels_sector_iff ts (fun i => Cactus.encode (recoveredSource ts flip i))
      (fun i a => Cactus.encode (recoveredTail ts flip i a)) flip (recoveredFactorIso ts flip)
      i (centered i) l).mpr (hsector i)
  rw [originalHeadSector_iff_relationSector] at hn
  have hs : originalSquareRelation U=(fun a b =>
      squareLabelNat (labels ts l (flip i))
        (intervalBlock (copyStart i (flip i)) n (copyEnd i (flip i)) a.1) a.2.val=
      squareLabelNat (labels ts l (flip i))
        (intervalBlock (copyStart i (flip i)) n (copyEnd i (flip i)) b.1) b.2.val) := by
    funext a b
    apply propext
    change originalSquareValue U a=originalSquareValue U b ↔ _
    rw [Fin.ext_iff,recovered_native_square_value,recovered_native_square_value]
  have hc : originalCircleRelation U=(fun a b =>
      circleLabelNat (labels ts l (flip i))
        (intervalBlock (copyStart i (flip i)) n (copyEnd i (flip i)) a.1) a.2.val=
      circleLabelNat (labels ts l (flip i))
        (intervalBlock (copyStart i (flip i)) n (copyEnd i (flip i)) b.1) b.2.val) := by
    funext a b
    apply propext
    change originalCircleValue U a=originalCircleValue U b ↔ _
    rw [Fin.ext_iff,recovered_native_circle_value,recovered_native_circle_value]
  rw [hs,hc] at hn
  have ht : (fun a => Cactus.encode (recoveredTail ts flip i a))=
      tailShapes (trees ts (flip i)) (copyStart i (flip i)) n (copyEnd i (flip i)) := by
    funext a
    exact congrArg Cactus.encode (recovered_tail_interval ts flip i a)
  rw [recovered_source_interval ts flip i,ht] at hn
  let T := trees ts (flip i)
  let ll := labels ts l (flip i)
  let st := copyStart (n := n) i (flip i)
  let he : st+n+1< c*(n+2) := copyEnd i (flip i)
  have hsq : originalSquareRelation (originalIntervalFactorLabels T ll st n he)=(fun a b =>
      squareLabelNat ll (intervalBlock st n he a.1) a.2.val=
      squareLabelNat ll (intervalBlock st n he b.1) b.2.val) := by
    funext a b
    apply propext
    change originalSquareValue _ a=originalSquareValue _ b ↔ _
    rw [Fin.ext_iff,originalInterval_square_val,originalInterval_square_val]
  have hci : originalCircleRelation (originalIntervalFactorLabels T ll st n he)=(fun a b =>
      circleLabelNat ll (intervalBlock st n he a.1) a.2.val=
      circleLabelNat ll (intervalBlock st n he b.1) b.2.val) := by
    funext a b
    apply propext
    change originalCircleValue _ a=originalCircleValue _ b ↔ _
    rw [Fin.ext_iff,originalInterval_circle_val,originalInterval_circle_val]
  have ho : originalHeadSector (Cactus.encode (T (sourceBlock st n he)))
      (tailShapes T st n he) (centered i) (originalIntervalFactorLabels T ll st n he) := by
    rw [originalHeadSector_iff_relationSector,hsq,hci]
    exact hn
  exact (OriginalCollisionInterval.actualSector_iff T
    (OriginalCollisionInterval.mk st n he (centered i)) ll).mpr
      ((originalHeadSector_interval_iff T ll st n he (centered i)).mp ho)

/-- Every recovered copy is equipped with its actual interval labeling and
the exact corresponding centered or nonbacktracking local sector. -/
theorem recoveredPatternSector_actual_intervals {c n d m : ℕ}
    (ts : Fin (c*(n+2)) → DerivationTree) (centered flip : Fin c → Bool)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m)
    (hsector : recoveredPatternSector ts centered flip l.pattern) :
    ∃ L : ∀ i,IntervalLabeling (trees ts (flip i)) (labels ts l (flip i))
        (copyStart i (flip i)) n (copyEnd i (flip i)),
      ∀ i,if centered i then (L i).labels.BacktracksHead else
        ¬(L i).labels.Fresh ∧ ¬(L i).labels.BacktracksHead := by
  have h := recoveredPatternSector_actual_interval ts centered flip l hsector
  choose L hL using h
  exact ⟨L,hL⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.ActualOrientedIntervals

end

/-! ## `oriented_survivor_property` -/

section

/-! # Every nonzero actual recovered Wick survivor is counted -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ActualOrientedIntervals
open Quantitative MinimalMarkedWick CorePhysical ActualMixedCollision

/-- This is the structural membership needed by the complete finite marked
count. All original label geometry, external mates, finite codes, minimal
quotient S support, and literal chronological word membership are derived
from the actual recovered sector and surviving Wick condition. -/
theorem recoveredPatternSector_survivor_property {q n d m Dv δ : ℕ}
    (f : DerivationTree →₀ ℝ) (hd : 0 < d)
    (X : SupportedOriginalWickInput f (2*q*(n+2))) (centered flip : Fin (2*q) → Bool)
    (hsector : recoveredPatternSector X.trees centered flip X.pattern)
    (hsurvives : Disjoint (uniformBlockMarks (fun i => if centered i then {none} else ∅))
      (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i))) X.witness))
    (hlabels : actualWickLabelFactor X.trees d m X.pattern ≠ 0)
    (hδ : dimensionDeficit X.trees X.pattern=(δ : ℤ))
    (hsize : ∀ i,(Shapes X.trees i).vertexCount ≤ Dv) :
    OrientedReferenceMarkedSurvivorProperty (flip := flip) (d := d) (δ := δ)
      (fun code : Fin (2*q) → LiteralIntervalMarkCode (n+1) Dv => rectangularEndpointMarkFamily flip code) X := by
  obtain ⟨l,hl⟩ := exists_actual_labeling_of_wick_label_factor_ne_zero X.trees X.pattern hlabels
  have hsector' : recoveredPatternSector X.trees centered flip l.pattern := by
    rw [hl]
    exact hsector
  obtain ⟨L,hL⟩ := recoveredPatternSector_actual_intervals X.trees centered flip l hsector'
  apply actual_oriented_reference_survivor_property f hd X l hl centered flip L hL hsurvives hδ
  · intro i
    exact (Nat.le_add_right (Shapes X.trees i).squares (Shapes X.trees i).circles).trans (hsize i)
  · intro i
    exact (Nat.le_add_left (Shapes X.trees i).circles (Shapes X.trees i).squares).trans (hsize i)

end EllipsoidFitting.Graph.OriginalEstimatesProof.ActualOrientedIntervals

end
