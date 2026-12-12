import graph.coarse.compression_entropy
import graph.horizontal.oriented_refined_tail_tags

/-!
# Rectangular collision intervals

This module collects the following parts, each in its own section:

- `derivation_compression_entropy`: Compression entropy in the original derivation-tree representation
- `rectangular_collision_intervals`: Literal forward and mirrored intervals in a rectangular trace word
-/

/-! ## `derivation_compression_entropy` -/

section

/-!
# Compression entropy in the original derivation-tree representation

The finite fiber types below mention only the actual overlap pattern, its Wick
witness and the two stored exceptional restricted partitions. The square-tree
geometry is used inside the proof and disappears from the exported bound.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

abbrev GenericExceptionalVertexData {k : ℕ} (τ : Fin k → BipartiteShape) :=
  ExceptionalPartitionRecord (SquareOccurrence τ) ×
    ExceptionalPartitionRecord (CircleOccurrence τ)

abbrev GenericNonzeroPatternWick {k : ℕ} (τ : Fin k → BipartiteShape) (d : ℕ) :=
  {P : PatternWickWitness τ // overlapMoment d P.1 ≠ 0}

noncomputable abbrev genericExceptionalTag {k : ℕ} (τ : Fin k → BipartiteShape)
    (d : ℕ) (P : GenericNonzeroPatternWick τ d) : GenericExceptionalVertexData τ :=
  (exceptionalPartitionRecord P.val.1.square Sigma.fst,
    exceptionalPartitionRecord P.val.1.circle Sigma.fst)

abbrev GenericExceptionalDataFiber {k : ℕ} (τ : Fin k → BipartiteShape) (d : ℕ)
    (E : GenericExceptionalVertexData τ) :=
  {P : GenericNonzeroPatternWick τ d // genericExceptionalTag τ d P = E}

abbrev DerivationExceptionalVertexData {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :=
  GenericExceptionalVertexData (fun i => (Cactus.encode (ts i)).toShape)

abbrev DerivationExceptionalDataFiber {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (d : ℕ) (E : DerivationExceptionalVertexData ts) :=
  GenericExceptionalDataFiber (fun i => (Cactus.encode (ts i)).toShape) d E

/-- The actual nonzero derivation-coded fiber has a sharp earlier-row factor
and only polynomial exceptional entropy. No transport or square-tree object
appears in the result. -/
theorem card_derivationExceptionalDataFiber_le_pool {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (E : DerivationExceptionalVertexData ts) (pool : ℕ)
    (hpool : 3 ≤ pool)
    (hseed : 4 * (∑ i, (Cactus.encode (ts i)).toShape.squares) ≤ pool) :
    Nat.card (DerivationExceptionalDataFiber ts d E) ≤
      pool ^ (2 * k + 16 * (E.1.1.card + E.2.1.card)) *
        2 ^ (((∑ i, (Cactus.encode (ts i)).toShape.squares) - E.1.1.card) / 2) := by
  let tsS : Fin k → SquareTree := fun i => SquareTree.expand (ts i)
  have hshape : (fun i => (tsS i).encode.toShape) =
      (fun i => (Cactus.encode (ts i)).toShape) := by
    funext i
    dsimp only [tsS]
    rw [SquareTree.encode_expand]
  let IndexBound (τ : Fin k → BipartiteShape) : Prop := ∀ i b c, (τ i).index b c ≤ 2
  have hindexD : IndexBound (fun i => (Cactus.encode (ts i)).toShape) :=
    fun i => Cactus.encode_index_le_two (ts i)
  have hindexS : IndexBound (fun i => (tsS i).encode.toShape) := hshape.symm ▸ hindexD
  have hindex : ∀ i b c, (tsS i).encode.toShape.index b c ≤ 2 := hindexS
  have hS : ∀ (A : ExceptionalVertexData tsS) (P : ℕ), 3 ≤ P →
      4 * (∑ i, (tsS i).encode.toShape.squares) ≤ P →
      Nat.card (ExceptionalDataFiber tsS d A) ≤
        P ^ (2 * k + 16 * (A.1.1.card + A.2.1.card)) *
          2 ^ (((∑ i, (tsS i).encode.toShape.squares) - A.1.1.card) / 2) := by
    intro A P hP hseedP
    have hr : physicalRootSeedCount tsS ≤ P := by
      rw [physicalRootSeedCount_eq_four_rows]
      exact hseedP
    exact card_exceptionalDataFiber_le_pool tsS d hindex A P hP hr
  let F (τ : Fin k → BipartiteShape) : Prop :=
    ∀ (A : GenericExceptionalVertexData τ) (P : ℕ), 3 ≤ P →
      4 * (∑ i, (τ i).squares) ≤ P →
      Nat.card (GenericExceptionalDataFiber τ d A) ≤
        P ^ (2 * k + 16 * (A.1.1.card + A.2.1.card)) *
          2 ^ (((∑ i, (τ i).squares) - A.1.1.card) / 2)
  have hSF : F (fun i => (tsS i).encode.toShape) := hS
  have hD : F (fun i => (Cactus.encode (ts i)).toShape) := hshape ▸ hSF
  exact hD E pool hpool hseed

/-- A Fourier-slot pool can be supplied directly instead of a row-count pool. -/
theorem card_derivationExceptionalDataFiber_le_slotPool {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (E : DerivationExceptionalVertexData ts) (pool : ℕ)
    (hpool : 3 ≤ pool)
    (hseed : Nat.card (FourierSlotOccurrence (fun i => (Cactus.encode (ts i)).toShape)) ≤ pool) :
    Nat.card (DerivationExceptionalDataFiber ts d E) ≤
      pool ^ (2 * k + 16 * (E.1.1.card + E.2.1.card)) *
        2 ^ (((∑ i, (Cactus.encode (ts i)).toShape.squares) - E.1.1.card) / 2) := by
  apply card_derivationExceptionalDataFiber_le_pool ts d E pool hpool
  have hslots : Nat.card (FourierSlotOccurrence (fun i => (Cactus.encode (ts i)).toShape)) =
      4 * ∑ i, (Cactus.encode (ts i)).toShape.squares := by
    let G (τ : Fin k → BipartiteShape) : Prop :=
      Nat.card (FourierSlotOccurrence τ) = 4 * ∑ i, (τ i).squares
    have hh : G (fun i => (SquareTree.expand (ts i)).encode.toShape) :=
      (globalFourierSlots_card_eq_rootSeedCount (fun i => SquareTree.expand (ts i))).trans
        (physicalRootSeedCount_eq_four_rows (fun i => SquareTree.expand (ts i)))
    have hshape : (fun i => (SquareTree.expand (ts i)).encode.toShape) =
        (fun i => (Cactus.encode (ts i)).toShape) := by
      funext i
      rw [SquareTree.encode_expand]
    have hhD : G (fun i => (Cactus.encode (ts i)).toShape) :=
      Eq.mp (congrArg G hshape) hh
    exact hhD
  rwa [hslots] at hseed

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `rectangular_collision_intervals` -/

section

/-! # Literal forward and mirrored intervals in a rectangular trace word -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.RectangularCollision
open HorizontalInterval TraceReflection

variable {c n : ℕ}

def start (i : Fin c) : ℕ := i.val*(n+2)

theorem end_lt (i : Fin c) : start (n := n) i+n+1 < c*(n+2) := by
  have h := Nat.mul_lt_mul_of_pos_right i.isLt (by omega : 0 < n+2)
  have he : (i.val+1)*(n+2) ≤ c*(n+2) :=
    Nat.mul_le_mul_right (n+2) (Nat.succ_le_of_lt i.isLt)
  unfold start
  nlinarith

def lo (i : Fin c) : Fin (c*(n+2)) := finProdFinEquiv (i,0)
def hi (i : Fin c) : Fin (c*(n+2)) := finProdFinEquiv (i,Fin.last (n+1))
def copy (a : Fin (c*(n+2))) : Fin c := (finProdFinEquiv.symm a).1

theorem source_eq_lo (i : Fin c) : sourceBlock (start (n := n) i) n (end_lt i)=lo i := by
  apply Fin.ext
  change i.val*(n+2)=0+(n+2)*i.val
  ring

theorem tail_eq (i : Fin c) (t : Fin (n+1)) :
    tailBlock (start (n := n) i) n (end_lt i) t=finProdFinEquiv (i,t.succ) := by
  apply Fin.ext
  change i.val*(n+2)+1+t.val=(t.val+1)+(n+2)*i.val
  ring

theorem last_eq_hi (i : Fin c) : lastBlock (start (n := n) i) n (end_lt i)=hi i := by
  apply Fin.ext
  change i.val*(n+2)+1+n=(n+1)+(n+2)*i.val
  ring

theorem lo_le_hi (i : Fin c) : lo (n := n) i ≤ hi i := by
  rw [← source_eq_lo,← last_eq_hi]
  exact (source_lt_tail _ _ _ 0).le.trans (tail_le_last _ _ _ 0)

theorem hi_width (i : Fin c) : (hi (n := n) i).val ≤ (lo (n := n) i).val+(n+1) := by
  change (n+1)+(n+2)*i.val ≤ 0+(n+2)*i.val+(n+1)
  omega

theorem source_mirror_eq_hi (i : Fin c) :
    (sourceBlock (start (n := n) i.rev) n (end_lt i.rev)).rev=hi i := by
  apply Fin.ext
  change c*(n+2)-(i.rev.val*(n+2)+1)=(n+1)+(n+2)*i.val
  have he : i.rev.val+i.val+1=c := by simp only [Fin.val_rev];have := i.isLt;omega
  have hprod : i.rev.val*(n+2)+(n+2)*i.val+(n+2)=c*(n+2) := by
    calc
      _ = (i.rev.val+i.val+1)*(n+2) := by ring
      _ = _ := congrArg (fun x => x*(n+2)) he
  omega

theorem last_mirror_eq_lo (i : Fin c) :
    (lastBlock (start (n := n) i.rev) n (end_lt i.rev)).rev=lo i := by
  apply Fin.ext
  change c*(n+2)-(i.rev.val*(n+2)+1+n+1)=0+(n+2)*i.val
  have he : i.rev.val+i.val+1=c := by simp only [Fin.val_rev];have := i.isLt;omega
  have hprod : i.rev.val*(n+2)+(n+2)*i.val+(n+2)=c*(n+2) := by
    calc
      _ = (i.rev.val+i.val+1)*(n+2) := by ring
      _ = _ := congrArg (fun x => x*(n+2)) he
  omega

theorem mirrored_tail_eq (i : Fin c) (t : Fin (n+1)) :
    mirroredTailBlock (start (n := n) i.rev) n (end_lt i.rev) t=finProdFinEquiv (i,t.castSucc) := by
  apply Fin.ext
  change c*(n+2)-(i.rev.val*(n+2)+1+t.rev.val+1)=t.val+(n+2)*i.val
  have he : i.rev.val+i.val+1=c := by simp only [Fin.val_rev];have := i.isLt;omega
  have ht : t.rev.val+t.val=n := by simp only [Fin.val_rev];have := t.isLt;omega
  have hprod : i.rev.val*(n+2)+(n+2)*i.val+(n+2)=c*(n+2) := by
    calc
      _ = (i.rev.val+i.val+1)*(n+2) := by ring
      _ = _ := congrArg (fun x => x*(n+2)) he
  omega

/-- Every native interval has one fixed copy address, including its source. -/
theorem copy_of_between (i : Fin c) (a : Fin (c*(n+2)))
    (hl : lo i ≤ a) (hh : a ≤ hi i) : copy a=i := by
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective a
  have hplace : copy (finProdFinEquiv (j,b))=j := by
    unfold copy
    rw [Equiv.symm_apply_apply]
  rw [hplace]
  apply Fin.ext
  have hb := b.isLt
  change 0+(n+2)*i.val ≤ b.val+(n+2)*j.val at hl
  change b.val+(n+2)*j.val ≤ (n+1)+(n+2)*i.val at hh
  by_contra he
  rcases lt_or_gt_of_ne he with hj | hj
  · have hm := Nat.mul_le_mul_right (n+2) (Nat.succ_le_of_lt hj)
    nlinarith
  · have hm := Nat.mul_le_mul_right (n+2) (Nat.succ_le_of_lt hj)
    nlinarith

end EllipsoidFitting.Graph.OriginalEstimatesProof.RectangularCollision

end
