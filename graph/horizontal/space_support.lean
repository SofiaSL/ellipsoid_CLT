import graph.horizontal.join
import graph.semicircle.recurrence
import graph.horizontal.terminal_norm
import quantitative.scalars

/-!
# Space support

This module collects the following parts, each in its own section:

- `collision_recurrence`: The actual horizontal collision expansion of the Chebyshev residual
- `compensated_levels`: Exact supported-word compensation at every horizontal level
- `space_support`: The actual source grammar of every horizontal-space coefficient
-/

/-! ## `collision_recurrence` -/

section

/-!
# The actual horizontal collision expansion of the Chebyshev residual

The fresh graph terms cancel exactly at every positive horizontal level.
The remaining term is a signed supported-word sum of literal nonfresh label
products, followed by the explicit backtracking subtraction. Level zero
in that subtraction is the identity from the corrected recurrence.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open Quantitative ProperRecursion OriginalEstimatesProof

theorem evaluate_supported_sum {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    evaluate v f = ∑ t : f.support, f t.val • (Cactus.encode t.val).toShape.matrix v := by
  simp only [evaluate,Finsupp.linearCombination_apply,Finsupp.sum]
  symm
  simpa only [Finset.univ_eq_attach] using
    f.support.sum_attach (fun t => f t • (Cactus.encode t).toShape.matrix v)

theorem evaluate_horizontal_tuple {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) :
    evaluateFramed v (properHorizontalChain f s) =
      ∑ children : Fin s → f.support, (∏ i, f (children i).val) •
        (FramedShape.chain (List.ofFn (fun i => Cactus.encode (children i).val))).toShape.matrix v := by
  simp only [properHorizontalChain,map_sum,evaluateFramed,Finsupp.linearCombination_single]

theorem chain_cons_supported {s : ℕ} (hs : 0< s)
    (f : DerivationTree →₀ ℝ) (t : f.support) (children : Fin s → f.support) :
    FramedShape.chain (List.ofFn (fun i => Cactus.encode ((Fin.cons t children : Fin (s+1) → f.support) i).val)) =
      FramedShape.join (Cactus.encode t.val)
        (FramedShape.chain (List.ofFn (fun i => Cactus.encode (children i).val))) := by
  simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
  have hn : (List.ofFn (fun i => Cactus.encode (children i).val)) ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp only [List.length_ofFn,List.length_nil] at hh
    omega
  cases hlist : List.ofFn (fun i => Cactus.encode (children i).val) with
  | nil => exact False.elim (hn hlist)
  | cons x xs => rfl

/-- The actual leading level, reindexed by its first supported graph and
remaining positive-length supported tuple. -/
theorem evaluate_horizontal_succ_join {d m s : ℕ} (f : DerivationTree →₀ ℝ)
    (hs : 0< s) (v : Fin m → Fin d → ℝ) :
    evaluateFramed v (properHorizontalChain f (s+1)) =
      ∑ t : f.support, ∑ children : Fin s → f.support,
        (f t.val * ∏ i, f (children i).val) •
          (FramedShape.join (Cactus.encode t.val)
            (FramedShape.chain (List.ofFn (fun i => Cactus.encode (children i).val)))).toShape.matrix v := by
  rw [evaluate_horizontal_tuple,
    ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s+1) => f.support))]
  simp only [Fintype.sum_prod_type,Fin.consEquiv_apply,Fin.prod_univ_succ,
    Fin.cons_zero,Fin.cons_succ]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro children _
  rw [chain_cons_supported hs]

noncomputable def horizontalCollisionLevel {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ t : f.support, ∑ children : Fin s → f.support,
    (f t.val * ∏ i, f (children i).val) •
      collisionMatrix (Cactus.encode t.val)
        (FramedShape.chain (List.ofFn (fun i => Cactus.encode (children i).val))) v

/-- Exact cancellation of all fresh concatenations. The remaining summands
are the complete original nonfresh products, with their signed coefficients. -/
theorem evaluate_mul_horizontal_eq_next_add_collision {d m s : ℕ}
    (f : DerivationTree →₀ ℝ) (hs : 0< s) (v : Fin m → Fin d → ℝ) :
    evaluate v f * evaluateFramed v (properHorizontalChain f s) =
      evaluateFramed v (properHorizontalChain f (s+1)) + horizontalCollisionLevel f s v := by
  rw [evaluate_horizontal_succ_join f hs,evaluate_supported_sum,evaluate_horizontal_tuple]
  simp_rw [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  unfold horizontalCollisionLevel
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro children _
  rw [matrix_product_eq_join_add_collision,smul_add]

/-- The backtracking subtraction is retained literally. In particular s=1
subtracts I, rather than the raw empty injective graph. -/
theorem semicircleCollision_eq_level_sub {d m s : ℕ}
    (f : DerivationTree →₀ ℝ) (hs : 0< s) (v : Fin m → Fin d → ℝ) :
    semicircleCollision f s v =
      horizontalCollisionLevel f s v - horizontalRecurrenceLevel f (s-1) v := by
  unfold semicircleCollision
  rw [horizontalRecurrenceLevel_pos f hs,
    horizontalRecurrenceLevel_pos f (by omega : 0< s+1),
    evaluate_mul_horizontal_eq_next_add_collision f hs]
  abel

/-- The actual all-arity residual is a finite sum of the genuine complete
collision matrices and their explicit full-backtracking subtractions. -/
theorem semicircleError_eq_actual_collision_sum {d m j : ℕ}
    (f : DerivationTree →₀ ℝ) (hj : 0< j) (v : Fin m → Fin d → ℝ) :
    semicircleError f j v =
      ∑ s ∈ Finset.Ico 1 j,
        aeval (evaluate v f) (varianceChebyshev 1 (j-1-s)) *
          (horizontalCollisionLevel f s v - horizontalRecurrenceLevel f (s-1) v) := by
  rw [semicircleError_eq_collision_sum f hj]
  apply Finset.sum_congr rfl
  intro s hs
  rw [semicircleCollision_eq_level_sub f (by
    have hh := (Finset.mem_Ico.mp hs).1
    omega)]

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `compensated_levels` -/

section

/-!
# Exact supported-word compensation at every horizontal level

The three literal collision sectors are summed with their original signed
word coefficients. The norm part is compared with the recurrence's actual
previous level; at the terminal step that level is the identity matrix.
No estimate on any of the three sectors is assumed.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open Quantitative ProperRecursion OriginalEstimatesProof

noncomputable def firstTailWordSum {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (n : ℕ)
    (K : FramedShape → FramedShape → FramedShape → (Fin m → Fin d → ℝ) → Mat d)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ t : f.support, ∑ u : f.support, ∑ tail : Fin (n+1) → f.support,
    (f t.val*f u.val*∏ i, f (tail i).val) •
      K (Cactus.encode t.val) (Cactus.encode u.val)
        (FramedShape.chain (List.ofFn (fun i => Cactus.encode (tail i).val))) v

noncomputable def terminalWordSum {d m : ℕ}
    (f : DerivationTree →₀ ℝ)
    (K : FramedShape → FramedShape → (Fin m → Fin d → ℝ) → Mat d)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ t : f.support, ∑ u : f.support,
    (f t.val*f u.val) • K (Cactus.encode t.val) (Cactus.encode u.val) v

theorem horizontalCollisionLevel_firstTail {d m n : ℕ}
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    horizontalCollisionLevel f (n+2) v =
      firstTailWordSum f n (fun τ μ ν v => collisionMatrix τ (FramedShape.join μ ν) v) v := by
  unfold horizontalCollisionLevel firstTailWordSum
  apply Finset.sum_congr rfl
  intro t _
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin ((n+1)+1) => f.support))]
  simp only [Fintype.sum_prod_type,Fin.consEquiv_apply,Fin.prod_univ_succ,
    Fin.cons_zero,Fin.cons_succ]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro tail _
  rw [chain_cons_supported (by omega : 0< n+1)]
  rw [mul_assoc]

theorem horizontalCollisionLevel_terminal {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    horizontalCollisionLevel f 1 v = terminalWordSum f (fun τ μ v => collisionMatrix τ μ v) v := by
  unfold horizontalCollisionLevel terminalWordSum
  apply Finset.sum_congr rfl
  intro t _
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) f.support)
  intro children
  simp [List.ofFn_succ,FramedShape.chain,Equiv.funUnique,Equiv.piUnique]

noncomputable def nonbacktrackingCollisionLevel {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  match s with
  | 0 => 0
  | 1 => terminalWordSum f (fun τ μ v => nonbacktrackCollisionMatrix τ μ v) v
  | n+2 => firstTailWordSum f n (fun τ μ ν v => nonbacktrackFirstCollisionMatrix τ μ ν v) v

noncomputable def centeredBacktrackLevel {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  match s with
  | 0 => 0
  | 1 => terminalWordSum f (fun τ μ v => centeredBacktrackMatrix τ μ v) v
  | n+2 => firstTailWordSum f n (fun τ μ ν v => centeredBacktrackFirstMatrix τ μ ν v) v

noncomputable def normBacktrackLevel {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  match s with
  | 0 => 0
  | 1 => terminalWordSum f (fun τ μ _ => normBacktrackMatrix τ μ (d := d) (m := m)) v
  | n+2 => firstTailWordSum f n (fun τ μ ν v => normBacktrackFirstMatrix τ μ ν v) v

theorem horizontalCollisionLevel_eq_three_sectors {d m s : ℕ}
    (f : DerivationTree →₀ ℝ) (hs : 0< s) (v : Fin m → Fin d → ℝ) :
    horizontalCollisionLevel f s v = nonbacktrackingCollisionLevel f s v+
      centeredBacktrackLevel f s v+normBacktrackLevel f s v := by
  cases s with
  | zero => omega
  | succ s =>
    cases s with
    | zero =>
      rw [horizontalCollisionLevel_terminal]
      simp only [nonbacktrackingCollisionLevel,centeredBacktrackLevel,normBacktrackLevel]
      unfold terminalWordSum
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      dsimp only
      rw [collisionMatrix_eq_compensated_terminal _ _
        (by rw [Cactus.encode_squares]; exact DerivationTree.cost_pos t.val),smul_add,smul_add]
    | succ n =>
      rw [horizontalCollisionLevel_firstTail]
      simp only [nonbacktrackingCollisionLevel,centeredBacktrackLevel,normBacktrackLevel]
      unfold firstTailWordSum
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro tail _
      dsimp only
      rw [collisionMatrix_eq_compensated_first _ _ _
        (by rw [Cactus.encode_squares]; exact DerivationTree.cost_pos t.val),smul_add,smul_add]

/-- The exact finite norm correction is retained, rather than replaced by
its leading variance or discarded before taking the moment. -/
noncomputable def backtrackNormCorrection {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  normBacktrackLevel f s v-horizontalRecurrenceLevel f (s-1) v

theorem semicircleCollision_eq_three_sectors {d m s : ℕ}
    (f : DerivationTree →₀ ℝ) (hs : 0< s) (v : Fin m → Fin d → ℝ) :
    semicircleCollision f s v = nonbacktrackingCollisionLevel f s v+
      centeredBacktrackLevel f s v+backtrackNormCorrection f s v := by
  rw [semicircleCollision_eq_level_sub f hs,horizontalCollisionLevel_eq_three_sectors f hs]
  unfold backtrackNormCorrection
  abel

/-- All arities now expand into the three literal compensated sectors.
The Chebyshev multiplier remains attached to each complete original term. -/
theorem semicircleError_eq_compensated_sectors {d m j : ℕ}
    (f : DerivationTree →₀ ℝ) (hj : 0< j) (v : Fin m → Fin d → ℝ) :
    semicircleError f j v = ∑ s ∈ Finset.Ico 1 j,
      aeval (evaluate v f) (varianceChebyshev 1 (j-1-s))*
        (nonbacktrackingCollisionLevel f s v+centeredBacktrackLevel f s v+
          backtrackNormCorrection f s v) := by
  rw [semicircleError_eq_collision_sum f hj]
  apply Finset.sum_congr rfl
  intro s hs
  rw [semicircleCollision_eq_three_sectors f (by
    have hh := (Finset.mem_Ico.mp hs).1
    omega)]

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `space_support` -/

section

/-! # The actual source grammar of every horizontal-space coefficient

Membership in the span retains literal support in proper horizontal chains.
No coefficient decomposition cost is introduced by choosing a source shape.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalSpaceSupport
open Quantitative ProperRecursion

/-- A source shape is a literal ordered chain of at least two proper encoded
trees, rather than an assumed isomorphism or an arbitrary framed graph. -/
def ProperHorizontalShape (τ : FramedShape) : Prop :=
  ∃ j : ℕ,2 ≤ j ∧ ∃ ts : Fin j → DerivationTree,
    (∀ i,Cactus.Proper (ts i)) ∧ τ=FramedShape.chain (List.ofFn (fun i => Cactus.encode (ts i)))

/-- The original horizontal-space condition gives the actual source grammar
for each nonzero coefficient, preserving the original coefficient budget. -/
theorem horizontalSpace_support {H : FramedCombination} (hH : H ∈ horizontalSpace) :
    ∀ τ ∈ H.support,ProperHorizontalShape τ := by
  apply Submodule.span_induction (p := fun H _ => ∀ τ ∈ H.support,ProperHorizontalShape τ) ?_ ?_ ?_ ?_ hH
  · rintro H ⟨f,j,hf,hj,rfl⟩ τ hτ
    obtain ⟨children,he⟩ := properHorizontalChain_support_exists f j τ hτ
    exact ⟨j,hj,(fun i => (children i).val),(fun i => hf _ (children i).property),he.symm⟩
  · intro τ hτ
    simp only [Finsupp.support_zero,Finset.notMem_empty] at hτ
  · intro H G _ _ hH hG τ hτ
    by_cases h : τ ∈ H.support
    · exact hH τ h
    · apply hG τ
      by_contra hg
      apply Finsupp.mem_support_iff.mp hτ
      rw [Finsupp.add_apply,Finsupp.notMem_support_iff.mp h,Finsupp.notMem_support_iff.mp hg,add_zero]
  · intro c H _ hH τ hτ
    apply hH τ
    by_contra h
    apply Finsupp.mem_support_iff.mp hτ
    rw [Finsupp.smul_apply,Finsupp.notMem_support_iff.mp h,smul_zero]

/-- A supported horizontal source has a nonempty square set, independently
of its input radius and of any auxiliary inverse cap. -/
theorem ProperHorizontalShape.squares_pos {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    0 < τ.squares := by
  obtain ⟨j,hj,ts,_,rfl⟩ := hτ
  have hsum : 0 < ∑ i : Fin j,(ts i).cost := by
    apply Finset.sum_pos
    · intro i _
      exact (ts i).cost_pos
    · exact Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega : 0 < j))
  simpa only [FramedShape.chain_squares,List.map_ofFn,List.sum_ofFn,
    FramedShape.toShape_squares,Cactus.encode_squares,Function.comp_def] using hsum

end EllipsoidFitting.Graph.HorizontalSpaceSupport

end
