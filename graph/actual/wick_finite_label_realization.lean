import graph.positive.rank_one_inverse_error
import graph.greedy.actual_terminal_mass
import graph.oriented.supported_word_equiv
import graph.horizontal.varying_chain_moment_domination
import graph.core.prefix_supported_streams

/-!
# Wick finite label realization

This module collects the following parts, each in its own section:

- `deficit_terminal_transfer`: Actual terminal-core bounds propagate to the original deficit coefficient sum
- `collision_level_product`: Actual signed collision-level products retain their native word expansion
- `wick_finite_label_realization`: A nonzero true Wick label factor has an actual finite labeling
-/

/-! ## `deficit_terminal_transfer` -/

section

/-!
# Actual terminal-core bounds propagate to the original deficit coefficient sum

The original sparse full step word is counted once. Every deleted actual
peak contracts to variance within the same deficit fiber; there is no new
word or position label at a recursive node.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

/-- The displayed terminal premise concerns precisely stopped actual
pattern codes. The full nonzero original-pattern coefficient sum, including
all removed peaks, follows with only its original sparse-word factor. -/
theorem actualDeficitCoefficientSum_le_of_terminal_bounds
    {d m k δ : ℕ} (hd : 0 < d) (hk : 0 < k) (hδ : 0 < δ)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t, 0 ≤ f t) {γ L s : ℝ}
    (hγ : (m : ℝ)/(d : ℝ)^2 = γ/2) (hL : 0 ≤ L) (hs : 0 ≤ s)
    (hV : leadingVariance γ f ≤ s^2)
    (hterminal : ∀ n : ℕ, n+3 ≤ k → ∀ word : Fin (n+3) → Bool × Bool,
      greedyFRPeak word = none →
      weightedGreedyDeficitMass d m (fun t : f.support => t.val) (fun t => f t.val)
        (n+3) word (δ : ℤ) ≤ L*s^(n+3)) :
    actualDeficitCoefficientSum f d m k δ ≤
      (2 : ℝ)^k*(k+1 : ℝ)^(2*δ)*L*s^k := by
  have hratio : 0 ≤ (m : ℝ)/(d : ℝ)^2 := by positivity
  have hγ0 : 0 ≤ γ := by rw [hγ] at hratio; linarith
  have hfamily : familyLeadingVariance γ (fun t : f.support => t.val) (fun t => f t.val) =
      leadingVariance γ f := familyLeadingVariance_support γ f
  have hV0 : 0 ≤ familyLeadingVariance γ (fun t : f.support => t.val) (fun t => f t.val) := by
    rw [hfamily]
    exact leadingVariance_nonneg hγ0 f
  have hVs : familyLeadingVariance γ (fun t : f.support => t.val) (fun t => f t.val) ≤ s^2 := by
    rwa [hfamily]
  have hterm (word : Fin k → Bool × Bool) :
      weightedGreedyDeficitMass d m (fun t : f.support => t.val) (fun t => |f t.val|)
        k word (δ : ℤ) ≤ L*s^k := by
    simp_rw [abs_of_nonneg (hf _)]
    exact weightedGreedyDeficitMass_le_of_terminal_bounds d m k
      (fun t : f.support => t.val) (fun t => f t.val) (by exact_mod_cast hδ)
      hL hs hγ hV0 hVs hterminal k hk le_rfl word
  have hcard : ((sparseFRWords k δ).card : ℝ) ≤ (2 : ℝ)^k*(k+1 : ℝ)^(2*δ) := by
    exact_mod_cast sparseFRWords_card_le k δ
  calc
    _ ≤ ∑ word ∈ sparseFRWords k δ,
        weightedGreedyDeficitMass d m (fun t : f.support => t.val) (fun t => |f t.val|)
          k word (δ : ℤ) := actualDeficitCoefficientSum_le_sparse_words hd f k δ
    _ ≤ ∑ _word ∈ sparseFRWords k δ, L*s^k := Finset.sum_le_sum (fun word _ => hterm word)
    _ = ((sparseFRWords k δ).card : ℝ)*(L*s^k) := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((2 : ℝ)^k*(k+1 : ℝ)^(2*δ))*(L*s^k) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hL (pow_nonneg hs _))
    _ = _ := by ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `collision_level_product` -/

section

/-! # Actual signed collision-level products retain their native word expansion -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision
open Quantitative HorizontalChainMoments
open _root_.EllipsoidFitting.Graph.HorizontalJoin

 theorem orientedMatrix_smul {d : ℕ} (A : Mat d) (a : ℝ) (flip : Bool) :
    orientedMatrix (a • A) flip = a • orientedMatrix A flip := by
  cases flip <;> simp only [orientedMatrix,Bool.false_eq_true,ite_true,ite_false,Matrix.transpose_smul]

 theorem orientedMatrix_sum {ι : Type*} {d : ℕ} (s : Finset ι) (A : ι → Mat d) (flip : Bool) :
    orientedMatrix (∑ i ∈ s,A i) flip = ∑ i ∈ s,orientedMatrix (A i) flip := by
  cases flip <;> simp only [orientedMatrix,Bool.false_eq_true,ite_true,ite_false,Matrix.transpose_sum]

 theorem native_oriented_sector_isPolyFn {c n d m : ℕ}
    (word : Fin c → Fin (n+2) → DerivationTree) (centered flip : Fin c → Bool)
    (a : Fin c) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      orientedMatrix (headCollisionSectorMatrix (Cactus.encode (word a 0))
        (fun b => Cactus.encode (word a b.succ)) (centered a) v) (flip a) i j) := by
  cases hf : flip a <;> simp only [orientedMatrix,Bool.false_eq_true,ite_true,ite_false,Matrix.transpose_apply]
  · exact encoded_headCollisionSectorMatrix_isPolyFn _ _ _ _ _
  · exact encoded_headCollisionSectorMatrix_isPolyFn _ _ _ _ _

/-- The signed supported word coefficient is kept intact until all actual
native sector products have been integrated. -/
theorem integral_trace_randomCollisionLevel_product {c n d m : ℕ}
    (f : DerivationTree →₀ ℝ) (centered flip : Fin c → Bool) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun i : Fin c => orientedMatrix (randomCollisionLevel f n (centered i) v) (flip i))).prod.trace
        ∂gaussianSample d m) =
      ∑ word : Fin c → Fin (n+2) → f.support,
        (∏ i,∏ j,f (word i j).val) *
          (∫ v : Fin m → Fin d → ℝ,
            (List.ofFn (fun i : Fin c => orientedMatrix
              (headCollisionSectorMatrix (Cactus.encode (word i 0).val)
                (fun a => Cactus.encode (word i a.succ).val) (centered i) v) (flip i))).prod.trace
              ∂gaussianSample d m) := by
  have hexp (v : Fin m → Fin d → ℝ) :
      (List.ofFn (fun i : Fin c => orientedMatrix (randomCollisionLevel f n (centered i) v) (flip i))).prod.trace =
      ∑ word : Fin c → Fin (n+2) → f.support,
        (∏ i,∏ j,f (word i j).val) *
          (List.ofFn (fun i : Fin c => orientedMatrix
            (headCollisionSectorMatrix (Cactus.encode (word i 0).val)
              (fun a => Cactus.encode (word i a.succ).val) (centered i) v) (flip i))).prod.trace := by
    simp_rw [randomCollisionLevel_eq_supported_words,orientedMatrix_sum,orientedMatrix_smul]
    rw [matrixProduct_sum,Matrix.trace_sum]
    simp only [matrixProduct_smul,Matrix.trace_smul,smul_eq_mul]
  simp_rw [hexp]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro word _
    exact integral_const_mul _ _
  · intro word _
    exact ((matrixProduct_trace_isPolyFn _
      (native_oriented_sector_isPolyFn (fun i j => (word i j).val) centered flip)).integrable).const_mul _

end EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision

end

/-! ## `wick_finite_label_realization` -/

section

/-! # A nonzero true Wick label factor has an actual finite labeling -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- The exact descending factorials construct the actual label pools.
Patterns with too many classes contribute zero and require no geometry. -/
theorem exists_actual_labeling_of_wick_label_factor_ne_zero {k d m : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (h : actualWickLabelFactor ts d m p ≠ 0) :
    ∃ l : TraceOccurrenceLabeling (Shapes ts) d m,l.pattern=p := by
  classical
  unfold actualWickLabelFactor at h
  have hab := (mul_ne_zero_iff.mp h).1
  have hsR := (mul_ne_zero_iff.mp hab).1
  have hcR := (mul_ne_zero_iff.mp hab).2
  have hsN : m.descFactorial (Nat.card (Quotient p.square)) ≠ 0 := by exact_mod_cast hsR
  have hcN : d.descFactorial (Nat.card (Quotient p.circle)) ≠ 0 := by exact_mod_cast hcR
  let : Fintype (Quotient p.square) := Fintype.ofFinite _
  let : Fintype (Quotient p.circle) := Fintype.ofFinite _
  let : Fintype (Quotient p.square ↪ Fin m) := Fintype.ofFinite _
  let : Fintype (Quotient p.circle ↪ Fin d) := Fintype.ofFinite _
  have hs : Fintype.card (Quotient p.square ↪ Fin m) ≠ 0 := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin]
    simpa only [Nat.card_eq_fintype_card] using hsN
  have hc : Fintype.card (Quotient p.circle ↪ Fin d) ≠ 0 := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin]
    simpa only [Nat.card_eq_fintype_card] using hcN
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hs)
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hc)
  exact ⟨p.ofClassLabels s c,p.ofClassLabels_pattern s c⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
