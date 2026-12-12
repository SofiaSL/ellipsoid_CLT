import graph.gaussian.row_labels
import roadmap.critical_row_fourier
import graph.horizontal.scaling

/-! # The change in the horizontal activation after deleting one actual row

Exactly the injective graph labelings that use the row contribute to
the difference. On freezing the remaining rows, their signed coefficients
give the conditional second moment against an arbitrary fixed receiver. -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ChainEnergy
open EllipsoidFitting.Graph Quantitative ProperRecursion BipartiteShape
  RemainingScaffold.FreshQuadraticGate OriginalEstimatesProof
open private Word frame parts from graph.polynomial.terminal_chain
variable {d m : ℕ}

private theorem sum_avoid_row {k m : ℕ} (r : Fin (m+1))
    (f : (Fin k ↪ Fin (m+1)) → ℝ) :
    (∑ s : Fin k ↪ Fin m, f (s.trans r.succAboveEmb)) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin k ↪ Fin (m+1) => r ∉ Set.range s), f s := by
  let b (i : Fin (m+1)) := decide (i = r)
  have hb (i : Fin (m+1)) : b i = false ↔ i ∈ Set.range r.succAboveEmb := by
    change decide (i = r) = false ↔ i ∈ Set.range r.succAbove
    simp
  calc
    _ = ∑ s : {s : Fin k ↪ Fin (m+1) // ∀ i, b (s i) = false}, f s.val := by
      apply Fintype.sum_equiv (passiveEmbeddingEquiv r.succAboveEmb b hb)
      intro s
      rfl
    _ = _ := by
      symm
      apply Finset.sum_subtype
      intro s
      simp [b,Set.mem_range]

private theorem placed_hits_row {d m : ℕ} (τ : BipartiteShape) (ht : ∀ a b, τ.index a b ≤ 2)
    (hr : ∀ a, ∃ b, τ.index a b ≠ 0)
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) (r : Fin m) :
    (∃ j, τ.placedIndex ht s c r j ≠ 0) ↔ r ∈ Set.range s := by
  constructor
  · rintro ⟨j,hj⟩
    by_contra h
    exact hj (τ.placedIndex_eq_zero_of_not_mem_squareRange ht s c h j)
  · rintro ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := hr a
    exact ⟨c b,by rw [placedIndex_apply]; exact fun he => hb (congrArg Fin.val he)⟩

private noncomputable def pinFourier {d m : ℕ} (r : Fin m) :
    (FourierIndex d m →₀ ℝ) →+ FourierIndex d m →₀ ℝ :=
  Finsupp.filterAddHom (fun F => ∃ k, F r k ≠ 0)

/-- The physical row-deletion difference is the part of the Hermite expansion
whose positive-degree support meets that row. -/
theorem matrix_sub_deleteRow_entry {d m : ℕ} (r : Fin (m+1))
    (τ : BipartiteShape) (ht : ∀ a b, τ.index a b ≤ 2) (hr : ∀ a, ∃ b, τ.index a b ≠ 0)
    (v : Fin (m+1) → Fin d → ℝ) (i j : Fin d) :
    τ.matrix v i j - τ.matrix (deleteRow r v) i j =
      fourierEval v ((τ.matrixFourier ht i j).filter (fun F => ∃ k, F r k ≠ 0)) := by
  let f (s : Fin τ.squares ↪ Fin (m+1)) := ∑ c : Fin τ.circles ↪ Fin d,
    if c τ.left = i ∧ c τ.right = j then τ.labelingWeight v s c else 0
  have hdel : τ.matrix (deleteRow r v) i j =
      ∑ s ∈ Finset.univ.filter (fun s : Fin τ.squares ↪ Fin (m+1) => r ∉ Set.range s), f s :=
    sum_avoid_row r f
  change (∑ s, f s) - τ.matrix (deleteRow r v) i j =
    fourierEval v (pinFourier r (τ.matrixFourier ht i j))
  rw [hdel,Finset.sum_filter,←Finset.sum_sub_distrib]
  simp only [matrixFourier,map_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : r ∈ Set.range s
  · simp only [hs,not_true_eq_false,ite_false,sub_zero]
    apply Finset.sum_congr rfl
    intro c _
    have hh := (placed_hits_row τ ht hr s c r).2 hs
    by_cases hc : c τ.left = i ∧ c τ.right = j
    · simp only [hc,and_self,ite_true]
      change _ = fourierEval v ((Finsupp.single _ (1:ℝ)).filter _)
      rw [Finsupp.filter_single_of_pos (fun F : FourierIndex d (m+1) => ∃ k, F r k ≠ 0) hh]
      simpa only [fourierEval,Finsupp.linearCombination_single,one_smul] using
        τ.labelingWeight_eq_coordinateHermite ht v s c
    · simp [hc]
  · simp only [hs,not_false_eq_true,ite_true,sub_self]
    symm
    apply Finset.sum_eq_zero
    intro c _
    have hh := (placed_hits_row τ ht hr s c r).not.mpr hs
    by_cases hc : c τ.left = i ∧ c τ.right = j
    · simp only [hc,and_self,ite_true]
      change fourierEval v ((Finsupp.single _ (1:ℝ)).filter _) = 0
      rw [Finsupp.filter_single_of_neg (fun F : FourierIndex d (m+1) => ∃ k, F r k ≠ 0) hh,map_zero]
    · simp [hc]

theorem deletedEntryFourier_eval (r : Fin (m+1)) (f : DerivationTree →₀ ℝ)
    (K : ℕ) (v : Fin (m+1) → Fin d → ℝ) (i j : Fin d) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    fourierEval v (deletedEntryFourier r f K i j) =
      (evaluateFramed v H - evaluateFramed (deleteRow r v) H) i j := by
  dsimp only
  rw [evaluate_properHorizontalPolynomial, evaluate_properHorizontalPolynomial, ← Finset.sum_sub_distrib]
  simp only [deletedEntryFourier, map_sum, map_smul, Matrix.sum_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l hl
  have hp : 0 < l.val := by have := (Finset.mem_filter.mp hl).2; omega
  rw [dite_eq_left hp, ← smul_sub]
  simp only [properHorizontalChain, evaluateFramed, map_sum, Finsupp.linearCombination_single,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_sub, map_smul, smul_eq_mul]
  congr 1
  exact (matrix_sub_deleteRow_entry r (frame a).toShape (TerminalChain.word_fourier_geometry hp a).1
    (TerminalChain.word_fourier_geometry hp a).2.1 v i j).symm

theorem alignment_eval (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (A : Mat d) (x : Fin 1 → Fin d → ℝ) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    frobInner A (evaluateFramed (r.insertNth (x 0) v) H - evaluateFramed v H) =
      fourierEval x (alignmentCoefficients r v f K A) := by
  intro H
  have hdel : deleteRow r (r.insertNth (x 0) v) = v := by
    funext j
    exact Fin.insertNth_apply_succAbove r _ _ j
  simp only [alignmentCoefficients, map_sum, map_smul, smul_eq_mul,
    ← fourierEval_insert_row, deletedEntryFourier_eval, hdel, H, frobInner_eq_sum]

/-- Conditional second moment of the alignment under the original Gaussian
point law, for any fixed deleted-sample receiver. -/
theorem row_alignment_parseval (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (A : Mat d) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let c := alignmentCoefficients r v f K A
    (∫ x, (frobInner A (evaluateFramed (r.insertNth x v) H - evaluateFramed v H))^2
      ∂gaussianPoint d) = ∑ F ∈ c.support, (c F)^2 * fourierWeight F := by
  intro H c
  rw [← (measurePreserving_funUnique (gaussianPoint d) (Fin 1)).integral_comp']
  change (∫ x : Fin 1 → Fin d → ℝ, (frobInner A
    (evaluateFramed (r.insertNth (x 0) v) H - evaluateFramed v H))^2 ∂gaussianSample d 1) = _
  have hex (x : Fin 1 → Fin d → ℝ) :
      frobInner A (evaluateFramed (r.insertNth (x 0) v) H - evaluateFramed v H) = fourierEval x c :=
    alignment_eval r v f K A x
  simp_rw [hex]
  exact integral_fourierEval_sq c

end EllipsoidFitting.Roadmap.ChainEnergy
