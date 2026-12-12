import roadmap.critical_boundary_columns
import roadmap.critical_row_physical
import Mathlib.Algebra.Order.Chebyshev

/-! # Boundary columns of the full deleted-row Fourier coefficients

The two columns of total Hermite degree one determine the unordered matrix
entry of each surviving coefficient. This persists after arbitrary signed
tree and activation sums and after selecting the terms using a given row. -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ChainEnergy
open EllipsoidFitting.Graph Quantitative ProperRecursion BipartiteShape
open private Word frame regular from graph.polynomial.terminal_chain
variable {d m : ℕ}

/-- A nonzero coefficient in a deleted nonlinear entry identifies its two
boundary columns even after collecting all signed words and all modes. -/
theorem deletedEntryFourier_unit_columns (r : Fin (m+1)) (f : DerivationTree →₀ ℝ) (K : ℕ)
    (i j t : Fin d) (F : FourierIndex d (m+1)) (hF : deletedEntryFourier r f K i j F ≠ 0) :
    (∑ a, (F a t).val) = 1 ↔ t=i ∨ t=j := by
  by_contra hn
  apply hF
  simp only [deletedEntryFourier,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro l _
  split
  · rename_i hl
    rw [Finsupp.finsetSum_apply]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro a _
    simp only [Finsupp.smul_apply,smul_eq_mul]
    apply mul_eq_zero_of_right
    by_cases hh : ∃ k, F r k ≠ 0
    · simp only [Finsupp.filter_apply,ite_eq_left hh]
      by_contra hval
      exact hn (matrixFourier_unit_columns (frame a) (regular hl a) _ i j t F hval)
    · simp [hh]
  · simp


/-- Unequal unordered matrix entries have disjoint full-sample Fourier support. -/
theorem deletedEntryFourier_disjoint (r : Fin (m+1)) (f : DerivationTree →₀ ℝ) (K : ℕ)
    (i j a b : Fin d) (hn₁ : ¬(i=a ∧ j=b)) (hn₂ : ¬(i=b ∧ j=a)) (F : FourierIndex d (m+1)) :
    deletedEntryFourier r f K i j F * deletedEntryFourier r f K a b F = 0 := by
  by_cases h : deletedEntryFourier r f K i j F = 0
  · rw [h,zero_mul]
  · apply mul_eq_zero_of_right
    by_contra hh
    have he (t : Fin d) : t=i ∨ t=j ↔ t=a ∨ t=b :=
      (deletedEntryFourier_unit_columns r f K i j t F h).symm.trans
        (deletedEntryFourier_unit_columns r f K a b t F hh)
    grind [he i,he j,he a,he b]

/-- Under the original Gaussian sample, two entries of the deleted matrix
are orthogonal whenever their unordered pairs of column labels differ. -/
theorem deleted_matrix_entry_orthogonal (r : Fin (m+1)) (f : DerivationTree →₀ ℝ) (K : ℕ)
    (i j a b : Fin d) (hn₁ : ¬(i=a ∧ j=b)) (hn₂ : ¬(i=b ∧ j=a)) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let Δ := fun v : Fin (m+1) → Fin d → ℝ => evaluateFramed v H -
      evaluateFramed (RemainingScaffold.FreshQuadraticGate.deleteRow r v) H
    (∫ v, Δ v i j * Δ v a b ∂gaussianSample d (m+1)) = 0 := by
  dsimp only
  simp_rw [←deletedEntryFourier_eval r f K]
  rw [integral_fourierEval_mul]
  simp only [fourierPairing,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro F _
  rw [←mul_assoc, deletedEntryFourier_disjoint r f K i j a b hn₁ hn₂ F,zero_mul]


private theorem parseval_all (c : FourierIndex d m →₀ ℝ) :
    (∫ v, (fourierEval v c)^2 ∂gaussianSample d m) = ∑ G, (c G)^2 * fourierWeight G := by
  rw [integral_fourierEval_sq]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro G _ hG
  simp [Finsupp.notMem_support_iff.mp hG]

/-- At a fixed Fourier label only an entry and its transpose can appear.
There is no factor depending on the number of matrix entries. -/
theorem deleted_entry_support_card (r : Fin (m+1)) (f : DerivationTree →₀ ℝ) (K : ℕ)
    (F : FourierIndex d (m+1)) :
    (Finset.univ.filter fun p : Fin d × Fin d => deletedEntryFourier r f K p.1 p.2 F ≠ 0).card ≤ 2 := by
  let S := Finset.univ.filter fun p : Fin d × Fin d => deletedEntryFourier r f K p.1 p.2 F ≠ 0
  change S.card ≤ 2
  rcases S.eq_empty_or_nonempty with h|⟨p,hp⟩
  · simp [h]
  · have hsub : S ⊆ {p,p.swap} := by
      intro q hq
      have h₁ := (Finset.mem_filter.mp hp).2
      have h₂ := (Finset.mem_filter.mp hq).2
      by_contra hn
      have n₁ : ¬(p.1=q.1 ∧ p.2=q.2) := by
        rintro ⟨ha,hb⟩
        have he : q=p := (Prod.ext ha hb).symm
        simp [he] at hn
      have n₂ : ¬(p.1=q.2 ∧ p.2=q.1) := by
        rintro ⟨ha,hb⟩
        have he : q=p.swap := Prod.ext hb.symm ha.symm
        simp [he] at hn
      exact (mul_ne_zero h₁ h₂) (deletedEntryFourier_disjoint r f K _ _ _ _ n₁ n₂ F)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- For a deterministic receiver, the full Gaussian second moment has a
factor two from the two orientations of each unordered boundary pair. -/
theorem deleted_matrix_fixed_receiver (r : Fin (m+1)) (f : DerivationTree →₀ ℝ) (K : ℕ)
    (A : Mat d) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let Δ := fun v : Fin (m+1) → Fin d → ℝ => evaluateFramed v H -
      evaluateFramed (RemainingScaffold.FreshQuadraticGate.deleteRow r v) H
    (∫ v, (frobInner A (Δ v))^2 ∂gaussianSample d (m+1)) ≤
      2*∑ b : Fin d × Fin d, (A b.1 b.2)^2 * ∫ v, (Δ v b.1 b.2)^2 ∂gaussianSample d (m+1) := by
  intro H Δ
  let C := fun b : Fin d × Fin d => deletedEntryFourier r f K b.1 b.2
  let P := ∑ b : Fin d × Fin d, A b.1 b.2 • C b
  have hΔ (v) (b : Fin d × Fin d) : Δ v b.1 b.2 = fourierEval v (C b) :=
    (deletedEntryFourier_eval r f K v b.1 b.2).symm
  have hA (v) : frobInner A (Δ v) = fourierEval v P := by
    simp only [P,map_sum,map_smul,smul_eq_mul,←hΔ,Fintype.sum_prod_type,frobInner_eq_sum]
  simp_rw [hA,hΔ,parseval_all]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=(Finset.univ : Finset (Fin d × Fin d)))]
  apply Finset.sum_le_sum
  intro G _
  let S := Finset.univ.filter fun p : Fin d × Fin d => C p G ≠ 0
  let g := fun b : Fin d × Fin d => A b.1 b.2 * C b G
  have he : P G = ∑ b ∈ S, g b := by
    simp only [P,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b _ hb
    have hz : C b G = 0 := by simpa [S] using hb
    simp [g,hz]
  have hs : (S.card:ℝ) ≤ 2 := by exact_mod_cast deleted_entry_support_card r f K G
  have hg : (P G)^2 ≤ 2*∑ b, (g b)^2 := by
    rw [he]
    apply (sq_sum_le_card_mul_sum_sq (s:=S) (f:=g)).trans
    exact mul_le_mul hs (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have hw : 0 ≤ fourierWeight G := Finset.prod_nonneg fun _ _ =>
    Finset.prod_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (by positivity)
  apply (mul_le_mul_of_nonneg_right hg hw).trans_eq
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [g]
  ring

end EllipsoidFitting.Roadmap.ChainEnergy
