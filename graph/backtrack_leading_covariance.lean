import graph.semicircle.recurrence
import graph.horizontal.norm_deficit
import graph.horizontal.terminal_norm
import graph.hermite_geometry
import graph.truncation_variance

/-!
# Backtrack leading covariance

This module collects the following parts, each in its own section:

- `symmetric_centering_trace_bound`: Centering a symmetric matrix trace moment
- `backtrack_leading_covariance`: Exact covariance normalization of the backtrack norm sectors
-/

/-! ## `symmetric_centering_trace_bound` -/

section

/-!
# Centering a symmetric matrix trace moment

The Euclidean operator norm is bounded by an even trace moment. This gives
a dimension-explicit bound after subtracting a deterministic symmetric
matrix. The additional dimension factor will be absorbed at logarithmic
trace order; no graph or collision estimate is assumed here.
-/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem symmetric_trace_even_le_norm {d : ℕ} {A : Mat d}
    (hA : A.IsSymm) (q : ℕ) :
    (A^(2*q)).trace ≤ (d : ℝ)*‖A‖^(2*q) := by
  by_cases hd : d = 0
  · subst d
    simp [Matrix.trace]
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
  have hH := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [trace_pow_eq_sum_eigenvalues hH]
  calc
    _ ≤ ∑ _i : Fin d, ‖A‖^(2*q) := by
      apply Finset.sum_le_sum
      intro i _
      have he : |hH.eigenvalues i| ≤ ‖A‖ := by
        simpa only [Real.norm_eq_abs] using
          spectrum.norm_le_norm_of_mem (hH.eigenvalues_mem_spectrum_real i)
      rw [← (even_two_mul q).pow_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) he _
    _ = _ := by simp

theorem norm_even_le_symmetric_trace {d q : ℕ} {A : Mat d}
    (hA : A.IsSymm) (hq : 0 < q) :
    ‖A‖^(2*q) ≤ (A^(2*q)).trace := by
  by_cases hd : d = 0
  · subst d
    have hzero : A = 0 := Subsingleton.elim _ _
    simp [hzero,show 2*q ≠ 0 by omega]
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
  have hH := Matrix.isHermitian_iff_isSymm.mpr hA
  obtain ⟨⟨x,hx,hxn⟩,_⟩ :=
    IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) A hH.isSelfAdjoint
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i,rfl⟩ := hx
  rw [trace_pow_eq_sum_eigenvalues hH,← hxn]
  change ‖hH.eigenvalues i‖^(2*q) ≤ _
  rw [Real.norm_eq_abs,(even_two_mul q).pow_abs]
  exact Finset.single_le_sum (fun j _ => (even_two_mul q).pow_nonneg _) (Finset.mem_univ i)

theorem symmetric_trace_sub_even_le {d q : ℕ} {A B : Mat d} {b : ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hq : 0 < q) (hb : ‖B‖ ≤ b) :
    ((A-B)^(2*q)).trace ≤
      (d : ℝ)*(2 : ℝ)^(2*q)*((A^(2*q)).trace+b^(2*q)) := by
  have hb0 : 0 ≤ b := (norm_nonneg B).trans hb
  have hsum0 : 0 ≤ ‖A‖^(2*q)+‖B‖^(2*q) := by positivity
  calc
    _ ≤ (d : ℝ)*‖A-B‖^(2*q) := symmetric_trace_even_le_norm (hA.sub hB) q
    _ ≤ (d : ℝ)*(‖A‖+‖B‖)^(2*q) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _) (Nat.cast_nonneg d)
    _ ≤ (d : ℝ)*((2 : ℝ)^(2*q-1)*(‖A‖^(2*q)+‖B‖^(2*q))) :=
      mul_le_mul_of_nonneg_left (add_pow_le (norm_nonneg A) (norm_nonneg B) _) (Nat.cast_nonneg d)
    _ ≤ (d : ℝ)*((2 : ℝ)^(2*q)*((A^(2*q)).trace+b^(2*q))) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
        (add_le_add (norm_even_le_symmetric_trace hA hq)
          (pow_le_pow_left₀ (norm_nonneg B) hb _)) hsum0 (by positivity)
    _ = _ := by ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `backtrack_leading_covariance` -/

section

/-!
# Exact covariance normalization of the backtrack norm sectors

Boundary reversal contributes the actual graph-isomorphism multiplicity.
The power-label coefficient is exactly the leading covariance, and the
finite coefficient retains its actual extension ratio.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape Quantitative

private def isoTargetEquiv {τ σ υ : BipartiteShape} (e : Iso σ υ) :
    Iso τ σ ≃ Iso τ υ where
  toFun f := f.trans e
  invFun f := f.trans e.symm
  left_inv f := by
    apply Iso.ext <;> apply Equiv.ext <;> intro x <;> simp [Iso.trans,Iso.symm]
  right_inv f := by
    apply Iso.ext <;> apply Equiv.ext <;> intro x <;> simp [Iso.trans,Iso.symm]

theorem card_reversed_encode (t u : DerivationTree) :
    Fintype.card (Iso (Cactus.encode t).toShape.transpose (Cactus.encode u).toShape) =
      Fintype.card (Iso (Cactus.encode u).toShape (Cactus.encode t).toShape) := by
  rw [Iso.card_comm]
  exact (Fintype.card_congr (isoTargetEquiv
    ((Cactus.encode t).transposeIso (Cactus.encode_boundarySymmetric t)))).symm

theorem encode_norm_mul_backtrackPower (t : DerivationTree) {d m : ℕ}
    (hd : 0 < d) {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) :
    (Cactus.encode t).toShape.hermiteNorm d*backtrackPowerFactor (Cactus.encode t) d m =
      (2:ℝ)^t.leafCount*(γ/2)^t.cost := by
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  calc
    _ = ((m:ℝ)^t.cost*(d:ℝ)^(2*t.cost+1)*
        (Cactus.encode t).toShape.hermiteNorm d)/(d:ℝ) := by
      unfold backtrackPowerFactor
      rw [FramedShape.toShape_squares,Cactus.encode_squares,Cactus.encode_circles,Nat.add_sub_cancel,pow_succ]
      field_simp [hdR]
    _ = _ := Cactus.encode_leading_normalization_aspect t d m hd hcal

/-- Both the reversal multiplicity and the exact Hermite norm are included
in the leading covariance coefficient. -/
theorem backtrack_power_coefficient_eq_covariance (t u : DerivationTree) {d m : ℕ}
    (hd : 0 < d) {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) :
    (Fintype.card (Iso (Cactus.encode t).toShape.transpose (Cactus.encode u).toShape):ℝ)*
      (Cactus.encode u).toShape.hermiteNorm d*backtrackPowerFactor (Cactus.encode u) d m =
      Cactus.leadingCovariance γ t u := by
  rw [card_reversed_encode,mul_assoc,encode_norm_mul_backtrackPower u hd hcal]
  simpa only [Cactus.leadingCovariance,mul_assoc] using (Cactus.leadingCovariance_symm γ u t)

/-- The actual tail matrix is retained after covariance normalization. -/
theorem normBacktrackFirstMatrix_encode (t u : DerivationTree) (ν : FramedShape)
    {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {γ : ℝ}
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (v : Fin m → Fin d → ℝ) :
    normBacktrackFirstMatrix (Cactus.encode t) (Cactus.encode u) ν v =
      (Cactus.leadingCovariance γ t u*backtrackExtensionRatio (Cactus.encode u) ν d m) •
        ν.toShape.matrix v := by
  rw [normBacktrackFirstMatrix_eq,backtrackExtensionFactor_eq_power_mul_ratio _ _ hd hm]
  rw [← mul_assoc,backtrack_power_coefficient_eq_covariance t u hd hcal]

noncomputable def terminalBacktrackRatio (μ : FramedShape) (d m : ℕ) : ℝ :=
  finiteExtensionRatio m 0 μ.toShape.squares*
    finiteExtensionRatio d 1 (μ.toShape.circles-1)

theorem terminalBacktrackFactor_encode (t u : DerivationTree) {d m : ℕ}
    (hd : 0 < d) (hm : 0 < m) {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) :
    terminalBacktrackFactor (Cactus.encode t) (Cactus.encode u) d m =
      Cactus.leadingCovariance γ t u*terminalBacktrackRatio (Cactus.encode u) d m := by
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← backtrack_power_coefficient_eq_covariance t u hd hcal]
  unfold terminalBacktrackFactor terminalBacktrackRatio finiteExtensionRatio backtrackPowerFactor
  simp only [Nat.sub_zero]
  field_simp [hdR,hmR]

end EllipsoidFitting.Graph.HorizontalJoin

end
