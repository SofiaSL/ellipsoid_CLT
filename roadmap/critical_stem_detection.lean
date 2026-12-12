import roadmap.critical_stem_depletion
import graph.lifted_inverse_energy_event

/-! # Detecting the contribution of the longest stem

On the chosen subsequence the column-label loss is larger than the proposed
radius. A normalized second trace bounds the squared operator norm from below
in the event comparison.
-/

open MeasureTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator ENNReal

namespace EllipsoidFitting.Roadmap.Backtrack

theorem normalized_trace_le_norm_sq {d : ℕ} (hd : 0 < d) (A : Mat d) :
    (A * Aᵀ).trace / (d : ℝ) ≤ ‖A‖^2 := by
  have hnorm : ‖A * Aᵀ‖ = ‖A‖^2 := by
    simpa only [Matrix.transpose_transpose,realMatrix_l2_opNorm_transpose] using
      realMatrix_l2_opNorm_transpose_mul_self Aᵀ
  apply (div_le_iff₀ (Nat.cast_pos.mpr hd : 0 < (d : ℝ))).mpr
  calc
    _ ≤ ∑ _ : Fin d, ‖A‖^2 := Finset.sum_le_sum (fun i _ =>
      (le_abs_self _).trans ((Graph.VerticalInverse.abs_entry_le_l2_opNorm (A*Aᵀ) i i).trans_eq hnorm))
    _ = _ := by simp [mul_comm]

theorem selected_column_loss {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) / (n : ℝ)^44 ≤ 1-Graph.finiteExtensionRatio (n^72) (2*n^18+1) (2*n^10) := by
  have hn' : 1 ≤ n := by omega
  have hp : 0 < n := by omega
  have hp' : 0 < (n : ℝ) := Nat.cast_pos.mpr hp
  have h18 : 1 ≤ n^18 := Nat.one_le_pow _ _ hp
  have h44 : 6 ≤ n^44 := by
    calc 6 ≤ 2^44 := by norm_num
         _ ≤ n^44 := Nat.pow_le_pow_left hn _
  have hab : (2*n^18+1)*(2*n^10) ≤ n^72 := by
    calc _ ≤ (3*n^18)*(2*n^10) := by gcongr; omega
         _ = n^28*6 := by ring
         _ ≤ n^28*n^44 := Nat.mul_le_mul_left _ h44
         _ = _ := (pow_add n 28 44).symm
  have ha : 2*n^18+1 ≤ n^72 := by
    have hb : 0 < 2*n^10 := Nat.mul_pos (by decide) (pow_pos hp _)
    exact (Nat.le_mul_of_pos_right _ hb).trans hab
  apply le_trans _ (extension_loss_lower (pow_pos hp _) ha hab)
  push_cast
  field_simp
  nlinarith only [show (0:ℝ) ≤ (n : ℝ)^54 by positivity]

theorem selected_radius_lt_half_loss {n : ℕ} (hn : 2 ≤ n) :
    1/(n : ℝ)^45/4 < (1-Graph.finiteExtensionRatio (n^72) (2*n^18+1) (2*n^10))/2 := by
  have h := selected_column_loss hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h' : 1/(n : ℝ)^45/4 < (2/(n : ℝ)^44)/2 := by
    rw [show (n : ℝ)^45 = (n : ℝ)^44*n by ring]
    field_simp
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hn']
  exact h'.trans_le (by linarith)

/-- Two real moments of the normalized squared Frobenius norm give a
positive lower bound on the probability of an operator-norm excess. -/
theorem norm_probability_of_trace_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} (hd : 0 < d) (B : Ω → Mat d)
    {ℓ A r : ℝ} (hℓ : 0 < ℓ) (hA : 0 < A) (hr : r < ℓ/2) :
    let Z := fun x => ((B x)*(B x)ᵀ).trace / (d : ℝ)
    Integrable Z μ → Integrable (fun x => (Z x)^2) μ →
    Measurable Z →
    ℓ^2/2 ≤ ∫ x, Z x ∂μ → (∫ x, (Z x)^2 ∂μ) ≤ 3*A*(ℓ^2)^2 →
    ENNReal.ofReal (1/(48*A)) ≤ μ {x | r < ‖B x‖} := by
  intro Z hi hi2 hme h1 h2
  apply (lower_tail_of_two_moments hme hi hi2 (sq_pos_of_pos hℓ) hA h1 h2).trans
  apply measure_mono
  intro x hx
  change ℓ^2/4 < Z x at hx
  change r < ‖B x‖
  have hnorm := normalized_trace_le_norm_sq hd (B x)
  change Z x ≤ ‖B x‖^2 at hnorm
  by_contra! hn
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hn.trans hr.le) 2
  nlinarith only [hsq,hx,hnorm]

end EllipsoidFitting.Roadmap.Backtrack
