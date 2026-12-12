import graph.lifted_inverse_energy_event
import Mathlib.MeasureTheory.Measure.Real

open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph

/-- Coupling each matrix in a finite signed trace sum in operator norm
controls the clipped second moment of the whole difference. The weights
enter through their absolute sum on the good event. On its complement
only the clipping level and the sum of the marginal probabilities enter. -/
theorem signed_trace_coupling {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} (J : Finset ι) (a : ι → ℝ)
    (A B : ι → Ω → Mat d) {r p cap : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p)
    (tail : ∀ j ∈ J, μ {x | r < ‖A j x - B j x‖} ≤ ENNReal.ofReal p) :
    (∫ x, min ((∑ j ∈ J, a j * ((A j x).trace - (B j x).trace))^2) (cap^2) ∂μ) ≤
      (((∑ j ∈ J, |a j|) * (d:ℝ)) * r)^2 + cap^2 * (J.card * p) := by
  classical
  let X (x : Ω) := ∑ j ∈ J, a j * ((A j x).trace - (B j x).trace)
  let bad (j : ι) := {x | r < ‖A j x - B j x‖}
  let V := ⋃ j ∈ J, bad j
  let E := toMeasurable μ V
  let R := ((∑ j ∈ J, |a j|) * (d:ℝ)) * r
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hm : MeasurableSet E := measurableSet_toMeasurable ..
  have hV : μ.real E ≤ J.card * p := by
    change (μ (toMeasurable μ V)).toReal ≤ _
    rw [measure_toMeasurable]
    apply (measureReal_biUnion_finset_le (μ:=μ) J bad).trans
    have hterm (j : ι) (hj : j∈J) : μ.real (bad j) ≤ p :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (tail j hj)).trans_eq (ENNReal.toReal_ofReal hp)
    exact (Finset.sum_le_sum hterm).trans_eq (by simp)
  have hgood (x : Ω) (hx : x ∉ E) : |X x| ≤ R := by
    have h (j : ι) (hj : j ∈ J) : ‖A j x - B j x‖ ≤ r := by
      apply le_of_not_gt
      intro hbad
      apply hx (subset_toMeasurable μ V ?_)
      exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,hbad⟩⟩
    have ht (j : ι) (hj : j ∈ J) : |(A j x).trace - (B j x).trace| ≤ (d:ℝ)*r := by
      rw [←Matrix.trace_sub]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
        (VerticalInverse.abs_entry_le_l2_opNorm (A j x-B j x) i i).trans (h j hj))).trans_eq (by simp)
    apply (Finset.abs_sum_le_sum_abs ..).trans
    simp only [abs_mul]
    exact (Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (ht j hj) (abs_nonneg _))).trans_eq
      (by rw [←Finset.sum_mul]; ring)
  let H := E.indicator (fun _ : Ω => cap^2)
  have hH : Integrable H μ := (integrable_const (cap^2)).indicator hm
  have hpt (x : Ω) : min ((X x)^2) (cap^2) ≤ R^2+H x := by
    by_cases hx : x∈E
    · simpa only [H,Set.indicator_of_mem hx] using (min_le_right ((X x)^2) (cap^2)).trans
        (le_add_of_nonneg_left (sq_nonneg R))
    · rw [show H x=0 from Set.indicator_of_notMem hx _,add_zero]
      have hs := pow_le_pow_left₀ (abs_nonneg (X x)) (hgood x hx) 2
      exact (min_le_left ..).trans (by simpa only [sq_abs] using hs)
  apply (integral_mono_of_nonneg (ae_of_all μ fun _ => le_min (sq_nonneg _) (sq_nonneg _))
    ((integrable_const (R^2)).add hH) (ae_of_all μ hpt)).trans
  change (∫ x, R^2 + E.indicator (fun _ => cap^2) x ∂μ) ≤ _
  rw [integral_add (integrable_const _) hH,integral_const,integral_indicator hm,setIntegral_const]
  simp only [probReal_univ,smul_eq_mul,one_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hV (sq_nonneg cap)).trans_eq (mul_comm ..))

end EllipsoidFitting.Roadmap.CriticalGram
