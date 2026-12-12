import roadmap.critical_vertical_tasks

/-! # Two-sided fluctuations of inverse angular Gram entries

The leave-one-out formula identifies each inverse diagonal with the reciprocal
of one angular distance. Simultaneous distance control gives the trace estimate. -/

open Filter Topology MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators InnerProductSpace Classical ENNReal
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph RemainingScaffold
open private independent_removeNth from proof.polynomial.dual.inverse_trace

/-- Every diagonal entry of the inverse normalized Gram matrix is at
most six on one event of exponentially high probability. -/
theorem simultaneous_inverse_gram_diagonal_tail {d : ℕ} (h16 : 16 ≤ d) :
    ∀ n : ℕ, 3*n ≤ d^2 →
      (gaussianSample d (n+1)).real {v | ∃ i : Fin (n+1),
          6 < (gramMatrix (unitRows v))⁻¹ i i} ≤
        (n+1:ℕ) * (4 * Real.exp (-(d:ℝ)/(93312*Real.pi^2))) := by
  have htail := simultaneous_rowDistanceToSampleSq_lower_tail h16
  intro n hn
  apply (measureReal_mono _).trans (htail n hn)
  rintro v ⟨i, hi⟩
  by_cases hf : IsUnit (gramMatrix (unitRows v)).det
  · refine ⟨i, ?_⟩
    have hw := independent_removeNth v i hf
    have h := inverse_gram_diagonal_mul_deleted_energy i (unitRows v) hf
    let D := rowDistanceToSampleSq (i.removeNth v) (v i)
    have hrecip : (gramMatrix (unitRows v))⁻¹ i i * D = 1 := by
      have hr : FreshQuadraticGate.deleteRow i (unitRows v) = unitRows (i.removeNth v) := rfl
      have hg : unitRows v i = unitDir (v i) := rfl
      simpa only [D, rowDistanceToSampleSq, ite_eq_left hw, hr, hg] using h
    change D ≤ 1/6
    by_contra! hd
    have hstrict := mul_lt_mul_of_pos_right hi (lt_trans (by norm_num : (0:ℝ)<1/6) hd)
    linarith only [hstrict, hd, hrecip]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hf] at hi
    norm_num at hi

end EllipsoidFitting.Roadmap.VerticalPolynomial

namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph RemainingScaffold CompressedLiftGram

open private independent_removeNth from proof.polynomial.dual.inverse_trace
private theorem inverse_schur_error {I D a b : ℝ} (ha : 1/3 ≤ a)
    (hba : b ≤ 1/6) (hD : |D-a| ≤ b) (hID : I*D=1) : |I-a⁻¹| ≤ 18*b := by
  have hl := (abs_le.mp hD).1
  have hd : 1/6 ≤ D := by linarith
  have hda : 1/18 ≤ D*a := by
    have h := mul_le_mul hd ha (by norm_num : 0 ≤ (1/3:ℝ)) (by linarith : 0 ≤ D)
    linarith only [h]
  have ha' : 0 < a := by linarith
  have hp : 0 < D*a := by linarith
  have he : (I-a⁻¹)*(D*a) = a-D := by
    calc
      _ = (I*D)*a - D*(a⁻¹*a) := by ring
      _ = a-D := by rw [hID,inv_mul_cancel₀ ha'.ne']; ring
  have herr : |I-a⁻¹| * (D*a) = |D-a| := by
    rw [← abs_of_pos hp, ← abs_mul, he, abs_sub_comm]
  have hmul := mul_le_mul_of_nonneg_left hda (abs_nonneg (I-a⁻¹))
  linarith only [hmul,herr,hD]

/-- Uniform two-sided fluctuations of the inverse Gram diagonal entries at
both critical sample counts. The error separates the spherical concentration
radius from a deterministic bias at most one over the shifted dimension. -/
theorem simultaneous_inverse_gram_diagonal_centered_tail {d n : ℕ} (h16 : 16 ≤ d)
    (hn : 3*n ≤ d^2) {t : ℝ} (ht : 0 ≤ t) (ht' : t+1/((d:ℝ)+2) ≤ 1/6) :
    let a := 1-2*(n:ℝ)/((d:ℝ)*(d+2))
    (gaussianSample d (n+1)).real {v | ∃ i : Fin (n+1), 18*(t+1/((d:ℝ)+2)) <
      |(gramMatrix (unitRows v))⁻¹ i i-a⁻¹|} ≤
      (n+1:ℕ)*(4*Real.exp (-(d:ℝ)*t^2/(2592*Real.pi^2))) := by
  intro a
  have hd' : (0:ℝ)< d := by exact_mod_cast (show 0< d by omega)
  have hcap : n+1 ≤ d*(d+1)/2 := (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr (by nlinarith)
  have ha : 1/3 ≤ a := by
    have hn' : 3*(n:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hn
    have hratio : 2*(n:ℝ)/((d:ℝ)*(d+2)) ≤ 2/3 :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hn',hd'])
    dsimp only [a]
    linarith
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans
    (simultaneous_rowDistanceToSampleSq_deterministic_center_tail h16
      (show n ≤ d*(d+1)/2 by omega) ht)
  filter_upwards [ae_unitRows_gram_isUnit hcap] with v hv
  rintro ⟨i,hi⟩
  refine ⟨i,?_⟩
  let D := rowDistanceToSampleSq (i.removeNth v) (v i)
  have hw := independent_removeNth v i hv
  have hid : (gramMatrix (unitRows v))⁻¹ i i * D = 1 := by
    have hr : FreshQuadraticGate.deleteRow i (unitRows v) = unitRows (i.removeNth v) := rfl
    have hg : unitRows v i = unitDir (v i) := rfl
    simpa only [D,rowDistanceToSampleSq,ite_eq_left hw,hr,hg] using
      inverse_gram_diagonal_mul_deleted_energy i (unitRows v) hv
  by_contra! hlt
  exact (not_le_of_gt hi) (inverse_schur_error ha ht' (le_of_lt hlt) hid)

/-- The trace per row of the inverse normalized Gram matrix has the same
two-sided concentration estimate as its individual diagonal entries. -/
theorem inverse_gram_trace_centered_tail {d n : ℕ} (h16 : 16 ≤ d) (hn : 3*n ≤ d^2)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t+1/((d:ℝ)+2) ≤ 1/6) :
    let a := 1-2*(n:ℝ)/((d:ℝ)*(d+2))
    (gaussianSample d (n+1)).real {v | 18*(t+1/((d:ℝ)+2)) <
      |(gramMatrix (unitRows v))⁻¹.trace/(n+1:ℕ)-a⁻¹|} ≤
      (n+1:ℕ)*(4*Real.exp (-(d:ℝ)*t^2/(2592*Real.pi^2))) := by
  intro a
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (simultaneous_inverse_gram_diagonal_centered_tail h16 hn ht ht')
  intro v hv
  let T := (gramMatrix (unitRows v))⁻¹
  let r := 18*(t+1/((d:ℝ)+2))
  change ∃ i : Fin (n+1), r < |T i i-a⁻¹|
  by_contra! h
  have hsum := (Finset.abs_sum_le_sum_abs (fun i : Fin (n+1) => T i i-a⁻¹) Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i)
  have hn' : 0 < (n+1:ℕ) := by omega
  have hm : (0:ℝ) < (n+1:ℕ) := by exact_mod_cast hn'
  change r < |T.trace/(n+1:ℕ)-a⁻¹| at hv
  have he : T.trace/(n+1:ℕ)-a⁻¹ = (∑ i, (T i i-a⁻¹))/(n+1:ℕ) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (∑ i, T i i)/(n+1:ℕ)-a⁻¹ = _
    field_simp [hm.ne'] <;> ring
  rw [he,abs_div,abs_of_pos hm] at hv
  apply (not_le_of_gt hv) ((div_le_iff₀ hm).mpr ?_)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm r] using hsum

end EllipsoidFitting.Roadmap.VerticalPolynomial
