import graph.offdiag.projected.diagonal
import graph.vertical.offdiag.actual_witness
import graph.offdiag.gram.actual.mp_window

/-! # The actual projected inverse-diagonal replacement at T-2

The strict twentieth-power tail at the true long cap T is combined with
the actual sub-two tail comparison. Thus the entry error at T-2 is at
most 2/d^20. The genuine projection loss then gives 51232*(1+R)/d^4.
The source radius R is retained literally; no source-family bound is
assumed. The Gaussian comparison keeps the actual source-radius gate.
-/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse VerticalInverse OriginalEstimatesProof

variable {d m : ℕ}

private theorem projectedDiagonal_twice_tail_on_energy_event
    (v : Fin m  →  Fin d  →  ℝ) (hd : 1  ≤  d) {γ R : ℝ}
    (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (L : ℕ) {H : Mat d} (hH : QFBound H R) (hR : 0  ≤  R)
    (hE : ∀ i j, |(aeval (offdiagGram v) (mpInversePolynomial γ L)-
      (offdiagGram v)⁻¹) i j|  ≤  2/(d : ℝ)^20)
    (henergy : sampleSquaredNormSum v  ≤  4*(d : ℝ)^4) :
    QFBound (projPerp v (offdiagPolynomialLiftDiagonal v (mpInversePolynomial γ L) H)-
      projPerp v (offdiagInverseLiftDiagonal v H))
      (51232*(1+R)/(d : ℝ)^4) := by
  have hdR : (1 : ℝ)  ≤  d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := zero_lt_one.trans_le hdR
  have hd0 : (d : ℝ)  ≠  0 := hdpos.ne'
  have hη : (0 : ℝ)  ≤  2/(d : ℝ)^20 := by positivity
  have hsq := pow_le_pow_left₀ (sampleSquaredNormSum_nonneg v) henergy 2
  apply (projectedOffdiagPolynomialDiagonal_error_qfBound
    v hγ hγ1 hG L hH hR hη hE).mono
  calc
    _  ≤  ((2/(d : ℝ)^20)*R*(4*(d : ℝ)^4)^2)*
        (1+100*(4*(d : ℝ)^4)^2) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hη hR)
      · nlinarith only [hsq]
      · positivity
      · positivity
    _ = 32*R/(d : ℝ)^12+51200*R/(d : ℝ)^4 := by
      field_simp [hd0]
      <;> ring
    _  ≤  32*R/(d : ℝ)^4+51200*R/(d : ℝ)^4 := by
      apply add_le_add _ le_rfl
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hdR (by norm_num : (4 : ℕ)  ≤  12))
    _ = 51232*R/(d : ℝ)^4 := by ring
    _  ≤  _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Deterministic good-event comparison at the literal padded cutoff.
The twentieth-power hypothesis is at T, not at an enlarged cutoff. -/
theorem projectedOffdiagPolynomialDiagonal_sub_two_error_on_energy_event
    (v : Fin m  →  Fin d  →  ℝ) (hd : 1  ≤  d) {γ R : ℝ}
    (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (T : ℕ) (hT : 2  ≤  T) {H : Mat d} (hH : QFBound H R) (hR : 0  ≤  R)
    (htail : 200*((T+2 : ℕ) : ℝ)*(15/16 : ℝ)^T  ≤  1/(d : ℝ)^20)
    (henergy : sampleSquaredNormSum v  ≤  4*(d : ℝ)^4) :
    QFBound (projPerp v (offdiagPolynomialLiftDiagonal v
        (mpInversePolynomial γ (T-2)) H)-
      projPerp v (offdiagInverseLiftDiagonal v H))
      (51232*(1+R)/(d : ℝ)^4) := by
  have htailL : 200*((T-2+2 : ℕ) : ℝ)*(15/16 : ℝ)^(T-2)  ≤ 
      2/(d : ℝ)^20 := by
    apply (HorizontalMPEvolution.mpInverseTail_sub_two_le T hT).trans
    simpa only [mul_one_div] using
      mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ)  ≤  2)
  have hn := (mpInversePolynomial_matrix_error hγ hγ1 hG (T-2)).2.trans htailL
  exact projectedDiagonal_twice_tail_on_energy_event v hd hγ hγ1 hG (T-2)
    hH hR (fun i j => (abs_entry_le_l2_opNorm _ i j).trans hn) henergy

/-- The true max/ceiling cap eventually supplies the deterministic
good-event comparison uniformly in N, m, R and the actual input H. -/
theorem eventually_projectedOffdiagPolynomialDiagonal_sub_two_good_event
    (κ : ℝ) (hκ : 1280  ≤  κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m N : ℕ) (γ R : ℝ)
      (v : Fin m  →  Fin d  →  ℝ) (H : Mat d),
      1/4  ≤  γ  →  γ  ≤  3/4  →  0  ≤  R  →  QFBound H R  → 
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))  → 
      sampleSquaredNormSum v  ≤  4*(d : ℝ)^4  → 
      QFBound (projPerp v (offdiagPolynomialLiftDiagonal v
          (mpInversePolynomial γ (mpLongInverseCap κ d N-2)) H)-
        projPerp v (offdiagInverseLiftDiagonal v H))
        (51232*(1+R)/(d : ℝ)^4) := by
  have hlog : ∀ᶠ d : ℕ in atTop, 1  ≤  Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_mp_inverse_tail_le_dimension_twentieth κ hκ,
    hlog, eventually_ge_atTop (1 : ℕ)] with d htail hlog hd
  intro m N γ R v H hγ hγ1 hR hH hG henergy
  let T := mpLongInverseCap κ d N
  have hcap : κ*Real.log (d : ℝ)  ≤  (T : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast le_max_right N (Nat.ceil (κ*Real.log (d : ℝ))))
  have hT : 2  ≤  T := by
    have hκ0 : 0  ≤  κ := by linarith only [hκ]
    have hmul := mul_le_mul_of_nonneg_left hlog hκ0
    have hlarge : (2 : ℝ)  ≤  T := by
      simp only [mul_one] at hmul
      linarith only [hκ,hmul,hcap]
    exact_mod_cast hlarge
  exact projectedOffdiagPolynomialDiagonal_sub_two_error_on_energy_event
    v hd hγ hγ1 hG T hT hH hR (htail T hcap) henergy

/-- The source-radius gate is kept. Failure of the inverse replacement
at T-2 is covered by the actual offdiagonal window and sample-energy
failures, with no assertion about an arbitrary source family. -/
theorem eventually_projectedOffdiagPolynomialDiagonal_sub_two_failure_le
    (κ : ℝ) (hκ : 1280  ≤  κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m N : ℕ) (γ R : ℝ)
      (H : (Fin m  →  Fin d  →  ℝ)  →  Mat d),
      1/4  ≤  γ  →  γ  ≤  3/4  →  0  ≤  R  →  (m : ℝ)  ≤  (d : ℝ)^2/2  → 
      gaussianSample d m {v | QFBound (H v) R ∧ ¬QFBound
        (projPerp v (offdiagPolynomialLiftDiagonal v
          (mpInversePolynomial γ (mpLongInverseCap κ d N-2)) (H v))-
          projPerp v (offdiagInverseLiftDiagonal v (H v)))
        (51232*(1+R)/(d : ℝ)^4)}  ≤ 
      gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))}+
        ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
  filter_upwards [eventually_projectedOffdiagPolynomialDiagonal_sub_two_good_event κ hκ,
    eventually_ge_atTop (1 : ℕ)] with d hgood hd
  intro m N γ R H hγ hγ1 hR hm
  have hs : {v | QFBound (H v) R ∧ ¬QFBound
      (projPerp v (offdiagPolynomialLiftDiagonal v
        (mpInversePolynomial γ (mpLongInverseCap κ d N-2)) (H v))-
        projPerp v (offdiagInverseLiftDiagonal v (H v)))
      (51232*(1+R)/(d : ℝ)^4)} ⊆
      {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))} ∪
      {v | 4*(d : ℝ)^4 < sampleSquaredNormSum v} := by
    intro v hv
    by_cases hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))
    · by_cases he : 4*(d : ℝ)^4 < sampleSquaredNormSum v
      · exact Or.inr he
      · exact False.elim
          (hv.2 (hgood m N γ R v (H v) hγ hγ1 hR hv.1 hG (le_of_not_gt he)))
    · exact Or.inl hG
  exact (measure_mono hs).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (sampleSquaredNormSum_tail_four_dimension_four (by omega) hm)))

/-- Calibration allows the already proved actual offdiagonal-window
probability to close the preceding bound. The actual source-radius gate
still remains, so this is not a source-family estimate. -/
theorem eventually_projectedOffdiagPolynomialDiagonal_sub_two_failure_le_calibrated
    (κ : ℝ) (hκ : 1280  ≤  κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m N : ℕ) (γ R : ℝ)
      (H : (Fin m  →  Fin d  →  ℝ)  →  Mat d),
      2*((m : ℝ)/(d : ℝ)^2) = γ  →  1/4  ≤  γ  →  γ  ≤  3/4  →  0  ≤  R  → 
      gaussianSample d m {v | QFBound (H v) R ∧ ¬QFBound
        (projPerp v (offdiagPolynomialLiftDiagonal v
          (mpInversePolynomial γ (mpLongInverseCap κ d N-2)) (H v))-
          projPerp v (offdiagInverseLiftDiagonal v (H v)))
        (51232*(1+R)/(d : ℝ)^4)}  ≤ 
      ENNReal.ofReal (3/(8*(d : ℝ)^2)) := by
  filter_upwards [eventually_projectedOffdiagPolynomialDiagonal_sub_two_failure_le κ hκ,
    eventually_offdiagGram_window_failure_le, eventually_ge_atTop (1 : ℕ)] with
    d hfailure hwindow hd
  intro m N γ R H hcal hγ hγ1 hR
  have hdpos : 0 < d := by omega
  have hd0 : (d : ℝ)  ≠  0 := by exact_mod_cast hdpos.ne'
  have hm : (m : ℝ)  ≤  (d : ℝ)^2/2 := by
    have hd2 : (0 : ℝ) < (d : ℝ)^2 := sq_pos_of_ne_zero hd0
    have hratio : (m : ℝ)/(d : ℝ)^2  ≤  1/2 := by linarith only [hcal,hγ1]
    exact ((div_le_iff₀ hd2).mp hratio).trans_eq (by ring)
  calc
    _  ≤  _ := hfailure m N γ R H hγ hγ1 hR hm
    _  ≤  ENNReal.ofReal (1/(4*(d : ℝ)^2))+
        ENNReal.ofReal (1/(8*(d : ℝ)^2)) :=
      add_le_add (hwindow m γ hcal hγ hγ1) le_rfl
    _ = ENNReal.ofReal (3/(8*(d : ℝ)^2)) := by
      rw [← ENNReal.ofReal_add (by positivity : (0 : ℝ)  ≤  1/(4*(d : ℝ)^2))
        (by positivity : (0 : ℝ)  ≤  1/(8*(d : ℝ)^2))]
      congr 1
      field_simp [hd0]
      <;> ring

end EllipsoidFitting.Graph.CompressedLiftGram
