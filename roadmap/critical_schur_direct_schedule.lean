import roadmap.critical_schur_finite_direct
import proof.polynomial.vertical.feedback

open Matrix MeasureTheory Filter Topology
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof polynomialWitness
  RemainingScaffold.FreshQuadraticGate

/-- The original-sample absolute sum, packaged for all natural sample sizes. -/
noncomputable def directSchurScore {d : ℕ} (H : FramedCombination) : (m : ℕ)→(Fin m→ Fin d→ℝ)→ℝ
  | 0, _ => 0
  | _+1, v => directDeletedSchur H v

theorem direct_schur_score_good {η : ℝ} (hη : 0<η) (m K : ℕ→ℕ) (f : ℕ→ DerivationTree→₀ℝ)
    (hdim : ∀ᶠ d : ℕ in atTop, 16≤ d ∧ 0 < m d ∧ ∀ n, m d=n+1 →
      (d:ℝ)^2/8≤ n ∧ n≤ d*(d+1)/2 ∧ n+1≤ d^2)
    (hc : ∀ᶠ d : ℕ in atTop, let H := properHorizontalPolynomial (activationCoefficients (K d)) (12*K d+2) (f d)
      ∀ n, m d=n+1 → ∀ r : Fin (n+1),
        let Δ (v : Fin (n+1)→ Fin d→ℝ) := evaluateFramed v H-evaluateFramed (deleteRow r v) H
        (∫v,frobInner (Δ v) (Δ v) ∂gaussianSample d (n+1)) ≤ 4800000000*d/((n+1:ℕ):ℝ)) :
    GaussianSampleGood (m:=m) (fun d v => directSchurScore
      (properHorizontalPolynomial (activationCoefficients (K d)) (12*K d+2) (f d)) (m d) v≤(d:ℝ)^η) := by
  have ht := ((tendsto_rpow_neg_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (50000000:ℝ)
  apply feedback_good_of_rate (r:=fun d => ENNReal.ofReal (50000000*(d:ℝ)^(-η))) (by simpa using ENNReal.tendsto_ofReal ht)
  filter_upwards [hdim,hc] with d ⟨hd,hpos,hcases⟩ hcost
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  obtain ⟨hlo,hcap,hsize⟩ := hcases n hn
  have hp : 0<(d:ℝ)^η := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hb := directDeletedSchur_tail hd hlo hcap hsize (f d) (K d) hp (hcost n hn)
  rw [hn]
  apply (measure_mono (fun v h => (lt_of_not_ge h).le) : _≤ gaussianSample d (n+1) {v |
    (d:ℝ)^η≤ directDeletedSchur (properHorizontalPolynomial (activationCoefficients (K d)) (12*K d+2) (f d)) v}).trans
  exact hb.trans (by rw [Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv])

end EllipsoidFitting.Roadmap.VerticalPolynomial
