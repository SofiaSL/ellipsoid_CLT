import proof.polynomial.vertical.secondary.joint
import proof.polynomial.vertical.rsc.probability

/-! # The original-sample derivative inverse receiver at polynomial horizon -/
open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof RemainingScaffold.RadialCoefficientTransfer
  DerivativeFourier.Secondary InitialSourceDerivative JacobiKernel PatternExpansion
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

theorem leading_receiver_probability {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) =>
      QFBound (leadingDerivativeReceiver (horizontalSource c d) v) (40000*finiteForcingRadius d)) := by
  have hY : GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) =>
    QFBound (rscLeadSequence (horizontalSource c d) v 0) (finiteForcingRadius d)) := raw_leading_probability c ha hc hv
  apply ((((leading_residuals_and_tails_probability c ha hc hv).and (leading_stems_probability c ha hc hv)).and
    hY).and (feedback_source_gates c ha hc hv)).mono
  filter_upwards [ha.aspect_range,PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d hg hcap hk v h
  let k : ℝ := K d
  let γ := aspect d (m d)
  let L := T d
  let H := horizontalSource c d
  let Y := rscLeadSequence H v
  let R := 1/k^6
  let Φ := 1/k^5
  have hk1 : 1≤ k := Nat.one_le_cast.mpr hk
  have hk0 := zero_lt_one.trans_le hk1
  have hL : 2≤ L := hcap.2.1
  have hLk : (L:ℝ)≤ k := Nat.cast_le.mpr (show L≤ K d from hcap.2.2)
  have h0 := h.1.1.1 (Sum.inl none)
  have hE (j : ℕ) (hj : j< L) : frobInner (mpForcing v γ Y j) (mpForcing v γ Y j)≤ R^2 := by
    rw [show mpForcing v γ Y j=laterLinear v γ j H from later_linear H v γ j]
    exact h.1.1.1 (Sum.inl (some ⟨j,hj⟩))
  have hT0 : frobInner (Y L) (Y L)≤ R^2 := by
    have he : Y L=stemLinear v L H := by
      obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (show L≠0 by omega)
      rw [hs];exact stem_linear H v s
    rw [he]
    exact h.1.1.1 (Sum.inr false)
  have hT1 : frobInner (Y (L+1)) (Y (L+1))≤ R^2 := by
    rw [show Y (L+1)=stemLinear v (L+1) H from stem_linear H v L]
    exact h.1.1.1 (Sum.inr true)
  have hbase : frobInner (mpResidual v γ Y 0) (mpResidual v γ Y 0)≤ R^2 := by
    rw [show mpResidual v γ Y 0=residualLinear v γ H from residual_linear H v γ]
    exact h0
  have hs (j) : (Y j).IsSymm := familyWrap_isSymm v _ _ j
  have hJ := (qfBound_typeB v hg.1 hg.2 h.2.1 Y hs (fun i=>familyWrap_offDiag v _ _ i) L (by dsimp [R];positivity) hbase hE hT0 hT1).2
  have hplus (j : ℕ) (hj : j< L) : QFBound ((-1:ℝ)^(j+1) • Y (j+1)) Φ := by
    have hq := qfBound_of_symmetric_operatorNorm (hs (j+1)) (h.1.1.2 j (by change j≤ L+2;omega))
    simpa only [abs_pow,abs_neg,abs_one,one_pow,one_mul] using hq.smul ((-1:ℝ)^(j+1))
  have hZ : QFBound (alternatingSeries Y L) ((L:ℝ)*Φ+finiteForcingRadius d) := by
    rw [alternatingSeries,Finset.sum_range_succ']
    simp only [pow_zero,one_smul]
    exact (qfBound_sum_range hplus).add h.1.2
  have hres := hJ.add hZ
  rw [sub_add_cancel] at hres
  apply hres.neg.mono
  change 2100*((L:ℝ)+3)^2*(1/k^6)+((L:ℝ)*(1/k^5)+1/k^4)≤40000*(1/k^4)
  have hL3 : (L:ℝ)+3≤4*k := by linarith only [hLk,hk1]
  have hh : 2100*((L:ℝ)+3)^2*(1/k^6)≤33600*(1/k^4) := by
    calc _ ≤ 2100*(4*k)^2*(1/k^6) := by gcongr
         _ = _ := by field_simp;ring
  have hterm : (L:ℝ)*(1/k^5)≤1/k^4 := by
    apply (mul_le_mul_of_nonneg_right hLk (by positivity)).trans
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [one_mul,pow_succ'] using pow_le_pow_right₀ hk1 (show 5≤5 by decide)
  linarith only [hh,hterm,(by positivity : 0≤1/k^4)]

theorem derivative_receiver_probability {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) =>
      QFBound (derivativeInverseReceiver (horizontalSource c d) v) (40002*finiteForcingRadius d)) := by
  have hh : GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => QFBound
      (derivativeInverseReceiver (horizontalSource c d) v-leadingDerivativeReceiver (horizontalSource c d) v)
      (2*finiteForcingRadius d)) := derivative_leading_probability c ha hc hv
  apply (hh.and (leading_receiver_probability c ha hc hv)).mono
  exact .of_forall fun d v h => by
    simpa only [sub_add_cancel,show (2:ℝ)*finiteForcingRadius d+40000*finiteForcingRadius d=40002*finiteForcingRadius d by ring] using h.1.add h.2

end EllipsoidFitting.Quantitative.polynomialWitness
