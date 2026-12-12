import roadmap.critical_intermediate_inverse_diagonal
import roadmap.critical_intermediate_derivative_residuals

/-! The logarithmic Jacobi inverse of the two boundary-root fields is small
provided their positive stems have any strict power saving over the cube
of the inverse degree. The forcing and both terminal errors are already
controlled on the original sample. -/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness HorizontalMPEvolution VerticalLongFiniteCoefficients
  DerivativeFourier.Secondary InitialSourceDerivative JacobiKernel PatternExpansion
  CompressedLiftGram RemainingScaffold.RadialCoefficientTransfer

open private near_trial_gates from roadmap.critical_window_construction

/-- Positive stems of the two boundary-root fields on the original sample. -/
def PositiveStemBound (a ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
    ∀ j ≤ ⌈1280*Real.log (d:ℝ)⌉₊+2,
      ‖rscLeadSequence (source ε c S d) v (j+1)‖ ≤ (d:ℝ)^(-a))

/-- A strict exponent gap in the mean square pays for the union over all
positive stem lengths through the logarithmic inverse horizon. -/
theorem positive_stems_of_energy {ε a s C : ℝ} {m S : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (ha : 2*a < s) (hC : 0 ≤ C)
    (energy : ∀ᶠ d : ℕ in atTop, ∀ j ≤ ⌈1280*Real.log (d:ℝ)⌉₊+2,
      (∫ v, ‖rscLeadSequence (source ε c S d) v (j+1)‖^2 ∂gaussianSample d (m d)) ≤ C*(d:ℝ)^(-s)) :
    PositiveStemBound a ε m c S := by
  let t := (s-2*a)/2
  have ht : 0 < t := by dsimp [t];linarith
  have hl := (tendsto_rpow_neg_atTop ht).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hl.const_mul (2*C)))
  filter_upwards [energy,horizon_fourth_rpow ht,eventually_ge_atTop (1:ℕ)] with d hE hL hd
  let μ := gaussianSample d (m d)
  let L := ⌈1280*Real.log (d:ℝ)⌉₊
  let H := source ε c S d
  let E := fun (i : Fin (L+3)) (v : Fin (m d) → Fin d → ℝ) => ‖rscLeadSequence H v (i.val+1)‖^2
  let R := (d:ℝ)^(-a)
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hR : 0 < R := Real.rpow_pos_of_pos hd0 _
  have hi (i) : Integrable (E i) μ := DerivativeFourier.Canonical.stem_integrable H _
  have hn (i v) : 0 ≤ E i v := sq_nonneg _
  have hI : Integrable (fun v => ∑i,E i v) μ := integrable_finsetSum _ (fun i _ => hi i)
  have hb : (L:ℝ)+3 ≤ 2*(d:ℝ)^t := by
    have h₀ : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
    calc _ ≤ 2*((L:ℝ)+2)^4 := by nlinarith only [h₀,sq_nonneg (L:ℝ),pow_nonneg h₀ 3,pow_nonneg h₀ 4]
         _ ≤ _ := mul_le_mul_of_nonneg_left hL (by norm_num)
  have hsum : (∫v, ∑i, E i v ∂μ) ≤ (2*(d:ℝ)^t)*(C*(d:ℝ)^(-s)) := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    apply (Finset.sum_le_sum fun (i : Fin (L+3)) _ => hE i.val (by have := i.isLt;omega)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  apply ((hI.div_const (R^2)).measure_le_integral (.of_forall fun v =>
    div_nonneg (Finset.sum_nonneg fun i _ => hn i v) (sq_nonneg R)) ?_).trans
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right hsum (sq_nonneg R)).trans_eq
    change (2*(d:ℝ)^t)*(C*(d:ℝ)^(-s))/R^2 = 2*C*(d:ℝ)^(-t)
    dsimp only [R]
    rw [← Real.rpow_mul_natCast hd0.le]
    calc _ = 2*C*((d:ℝ)^t*(d:ℝ)^(-s)/(d:ℝ)^(-a*(2:ℕ))) := by ring
         _ = _ := by rw [← Real.rpow_add hd0,← Real.rpow_sub hd0];dsimp only [t];push_cast;ring_nf
  · intro v hv
    apply (one_le_div (sq_pos_of_pos hR)).mpr
    by_contra! hsmall
    apply hv
    intro j hj
    let i : Fin (L+3) := ⟨j,by change j ≤ L+2 at hj;omega⟩
    apply (sq_le_sq₀ (norm_nonneg _) hR.le).mp
    exact (Finset.single_le_sum (f:=fun i => E i v) (fun i _ => hn i v) (Finset.mem_univ i)).trans hsmall.le

theorem leading_receiver_of_positive_stems {ε a : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) (ha : 1/2-ε < a) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c)
    (stem : PositiveStemBound a ε m c (witness hε hu).size) :
    LeadingReceiverTask ε m c (witness hε hu).size := by
  let b := min a (3/40:ℝ)
  let e := (b+(1/2-ε))/2
  have hb : 1/2-ε < b := lt_min ha (by unfold exponent at hκ;linarith)
  have he : 1/2-ε < e := by dsimp [e];linarith
  have hbe : e < b := by dsimp [e];linarith
  have hadm : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  refine ⟨_,(neg_power_small hε hu he).const_mul_left 10000,?_⟩
  apply ((((calibrated_leading_residuals_good hε hu hκ fam).and stem).and
    (calibrated_initial_and_raw_leading_good hε hu hκ fam)).and (near_trial_gates hadm)).mono
  filter_upwards [hadm.aspect_range,eventually_cap_near_optimal (κ:=1280) hu (by norm_num),
    horizon_fourth_rpow (sub_pos.mpr hbe),eventually_ge_atTop (1:ℕ)] with d hg hcap hlog hd v h
  let γ := aspect d (m d)
  let L := ⌈1280*Real.log (d:ℝ)⌉₊
  let H := source ε c (witness hε hu).size d
  let Y := rscLeadSequence H v
  let R := (d:ℝ)^(-(3/40:ℝ))
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hL : 2≤ L := hcap.2.1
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
  have hplus (j : ℕ) (hj : j< L) : QFBound ((-1:ℝ)^(j+1) • Y (j+1)) ((d:ℝ)^(-a)) := by
    have hq := qfBound_of_symmetric_operatorNorm (hs (j+1)) (h.1.1.2 j (by change j≤ L+2;omega))
    simpa only [abs_pow,abs_neg,abs_one,one_pow,one_mul] using hq.smul ((-1:ℝ)^(j+1))
  have hZ : QFBound (alternatingSeries Y L) ((L:ℝ)*(d:ℝ)^(-a)+(d:ℝ)^(-(1/12:ℝ))) := by
    rw [alternatingSeries,Finset.sum_range_succ']
    simp only [pow_zero,one_smul]
    exact (qfBound_sum_range hplus).add h.1.2.2
  have hres := hJ.add hZ
  rw [sub_add_cancel] at hres
  apply hres.neg.mono
  change 2100*((L:ℝ)+3)^2*R+((L:ℝ)*(d:ℝ)^(-a)+(d:ℝ)^(-(1/12:ℝ))) ≤ 10000*(d:ℝ)^(-e)
  let P := (d:ℝ)^(-b)
  have hpow {u : ℝ} (h : b ≤ u) : (d:ℝ)^(-u) ≤ P :=
    Real.rpow_le_rpow_of_exponent_le hd1 (neg_le_neg h)
  have hL0 : 0≤(L:ℝ) := Nat.cast_nonneg _
  have hprice : 2100*((L:ℝ)+3)^2+((L:ℝ)+1) ≤ 10000*((L:ℝ)+2)^4 := by
    nlinarith only [hL0,sq_nonneg (L:ℝ),pow_nonneg hL0 3,pow_nonneg hL0 4]
  calc
    _ ≤ 2100*((L:ℝ)+3)^2*P+((L:ℝ)*P+P) := by
      gcongr
      · exact hpow (min_le_right ..)
      · exact hpow (min_le_left ..)
      · exact hpow ((min_le_right ..).trans (by norm_num : (3/40:ℝ) ≤ 1/12))
    _ = (2100*((L:ℝ)+3)^2+((L:ℝ)+1))*P := by ring
    _ ≤ 10000*((L:ℝ)+2)^4*P := mul_le_mul_of_nonneg_right hprice (Real.rpow_nonneg hd0.le _)
    _ ≤ 10000*(d:ℝ)^(b-e)*P := by gcongr
    _ = _ := by dsimp only [P];rw [mul_assoc,←Real.rpow_add hd0];ring_nf

end EllipsoidFitting.Roadmap.VerticalPolynomial
