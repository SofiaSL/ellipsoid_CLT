import roadmap.critical_vertical_tasks
import roadmap.critical_window_tasks

/-! # A fourth-trace criterion for the thirty-one-sixteenths window

At internal slack thirteen thirtieths, an operator radius of
`d^(-3/40)` is smaller than the inverse degree cubed. A clipped fourth
trace of order `d^(-1/3)` then gives failure probability of order
`d^(-1/30)` on either calibrated sample.
-/

open Filter Topology MeasureTheory Matrix Asymptotics
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne MPInverse CompressedLiftGram ProjectedIdentityFeedback
  CompressedLiftGram.PolynomialDiagonal AngularProjection
open private near_source_rows from roadmap.critical_window_construction
open private inverse_gates from roadmap.critical_vertical_polynomial

/-- The clipped even trace controls the failure probability at the same radius
for any symmetric polynomial matrix under the Gaussian sample law. -/
theorem qf_failure_le_clipped_trace {d m p : ℕ} (hp : 0 < p)
    (X : (Fin m → Fin d → ℝ) → Mat d) (hX : ∀ i j, IsPolyFn (fun v => X v i j))
    (hs : ∀ v, (X v).IsSymm) {R : ℝ} (hr : 0 < R) :
    gaussianSample d m {v | ¬ QFBound (X v) R} ≤ ENNReal.ofReal
      ((∫ v, min (((X v)^(2*p)).trace) (R^(2*p)) ∂gaussianSample d m) / R^(2*p)) := by
  let F := fun v => min (((X v)^(2*p)).trace) (R^(2*p))
  have hF : Integrable F (gaussianSample d m) := integrable_clipped_trace X hX hs R
  rw [← integral_div]
  apply (hF.div_const _).measure_le_integral
  · exact .of_forall fun v => div_nonneg
      (le_min (trace_even_pow_nonneg (hs v) (even_two_mul p)) (pow_nonneg hr.le _)) (pow_nonneg hr.le _)
  · intro v hbad
    apply (one_le_div (pow_pos hr _)).mpr
    have hn : R < ‖X v‖ := lt_of_not_ge fun h => hbad
      (RadialCoefficientTransfer.qfBound_of_symmetric_operatorNorm (hs v) h)
    exact le_min ((pow_le_pow_left₀ hr.le hn.le _).trans (norm_even_le_symmetric_trace (hs v) hp)) le_rfl

/-- A fourth trace clipped at the intermediate radius gives a polynomially vanishing failure bound. -/
theorem qf_failure_le_intermediate_fourth {d m : ℕ} {C : ℝ} (hd : 0 < d)
    (X : (Fin m → Fin d → ℝ) → Mat d) (hX : ∀ i j, IsPolyFn (fun v => X v i j))
    (hs : ∀ v, (X v).IsSymm)
    (hm : (∫ v, min (((X v)^4).trace) ((d:ℝ)^(-(3/10:ℝ))) ∂gaussianSample d m) ≤ C*(d:ℝ)^(-(1/3:ℝ))) :
    gaussianSample d m {v | ¬ QFBound (X v) ((d:ℝ)^(-(3/40:ℝ)))} ≤ ENNReal.ofReal (C*(d:ℝ)^(-(1/30:ℝ))) := by
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  let r := (d:ℝ)^(-(3/40:ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos hd0 _
  have hf := qf_failure_le_clipped_trace (p:=2) (by decide) X hX hs hr
  have hr4 : r^4 = (d:ℝ)^(-(3/10:ℝ)) := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast hd0.le]
    norm_num
  simp only [show 2*2=4 from rfl,hr4] at hf
  have hquot := div_le_div_of_nonneg_right hm (Real.rpow_nonneg hd0.le (-(3/10:ℝ)))
  have hR : C*(d:ℝ)^(-(1/3:ℝ))/(d:ℝ)^(-(3/10:ℝ)) = C*(d:ℝ)^(-(1/30:ℝ)) := by
    rw [mul_div_assoc,← Real.rpow_sub hd0]
    norm_num
  exact hf.trans (ENNReal.ofReal_le_ofReal (hquot.trans_eq hR))

/-- The feedback diagonal has a nonnegative representative equal to its actual
fourth trace with high probability, whose expectation is of order
`d^(-3/5)`. The same sample supplies the mean weight and the angular path. -/
theorem feedback_diagonal_fourth {ε : ℝ} {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ)
    (hc : ∀ᶠ d in atTop, c d 1 = 0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1) :
    ∃ D : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → ℝ,
      (∀ d v, 0 ≤ D d v) ∧
      GaussianSampleGood (fun d v =>
        D d v = ∑ i : Fin d, (verticalCenter v (aspect d (m d)) (source ε c S d) i i)^4) ∧
      ∀ᶠ d : ℕ in atTop, (∫ v, D d v ∂gaussianSample d (m d)) ≤
        (4800*3232:ℝ)^4*(d:ℝ)^(-(3/5:ℝ)) := by
  let γ := fun d => aspect d (m d)
  let H := source ε c S
  let U := fun d : ℕ => 3232*(d:ℝ)^(3/5:ℝ)
  let D := fun d (v : Fin (m d) → Fin d → ℝ) => ∑ i : Fin d,
    ((min |meanCoefficient v (γ d) (H d)| (U d)/(d:ℝ)) *
      clippedPath v (γ d) (mpLongInverseCap 1280 d 0) i i)^4
  refine ⟨D,fun d v => Finset.sum_nonneg (fun _ _ => by positivity),?_,?_⟩
  · apply ((mean_coefficient_root_good (by norm_num : 0 < (1/10:ℝ)) ha c S hc hv).and (inverse_gates ha)).mono
    apply Eventually.of_forall
    intro d v h
    have hu : |meanCoefficient v (γ d) (H d)| ≤ U d := by
      simpa only [γ,H,U,show (1/2+1/10:ℝ) = 3/5 by norm_num] using h.1
    simp only [D,γ,H,clippedPath,ite_eq_left h.2.1,verticalCenter,Matrix.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [min_eq_left hu,mul_pow,mul_pow,div_pow,div_pow,Even.pow_abs (by decide : Even 4)]
  · filter_upwards [capped_rank_one_diagonal_trace_moment ha,eventually_gt_atTop (0:ℕ)] with d hm hd
    have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
    have h := hm (H d) (U d) (by dsimp [U]; positivity) 2
    change (∫ v, D d v ∂gaussianSample d (m d)) ≤ (d:ℝ)*(2400*2*U d/(d:ℝ))^4 at h
    apply h.trans_eq
    have hdv : (d:ℝ)^(3/5:ℝ)/d = (d:ℝ)^(-(2/5:ℝ)) := by
      rw [show (-(2/5):ℝ) = 3/5-1 by norm_num,Real.rpow_sub hd0,Real.rpow_one]
    rw [show 2400*2*U d/(d:ℝ) = (4800*3232)*((d:ℝ)^(3/5:ℝ)/d) by dsimp only [U]; ring,hdv,
      mul_pow,← Real.rpow_mul_natCast hd0.le,mul_left_comm]
    nth_rw 1 [← Real.rpow_one (d:ℝ)]
    rw [← Real.rpow_add hd0]
    norm_num

/-- The fourth trace is tested only up to `d^(-3/10)`, with a fixed prefactor
allowed in its expectation. -/
def IntermediateClippedFourth (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop,
    (∫ v : Fin (m d) → Fin d → ℝ,
      min (((polynomialResidual v (aspect d (m d)) (source ε c S d))^4).trace)
        ((d:ℝ)^(-(3/10:ℝ))) ∂gaussianSample d (m d)) ≤ C*(d:ℝ)^(-(1/3:ℝ))

/-- The fourth-trace test works on either calibrated family whenever the
inverse-cube exponent is strictly below three fortieths. -/
theorem vertical_estimate_of_intermediate_fourth_at {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hbudget : 1/2-ε < 3/40) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hmoment : IntermediateClippedFourth ε m c (witness hε hu).size) :
    Nonempty (VerticalEstimate ε m c (witness hε hu).size) := by
  let P := witness hε hu
  have hdata : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧ (∀ᶠ d in atTop, c d 1 = 0) ∧
      (∀ᶠ d in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c P.size d) ≤ 1) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨P.endpointPrimalAdmissible, P.eventually_primal_coefficients.mono (fun _ h => h.1),
        P.eventually_primal_variance.mono (fun _ h => h.2)⟩
    · exact ⟨P.endpointDualAdmissible, P.eventually_dual_coefficients.mono (fun _ h => h.1),
        P.eventually_dual_variance.mono (fun _ h => h.2)⟩
  obtain ⟨C,_,hM⟩ := hmoment
  let R := fun d : ℕ => (d:ℝ)^(-(3/40:ℝ))
  have hR : R =o[atTop] inverseDegreeCube (degree ε) :=
    neg_power_small hε hu hbudget
  apply vertical_estimate_of_polynomial hε hu m hdata.1 c hdata.2.1 P.size
    (witnessCutoff+1) (witness_size_le hε hu) hdata.2.2 hR
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/30:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim)
  filter_upwards [hM,hdata.2.1,eventually_gt_atTop (0:ℕ),
    near_source_rows hε hu P.size _ (witness_size_le hε hu) c (hdata.1.aspect_range.mono fun _ h => h.1)]
    with d hm hc hd hrows
  let γ := aspect d (m d)
  let H := source ε c P.size d
  let X := fun v : Fin (m d) → Fin d → ℝ => polynomialResidual v γ H
  have hH : H ∈ horizontalSpace :=
    properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ hc)
  have hs v : (X v).IsSymm := polynomialResidual_isSymm v γ H hH (by dsimp [γ,aspect]; ring) hrows
  exact qf_failure_le_intermediate_fourth hd X (polynomialResidual_poly hd γ H) hs hm

/-- At internal slack thirteen thirtieths the fourth-trace condition implies
the complete vertical estimate on either calibrated family. -/
theorem vertical_estimate_of_intermediate_fourth
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (ε := 13/30) (by norm_num) (by norm_num) m c)
    (hmoment : IntermediateClippedFourth (13/30) m c
      (witness (ε := 13/30) (by norm_num) (by norm_num)).size) :
    Nonempty (VerticalEstimate (13/30) m c
      (witness (ε := 13/30) (by norm_num) (by norm_num)).size) :=
  vertical_estimate_of_intermediate_fourth_at (by norm_num) (by norm_num) (by norm_num) fam hmoment

end EllipsoidFitting.Roadmap.VerticalPolynomial
