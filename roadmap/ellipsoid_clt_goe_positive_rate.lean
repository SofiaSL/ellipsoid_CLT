import roadmap.ellipsoid_clt_goe_absolute

/-!
# Low-degree moments with one positive GOE factor

The decomposition into positive and negative parts evaluates the odd
moments exactly. The imaginary-axis resolvent estimate controls the
first and third positive moments to arbitrary logarithmic precision.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.GOE.Resolvent
open TighterWindow
open private normalized_neg from roadmap.ellipsoid_clt_goe_resolvent
open private large_log log_eventually from roadmap.ellipsoid_clt_offset_pilot

variable {d n : ℕ}

/-! ## Spectral reflection -/

private theorem inner_sym (g x : MatE d) (hx : (toMat x).PosSemidef) :
    ⟪ofMat (symPart (toMat g)),x⟫ = ⟪g,x⟫ := by
  conv => lhs; rhs; rw [← ofMat_toMat x]
  conv => rhs; rhs; rw [← ofMat_toMat x]
  rw [inner_ofMat,inner_ofMat,toMat_ofMat,frobInner_symPart _ hx.isHermitian.isSymm]

private theorem inner_nonneg (g h : MatE d) : 0 ≤ ⟪goePositive d g,goePositive d h⟫ := by
  conv => rhs; rhs; rw [← ofMat_toMat (goePositive d h)]
  rw [inner_ofMat,goePositive,toMat_ofMat,TighterWindow.posPart]
  exact frobInner_specMat_nonneg _ (fun _ => le_max_right _ _) (goePositive_psd h)

theorem reflection (g : MatE d) :
    goePositive d g - goePositive d (-g) = ofMat (symPart (toMat g)) := by
  have h := coneSup_sq_add_neg g
  rw [← goePositive_norm,← goePositive_norm,← norm_sq_ofMat] at h
  have h' := goePositive_orthogonal (-g)
  rw [inner_neg_left] at h'
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_comm _ (goePositive d g - _),inner_sub_right,
    inner_sym _ _ (goePositive_psd _),inner_sym _ _ (goePositive_psd _)]
  have hh := sq_nonneg ‖goePositive d g - goePositive d (-g) - ofMat (symPart (toMat g))‖
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_comm _ (goePositive d g - _),inner_sub_right,
    inner_sym _ _ (goePositive_psd _),inner_sym _ _ (goePositive_psd _)] at hh
  linarith only [h,h',hh,goePositive_orthogonal g,inner_nonneg g (-g)]

theorem positive_neg (g : MatE d) : positive (-g) = positive g - normalized g := by
  rw [positive,positive,normalized,scale,← smul_sub]
  congr 1
  have h := congrArg toMat (reflection g)
  rw [toMat_ofMat] at h
  change toMat (goePositive d g) - toMat (goePositive d (-g)) = _ at h
  rw [← h]; abel

def posTest (n : ℕ) (x : ℝ) := x^n*max x 0

private theorem posTest_neg (h : Odd n) (g : MatE d) :
    average (posTest n) (-g) = average (fun x => x^(n+1)) g - average (posTest n) g := by
  unfold posTest
  rw [avg_positive,avg_power,avg_positive,positive_neg,normalized_neg,h.neg_pow,
    neg_mul,mul_sub,neg_sub,trace_sub,mul_sub,pow_succ]

theorem pos_integrable (d n : ℕ) : Integrable (average (posTest n)) (stdGaussian (MatE d)) := by
  have h := (abs_integral d n).add (power_integral d (n+1)).1
  refine (h.div_const 2).congr (ae_of_all _ fun g => ?_)
  simp only [Pi.add_apply,avg_abs_eq]
  ring_nf
  rfl

def posMoment (d n : ℕ) := ∫ g, average (posTest n) g ∂stdGaussian (MatE d)

private theorem expect_odd (d : ℕ) (h : Odd n) : expect d (T d n) = 0 := by
  have hm := (avg_power_cont d n).aestronglyMeasurable (μ := stdGaussian (MatE d))
  have hn : MeasurePreserving (fun g : MatE d => -g) (stdGaussian (MatE d))
      (stdGaussian (MatE d)) := ⟨measurable_neg,stdGaussian_map_neg⟩
  have he := integral_map hn.measurable.aemeasurable
    (f := average (fun x => x^n)) (by rw [hn.map_eq]; exact hm)
  rw [hn.map_eq] at he
  have hh (g : MatE d) : average (fun x => x^n) (-g) = -average (fun x => x^n) g := by
    rw [avg_power,avg_power,normalized_neg,h.neg_pow,trace_neg,mul_neg]
  simp_rw [hh] at he
  rw [integral_neg,(power_integral d n).2] at he
  linarith

theorem moment_odd (d : ℕ) (h : Odd n) : posMoment d n = expect d (T d (n+1))/2 := by
  have hn : MeasurePreserving (fun g : MatE d => -g) (stdGaussian (MatE d))
      (stdGaussian (MatE d)) := ⟨measurable_neg,stdGaussian_map_neg⟩
  have he := integral_map hn.measurable.aemeasurable
    (f := average (posTest n)) (by rw [hn.map_eq]; exact (pos_integrable d n).aestronglyMeasurable)
  rw [hn.map_eq] at he
  simp_rw [posTest_neg h] at he
  rw [integral_sub (power_integral d _).1 (pos_integrable d _),(power_integral d _).2] at he
  unfold posMoment
  linarith

theorem moment_even (d : ℕ) (h : Even n) : posMoment d n = absMean d n / 2 := by
  have he : absMean d n = 2*posMoment d n - expect d (T d (n+1)) := by
    rw [absMean,posMoment,← (power_integral d (n+1)).2,
      ← integral_const_mul,← integral_sub ((pos_integrable d n).const_mul _) (power_integral d _).1]
    exact integral_congr_ae (ae_of_all _ fun g => avg_abs_eq g n)
  rw [expect_odd d (h.add_odd (by decide : Odd 1))] at he
  linarith

/-! ## Quantitative mean estimates -/

theorem moment_zero (d : ℕ) : posMoment d 0 = absMean d 0 / 2 :=
  moment_even d (by decide)

theorem moment_one (hd : 0 < d) : posMoment d 1 = (1+(d:ℝ)⁻¹)/2 := by
  rw [moment_odd d (by decide : Odd 1),E2 hd]

theorem moment_two (d : ℕ) : posMoment d 2 = absMean d 2 / 2 :=
  moment_even d (by decide)

theorem moment_three (hd : 0 < d) :
    posMoment d 3 = (2 + 5*(d:ℝ)⁻¹ + 5*(d:ℝ)⁻¹ ^ 2)/2 := by
  rw [moment_odd d (by decide : Odd 3),E4 hd]

theorem moment_zero_log (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, |posMoment d 0 - 4/(3*π)| ≤ (log (d:ℝ)^k)⁻¹/2 := by
  filter_upwards [abs_error_log (Or.inl rfl) k] with d h
  rw [moment_zero,show 4/(3*π) = absLimit 0 / 2 by rw [absLimit_zero]; ring,
    ← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem moment_two_log (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, |posMoment d 2 - 32/(15*π)| ≤ (log (d:ℝ)^k)⁻¹/2 := by
  filter_upwards [abs_error_log (Or.inr rfl) k] with d h
  rw [moment_two,show 32/(15*π) = absLimit 2 / 2 by rw [absLimit_two]; ring,
    ← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem center_eq (d : ℕ) : absMean d 0 = √2 * traceCenter d := by
  have he (g : MatE d) : average (posTest 0) g = √2*(traceSupport g/d) := by
    have h := average_outerF g
    rw [show average outerF g = 2*average (posTest 0) g from ?_] at h
    · linarith only [h]
    rw [average,average,mul_left_comm (2:ℝ),Finset.mul_sum _ _ (2:ℝ)]
    simp only [posTest,pow_zero,one_mul,outerF,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
      mul_zero]
  have h := moment_zero d
  unfold posMoment at h
  simp_rw [he] at h
  rw [integral_const_mul,integral_div] at h
  rw [traceCenter,meanPositiveTrace]
  linarith only [h]

theorem center_rate (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, |traceCenter d - 4*√2/(3*π)| ≤ (log (d:ℝ)^k)⁻¹ := by
  filter_upwards [abs_error_log (Or.inl rfl) k] with d h
  have he : absMean d 0 - absLimit 0 = √2 * (traceCenter d - 4*√2/(3*π)) := by
    rw [center_eq,absLimit_zero]
    field_simp
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [he,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))).trans h

end EllipsoidFitting.CriticalCLT.GOE.Resolvent
