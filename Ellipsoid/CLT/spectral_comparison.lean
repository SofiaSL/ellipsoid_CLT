import Ellipsoid.CLT.spectral_sample

/-! # The support comparison with trace errors removed -/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory Real Finset
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow
variable {d m : ℕ} {T : Set (MatE d)} (hT : ∀ v ∈ T, ‖v‖ ≤ 1) (hz : 0 ∈ T)
theorem cost_norm (hd : 0 < d) (A : Mat d) :
    ‖ofMat A - ofMat (centerSpectrum A)‖ ≤ cost A := by
  have h : ofMat A - ofMat (centerSpectrum A) = ofMat ((A.trace / d) • (1 : Mat d)) := by
    change ofMat (A - (A - _)) = _
    rw [sub_sub_cancel]
  rw [h,norm_scalar,identity_norm,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),cost]
  apply le_of_eq
  field_simp
  rw [sq_sqrt (by positivity)]

include hT hz

theorem centering_error (hd : 0 < d) (A : Mat d) :
    |support T A - support T (centerSpectrum A)| ≤ cost A := by
  have h := (supOnE_lipschitz hT ⟨0,hz⟩).dist_le_mul (ofMat A) (ofMat (centerSpectrum A))
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul] at h
  exact h.trans (cost_norm hd A)

theorem support_mean_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hd : 0 < d) {X : Ω → Mat d} (hx : Measurable X)
    (hi : Integrable (fun z => support T (centerSpectrum (X z))) μ)
    (hc : Integrable (fun z => cost (X z)) μ) :
    Integrable (fun z => support T (X z)) μ ∧
    |(∫ z, support T (X z) ∂μ) - ∫ z, support T (centerSpectrum (X z)) ∂μ| ≤
      ∫ z, cost (X z) ∂μ := by
  have h (z : Ω) := centering_error hT hz hd (X z)
  have ha : Integrable (fun z => support T (X z)) μ := by
    refine (hi.add hc).mono' ((support_continuous hT hz).measurable.comp hx).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (support_bounds hT hz _).1,Pi.add_apply,add_comm]
    exact sub_le_iff_le_add.mp (le_trans (le_abs_self _) (h z))
  refine ⟨ha,?_⟩
  rw [← integral_sub ha hi,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hc (ae_of_all _ fun z => h z)

omit hT hz in
private lemma remove_errors {x y x' y' e a b t : ℝ}
    (hx : |x-x'| ≤ a) (hy : |y-y'| ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : t*x' ≤ y'+e) : t*x ≤ y + (a+b+e) := by
  have ha : 0 ≤ a := (abs_nonneg _).trans hx
  have ha' := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 ht
  nlinarith [(abs_le.mp hy).1]

theorem sample_center_error {w : Fin m → ℝ} (hd : 0 < d)
    (hw : ∑ i, w i^2 = 1) (b : ℝ) :
    |(∫ z, support T (sampleMatrix w b z) ∂pilotLawMeasure d m) -
      (∫ z, support T (blockMatrix w b z) ∂pilotLawMeasure d m)| ≤
        1 + |(∑ i, w i) * ((1-b)*d/√2)| / √d := by
  have hc := cost_sample hd hw b
  exact (support_mean_shift hT hz hd (raw_meas d w b)
    (support_integrable hT hz w b) hc.1).2.trans hc.2

theorem corrected_support_int {q p : ℝ} (hd : 2 ≤ d) (hq : |q| ≤ 1) (hp : |p| ≤ 1) :
    Integrable (fun g => support T (correctedGOE q p g)) (stdGaussian (MatE d)) :=
  ((memLp_two_iff_integrable_sq ((support_continuous hT hz).measurable.comp
    (corrected_meas d q p)).aestronglyMeasurable).mpr
      (support_moment hT hz hd hq hp).1).integrable (by norm_num)

/-- Restore the scalar parts after comparing centered supports.
Paper: Two applications of the comparison, deterministic weights. -/
theorem comparison {w : Fin m → ℝ} (hw : ∑ i, w i^2 = 1) (b : ℝ) {q p : ℝ}
    (hd : 2 ≤ d) (hq : |q| ≤ 1) (hp : |p| ≤ 1) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h : (1-x)*(∫ g, support T (correctedGOE q p g) ∂stdGaussian (MatE d)) ≤
      (∫ v, support T (blockMatrix w b v) ∂pilotLawMeasure d m) + 3201/(d:ℝ)^2) :
    (1-x)*(∫ g, support T (polyGOE q p g) ∂stdGaussian (MatE d)) ≤
      (∫ v, support T (sampleMatrix w b v) ∂pilotLawMeasure d m) +
        (140 + (1 + |(∑ i, w i) * ((1-b)*d/√2)| / √d) + 3201/(d:ℝ)^2) := by
  have hd' : 0 < d := by omega
  have hg : Measurable (polyGOE (d:=d) q p) := by
    have hh := continuous_toMat (d:=d)
    apply Continuous.measurable
    unfold polyGOE corrected symPart; fun_prop
  have hc := cost_poly hd' hq hp
  exact remove_errors ((support_mean_shift hT hz hd' hg
    (corrected_support_int hT hz hd hq hp) hc.1).2.trans hc.2)
    (sample_center_error hT hz hd' hw b) (sub_nonneg.mpr hx') (sub_le_self _ hx) h

end EllipsoidFitting.CriticalCLT.Spectral
