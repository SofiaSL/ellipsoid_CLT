import roadmap.ellipsoid_clt_models
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian radial moments and interval probabilities

The polar integral gives the moments of the Gaussian squared radius, its dimension
shifts under weighting, and interval bounds for the radius and its reciprocal.
-/

set_option maxHeartbeats 1500000

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Filter Set WithLp
open scoped BigOperators Topology ENNReal NNReal Real
namespace EllipsoidFitting.CriticalCLT

private lemma map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (ν : Measure β) (hμ : μ.map e = ν)
    (q : β → ℝ≥0∞) (hq : Measurable q) :
    (μ.withDensity (q ∘ e)).map e = ν.withDensity q := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (hs.preimage e.measurable),
    withDensity_apply _ hs, ← hμ, Measure.restrict_map e.measurable hs]
  simpa only [Function.comp_def] using
    (lintegral_map (μ := μ.restrict (e ⁻¹' s)) hq e.measurable).symm

private lemma volume_density_fin (n : ℕ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun g => ∏ i, (gaussianPDF 0 1 : ℝ → ℝ≥0∞) (g i)) := by
  induction n with
  | zero =>
      simp only [Finset.prod_empty, withDensity_const, one_smul, volume_pi]
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
      have hconst : (fun g : Fin 0 → ℝ => ∏ i, (gaussianPDF 0 1 : ℝ → ℝ≥0∞) (g i)) =
          (fun _ => 1) := by funext g; simp
      rw [hconst, withDensity_const, one_smul]
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0
      have hv := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      apply e.measurableEmbedding.map_injective
      rw [hp.map_eq]
      have hden := map_withDensity_equiv e volume volume hv.map_eq
        (fun z : ℝ × (Fin n → ℝ) => (gaussianPDF 0 1 z.1) * ∏ i, gaussianPDF 0 1 (z.2 i))
        (by fun_prop)
      have hprod : (fun z : Fin (n + 1) → ℝ =>
          ∏ i, (gaussianPDF 0 1 : ℝ → ℝ≥0∞) (z i)) =
          (fun z : ℝ × (Fin n → ℝ) => (gaussianPDF 0 1 z.1) * ∏ i, gaussianPDF 0 1 (z.2 i)) ∘ e := by
        funext g
        rw [Fin.prod_univ_succAbove _ 0]
        rfl
      rw [hprod, hden]
      nth_rewrite 1 [gaussianReal_of_var_ne_zero (μ := 0) (v := 1) (by norm_num)]
      refine (congrArg (fun μ : Measure (Fin n → ℝ) =>
        (volume.withDensity (gaussianPDF 0 1)).prod μ) ih).trans ?_
      exact prod_withDensity (measurable_gaussianPDF 0 1) (by fun_prop)

private def gaussRadial (a : ℝ) : ℝ := ∫ y in Ioi (0 : ℝ), y ^ a * Real.exp (-(y ^ 2 / 2))

private lemma gaussRadial_eq {a : ℝ} (ha : -1 < a) :
    gaussRadial a = 2 ^ (a / 2 - 1 / 2) * Real.Gamma (a / 2 + 1 / 2) := by
  let A := a / 2 - 1 / 2
  let g := fun u : ℝ => (1 / 2) * u ^ A * Real.exp (-(u / 2))
  have h := integral_comp_rpow_Ioi g (p := 2) (by norm_num)
  have hleft : (∫ y in Ioi (0 : ℝ), (|(2 : ℝ)| * y ^ ((2 : ℝ) - 1)) • g (y ^ (2 : ℝ))) =
      gaussRadial a := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy0 : 0 < y := hy
    dsimp [g, A, gaussRadial]
    rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le]
    simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2), Nat.cast_ofNat]
    have hexp : (2 : ℝ) * (a / 2 - 1 / 2) = a - 1 := by ring
    rw [hexp]
    have hyPow : y ^ a = y * y ^ (a - 1) := by
      rw [show a = 1 + (a - 1) by ring, Real.rpow_add hy0, Real.rpow_one]
      congr 2
      ring
    have hy' : y * (y ^ (a - 1) * Real.exp (-(y ^ 2 / 2))) =
        y ^ a * Real.exp (-(y ^ 2 / 2)) := by rw [hyPow]; ring
    norm_num [Real.rpow_one]
    rw [← hy']
    ring_nf
  rw [hleft] at h
  have hA : 0 < A + 1 := by dsimp [A]; linarith
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  rw [h]
  dsimp [g]
  simp_rw [mul_assoc]
  have hgint := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := A + 1) (r := 1 / 2) hA hr
  rw [show A + 1 - 1 = A by ring] at hgint
  rw [integral_const_mul, show (∫ y in Ioi (0 : ℝ), y ^ A * Real.exp (-(y / 2))) =
    (1 / (1 / 2 : ℝ)) ^ (A + 1) * Real.Gamma (A + 1) by
      simpa only [one_div, mul_comm, div_eq_mul_inv, one_mul] using hgint]
  have hA' : A + 1 = a / 2 + 1 / 2 := by dsimp [A]; ring
  rw [hA']
  have hpow : (1 / (1 / 2 : ℝ)) ^ (a / 2 + 1 / 2) = 2 ^ (a / 2 + 1 / 2) := by norm_num
  rw [hpow]
  rw [show (a / 2 + 1 / 2) = (a / 2 - 1 / 2) + 1 by ring]
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  ring

private lemma gaussRadial_add_two {a : ℝ} (ha : -1 < a) :
    gaussRadial (a + 2) = (a + 1) * gaussRadial a := by
  rw [gaussRadial_eq (by linarith : -1 < a + 2), gaussRadial_eq ha]
  have hA : a / 2 + 1 / 2 ≠ 0 := by linarith
  have hga : (a + 2) / 2 + 1 / 2 = (a / 2 + 1 / 2) + 1 := by ring
  rw [hga, Real.Gamma_add_one hA]
  rw [show (a + 2) / 2 - 1 / 2 = a / 2 + 1 / 2 by ring]
  have hpos : (0 : ℝ) < 2 := by norm_num
  rw [show (a / 2 + 1 / 2) = (a / 2 - 1 / 2) + 1 by ring, Real.rpow_add hpos,
    Real.rpow_one]
  ring_nf

private def normalConst (d : ℕ) : ℝ := (Real.sqrt (2 * Real.pi)) ^ d

private lemma stdGaussian_density (d : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))) = (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
      (fun x => ∏ i, (gaussianPDF 0 1 : ℝ → ℝ≥0∞) (x i)) := by
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    { toEquiv := (WithLp.equiv 2 (Fin d → ℝ)).symm
      measurable_toFun := WithLp.measurable_toLp 2 (Fin d → ℝ)
      measurable_invFun := WithLp.measurable_ofLp 2 (Fin d → ℝ) }
  have hv : (volume : Measure (Fin d → ℝ)).map e =
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := (PiLp.volume_preserving_toLp (Fin d)).map_eq
  have hden := map_withDensity_equiv e volume volume hv
    (fun x : EuclideanSpace ℝ (Fin d) => ∏ i, (gaussianPDF 0 1 : ℝ → ℝ≥0∞) (x i))
    (by fun_prop)
  rw [← map_pi_eq_stdGaussian, volume_density_fin]
  exact hden

private lemma density_toReal {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (∏ i, (gaussianPDF 0 1 : ℝ → ℝ≥0∞) (x i)).toReal =
      (normalConst d)⁻¹ * Real.exp (-(‖x‖ ^ 2 / 2)) := by
  rw [ENNReal.toReal_prod]
  simp_rw [toReal_gaussianPDF, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero, div_one]
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ = ((Real.sqrt (2 * Real.pi))⁻¹) ^ d *
        ∏ i, Real.exp (-(x i ^ 2 / 2)) := by
      rw [show ((Real.sqrt (2 * Real.pi))⁻¹) ^ d =
        ∏ _i : Fin d, (Real.sqrt (2 * Real.pi))⁻¹ by simp]
      rw [Finset.prod_mul_distrib]
      congr 3 <;> simp [neg_div]
    _ = _ := by
      have hexp : (∏ i, Real.exp (-(x i ^ 2 / 2))) = Real.exp (-(‖x‖ ^ 2 / 2)) := by
        rw [← Real.exp_sum, EuclideanSpace.real_norm_sq_eq]
        congr 1
        simp [← Finset.sum_div, neg_div]
      rw [hexp]
      simp [normalConst, ← _root_.mul_inv_rev, ← inv_pow, EuclideanSpace.real_norm_sq_eq,
        mul_comm]

/-- The moment of `‖X‖ ^ a` under a `d`-dimensional standard Gaussian. -/
def radialMoment (d : ℕ) (a : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ a ∂stdGaussian (EuclideanSpace ℝ (Fin d))

private def radialFactor (d : ℕ) : ℝ :=
  (normalConst d)⁻¹ * (d : ℝ) *
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)

private lemma integral_stdGaussian_norm {d : ℕ} (hd : 0 < d) (f : ℝ → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin d), f ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      radialFactor d * ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * Real.exp (-(y ^ 2 / 2)) * f y := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let q : EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun x =>
    (∏ i, (gaussianPDF 0 1 : ℝ → ℝ≥0∞) (x i)).toNNReal
  have hq : (fun x : EuclideanSpace ℝ (Fin d) => ∏ i, (gaussianPDF 0 1 : ℝ → ℝ≥0∞) (x i)) =
      fun x => (q x : ℝ≥0∞) := by
    funext x
    exact (ENNReal.coe_toNNReal (ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top)).symm
  rw [stdGaussian_density, hq, integral_withDensity_eq_integral_smul (by fun_prop)]
  have hqn (x : EuclideanSpace ℝ (Fin d)) : (q x : ℝ) =
      (normalConst d)⁻¹ * Real.exp (-(‖x‖ ^ 2 / 2)) := by
    change ((q x : ℝ≥0∞)).toReal = _
    rw [show (q x : ℝ≥0∞) = ∏ i, (gaussianPDF 0 1 : ℝ → ℝ≥0∞) (x i) from (congrFun hq x).symm]
    exact density_toReal x
  simp_rw [NNReal.smul_def, hqn, smul_eq_mul]
  rw [integral_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin d)) (μ := volume)
    (fun y => (normalConst d)⁻¹ * Real.exp (-(y ^ 2 / 2)) * f y)]
  have he (y : ℝ) : y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) •
      ((normalConst d)⁻¹ * Real.exp (-(y ^ 2 / 2)) * f y) =
      (normalConst d)⁻¹ * (y ^ (d - 1) * Real.exp (-(y ^ 2 / 2)) * f y) := by
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  simp only [radialFactor, finrank_euclideanSpace_fin, smul_eq_mul]
  ring

private lemma radialMoment_eq {d : ℕ} (hd : 0 < d) (a : ℝ) : radialMoment d a =
    radialFactor d * gaussRadial ((d : ℝ) - 1 + a) := by
  rw [radialMoment, integral_stdGaussian_norm hd (fun y => y ^ a)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [mul_right_comm, ← Real.rpow_natCast y (d - 1), Nat.cast_sub (by omega : 1 ≤ d),
    Nat.cast_one, ← Real.rpow_add hy]

lemma radialMoment_add_two {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : -1 < (d : ℝ) - 1 + a) :
    radialMoment d (a + 2) = ((d : ℝ) + a) * radialMoment d a := by
  rw [radialMoment_eq hd, radialMoment_eq hd]
  have he : (d : ℝ) - 1 + (a + 2) = ((d : ℝ) - 1 + a) + 2 := by ring
  rw [he, gaussRadial_add_two ha]
  ring

private lemma integrable_radialMoment {d : ℕ} (hd : 0 < d) {a : ℝ}
    (ha : -1 < (d : ℝ) - 1 + a) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ a)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [stdGaussian_density, integrable_withDensity_iff_integrable_smul'
    (f := fun x : EuclideanSpace ℝ (Fin d) => ∏ i, (gaussianPDF 0 1 : ℝ → ℝ≥0∞) (x i))
    (g := fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ a) (by fun_prop)
    (ae_of_all _ fun x => (lt_top_iff_ne_top).2
      (ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top))]
  simp_rw [smul_eq_mul, density_toReal]
  apply (integrable_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin d)) (μ := volume)
    (f := fun y => (normalConst d)⁻¹ * Real.exp (-(y ^ 2 / 2)) * y ^ a)).mpr
  have hint := (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) ha).const_mul
    (normalConst d)⁻¹
  exact IntegrableOn.congr_fun hint
    (fun y hy => by convert (hfun y hy).symm using 1 <;> ring) measurableSet_Ioi
  where
    hfun (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
        y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) •
          ((normalConst d)⁻¹ * Real.exp (-(y ^ 2 / 2)) * y ^ a) =
        (normalConst d)⁻¹ * (y ^ ((d : ℝ) - 1 + a) * Real.exp (-(y ^ 2 / 2))) := by
      have hy0 : 0 < y := hy
      have hpow : y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) * y ^ a =
          y ^ ((d : ℝ) - 1 + a) := by
        simp only [finrank_euclideanSpace_fin]
        calc
          _ = y ^ ((d : ℝ) - 1) * y ^ a := by
            rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          _ = _ := (Real.rpow_add hy0 _ _).symm
      rw [smul_eq_mul]
      calc
        _ = (normalConst d)⁻¹ *
            ((y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) * y ^ a) *
              Real.exp (-(y ^ 2 / 2))) := by ring
        _ = _ := by rw [hpow]

private lemma integrable_standardPoint_rpow {d : ℕ} (hd : 0 < d) {a : ℝ}
    (ha : -1 < (d : ℝ) - 1 + a) :
    Integrable (fun g => (radiusSq g) ^ (a / 2)) (standardPointLaw d) := by
  let e : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun g => WithLp.toLp 2 g
  have hnorm (g : Fin d → ℝ) : (radiusSq g) ^ (a / 2) = ‖e g‖ ^ a := by
    have hr : radiusSq g = ‖e g‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq (e g)).symm
    rw [hr, ← Real.rpow_natCast_mul (show 0 ≤ ‖e g‖ from norm_nonneg _) 2 (a / 2)]
    congr 2
    ring
  let E := EuclideanSpace ℝ (Fin d)
  let em : (Fin d → ℝ) ≃ᵐ E :=
    { toEquiv := (WithLp.equiv 2 (Fin d → ℝ)).symm
      measurable_toFun := WithLp.measurable_toLp 2 (Fin d → ℝ)
      measurable_invFun := WithLp.measurable_ofLp 2 (Fin d → ℝ) }
  have hint := integrable_radialMoment hd ha
  rw [show stdGaussian E = (standardPointLaw d).map em from (map_pi_eq_stdGaussian).symm] at hint
  have ht := (integrable_map_equiv em (fun x : E => ‖x‖ ^ a)).mp hint
  have heq : (fun g => (radiusSq g) ^ (a / 2)) = (fun x : E => ‖x‖ ^ a) ∘ em := by
    funext g
    exact hnorm g
  rw [heq]
  exact ht

lemma integrable_standardPoint_inv_one {d : ℕ} (hd : 2 < d) :
    Integrable (fun g => (radiusSq g)⁻¹) (standardPointLaw d) := by
  have hint := integrable_standardPoint_rpow (d := d) (by omega : 0 < d) (a := -2) (by
    have hd' : (2 : ℝ) < d := by exact_mod_cast hd
    norm_num
    linarith)
  simpa only [show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one] using hint

lemma integrable_standardPoint_inv_two {d : ℕ} (hd : 4 < d) :
    Integrable (fun g => (radiusSq g ^ 2)⁻¹) (standardPointLaw d) := by
  have hint := integrable_standardPoint_rpow (d := d) (by omega : 0 < d) (a := -4) (by
    have hd' : (4 : ℝ) < d := by exact_mod_cast hd
    norm_num
    linarith)
  rw [show (-4 : ℝ) / 2 = -2 by norm_num] at hint
  have hRpow (g : Fin d → ℝ) : radiusSq g ^ (-2 : ℝ) = (radiusSq g ^ 2)⁻¹ := by
    rw [Real.rpow_neg (x := radiusSq g)
      (show 0 ≤ radiusSq g from Finset.sum_nonneg fun _ _ => sq_nonneg _) 2]
    exact congrArg Inv.inv (Real.rpow_natCast (radiusSq g) 2)
  simpa only [hRpow] using hint

lemma radialMoment_zero {d : ℕ} (hd : 0 < d) : radialMoment d 0 = 1 := by
  simp [radialMoment]

lemma radialMoment_neg_two {d : ℕ} (hd : 2 < d) : radialMoment d (-2) = 1 / ((d : ℝ) - 2) := by
  have h := radialMoment_add_two (by omega : 0 < d) (a := -2) (by
    have hd' : (2 : ℝ) < d := by exact_mod_cast hd
    norm_num
    linarith)
  rw [show (-2 : ℝ) + 2 = 0 by norm_num, radialMoment_zero (by omega : 0 < d)] at h
  norm_num at h
  have hd2 : (d : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < d := by exact_mod_cast hd
    linarith
  field_simp [hd2]
  simpa [sub_eq_add_neg, mul_comm] using h.symm

lemma radialMoment_neg_four {d : ℕ} (hd : 4 < d) :
    radialMoment d (-4) = 1 / (((d : ℝ) - 2) * ((d : ℝ) - 4)) := by
  have h := radialMoment_add_two (by omega : 0 < d) (a := -4) (by
    have hd' : (4 : ℝ) < d := by exact_mod_cast hd
    norm_num
    linarith)
  rw [show (-4 : ℝ) + 2 = -2 by norm_num, radialMoment_neg_two (by omega : 2 < d)] at h
  have hd2 : (d : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < d := by exact_mod_cast (by omega : 2 < d)
    linarith
  have hd4 : (d : ℝ) - 4 ≠ 0 := by
    have : (4 : ℝ) < d := by exact_mod_cast hd
    linarith
  field_simp [hd2, hd4] at h ⊢
  simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using h.symm

private lemma standardPoint_radius_rpow (d : ℕ) (a : ℝ) :
    (∫ g, (radiusSq g) ^ (a / 2) ∂standardPointLaw d) = radialMoment d a := by
  let e : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun g => WithLp.toLp 2 g
  have he : Measurable e := by fun_prop
  have hnorm (g : Fin d → ℝ) : (radiusSq g) ^ (a / 2) = ‖e g‖ ^ a := by
    have hr : radiusSq g = ‖e g‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq (e g)).symm
    rw [hr, ← Real.rpow_natCast_mul (show 0 ≤ ‖e g‖ from norm_nonneg _) 2 (a / 2)]
    congr 2
    ring
  let E := EuclideanSpace ℝ (Fin d)
  let em : (Fin d → ℝ) ≃ᵐ E :=
    { toEquiv := (WithLp.equiv 2 (Fin d → ℝ)).symm
      measurable_toFun := WithLp.measurable_toLp 2 (Fin d → ℝ)
      measurable_invFun := WithLp.measurable_ofLp 2 (Fin d → ℝ) }
  have hp : MeasurePreserving em (standardPointLaw d) (stdGaussian E) :=
    ⟨em.measurable, map_pi_eq_stdGaussian⟩
  simp_rw [hnorm]
  rw [radialMoment]
  change (∫ g, ‖e g‖ ^ a ∂standardPointLaw d) = ∫ x : E, ‖x‖ ^ a ∂stdGaussian E
  simpa [em, e, WithLp.equiv] using hp.integral_comp em.measurableEmbedding (fun x : E => ‖x‖ ^ a)

lemma integrable_standardPoint_radius_sq {d : ℕ} (hd : 0 < d) :
    Integrable (fun g => (radiusSq g)^2) (standardPointLaw d) := by
  have h := integrable_standardPoint_rpow (d := d) hd (a := 4)
    (by have : (0:ℝ) ≤ d := Nat.cast_nonneg _; linarith)
  norm_num [Real.rpow_two] at h
  exact h

lemma standardPoint_radius_sq {d : ℕ} (hd : 0 < d) :
    (∫ g, (radiusSq g)^2 ∂standardPointLaw d) = (d : ℝ) * ((d : ℝ)+2) := by
  have h := radialMoment_add_two (d := d) hd (a := 2)
    (by have : (0:ℝ) ≤ d := Nat.cast_nonneg _; linarith)
  rw [show (2 : ℝ)+2 = 4 by norm_num, ← standardPoint_radius_rpow d 4,
    ← standardPoint_radius_rpow d 2] at h
  norm_num [Real.rpow_two, Real.rpow_one] at h
  rw [h, show (∫ g : Fin d → ℝ, radiusSq g ∂standardPointLaw d) = (d : ℝ) by
    have hm : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
      simpa only [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
        sub_zero, NNReal.coe_one] using (variance_fun_id_gaussianReal (μ := 0) (v := 1))
    unfold radiusSq standardPointLaw
    rw [integral_finsetSum]
    · simp_rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1)
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^2) (gaussianReal 0 1))]
      simp [hm]
    · intro i _
      have hs : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) := by
        have hh := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow'
        simpa [norm_pow] using hh
      exact integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) hs]
  ring

lemma integrable_standardPoint_radius_pow {d : ℕ} (hd : 0 < d) (n : ℕ) :
    Integrable (fun g => (radiusSq g)^n) (standardPointLaw d) := by
  have h := integrable_standardPoint_rpow (d := d) hd (a := 2*(n : ℝ))
    (by have hdR : (0:ℝ) ≤ d := Nat.cast_nonneg _
        have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
        have hdP : (0:ℝ) < d := by exact_mod_cast hd
        linarith)
  have he : 2*(n : ℝ)/2 = (n : ℝ) := by ring
  rw [he] at h
  exact_mod_cast h

lemma standardPoint_radius_pow {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (∫ g, (radiusSq g)^n ∂standardPointLaw d) =
      ∏ i ∈ Finset.range n, ((d : ℝ)+2*i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h := radialMoment_add_two (d := d) hd (a := 2*(n : ℝ))
        (by have hdR : (0:ℝ) ≤ d := Nat.cast_nonneg _
            have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
            have hdP : (0:ℝ) < d := by exact_mod_cast hd
            linarith)
      rw [← standardPoint_radius_rpow d (2*(n : ℝ)+2),
        ← standardPoint_radius_rpow d (2*(n : ℝ))] at h
      have he1 : (2*(n : ℝ)+2)/2 = ((n+1 : ℕ) : ℝ) := by push_cast; ring
      have he2 : 2*(n : ℝ)/2 = (n : ℝ) := by ring
      rw [he1, he2] at h
      have h' : (∫ g, (radiusSq g)^(n+1) ∂standardPointLaw d) =
          ((d : ℝ)+2*n) * ∫ g, (radiusSq g)^n ∂standardPointLaw d := by exact_mod_cast h
      rw [h', ih, Finset.prod_range_succ]
      ring

lemma ae_standardPoint_radius_pos {d : ℕ} (hd : 0 < d) :
    ∀ᵐ g ∂standardPointLaw d, 0 < radiusSq g := by
  letI : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  let j : Fin d := ⟨0, hd⟩
  have h : ∀ᵐ g ∂standardPointLaw d, g j ≠ 0 := by
    exact Measure.ae_eval_ne (fun _ : Fin d => gaussianReal 0 1) j 0
  filter_upwards [h] with g hg
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hg⟩

lemma standardPoint_inv_one {d : ℕ} (hd : 2 < d) :
    (∫ g, (radiusSq g)⁻¹ ∂standardPointLaw d) = 1 / ((d : ℝ) - 2) := by
  have h := radialMoment_neg_two hd
  rw [← standardPoint_radius_rpow d (-2)] at h
  simpa only [show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one] using h

lemma standardPoint_inv_two {d : ℕ} (hd : 4 < d) :
    (∫ g, (radiusSq g ^ 2)⁻¹ ∂standardPointLaw d) =
      1 / (((d : ℝ) - 2) * ((d : ℝ) - 4)) := by
  have h := radialMoment_neg_four hd
  rw [← standardPoint_radius_rpow d (-4)] at h
  rw [show (-4 : ℝ) / 2 = -2 by norm_num] at h
  have hRpow (g : Fin d → ℝ) : radiusSq g ^ (-2 : ℝ) = (radiusSq g ^ 2)⁻¹ := by
    rw [Real.rpow_neg (x := radiusSq g)
      (show 0 ≤ radiusSq g from Finset.sum_nonneg fun _ _ => sq_nonneg _) 2]
    exact congrArg Inv.inv (Real.rpow_natCast (radiusSq g) 2)
  simp_rw [hRpow] at h
  exact h

private lemma integral_standardPoint_radius {d : ℕ} (hd : 0 < d) (f : ℝ → ℝ) :
    (∫ g, f (radiusSq g) ∂standardPointLaw d) =
      radialFactor d * ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * Real.exp (-(y ^ 2 / 2)) * f (y ^ 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let em : (Fin d → ℝ) ≃ᵐ E :=
    { toEquiv := (WithLp.equiv 2 (Fin d → ℝ)).symm
      measurable_toFun := WithLp.measurable_toLp 2 (Fin d → ℝ)
      measurable_invFun := WithLp.measurable_ofLp 2 (Fin d → ℝ) }
  have hp : MeasurePreserving em (standardPointLaw d) (stdGaussian E) :=
    ⟨em.measurable, map_pi_eq_stdGaussian⟩
  have hw (g : Fin d → ℝ) : radiusSq g = ‖em g‖ ^ 2 :=
    (EuclideanSpace.real_norm_sq_eq (em g)).symm
  simp_rw [hw]
  rw [hp.integral_comp em.measurableEmbedding (fun x => f (‖x‖ ^ 2))]
  exact integral_stdGaussian_norm hd (fun y => f (y ^ 2))

/-- Inverse squared-radius weighting lowers the Gaussian dimension by two. -/
lemma standardPoint_inv_tilt {d : ℕ} (hd : 2 < d) (f : ℝ → ℝ) :
    (∫ g, (radiusSq g)⁻¹ * f (radiusSq g) ∂standardPointLaw d) =
      (1 / ((d : ℝ) - 2)) * ∫ g, f (radiusSq g) ∂standardPointLaw (d - 2) := by
  let J := fun (h : ℝ → ℝ) =>
    ∫ y in Ioi (0 : ℝ), y ^ ((d - 2) - 1) * Real.exp (-(y ^ 2 / 2)) * h (y ^ 2)
  have hlow (h : ℝ → ℝ) : (∫ g, h (radiusSq g) ∂standardPointLaw (d - 2)) =
      radialFactor (d - 2) * J h := integral_standardPoint_radius (by omega) h
  have hhigh (h : ℝ → ℝ) : (∫ g, (radiusSq g)⁻¹ * h (radiusSq g) ∂standardPointLaw d) =
      radialFactor d * J h := by
    rw [integral_standardPoint_radius (by omega : 0 < d) (fun x => x⁻¹ * h x)]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy' : y ≠ 0 := ne_of_gt hy
    have hdim : d - 1 = ((d - 2) - 1) + 2 := by omega
    dsimp only
    rw [hdim, pow_add]
    field_simp [hy']
  -- Both integrals use the same radial kernel. Calibrate its two prefactors at the constant test.
  have hone := hlow (fun _ => 1)
  have hinv := hhigh (fun _ => 1)
  simp only [integral_const, probReal_univ, one_smul] at hone
  simp only [mul_one, standardPoint_inv_one hd] at hinv
  rw [hhigh, hlow]
  calc
    radialFactor d * J f = radialFactor d * J f * 1 := (mul_one _).symm
    _ = radialFactor d * J f * (radialFactor (d - 2) * J (fun _ => 1)) := by rw [← hone]
    _ = (radialFactor d * J (fun _ => 1)) * (radialFactor (d - 2) * J f) := by ring
    _ = _ := by rw [← hinv]

/-- Size bias by one squared Gaussian radius raises the dimension by two. -/
lemma standardPoint_sizeBias {d : ℕ} (hd : 0 < d) (f : ℝ → ℝ) :
    (∫ g, radiusSq g * f (radiusSq g) ∂standardPointLaw d) =
      (d : ℝ) * ∫ g, f (radiusSq g) ∂standardPointLaw (d + 2) := by
  have h := standardPoint_inv_tilt (d := d + 2) (by omega) (fun r => r * f r)
  have hcancel : (fun g : Fin (d + 2) → ℝ => (radiusSq g)⁻¹ * (radiusSq g * f (radiusSq g)))
      =ᵐ[standardPointLaw (d + 2)] fun g => f (radiusSq g) := by
    filter_upwards [ae_standardPoint_radius_pos (by omega : 0 < d + 2)] with g hg
    exact inv_mul_cancel_left₀ hg.ne' _
  rw [integral_congr_ae hcancel] at h
  let I (n : ℕ) := ∫ g, radiusSq g * f (radiusSq g) ∂standardPointLaw n
  change _ = _ * I (d + 2 - 2) at h
  change I d = _
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right] at h
  rw [h, ← mul_assoc, mul_one_div_cancel (by exact_mod_cast hd.ne'), one_mul]

lemma integrable_standardPoint_inv_three {d : ℕ} (hd : 6 < d) :
    Integrable (fun g => (radiusSq g ^ 3)⁻¹) (standardPointLaw d) := by
  have h := integrable_standardPoint_rpow (d := d) (by omega : 0 < d) (a := -6) (by
    have hd' : (6 : ℝ) < d := by exact_mod_cast hd
    norm_num
    linarith)
  have hRpow (g : Fin d → ℝ) : radiusSq g ^ (-3 : ℝ) = (radiusSq g ^ 3)⁻¹ := by
    rw [Real.rpow_neg (x := radiusSq g)
      (show 0 ≤ radiusSq g from Finset.sum_nonneg fun _ _ => sq_nonneg _) 3]
    exact congrArg Inv.inv (Real.rpow_natCast (radiusSq g) 3)
  rw [show (-6 : ℝ)/2 = -3 by norm_num] at h
  simpa only [hRpow] using h

lemma standardPoint_inv_three {d : ℕ} (hd : 6 < d) :
    (∫ g, (radiusSq g ^ 3)⁻¹ ∂standardPointLaw d) =
      1 / (((d : ℝ)-2) * ((d : ℝ)-4) * ((d : ℝ)-6)) := by
  have h := radialMoment_add_two (d := d) (by omega : 0 < d) (a := -6) (by
    have hd' : (6 : ℝ) < d := by exact_mod_cast hd
    norm_num
    linarith)
  rw [show (-6 : ℝ)+2 = -4 by norm_num, radialMoment_neg_four (by omega : 4 < d)] at h
  have hmp : radialMoment d (-6) =
      1 / (((d : ℝ)-2) * ((d : ℝ)-4) * ((d : ℝ)-6)) := by
    have hk : (d : ℝ)-2 ≠ 0 := by
      have : (2 : ℝ) < d := by exact_mod_cast (by omega : 2 < d)
      linarith
    have hn : (d : ℝ)-4 ≠ 0 := by
      have : (4 : ℝ) < d := by exact_mod_cast (by omega : 4 < d)
      linarith
    have hq : (d : ℝ)-6 ≠ 0 := by
      have : (6 : ℝ) < d := by exact_mod_cast hd
      linarith
    field_simp [hk, hn, hq] at h ⊢
    nlinarith only [h]
  rw [← standardPoint_radius_rpow d (-6)] at hmp
  rw [show (-6 : ℝ)/2 = -3 by norm_num] at hmp
  have hRpow (g : Fin d → ℝ) : radiusSq g ^ (-3 : ℝ) = (radiusSq g ^ 3)⁻¹ := by
    rw [Real.rpow_neg (x := radiusSq g)
      (show 0 ≤ radiusSq g from Finset.sum_nonneg fun _ _ => sq_nonneg _) 3]
    exact congrArg Inv.inv (Real.rpow_natCast (radiusSq g) 3)
  simp_rw [hRpow] at hmp
  exact hmp

/-! ## Anti-concentration of the squared radius and its reciprocal -/

private theorem radial_abs_score_le {d : ℕ} (hd : 0 < d) :
    (∫ g, |(d : ℝ) - radiusSq g| ∂standardPointLaw d) ≤ Real.sqrt (2*(d : ℝ)) := by
  let f := fun g : Fin d → ℝ => |(d : ℝ) - radiusSq g|
  let μ := standardPointLaw d
  have hm : MemLp (@radiusSq d) 2 μ := (memLp_two_iff_integrable_sq (show Measurable (@radiusSq d) from by unfold radiusSq; fun_prop).aestronglyMeasurable).2
    (integrable_standardPoint_radius_sq hd)
  have hf : MemLp f 2 μ := ((memLp_const (d : ℝ)).sub hm).norm
  have h := variance_nonneg f μ
  rw [variance_eq_sub hf] at h
  have hmean : (∫ g, radiusSq g ∂μ) = (d : ℝ) := by simpa [μ] using standardPoint_radius_pow hd 1
  have he : (∫ g, (f ^ 2) g ∂μ) = 2*(d : ℝ) := by
    have hex : (fun g => (f ^ 2) g) =
        fun g => (radiusSq g)^2 - (2*(d : ℝ))*radiusSq g + (d : ℝ)^2 := by
      funext g
      simp only [Pi.pow_apply, f, sq_abs]
      ring
    have hlin : Integrable (fun g => 2*(d : ℝ)*radiusSq g) μ :=
      (hm.integrable (by norm_num)).const_mul _
    rw [hex, integral_add (f := fun g => (radiusSq g)^2 - 2*(d : ℝ)*radiusSq g)
      (g := fun _ => (d : ℝ)^2) (hm.integrable_sq.sub hlin) (integrable_const _),
      integral_sub hm.integrable_sq hlin,
      integral_const_mul, hmean, integral_const]
    simp only [probReal_univ, one_smul, μ, standardPoint_radius_sq hd]
    ring
  rw [he] at h
  exact (Real.le_sqrt (integral_nonneg fun _ => abs_nonneg _) (by positivity)).mpr (by linarith)

/-- Integrate the derivative of the radial kernel from zero to bound its maximum. -/
private theorem radial_peak_unscaled {d : ℕ} (hd : 0 < d) {y : ℝ} (hy : 0 ≤ y) :
    y^d * Real.exp (-(y^2/2)) ≤
      ∫ z in Ioi (0 : ℝ), z^(d-1)*Real.exp (-(z^2/2))*|(d : ℝ)-z^2| := by
  let w := fun z : ℝ => z^(d-1)*Real.exp (-(z^2/2))
  let v := fun z : ℝ => ((d : ℝ)-z^2)*w z
  have hd1 : d-1+1 = d := by omega
  have hder (z : ℝ) : HasDerivAt (fun x : ℝ => x^d * Real.exp (-(x^2/2))) (v z) z := by
    have ht := (hasDerivAt_pow d z).mul ((((hasDerivAt_pow 2 z).div_const 2).neg).exp)
    convert ht using 1
    dsimp only [v, w, Pi.neg_apply]
    rw [← hd1, pow_succ (n := d-1), hd1]
    push_cast
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hder z)
    (show IntervalIntegrable v volume 0 y from (by dsimp [v, w]; fun_prop : Continuous v).intervalIntegrable ..)
  rw [intervalIntegral.integral_of_le hy, zero_pow hd.ne', zero_mul, sub_zero] at hFTC
  rw [← hFTC]
  have hker (n : ℕ) : IntegrableOn (fun z : ℝ => z^n*Real.exp (-(z^2/2))) (Ioi 0) := by
    simpa only [Real.rpow_natCast, neg_mul, neg_div, div_eq_inv_mul, mul_one] using
      integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ)<1/2)
        (by have := Nat.cast_nonneg (α := ℝ) n; linarith : -1<(n:ℝ))
  have hiv : IntegrableOn v (Ioi 0) := by
    apply (((hker (d-1)).const_mul (d : ℝ)).sub (hker (d-1+2))).congr
    filter_upwards with z
    simp only [v, w, Pi.sub_apply, pow_add]
    ring
  have h := (le_abs_self _).trans
    (abs_integral_le_integral_abs (μ := volume.restrict (Ioc 0 y)) (f := v))
  apply h.trans
  refine (setIntegral_mono_set (s := Ioc 0 y) (t := Ioi 0) hiv.abs ?_
    (Eventually.of_forall fun _ hx => hx.1)).trans_eq ?_
  · exact Eventually.of_forall fun _ => abs_nonneg _
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    have hw : 0 ≤ w z := by dsimp [w]; have : 0 ≤ z := le_of_lt hz; positivity
    simp [v, abs_mul, abs_of_nonneg hw, w, mul_comm]

private lemma radial_peak_le {d : ℕ} (hd : 0 < d) {y : ℝ} (hy : 0 ≤ y) :
    radialFactor d * (y^d * Real.exp (-(y^2/2))) ≤ Real.sqrt (2*(d : ℝ)) := by
  have hc : 0 ≤ radialFactor d := by unfold radialFactor normalConst; positivity
  have h := mul_le_mul_of_nonneg_left (radial_peak_unscaled hd hy) hc
  rw [← integral_standardPoint_radius hd (fun r => |(d : ℝ)-r|)] at h
  exact h.trans (radial_abs_score_le hd)

/-- Weighting by the inverse squared radius cancels two powers in the Jacobian
of the change of variables from the Gaussian norm to its inverse square. -/
private lemma standardPoint_invRadius_weighted_band {k : ℕ} (hk : 0 < k) {a b : ℝ} (hab : a ≤ b) :
    (∫ g, (radiusSq g)⁻¹ * (Icc a b).indicator (1 : ℝ → ℝ) ((radiusSq g)⁻¹) ∂standardPointLaw k) ≤
      Real.sqrt (2*(k : ℝ))/2 * (b-a) := by
  let I := (Icc a b).indicator (1 : ℝ → ℝ)
  let K := Real.sqrt (2*(k : ℝ))/2
  let q (t : ℝ) := (Real.sqrt t)⁻¹
  let F (t : ℝ) := radialFactor k * ((q t)^k * Real.exp (-((q t)^2/2))) / 2 * I t
  have hc : 0 ≤ radialFactor k := by unfold radialFactor normalConst; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hI (t : ℝ) : 0 ≤ I t := indicator_nonneg (fun _ _ => zero_le_one) _
  have hid : (∫ g, (radiusSq g)⁻¹ * I ((radiusSq g)⁻¹) ∂standardPointLaw k) =
      ∫ t in Ioi (0 : ℝ), F t := by
    rw [integral_standardPoint_radius hk (fun r => r⁻¹*I r⁻¹), ← integral_const_mul,
      ← integral_comp_rpow_Ioi F (p := -2) (by norm_num)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy0 : 0 < y := hy
    have hq : q ((y^2)⁻¹) = y := by simp [q, Real.sqrt_inv, Real.sqrt_sq hy0.le]
    have hpow : y^k = y^(k-1)*y := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    norm_num only [abs_neg, abs_of_pos (by norm_num : (0 : ℝ)<2), show (-2:ℝ)-1 = -3 by norm_num,
      Real.rpow_neg hy0.le, Real.rpow_ofNat, smul_eq_mul]
    simp only [F, hq, hpow]
    field_simp [hy0.ne']
  rw [hid]
  have hfi : Integrable (fun t => K * I t) := (integrable_indicator_iff measurableSet_Icc |>.mpr
    (integrableOn_const (μ := volume) (s := Icc a b) (measure_Icc_lt_top.ne))).const_mul K
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), K * I t := by
      apply setIntegral_mono_of_nonneg _ _ hfi.integrableOn
      · intro t ht
        dsimp only [F]
        have hq : 0 ≤ q t := inv_nonneg.mpr (Real.sqrt_nonneg _)
        positivity [hI t]
      · intro t _
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (radial_peak_le hk (inv_nonneg.mpr (Real.sqrt_nonneg t))) (by norm_num)) (hI t)
    _ ≤ ∫ t, K * I t := setIntegral_le_integral hfi (ae_of_all _ fun t => mul_nonneg hK (hI t))
    _ = _ := by rw [integral_const_mul, integral_indicator_one measurableSet_Icc,
      Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab)]

/-- The reciprocal of a Gaussian squared radius has interval probabilities bounded
by the interval length times an explicit dimension-dependent constant. -/
theorem standardPoint_invRadius_band {d : ℕ} (hd : 0 < d) {a b : ℝ} (hab : a ≤ b) :
    (standardPointLaw d).real {g | a ≤ (radiusSq g)⁻¹ ∧ (radiusSq g)⁻¹ ≤ b} ≤
      (d : ℝ) * Real.sqrt (2*((d : ℝ)+2)) / 2 * (b-a) := by
  let I := (Icc a b).indicator (1 : ℝ → ℝ)
  have hm : Measurable (@radiusSq d) := by unfold radiusSq; fun_prop
  have hs : MeasurableSet {g : Fin d → ℝ | a ≤ (radiusSq g)⁻¹ ∧ (radiusSq g)⁻¹ ≤ b} :=
    measurableSet_Icc.preimage hm.inv
  have he := standardPoint_sizeBias hd (fun r => r⁻¹ * I r⁻¹)
  have hi : (fun g : Fin d → ℝ => radiusSq g * ((radiusSq g)⁻¹ * I ((radiusSq g)⁻¹))) =ᵐ[standardPointLaw d]
      {g : Fin d → ℝ | a ≤ (radiusSq g)⁻¹ ∧ (radiusSq g)⁻¹ ≤ b}.indicator (1 : (Fin d → ℝ) → ℝ) := by
    filter_upwards [ae_standardPoint_radius_pos hd] with g hg
    rw [mul_inv_cancel_left₀ hg.ne']
    by_cases h : (radiusSq g)⁻¹ ∈ Icc a b <;> simp [I, Set.indicator, h, ← Set.mem_Icc]
  rw [← integral_indicator_one hs, ← integral_congr_ae hi, he]
  have hb := mul_le_mul_of_nonneg_left (standardPoint_invRadius_weighted_band (k := d+2) (by omega) hab)
    (Nat.cast_nonneg d (α := ℝ))
  exact hb.trans_eq (by push_cast; ring)

/-- A multiplicative interval for a Gaussian squared radius has probability bounded
by its logarithmic length times the root-mean-square radial score. -/
theorem standardPoint_radiusSq_band {d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (standardPointLaw d).real {g | a ≤ radiusSq g ∧ radiusSq g ≤ b} ≤
      Real.sqrt (2*(d : ℝ))/2 * Real.log (b/a) := by
  let I := (Icc a b).indicator (1 : ℝ → ℝ)
  let J := Icc (Real.log a/2) (Real.log b/2)
  let K := Real.sqrt (2*(d : ℝ))
  have hb := ha.trans_le hab
  have hlog := Real.log_le_log ha hab
  have hmeas : Measurable (@radiusSq d) := by unfold radiusSq; fun_prop
  have hs : MeasurableSet {g : Fin d → ℝ | a ≤ radiusSq g ∧ radiusSq g ≤ b} :=
    measurableSet_Icc.preimage hmeas
  have hi : {g : Fin d → ℝ | a ≤ radiusSq g ∧ radiusSq g ≤ b}.indicator (1 : (Fin d → ℝ) → ℝ)
      = fun g => I (radiusSq g) := by
    funext g
    by_cases h : radiusSq g ∈ Icc a b <;> simp [I, Set.indicator, h, ← Set.mem_Icc]
  have hmem (x : ℝ) : (Real.exp x)^2 ∈ Icc a b ↔ x ∈ J := by
    change a ≤ (Real.exp x)^2 ∧ _ ↔ _ ≤ _ ∧ _ ≤ _
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.log_le_log_iff ha (Real.exp_pos _),
      ← Real.log_le_log_iff (Real.exp_pos _) hb, Real.log_exp]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have hJ : Integrable (J.indicator (fun _ : ℝ => K)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  rw [← integral_indicator_one hs, hi, integral_standardPoint_radius hd I, ← integral_const_mul,
    ← integral_comp_exp]
  calc
    _ ≤ ∫ x, J.indicator (fun _ => K) x := by
      refine integral_mono_of_nonneg ?_ hJ ?_
      · filter_upwards with x
        have hI : 0 ≤ I ((Real.exp x)^2) := indicator_nonneg (fun _ _ => zero_le_one) _
        have hc : 0 ≤ radialFactor d := by unfold radialFactor normalConst; positivity
        simp only [Pi.zero_apply, smul_eq_mul]
        positivity
      · filter_upwards with x
        by_cases hx : x ∈ J
        · rw [indicator_of_mem hx]
          have hin : I ((Real.exp x)^2) = 1 := indicator_of_mem ((hmem x).mpr hx) _
          simp only [smul_eq_mul, hin, mul_one]
          have he := radial_peak_le hd (Real.exp_pos x).le
          have hn : (Real.exp x)^d = (Real.exp x)^(d-1)*(Real.exp x) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hn] at he
          exact (le_of_eq (by ring)).trans he
        · rw [indicator_of_notMem hx]
          have hin : I ((Real.exp x)^2) = 0 := indicator_of_notMem (fun h => hx ((hmem x).mp h)) _
          simp [hin]
    _ = _ := by
      rw [integral_indicator_const K measurableSet_Icc, Real.volume_real_Icc,
        max_eq_left (by linarith : 0 ≤ Real.log b/2 - Real.log a/2), Real.log_div hb.ne' ha.ne']
      simp only [smul_eq_mul, K]
      ring

end EllipsoidFitting.CriticalCLT
