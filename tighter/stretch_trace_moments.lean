import tighter.stretch_conditional
import tighter.chi_square

/-!
# Eighth moments of the anchor trace `⟨Z, I⟩ = Tr Z` for both row laws (worker A08)

Unconditional. For `Z ∼ featLaw d` (actual feature) and `Z ∼ frobGaussPoint d` (Gaussian
reference feature): `E (Tr Z)^8 ≤ 8! · 4^8 · 4`. Method: `x^8 ≤ 8! 4^8 (e^{x/4} + e^{-x/4})`
and explicit moment generating functions (chi-square for `W`, Gaussian for `G`).
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology Real
open scoped ENNReal NNReal

namespace EllipsoidFitting.TighterWindow.Stretch

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Upper

/-- The moment constant `K₈ = 8! · 4⁸ · 4`. -/
noncomputable def K8 : ℝ := (Nat.factorial 8 : ℝ) * 4 ^ 8 * 4

theorem K8_pos : 0 < K8 := by unfold K8; positivity

theorem pow8_le_exp (x : ℝ) :
    x ^ 8 ≤ (Nat.factorial 8 : ℝ) * 4 ^ 8 * (exp (x / 4) + exp (-x / 4)) := by
  have h0 : 0 ≤ |x| / 4 := by positivity
  have h1 := pow_div_factorial_le_exp (|x| / 4) h0 8
  have hf : (0 : ℝ) < (Nat.factorial 8 : ℝ) := by positivity
  rw [div_le_iff₀ hf] at h1
  have h2 : exp (|x| / 4) ≤ exp (x / 4) + exp (-x / 4) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [exp_pos (-x / 4)]
    · rw [abs_of_nonpos hx, neg_div]; linarith [exp_pos (x / 4)]
  have h3 : x ^ 8 = 4 ^ 8 * (|x| / 4) ^ 8 := by
    rw [div_pow, mul_div_cancel₀ _ (by positivity), ← abs_pow]
    exact (abs_of_nonneg (by positivity)).symm
  rw [h3]
  have : (|x| / 4) ^ 8 ≤ exp (|x| / 4) * (Nat.factorial 8 : ℝ) := h1
  nlinarith [exp_pos (|x| / 4)]

/-- If `E e^{±x/4} ≤ 2` (with integrability), then `E x^8 ≤ K₈`. -/
theorem integral_pow8_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X)
    (hp : Integrable (fun ω => exp (X ω / 4)) μ) (hm : Integrable (fun ω => exp (-X ω / 4)) μ)
    (hp2 : ∫ ω, exp (X ω / 4) ∂μ ≤ 2) (hm2 : ∫ ω, exp (-X ω / 4) ∂μ ≤ 2) :
    Integrable (fun ω => X ω ^ 8) μ ∧ ∫ ω, X ω ^ 8 ∂μ ≤ K8 := by
  have hsum : Integrable (fun ω => (Nat.factorial 8 : ℝ) * 4 ^ 8 *
      (exp (X ω / 4) + exp (-X ω / 4))) μ := (hp.add hm).const_mul _
  have hint : Integrable (fun ω => X ω ^ 8) μ := by
    refine hsum.mono' (by fun_prop) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow8_le_exp _
  refine ⟨hint, ?_⟩
  calc ∫ ω, X ω ^ 8 ∂μ ≤ ∫ ω, (Nat.factorial 8 : ℝ) * 4 ^ 8 *
        (exp (X ω / 4) + exp (-X ω / 4)) ∂μ :=
        integral_mono hint hsum fun ω => pow8_le_exp _
    _ = (Nat.factorial 8 : ℝ) * 4 ^ 8 * ((∫ ω, exp (X ω / 4) ∂μ) + ∫ ω, exp (-X ω / 4) ∂μ) := by
        rw [integral_const_mul, integral_add hp hm]
    _ ≤ (Nat.factorial 8 : ℝ) * 4 ^ 8 * (2 + 2) := by gcongr
    _ = K8 := by unfold K8; ring

/-! ### Scalar bounds for the chi-square MGF -/

theorem exp_quarter_le_two : exp (1 / 4) ≤ 2 := by
  have h := Real.log_two_gt_d9
  calc exp (1 / 4) ≤ exp (Real.log 2) := exp_le_exp.2 (by linarith)
    _ = 2 := exp_log (by norm_num)

/-- `e^{-√d/4} (1 - 1/(2√d))^(-d/2) ≤ 2`. -/
theorem chi_mgf_plus_le {d : ℕ} (hd : 1 ≤ d) :
    exp (-(Real.sqrt d / 4)) * (1 - 2 * (1 / (4 * Real.sqrt d))) ^ (-((d : ℝ) / 2)) ≤ 2 := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  set s := Real.sqrt d with hs
  have hs1 : 1 ≤ s := by rw [hs, Real.le_sqrt (by norm_num) h0.le]; exact_mod_cast hd
  have hsd : s * s = d := Real.mul_self_sqrt h0.le
  set u := 1 / (2 * s) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 2 := by rw [hu, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have e1 : 1 - 2 * (1 / (4 * s)) = 1 - u := by rw [hu]; field_simp; ring
  rw [e1, Real.rpow_def_of_pos (by linarith), ← exp_add]
  refine le_trans (exp_le_exp.2 ?_) exp_quarter_le_two
  have hl := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - u by linarith)
  have hinv : (1 - u)⁻¹ ≤ 1 + u + 2 * u ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1 - 2 * u by linarith)]
  have hlog : -Real.log (1 - u) ≤ u + 2 * u ^ 2 := by linarith
  have hsu : s / 4 = (d / 2) * u := by rw [hu, ← hsd]; field_simp; ring
  have hdu : (d : ℝ) * u ^ 2 = 1 / 4 := by rw [hu, ← hsd]; field_simp; ring
  have : -(s / 4) + Real.log (1 - u) * (-((d : ℝ) / 2)) =
      (d / 2) * (-Real.log (1 - u) - u) := by rw [hsu]; ring
  rw [this]
  have hd2 : (0 : ℝ) ≤ d / 2 := by positivity
  have := mul_le_mul_of_nonneg_left (show -Real.log (1 - u) - u ≤ 2 * u ^ 2 by linarith) hd2
  nlinarith

/-- `e^{√d/4} (1 + 1/(2√d))^(-d/2) ≤ 2`. -/
theorem chi_mgf_minus_le {d : ℕ} (hd : 1 ≤ d) :
    exp (Real.sqrt d / 4) * (1 - 2 * (-(1 / (4 * Real.sqrt d)))) ^ (-((d : ℝ) / 2)) ≤ 2 := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  set s := Real.sqrt d with hs
  have hs1 : 1 ≤ s := by rw [hs, Real.le_sqrt (by norm_num) h0.le]; exact_mod_cast hd
  have hsd : s * s = d := Real.mul_self_sqrt h0.le
  set u := 1 / (2 * s) with hu
  have hu0 : 0 < u := by positivity
  have e1 : 1 - 2 * (-(1 / (4 * s))) = 1 + u := by rw [hu]; field_simp; ring
  rw [e1, Real.rpow_def_of_pos (by linarith), ← exp_add]
  refine le_trans (exp_le_exp.2 ?_) exp_quarter_le_two
  have hl := EllipsoidFitting.TighterWindow.sub_sq_div_two_le_log_one_add hu0.le
  have hsu : s / 4 = (d / 2) * u := by rw [hu, ← hsd]; field_simp; ring
  have hdu : (d : ℝ) * u ^ 2 = 1 / 4 := by rw [hu, ← hsd]; field_simp; ring
  have : s / 4 + Real.log (1 + u) * (-((d : ℝ) / 2)) = (d / 2) * (u - Real.log (1 + u)) := by
    rw [hsu]; ring
  rw [this]
  have hd2 : (0 : ℝ) ≤ d / 2 := by positivity
  have := mul_le_mul_of_nonneg_left (show u - Real.log (1 + u) ≤ u ^ 2 / 2 by linarith) hd2
  nlinarith

/-! ### The actual feature: `Tr W = (χ²_d - d)/√d` -/

theorem trace_featW_smul {d : ℕ} (hd : 0 < d) (g : Fin d → ℝ) :
    (featW d ((Real.sqrt d)⁻¹ • g)).trace = (chiSq d g - d) / Real.sqrt d := by
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
  unfold featW chiSq
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul, trace_smul, trace_sub, trace_vecMulVec,
    trace_one, Fintype.card_fin, smul_eq_mul, div_eq_inv_mul]
  congr 2
  simp [dotProduct, sq]

theorem exp_chi_plus {d : ℕ} (hd : 0 < d) (g : Fin d → ℝ) :
    exp ((chiSq d g - d) / Real.sqrt d / 4) =
      exp (-(Real.sqrt d / 4)) * exp (1 / (4 * Real.sqrt d) * chiSq d g) := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 h0
  have hsd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt h0.le
  rw [← exp_add]; congr 1; field_simp; nlinarith

theorem exp_chi_minus {d : ℕ} (hd : 0 < d) (g : Fin d → ℝ) :
    exp (-((chiSq d g - d) / Real.sqrt d) / 4) =
      exp (Real.sqrt d / 4) * exp (-(1 / (4 * Real.sqrt d)) * chiSq d g) := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 h0
  have hsd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt h0.le
  rw [← exp_add]; congr 1; field_simp; nlinarith

theorem featLaw_eq_map {d : ℕ} : featLaw d =
    (stdGaussianPi d).map (fun g => featW d ((Real.sqrt d)⁻¹ • g)) := by
  unfold featLaw
  rw [gaussianPoint_eq_map_smul, Measure.map_map (measurable_featW d) (by fun_prop)]
  rfl

theorem measurable_trace {d : ℕ} : Measurable fun Z : SqMat d => Z.trace :=
  (continuous_id.matrix_trace).measurable

/-- **Eighth moment of `Tr W`.** -/
theorem featLaw_trace_pow8 {d : ℕ} (hd : 1 ≤ d) :
    Integrable (fun Z : SqMat d => Z.trace ^ 8) (featLaw d) ∧
      ∫ Z, Z.trace ^ 8 ∂featLaw d ≤ K8 := by
  have hd0 : 0 < d := by omega
  have hφ : Measurable fun g : Fin d → ℝ => featW d ((Real.sqrt d)⁻¹ • g) :=
    (measurable_featW d).comp (by fun_prop)
  have ht1 : 1 / (4 * Real.sqrt d) < 1 / 2 := by
    have : 1 ≤ Real.sqrt d := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hd
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have ht2 : -(1 / (4 * Real.sqrt d)) < 1 / 2 := by
    have : 0 < 1 / (4 * Real.sqrt d) := by
      have := Real.sqrt_pos.2 (show (0 : ℝ) < d by exact_mod_cast hd0); positivity
    linarith
  have hfun1 : (fun Z : SqMat d => exp (Z.trace / 4)) ∘
      (fun g : Fin d → ℝ => featW d ((Real.sqrt d)⁻¹ • g)) =
      fun g => exp (-(Real.sqrt d / 4)) * exp (1 / (4 * Real.sqrt d) * chiSq d g) := by
    funext g; simp only [Function.comp_apply, trace_featW_smul hd0, exp_chi_plus hd0]
  have hfun2 : (fun Z : SqMat d => exp (-Z.trace / 4)) ∘
      (fun g : Fin d → ℝ => featW d ((Real.sqrt d)⁻¹ • g)) =
      fun g => exp (Real.sqrt d / 4) * exp (-(1 / (4 * Real.sqrt d)) * chiSq d g) := by
    funext g; simp only [Function.comp_apply, trace_featW_smul hd0, exp_chi_minus hd0]
  have hm1 : Measurable fun Z : SqMat d => exp (Z.trace / 4) := by
    have := measurable_trace (d := d); fun_prop
  have hm2 : Measurable fun Z : SqMat d => exp (-Z.trace / 4) := by
    have := measurable_trace (d := d); fun_prop
  have hi1 : Integrable (fun Z : SqMat d => exp (Z.trace / 4)) (featLaw d) := by
    rw [featLaw_eq_map, integrable_map_measure hm1.aestronglyMeasurable hφ.aemeasurable, hfun1]
    exact (integrable_exp_mul_chiSq d ht1).const_mul _
  have hi2 : Integrable (fun Z : SqMat d => exp (-Z.trace / 4)) (featLaw d) := by
    rw [featLaw_eq_map, integrable_map_measure hm2.aestronglyMeasurable hφ.aemeasurable, hfun2]
    exact (integrable_exp_mul_chiSq d ht2).const_mul _
  refine integral_pow8_le measurable_trace hi1 hi2 ?_ ?_
  · rw [featLaw_eq_map, integral_map hφ.aemeasurable hm1.aestronglyMeasurable]
    calc ∫ g, exp ((featW d ((Real.sqrt d)⁻¹ • g)).trace / 4) ∂stdGaussianPi d
        = ∫ g, exp (-(Real.sqrt d / 4)) * exp (1 / (4 * Real.sqrt d) * chiSq d g)
            ∂stdGaussianPi d := by
          simp only [trace_featW_smul hd0, exp_chi_plus hd0]
      _ = exp (-(Real.sqrt d / 4)) * mgf (chiSq d) (stdGaussianPi d) (1 / (4 * Real.sqrt d)) := by
          rw [integral_const_mul]; rfl
      _ ≤ 2 := by rw [mgf_chiSq d ht1]; exact chi_mgf_plus_le hd
  · rw [featLaw_eq_map, integral_map hφ.aemeasurable hm2.aestronglyMeasurable]
    calc ∫ g, exp (-(featW d ((Real.sqrt d)⁻¹ • g)).trace / 4) ∂stdGaussianPi d
        = ∫ g, exp (Real.sqrt d / 4) * exp (-(1 / (4 * Real.sqrt d)) * chiSq d g)
            ∂stdGaussianPi d := by
          simp only [trace_featW_smul hd0, exp_chi_minus hd0]
      _ = exp (Real.sqrt d / 4) * mgf (chiSq d) (stdGaussianPi d) (-(1 / (4 * Real.sqrt d))) := by
          rw [integral_const_mul]; rfl
      _ ≤ 2 := by rw [mgf_chiSq d ht2]; exact chi_mgf_minus_le hd

/-! ### The Gaussian reference feature: `Tr G = √(2/d) ∑ᵢ Xᵢᵢ` -/

theorem integral_exp_mul_gauss (c : ℝ) :
    ∫ x, exp (c * x) ∂gaussianReal 0 1 = exp (c ^ 2 / 2) := by
  have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) c
  simp only [mgf, zero_mul, NNReal.coe_one, one_mul, zero_add] at this
  exact this

/-- The map defining `frobGaussPoint`. -/
noncomputable def frobGaussMap (d : ℕ) (X : Fin d → Fin d → ℝ) : SqMat d :=
  Real.sqrt (2 / (d : ℝ)) • ((1 / 2 : ℝ) • (Matrix.of X + (Matrix.of X)ᵀ))

theorem measurable_frobGaussMap (d : ℕ) : Measurable (frobGaussMap d) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  simp only [frobGaussMap, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.of_apply, smul_eq_mul]
  have h1 : Measurable fun X : Fin d → Fin d → ℝ => X i j :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have h2 : Measurable fun X : Fin d → Fin d → ℝ => X j i :=
    (measurable_pi_apply i).comp (measurable_pi_apply j)
  exact (measurable_const.mul (measurable_const.mul (h1.add h2)))

theorem frobGaussPoint_eq (d : ℕ) : frobGaussPoint d =
    (Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin d => gaussianReal 0 1).map
      (frobGaussMap d) := rfl

theorem trace_frobGaussMap (d : ℕ) (X : Fin d → Fin d → ℝ) :
    (frobGaussMap d X).trace = ∑ i, Real.sqrt (2 / (d : ℝ)) * X i i := by
  unfold frobGaussMap
  rw [trace_smul, trace_smul, trace_add, trace_transpose, smul_eq_mul, smul_eq_mul, ← mul_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
  ring

theorem exp_trace_frobGaussMap (d : ℕ) (t : ℝ) (X : Fin d → Fin d → ℝ) :
    exp (t * (frobGaussMap d X).trace) = ∏ i, exp (t * Real.sqrt (2 / (d : ℝ)) * X i i) := by
  rw [trace_frobGaussMap, mul_sum, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => by ring_nf

theorem gauss_diag_prod_exp {d : ℕ} (c : ℝ) :
    Integrable (fun X : Fin d → Fin d → ℝ => ∏ i, exp (c * X i i))
        (Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin d => gaussianReal 0 1) ∧
      ∫ X, ∏ i, exp (c * X i i)
        ∂(Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin d => gaussianReal 0 1) =
        exp (c ^ 2 / 2) ^ d := by
  have hrow : ∀ i : Fin d, Integrable (fun r : Fin d → ℝ => exp (c * r i))
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) := fun i =>
    integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (i := i)
      (f := fun x => exp (c * x)) (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c)
  have hrowI : ∀ i : Fin d, ∫ r, exp (c * r i) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) =
      exp (c ^ 2 / 2) := fun i =>
    (integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (i := i)
      (f := fun x : ℝ => exp (c * x)) (by fun_prop)).trans (integral_exp_mul_gauss c)
  refine ⟨Integrable.fintype_prod (E := Fin d → ℝ)
    (μ := fun _ : Fin d => Measure.pi fun _ : Fin d => gaussianReal 0 1)
    (f := fun i r => exp (c * r i)) hrow, ?_⟩
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ : Fin d => Fin d → ℝ)
    (μ := fun _ : Fin d => Measure.pi fun _ : Fin d => gaussianReal 0 1)
    (fun i r => exp (c * r i))
  refine h.trans ?_
  rw [Finset.prod_congr rfl fun i _ => hrowI i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem gauss_trace_exp {d : ℕ} (hd : 1 ≤ d) (t : ℝ) (ht : t ^ 2 = 1 / 16) :
    Integrable (fun Z : SqMat d => exp (t * Z.trace)) (frobGaussPoint d) ∧
      ∫ Z, exp (t * Z.trace) ∂frobGaussPoint d ≤ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : Measurable fun Z : SqMat d => exp (t * Z.trace) := by
    have := measurable_trace (d := d); fun_prop
  have hfun : (fun Z : SqMat d => exp (t * Z.trace)) ∘ frobGaussMap d =
      fun X => ∏ i, exp (t * Real.sqrt (2 / (d : ℝ)) * X i i) := by
    funext X; simp only [Function.comp_apply, exp_trace_frobGaussMap]
  obtain ⟨hI, hE⟩ := gauss_diag_prod_exp (d := d) (t * Real.sqrt (2 / (d : ℝ)))
  constructor
  · rw [frobGaussPoint_eq, integrable_map_measure hm.aestronglyMeasurable
      (measurable_frobGaussMap d).aemeasurable, hfun]
    exact hI
  · rw [frobGaussPoint_eq, integral_map (measurable_frobGaussMap d).aemeasurable
      hm.aestronglyMeasurable]
    have h1 : ∫ X, exp (t * (frobGaussMap d X).trace)
        ∂(Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin d => gaussianReal 0 1) =
        exp ((t * Real.sqrt (2 / (d : ℝ))) ^ 2 / 2) ^ d := by
      simp only [exp_trace_frobGaussMap]; exact hE
    rw [h1, ← Real.exp_nat_mul]
    have hc : (d : ℝ) * ((t * Real.sqrt (2 / (d : ℝ))) ^ 2 / 2) = 1 / 16 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / d), ht]
      field_simp
    rw [hc]
    exact le_trans (exp_le_exp.2 (by norm_num)) exp_quarter_le_two

/-- **Eighth moment of `Tr G`.** -/
theorem frobGaussPoint_trace_pow8 {d : ℕ} (hd : 1 ≤ d) :
    Integrable (fun Z : SqMat d => Z.trace ^ 8) (frobGaussPoint d) ∧
      ∫ Z, Z.trace ^ 8 ∂frobGaussPoint d ≤ K8 := by
  obtain ⟨i1, e1⟩ := gauss_trace_exp hd (1 / 4) (by norm_num)
  obtain ⟨i2, e2⟩ := gauss_trace_exp hd (-(1 / 4)) (by norm_num)
  have f1 : (fun Z : SqMat d => exp (Z.trace / 4)) = fun Z => exp (1 / 4 * Z.trace) := by
    funext Z; ring_nf
  have f2 : (fun Z : SqMat d => exp (-Z.trace / 4)) = fun Z => exp (-(1 / 4) * Z.trace) := by
    funext Z; ring_nf
  refine integral_pow8_le measurable_trace (by rw [f1]; exact i1) (by rw [f2]; exact i2)
    (by rw [f1]; exact e1) (by rw [f2]; exact e2)

/-- **Both row laws.** -/
theorem rowLaw_trace_pow8 {d : ℕ} (hd : 1 ≤ d) (b : Bool) :
    Integrable (fun Z : SqMat d => Z.trace ^ 8) (rowLaw d b) ∧
      ∫ Z, Z.trace ^ 8 ∂rowLaw d b ≤ K8 := by
  cases b
  · simpa [rowLaw] using frobGaussPoint_trace_pow8 hd
  · simpa [rowLaw] using featLaw_trace_pow8 hd

end EllipsoidFitting.TighterWindow.Stretch
