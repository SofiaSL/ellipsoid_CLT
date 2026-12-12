import roadmap.ellipsoid_clt_models
import tighter.features_regularity
import tighter.gaussian_width_psd

/-!
# Lower bound on offset energy after adversarial deletions

Truncate the squared offset in the negative Laplace transform. The fourth
moment controls the transform directly, yielding deletion tolerance and an
exponent both of order the square of the tolerance in mean energy.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real Matrix
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow

variable {j d : ℕ}

/-! ## A one-sided Laplace transform -/

private lemma exp_trunc {x : ℝ} (hx : 0 ≤ x) :
    exp (-min x 1) ≤ 1-x+x^2 := by
  rcases le_total x 1 with h|h
  · rw [min_eq_left h,Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos x)]
    have hs : 0 ≤ 1-x+x^2 := by nlinarith [sq_nonneg x]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) hs)
    nlinarith [show 0 ≤ x^3 by positivity]
  rw [min_eq_right h]
  exact (Real.exp_le_one_iff.mpr (by norm_num : -(1:ℝ) ≤ 0)).trans (by nlinarith)

section Laplace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} {η : ℝ}

private def cut (η : ℝ) (x : ℝ) := min (η*x^2) 1

private lemma integrable_exp_cut (hZ : Measurable Z) (hη : 0 ≤ η) :
    Integrable (fun x => exp (-cut η (Z x))) μ := by
  refine (integrable_const (1:ℝ)).mono' ?_ (.of_forall fun x => ?_)
  · unfold cut
    exact (by fun_prop : Measurable (fun x => exp (-min (η*(Z x)^2) 1))).aestronglyMeasurable
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_min (by positivity) zero_le_one))

private lemma laplace_bound (hZ : Measurable Z) (hη : 0 ≤ η)
    (h2 : Integrable (fun x => Z x ^ 2) μ) (h4 : Integrable (fun x => Z x ^ 4) μ)
    (hm : (∫ x, Z x ^ 4 ∂μ) ≤ 15) :
    (∫ x, exp (-cut η (Z x)) ∂μ) ≤ exp (-η * (∫ x, Z x ^ 2 ∂μ) + 15 * η ^ 2) := by
  have hi : Integrable (fun x => 1 - η * Z x ^ 2) μ := (integrable_const (1:ℝ) (μ := μ)).sub (h2.const_mul η)
  have hj := h4.const_mul (η^2)
  refine (integral_mono (integrable_exp_cut hZ hη) (hi.add hj) ?_).trans ?_
  · intro x
    change exp (-min (η * Z x ^ 2) 1) ≤ 1 - η * Z x ^ 2 + η^2 * Z x ^ 4
    exact (exp_trunc (by positivity : 0 ≤ η * Z x ^ 2)).trans_eq (by ring)
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_sub (integrable_const _) (h2.const_mul η)]
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg η)]

private lemma sum_tail (j : ℕ) (hZ : Measurable Z) (hη : 0 ≤ η)
    (h2 : Integrable (fun x => Z x ^ 2) μ) (h4 : Integrable (fun x => Z x ^ 4) μ)
    (hm : (∫ x, Z x ^ 4 ∂μ) ≤ 15) :
    (Measure.pi fun _ : Fin j => μ).real {v | ∑ i, cut η (Z (v i)) ≤
      (j:ℝ) * (η * (∫ x, Z x ^ 2 ∂μ) - 16 * η^2)} ≤ exp (-(j:ℝ)*η^2) := by
  let ν := Measure.pi fun _ : Fin j => μ
  let s (v : Fin j → Ω) := ∑ i, cut η (Z (v i))
  let f (x : Ω) := exp (-cut η (Z x))
  have hf : Integrable f μ := integrable_exp_cut hZ hη
  have he : (fun v => exp (-1 * s v)) = fun v => ∏ i, f (v i) := by
    ext v
    simp only [s,f,neg_one_mul,← Finset.sum_neg_distrib,Real.exp_sum]
  have hi : Integrable (fun v => exp (-1 * s v)) ν := by
    rw [he]
    exact Integrable.fintype_prod (f := fun _ => f) fun _ => hf
  have he' : mgf s ν (-1) = (∫ x, f x ∂μ)^j := by
    unfold mgf ν
    rw [he,integral_fintype_prod_eq_prod (fun _ : Fin j => f)]
    simp
  refine (measure_le_le_exp_mul_mgf _ (by norm_num : (-1:ℝ) ≤ 0) hi).trans ?_
  rw [he']
  have hp : 0 ≤ ∫ x, f x ∂μ := integral_nonneg fun _ => (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (laplace_bound hZ hη h2 h4 hm) j)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

/-- Uniform lower-tail bound for arbitrary deletion patterns. Only the
fourth moment of the one-dimensional offset is needed. -/
theorem deletion_tail (j : ℕ) (hZ : Measurable Z) (hη : 0 ≤ η)
    (h2 : Integrable (fun x => Z x ^ 2) μ) (h4 : Integrable (fun x => Z x ^ 4) μ)
    (hm : (∫ x, Z x ^ 4 ∂μ) ≤ 15) :
    (Measure.pi fun _ : Fin j => μ).real
      {v | ∃ J : Finset (Fin j), (Jᶜ.card:ℝ) ≤ j*η^2 ∧
        ∑ i ∈ J, Z (v i) ^ 2 ≤ (j:ℝ) * ((∫ x, Z x ^ 2 ∂μ) - 17*η)} ≤
          exp (-(j:ℝ)*η^2) := by
  refine (measureReal_mono ?_).trans (sum_tail j hZ hη h2 h4 hm)
  rintro v ⟨J,hJ,h⟩
  let f (i : Fin j) := cut η (Z (v i))
  have hu : ∑ i ∈ J, f i ≤ η * ∑ i ∈ J, Z (v i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => min_le_left _ _
  have hv : ∑ i ∈ Jᶜ, f i ≤ Jᶜ.card • (1:ℝ) :=
    Finset.sum_le_card_nsmul _ _ _ fun _ _ => min_le_right _ _
  rw [nsmul_eq_mul,mul_one] at hv
  change ∑ i, f i ≤ _
  rw [← J.sum_add_sum_compl f]
  linarith only [hJ,hu,hv,mul_le_mul_of_nonneg_left h hη]

end Laplace

/-! ## Rank-one offsets -/

private lemma offset_integrable {T : Mat d} (hT : T.IsHermitian) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun x => frobInner (rankOneRow x) T ^ k) (stdGaussianPi d) := by
  simp_rw [rankOne_evaluation,mul_pow]
  exact (integrable_quadForm_centered_pow hT hk).const_mul _

theorem offset_second {T : Mat d} (hT : T.IsHermitian) :
    (∫ x, frobInner (rankOneRow x) T ^ 2 ∂stdGaussianPi d) = ‖ofMat T‖^2 := by
  simp_rw [rankOne_evaluation,mul_pow]
  rw [integral_const_mul,(quadForm_centered_moments hT).2,norm_sq_ofMat,frobInner_eq_sum,
    inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp [sq]

theorem offset_fourth {T : Mat d} (hT : T.IsHermitian) :
    (∫ x, frobInner (rankOneRow x) T ^ 4 ∂stdGaussianPi d) ≤ 15*(‖ofMat T‖^2)^2 := by
  simp_rw [rankOne_evaluation,mul_pow]
  rw [integral_const_mul,norm_sq_ofMat,frobInner_eq_sum,inv_pow,
    show √(2:ℝ) ^ 4 = 4 by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (by norm_num)]; norm_num]
  have h := quadForm_centered_fourth hT
  simp only [← sq]
  linarith

/-- For the offsets produced by a fixed discarded matrix, the bound holds
even after deleting a fraction `η²` of the observations.
Paper: From three fixed levels to an unrestricted upper bound, (S4). -/
theorem rankOne_deletion_tail (j : ℕ) {η : ℝ} (hη : 0 ≤ η)
    {T : Mat d} (hT : T.IsHermitian) (ht : ‖ofMat T‖ ≤ 1) :
    (Measure.pi fun _ : Fin j => stdGaussianPi d).real
      {v | ∃ J : Finset (Fin j), (Jᶜ.card:ℝ) ≤ j*η^2 ∧
        ∑ i ∈ J, frobInner (rankOneRow (v i)) T ^ 2 ≤ (j:ℝ) * (‖ofMat T‖^2 - 17*η)} ≤
          exp (-(j:ℝ)*η^2) := by
  have hm : Measurable fun x => frobInner (rankOneRow x) T := by
    simp_rw [rankOne_evaluation]
    unfold dotProduct mulVec
    fun_prop
  have h4 := (offset_fourth hT).trans
    (show 15*(‖ofMat T‖^2)^2 ≤ 15 by
      have h : ‖ofMat T‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ht
      nlinarith [sq_nonneg ‖ofMat T‖])
  have H := deletion_tail j hm hη (offset_integrable hT (by decide))
    (offset_integrable hT (by decide)) h4
  rwa [offset_second hT] at H

end EllipsoidFitting.CriticalCLT.Offset
