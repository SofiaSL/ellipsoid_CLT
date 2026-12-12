import proof.ridge.gaussian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory
open scoped ENNReal
namespace EllipsoidFitting.Roadmap.CriticalGram
open Graph.RemainingScaffold.GaussianRidgeMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Weighting by the absolute value of the tested score turns its own
absolute first moment into its second moment. -/
noncomputable def scoreMeasure (μ : Measure Ω) (X : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun x => ENNReal.ofReal |X x|)

theorem integral_scoreMeasure (X F : Ω → ℝ) (hm : Measurable X) :
    (∫ x, F x ∂scoreMeasure μ X) = ∫ x, |X x| * F x ∂μ := by
  have h := integral_withDensity_eq_integral_toReal_smul (μ:=μ) (f:=fun x => ENNReal.ofReal |X x|)
    (by fun_prop) (ae_of_all μ fun _ => ENNReal.ofReal_lt_top) F
  simpa only [scoreMeasure,ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul] using h

/-- A forcing term bounded by B in L² contributes at most B times the L²
norm of the score under this weighted measure. -/
theorem first_on_scoreMeasure {X F : Ω → ℝ} (hm : Measurable X) (hX : MemLp X 2 μ)
    (hF : MemLp F 2 μ) {B : ℝ} (hb : 0 ≤ B) (bound : (∫ x, (F x)^2 ∂μ) ≤ B^2) :
    Integrable F (scoreMeasure μ X) ∧ (∫ x, |F x| ∂scoreMeasure μ X) ≤
      Real.sqrt (∫ x, (X x)^2 ∂μ) * B := by
  have hx : MemLp (fun x => |X x|) 2 μ := by simpa only [Real.norm_eq_abs] using hX.norm
  have hf : MemLp (fun x => |F x|) 2 μ := by simpa only [Real.norm_eq_abs] using hF.norm
  constructor
  · apply (integrable_withDensity_iff_integrable_smul' (μ:=μ) (f:=fun x => ENNReal.ofReal |X x|)
      (by fun_prop) (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)).mpr
    simpa only [Pi.mul_def,ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul] using hx.integrable_mul hF
  · rw [integral_scoreMeasure X _ hm]
    have h := integral_mul_sq_le (μ:=μ) (fun x => |X x|) (fun x => |F x|)
      hx.integrable_sq hf.integrable_sq (hx.integrable_mul hf)
    simp only [sq_abs] at h
    have hx0 : 0 ≤ ∫ x, (X x)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hs := h.trans (mul_le_mul_of_nonneg_left bound hx0)
    exact (sq_le_sq₀ (integral_nonneg fun x => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) hb)).mp (by simpa only [mul_pow,Real.sq_sqrt hx0] using hs)

/-- Testing an absolute first-moment inequality against the score itself
yields a second-moment inequality with the squared constant. -/
theorem second_of_scoreMeasure {X : Ω → ℝ} (hm : Measurable X) {B : ℝ} (hb : 0 ≤ B)
    (h : (∫ x, |X x| ∂scoreMeasure μ X) ≤ Real.sqrt (∫ x, (X x)^2 ∂μ) * B) :
    (∫ x, (X x)^2 ∂μ) ≤ B^2 := by
  rw [integral_scoreMeasure X _ hm] at h
  simp only [←sq,sq_abs] at h
  let t := Real.sqrt (∫ x, (X x)^2 ∂μ)
  have ht : t^2 = ∫ x, (X x)^2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  change (∫ x, (X x)^2 ∂μ) ≤ t*B at h
  have hle : t≤ B := by
    by_contra! hn
    have hp : 0< t := hb.trans_lt hn
    nlinarith only [ht,h,mul_pos hp (sub_pos.mpr hn)]
  rw [←ht]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2

end EllipsoidFitting.Roadmap.CriticalGram
