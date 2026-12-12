import roadmap.ellipsoid_clt_row_typical
import roadmap.gaussian_rotation

/-!
# Concentration of lengths of cone projections

Smooth the Gaussian projection length to the square root of one plus
the projection energy. The derivative has norm at most one. Gaussian
concentration and a uniform variance bound then give a two-sided tail
around the square root of the statistical dimension.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set Real
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT
open TighterWindow

/-! ## A two-sided estimate in coordinates -/

namespace SectionCone
open Graph.GaussianQuadratic

private theorem square_exp (x : ℝ) :
    x^2 ≤ 4*(Real.exp (1*x)+Real.exp (-1*x)) := by
  have h : |x|/2 ≤ Real.exp (|x|/2) := by linarith [Real.add_one_le_exp (|x|/2)]
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  rw [div_pow,sq_abs,sq (Real.exp _),← Real.exp_add,add_halves] at h2
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h2
    rw [one_mul]
    linarith [Real.exp_pos (-1*x)]
  rw [abs_of_nonpos hx] at h2
  rw [neg_one_mul]
  linarith [Real.exp_pos (1*x)]

private theorem coordinate_variance {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hb : ∀ z v, |fderiv ℝ f z v| ≤ 1 * √(∑ i, v i ^ 2))
    (hi : Integrable (fun x => f x ^ 2) (standardGaussian n)) :
    let c := ∫ x, f x ∂standardGaussian n
    (∫ x, f x ^ 2 ∂standardGaussian n) - c^2 ∈ Icc (0:ℝ) 72 := by
  intro c
  let μ := standardGaussian n
  let F := fun (a : ℝ) x => Real.exp (a*(f x-c))
  have hF (a : ℝ) : Integrable (F a) μ := by
    refine ((Roadmap.exp_f_integrable hf zero_le_one hb a).mul_const (Real.exp (-(a*c)))).congr
      (.of_forall fun x => ?_)
    dsimp only
    rw [← Real.exp_add,← sub_eq_add_neg,← mul_sub]
  have h (a : ℝ) (ha : a^2 = 1) : (∫ x, F a x ∂μ) ≤ 9 := by
    refine (Roadmap.mgf_centered hf zero_le_one hb a).trans ?_
    rw [ha,one_pow,one_mul,mul_one]
    refine (Real.exp_le_exp.mpr (show π^2 / 8 ≤ 1+1 by
      nlinarith [Real.pi_le_four,Real.pi_pos])).trans ?_
    rw [Real.exp_add]
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  have ht := (Roadmap.f_integrable hf zero_le_one hb).const_mul (2*c)
  have hvar : Integrable (fun x => (f x-c)^2) μ := by
    refine ((hi.sub ht).fun_add (integrable_const (c^2))).congr (.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  have hv := integral_mono hvar (((hF 1).fun_add (hF (-1))).const_mul 4)
    (fun x => square_exp (f x-c))
  have hl : 0 ≤ ∫ x, (f x-c)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have he : (∫ x, (f x-c)^2 ∂μ) = (∫ x, f x^2 ∂μ)-c^2 := by
    simp_rw [show ∀ x, (f x-c)^2 = f x^2 - 2*c*f x + c^2 by intro x; ring]
    have hsub : Integrable (fun x => f x^2 - 2*c*f x) μ := hi.sub ht
    rw [integral_add hsub (integrable_const _),integral_sub hi ht,integral_const_mul,
      integral_const,probReal_univ,one_smul]
    unfold c μ
    ring
  rw [he,integral_const_mul,integral_add (hF 1) (hF (-1))] at hv
  rw [he] at hl
  exact ⟨hl,by linarith only [hv,h 1 (by norm_num),h (-1) (by norm_num)]⟩

private theorem coordinate_tail {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hb : ∀ z v, |fderiv ℝ f z v| ≤ 1 * √(∑ i, v i ^ 2)) {t : ℝ} (ht : 0 ≤ t) :
    let c := ∫ x, f x ∂standardGaussian n
    (standardGaussian n).real {x | t ≤ |f x-c|} ≤ 2*Real.exp (-(t^2/8)) := by
  intro c
  have hb' (z v) : |fderiv ℝ (-f) z v| ≤ 1 * √(∑ i, v i ^ 2) := by
    simpa only [fderiv_neg,neg_apply,abs_neg] using hb z v
  have h1 := Roadmap.gaussian_lipschitz_tail hf zero_lt_one hb t ht
  have h2 := Roadmap.gaussian_lipschitz_tail hf.neg zero_lt_one hb' t ht
  have hu : Real.exp (-2*t^2/(π^2*1^2)) ≤ Real.exp (-(t^2/8)) := by
    rw [Real.exp_le_exp,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2)
      (sq_nonneg t)]
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (h1.trans hu) (h2.trans hu)))
  intro x hx
  change t ≤ |f x-c| at hx
  simp only [Set.mem_union,Set.mem_ofPred_eq, integral_neg]
  rw [le_abs] at hx
  rcases hx with h|h
  · exact Or.inl h
  · right
    unfold c at h
    linarith

/-! ## The smoothed length -/

variable {d : ℕ} (K : SectionCone (MatE d))

private def smoothLength (x : MatE d) := √(1 + K.energy x)

private theorem smoothLength_lt (x : MatE d) :
    0 < K.smoothLength x ∧ ‖K.proj x‖ ≤ K.smoothLength x ∧ K.smoothLength x ≤ ‖K.proj x‖ + 1 := by
  unfold smoothLength
  rw [K.energy_eq]
  refine ⟨by positivity,?_,?_⟩
  · rw [Real.le_sqrt (by positivity) (by positivity)]
    linarith
  · rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [norm_nonneg (K.proj x)]⟩

private theorem smoothLength_diff : ContDiff ℝ 1 K.smoothLength := by
  have hc : ContDiff ℝ 1 K.energy := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (K.energy_hasFDeriv x).differentiableAt,?_⟩
    rw [show fderiv ℝ K.energy = _ from funext fun x => (K.energy_hasFDeriv x).fderiv]
    exact (continuous_const (y := (2:ℝ))).smul ((innerSL ℝ).continuous.comp K.continuous_proj)
  exact (contDiff_const.add hc).sqrt (fun x => by
    change 1 + K.energy x ≠ 0
    linarith [K.energy_nonneg x])

private theorem smoothLength_deriv (x v : MatE d) :
    |fderiv ℝ K.smoothLength x v| ≤ ‖v‖ := by
  have h := ((K.energy_hasFDeriv x).const_add (1:ℝ)).sqrt
    (by dsimp; linarith [K.energy_nonneg x])
  unfold smoothLength
  rw [h.fderiv]
  change |1 / (2*K.smoothLength x) * (2*⟪K.proj x,v⟫)| ≤ _
  have hh := K.smoothLength_lt x
  rw [one_div,abs_mul,abs_of_pos (by have := hh.1; positivity),inv_mul_le_iff₀
    (by have := hh.1; positivity),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 2*(‖K.proj x‖*‖v‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
    _ ≤ 2*(K.smoothLength x*‖v‖) := by gcongr;exact hh.2.1
    _ = _ := by ring

private theorem lift_exists (d : ℕ) :
    ∃ n : ℕ, ∃ e : (Fin n → ℝ) ≃L[ℝ] MatE d,
      MeasurePreserving e (standardGaussian n) (stdGaussian (MatE d)) ∧
        ∀ v, ‖e v‖ = √(∑ i, v i ^ 2) := by
  let n := Module.finrank ℝ (MatE d)
  let A : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ => ℝ).symm
  let B : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] MatE d := (stdOrthonormalBasis ℝ (MatE d)).repr.symm
  have hA : MeasurePreserving A (standardGaussian n) (stdGaussian _) :=
    ⟨A.continuous.measurable,map_pi_eq_stdGaussian⟩
  have hB : MeasurePreserving B (stdGaussian _) (stdGaussian _) :=
    ⟨B.continuous.measurable,stdGaussian_map B⟩
  refine ⟨n,A.trans B.toContinuousLinearEquiv,hB.comp hA, fun v => ?_⟩
  change ‖B (A v)‖ = _
  rw [B.norm_map,← Real.sqrt_sq (norm_nonneg (A v)),EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

private theorem center_close {δ c : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (h : 1+δ-c^2 ∈ Icc (0:ℝ) 72) : |c-√δ| ≤ 9 := by
  rw [abs_le]
  obtain ⟨hl,hu⟩ := h
  constructor
  · by_contra! he
    nlinarith [sq_sqrt hδ]
  · by_contra! he
    nlinarith [sq_sqrt hδ,Real.sqrt_nonneg δ]

private theorem smoothLength_sq :
    Integrable (fun x => K.smoothLength x^2) (stdGaussian (MatE d)) ∧
      (∫ x, K.smoothLength x^2 ∂stdGaussian (MatE d)) = 1+K.dimension := by
  have hi : Integrable K.energy (stdGaussian (MatE d)) :=
    integrable_norm_sq_matE.mono_nonneg K.continuous_energy.aestronglyMeasurable
      (.of_forall K.energy_nonneg) (.of_forall K.energy_le)
  simp_rw [smoothLength, fun x => Real.sq_sqrt
    (show 0 ≤ 1 + K.energy x by linarith [K.energy_nonneg x])]
  refine ⟨(integrable_const _).fun_add hi,?_⟩
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  rfl

private theorem length_coordinate_gradient {n : ℕ} (e : (Fin n → ℝ) ≃L[ℝ] MatE d)
    (hn : ∀ v, ‖e v‖ = √(∑ i, v i ^ 2)) :
    let f := K.smoothLength ∘ e
    ContDiff ℝ 1 f ∧ ∀ z v, |fderiv ℝ f z v| ≤ 1 * √(∑ i, v i ^ 2) := by
  let f := K.smoothLength ∘ e
  have hf : ContDiff ℝ 1 f := K.smoothLength_diff.comp e.contDiff
  have hb (z v) : |fderiv ℝ f z v| ≤ 1 * √(∑ i, v i^2) := by
    unfold f
    rw [one_mul,← hn,fderiv_comp _ (K.smoothLength_diff.differentiable (by norm_num) _)
      (e.differentiable _),ContinuousLinearMap.comp_apply,e.fderiv]
    exact K.smoothLength_deriv (e z) (e v)
  exact ⟨hf,hb⟩

private theorem lift_square {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {ν : Measure E} {u : Ω → E} (hu : MeasurePreserving u μ ν)
    {F : E → ℝ} {δ : ℝ}
    (h : Integrable (fun x => F x^2) ν ∧ (∫ x, F x^2 ∂ν) = δ) :
    Integrable (fun x => (F ∘ u) x^2) μ ∧ (∫ x, (F ∘ u) x^2 ∂μ) = δ := by
  refine ⟨hu.integrable_comp_of_integrable h.1,?_⟩
  have hi := h.1.aestronglyMeasurable
  rw [← hu.map_eq] at hi
  exact (integral_map hu.measurable.aemeasurable hi).symm.trans
    (by rw [hu.map_eq];exact h.2)

private theorem length_coordinate_center {n : ℕ} (e : (Fin n → ℝ) ≃L[ℝ] MatE d)
    (he : MeasurePreserving e (standardGaussian n) (stdGaussian (MatE d)))
    (hn : ∀ v, ‖e v‖ = √(∑ i, v i ^ 2)) :
    let f := K.smoothLength ∘ e
    let c := ∫ x, f x ∂standardGaussian n
    |c-√K.dimension| ≤ 9 := by
  obtain ⟨hf,hb⟩ := K.length_coordinate_gradient e hn
  let f := K.smoothLength ∘ e
  let c := ∫ x, f x ∂standardGaussian n
  have hc : 0 ≤ c := integral_nonneg fun x => (K.smoothLength_lt (e x)).1.le
  have hδ : 0 ≤ K.dimension := integral_nonneg K.energy_nonneg
  obtain ⟨hi,heq⟩ := lift_square he K.smoothLength_sq
  have hv : 1+K.dimension-c^2 ∈ Icc (0:ℝ) 72 := by
    rw [← heq]
    exact coordinate_variance hf hb hi
  exact center_close hδ hc hv

/-- A two-sided dimension-independent concentration bound around the
root mean square length of the projection of a Gaussian probe.
Paper: Successive sections, Section 4, concentration of r before (7). -/
theorem projection_length_tail {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (MatE d)).real {x | t+10 ≤ |‖K.proj x‖-√K.dimension|} ≤
      2*Real.exp (-(t^2/8)) := by
  obtain ⟨n,e,he,hn⟩ := lift_exists d
  obtain ⟨hf,hb⟩ := K.length_coordinate_gradient e hn
  let f := K.smoothLength ∘ e
  let c := ∫ x, f x ∂standardGaussian n
  have hm : MeasurableSet {x | t+10 ≤ |‖K.proj x‖-√K.dimension|} :=
    measurableSet_le measurable_const (K.continuous_proj.norm.measurable.sub_const _).abs
  rw [← he.measureReal_preimage hm.nullMeasurableSet]
  refine (measureReal_mono ?_).trans (coordinate_tail hf hb ht)
  intro x hx
  change t+10 ≤ |‖K.proj (e x)‖-√K.dimension| at hx
  change t ≤ |K.smoothLength (e x)-c|
  obtain ⟨_,h1,h2⟩ := K.smoothLength_lt (e x)
  obtain ⟨h3,h4⟩ := abs_le.mp (K.length_coordinate_center e he hn)
  rw [le_abs] at hx ⊢
  rcases hx with hx|hx
  · left;linarith
  · right;linarith

end SectionCone
end EllipsoidFitting.CriticalCLT
