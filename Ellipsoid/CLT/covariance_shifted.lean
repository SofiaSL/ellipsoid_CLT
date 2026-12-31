import Ellipsoid.CLT.covariance_radial
import Ellipsoid.CLT.covariance_nested

/-! # The translated part of a mixed covariance

After averaging the translated ray over the row, a constant disappears
against the centered old energy. Regression evaluates the radial term.
Replacing the random denominator by the dimension costs a second moment
of the energy error. The remaining error on exceptional probes is kept
as an absolute integral.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow
open PilotWidth.Radial (noise)
open private first_preserving average_energy from Ellipsoid.CLT.covariance_cut

variable {d : ℕ} {c : ℝ}

/-! ## The constant and radial terms -/

def radialApprox (K : SectionCone (MatE d)) (C : ℝ) (x : MatE d) :=
  C + noise x / (4 * K.dimension)

private lemma radialApprox_lp (hd : 0 < d) (K : SectionCone (MatE d)) (C : ℝ) :
    MemLp (radialApprox K C) 2 (stdGaussian (MatE d)) := by
  unfold radialApprox
  simp_rw [div_eq_mul_inv]
  exact (memLp_const C).add ((noise_lp hd).mul_const _)

private def centered (c : ℝ) (M : SectionCone (MatE d)) (z : Probe d) :=
  M.energy (mix c z) - M.dimension

private lemma centered_lp (hc : c ∈ Icc (0:ℝ) 1) (M : SectionCone (MatE d)) :
    MemLp (centered c M) 2 (probes d) :=
  ((energy_lp M).comp_measurePreserving (mix_preserving hc)).sub (memLp_const M.dimension)

private lemma centered_second (hc : c ∈ Icc (0:ℝ) 1) (M : SectionCone (MatE d)) :
    (∫ z, centered c M z ^ 2 ∂probes d) ≤ (2 * Real.sqrt M.dimension)^2 := by
  have hp := mix_preserving (d := d) hc
  have hi := M.energy_variance_le
  rw [variance_eq_integral (energy_lp M).aemeasurable] at hi
  have hm : 0 ≤ M.dimension := integral_nonneg M.energy_nonneg
  have he : (∫ z, centered c M z ^ 2 ∂probes d) =
      ∫ x, (M.energy x - M.dimension)^2 ∂stdGaussian (MatE d) := by
    unfold centered
    rw [← integral_map hp.measurable.aemeasurable
      (show AEStronglyMeasurable (fun x => (M.energy x - M.dimension)^2) _ from
        ((M.continuous_energy.sub continuous_const).pow 2).aestronglyMeasurable), hp.map_eq]
  rw [he, mul_pow, Real.sq_sqrt hm, show (2:ℝ)^2 = 4 by norm_num]
  exact hi

private lemma radialApprox_pair (hd : 0 < d) (hc : c ∈ Icc (0:ℝ) 1)
    (K M : SectionCone (MatE d)) (hK : 0 < K.dimension)
    (hM : ∀ X ∈ M, (toMat X).IsHermitian) (C : ℝ) :
    (∫ z, radialApprox K C z.1 * centered c M z ∂probes d) =
      (c * radius M / radius K)^2 / 2 := by
  have hm : 0 ≤ M.dimension := integral_nonneg M.energy_nonneg
  have h0 : (∫ z, centered c M z ∂probes d) = 0 := by
    have hi : Integrable (fun z => M.energy (mix c z)) (probes d) :=
      ((energy_lp M).comp_measurePreserving (mix_preserving hc)).integrable one_le_two
    rw [show centered c M = (fun z => M.energy (mix c z) - M.dimension) from rfl,
      integral_sub hi (integrable_const _), average_energy M (mix_preserving hc),
      integral_const, probReal_univ, one_smul, sub_self]
  have hi : Integrable (fun z => noise z.1 * centered c M z) (probes d) :=
    ((noise_lp hd).comp_measurePreserving first_preserving).integrable_mul (centered_lp hc M)
  have he := ((centered_lp hc M).integrable one_le_two).const_mul C
  simp only [radialApprox, add_mul, div_mul_eq_mul_div]
  rw [integral_add he (hi.div_const _), integral_const_mul, h0, mul_zero, zero_add,
    integral_div]
  unfold centered radius
  rw [radial_regression_centered hd hc M hM, div_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt hm,
    Real.sq_sqrt hK.le]
  field_simp
  ring

/-! ## Cauchy–Schwarz on the good probes -/

section Cauchy

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

private lemma lp_inner (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    ⟪hx.toLp X, hy.toLp Y⟫ = ∫ z, X z * Y z ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hx.coeFn_toLp, hy.coeFn_toLp] with z hz hz'
  rw [hz, hz', Real.inner_apply, mul_comm]

private lemma lp_norm_le (hx : MemLp X 2 μ) {r : ℝ} (hr : 0 ≤ r)
    (hh : (∫ z, X z ^ 2 ∂μ) ≤ r^2) : ‖hx.toLp X‖ ≤ r := by
  apply le_of_sq_le_sq _ hr
  rw [← real_inner_self_eq_norm_sq, lp_inner]
  simpa only [sq] using hh

private lemma pair_le (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hu : (∫ z, X z ^ 2 ∂μ) ≤ r^2) (hv : (∫ z, Y z ^ 2 ∂μ) ≤ s^2) :
    (∫ z, |X z| * |Y z| ∂μ) ≤ r*s := by
  have hX : MemLp (fun z => |X z|) 2 μ := hx.abs
  have hY : MemLp (fun z => |Y z|) 2 μ := hy.abs
  rw [← lp_inner hX hY]
  exact (real_inner_le_norm _ _).trans (mul_le_mul
    (lp_norm_le hX hr (by simpa only [sq_abs] using hu))
    (lp_norm_le hY hs (by simpa only [sq_abs] using hv)) (norm_nonneg _) hr)

end Cauchy

/-! ## Replacing the denominator on the good set -/

/-- Absolute pairing error on probes outside the set of validity of the
interior expansion. -/
def badPair (c : ℝ) (K M : SectionCone (MatE d)) (F : MatE d → ℝ) (C : ℝ)
    (S : Set (MatE d)) :=
  ∫ z in (Prod.fst ⁻¹' S)ᶜ, |(F z.1 - radialApprox K C z.1) *
    (M.energy (mix c z) - M.dimension)| ∂probes d

private lemma pair_error {F Z : MatE d → ℝ} {S : Set (MatE d)} {C σ B : ℝ}
    (hd : 0 < d) (hc : c ∈ Icc (0:ℝ) 1) (K M : SectionCone (MatE d))
    (hK : 0 < K.dimension)
    (hM : ∀ X ∈ M, (toMat X).IsHermitian)
    (hi : Integrable (fun z => F z.1 * (M.energy (mix c z) - M.dimension)) (probes d))
    (hS : MeasurableSet S) (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (hz : MemLp Z 2 (stdGaussian (MatE d))) (hu : (∫ x, Z x ^ 2 ∂stdGaussian (MatE d)) ≤ B^2)
    (he : ∀ x ∈ S, |F x - radialApprox K C x| ≤ σ + |Z x|) :
    |(∫ z, F z.1 * (M.energy (mix c z) - M.dimension) ∂probes d) -
      (c * radius M / radius K)^2 / 2| ≤
    (σ + B) * (2 * Real.sqrt M.dimension) + badPair c K M F C S := by
  have hy := centered_lp hc M
  have hY : MemLp (fun z => |centered c M z|) 2 (probes d) := hy.abs
  have hf := first_preserving (d := d)
  have hx : MemLp (fun z => Z z.1) 2 (probes d) := hz.comp_measurePreserving hf
  have hX : MemLp (fun z => |Z z.1|) 2 (probes d) := hx.abs
  have h0 : MemLp (fun _ : Probe d => σ) 2 (probes d) := memLp_const σ
  have hr : Integrable (fun z => radialApprox K C z.1 * centered c M z) (probes d) :=
    ((radialApprox_lp hd K C).comp_measurePreserving hf).integrable_mul hy
  let E (z : Probe d) := (F z.1 - radialApprox K C z.1) * centered c M z
  have hE : Integrable E (probes d) := by
    simp only [E, sub_mul]
    exact hi.sub' hr
  have hD : (∫ z, F z.1 * (M.energy (mix c z) - M.dimension) ∂probes d) -
      (c * radius M / radius K)^2 / 2 = ∫ z, E z ∂probes d := by
    rw [← radialApprox_pair hd hc K M hK hM C, ← integral_sub hi hr]
    simp only [E, sub_mul, centered]
  let A : Set (Probe d) := Prod.fst ⁻¹' S
  have hA : MeasurableSet A := hS.preimage measurable_fst
  rw [hD, ← integral_add_compl hA hE]
  refine (abs_add_le _ _).trans (add_le_add ?_ abs_integral_le_integral_abs)
  have h₁ : Integrable (fun z => |σ| * |centered c M z|) (probes d) :=
    h0.abs.integrable_mul hY
  have h₂ : Integrable (fun z => |Z z.1| * |centered c M z|) (probes d) :=
    hX.integrable_mul hY
  have hsum := h₁.fun_add h₂
  refine abs_integral_le_integral_abs.trans
    ((setIntegral_mono_on hE.abs.integrableOn hsum.integrableOn hA ?_).trans
    ((setIntegral_le_integral hsum (.of_forall fun z => by dsimp; positivity)).trans ?_))
  · intro z hz'
    dsimp only [E]
    rw [abs_mul, ← add_mul, abs_of_nonneg hσ]
    exact mul_le_mul_of_nonneg_right (he _ hz') (abs_nonneg _)
  rw [integral_add h₁ h₂, add_mul]
  have hu' : (∫ z : Probe d, Z z.1 ^ 2 ∂probes d) ≤ B ^ 2 := by
    rw [integral_fun_fst (fun x => Z x ^ 2), probReal_univ, one_smul]
    exact hu
  exact add_le_add
    (pair_le h0 hy hσ (by positivity) (by simp) (centered_second hc M))
    (pair_le hx hy hB (by positivity) hu' (centered_second hc M))

private lemma denominator_error {x y w q D σ : ℝ} (hd : 0 < D) (hq : D / 2 ≤ q)
    (he : |x - y - w / (4 * q)| ≤ σ) :
    |x - (y + w / (4 * D))| ≤ σ + |w * (q-D) / (2*D^2)| := by
  have hp : 0 < q := by linarith
  rw [show x - (y + w / (4 * D)) =
    x - y - w / (4 * q) - w * (q-D) / (4*q*D) by field_simp; ring]
  refine (abs_sub _ _).trans (add_le_add he ?_)
  rw [abs_div, abs_div, abs_of_pos (by positivity : 0 < 4*q*D),
    abs_of_pos (by positivity : 0 < 2*D^2)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)

/-- On the symmetric radial window, Gaussian Poincaré and Cauchy–Schwarz
bound the cost of replacing the energy denominator by the dimension.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem shifted_pair_window (hd : 0 < d) (hc : c ∈ Icc (0:ℝ) 1)
    (K M : SectionCone (MatE d)) (hK : 0 < K.dimension)
    (hM : ∀ X ∈ M, (toMat X).IsHermitian)
    {F : MatE d → ℝ} {S : Set (MatE d)} {C ε R : ℝ}
    (hi : Integrable (fun z => F z.1 * (M.energy (mix c z) - M.dimension)) (probes d))
    (hS : MeasurableSet S) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hq : ∀ x ∈ S, K.dimension / 2 ≤ K.energy x)
    (hr : ∀ x ∈ S, |noise x| ≤ R)
    (he : ∀ x ∈ S, |F x - C - noise x / (4 * K.energy x)| ≤ ε / d) :
    |(∫ z, F z.1 * (M.energy (mix c z) - M.dimension) ∂probes d) -
      (c * radius M / radius K)^2 / 2| ≤
    (ε / d + R * Real.sqrt K.dimension / K.dimension^2) * (2 * Real.sqrt M.dimension) +
      badPair c K M F C S := by
  let Z (x : MatE d) := R * (K.energy x - K.dimension) / (2 * K.dimension^2)
  have hz : MemLp Z 2 (stdGaussian (MatE d)) := by
    unfold Z
    simp_rw [div_eq_mul_inv]
    exact (((energy_lp K).sub (memLp_const K.dimension)).const_mul R).mul_const _
  refine pair_error (Z := Z) hd hc K M hK hM hi hS (by positivity) (by positivity) hz ?_ ?_
  · have hu := K.energy_variance_le
    rw [variance_eq_integral (energy_lp K).aemeasurable] at hu
    change (∫ x, (K.energy x - K.dimension)^2 ∂stdGaussian (MatE d)) ≤ _ at hu
    simp only [Z, div_pow, mul_pow, integral_div, integral_const_mul, Real.sq_sqrt hK.le]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
      (by positivity)).trans_eq ?_
    field_simp
    ring
  · intro x hx
    refine (denominator_error hK (hq x hx) (he x hx)).trans (add_le_add le_rfl ?_)
    unfold Z
    rw [abs_div, abs_div, abs_mul R, abs_mul, abs_of_nonneg hR]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hr x hx) (abs_nonneg _)) (abs_nonneg _)

end EllipsoidFitting.CriticalCLT.CovarianceCut
