import roadmap.ellipsoid_clt_level_transfer
import roadmap.ellipsoid_clt_row_velocity

/-!
# Fourier inversion with a fixed level

The two signs cancel the odd term for the incoming row. A change of
scale in the ray parameter separates the projected length from the
velocity under a shifted objective.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped Matrix RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow
open RowVariation (tilt tilt_int weightedPart weightedPart_eq line line_norm_sq
  normalPart normalPart_integral normalPart_int normalPart_cutoff leading)
open PilotWidth (endpointMatrix probeRadius)

variable {d : ℕ} (a : ℝ)

open private RowVariation.direction_bound RowVariation.normal_int RowVariation.normal_tilt
  from roadmap.ellipsoid_clt_row_fourier

/-! ## Inversion before integrating the ray -/

private theorem pair_meas (X : Mat d) : Measurable (rowPair a X) := by
  unfold rowPair
  simp_rw [row_inner]
  fun_prop

private theorem weight_meas (G : Mat d) (T : ℝ) : Measurable (rowWeight a G T) := by
  have h := pair_meas a G
  unfold rowWeight
  simp_rw [row_sq]
  unfold radiusSq
  fun_prop

/-- For each nonzero shift, the negative quartic term guarantees
integrability for *every* linear test, without spectral restrictions. -/
theorem row_exp_int (X G : Mat d) {T : ℝ} (ht : T ≠ 0) :
    Integrable (fun g => Real.exp (rowPair a X g + rowWeight a G T g)) (standardPointLaw d) := by
  refine (integrable_const (Real.exp (frobInner (T⁻¹ • X - G) (T⁻¹ • X - G) / 2))).mono'
    ((pair_meas a X).add (weight_meas a G T)).exp.aestronglyMeasurable ?_
  filter_upwards with g
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact RowVariation.direction_bound X G _ ht

theorem rowTilt_int (X G : Mat d) {T : ℝ} (ht : T ≠ 0) :
    Integrable (fun u => rowTilt a X G T (line u) / (line u)^2) :=
  tilt_int (pair_meas a _) (weight_meas a _ _) (row_exp_int a X G ht)

/-- Inversion for the actual rank-one transform, at any nonzero time. -/
theorem rowPart_eq (X G : Mat d) {T : ℝ} (ht : T ≠ 0) :
    rowPart a X G T = (2*π : ℝ)⁻¹ • ∫ u, rowTilt a X G T (line u) / (line u)^2 :=
  weightedPart_eq (pair_meas a _) (weight_meas a _ _) (row_exp_int a X G ht)

theorem rowTilt_neg (X G : Mat d) (T : ℝ) (z : ℂ) :
    rowTilt a (-X) G (-T) z = rowTilt a X G (-T) (-z) := by
  have he (g : Fin d → ℝ) : rowPair a (-X) g = -rowPair a X g := by
    rw [rowPair, rowPair, frobInner_comm, ← neg_one_smul ℝ X, frobInner_smul_left,
      neg_one_mul, frobInner_comm]
  simp_rw [rowTilt, tilt, he, Complex.ofReal_neg, mul_neg, neg_mul]

/-! ## Cancellation of odd terms before integrating -/

/-- Invert an approximation to the two transforms at once. The common
term D contributes twice and the odd correction P drops out exactly.
The bound is independent of P, even if P is much larger than ε.
Paper: Successive sections, Section 4, cancellation before (7) and (9). -/
theorem signed_estimate (X G : Mat d) {T : ℝ} (ht : T ≠ 0)
    (D P : ℝ → ℂ) (hD : Integrable (fun u => D u / (line u)^2))
    {ε : ℝ}
    (hpos : ∀ u, ‖rowTilt a X G T (line u) - (D u + P u)‖ ≤ ε)
    (hneg : ∀ u, ‖rowTilt a X G (-T) (-line u) - (D u - P u)‖ ≤ ε) :
    ‖rowPart a X G T + rowPart a (-X) G (-T) -
       (π : ℝ)⁻¹ • ∫ u, D u / (line u)^2‖ ≤ ε := by
  let f := fun u => rowTilt a X G T (line u) / (line u)^2
  let g := fun u => rowTilt a (-X) G (-T) (line u) / (line u)^2
  let h := fun u => D u / (line u)^2
  let r := fun u => f u + g u - (h u + h u)
  have hf : Integrable f := rowTilt_int a X G ht
  have hg : Integrable g := rowTilt_int a (-X) G (neg_ne_zero.mpr ht)
  have hh : Integrable h := hD
  have hr : Integrable r := (hf.add hg).sub (hh.add hh)
  have hrb (u : ℝ) : ‖r u‖ ≤ (ε + ε) * (1 + u^2)⁻¹ := by
    have he : r u = ((rowTilt a X G T (line u) - (D u + P u)) +
        (rowTilt a X G (-T) (-line u) - (D u - P u))) / (line u)^2 := by
      unfold r f g h
      rw [rowTilt_neg]
      ring
    rw [he, norm_div, norm_pow, line_norm_sq, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      ((norm_add_le _ _).trans (add_le_add (hpos u) (hneg u))) (by positivity)
  have hri : ‖∫ u, r u‖ ≤ (ε+ε) * π := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have b := integral_mono hr.norm (integrable_inv_one_add_sq.const_mul (ε+ε)) hrb
    rwa [integral_const_mul, integral_univ_inv_one_add_sq] at b
  have he : (π : ℝ)⁻¹ = (2*π : ℝ)⁻¹ + (2*π : ℝ)⁻¹ := by ring
  rw [rowPart_eq a X G ht, rowPart_eq a (-X) G (neg_ne_zero.mpr ht), he,
    add_smul, ← smul_add, ← smul_add, ← smul_sub,
    ← integral_add hf hg, ← integral_add hh hh, ← integral_sub (hf.fun_add hg) (hh.fun_add hh),
    norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hri (by positivity : 0 ≤ (2*π)⁻¹)).trans ?_
  exact le_of_eq (by field_simp; ring)

/-- An ε-accurate two-sign transform approximation gives the same ε
accuracy for the leading positive-part term; no loss of a cutoff factor.
Paper: Successive sections, Section 4, leading term of (7). -/
theorem signed_normal_estimate (X G : Mat d) {T : ℝ} (ht : T ≠ 0)
    (w : ℝ) (P : ℝ → ℂ) {ε : ℝ}
    (hp : ∀ u, ‖rowTilt a X G T (line u) -
      (Complex.exp (line u*w + (line u)^2/2) + P u)‖ ≤ ε)
    (hn : ∀ u, ‖rowTilt a X G (-T) (-line u) -
      (Complex.exp (line u*w + (line u)^2/2) - P u)‖ ≤ ε) :
    ‖rowPart a X G T + rowPart a (-X) G (-T) - 2 * ↑(normalPart w)‖ ≤ ε := by
  have hi := tilt_int measurable_id measurable_const (RowVariation.normal_int w)
  simp_rw [RowVariation.normal_tilt] at hi
  rw [normalPart_integral, two_mul, ← add_smul,
    show (2*π : ℝ)⁻¹ + (2*π : ℝ)⁻¹ = π⁻¹ by ring]
  exact signed_estimate a X G ht _ P hi hp hn

theorem rowPart_meas (X G : Mat d) : Measurable (rowPart a X G) := by
  have h₁ : Measurable (fun p : ℝ × (Fin d → ℝ) => rowPair a X p.2) := (pair_meas a X).comp measurable_snd
  have h₂ : Measurable (fun p : ℝ × (Fin d → ℝ) => rowPair a G p.2) := (pair_meas a G).comp measurable_snd
  have h : Measurable (fun p : ℝ × (Fin d → ℝ) =>
      Complex.exp (rowWeight a G p.1 p.2) * ↑(max (rowPair a X p.2) 0)) := by
    simp_rw [rowWeight, row_sq]
    unfold radiusSq
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := standardPointLaw d)).measurable

/-- A uniform signed transform approximation at times through p/r
implies an explicit one-row drift estimate on the same truncated interval.
The integration variable here is s = r T.
Paper: Successive sections, Section 4, truncated part of (7). -/
theorem truncated_drift (X G : Mat d) {p r ε : ℝ} (hp : 0 < p) (hr : 0 < r)
    (P : ℝ → ℝ → ℂ)
    (hpos : ∀ s ∈ Ioc (0:ℝ) p, ∀ u,
      ‖rowTilt a X G (s/r) (line u) -
        (Complex.exp (line u*↑(-s) + (line u)^2/2) + P s u)‖ ≤ ε)
    (hneg : ∀ s ∈ Ioc (0:ℝ) p, ∀ u,
      ‖rowTilt a X G (-(s/r)) (-line u) -
        (Complex.exp (line u*↑(-s) + (line u)^2/2) - P s u)‖ ≤ ε) :
    ‖(∫ s in Ioc 0 p, rowPart a X G (s/r) + rowPart a (-X) G (-(s/r))) - 1/2‖ ≤
      ε*p + 2*Real.exp (-(p^2)/2) / p^2 := by
  let f := fun s => rowPart a X G (s/r) + rowPart a (-X) G (-(s/r))
  let g := fun s => 2 * (normalPart (-s) : ℂ)
  have hb : ∀ s ∈ Ioc (0:ℝ) p, ‖f s - g s‖ ≤ ε := fun s hs =>
    signed_normal_estimate a X G (div_pos hs.1 hr).ne' (-s) (P s) (hpos s hs) (hneg s hs)
  have hg : IntegrableOn g (Ioc 0 p) := by
    have h : IntegrableOn (fun s => normalPart (-s)) (Ioc 0 p) :=
      normalPart_int.mono_set Ioc_subset_Ioi_self
    exact h.ofReal.const_mul _
  have hm : Measurable f := ((rowPart_meas a X G).comp (by fun_prop :
    Measurable (fun s : ℝ => s/r))).add ((rowPart_meas a (-X) G).comp
      (by fun_prop : Measurable (fun s : ℝ => -(s/r))))
  have hi : IntegrableOn (fun s => f s - g s) (Ioc 0 p) :=
    IntegrableOn.of_bound (measure_Ioc_lt_top)
      (hm.aestronglyMeasurable.sub hg.aestronglyMeasurable) ε
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall hb))
  have hf : IntegrableOn f (Ioc 0 p) := by
    simpa only [sub_add_cancel] using hi.fun_add hg
  have ht := norm_setIntegral_le_of_norm_le_const (μ := volume) (measure_Ioc_lt_top) hb
  rw [integral_sub hf hg, volume_real_Ioc, sub_zero, max_eq_left hp.le] at ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ s in Ioc 0 p, g s) _).trans
    (add_le_add ht (normalPart_cutoff hp))

private theorem rowPart_smul (X G : Mat d) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    rowPart a (r • X) G t = r • rowPart a X G t := by
  have he (g : Fin d → ℝ) : rowPair a (r • X) g = r * rowPair a X g := by
    rw [rowPair,rowPair,frobInner_comm,frobInner_smul_left,frobInner_comm]
  unfold rowPart weightedPart
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  rw [he,show max (r*rowPair a X g) 0 = r*max (rowPair a X g) 0 by
    rw [mul_max_of_nonneg _ _ hr,mul_zero],Complex.real_smul,Complex.ofReal_mul]
  ring


/-! ## Change of variables with distinct projected and unshifted probes -/

namespace Shift

variable (K : SectionCone (MatE d))

def paired (z x : MatE d) (t : ℝ) :=
  (rowPart a (toMat (K.proj z)) (symPart (toMat x)) t +
    rowPart a (-(toMat (K.proj z))) (symPart (toMat x)) (-t)).re

private theorem real_part (X G : Mat d) (t : ℝ) :
    ((rowPart a X G t).re:ℂ) = rowPart a X G t := by
  have he : rowPart a X G t =
      ((∫ g, Real.exp (rowWeight a G t g)*max (rowPair a X g) 0 ∂standardPointLaw d : ℝ):ℂ) := by
    rw [rowPart,weightedPart,← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [Complex.ofReal_mul,Complex.ofReal_exp]
  rw [he,Complex.ofReal_re]

theorem paired_coe (z x : MatE d) (t : ℝ) :
    (paired a K z x t : ℂ) = rowPart a (toMat (K.proj z)) (symPart (toMat x)) t +
      rowPart a (-(toMat (K.proj z))) (symPart (toMat x)) (-t) := by
  rw [paired,Complex.add_re,Complex.ofReal_add,real_part,real_part]

theorem paired_rescale (hd : 0 < d) (z x : MatE d) (hn : 0 < ‖K.proj z‖)
    {T v : ℝ} (hT : 0 < T) (hv : 0 < v) :
    let r := probeRadius K z
    let X := endpointMatrix K z
    let G := symPart (toMat x)
    ((∫ t in Ioc 0 T, paired a K z x t : ℝ):ℂ) =
      (r/v) • ∫ s in Ioc 0 (v*T), rowPart a X G (s/v) + rowPart a (-X) G (-(s/v)) := by
  intro r X G
  have hr : 0 < r := by unfold r probeRadius; positivity
  have he : toMat (K.proj z) = r • X := by
    unfold X endpointMatrix r probeRadius
    rw [smul_smul,show ‖K.proj z‖ / (d:ℝ) * (d / ‖K.proj z‖) = 1 by field_simp,one_smul]
  let f := fun s => rowPart a X G (s/v) + rowPart a (-X) G (-(s/v))
  have hh (t) : (paired a K z x t:ℂ) = (r/v) • v • f (v*t) := by
    rw [paired_coe,he,← smul_neg,rowPart_smul a _ _ hr.le,
      rowPart_smul a _ _ hr.le,← smul_add,smul_smul,div_mul_cancel₀ _ hv.ne']
    unfold f
    rw [mul_div_cancel_left₀ _ hv.ne']
  rw [← integral_complex_ofReal]
  simp_rw [hh]
  rw [integral_smul,integral_smul,← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.smul_integral_comp_mul_left f v,mul_zero,
    intervalIntegral.integral_of_le (mul_pos hv hT).le]

theorem paired_drift (hd : 0 < d) (z x : MatE d) (hn : 0 < ‖K.proj z‖)
    {T v ε : ℝ} (hT : 0 < T) (hv : 0 < v) (P : ℝ → ℝ → ℂ) :
    let r := probeRadius K z
    let X := endpointMatrix K z
    let G := symPart (toMat x)
    (∀ s ∈ Ioc (0:ℝ) (v*T), ∀ u, ‖rowTilt a X G (s/v) (line u) - (leading s u + P s u)‖ ≤ ε) →
    (∀ s ∈ Ioc (0:ℝ) (v*T), ∀ u, ‖rowTilt a X G (-(s/v)) (-line u) - (leading s u - P s u)‖ ≤ ε) →
    |(∫ t in Ioc 0 T, paired a K z x t) - (r/v)*(1/2)| ≤
      ε*(r*T) + (r/v)*(2*Real.exp (-(v*T)^2/2)/(v*T)^2) := by
  intro r X G h1 h2
  have hr : 0 < r := by unfold r probeRadius;positivity
  have hh := truncated_drift a X G (mul_pos hv hT) hv P h1 h2
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    paired_rescale a K hd z x hn hT hv,Complex.ofReal_mul,← Complex.real_smul,
    ← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ r/v)).trans_eq (by field_simp)

end Shift
end EllipsoidFitting.CriticalCLT.Level
