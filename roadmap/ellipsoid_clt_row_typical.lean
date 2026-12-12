import roadmap.ellipsoid_clt_row_signed
import roadmap.ellipsoid_clt_summation

/-!
# Reduction of the truncated row estimates to typical Gaussian probes

A typical set need only control the folded width, covariance and trace
tests on a bounded segment and at two real endpoints. We integrate the
two sign tests and absorb every exceptional term into the bias of the
pilot process, uniformly over the whole width band.
-/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory Set Filter Real
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT
open TighterWindow RowVariation
namespace PilotWidth

variable {d : ℕ} (K : SectionCone (MatE d))

/-! ## The scales for a single section -/

def cutoffTime := log d / (√K.dimension / d)
def segmentScale := log d ^ 20 * √((d:ℝ) / K.dimension)

/-- A good set can be chosen separately for each section. The
exception probability is evaluated under the original joint law. -/
def TypicalProbes : Prop :=
  let T := cutoffTime K
  let p := log d
  ∃ D : Set (MatE d), MeasurableSet D ∧
    (∀ t ∈ Icc (0:ℝ) T, shiftedException t D + shiftedException (-t) D ≤ 1/(2*(d:ℝ)^8)) ∧
    ∀ x ∈ D, GoodEndpoint K T p 1 x ∧ GoodEndpoint K T p (-1) x ∧
      probeRadius K x * T ≤ 2*p ∧ GoodSegment K x T p (segmentScale K)

private theorem cutoff_size {D p δ : ℝ} (hd : 1 ≤ D) (hp : 4 ≤ p)
    (hl : D*p^126 ≤ δ) (hu : δ ≤ D^2) :
    let T := p / (√δ / D)
    p^2 ≤ D ∧ 0 < T ∧ 2*T ≤ √D ∧ T ≤ D := by
  intro T
  have hD : 0 < D := by linarith
  have hP : 0 < p := by linarith
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hl
  have h4 : 4*p^2 ≤ p^126 := calc
    _ ≤ p*p^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    _ = p^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ p) (by decide)
  have h3 : p^126 ≤ D := by
    apply le_of_mul_le_mul_left _ hD
    simpa only [sq] using hl.trans hu
  have ht : 0 < T := by unfold T; positivity
  have h : 2*T ≤ √D := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),sq_sqrt hD.le]
    unfold T
    rw [mul_pow, div_pow, div_pow, sq_sqrt hδ.le]
    field_simp
    linarith only [hl,mul_le_mul_of_nonneg_left h4 hD.le]
  exact ⟨by linarith only [h4,h3,sq_nonneg p],ht,h,
    by linarith [show √D ≤ D from Real.sqrt_le_iff.mpr ⟨hD.le,by nlinarith⟩]⟩

private theorem segment_scale_sq (hδ : 0 < K.dimension) :
    (segmentScale K)^2 = log d ^ 40 * ((d:ℝ)/K.dimension) := by
  rw [segmentScale,mul_pow,Real.sq_sqrt (by positivity),← pow_mul]

private theorem segment_scale_ge (hd : 0 < (d:ℝ)) (hp : 1 ≤ log d)
    (hl : 0 < K.dimension) (hu : K.dimension ≤ (d:ℝ)^2) :
    1/(d:ℝ) ≤ (segmentScale K)^2 := by
  rw [segment_scale_sq K hl]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp))
  field_simp
  exact hu

private theorem segment_tail {D : ℝ} (hd : 0 < D) (hp : 32000 ≤ log D) :
    Real.exp (-(log D ^ 2/32000)) ≤ 1/D := by
  rw [one_div,← Real.exp_log hd,← Real.exp_neg,Real.log_exp,Real.exp_le_exp]
  nlinarith

private theorem truncated_tail {p r e : ℝ} (hp : 4 ≤ p) (hl : 3*p/4 ≤ r)
    (ht : Real.exp (-(p^2/32000)) ≤ e^2) :
    2*Real.exp (-r^2/2)/r^2 ≤ 2*e^2 := by
  have hr : 1 ≤ r := by linarith
  have ha : Real.exp (-r^2/2) ≤ e^2 := by
    refine (Real.exp_le_exp.mpr ?_).trans ht
    nlinarith [pow_le_pow_left₀ (show 0 ≤ 3*p/4 by linarith) hl 2, sq_nonneg p]
  exact (div_le_self (by positivity) (one_le_pow₀ hr)).trans (by linarith)

/-! ## The atypical cost and its absorption into the width bias -/

private theorem exceptional_cost {D T : ℝ} (hd : 1 ≤ D) (ht : T ≤ D) :
    2*T*(2*((1+8/D)/D^3) + D^3*(1/(2*D^8))) + 1/(2*D^8) ≤ 39*(1/D) := by
  have hD : 0 < D := by linarith
  have h8 : 8/D ≤ 8 := (div_le_iff₀ hD).mpr (by linarith)
  have h1 : (1+8/D)/D^3 ≤ 9/D^3 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2 : D^3*(1/(2*D^8)) ≤ 1/D^3 := by
    field_simp
    nlinarith [one_le_pow₀ (n := 2) hd]
  have h3 : 1/(2*D^8) ≤ 1/D := one_div_le_one_div_of_le hD
    (by linarith [pow_le_pow_right₀ hd (show 1 ≤ (8:ℕ) by decide), pow_one D])
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num))
    (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2)
    (by positivity) (by positivity)) h3).trans ?_
  field_simp
  linarith

private theorem scale_bias {p D δ r e : ℝ} (hp : 1 ≤ p) (hD : 0 < D) (hr : 0 < r)
    (hl : r/2 ≤ δ) (he : e^2 = p^40*(D/δ)) (hu : 1/D ≤ e^2) :
    2*(Real.exp 2*(62*e^2)*(2*p) + 2*e^2) + 39*(1/D) ≤
      (496*Real.exp 2 + 86)*p^60*D*(1/r) := by
  have hδ : 0 < δ := by linarith
  have h1 : e^2*p ≤ 2*p^60*D*(1/r) := by
    rw [he,show p^40*(D/δ)*p = p^41*(D/δ) by ring]
    refine (mul_le_mul (pow_le_pow_right₀ hp (show 41 ≤ (60:ℕ) by decide))
      (show D/δ ≤ D/(r/2) from div_le_div_of_nonneg_left hD.le (by positivity) hl)
      (by positivity) (by positivity)).trans_eq ?_
    ring
  have h2 := le_mul_of_one_le_right (sq_nonneg e) hp
  linarith only [hu,h1,h2,mul_le_mul_of_nonneg_left h1 (Real.exp_pos 2).le]

open private PilotWidth.dim_bound from roadmap.ellipsoid_clt_row_tail

private theorem typical_drift (hd : 0 < (d:ℝ)) (hp : 4 ≤ log d)
    (hk : ∀ x ∈ K, (toMat x).IsSymm)
    {T e : ℝ} (hT : 0 < T) (ht : 2*T ≤ √d) (hdp : log d ^ 2 ≤ d)
    (htail : Real.exp (-(log d ^ 2/32000)) ≤ e^2)
    (x : MatE d) (hx : GoodEndpoint K T (log d) 1 x)
    (hr : probeRadius K x * T ≤ 2*log d) (hg : GoodSegment K x T (log d) e) :
    |(∫ t in Ioc 0 T, pairedPart K x t) - 1/2| ≤
      Real.exp 2*(62*e^2)*(2*log d) + 2*e^2 := by
  have hl : 3*log d/4 ≤ probeRadius K x * T := by
    rw [probeRadius,div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith only [hx.2.1]
  exact (pairedPart_segment K (by exact_mod_cast hd) x (hk _ (K.proj_mem x))
    (by linarith) hdp hT ht htail hg).trans (add_le_add
      (mul_le_mul_of_nonneg_left hr (by positivity)) (truncated_tail hp hl htail))

/-- Both inputs to the truncated pilot estimate follow from the
trace and width tests on typical translated probes.
Paper: Successive sections, Section 4, equation (7). -/
theorem TypicalProbes.truncated (h : TypicalProbes K) (hd : 2 ≤ d)
    (hp : 32000 ≤ log d) (hk : ∀ x ∈ K, (toMat x).IsSymm)
    (hl : (d:ℝ)*log d ^ 126 ≤ K.dimension) {r : ℝ} (hr : 0 < r)
    (hlr : r/2 ≤ K.dimension) :
    |1 - 2 * ∫ g, loss K (cutoffTime K) g ∂standardPointLaw d| ≤
      (496*Real.exp 2 + 86)*log d ^ 60*d*(1/r) ∧
    escapeProbability K (cutoffTime K) ≤ 1/(d:ℝ)^8 := by
  let T := cutoffTime K
  let e := segmentScale K
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hdp : 0 < (d:ℝ) := by linarith
  have hδ : 0 < K.dimension := by linarith
  have hu := PilotWidth.dim_bound K
  have he : 1/(d:ℝ) ≤ e^2 := segment_scale_ge K hdp (by linarith) hδ hu
  have htail := (segment_tail hdp hp).trans he
  obtain ⟨h2,hT,ht,hTd⟩ := cutoff_size hD (by linarith : 4 ≤ log d) hl hu
  obtain ⟨D,hD',hb,hg⟩ := h
  refine ⟨?_,escape_of_good hd (by linarith) K hk hT.ne' hD'
    (hb T ⟨hT.le,le_rfl⟩) (fun x hx => ⟨(hg x hx).1,(hg x hx).2.1⟩)⟩
  have hi (x) (hx : x ∈ D) := typical_drift K hdp (by linarith) hk hT ht h2 htail x
    (hg x hx).1 (hg x hx).2.2.1 (hg x hx).2.2.2
  have hp' : 0 < log d := by linarith
  have hc := mean_loss_bound K (by omega) (fun x hx => isHermitian_iff_isSymm.mpr (hk x hx))
    hD' hT.le (show 0 < (d:ℝ)^3 by positivity) (by positivity) hb hi
  rw [add_assoc] at hc
  exact hc.trans ((add_le_add le_rfl (exceptional_cost hD hTd)).trans
    (scale_bias (by linarith : 1 ≤ log d) hdp hr hlr (segment_scale_sq K hδ) he))

/-- A uniform typical-probe theorem suffices for the truncated pilot
estimate. No separate hypotheses on conditional loss means or escape
probabilities are required.
Paper: Successive sections, Section 4, equation (7). -/
theorem truncatedEstimate_of_typical {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α)
    (ht : ∀ᶠ d in atTop, ∀ l < pilotCount d (m d), ∀ v : Fin (m d) → Fin d → ℝ,
      |offset l v| ≤ band d → TypicalProbes (prefixCone v l)) :
    TruncatedEstimate m := by
  refine ⟨496*Real.exp 2 + 86,by positivity,?_⟩
  filter_upwards [ht,width_lower hm,eventually_ge_atTop 2,
    log_atTop.eventually_ge_atTop 32000] with d ht' hw hd hp
  intro l hl v hv
  have hi : l < m d := hl.trans_le (Nat.sub_le _ _)
  obtain ⟨h1,h2⟩ := hw l hl v hv
  exact TypicalProbes.truncated _ (ht' l hl v hv) hd hp
    (fun x hx => isHermitian_iff_isSymm.mp ((mem_prefixCone v l x).mp hx).1.isHermitian) h2
    (by exact_mod_cast Nat.sub_pos_of_lt hi) h1

end PilotWidth
end EllipsoidFitting.CriticalCLT
