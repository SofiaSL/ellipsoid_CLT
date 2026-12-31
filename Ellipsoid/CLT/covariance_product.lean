import Ellipsoid.CLT.covariance_radial
import Ellipsoid.CLT.covariance_statistics
import Ellipsoid.CLT.covariance_fluctuation

/-! # The product of the two losses

The quadratic approximation of Lemma 8.1 and the two marginal geometry
bounds imply equation (8.4), with an explicit error uniform in correlation.
The approximation is required only at a single Gaussian probe per cone.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow
open private first_preserving from Ellipsoid.CLT.covariance_cut

section Replacement

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y F G : Ω → ℝ} {ε : ℝ}

private lemma cov_bound {b e : ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hb : 0 ≤ b) (he : 0 ≤ e)
    (hx : (∫ z, X z^2 ∂μ) ≤ b^2) (hy : (∫ z, Y z^2 ∂μ) ≤ e^2) :
    |covariance X Y μ| ≤ b * e := by
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow]
  exact (covariance_sq hX hY).trans (mul_le_mul
    ((variance_le_expectation_sq hX.aestronglyMeasurable).trans hx)
    ((variance_le_expectation_sq hY.aestronglyMeasurable).trans hy)
    (variance_nonneg _ _) (sq_nonneg _))

private lemma cov_replace (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (hf : (∫ z, F z ^ 2 ∂μ) ≤ 500^2) (hg : (∫ z, G z ^ 2 ∂μ) ≤ 500^2)
    (he : 0 ≤ ε) (hx : (∫ z, (X z - F z)^2 ∂μ) ≤ ε^2)
    (hy : (∫ z, (Y z - G z)^2 ∂μ) ≤ ε^2) :
    |covariance X Y μ - covariance F G μ| ≤ ε^2 + 1000*ε := by
  have h₁ := cov_bound (hX.sub hF) (hY.sub hG) he he hx hy
  have h₂ := cov_bound (hX.sub hF) hG he (by norm_num) hx hg
  have h₃ := cov_bound hF (hY.sub hG) (by norm_num) he hf hy
  rw [covariance_sub_sub hX hF hY hG] at h₁
  rw [covariance_sub_left hX hF hG] at h₂
  rw [covariance_sub_right hF hY hG] at h₃
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]

private lemma mul_near_one {x y u : ℝ} (hu : u ≤ 1) (hx : |x-1| ≤ u) (hy : |y-1| ≤ u) :
    |x*y-1| ≤ 3*u := by
  have hb : |x| ≤ 2 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hx]
  rw [show x*y-1 = x*(y-1)+(x-1) by ring]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_mul _ _).le.trans
    (mul_le_mul hb hy (abs_nonneg _) (by norm_num))) hx).trans_eq (by ring))

end Replacement

variable {d : ℕ} {a b c r ε : ℝ} {K M : SectionCone (MatE d)}

/-- Mean square of the quadratic approximation error for one loss.
The independent second probe is integrated out.
Paper: Companion Lemma 8.1. -/
def lossError (a : ℝ) (K : SectionCone (MatE d)) :=
  ∫ p, (leftLoss a K p - leftStat a K p ^ 2)^2 ∂jointLaw d

lemma error_right (hc : c ∈ Icc (0:ℝ) 1) (b : ℝ) (M : SectionCone (MatE d)) :
    (∫ p, (rightLoss c b M p - rightStat c b M p ^ 2)^2 ∂jointLaw d) = lossError b M := by
  exact integral_swap_joint hc (fun g _ x =>
    (M.energy x - (M.cut (Level.rowVector b g)).energy x -
      (⟪Level.rowVector b g, M.proj x⟫ / radius M)^2)^2)

lemma proxy_lp {e : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (h : Fourth (jointLaw d) (leftStat a K) (rightStat c b M) (overlap c K M) e) :
    MemLp (fun p => leftStat a K p^2) 2 (jointLaw d) ∧
    MemLp (fun p => rightStat c b M p^2) 2 (jointLaw d) := by
  have hx' : MemLp (fun p => leftStat a K p^2) 2 (jointLaw d) := by
    apply (memLp_two_iff_integrable_sq ((statistic_meas a K measurable_fst).pow_const
      2).aestronglyMeasurable).mpr
    simpa only [← pow_mul] using h.xx
  have hy' : MemLp (fun p => rightStat c b M p^2) 2 (jointLaw d) := by
    apply (memLp_two_iff_integrable_sq ((statistic_meas b M (mix_preserving hc).measurable).pow_const
      2).aestronglyMeasurable).mpr
    simpa only [← pow_mul] using h.yy
  exact ⟨hx',hy'⟩

/-- The two squared row statistics have covariance 2q² to leading order.
Only the geometry of the two individual cones is used.
Paper: Companion Section 8.2, equation (8.4). -/
theorem square_covariance (hd : 0 < d) (hr : r ≤ 1)
    (hx : Regular r a K) (hy : Regular r b M) (hc : c ∈ Icc (0:ℝ) 1) :
    |covariance (fun p => leftStat a K p ^ 2) (fun p => rightStat c b M p ^ 2) (jointLaw d)
      - 2 * overlap c K M ^ 2| ≤ 230003 * r^2 := by
  have h := joint_moments hd hr hx hy hc
  have hs := mul_near_one (pow_le_one₀ hx.pos.le hr (n:=2))
    (stat_second hd hx first_preserving) (stat_second hd hy (mix_preserving hc))
  obtain ⟨hx',hy'⟩ := proxy_lp hc h
  rw [covariance_eq_sub hx' hy', abs_le]
  simp only [Pi.mul_apply, leftStat, rightStat] at *
  have hu := h.product
  constructor <;> linarith only [abs_le.mp hu, abs_le.mp hs]

/-- Quantitative form of (8.4), uniform over the whole correlation interval.
The error consists of the two L² errors in Lemma 8.1 and an O(r²) term
from the projected norms, trace shifts, and fourth cumulants.
Paper: Companion Section 8.2, equation (8.4). -/
theorem loss_covariance (hd : 0 < d) (hr : r ≤ 1)
    (hx : Regular r a K) (hy : Regular r b M) (hc : c ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ ε) (hK : lossError a K ≤ ε^2) (hM : lossError b M ≤ ε^2) :
    |lossCov c a b K M - 2 * overlap c K M ^ 2| ≤ ε^2 + 1000*ε + 230003*r^2 := by
  have h := joint_moments hd hr hx hy hc
  obtain ⟨hx',hy'⟩ := proxy_lp hc h
  have h₁ : MemLp (leftLoss a K) 2 (jointLaw d) :=
    (((energy_lp K).comp_measurePreserving first_preserving).comp_snd
      (standardPointLaw d)).sub (cut_lp K a first_preserving)
  have h₂ : MemLp (rightLoss c b M) 2 (jointLaw d) :=
    (((energy_lp M).comp_measurePreserving (mix_preserving hc)).comp_snd
      (standardPointLaw d)).sub (cut_lp M b (mix_preserving hc))
  refine (abs_sub_le _ _ _).trans (add_le_add
    (cov_replace h₁ h₂ hx' hy' ?_ ?_ he hK ((error_right hc b M).le.trans hM))
    (square_covariance hd hr hx hy hc))
  · simp only [← pow_mul, show 2*2 = (4:ℕ) by decide]
    nlinarith only [(abs_le.mp h.left).2, pow_le_one₀ hx.pos.le hr (n:=2)]
  · simp only [← pow_mul, show 2*2 = (4:ℕ) by decide]
    nlinarith only [(abs_le.mp h.right).2, pow_le_one₀ hx.pos.le hr (n:=2)]

/-- Uniform convergence in (8.4) from the marginal square approximations.
Both the levels and the histories may vary with dimension.
Paper: Companion Section 8.2, equation (8.4). -/
theorem loss_covariance_uniform {a b r : ℕ → ℝ} {K M : ∀ d, SectionCone (MatE d)}
    (hx : ∀ᶠ d in atTop, Regular (r d) (a d) (K d))
    (hy : ∀ᶠ d in atTop, Regular (r d) (b d) (M d))
    (hr : Tendsto r atTop (𝓝 0))
    (hK : Tendsto (fun d => lossError (a d) (K d)) atTop (𝓝 0))
    (hM : Tendsto (fun d => lossError (b d) (M d)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ d in atTop, ∀ c ∈ Icc (0:ℝ) 1,
      |lossCov c (a d) (b d) (K d) (M d) - 2 * overlap c (K d) (M d) ^ 2| < δ := by
  let u := fun d => Real.sqrt (lossError (a d) (K d) + lossError (b d) (M d))
  have hu : Tendsto u atTop (𝓝 0) := by simpa [u] using (hK.add hM).sqrt
  have hs := ((hu.pow 2).add (hu.const_mul 1000)).add ((hr.pow 2).const_mul 230003)
  norm_num at hs
  filter_upwards [hx,hy,hr.eventually_le_const zero_lt_one, hs.eventually_lt_const hδ,
    eventually_gt_atTop (0:ℕ)] with d h₁ h₂ hd he hp
  intro c hc
  have ha : 0 ≤ lossError (a d) (K d) := integral_nonneg fun _ => sq_nonneg _
  have hb : 0 ≤ lossError (b d) (M d) := integral_nonneg fun _ => sq_nonneg _
  refine (loss_covariance hp hd h₁ h₂ hc (Real.sqrt_nonneg _) ?_ ?_).trans_lt he
  · rw [Real.sq_sqrt (add_nonneg ha hb)]
    exact le_add_of_nonneg_right hb
  rw [Real.sq_sqrt (add_nonneg ha hb)]
  exact le_add_of_nonneg_left ha

end EllipsoidFitting.CriticalCLT.CovarianceCut
