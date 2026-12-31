import Ellipsoid.CLT.covariance_sixth
import Ellipsoid.CLT.covariance_ray_lp
import Ellipsoid.CLT.covariance_product
import Ellipsoid.CLT.covariance_polynomial
import Ellipsoid.CLT.covariance_ray

/-! # The energy difference on the original ray

Integrating the model speeds gives a cubic mixed moment and a fourth
moment. Their Gaussian values produce 2bq − b²/2. On each bounded time
interval the error is controlled in L² before multiplying the two
factors. The model tail is bounded by sixth moments.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow

variable {d : ℕ} {a b c r R T : ℝ} {K M : SectionCone (MatE d)}

/-- The ratio b in (8.5), with K the cone on which the loss is taken. -/
def ratio (c : ℝ) (K M : SectionCone (MatE d)) := c * radius M / radius K

def modelPair (c a b R : ℝ) (K M : SectionCone (MatE d)) :=
  ∫ w, modelAt (radius K) (ratio c K M) (leftStat a K w) (rightStat c b M w) R ∂jointLaw d

def tailCost (c a b R : ℝ) (K M : SectionCone (MatE d)) :=
  4 * (2 * |ratio c K M| + ratio c K M ^ 2) *
    ((∫ w, |leftStat a K w|^6 ∂jointLaw d) + ∫ w, |rightStat c b M w|^6 ∂jointLaw d) /
      (radius K * R)^2

def fourthCost (B r : ℝ) := (|2*B/3| + |B^2/6|) * (230000 * r^2)

lemma radius_pos (hd : 0 < d) (h : 0 < K.dimension) : 0 < radius K := by
  unfold radius
  positivity

private lemma cancel_fourth {B q u v e : ℝ} (hu : |u - 3*q| ≤ e) (hv : |v - 3| ≤ e) :
    |(2*B/3*u - B^2/6*v) - (2*B*q - B^2/2)| ≤ (|2*B/3| + |B^2/6|)*e := by
  rw [show 2*B/3*u - B^2/6*v - (2*B*q - B^2/2) =
    2*B/3*(u-3*q) - B^2/6*(v-3) by ring, add_mul]
  exact (abs_sub _ _).trans (add_le_add ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left hu (abs_nonneg _))) ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left hv (abs_nonneg _))))

/-- Integrate the model and evaluate its two moments. The sign of the
quadratic term is opposite to that of the translated contribution.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem model_pair_bound (hd : 0 < d) (hr : r ≤ 1)
    (hx : Regular r a K) (hy : Regular r b M) (hc : c ∈ Icc (0:ℝ) 1) (hR : 0 < R)
    (hi : MemLp (leftStat a K) 6 (jointLaw d)) (hj : MemLp (rightStat c b M) 6 (jointLaw d)) :
    |modelPair c a b R K M -
        (2 * ratio c K M * overlap c K M - ratio c K M ^ 2 / 2)| ≤
      tailCost c a b R K M + fourthCost (ratio c K M) r := by
  have h := joint_moments hd hr hx hy hc
  exact (abs_sub_le _ _ _).trans (add_le_add
    (model_tail (radius_pos hd hx.dim) hR _ hi hj).2 (cancel_fourth h.cubic h.left))

/-! ## The speed and the change of the old energy on a bounded interval -/

abbrev intervalLaw (d : ℕ) (R : ℝ) :=
  (jointLaw d).prod (volume.restrict (Ioc 0 R))

def rms (R : ℝ) (f : Joint d × ℝ → ℝ) :=
  Real.sqrt (∫ z, f z ^ 2 ∂intervalLaw d R)

/-- Error from the two separate L² approximations on one sign of a ray. -/
def productCost (c a b R : ℝ) (K M : SectionCone (MatE d)) (σ : ℝ) :=
  rms R (raySpeed a K σ - proxySpeed a K σ) * rms R (rayChange c a M σ) +
    rms R (proxySpeed a K σ) * rms R (rayChange c a M σ - proxyChange c b K M σ)

def compactCost (c a b R : ℝ) (K M : SectionCone (MatE d)) :=
  2 * (productCost c a b R K M 1 + productCost c a b R K M (-1))

private lemma split_integral {f g : Joint d × ℝ → ℝ}
    (hf : Integrable f (intervalLaw d R)) (hg : Integrable g (intervalLaw d R)) :
    (∫ w, (∫ t in Ioc 0 R, f (w,t) + g (w,t)) ∂jointLaw d) =
      (∫ z, f z ∂intervalLaw d R) + ∫ z, g z ∂intervalLaw d R := by
  rw [← integral_add hf hg, intervalLaw, integral_prod _ (hf.fun_add hg)]

private def actual (c a : ℝ) (K M : SectionCone (MatE d)) (σ : ℝ) (z : Joint d × ℝ) :=
  raySpeed a K σ z * rayChange c a M σ z

private def model (c a b : ℝ) (K M : SectionCone (MatE d)) (σ : ℝ) (z : Joint d × ℝ) :=
  proxySpeed a K σ z * proxyChange c b K M σ z

private lemma compare_sign {σ : ℝ}
    (h : MemLp (raySpeed a K σ) 2 (intervalLaw d R) ∧
      MemLp (rayChange c a M σ) 2 (intervalLaw d R) ∧
      MemLp (proxySpeed a K σ) 2 (intervalLaw d R) ∧
      MemLp (proxyChange c b K M σ) 2 (intervalLaw d R)) :
    Integrable (actual c a K M σ) (intervalLaw d R) ∧
    Integrable (model c a b K M σ) (intervalLaw d R) ∧
    |(∫ z, actual c a K M σ z ∂intervalLaw d R) -
      ∫ z, model c a b K M σ z ∂intervalLaw d R| ≤ productCost c a b R K M σ :=
  ⟨h.1.integrable_mul h.2.1, h.2.2.1.integrable_mul h.2.2.2,
    integral_product_error h.1 h.2.1 h.2.2.1 h.2.2.2⟩

private lemma actual_eq (ha : Integrable (actual c a K M 1) (intervalLaw d R))
    (hc : Integrable (actual c a K M (-1)) (intervalLaw d R)) :
    originalPair c a R K M =
      2 * ((∫ z, actual c a K M 1 z ∂intervalLaw d R) +
        ∫ z, actual c a K M (-1) z ∂intervalLaw d R) := by
  rw [← split_integral ha hc]
  rfl

private lemma model_eq (hb : Integrable (model c a b K M 1) (intervalLaw d R))
    (hd : Integrable (model c a b K M (-1)) (intervalLaw d R)) :
    modelPair c a b R K M =
      2 * ((∫ z, model c a b K M 1 z ∂intervalLaw d R) +
        ∫ z, model c a b K M (-1) z ∂intervalLaw d R) := by
  rw [← split_integral hb hd, modelPair]
  unfold modelAt
  rw [integral_const_mul]
  rfl

private lemma add_errors {x y u v e f : ℝ} (h : |x-u| ≤ e) (h' : |y-v| ≤ f) :
    |2 * (x+y) - 2 * (u+v)| ≤ 2*(e+f) := by
  rw [← mul_sub,add_sub_add_comm,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h h')) (by norm_num)

private lemma compact_bound
    (h : ∀ σ, MemLp (raySpeed a K σ) 2 (intervalLaw d R) ∧
      MemLp (rayChange c a M σ) 2 (intervalLaw d R) ∧
      MemLp (proxySpeed a K σ) 2 (intervalLaw d R) ∧
      MemLp (proxyChange c b K M σ) 2 (intervalLaw d R)) :
    |originalPair c a R K M - modelPair c a b R K M| ≤ compactCost c a b R K M := by
  obtain ⟨ha,hb,hp⟩ := compare_sign (h 1)
  obtain ⟨hc,hd,hn⟩ := compare_sign (h (-1))
  rw [actual_eq ha hc, model_eq hb hd]
  exact add_errors hp hn

/-! ## Bounds uniform in the probe correlation -/

open private first_preserving from Ellipsoid.CLT.covariance_cut

lemma sqrt_dimension_le (K : SectionCone (MatE d)) : Real.sqrt K.dimension ≤ d := by
  have hd : K.dimension ≤ (d:ℝ)^2 :=
    (integral_mono ((energy_lp K).integrable one_le_two)
      integrable_norm_sq_matE K.energy_le).trans_eq integral_norm_sq_matE
  exact (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,hd⟩)

lemma radius_le (hd : 0 < d) (K : SectionCone (MatE d)) : radius K ≤ 1 :=
  (div_le_one (by positivity : 0 < (d:ℝ))).mpr (sqrt_dimension_le K)

lemma ratio_bound (hd : 0 < d) (hc : c ∈ Icc (0:ℝ) 1)
    {p : ℝ} (hp : 0 < p) (hk : p ≤ radius K) :
    |ratio c K M| ≤ 1 / p := by
  have hn : 0 ≤ radius M := by unfold radius; positivity
  have hu := (mul_le_of_le_one_left hn hc.2).trans (radius_le hd M)
  rw [ratio, abs_of_nonneg (div_nonneg (mul_nonneg hc.1 hn) (hp.le.trans hk))]
  exact div_le_div₀ zero_le_one hu hp hk

def momentRemainder (p r R : ℝ) :=
  4 * (2*(1/p) + (1/p)^2) * (3000000000 / p^6 + 3000000000 / p^6) / (p*R)^2 +
    (2*(1/p)/3 + (1/p)^2/6) * (230000*r^2)

private lemma cost_bound (hd : 0 < d) (hr : r ≤ 1) (hx : Regular r a K)
    (hy : Regular r b M) (hc : c ∈ Icc (0:ℝ) 1) (hR : 0 < R)
    {p : ℝ} (hp : 0 < p) (hk : p ≤ radius K) (hm : p ≤ radius M) :
    tailCost c a b R K M + fourthCost (ratio c K M) r ≤ momentRemainder p r R := by
  have hb := ratio_bound (M := M) hd hc hp hk
  have hv := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hv
  have hu := stat_sixth_uniform hd hr hx first_preserving hp hk
  have hw := stat_sixth_uniform hd hr hy (mix_preserving hc) hp hm
  unfold momentRemainder fourthCost tailCost
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by norm_num : (0:ℝ) < 3), abs_of_nonneg (by positivity : 0 ≤ ratio c K M ^ 2 / 6)]
  have hk' := hp.trans_le hk
  have hi : 0 ≤ ∫ w, |leftStat a K w|^6 ∂jointLaw d := integral_nonneg fun _ => by positivity
  have hj : 0 ≤ ∫ w, |rightStat c b M w|^6 ∂jointLaw d := integral_nonneg fun _ => by positivity
  gcongr

/-- The two L² approximations on [0,R] determine the original-ray
contribution up to a sixth-moment tail and a fourth-moment error.
Paper: Companion Lemma 8.2. -/
theorem original_compact (hd : 0 < d) (hr : r ≤ 1) (hx : Regular r a K)
    (hy : Regular r b M) (hc : c ∈ Icc (0:ℝ) 1) (hR : 0 < R)
    {p : ℝ} (hp : 0 < p) (hk : p ≤ radius K) (hm : p ≤ radius M) :
    |originalPair c a R K M - (2*ratio c K M * overlap c K M - ratio c K M^2/2)| ≤
      compactCost c a b R K M + momentRemainder p r R := by
  have hu := model_pair_bound hd hr hx hy hc hR (leftStat_six a K) (rightStat_six hc b M)
  exact (abs_sub_le _ _ _).trans (add_le_add (compact_bound (fun σ => ray_lp hc a b K M σ R))
    (hu.trans (cost_bound hd hr hx hy hc hR hp hk hm)))

end EllipsoidFitting.CriticalCLT.CovarianceCut
