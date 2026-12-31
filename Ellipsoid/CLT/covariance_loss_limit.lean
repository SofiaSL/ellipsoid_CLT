import Ellipsoid.CLT.covariance_mixed
import Ellipsoid.CLT.covariance_line

/-! # From compact line approximations to the full squared loss error

On a fixed interval the quadratic minimum controls the loss unless a ray
escapes or the quadratic minimizer lies outside the interval. Fourth and
sixth moments control the error on these exceptional events. We send
the dimension to infinity before enlarging the interval.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow
open private first_preserving from Ellipsoid.CLT.covariance_cut
open private major major_moment from Ellipsoid.CLT.covariance_missed

/-! ## A finite estimate -/

section Finite

variable {d : ℕ} {K : SectionCone (MatE d)} {p a r R B : ℝ}

lemma leftLoss_fourth_integrable (a : ℝ) (K : SectionCone (MatE d)) :
    Integrable (fun z => leftLoss a K z ^ 4) (jointLaw d) := by
  have hu : MeasurePreserving (fun z : Joint d => z.2.1) (jointLaw d) (stdGaussian (MatE d)) :=
    first_preserving.comp measurePreserving_snd
  have hx : MemLp (leftLoss a K) 2 (jointLaw d) :=
    (((energy_lp K).comp_measurePreserving first_preserving).comp_snd
      (standardPointLaw d)).sub (cut_lp K a first_preserving)
  refine (major_moment hu).1.mono_nonneg (hx.aestronglyMeasurable.pow 4)
    (.of_forall fun _ => by positivity) (.of_forall fun z => ?_)
  have hn : 0 ≤ leftLoss a K z :=
    sub_nonneg.mpr (Level.Free.energy_mono (K := K) (C := K.cut (Level.rowVector a z.1))
      (fun _ h => ((K.mem_cut _ _).mp h).1) z.2.1)
  exact pow_le_pow_left₀ hn (le_max_of_le_left
    ((sub_le_self _ ((K.cut _).energy_nonneg _)).trans (K.energy_le _))) _

private lemma tail_sq (x y : ℝ) {N : ℝ} (hn : 1 ≤ N) :
    (x - y^2)^2 ≤ (x^4 + 2*|y|^6) / N + 3*N^2 := by
  have hn₀ : 0 < N := by linarith
  have h : N * y^4 ≤ y^6 + N^3 := by
    rcases le_total (y^2) N with h|h
    · have h₁ := pow_le_pow_left₀ (sq_nonneg _) h 2
      nlinarith only [mul_le_mul_of_nonneg_left h₁ hn₀.le, show 0 ≤ y^6 by positivity]
    nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ y^4 by positivity),
      show 0 ≤ N^3 by positivity]
  rw [Even.pow_abs (by decide : Even 6), ← sub_le_iff_le_add, le_div_iff₀ hn₀]
  nlinarith only [h, sq_nonneg (x^2-N), mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg N),
    mul_nonneg hn₀.le (sq_nonneg (x+y^2))]

private lemma tail_large (x y : ℝ) {N : ℝ} (hn : 1 ≤ N) (hy : N ≤ |y|) :
    (x - y^2)^2 ≤ (x^4 + 5*|y|^6) / N := by
  have hn₀ : 0 < N := by linarith
  have hh := (pow_le_pow_right₀ hn (by decide : 3 ≤ 6)).trans (pow_le_pow_left₀ hn₀.le hy 6)
  refine (tail_sq x y hn).trans ?_
  rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ hn₀]
  linarith only [hh]

private def escaped (a : ℝ) (K : SectionCone (MatE d)) (R : ℝ) :=
  {z : Joint d | K.escapes R z.2.1 (Level.rowVector a z.1)}

private lemma pointwise (hp : 0 < p) (hk : p ≤ radius K) (hR : 0 < R) (hn : 1 ≤ p*R)
    (z : Joint d) {e : ℝ} (hq : ∀ t ∈ Icc (-R) R,
      |lineRemainder K z.2.1 (Level.rowVector a z.1) t| ≤ e) :
    (leftLoss a K z - leftStat a K z ^ 2)^2 ≤ e^2 +
      (leftLoss a K z ^ 4 + 5 * |leftStat a K z|^6)/(p*R) +
      (escaped a K R).indicator (fun _ => 3*(p*R)^2) z := by
  have hn' : 0 ≤ p*R := by positivity
  by_cases hs : z ∈ escaped a K R
  · rw [indicator_of_mem hs]
    refine (tail_sq _ _ hn).trans (add_le_add ?_ le_rfl)
    exact le_add_of_nonneg_of_le (sq_nonneg _) (div_le_div_of_nonneg_right
      (by gcongr; norm_num) hn')
  rw [indicator_of_notMem hs, add_zero]
  rcases le_total |leftStat a K z| (p*R) with hm|hm
  · have hr := hp.trans_le hk
    have h := leftLoss_quadratic a K z hr hR.le
      (hm.trans (mul_le_mul_of_nonneg_right hk hR.le)) hs (e := e) (by
        intro t ht
        refine le_trans (le_of_eq ?_) (hq t ht)
        unfold lineRemainder leftStat statistic
        congr 1
        field_simp
        ring)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h _).trans (le_add_of_nonneg_right (by positivity))
  exact (tail_large _ _ hn hm).trans (le_add_of_nonneg_left (sq_nonneg _))

/-- The error on the finite interval, the moment tails and the missed
rays each contribute separately to the mean square.
Paper: Companion Lemma 8.1. -/
theorem lossError_le (hd : 0 < d) (hr : r ≤ 1) (hreg : Regular r a K)
    (hp : 0 < p) (hk : p ≤ radius K) (hR : 0 < R) (hn : 1 ≤ p*R)
    (h4 : (∫ z, leftLoss a K z ^ 4 ∂jointLaw d) ≤ B)
    {E : Joint d → ℝ} (hE : Integrable (fun z => E z ^ 2) (jointLaw d))
    (hq : ∀ z, ∀ t ∈ Icc (-R) R,
      |lineRemainder K z.2.1 (Level.rowVector a z.1) t| ≤ E z) :
    lossError a K ≤ (∫ z, E z^2 ∂jointLaw d) + (B + 5*(3000000000/p^6))/(p*R) +
      Level.escapeProbability a K R * (3*(p*R)^2) := by
  have hi := leftLoss_fourth_integrable a K
  have hj := (leftStat_six a K).integrable_norm_pow (p := 6) (by decide)
  simp only [Real.norm_eq_abs] at hj
  have hu := (MeasurePreserving.id (standardPointLaw d)).prod (first_preserving (d := d))
  have hs : MeasurableSet (escaped a K R) := hu.measurable (Level.boundary_measurable a K R)
  have he : (jointLaw d).real (escaped a K R) = Level.escapeProbability a K R :=
    hu.measureReal_preimage (Level.boundary_measurable a K R).nullMeasurableSet
  have hl := (hi.fun_add (hj.const_mul 5)).div_const (p*R)
  have ht := (integrable_const (μ := jointLaw d) (3*(p*R)^2)).indicator hs
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hE.fun_add hl).fun_add ht) (.of_forall fun z => pointwise hp hk hR hn z (hq z))) ?_
  rw [integral_add (hE.fun_add hl) ht, integral_add hE hl, integral_div,
    integral_add hi (hj.const_mul 5), integral_const_mul, integral_indicator_const _ hs, he,
    smul_eq_mul]
  have h₆ := stat_sixth_uniform hd hr hreg first_preserving hp hk
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add h4 (mul_le_mul_of_nonneg_left h₆ (by norm_num))) (by positivity))) le_rfl

end Finite

/-! ## The interior limit -/

private lemma tail_limit {u p : ℝ} (hu : 0 < u) (hp : 0 < p) (B : ℝ) :
    Tendsto (fun R : ℝ => (B + 5*(3000000000/p^6))/(p*R) +
      Real.exp (-u*R) * (3*(p*R)^2)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 u hu).const_mul (3*p^2)
  simp only [Real.rpow_two, mul_zero] at ht
  have hs := (tendsto_const_nhds (x := B + 5*(3000000000/p^6))).div_atTop
    (tendsto_id.const_mul_atTop hp)
  have hh := hs.add ht
  rw [zero_add] at hh
  refine hh.congr' (.of_forall fun R => ?_)
  simp only [id_eq]
  ring

/-- On each compact interior interval the realized loss converges to
the square of the normalized statistic in L². A fixed R suffices until
the final limit, so the compact approximation needs no rate.
Paper: Companion Lemma 8.1. -/
theorem lossError_small {p B C u : ℝ} {r a T δ : ℕ → ℝ} {K : ∀ d, SectionCone (MatE d)}
    (hp : 0 < p) (hr : Tendsto r atTop (𝓝 0))
    (hreg : ∀ᶠ d in atTop, Regular (r d) (a d) (K d))
    (hk : ∀ᶠ d in atTop, p ≤ radius (K d))
    (h4 : ∀ᶠ d in atTop, (∫ z, leftLoss (a d) (K d) z ^ 4 ∂jointLaw d) ≤ B)
    (hq : LineApprox a K) (hu : 0 < u) (hT : Tendsto T atTop atTop)
    (hδ : Tendsto δ atTop (𝓝 0))
    (ht : ∀ᶠ d in atTop, RayTails (a d) (T d) C u (δ d) (K d)) :
    Tendsto (fun d => lossError (a d) (K d)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ h => .of_forall fun _ =>
    h.trans_le (integral_nonneg fun _ => sq_nonneg _), fun ε hε => ?_⟩
  obtain ⟨R,hR,hn,hsmall⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((tendsto_id.const_mul_atTop hp).eventually (eventually_ge_atTop 1)).and
      ((tail_limit hu hp B).eventually_lt_const hε))).exists
  obtain ⟨E,he,hE⟩ := hq R hR
  have hl := (he.add_const ((B + 5*(3000000000/p^6))/(p*R))).add
    (((hδ.pow 2).const_add (Real.exp (-u*R))).mul_const (3*(p*R)^2))
  rw [zero_add, zero_pow (by decide : 2 ≠ 0), add_zero] at hl
  filter_upwards [eventually_gt_atTop (0:ℕ), hr.eventually_le_const zero_lt_one,
    hreg, hk, h4, ht, hE, hT.eventually (eventually_ge_atTop R), hl.eventually_lt_const hsmall]
    with d hd hr' hg hk' h4' ht' hE' hRT hs
  refine ((lossError_le hd hr' hg hp hk' hR hn h4' hE'.1
    (fun z t h => (hE'.2 z t h).1)).trans ?_).trans_lt hs
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (ht'.escape R ⟨hR,hRT⟩) (by positivity))

end EllipsoidFitting.CriticalCLT.CovarianceCut
