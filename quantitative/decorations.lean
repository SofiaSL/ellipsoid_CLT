import quantitative.size_recursion
import quantitative.scalars
import random_matrix.trace_method

/-!
# Geometric Marchenko–Pastur path decorations and trace-moment margins

Concrete scalar decorated-cost estimates for §5.2 of the sharpening note. A vertex
has cost one plus a geometric path length. The generating-function bound is proved
uniformly in every finite path truncation, rather than assumed. Consequently the
polynomial tail at a linear total-cost cutoff is uniform in both tree depth and
path truncation. The identification with graph shapes is done in `graph/tree_mass.lean`
and `graph/uniform_cutoff.lean`.

The second part fixes the spectral-edge trace-moment parameters:
`trace_to_norm_relative_margin`, the margin `momentMargin = sharpenedSlack / log log d`,
its degree-compensated version `degreeAdjustedMargin`, and the integer moment order
`degreeAdjustedOrder = o(log³ d)`.
-/

open Filter Topology Asymptotics
open scoped BigOperators

namespace EllipsoidFitting.Quantitative

/-- The cost generating polynomial for a geometric path truncated after length `N`.
A path of length `l` has mass `(1-r) r^l` and decorated cost `l+1`.

Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
noncomputable def geometricCost (r : ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ l ∈ Finset.range (N + 1), Polynomial.C ((1 - r) * r ^ l) * Polynomial.X ^ (l + 1)

theorem geometricCost_nonnegative {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (N : ℕ) :
    NonnegativeCoefficients (geometricCost r N) := by
  apply NonnegativeCoefficients.sum
  intro l _
  exact NonnegativeCoefficients.mul
    (NonnegativeCoefficients.C (mul_nonneg (sub_nonneg.mpr hr1) (pow_nonneg hr _)))
    (NonnegativeCoefficients.X.pow _)

/-- The geometric cost polynomial has the usual finite geometric-series form. -/
theorem geometricCost_eval (r s : ℝ) (N : ℕ) :
    (geometricCost r N).eval s = (1 - r) * s * ∑ l ∈ Finset.range (N + 1), (r * s) ^ l := by
  simp only [geometricCost, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_pow, pow_succ]
  ring

/-- Total retained path mass: the truncations converge to the normalized
geometric distribution instead of introducing an arbitrary scalar cost law. -/
theorem geometricCost_eval_one (r : ℝ) (N : ℕ) :
    (geometricCost r N).eval 1 = 1 - r ^ (N + 1) := by
  rw [geometricCost_eval]
  simpa only [mul_one, one_mul, mul_comm] using geom_sum_mul_neg r (N + 1)

/-- A rational majorant uniform over all finite path cutoffs. -/
theorem geometricCost_eval_le {r s : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hs : 0 ≤ s) (hrs : r * s < 1) (N : ℕ) :
    (geometricCost r N).eval s ≤ (1 - r) * s / (1 - r * s) := by
  rw [geometricCost_eval]
  have hsum : (∑ l ∈ Finset.range (N + 1), (r * s) ^ l) ≤ 1 / (1 - r * s) := by
    apply (le_div_iff₀ (sub_pos.mpr hrs)).mpr
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg (mul_nonneg hr hs) _)
  have h := mul_le_mul_of_nonneg_left hsum (mul_nonneg (sub_nonneg.mpr hr1) hs)
  simpa [div_eq_mul_inv] using h

/-- Uniform linear control of the geometric cost PGF near `1`. -/
theorem geometricCost_eval_le_one_add {r r₀ s : ℝ}
    (hr : 0 ≤ r) (hrr : r ≤ r₀) (hr₀ : r₀ < 1)
    (hs : 1 ≤ s) (hsupper : s ≤ 1 + (1 - r₀) / 2) (N : ℕ) :
    (geometricCost r N).eval s ≤ 1 + (2 / (1 - r₀)) * (s - 1) := by
  have hr₀0 : 0 ≤ r₀ := hr.trans hrr
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hrs : r * s ≤ (1 + r₀) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsupper hr₀0
    have hsquare := mul_nonneg (sub_nonneg.mpr hr₀.le) (sub_nonneg.mpr hr₀.le)
    have hrrs := mul_le_mul_of_nonneg_right hrr hs0
    nlinarith
  have hrs1 : r * s < 1 := by linarith
  have hden : (1 - r₀) / 2 ≤ 1 - r * s := by linarith
  calc
    (geometricCost r N).eval s ≤ (1 - r) * s / (1 - r * s) :=
      geometricCost_eval_le hr (hrr.trans hr₀.le) hs0 hrs1 N
    _ = 1 + (s - 1) / (1 - r * s) := by
      field_simp [(sub_pos.mpr hrs1).ne']; ring
    _ ≤ 1 + (s - 1) / ((1 - r₀) / 2) := by
      gcongr
    _ = _ := by field_simp

namespace OffspringLaw

variable {d : ℕ} (p : OffspringLaw d)

/-- The concrete geometric cost satisfies the decorated-PGF input with a
fixed fraction of the offspring subcriticality margin. -/
theorem geometricCost_barrier {r r₀ ρ t : ℝ}
    (hr : 0 ≤ r) (hrr : r ≤ r₀) (hr₀ : r₀ < 1)
    (hmean : p.mean ≤ ρ) (hρ : ρ < 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) (N : ℕ) :
    (geometricCost r N).eval (1 + (1 - r₀) * (1 - ρ) * t / 8) ≤
      1 + (1 - ρ) * t / 4 := by
  have hρ0 : 0 ≤ ρ := p.mean_nonneg.trans hmean
  have hr₀0 : 0 ≤ r₀ := hr.trans hrr
  have hδ : 0 < 1 - r₀ := sub_pos.mpr hr₀
  have hδρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.le
  have hprod : (1 - ρ) * t ≤ 1 := by nlinarith
  have hsmall : 1 + (1 - r₀) * (1 - ρ) * t / 8 ≤ 1 + (1 - r₀) / 2 := by
    have := mul_le_mul_of_nonneg_left hprod hδ.le
    nlinarith
  have h := geometricCost_eval_le_one_add hr hrr hr₀
    (le_add_of_nonneg_right (by positivity)) hsmall N
  convert h using 1
  field_simp
  ring

/-- An explicit tail for geometric MP path decorations, uniform in both tree
depth and the finite path cutoff. No cost-generating-function bound is assumed. -/
theorem geometricDecorated_tail_of_moments {r r₀ ρ t : ℝ}
    (hr : 0 ≤ r) (hrr : r ≤ r₀) (hr₀ : r₀ < 1)
    (hmean : p.mean ≤ ρ) (hρ : ρ < 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hsecond : p.secondMoment * t * (1 + t) ^ d ≤ (1 - ρ) / 2) (N n B : ℕ) :
    (∑ k ∈ (p.decoratedProgenyPolynomial (geometricCost r N) n).support.filter (fun k => B ≤ k),
      (p.decoratedProgenyPolynomial (geometricCost r N) n).coeff k) ≤
        (1 + t) / (1 + (1 - r₀) * (1 - ρ) * t / 8) ^ B := by
  apply p.decoratedProgeny_tail_of_moments (geometricCost r N)
    (geometricCost_nonnegative hr (hrr.trans hr₀.le) N) hmean hρ ht ht1 hsecond
    (le_add_of_nonneg_right (by positivity))
  exact p.geometricCost_barrier hr hrr hr₀ hmean hρ ht ht1 N

/-- A polynomial decorated-cost tail with an explicit cutoff inequality.

Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
theorem geometricDecorated_polynomial_tail {r r₀ ρ t K M : ℝ}
    (hr : 0 ≤ r) (hrr : r ≤ r₀) (hr₀ : r₀ < 1)
    (hmean : p.mean ≤ ρ) (hρ : ρ < 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hsecond : p.secondMoment * t * (1 + t) ^ d ≤ (1 - ρ) / 2)
    (hK : 2 ≤ K) (N n B : ℕ)
    (hcut : 16 * (M + 1) * Real.log K ≤ (B : ℝ) * (1 - r₀) * (1 - ρ) * t) :
    (∑ k ∈ (p.decoratedProgenyPolynomial (geometricCost r N) n).support.filter (fun k => B ≤ k),
      (p.decoratedProgenyPolynomial (geometricCost r N) n).coeff k) ≤ K ^ (-M) := by
  have hρ0 : 0 ≤ ρ := p.mean_nonneg.trans hmean
  have hr₀0 : 0 ≤ r₀ := hr.trans hrr
  have ha : 0 ≤ (1 - r₀) * (1 - ρ) := by positivity
  have ha1 : (1 - r₀) * (1 - ρ) ≤ 1 := by nlinarith
  have hu0 : 0 ≤ (1 - r₀) * (1 - ρ) * t / 8 := by positivity
  have hu1 : (1 - r₀) * (1 - ρ) * t / 8 ≤ 1 := by nlinarith
  have hs : 0 < 1 + (1 - r₀) * (1 - ρ) * t / 8 := by linarith
  have hR : 0 < 1 + t := by linarith
  have hK0 : 0 < K := by linarith
  have hl := half_le_log_one_add hu0 hu1
  have hlB := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg B)
  have hlogK := Real.log_le_log hR (show 1 + t ≤ K by linarith)
  apply (p.geometricDecorated_tail_of_moments hr hrr hr₀ hmean hρ ht ht1 hsecond N n B).trans
  apply (Real.log_le_log_iff (div_pos hR (pow_pos hs _)) (Real.rpow_pos_of_pos hK0 _)).mp
  rw [Real.log_div hR.ne' (pow_ne_zero _ hs.ne'), Real.log_pow, Real.log_rpow hK0]
  nlinarith

/-- **Geometric decorated-size cutoff (Corollary 5.3, coefficient form).**
For bounded-support offspring with uniformly subcritical mean and bounded second
moment, geometric path decorations preserve the linear total-size cutoff. This
bound is uniform in the finite depth, path cutoff, and geometric ratio `r ≤ r₀ < 1`.

Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
theorem eventually_geometricDecorated_linear_cutoff {r₀ ρ c V M : ℝ}
    (hr₀ : r₀ < 1) (hρ : ρ < 1) (hc : 1 ≤ c) (hV : 0 ≤ V) :
    ∀ᶠ K : ℝ in atTop,
      ∀ (d : ℕ) (p : OffspringLaw d), (d : ℝ) ≤ c * K →
        p.mean ≤ ρ → p.secondMoment ≤ V → ∀ r : ℝ, 0 ≤ r → r ≤ r₀ →
          ∀ N n B : ℕ, 32 * c * (M + 1) * K ≤ (B : ℝ) * (1 - r₀) * (1 - ρ) →
            (∑ k ∈ (p.decoratedProgenyPolynomial (geometricCost r N) n).support.filter
              (fun k => B ≤ k),
              (p.decoratedProgenyPolynomial (geometricCost r N) n).coeff k) ≤ K ^ (-M) := by
  filter_upwards [eventually_logarithmic_moment_condition hρ hc hV] with K hK
  intro d p hd hmean hmoment r hr hrr N n B hcut
  have hc0 : 0 < c := by linarith
  have hK0 : 0 < K := by linarith [hK.1]
  have ht : 0 ≤ Real.log K / (2 * c * K) :=
    div_nonneg (Real.log_nonneg (by linarith [hK.1])) (by positivity)
  apply p.geometricDecorated_polynomial_tail hr hrr hr₀ hmean hρ ht hK.2.1
    (hK.2.2 d p hd hmoment) hK.1 N n B
  have h := mul_le_mul_of_nonneg_right hcut ht
  have heq : 32 * c * (M + 1) * K * (Real.log K / (2 * c * K)) =
      16 * (M + 1) * Real.log K := by field_simp; ring
  rwa [heq] at h

end OffspringLaw

/-- The trace-moment estimate tuned to an arbitrary relative margin `δ`.
A moment order satisfying `q δ ≥ (a+1) log n` gives failure at most `n^(-a)`.
The graph-specific moment bound remains the explicitly stated hypothesis.

Paper: Quantitative-sharpening note §7.3: trace order and norm transfer. -/
theorem trace_to_norm_relative_margin {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (Y : Ω → Mat n) (hY : ∀ ω, (Y ω).IsSymm) {q : ℕ} {B δ a : ℝ}
    (hn : 0 < n) (hq : 0 < q) (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (horder : (a + 1) * Real.log n ≤ (q : ℝ) * δ)
    (hint : MeasureTheory.Integrable (fun ω => (Y ω ^ (2 * q)).trace) μ)
    (hmom : ∫ ω, (Y ω ^ (2 * q)).trace ∂μ ≤ n * B ^ (2 * q)) :
    μ {ω | ¬ QFBound (Y ω) ((1 + δ) * B)} ≤ ENNReal.ofReal ((n : ℝ) ^ (-a)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog := OffspringLaw.half_le_log_one_add hδ.le hδ1
  have hqlog := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (2 : ℝ) * q)
  have h := trace_to_norm μ Y hY hq hB (Real.log (1 + δ)) hint hmom
  rw [Real.exp_log (by positivity : 0 < 1 + δ)] at h
  apply h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.rpow_def_of_pos hn0]
  calc
    (n : ℝ) * Real.exp (-(2 * q * Real.log (1 + δ))) =
        Real.exp (Real.log n - 2 * q * Real.log (1 + δ)) := by
      rw [Real.exp_sub, Real.exp_log hn0, Real.exp_neg, div_eq_mul_inv]
    _ ≤ Real.exp (Real.log n * -a) := by
      apply Real.exp_le_exp.mpr
      nlinarith

/-- A relative trace-moment margin smaller than the target slack by a diverging
log-log factor.

Paper: Quantitative-sharpening note §7.3: trace order and norm transfer. -/
noncomputable def momentMargin (η : ℝ) (d : ℕ) : ℝ :=
  sharpenedSlack η d / Real.log (Real.log (d : ℝ))

/-- The new spectral multiplier is `1 + o(ε)`, as required in §7.3. -/
theorem momentMargin_isLittleO_slack (η : ℝ) :
    momentMargin η =o[atTop] sharpenedSlack η := by
  apply Asymptotics.isLittleO_of_tendsto'
  · filter_upwards [eventually_sharpenedSlack_pos η] with d hd hz
    exact (hd.ne' hz).elim
  · have h : Tendsto (fun d : ℕ => 1 / Real.log (Real.log (d : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_loglog_dimension
    apply h.congr'
    filter_upwards [eventually_sharpenedSlack_pos η] with d hd
    unfold momentMargin
    field_simp

theorem tendsto_momentMargin (η : ℝ) : Tendsto (momentMargin η) atTop (𝓝 0) :=
  (tendsto_sharpenedSlack η).div_atTop tendsto_loglog_dimension

theorem eventually_momentMargin_pos (η : ℝ) : ∀ᶠ d in atTop, 0 < momentMargin η d := by
  filter_upwards [eventually_sharpenedSlack_pos η,
    tendsto_loglog_dimension.eventually_gt_atTop 0] with d hε hll
  exact div_pos hε hll

/-- A spectral margin compensating for the coarse `(n+1)²` factor in the
Chebyshev derivative bound used for enlarged-support positivity.

Paper: Quantitative-sharpening note §7.3: trace order and norm transfer. -/
noncomputable def degreeAdjustedMargin (η : ℝ) (d : ℕ) : ℝ :=
  momentMargin η d / (activationDegree η d + 1 : ℝ) ^ 2

/-- The degree compensation exactly cancels its intended derivative factor. -/
theorem degreeAdjustedMargin_compensated (η : ℝ) (d : ℕ) :
    degreeAdjustedMargin η d * (activationDegree η d + 1 : ℝ) ^ 2 = momentMargin η d := by
  unfold degreeAdjustedMargin
  field_simp

/-- Paper: Quantitative-sharpening note §7.3: trace order and norm transfer. -/
noncomputable def degreeAdjustedOrder (a η : ℝ) (d : ℕ) : ℕ :=
  ⌈(a + 1) * Real.log (d : ℝ) / degreeAdjustedMargin η d⌉₊

theorem degreeAdjustedMargin_isLittleO_slack (η : ℝ) :
    degreeAdjustedMargin η =o[atTop] sharpenedSlack η := by
  have hbound : degreeAdjustedMargin η =O[atTop] momentMargin η := by
    apply Asymptotics.IsBigO.of_norm_eventuallyLE
    filter_upwards [eventually_momentMargin_pos η] with d hm
    have hden : (1 : ℝ) ≤ (activationDegree η d + 1 : ℝ) ^ 2 := by
      have hn : (0 : ℝ) ≤ activationDegree η d := Nat.cast_nonneg _
      nlinarith
    have hnonneg : 0 ≤ degreeAdjustedMargin η d := div_nonneg hm.le (by positivity)
    rw [Real.norm_of_nonneg hnonneg]
    exact div_le_self hm.le hden
  exact hbound.trans_isLittleO (momentMargin_isLittleO_slack η)

theorem tendsto_degreeAdjustedMargin (η : ℝ) :
    Tendsto (degreeAdjustedMargin η) atTop (𝓝 0) :=
  (degreeAdjustedMargin_isLittleO_slack η).trans_tendsto (tendsto_sharpenedSlack η)

/-- The degree-adjusted margin and its integer moment order also meet the
polynomial-failure trace estimate. -/
theorem eventually_degreeAdjustedOrder_spec (η a : ℝ) (ha : 0 < a) :
    ∀ᶠ d in atTop, 0 < d ∧ 0 < degreeAdjustedOrder a η d ∧
      0 < degreeAdjustedMargin η d ∧ degreeAdjustedMargin η d ≤ 1 ∧
      (a + 1) * Real.log (d : ℝ) ≤ (degreeAdjustedOrder a η d : ℝ) * degreeAdjustedMargin η d := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_momentMargin_pos η,
    tendsto_log_dimension.eventually_gt_atTop 0,
    (tendsto_degreeAdjustedMargin η).eventually_le_const (by norm_num : (0 : ℝ) < 1)]
    with d hd hm hlog hsmall
  have hmargin : 0 < degreeAdjustedMargin η d := div_pos hm (by positivity)
  have hraw : 0 < (a + 1) * Real.log (d : ℝ) / degreeAdjustedMargin η d := by positivity
  have hceil : (a + 1) * Real.log (d : ℝ) / degreeAdjustedMargin η d ≤
      (degreeAdjustedOrder a η d : ℝ) := Nat.le_ceil _
  have hq0 : (0 : ℝ) < degreeAdjustedOrder a η d := hraw.trans_le hceil
  exact ⟨hd, by exact_mod_cast hq0, hmargin, hsmall, (div_le_iff₀ hmargin).mp hceil⟩

private theorem eventually_rawDegreeScale_div_log_cube (η a : ℝ) :
    ∀ᶠ d : ℕ in atTop,
      ((a + 1) * Real.log (d : ℝ) / momentMargin η d) * degreeScale η d ^ 2 /
          Real.log (d : ℝ) ^ 3 =
        (a + 1) * (Real.log (Real.log (d : ℝ)) ^ (1 - 5 * η / 3) /
          Real.log (d : ℝ) ^ (3 / 4 : ℝ)) := by
  filter_upwards [tendsto_log_dimension.eventually_gt_atTop 0,
    tendsto_loglog_dimension.eventually_gt_atTop 0] with d hx hy
  simp only [momentMargin, sharpenedSlack, degreeScale, div_pow]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
  norm_num
  rw [Real.rpow_sub hy, Real.rpow_one]
  have hypow : Real.log (Real.log (d : ℝ)) ^ (5 * η / 3) =
      Real.log (Real.log (d : ℝ)) ^ η * Real.log (Real.log (d : ℝ)) ^ (η / 3 * 2) := by
    rw [← Real.rpow_add hy]
    congr 1
    ring
  rw [hypow]
  have hxpow : Real.log (d : ℝ) ^ (3 / 4 : ℝ) * Real.log (d : ℝ) ^ (1 / 2 : ℝ) *
      Real.log (d : ℝ) ^ (3 / 4 : ℝ) = Real.log (d : ℝ) ^ 2 := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    norm_num
  field_simp
  linear_combination (a + 1) * hxpow

/-- The degree-adjusted moment order is polylogarithmic: it is `o(log³ d)`. -/
theorem degreeAdjustedOrder_isLittleO_log_cube (η a : ℝ) (ha : 0 < a) :
    (fun d => (degreeAdjustedOrder a η d : ℝ)) =o[atTop]
      (fun d => Real.log (d : ℝ) ^ 3) := by
  have hscaled : Tendsto (fun d : ℕ =>
      ((a + 1) * Real.log (d : ℝ) / momentMargin η d) * degreeScale η d ^ 2 /
        Real.log (d : ℝ) ^ 3) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_rpow_atTop (1 - 5 * η / 3)
      (by norm_num : (0 : ℝ) < 3 / 4)).tendsto_div_nhds_zero.comp
        tendsto_log_dimension).const_mul (a + 1)
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_rawDegreeScale_div_log_cube η a] with d hd using hd.symm
  have hratio : Tendsto (fun d => (activationDegree η d + 1 : ℝ) / degreeScale η d)
      atTop (𝓝 1) := by
    have h := (tendsto_activationDegree_div_degreeScale η).add
      (tendsto_const_nhds.div_atTop (tendsto_degreeScale η) :
        Tendsto (fun d => 1 / degreeScale η d) atTop (𝓝 0))
    simpa only [add_zero, ← add_div] using h
  have hraw : Tendsto (fun d : ℕ =>
      ((a + 1) * Real.log (d : ℝ) / degreeAdjustedMargin η d) / Real.log (d : ℝ) ^ 3)
      atTop (𝓝 0) := by
    have h := (hratio.pow 2).mul hscaled
    simp only [one_pow, mul_zero] at h
    apply h.congr'
    filter_upwards [(tendsto_degreeScale η).eventually_gt_atTop 0] with d hd
    unfold degreeAdjustedMargin
    rw [div_pow]
    field_simp
  have hone : Tendsto (fun d : ℕ => 1 / Real.log (d : ℝ) ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp
      tendsto_log_dimension)
  apply Asymptotics.isLittleO_of_tendsto'
  · filter_upwards [tendsto_log_dimension.eventually_gt_atTop 0] with d hd hz
    exact ((pow_pos hd 3).ne' hz).elim
  · have hsum := hraw.add hone
    simp only [add_zero] at hsum
    refine squeeze_zero' ?_ ?_ hsum
    · filter_upwards [tendsto_log_dimension.eventually_ge_atTop 0] with d hd
      exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg hd _)
    · filter_upwards [eventually_degreeAdjustedOrder_spec η a ha,
        tendsto_log_dimension.eventually_gt_atTop 0] with d hs hd
      have hr : 0 ≤ (a + 1) * Real.log (d : ℝ) / degreeAdjustedMargin η d := by
        exact div_nonneg (mul_nonneg (by linarith) hd.le) hs.2.2.1.le
      calc
        (degreeAdjustedOrder a η d : ℝ) / Real.log (d : ℝ) ^ 3 ≤
            (((a + 1) * Real.log (d : ℝ) / degreeAdjustedMargin η d) + 1) / Real.log (d : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hr).le (pow_nonneg hd.le _)
        _ = _ := add_div _ _ _

end EllipsoidFitting.Quantitative
