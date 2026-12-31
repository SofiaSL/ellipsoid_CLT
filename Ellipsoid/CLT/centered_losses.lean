import Mathlib

/-! # Gaussian limits for stopped centered losses

A bounded predictable variance compensator makes the characteristic function
almost constant along each row. We bound the telescoping error by absolute
third moments of the increments and second moments of their predictable variances.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset Complex
open scoped Topology NNReal
namespace EllipsoidFitting.CriticalCLT.CenteredLoss

/-! ## Taylor remainders -/

private lemma cubic (z : ℂ) (h : ‖exp z‖ ≤ 1) :
    ‖exp z - (1 + z + z^2 / 2)‖ ≤ 4 * ‖z‖^3 := by
  by_cases hz : ‖z‖ ≤ 1
  · have he := Complex.exp_bound (n := 3) hz (by decide)
    norm_num [sum_range_succ, Nat.factorial] at he
    exact he.trans (by nlinarith [show 0 ≤ ‖z‖^3 by positivity])
  have h1 : 1 ≤ ‖z‖ := le_of_not_ge hz
  refine (norm_sub_le _ _).trans ?_
  have h2 : ‖z‖ ≤ ‖z‖^2 := by nlinarith
  have h3 : ‖z‖^2 ≤ ‖z‖^3 := by nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖z‖)]
  have ha := norm_add_le (1 + z) (z^2 / 2)
  have hb := norm_add_le (1 : ℂ) z
  rw [norm_div, norm_pow, norm_ofNat] at ha
  rw [norm_one] at hb
  linarith

private lemma quadratic (z : ℂ) (h : ‖exp z‖ ≤ 1) :
    ‖exp z - (1 + z)‖ ≤ 3 * ‖z‖^2 := by
  by_cases hz : ‖z‖ ≤ 1
  · rw [← sub_sub]
    exact (Complex.norm_exp_sub_one_sub_id_le hz).trans (by nlinarith [sq_nonneg ‖z‖])
  refine (norm_sub_le _ _).trans ?_
  have hb := norm_add_le (1 : ℂ) z
  rw [norm_one] at hb
  nlinarith

/-! ## One finite row -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def total (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) := ∑ j ∈ range i, X j ω

/-- One row of normalized increments and their predictable variances. The last field
tests the two conditional moment identities against the history needed in the proof.
The increments and variances may both be set to zero after stopping. -/
structure Row (μ : Measure Ω) (n : ℕ) (B : ℝ) where
  X : ℕ → Ω → ℝ
  v : ℕ → Ω → ℝ
  measX : ∀ i, Measurable (X i)
  measV : ∀ i, Measurable (v i)
  nonneg : ∀ i, ∀ ω, 0 ≤ v i ω
  bound : ∀ i ≤ n, ∀ ω, total v i ω ≤ B
  third : ∀ i < n, Integrable (fun ω => |X i ω|^3) μ
  square : ∀ i < n, Integrable (fun ω => v i ω ^ 2) μ
  centered : ∀ i < n, ∀ (f : ℝ → ℝ → ℂ), Continuous (Function.uncurry f) →
    (∀ ω, ‖f (total X i ω) (total v (i+1) ω)‖ ≤ 1) →
    ∀ a b : ℂ,
    let Z := fun ω =>
      f (total X i ω) (total v (i+1) ω) * (a * X i ω + b * (↑(v i ω) - (X i ω : ℂ)^2))
    Integrable Z μ ∧ (∫ ω, Z ω ∂μ) = 0

variable {n : ℕ} {B : ℝ} [IsProbabilityMeasure μ] (R : Row μ n B)

/-- A characteristic function compensated by the variance up to the current time,
normalized to have modulus at most one when the variance stays below `B`. -/
def weight (B t s v : ℝ) : ℂ :=
  exp (↑(t*s) * I + Complex.ofReal (t^2/2 * (v-B)))

private lemma weight_bound {v : ℝ} (hv : v ≤ B) (t s : ℝ) : ‖weight B t s v‖ ≤ 1 := by
  rw [weight, norm_exp, Real.exp_le_one_iff]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_mul, mul_zero,
    sub_zero, zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hv)

private def Row.M (t : ℝ) (i : ℕ) (ω : Ω) :=
  weight B t (total R.X i ω) (total R.v i ω)

private lemma Row.int_M (t : ℝ) (i : ℕ) (hi : i ≤ n) : Integrable (R.M t i) μ := by
  have hx := R.measX
  have hv := R.measV
  refine Integrable.of_bound ?_ 1 (.of_forall fun ω => weight_bound (R.bound _ hi ω) t _)
  unfold M weight total
  fun_prop

private lemma taylor (t x v : ℝ) (hv : 0 ≤ v) :
    ‖exp (↑(t*x) * I) - exp (-Complex.ofReal (t^2/2 * v)) -
      (↑t * I * x + Complex.ofReal (t^2/2) * (↑v - (x : ℂ)^2))‖ ≤
      4 * |t|^3 * |x|^3 + (3 * (t^2/2)^2) * v^2 := by
  let z : ℂ := ↑(t*x) * I
  let y : ℂ := -Complex.ofReal (t^2/2 * v)
  have he : exp z - exp y - (↑t * I * x + Complex.ofReal (t^2/2) * (↑v - (x : ℂ)^2)) =
      (exp z - (1+z+z^2/2)) - (exp y - (1+y)) := by
    unfold y z
    push_cast
    rw [mul_pow, I_sq]
    ring
  rw [he]
  have hz := cubic z (by rw [show ‖exp z‖ = 1 from norm_exp_ofReal_mul_I _])
  have hy := quadratic y (by
    rw [norm_exp, Real.exp_le_one_iff, show y.re = -(t^2/2*v) by simp only [y, neg_re, ofReal_re]]
    exact neg_nonpos.mpr (by positivity))
  refine (norm_sub_le _ _).trans ((add_le_add hz hy).trans_eq ?_)
  simp only [z, y, norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one, norm_neg,
    mul_pow, sq_abs]
  ring

omit [IsProbabilityMeasure μ] in
private lemma integral_step {A B Z : Ω → ℂ} {f g : Ω → ℝ} {a b : ℝ}
    (hA : Integrable A μ) (hB : Integrable B μ) (hZ : Integrable Z μ ∧ (∫ ω, Z ω ∂μ) = 0)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ ω, ‖A ω - B ω - Z ω‖ ≤ a * f ω + b * g ω) :
    ‖(∫ ω, A ω ∂μ) - ∫ ω, B ω ∂μ‖ ≤ a * (∫ ω, f ω ∂μ) + b * (∫ ω, g ω ∂μ) := by
  have hAB : Integrable (fun ω => A ω - B ω) μ := hA.sub hB
  rw [← integral_sub hA hB, ← sub_zero (∫ ω, _ ∂μ), ← hZ.2, ← integral_sub hAB hZ.1,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (hf.const_mul _) (hg.const_mul _)]
  exact norm_integral_le_of_norm_le ((hf.const_mul _).add (hg.const_mul _)) (.of_forall h)

private lemma Row.step (t : ℝ) (i : ℕ) (hi : i < n) :
    ‖(∫ ω, R.M t (i+1) ω ∂μ) - ∫ ω, R.M t i ω ∂μ‖ ≤
      4 * |t|^3 * (∫ ω, |R.X i ω|^3 ∂μ) + 3 * (t^2/2)^2 * (∫ ω, R.v i ω ^ 2 ∂μ) := by
  have h := R.centered i hi (weight B t) (by unfold Function.uncurry weight; fun_prop)
    (fun ω => weight_bound (R.bound _ hi ω) t _) (↑t * I) (Complex.ofReal (t^2/2))
  refine integral_step (R.int_M t (i+1) hi) (R.int_M t i hi.le) h
    (R.third i hi) (R.square i hi) (fun ω => ?_)
  let W := weight B t (total R.X i ω) (total R.v (i+1) ω)
  have hm : R.M t (i+1) ω = W * exp (↑(t * R.X i ω) * I) := by
    unfold M W weight
    rw [← exp_add]
    congr 1
    simp only [total, sum_range_succ]
    push_cast
    ring
  have hm' : R.M t i ω = W * exp (-Complex.ofReal (t^2/2 * R.v i ω)) := by
    unfold M W weight
    rw [← exp_add]
    congr 1
    simp only [total, sum_range_succ]
    push_cast
    ring
  rw [hm, hm', ← mul_sub]
  change ‖W * _ - W * _‖ ≤ _
  rw [← mul_sub, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (weight_bound (R.bound _ hi ω) t _)).trans ?_
  exact taylor t (R.X i ω) (R.v i ω) (R.nonneg i ω)

def Row.thirdSum := ∑ i ∈ range n, ∫ ω, |R.X i ω|^3 ∂μ

def Row.squareSum := ∑ i ∈ range n, ∫ ω, R.v i ω ^ 2 ∂μ

/-- The error in the compensated characteristic function is controlled by two moment sums.
Paper: Companion Lemma 8.4. -/
theorem Row.compensated (t : ℝ) :
    ‖(∫ ω, weight B t (total R.X n ω) (total R.v n ω) ∂μ) - weight B t 0 0‖ ≤
      4 * |t|^3 * R.thirdSum + 3 * (t^2/2)^2 * R.squareSum := by
  let F := fun i => ∫ ω, R.M t i ω ∂μ
  have h0 : F 0 = weight B t 0 0 := by simp [F, M, total]
  change ‖F n - _‖ ≤ _
  rw [← h0, ← sum_range_sub F, thirdSum, squareSum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => R.step t i (mem_range.mp hi))

/-! ## Removing the compensator -/

omit [IsProbabilityMeasure μ] in
lemma Row.meas_total : Measurable (total R.X n) := by
  have hm := R.measX
  unfold total
  fun_prop

private lemma weight_eq (B t s v : ℝ) :
    weight B t s v = weight B t 0 v * exp (↑t * ↑s * I) := by
  unfold weight
  rw [← exp_add]
  congr 1
  push_cast
  ring

private lemma Row.compare (t q ε δ : ℝ) (hε : 0 < ε)
    (hδ : ∀ v, dist v q < δ → dist (weight B t 0 v) (weight B t 0 q) < ε) :
    ‖(∫ ω, R.M t n ω ∂μ) - weight B t 0 q * charFun (μ.map (total R.X n)) t‖ ≤
      ε + μ.real {ω | δ ≤ dist (total R.v n ω) q} * (1 + ‖weight B t 0 q‖) := by
  let c := weight B t 0 q
  let A := {ω | δ ≤ dist (total R.v n ω) q}
  have hA : MeasurableSet A := by
    have hv := R.measV
    exact measurableSet_le measurable_const (by unfold total; fun_prop)
  let F (ω : Ω) := exp (↑t * ↑(total R.X n ω) * I)
  have hf (ω) : ‖F ω‖ = 1 := by
    unfold F
    rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  have hi : Integrable F μ := by
    have hx := R.meas_total
    exact Integrable.of_bound (by unfold F; fun_prop) 1 (.of_forall fun ω => (hf ω).le)
  have hc : charFun (μ.map (total R.X n)) t = ∫ ω, F ω ∂μ := by
    rw [charFun_apply_real, integral_map R.meas_total.aemeasurable (by fun_prop)]
  have hg := (integrable_const (μ := μ) ε).add
    ((integrable_const (1 + ‖c‖)).indicator hA)
  rw [hc, ← integral_const_mul, ← integral_sub (R.int_M t n le_rfl) (hi.const_mul _)]
  refine (norm_integral_le_of_norm_le hg (.of_forall fun ω => ?_)).trans_eq ?_
  · change ‖R.M t n ω - c * F ω‖ ≤ ε + A.indicator (fun _ => 1 + ‖c‖) ω
    by_cases ha : ω ∈ A
    · rw [Set.indicator_of_mem ha]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, hf, mul_one]
      exact (add_le_add_left (weight_bound (R.bound n le_rfl ω) t _) _).trans
        (le_add_of_nonneg_left hε.le)
    rw [Set.indicator_of_notMem ha, add_zero, M, weight_eq]
    change ‖weight B t 0 (total R.v n ω) * F ω - c * F ω‖ ≤ ε
    rw [← sub_mul, norm_mul, hf, mul_one, ← dist_eq_norm]
    exact (hδ _ (lt_of_not_ge ha)).le
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hA),
      integral_indicator_const _ hA, integral_const, probReal_univ, one_smul, smul_eq_mul]

section Limit

variable {Ωd : ℕ → Type*} [∀ d, MeasurableSpace (Ωd d)]
  {P : ∀ d, Measure (Ωd d)} [∀ d, IsProbabilityMeasure (P d)] {m : ℕ → ℕ}
  (D : ∀ d, Row (P d) (m d) B) {q : ℝ≥0}

private lemma compensated_limit
    (h₃ : Tendsto (fun d => (D d).thirdSum) atTop (𝓝 0))
    (h₂ : Tendsto (fun d => (D d).squareSum) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun d => ∫ ω, (D d).M t (m d) ω ∂P d) atTop (𝓝 (weight B t 0 0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (h₃.const_mul (4 * |t|^3)).add (h₂.const_mul (3 * (t^2/2)^2))
  simp only [mul_zero, add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) (fun d => (D d).compensated t)

private lemma comparison_limit
    (hv : ∀ δ > 0, Tendsto (fun d => (P d).real
      {ω | δ ≤ dist (total (D d).v (m d) ω) (q : ℝ)}) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun d => (∫ ω, (D d).M t (m d) ω ∂P d) -
      weight B t 0 q * charFun ((P d).map (total (D d).X (m d))) t) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc : ContinuousAt (weight B t 0) (q : ℝ) := by unfold weight; fun_prop
  obtain ⟨δ, hδ, he⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
  have h := (hv δ hδ).mul_const (1 + ‖weight B t 0 q‖)
  rw [zero_mul] at h
  filter_upwards [h.eventually_lt_const (half_pos hε)] with d hd
  rw [dist_zero_right]
  refine ((D d).compare t q (ε/2) δ (half_pos hε) (fun _ hdist => he hdist)).trans_lt ?_
  exact (add_lt_add_right hd _).trans_eq (add_halves ε)

/-- Scalar martingale CLT for a fixed linear combination of the stopped centered losses.
The total predictable variance converges in probability to `q`. Both sums of Taylor errors
vanish in expectation. Different rows may live on different probability spaces.
Paper: Companion Lemma 8.4. -/
theorem gaussian_limit
    (hv : ∀ δ > 0, Tendsto (fun d => (P d).real
      {ω | δ ≤ dist (total (D d).v (m d) ω) (q : ℝ)}) atTop (𝓝 0))
    (h₃ : Tendsto (fun d => (D d).thirdSum) atTop (𝓝 0))
    (h₂ : Tendsto (fun d => (D d).squareSum) atTop (𝓝 0)) :
    TendstoInDistribution (fun d => total (D d).X (m d)) atTop id P (gaussianReal 0 q) := by
  refine .of_tendsto_charFun (fun d => (D d).meas_total.aemeasurable)
    measurable_id.aemeasurable fun t => ?_
  have h := ((compensated_limit D h₃ h₂ t).sub (comparison_limit D hv t)).div_const
    (weight B t 0 q)
  have hn : weight B t 0 q ≠ 0 := exp_ne_zero _
  have hg : weight B t 0 0 / weight B t 0 q = charFun (gaussianReal 0 q) t := by
    rw [charFun_gaussianReal, weight, weight, ← exp_sub]
    congr 1
    push_cast
    ring
  rw [Measure.map_id, ← hg]
  simpa only [sub_zero, sub_sub_cancel, mul_div_cancel_left₀ _ hn] using h

open scoped RealInnerProductSpace

/-- Cramér–Wold for the stopped sums on varying probability spaces. In each
direction t, the projected sum comes from a row of centered losses, and its
predictable variance tends to the variance of that projection of the target.
The target can have singular covariance, including identical coordinates.
Paper: Companion Lemma 8.4. -/
theorem joint_gaussian_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {Z : ∀ d, Ωd d → E} (hZ : ∀ d, AEMeasurable (Z d) (P d))
    {ν : Measure E} [IsProbabilityMeasure ν] (variance : E → ℝ≥0)
    (hν : ∀ t, ν.map (fun z => ⟪z, t⟫) = gaussianReal 0 (variance t))
    {bound : E → ℝ} (rows : ∀ t d, Row (P d) (m d) (bound t))
    (hs : ∀ t d, (fun ω => ⟪Z d ω, t⟫) =ᵐ[P d] total (rows t d).X (m d))
    (hv : ∀ t, ∀ δ > 0, Tendsto (fun d => (P d).real
      {ω | δ ≤ dist (total (rows t d).v (m d) ω) (variance t : ℝ)}) atTop (𝓝 0))
    (h₃ : ∀ t, Tendsto (fun d => (rows t d).thirdSum) atTop (𝓝 0))
    (h₂ : ∀ t, Tendsto (fun d => (rows t d).squareSum) atTop (𝓝 0)) :
    TendstoInDistribution Z atTop id P ν := by
  refine .of_tendsto_charFun hZ measurable_id.aemeasurable fun t => ?_
  have ht := (gaussian_limit (rows t) (hv t) (h₃ t) (h₂ t)).tendsto_charFun 1
  rw [Measure.map_id] at ht
  rw [charFun_map_eq_charFun_map_inner_one (measurable_id.aemeasurable (μ := ν))]
  simp only [id_eq, hν]
  exact ht.congr fun d => by
    rw [charFun_map_eq_charFun_map_inner_one (hZ d), Measure.map_congr (hs t d)]

end Limit

end EllipsoidFitting.CriticalCLT.CenteredLoss
