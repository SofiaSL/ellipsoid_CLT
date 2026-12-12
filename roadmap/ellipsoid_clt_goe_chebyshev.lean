import quantitative.contraction
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The positive part in the semicircle Chebyshev basis

The finite projections of the positive part converge in semicircle mean square.
An exact telescoping identity evaluates the variance integral of the resulting
correlation kernel.
-/

noncomputable section
open Filter MeasureTheory Polynomial Real
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.GOE
open Quantitative

/-- Coefficients of the positive part in the second-kind basis on [-2,2]. -/
def posCoeff (j : ℕ) := chebCoeff outerF j / 2

/-- The truncation using the first n modes. -/
def posPoly (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range n, posCoeff j • scaledChebyshevSequence j

/-- Correlation kernel for the limiting positive-part statistic. -/
def posKernel (r : ℝ) := ∑' j, posCoeff j ^ 2 * r ^ j

theorem posCoeff_eq (j : ℕ) : posCoeff j = chebCoeff (fun x => max x 0) j := by
  have h (x : ℝ) : outerF x = 2 * max x 0 := by
    unfold outerF
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), mul_zero]
  simp only [posCoeff, chebCoeff, h, mul_assoc, integral_const_mul]
  ring

theorem posPoly_eval (n : ℕ) (x : ℝ) :
    (posPoly n).eval x = chebProjection (Finset.range n) (fun y => max y 0) x := by
  simp only [posPoly, eval_finsetSum, eval_smul, smul_eq_mul,
    scaledChebyshevSequence_eval, posCoeff_eq, chebProjection]

theorem chebCoeff_posPoly (n j : ℕ) :
    chebCoeff (fun x => (posPoly n).eval x) j = if j < n then posCoeff j else 0 := by
  simp only [posPoly_eval, chebCoeff_chebProjection, Finset.mem_range, posCoeff_eq]

theorem posCoeff_zero : posCoeff 0 = 4 / (3 * π) := by
  rw [posCoeff, chebCoeff_outerF_zero]
  ring

theorem posCoeff_one : posCoeff 1 = 1 / 2 := by
  rw [posCoeff, chebCoeff_one_eq]
  have h (x : ℝ) : outerF x * x * semicircleDensity x =
      (1/2) * (outerF x ^ 2 * semicircleDensity x) := by
    unfold outerF
    rcases le_total (2*x) 0 with hx|hx
    · rw [max_eq_right hx]; ring
    · rw [max_eq_left hx]; ring
  simp_rw [h, integral_const_mul, integral_outerF_sq]
  norm_num

theorem posCoeff_even (k : ℕ) : posCoeff (2*k+2) =
    (-1:ℝ)^k * 4 / (π * (2*k+1) * (2*k+5)) := by
  rw [posCoeff, chebCoeff_outerF_even]
  ring

theorem posCoeff_odd (k : ℕ) : posCoeff (2*k+3) = 0 := by
  rw [posCoeff, chebCoeff_outerF_odd, zero_div]

theorem summable_posCoeff_sq : Summable (fun j => posCoeff j ^ 2) := by
  refine summable_of_sum_le (fun _ => sq_nonneg _) (c := 2/4) fun n => ?_
  have h := sum_chebCoeff_sq_le_integral_sq continuous_outerF n
  rw [integral_outerF_sq] at h
  simp only [posCoeff, div_pow, ← Finset.sum_div]
  norm_num
  linarith

theorem summable_posKernel {r : ℝ} (hr : |r| ≤ 1) :
    Summable (fun j => posCoeff j ^ 2 * r ^ j) := by
  apply Summable.of_norm_bounded summable_posCoeff_sq
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hr)

theorem tendsto_posKernel {r : ℝ} (hr : |r| ≤ 1) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, posCoeff j ^ 2 * r ^ j) atTop (𝓝 (posKernel r)) :=
  (summable_posKernel hr).hasSum.tendsto_sum_nat

theorem continuousOn_posKernel : ContinuousOn posKernel (Set.Icc (-1) 1) := by
  unfold posKernel
  apply continuousOn_tsum (fun _ => by fun_prop) summable_posCoeff_sq
  intro j r hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hr))

theorem continuous_posKernel_cos : Continuous (fun θ => posKernel (cos θ)) :=
  continuousOn_posKernel.comp_continuous continuous_cos (fun θ => abs_le.mp (abs_cos_le_one θ))

theorem intervalIntegrable_posKernel :
    IntervalIntegrable (fun θ => 2 * sin θ * posKernel (cos θ)) volume 0 (π/2) :=
  ((continuous_const.mul continuous_sin).mul continuous_posKernel_cos).intervalIntegrable _ _

private lemma projection_contraction {f : ℝ → ℝ} (hf : Continuous f) (s : Finset ℕ) :
    (∫ x, (f x - chebProjection s f x)^2 * semicircleDensity x) ≤
      ∫ x, f x ^ 2 * semicircleDensity x := by
  let q := chebProjection s f
  have hq : Continuous q := continuous_chebProjection s f
  have hproj : chebProjection s q = q := by
    funext x
    change (∑ j ∈ s, chebCoeff (chebProjection s f) j * (Chebyshev.U ℝ j).eval (x / 2)) =
      ∑ j ∈ s, chebCoeff f j * (Chebyshev.U ℝ j).eval (x / 2)
    apply Finset.sum_congr rfl
    intro j hj
    rw [chebCoeff_chebProjection, ite_eq_left hj]
  have hqnorm := integral_mul_chebProjection hq s
  rw [hproj] at hqnorm
  have hsum : (∑ j ∈ s, chebCoeff q j ^ 2) = ∑ j ∈ s, chebCoeff f j ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [show q = chebProjection s f from rfl, chebCoeff_chebProjection, ite_eq_left hj]
  rw [hsum] at hqnorm
  have hpair := integral_mul_chebProjection hf s
  have hf2 := integrable_mul_semicircleDensity (g := fun x => f x ^ 2) (by fun_prop)
  have hfq := integrable_mul_semicircleDensity (g := fun x => f x * q x) (by fun_prop)
  have hq2 := integrable_mul_semicircleDensity (g := fun x => q x * q x) (by fun_prop)
  have hpoint (x : ℝ) : (f x - chebProjection s f x) ^ 2 * semicircleDensity x =
      f x ^ 2 * semicircleDensity x - 2 * (f x * q x * semicircleDensity x) +
        q x * q x * semicircleDensity x := by unfold q; ring
  simp_rw [hpoint]
  have hcombo : Integrable (fun x => f x ^ 2 * semicircleDensity x -
      2 * (f x * q x * semicircleDensity x)) := hf2.sub (hfq.const_mul 2)
  rw [integral_add hcombo hq2, integral_sub hf2 (hfq.const_mul 2), integral_const_mul, hqnorm]
  change (∫ x, f x * q x * semicircleDensity x) = _ at hpair
  rw [hpair]
  linarith [Finset.sum_nonneg (s := s) (fun j _ => sq_nonneg (chebCoeff f j))]

private lemma projection_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (s : Finset ℕ) (x : ℝ) : chebProjection s (f - g) x =
      chebProjection s f x - chebProjection s g x := by
  unfold chebProjection
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_mul]
  congr 1
  unfold chebCoeff
  simp only [Pi.sub_apply, sub_mul]
  exact integral_sub
    (integrable_mul_semicircleDensity (g := fun x => f x * (Chebyshev.U ℝ j).eval (x/2))
      (by fun_prop))
    (integrable_mul_semicircleDensity (g := fun x => g x * (Chebyshev.U ℝ j).eval (x/2))
      (by fun_prop))

/-- Orthogonal projection has no larger mean-square error than an arbitrary polynomial
of lower degree. Apply uniform approximation on the support of the semicircle law. -/
theorem posPoly_L2 : Tendsto (fun n => ∫ x, (max x 0 - (posPoly n).eval x)^2 *
    semicircleDensity x) atTop (𝓝 0) := by
  have hf : Continuous (fun x : ℝ => max x 0) := by fun_prop
  rw [Metric.tendsto_nhds]
  intro ε hε
  let b := Real.sqrt (ε / 2)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-2) 2 _ hf.continuousOn b hb
  have hg : Continuous (fun x => p.eval x) := by fun_prop
  have hB := integral_sq_mul_semicircleDensity_le_of_abs_le (hf.sub hg) hb.le
    (fun x hx => by simpa [abs_sub_comm] using (hp x hx).le)
  filter_upwards [eventually_ge_atTop (p.natDegree+1)] with n hn
  have hcon := projection_contraction (hf.sub hg) (Finset.range n)
  have hpe : chebProjection (Finset.range n) (fun x => p.eval x) = (fun x => p.eval x) := by
    cases n with
    | zero => omega
    | succ n => exact (polynomial_eq_chebProjection _ _ (by omega)).symm
  simp only [Pi.sub_apply, projection_sub hf hg, hpe, sub_sub_sub_cancel_right] at hcon
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ =>
    mul_nonneg (sq_nonneg _) (semicircleDensity_nonneg _))]
  simp only [posPoly_eval]
  refine (hcon.trans hB).trans_lt ?_
  unfold b
  rw [Real.sq_sqrt (by positivity)]
  linarith

private def varianceTerm (j : ℕ) := 2 * posCoeff j ^ 2 / (j+1:ℝ)

private theorem summable_varianceTerm : Summable varianceTerm := by
  apply Summable.of_norm_bounded (summable_posCoeff_sq.mul_left 2)
  intro j
  unfold varianceTerm
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_self (by positivity) (by simp)

/-- Each successive pair of even and odd modes cancels one rational remainder. -/
private theorem variance_pair (k : ℕ) :
    varianceTerm (2*k+2) + varianceTerm (2*k+3) =
      4 / (π^2 * (2*k+1)^2 * (2*k+3)^2) -
      4 / (π^2 * (2*k+3)^2 * (2*k+5)^2) := by
  simp only [varianceTerm, posCoeff, chebCoeff_outerF_odd, div_pow, chebCoeff_outerF_even_sq]
  push_cast
  field_simp
  ring

private def varianceTail (n : ℕ) := 4 / (π^2 * (2*n+1)^2 * (2*n+3)^2)

private theorem variance_partial (n : ℕ) :
    (∑ j ∈ Finset.range (2*n+2), varianceTerm j) = 1/4 + 4 / π^2 - varianceTail n := by
  induction n with
  | zero =>
    norm_num [Finset.sum_range_succ, varianceTerm, posCoeff_zero, posCoeff_one, varianceTail]
    field_simp
    ring
  | succ n ih =>
    rw [show 2*(n+1)+2 = (2*n+2)+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, add_assoc, variance_pair]
    unfold varianceTail
    push_cast
    rw [show (2:ℝ)*(n+1)+1 = 2*n+3 by ring, show (2:ℝ)*(n+1)+3 = 2*n+5 by ring]
    ring

private theorem varianceTail_tendsto : Tendsto varianceTail atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hplus (b : ℝ) (hb : 0 ≤ b) : Tendsto (fun n : ℕ => 2*(n:ℝ)+b) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hb) h
  have h1 := (hplus 1 (by norm_num)).atTop_pow₀ (by norm_num : (2:ℕ) ≠ 0)
  have h3 := (hplus 3 (by norm_num)).atTop_pow₀ (by norm_num : (2:ℕ) ≠ 0)
  exact tendsto_const_nhds.div_atTop ((h1.const_mul_atTop (by positivity : 0 < π^2)).atTop_mul_atTop₀ h3)

/-- Exact sum of the variance contributions of all modes, including the constant. -/
theorem sum_posCoeff_variance :
    (∑' j : ℕ, 2 * posCoeff j ^ 2 / (j+1:ℝ)) = 1/4 + 4 / π^2 := by
  have he : Tendsto (fun n : ℕ => 2*n+2) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro n; dsimp; omega) tendsto_id
  have hl := summable_varianceTerm.hasSum.tendsto_sum_nat.comp he
  have hr := varianceTail_tendsto.const_sub (1/4+4/π^2)
  rw [sub_zero] at hr
  exact tendsto_nhds_unique (hl.congr (fun n => variance_partial n)) hr

private theorem integral_sin_cos_pow (j : ℕ) :
    (∫ θ in 0..π/2, sin θ * (cos θ)^j) = 1 / (j + 1 : ℝ) := by
  have hderiv (θ : ℝ) :
      HasDerivAt (fun x => -(cos x ^ (j+1))/(j+1:ℝ)) (sin θ * cos θ ^ j) θ := by
    have h := (((hasDerivAt_cos θ).pow (j+1)).neg).div_const (j+1:ℝ)
    simp only [Pi.pow_apply, Pi.neg_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
    convert h using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [neg_div]

/-- The rotation integral of the correlation kernel is the GOE energy variance. -/
theorem integral_posKernel :
    (∫ θ in 0..π/2, 2 * sin θ * posKernel (cos θ)) = 1/4 + 4 / π^2 := by
  let F (j : ℕ) (θ : ℝ) := 2 * sin θ * (posCoeff j ^ 2 * cos θ ^ j)
  let S := Set.Ioc (0:ℝ) (π/2)
  have hp : (0:ℝ) ≤ π/2 := by positivity
  have hF (j : ℕ) : IntegrableOn (F j) S := by
    exact (Continuous.integrableOn_Icc (f := F j) (by unfold F; fun_prop)).mono_set Set.Ioc_subset_Icc_self
  have he (j : ℕ) : (∫ θ in S, F j θ) = varianceTerm j := by
    have hf (θ : ℝ) : F j θ = 2 * posCoeff j ^ 2 * (sin θ * cos θ ^ j) := by unfold F; ring
    unfold S varianceTerm
    rw [← intervalIntegral.integral_of_le hp]
    simp_rw [hf, intervalIntegral.integral_const_mul, integral_sin_cos_pow]
    ring
  have hnorm : Summable (fun j => ∫ θ in S, ‖F j θ‖) := by
    refine summable_varianceTerm.congr fun j => ?_
    rw [← he]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hs := sin_nonneg_of_mem_Icc (show θ ∈ Set.Icc 0 π from ⟨hθ.1.le, by linarith [hθ.2]⟩)
    have hc := cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(π/2)) (π/2) from
      ⟨by linarith [hθ.1], hθ.2⟩)
    exact (Real.norm_of_nonneg (show 0 ≤ F j θ by unfold F; positivity)).symm
  rw [intervalIntegral.integral_of_le hp, ← sum_posCoeff_variance]
  have h := integral_tsum_of_summable_integral_norm hF hnorm
  simp_rw [he] at h
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  refine .of_forall fun θ => ?_
  change 2 * sin θ * posKernel (cos θ) = ∑' j, F j θ
  rw [posKernel, ← tsum_mul_left]

end EllipsoidFitting.CriticalCLT.GOE
