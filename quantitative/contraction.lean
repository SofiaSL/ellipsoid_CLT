import quantitative.activation
import quantitative.size_recursion

/-!
# Uniform contraction from coefficient convergence

This file proves the scalar compactness argument in §5 of the sharpening note.
A uniform quadratic weighted coefficient bound controls the tails of the linear
weighted mass. Pointwise convergence therefore implies convergence of the
nonlinear offspring numerator. For the actual ReLU coefficients, an explicit
telescoping majorant gives the strict bound `β ≤ 8 / π² < 1`.
-/

open scoped BigOperators Topology
open Filter MeasureTheory Polynomial Real

namespace EllipsoidFitting.Quantitative

/-- The odd ReLU coefficients after the linear coefficient vanish. -/
theorem chebCoeff_outerF_odd (k : ℕ) : chebCoeff outerF (2 * k + 3) = 0 := by
  rw [chebCoeff_outerF_half_integral]
  have hpoint (θ : ℝ) :
      cos θ * sin θ * sin ((((2 * k + 3 : ℕ) : ℝ) + 1) * θ) =
      (cos ((2 * (k : ℝ) + 2) * θ) - cos ((2 * (k : ℝ) + 6) * θ)) / 4 := by
    push_cast
    have e₁ : (2 * (k : ℝ) + 2) * θ = ((2 * k + 3) + 1) * θ - 2 * θ := by ring
    have e₂ : (2 * (k : ℝ) + 6) * θ = ((2 * k + 3) + 1) * θ + 2 * θ := by ring
    rw [e₁, e₂, cos_sub, cos_add, sin_two_mul]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hc₁ : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
  have hc₂ : 2 * (k : ℝ) + 6 ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun θ => cos θ) hc₁,
    intervalIntegral.integral_comp_mul_left (fun θ => cos θ) hc₂,
    integral_cos, integral_cos]
  have hs₁ : sin ((2 * (k : ℝ) + 2) * (π / 2)) = 0 := by
    rw [show (2 * (k : ℝ) + 2) * (π / 2) = (k + 1 : ℕ) * π by push_cast; ring,
      sin_nat_mul_pi]
  have hs₂ : sin ((2 * (k : ℝ) + 6) * (π / 2)) = 0 := by
    rw [show (2 * (k : ℝ) + 6) * (π / 2) = (k + 3 : ℕ) * π by push_cast; ring,
      sin_nat_mul_pi]
  simp [hs₁, hs₂]

/-- A telescoping upper bound for the exact even weighted coefficient mass. -/
theorem outerF_weighted_even_le (k : ℕ) :
    (2 * (k : ℝ) + 2) * chebCoeff outerF (2 * k + 2) ^ 2 ≤
      (8 / π ^ 2) * (1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 3)) := by
  rw [chebCoeff_outerF_even_sq]
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hp : 0 < π ^ 2 := pow_pos pi_pos _
  have h₁ : 0 < 2 * (k : ℝ) + 1 := by positivity
  have h₃ : 0 < 2 * (k : ℝ) + 3 := by positivity
  have h₅ : 0 < 2 * (k : ℝ) + 5 := by positivity
  have hpoly : 4 * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3) ≤
      (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 5) ^ 2 := by
    nlinarith [pow_nonneg hk 3, sq_nonneg (k : ℝ)]
  have hrat : 64 * (2 * (k : ℝ) + 2) /
        ((2 * (k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 5) ^ 2) ≤
      16 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have h := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 16 * (2 * (k : ℝ) + 1) by positivity)
    nlinarith only [h]
  calc
    (2 * (k : ℝ) + 2) * (64 / (π ^ 2 * (2 * (k : ℝ) + 1) ^ 2 *
        (2 * (k : ℝ) + 5) ^ 2)) =
        (64 * (2 * (k : ℝ) + 2) / ((2 * (k : ℝ) + 1) ^ 2 *
          (2 * (k : ℝ) + 5) ^ 2)) / π ^ 2 := by field_simp
    _ ≤ (16 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3))) / π ^ 2 :=
      div_le_div_of_nonneg_right hrat hp.le
    _ = (8 / π ^ 2) * (1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 3)) := by
      field_simp
      ring

private theorem odd_reciprocal_telescope (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 3))) =
      1 - 1 / (2 * (N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem outerF_even_partial_sum_le (N : ℕ) :
    (∑ k ∈ Finset.range N, (2 * (k : ℝ) + 2) * chebCoeff outerF (2 * k + 2) ^ 2) ≤
      8 / π ^ 2 := by
  calc
    _ ≤ ∑ k ∈ Finset.range N,
        (8 / π ^ 2) * (1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 3)) :=
      Finset.sum_le_sum fun k _ => outerF_weighted_even_le k
    _ = (8 / π ^ 2) * (1 - 1 / (2 * (N : ℝ) + 1)) := by
      rw [← Finset.mul_sum, odd_reciprocal_telescope]
    _ ≤ 8 / π ^ 2 := by
      apply mul_le_of_le_one_right (by positivity)
      have h : 0 ≤ 1 / (2 * (N : ℝ) + 1) := by positivity
      linarith

/-- First weighted coefficient mass, with the nonlinear modes indexed from two. -/
noncomputable def weightedFirstMass (b : ℕ → ℝ) : ℝ := ∑' j : ℕ, ((j : ℝ) + 2) * b j ^ 2

/-- The nonlinear first weighted mass of the exact ReLU coefficients. -/
noncomputable def reluBranchingMean : ℝ :=
  weightedFirstMass (fun j => chebCoeff outerF (j + 2))

/-- Paper: Quantitative-sharpening note §3, Proposition 3.1. -/
theorem reluBranchingMean_le : reluBranchingMean ≤ 8 / π ^ 2 := by
  have he : Summable (fun k : ℕ => (2 * (k : ℝ) + 2) * chebCoeff outerF (2 * k + 2) ^ 2) :=
    summable_of_sum_range_le (fun k => by positivity) outerF_even_partial_sum_le
  have ho : Summable (fun k : ℕ => (((2 * k + 1 : ℕ) : ℝ) + 2) *
      chebCoeff outerF (2 * k + 1 + 2) ^ 2) := by
    simp_rw [show ∀ k : ℕ, 2 * k + 1 + 2 = 2 * k + 3 by omega, chebCoeff_outerF_odd]
    simp
  unfold reluBranchingMean weightedFirstMass
  have he' : Summable (fun k : ℕ => (((2 * k : ℕ) : ℝ) + 2) * chebCoeff outerF (2 * k + 2) ^ 2) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using he
  rw [← tsum_even_add_odd (f := fun j : ℕ => ((j : ℝ) + 2) * chebCoeff outerF (j + 2) ^ 2) he' ho]
  simp_rw [show ∀ k : ℕ, 2 * k + 1 + 2 = 2 * k + 3 by omega, chebCoeff_outerF_odd]
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, tsum_zero, add_zero, Nat.cast_mul,
    Nat.cast_ofNat]
  exact Real.tsum_le_of_sum_range_le (fun k => by positivity) outerF_even_partial_sum_le

/-- Strict subcriticality of the limiting ReLU law, obtained from the actual coefficients.

Paper: Quantitative-sharpening note §3, Proposition 3.1. -/
theorem reluBranchingMean_lt_one : reluBranchingMean < 1 := by
  apply reluBranchingMean_le.trans_lt
  apply (div_lt_one (pow_pos pi_pos 2)).2
  nlinarith [pi_gt_three]

/-- A finite-sum formulation avoids assigning a misleading finite value to a divergent `tsum`. -/
def QuadraticCoefficientBound (b : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ N : ℕ, (∑ j ∈ Finset.range N, ((j : ℝ) + 2) ^ 2 * b j ^ 2) ≤ C

namespace QuadraticCoefficientBound

variable {b : ℕ → ℝ} {C : ℝ} (h : QuadraticCoefficientBound b C)

include h

theorem nonneg : 0 ≤ C := by simpa using h 0

theorem summable_second : Summable (fun j : ℕ => ((j : ℝ) + 2) ^ 2 * b j ^ 2) :=
  summable_of_sum_range_le (fun j => by positivity) h

theorem second_le : (∑' j : ℕ, ((j : ℝ) + 2) ^ 2 * b j ^ 2) ≤ C :=
  Real.tsum_le_of_sum_range_le (fun j => by positivity) h

theorem summable_first : Summable (fun j : ℕ => ((j : ℝ) + 2) * b j ^ 2) := by
  apply Summable.of_nonneg_of_le (fun j => by positivity) _ h.summable_second
  intro j
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg (b j))
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  nlinarith

/-- Uniform integrability: the first weighted tail costs only `C / (N + 2)`. -/
theorem first_tail_le (N : ℕ) :
    (∑' j : ℕ, (((j + N : ℕ) : ℝ) + 2) * b (j + N) ^ 2) ≤ C / ((N : ℝ) + 2) := by
  have hN : 0 < (N : ℝ) + 2 := by positivity
  have hs₁ := (summable_nat_add_iff N).2 h.summable_first
  have hs₂ := (summable_nat_add_iff N).2 h.summable_second
  have htail₂ : (∑' j : ℕ, (((j + N : ℕ) : ℝ) + 2) ^ 2 * b (j + N) ^ 2) ≤ C := by
    have heq := h.summable_second.sum_add_tsum_nat_add N
    have hprefix : 0 ≤ ∑ j ∈ Finset.range N, ((j : ℝ) + 2) ^ 2 * b j ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith [h.second_le]
  calc
    _ ≤ ∑' j : ℕ, ((((j + N : ℕ) : ℝ) + 2) ^ 2 * b (j + N) ^ 2) / ((N : ℝ) + 2) := by
      apply Summable.tsum_le_tsum _ hs₁ (hs₂.div_const _)
      intro j
      apply (le_div_iff₀ hN).2
      have hw : (N : ℝ) + 2 ≤ (((j + N : ℕ) : ℝ) + 2) := by push_cast; linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
      have hm := mul_le_mul_of_nonneg_right hw
        (show 0 ≤ (((j + N : ℕ) : ℝ) + 2) by positivity)
      have hm' := mul_le_mul_of_nonneg_right hm (sq_nonneg (b (j + N)))
      nlinarith only [hm']
    _ = (∑' j : ℕ, (((j + N : ℕ) : ℝ) + 2) ^ 2 * b (j + N) ^ 2) / ((N : ℝ) + 2) := by
      rw [tsum_div_const]
    _ ≤ C / ((N : ℝ) + 2) := div_le_div_of_nonneg_right htail₂ hN.le

end QuadraticCoefficientBound

/-- Uniform quadratic moment bounds pass to a coefficientwise limit.

Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
theorem quadraticCoefficientBound_of_tendsto {b : ℕ → ℕ → ℝ} {a : ℕ → ℝ} {C : ℝ}
    (hcoeff : ∀ j, Tendsto (fun K => b K j) atTop (𝓝 (a j)))
    (hbound : ∀ K, QuadraticCoefficientBound (b K) C) :
    QuadraticCoefficientBound a C := by
  intro N
  apply le_of_tendsto' (tendsto_finsetSum _ (fun j _ =>
    (tendsto_const_nhds.mul ((hcoeff j).pow 2))))
  intro K
  exact hbound K N

/-- The uniform-integrability argument in Lemma 5.1: quadratic weighted bounds
and pointwise coefficient convergence force convergence of the first weighted mass. -/
theorem weightedFirstMass_tendsto {b : ℕ → ℕ → ℝ} {a : ℕ → ℝ} {C : ℝ}
    (hcoeff : ∀ j, Tendsto (fun K => b K j) atTop (𝓝 (a j)))
    (hbound : ∀ K, QuadraticCoefficientBound (b K) C) :
    Tendsto (fun K => weightedFirstMass (b K)) atTop (𝓝 (weightedFirstMass a)) := by
  have ha := quadraticCoefficientBound_of_tendsto hcoeff hbound
  have hC : 0 ≤ C := ha.nonneg
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * C / ε)
  have hN0 : 0 < (N : ℝ) + 2 := by positivity
  have hsmall : 2 * (C / ((N : ℝ) + 2)) < ε / 2 := by
    have hclear := (div_lt_iff₀ hε).1 hN
    have hd : C / ((N : ℝ) + 2) < ε / 4 := by
      apply (div_lt_iff₀ hN0).2
      nlinarith
    linarith
  have hprefix : Tendsto (fun K => ∑ j ∈ Finset.range N, ((j : ℝ) + 2) * b K j ^ 2)
      atTop (𝓝 (∑ j ∈ Finset.range N, ((j : ℝ) + 2) * a j ^ 2)) :=
    tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul ((hcoeff j).pow 2)
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hprefix (ε / 2) (by linarith)
  refine ⟨K₀, fun K hK => ?_⟩
  have hpref := hK₀ K hK
  rw [Real.dist_eq] at hpref ⊢
  have hdecompK := (hbound K).summable_first.sum_add_tsum_nat_add N
  have hdecomp := ha.summable_first.sum_add_tsum_nat_add N
  have htK := (hbound K).first_tail_le N
  have ht := ha.first_tail_le N
  have htK0 : 0 ≤ ∑' j : ℕ, (((j + N : ℕ) : ℝ) + 2) * b K (j + N) ^ 2 :=
    tsum_nonneg fun _ => by positivity
  have ht0 : 0 ≤ ∑' j : ℕ, (((j + N : ℕ) : ℝ) + 2) * a (j + N) ^ 2 :=
    tsum_nonneg fun _ => by positivity
  rw [abs_lt] at hpref ⊢
  unfold weightedFirstMass
  constructor <;> linarith

/-- Extend a finite vector of nonlinear coefficients by zero. Positions zero and
one of the full vector are reserved for the constant and linear coefficients. -/
noncomputable def nonlinearCoefficients {d : ℕ} (v : Fin (d + 2) → ℝ) (j : ℕ) : ℝ :=
  if h : j < d then v ⟨j + 2, by omega⟩ else 0

/-- Finite second or first moments agree with the infinite nonlinear coefficient
series, once the linear entry of the offspring vector is zero. -/
theorem nonlinearCoefficients_moment {d r : ℕ} (v : Fin (d + 2) → ℝ)
    (hlinear : v 1 = 0) (hr : r ≠ 0) :
    (∑ j : Fin (d + 2), (j : ℝ) ^ r * v j ^ 2) =
      ∑' k : ℕ, ((k : ℝ) + 2) ^ r * nonlinearCoefficients v k ^ 2 := by
  have htail (k : ℕ) (hk : k ∉ Finset.range d) :
      ((k : ℝ) + 2) ^ r * nonlinearCoefficients v k ^ 2 = 0 := by
    have hk' : ¬ k < d := by simpa only [Finset.mem_range] using hk
    simp [nonlinearCoefficients, hk']
  rw [tsum_eq_sum htail, ← Fin.sum_univ_eq_sum_range]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, zero_pow hr, zero_mul, Fin.succ_zero_eq_one,
    hlinear, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.succ.succ = (⟨(j : ℕ) + 2, by omega⟩ : Fin (d + 2)) := by ext; rfl
  simp only [nonlinearCoefficients, dite_eq_left j.isLt, ← hj, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- Exact link from the actual finite squared-coefficient law to the weighted mass. -/
theorem offspring_mean_eq_weightedFirstMass {d : ℕ} (v : Fin (d + 2) → ℝ)
    (hA : 0 < ∑ j, v j ^ 2) (hlinear : v 1 = 0) :
    (OffspringLaw.ofSquaredCoefficients v hA).mean =
      weightedFirstMass (nonlinearCoefficients v) / ∑ j, v j ^ 2 := by
  rw [OffspringLaw.mean_ofSquaredCoefficients]
  congr 1
  simpa [weightedFirstMass] using nonlinearCoefficients_moment v hlinear (by norm_num : (1 : ℕ) ≠ 0)

/-- Second moments of the same finite law have the same normalization. -/
theorem offspring_secondMoment_eq {d : ℕ} (v : Fin (d + 2) → ℝ)
    (hA : 0 < ∑ j, v j ^ 2) (hlinear : v 1 = 0) :
    (OffspringLaw.ofSquaredCoefficients v hA).secondMoment =
      (∑' j : ℕ, ((j : ℝ) + 2) ^ 2 * nonlinearCoefficients v j ^ 2) / ∑ j, v j ^ 2 := by
  rw [← nonlinearCoefficients_moment v hlinear (by norm_num : (2 : ℕ) ≠ 0)]
  simp only [OffspringLaw.secondMoment, OffspringLaw.ofSquaredCoefficients, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Any strict upper bound on the limiting mean also bounds the means of the finite laws eventually. -/
theorem eventually_moment_bounds_squaredLaws {d : ℕ → ℕ}
    (v : (K : ℕ) → Fin (d K + 2) → ℝ)
    (hA : ∀ K, 0 < ∑ j, v K j ^ 2) (hlinear : ∀ K, v K 1 = 0)
    (hcoeff : ∀ j, Tendsto (fun K => nonlinearCoefficients (v K) j) atTop
      (𝓝 (chebCoeff outerF (j + 2))))
    {C : ℝ} (hbound : ∀ K, QuadraticCoefficientBound (nonlinearCoefficients (v K)) C)
    (hmass : Tendsto (fun K => ∑ j, v K j ^ 2) atTop (𝓝 1)) {ρ : ℝ} (hρ : reluBranchingMean < ρ) :
    ∀ᶠ K in atTop,
      (OffspringLaw.ofSquaredCoefficients (v K) (hA K)).mean ≤ ρ ∧
      (OffspringLaw.ofSquaredCoefficients (v K) (hA K)).secondMoment ≤ 2 * C := by
  have hfirst := weightedFirstMass_tendsto hcoeff hbound
  have hmean : Tendsto (fun K => (OffspringLaw.ofSquaredCoefficients (v K) (hA K)).mean)
      atTop (𝓝 reluBranchingMean) := by
    have h := hfirst.div hmass (by norm_num : (1 : ℝ) ≠ 0)
    convert h using 1
    · funext K
      exact offspring_mean_eq_weightedFirstMass (v K) (hA K) (hlinear K)
    · simp [reluBranchingMean]
  filter_upwards [hmean.eventually_le_const hρ,
    hmass.eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1)] with K hK hAK
  refine ⟨hK, ?_⟩
  rw [offspring_secondMoment_eq _ _ (hlinear K)]
  apply (div_le_iff₀ (hA K)).2
  have hC := (hbound K).nonneg
  have hb := (hbound K).second_le
  nlinarith

/-- Uniform subcriticality of the finite squared-coefficient laws follows from
coefficient convergence and the quadratic bound. The strict limiting bound is
proved above for the actual ReLU coefficients; no mean bound is assumed here.

Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
theorem eventually_subcritical_squaredLaws {d : ℕ → ℕ}
    (v : (K : ℕ) → Fin (d K + 2) → ℝ)
    (hA : ∀ K, 0 < ∑ j, v K j ^ 2) (hlinear : ∀ K, v K 1 = 0)
    (hcoeff : ∀ j, Tendsto (fun K => nonlinearCoefficients (v K) j) atTop
      (𝓝 (chebCoeff outerF (j + 2))))
    {C : ℝ} (hbound : ∀ K, QuadraticCoefficientBound (nonlinearCoefficients (v K)) C)
    (hmass : Tendsto (fun K => ∑ j, v K j ^ 2) atTop (𝓝 1)) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ᶠ K in atTop,
      (OffspringLaw.ofSquaredCoefficients (v K) (hA K)).mean ≤ ρ ∧
      (OffspringLaw.ofSquaredCoefficients (v K) (hA K)).secondMoment ≤ 2 * C := by
  exact ⟨(reluBranchingMean + 1) / 2, by linarith [reluBranchingMean_lt_one],
    eventually_moment_bounds_squaredLaws v hA hlinear hcoeff hbound hmass
      (by linarith [reluBranchingMean_lt_one])⟩

/-- A single coefficient error is bounded by the actual semicircle squared error. -/
theorem chebCoeff_error_sq_le {p : ℝ → ℝ} (hp : Continuous p) (j : ℕ) :
    (chebCoeff p j - chebCoeff outerF j) ^ 2 ≤ activationSquaredError p := by
  have hF := continuous_outerF
  have hb := sum_chebCoeff_sq_le_integral_sq (f := fun x => p x - outerF x)
    (by fun_prop) {j}
  simp only [Finset.sum_singleton] at hb
  have heq : chebCoeff (fun x => p x - outerF x) j = chebCoeff p j - chebCoeff outerF j := by
    unfold chebCoeff
    simp only [sub_mul]
    exact integral_sub
      (integrable_mul_semicircleDensity (g := fun x => p x * (Chebyshev.U ℝ j).eval (x / 2))
        (by fun_prop))
      (integrable_mul_semicircleDensity (g := fun x => outerF x * (Chebyshev.U ℝ j).eval (x / 2))
        (by fun_prop))
  rwa [heq] at hb

/-- Convergence in the squared-error quantity used by the activation construction
implies the coefficientwise convergence required by the contraction theorem. -/
theorem chebCoeff_tendsto_of_squaredError {p : ℕ → ℝ → ℝ}
    (hp : ∀ K, Continuous (p K))
    (herr : Tendsto (fun K => activationSquaredError (p K)) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun K => chebCoeff (p K) j) atTop (𝓝 (chebCoeff outerF j)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [herr.eventually_lt_const (sq_pos_of_pos hε)] with K hK
  rw [Real.dist_eq]
  have hb := chebCoeff_error_sq_le (hp K) j
  nlinarith [sq_abs (chebCoeff (p K) j - chebCoeff outerF j),
    abs_nonneg (chebCoeff (p K) j - chebCoeff outerF j)]

end EllipsoidFitting.Quantitative
