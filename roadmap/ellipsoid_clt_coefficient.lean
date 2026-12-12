import roadmap.ellipsoid_clt_sections
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Exact arithmetic for the fixed-level angular correction

The analytic inputs are the limiting polynomials P and R, the Gaussian
Hermite rule for the monomial integral, and the factor 1/2 from summing
the drift. Here we verify the expansion, the weights, and the minimizer.
The pilot characteristic function calculation justifies the factor 1/2.
-/

noncomputable section
open EllipsoidFitting.CriticalCLT

namespace AngularCoefficient

/-- Formal standard Gaussian moments and the Hermite recurrence for
E[Z^k Heᵢ(Z)]. Only moments through order four occur. -/
def moment : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | k + 2 => (k + 1 : ℝ) * moment k

def weight : ℕ → ℕ → ℝ
  | 0, k => moment k
  | 1, k => moment (k + 1)
  | i + 2, k => weight (i + 1) (k + 1) - (i + 1 : ℝ) * weight i k

/-- A triple (c,i,k) stands for c z^(i+2) t^k. -/
def terms (b a : ℝ) : List (ℝ × ℕ × ℕ) :=
  let A : ℝ := 32/15
  let B : ℝ := -32/5
  let C : ℝ := 12/5
  [(2, 2, 0), (-8, 1, 1), (8*(1-b^2), 0, 2),
   (b^2*a^2, 0, 0), (2*b^2*a*A, 2, 0), (2*b^2*a*B, 1, 1), (2*b^2*a*C, 0, 2),
   (b^2*A^2, 4, 0), (2*b^2*A*B, 3, 1), (b^2*(B^2+2*A*C), 2, 2),
   (2*b^2*B*C, 1, 3), (b^2*C^2, 0, 4)]

/-- Paper: Fixed-level coupling, Section 2, expansion of R + P²/2. -/
theorem expansion (b a z t : ℝ) :
    ((terms b a).map fun u => u.1 * z^(u.2.1+2) * t^u.2.2).sum =
      2*z^2*(z-2*t)^2 - 8*b^2*z^2*t^2 +
      (Real.sqrt 2 * b * (a*z + 32/15*z^3 - 32/5*z^2*t + 12/5*z*t^2))^2/2 := by
  simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [mul_pow (Real.sqrt 2 * b), mul_pow (Real.sqrt 2), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

def drift (b a : ℝ) : ℝ :=
  ((terms b a).map fun u => u.1 * weight u.2.1 u.2.2).sum

theorem drift_eq (b a : ℝ) :
    drift b a = b^2 * (88/25 + (a-4)^2) := by
  norm_num [drift, terms, weight, moment]
  ring

def correction (a : ℝ) : ℝ := drift (2 * Real.sqrt 2 / (3 * Real.pi)) a / 2

/-- Paper: Fixed-level coupling, equation (3). -/
theorem correction_eq (a : ℝ) :
    correction a = 352/(225*Real.pi^2) + kappa/4*(a-4)^2 := by
  rw [correction, drift_eq, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold kappa
  field_simp
  ring

theorem unique_minimum (a : ℝ) (ha : a ≠ 4) : correction 4 < correction a := by
  rw [correction_eq, correction_eq, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  exact lt_add_of_pos_right _ (mul_pos (div_pos kappa_pos (by norm_num))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr ha)))

theorem correction_four : correction 4 = kappaT := by
  rw [correction_eq, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, kappaT]

theorem center_eq (d : ℕ) :
    sectionCenter d = haarCenter d - correction 4 * d ∧
    sectionCenter d = haarCenter d - 352/(225*Real.pi^2) * d := by
  rw [correction_four]
  exact ⟨rfl, rfl⟩

end AngularCoefficient

namespace EllipsoidFitting.CriticalCLT

/-- The term in the one-row expansion before summing over the pilot.
Paper: Successive sections, Section 7. -/
def angularDrift : ℝ := AngularCoefficient.drift (2 * Real.sqrt 2 / (3 * Real.pi)) 4

theorem angularDrift_half : angularDrift / 2 = kappaT :=
  AngularCoefficient.correction_four

/-! ## Approximation of the one-row multiplier

The square root in the recursion and its exponential approximation agree
through order two. Their difference is negligible over O(d²) equations.
-/

open Filter Asymptotics
open scoped Topology

/-- Exponential approximation to the one-row multiplier, with drift `D`. -/
def pilotMultiplier (D u : ℝ) (d : ℕ) : ℂ :=
  Complex.exp (Complex.ofReal (u ^ 2 / (d : ℝ) ^ 2) +
    Complex.ofReal (u * (-(1 / (d : ℝ)) - 2 * D / (d : ℝ) ^ 2)) * Complex.I)

/-- The reciprocal Steiner factor with the drift correction for a single row.
Paper: Successive sections, Section 7. -/
def rowMultiplier (D u : ℝ) (d : ℕ) : ℂ :=
  (1 - 2 * Complex.I * u / (d : ℂ)) ^ (1 / 2 : ℂ) -
    2 * Complex.I * u * D / (d : ℂ) ^ 2

private theorem exp_second_order (a b : ℂ) {t : ℕ → ℂ}
    (ht : Tendsto t atTop (𝓝 0)) (hne : ∀ᶠ n in atTop, t n ≠ 0) :
    Tendsto (fun n => (Complex.exp ((a + b * t n) * t n) - (1 + a * t n)) / t n ^ 2)
      atTop (𝓝 (b + a ^ 2 / 2)) := by
  have hc := (ht.const_mul b).const_add a
  rw [mul_zero, add_zero] at hc
  have hz := hc.mul ht
  rw [mul_zero] at hz
  have hO := (hc.isBigO_one ℂ).mul (isBigO_refl t atTop)
  simp only [one_mul] at hO
  have he := (((Complex.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto
    hz).trans_isBigO (hO.pow 2)).tendsto_div_nhds_zero
  have h := he.add (((hc.pow 2).div_const 2).const_add b)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hne] with n hn
  simp only [Function.comp_apply, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.factorial, Nat.cast_zero, Nat.cast_succ, pow_zero, pow_one, div_one,
    zero_add, mul_one]
  field_simp
  ring

private theorem sqrt_second_order (a : ℂ) {t : ℕ → ℂ}
    (ht : Tendsto t atTop (𝓝 0)) (hne : ∀ᶠ n in atTop, t n ≠ 0) :
    Tendsto (fun n => ((1 + 2 * a * t n) ^ (1 / 2 : ℂ) - (1 + a * t n)) / t n ^ 2)
      atTop (𝓝 (-(a ^ 2) / 2)) := by
  have hz := (ht.const_mul (2 * a)).const_add 1
  rw [mul_zero, add_zero] at hz
  have hs := hz.cpow (tendsto_const_nhds (x := (1 / 2 : ℂ))) Complex.one_mem_slitPlane
  have hden := hs.add ((ht.const_mul a).const_add 1)
  rw [Complex.one_cpow, mul_zero, add_zero, one_add_one_eq_two] at hden
  apply ((tendsto_const_nhds (x := -(a ^ 2))).div hden (by norm_num)).congr'
  filter_upwards [hne, hden.eventually_ne (by norm_num : (2 : ℂ) ≠ 0)] with n hn hd
  have hsquare : ((1 + 2 * a * t n) ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = 1 + 2 * a * t n := by
    simpa only [one_div, Nat.cast_ofNat] using
      (Complex.cpow_nat_inv_pow (1 + 2 * a * t n) (by decide : (2 : ℕ) ≠ 0))
  rw [Pi.div_apply, div_eq_div_iff hd (pow_ne_zero 2 hn),
    mul_comm (_ - _) (_ + _), ← sq_sub_sq, hsquare]
  ring

/-- The error of replacing the one-row multiplier by its exponential approximation
vanishes even after multiplication by d².
Paper: Successive sections, Section 7. -/
theorem rowMultiplier_error (D u : ℝ) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * ‖rowMultiplier D u d - pilotMultiplier D u d‖)
      atTop (𝓝 0) := by
  let a : ℂ := -Complex.I * u
  let c : ℂ := -2 * Complex.I * u * D
  let t : ℕ → ℂ := fun d => 1 / (d : ℂ)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hne : ∀ᶠ d in atTop, t d ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    exact one_div_ne_zero (by exact_mod_cast hd.ne')
  have h := ((sqrt_second_order a ht hne).add_const c).sub
    (exp_second_order a (c - a ^ 2) ht hne)
  rw [show -(a ^ 2) / 2 + c - (c - a ^ 2 + a ^ 2 / 2) = 0 by ring] at h
  have hnorm := h.norm
  rw [norm_zero] at hnorm
  apply hnorm.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hroot : (1 + 2 * a * t d) = 1 - 2 * Complex.I * u / (d : ℂ) := by
    dsimp [a, t]
    ring
  have hexp : Complex.exp ((a + (c - a ^ 2) * t d) * t d) = pilotMultiplier D u d := by
    unfold pilotMultiplier
    congr 1
    dsimp [a, c, t]
    push_cast
    rw [mul_pow, neg_sq, Complex.I_sq]
    ring
  rw [hroot, hexp, ← Complex.norm_natCast d, ← norm_pow, ← norm_mul]
  congr 1
  dsimp [rowMultiplier, t, c]
  field_simp
  ring

end EllipsoidFitting.CriticalCLT
