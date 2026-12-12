import quantitative.quadratic_parameters

/-!
# Polynomial

This module collects the following parts, each in its own section:

- `polynomial_parameters`: Scalar witness calibration for a polynomial threshold window
- `polynomial_budget`: The exponent budget of the polynomial window
- `polynomial_energy_margin`: Scalar margin for the dual certificate obtained by energy cancellation
-/

/-! ## `polynomial_parameters` -/

section

/-! # Scalar witness calibration for a polynomial threshold window

At degree schedule `⌈1024·d^(1/201)⌉`, the inverse-cubic activation gap gives relative
slack of order `d^(-1/67)`. These statements construct the sample sizes and
scalar witness parameters for the primal and dual graph estimates.
-/

open Filter Topology Asymptotics
namespace EllipsoidFitting.Quantitative
open EllipsoidFitting.Graph.ProperRecursion

/-- Reciprocal of the degree exponent: `K = ⌈d^(1/polynomialRoot)⌉`. Together with
`polynomialExponent` and `polynomialWindowExponent` this is the only place where the exponent of the
degree schedule is written as a number. Changing it moves the rest of the proof only through the
arithmetic of the exponents, which is collected in `docs/exponent-budget.md`. -/
def polynomialRoot : ℕ := 201

/-- The exponent `κ` of the degree schedule `K = ⌈d^κ⌉`. -/
noncomputable def polynomialExponent : ℝ := 1 / polynomialRoot

/-- The exponent of the relative slack `K⁻³ ≈ d^(-3κ)`; the half-width is `d^(2 - 3κ)`. -/
noncomputable def polynomialWindowExponent : ℝ := 3 * polynomialExponent

@[simp] theorem polynomialExponent_eq : polynomialExponent = 1 / 201 := by
  norm_num [polynomialExponent, polynomialRoot]

@[simp] theorem polynomialWindowExponent_eq : polynomialWindowExponent = 1 / 67 := by
  norm_num [polynomialWindowExponent]

/-- The constant of the activation gap: the witness width is `4` times this, and the half-width
is this times `K⁻³ d²`. -/
noncomputable def activationWindowConstant : ℝ := 1074135081 / 8

/-- The constant `C` of the half-width `C d^(2 - 3κ)` of the polynomial window. With
`K = ⌈1024·d^κ⌉` it is `activationWindowConstant / 1024³ < 1`, rounded up to `1`. -/
noncomputable def polynomialWindowConstant : ℝ := 1

theorem activationWindowConstant_le :
    activationWindowConstant / 1024^3 ≤ polynomialWindowConstant := by
  norm_num [activationWindowConstant, polynomialWindowConstant]

theorem polynomialExponent_pos : 0 < polynomialExponent := by norm_num

/-- The constant factor in the degree schedule `K = ⌈1024·d^κ⌉`. It changes no exponent; it
divides the constant of the window by `1024³`. -/
def polynomialDegreeScale : ℕ := 1024

/-- Degree schedule `K = ⌈1024·d^κ⌉`. -/
noncomputable def polynomialDegree (d : ℕ) : ℕ :=
  ⌈(polynomialDegreeScale : ℝ) * (d : ℝ) ^ polynomialExponent⌉₊

namespace polynomialDegree

theorem tendsto_degree : Tendsto polynomialDegree atTop atTop :=
  tendsto_nat_ceil_atTop.comp (((tendsto_rpow_atTop polynomialExponent_pos).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num [polynomialDegreeScale]))

/-- The scaled degree dominates `1024·d^κ`. -/
theorem scaled_le {d : ℕ} : (polynomialDegreeScale : ℝ) * (d : ℝ)^polynomialExponent ≤ polynomialDegree d :=
  Nat.le_ceil _

/-- Rounding up preserves the exponent, at a factor of at most `2·1024`. -/
theorem bounds {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ)^polynomialExponent ≤ polynomialDegree d ∧
    (polynomialDegree d : ℝ) ≤ 2048 * (d : ℝ)^polynomialExponent := by
  have hr := Real.one_le_rpow (by exact_mod_cast hd : 1 ≤ (d : ℝ)) polynomialExponent_pos.le
  have hc : (polynomialDegreeScale : ℝ) = 1024 := by norm_num [polynomialDegreeScale]
  refine ⟨le_trans (by rw [hc]; linarith) scaled_le, ?_⟩
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  rw [hc]; linarith

/-- A dimension power pays for degree losses whenever it dominates their total exponent,
including the three powers needed to compare against the activation slack. -/
theorem pow_div_dimension (n : ℕ) {t : ℝ} (ht : (n+3 : ℝ) * polynomialExponent < t) :
    (fun d => (polynomialDegree d : ℝ)^n / (d : ℝ)^t) =o[atTop] inverseDegreeCube polynomialDegree := by
  apply isLittleO_of_tendsto'
  · exact (quadraticDegree.slack_pos tendsto_degree).mono fun _ hd hz => (hd.ne' hz).elim
  have ht' := (tendsto_rpow_neg_atTop (sub_pos.mpr ht)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ht'.const_mul (2048^(n+3) : ℝ)
  rw [mul_zero] at h
  apply squeeze_zero' _ _ h
  · exact Eventually.of_forall fun d => div_nonneg (by positivity)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    change _ ≤ 2048^(n+3) * (d:ℝ)^(-(t-(n+3 : ℝ) * polynomialExponent))
    rw [inverseDegreeCube, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat, div_inv_eq_mul,
      div_mul_eq_mul_div, ← pow_add]
    calc
      _ ≤ (2048*(d:ℝ)^polynomialExponent)^(n+3) / (d:ℝ)^t :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (bounds hd).2 _) (by positivity)
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast ((d:ℝ)^polynomialExponent), ← Real.rpow_mul hdpos.le,
          mul_div_assoc, ← Real.rpow_sub hdpos]
        congr 2
        push_cast
        ring

/-- The scaled degree puts the inverse-cubic slack below `1024⁻³ d^(-3κ)`. -/
theorem window_bound : ∀ᶠ d : ℕ in atTop,
    inverseDegreeCube polynomialDegree d ≤ (1024^3 : ℝ)⁻¹ * (d : ℝ)^(-polynomialWindowExponent) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hc : (polynomialDegreeScale : ℝ) = 1024 := by norm_num [polynomialDegreeScale]
  have hx := Real.rpow_pos_of_pos hdpos polynomialExponent
  change (polynomialDegree d : ℝ)^(-(3:ℝ)) ≤ _
  calc
    _ ≤ ((polynomialDegreeScale : ℝ) * (d : ℝ)^polynomialExponent)^(-(3:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by rw [hc]; positivity) scaled_le (by norm_num)
    _ = _ := by
      rw [hc, Real.mul_rpow (by norm_num) hx.le, ← Real.rpow_mul hdpos.le, polynomialWindowExponent]
      norm_num

/-- The factor of dimension in the finite second-moment estimate is at most `K^polynomialRoot`. -/
theorem dimension_le (d : ℕ) : (d : ℝ) ≤ (polynomialDegree d : ℝ)^polynomialRoot := by
  have h : (d:ℝ)^polynomialExponent ≤ polynomialDegree d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact le_trans (by simp [polynomialExponent, polynomialRoot]) (Nat.cast_nonneg _)
    · exact (bounds hd).1
  calc
    (d:ℝ) = ((d:ℝ)^polynomialExponent)^polynomialRoot := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
      rw [polynomialExponent, one_div, inv_mul_cancel₀ (by norm_num [polynomialRoot]), Real.rpow_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) h _

end polynomialDegree

/-- Hereditary size cutoff for the first-exit variance at exponent 616. -/
def polynomialSizeCutoff : ℝ := 16128 * (616 + 1)

/-- The retained and residual expansions obey the stronger scalar truncation estimate at this cutoff. -/
theorem polynomial_truncation : ∀ᶠ d : ℕ in atTop,
    SharpenedTruncation (polynomialDegree d) polynomialSizeCutoff 616 :=
  polynomialDegree.tendsto_degree.eventually
    (sharpened_hereditary_truncation_explicit (by norm_num : (0:ℝ) ≤ 616))

private theorem truncation_sixteen :
    ∀ᶠ K : ℕ in atTop, SharpenedTruncation K polynomialSizeCutoff 16 := by
  filter_upwards [sharpened_hereditary_truncation_explicit (by norm_num : (0:ℝ) ≤ 616),
    eventually_ge_atTop (1:ℕ)] with K ht hk
  change SharpenedTruncation K polynomialSizeCutoff 616 at ht
  have he : (K:ℝ)^(-(616:ℝ)) ≤ (K:ℝ)^(-(16:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by norm_num)
  refine ⟨fun γ ha hb hc L => (ht.primal γ ha hb hc L).trans he,
    fun γ ha hb hc L => (ht.dual γ ha hb hc L).trans he, ?_, ?_⟩
  · intro d hd hmass
    obtain ⟨hlo, hhi⟩ := ht.primalMass d hd hmass
    exact ⟨le_trans (by gcongr) hlo, hhi⟩
  · intro γ ha hb hc
    obtain ⟨hlo, hhi⟩ := ht.dualMass γ ha hb hc
    exact ⟨le_trans (by gcongr) hlo, hhi⟩

private theorem polynomial_defect :
    (fun d => witnessDefect polynomialSizeCutoff (polynomialDegree d) d *
      (12*polynomialDegree d+3 : ℝ)^4) =o[atTop] inverseDegreeCube polynomialDegree :=
  quadraticDegree.defect_fourth_of_rounding (by norm_num [polynomialSizeCutoff])
    polynomialDegree.tendsto_degree (by simpa only [Real.rpow_two] using
      polynomialDegree.pow_div_dimension 5 (t := 2) (by norm_num))

/-- Half of the Chebyshev edge budget, leaving the other half for the
finite-size variance defect. -/
noncomputable def polynomialEdgeMargin (d : ℕ) : ℝ :=
  1 / (2 * (12 * (polynomialDegree d : ℝ) + 2)^2)

private theorem polynomial_comparison : ∀ᶠ d : ℕ in atTop,
    let D := 12*polynomialDegree d+2
    let e := polynomialEdgeMargin d + witnessDefect polynomialSizeCutoff (polynomialDegree d) d
    0 ≤ e ∧ e ≤ 1/8 ∧ (D : ℝ)^2 * e ≤ 1 := by
  have ht := polynomial_defect.trans_tendsto (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d h hk
  let x : ℝ := 12*(polynomialDegree d : ℝ)+2
  let e := witnessDefect polynomialSizeCutoff (polynomialDegree d) d
  have hx : 3 ≤ x := by dsimp [x]; linarith [show (1:ℝ) ≤ polynomialDegree d by exact_mod_cast hk]
  have he := quadraticDegree.defect_nonneg polynomialSizeCutoff (polynomialDegree d) d
  have hpow : x^2 ≤ (x+1)^4 := by nlinarith [sq_nonneg (x^2-1), sq_nonneg x, pow_nonneg (by linarith : 0 ≤ x) 3]
  have hdef : x^2*e ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_right hpow he).trans ?_
    convert h using 1
    dsimp [x,e]
    ring
  have hmargin : x^2*(1/(2*x^2)) = 1/2 := by field_simp [show x ≠ 0 by linarith]
  have hscale : x^2*(1/(2*x^2)+e) ≤ 1 := by linarith only [hmargin, hdef]
  have hnonneg : 0 ≤ 1/(2*x^2)+e := add_nonneg (by positivity) he
  dsimp only
  push_cast
  change 0 ≤ 1/(2*x^2)+e ∧ 1/(2*x^2)+e ≤ 1/8 ∧ x^2*(1/(2*x^2)+e) ≤ 1
  refine ⟨hnonneg, ?_, hscale⟩
  nlinarith only [hscale, mul_le_mul_of_nonneg_right (show 8 ≤ x^2 by nlinarith [sq_nonneg (x-3)]) hnonneg]

/-- Calibrated samples, global spectral floor and scalar error estimates at polynomial degree. -/
noncomputable def polynomialWitness :
    CalibratedWitness 0 (inverseDegreeCube polynomialDegree) polynomialEdgeMargin :=
  inverseCubeWitness (by norm_num [polynomialSizeCutoff] : 0 < polynomialSizeCutoff) truncation_sixteen
    polynomialDegree.tendsto_degree
    (by simpa only [pow_zero, Real.rpow_two] using
      polynomialDegree.pow_div_dimension 0 (t := 2) (by norm_num))
    polynomial_defect polynomial_comparison

@[simp] theorem polynomialWitness_degree : polynomialWitness.degree = polynomialDegree := rfl

@[simp] theorem polynomialWitness_cutoff : polynomialWitness.cutoff = polynomialSizeCutoff := rfl

theorem polynomialWitness_width : polynomialWitness.width = 4 * activationWindowConstant := by
  change 4 * (((4 * 16386^2 + 8 * 16386 + 9) / 8) : ℝ) = _
  norm_num [activationWindowConstant]

end EllipsoidFitting.Quantitative

end

/-! ## `polynomial_budget` -/

section

/-! # The exponent budget of the polynomial window

Every exponent that depends on the degree exponent `κ = polynomialExponent` through more than a
direct `pow_div_dimension` call is defined here with its formula in `κ`, and every inequality that
the proofs need of these exponents is stated once, below, with a `norm_num` proof. Building this
module is therefore the fast test of a new value of `polynomialRoot`: a lemma that fails to prove is
a constraint that the new `κ` violates, and its docstring says which estimate it protects.

The constraints that come from a `pow_div_dimension` call `K^n / d^t = o(K⁻³)`, which needs
`(n + 3)·κ < t`, are not repeated here: each call checks its own condition by `norm_num`.
`scripts/exponent_budget.py` lists all of them with the largest `κ` each allows.
See `docs/exponent-budget.md` for the whole picture.
-/

namespace EllipsoidFitting.Quantitative

/-! ## Dimension against degree -/

/-- The proofs that use `d ≤ K^300` (variance `K^-616`, first-exit radius `K^-8`, the escape-length
bound) need only `polynomialRoot ≤ 300`, so they stay valid for every larger `κ`. -/
theorem polynomialRoot_le : polynomialRoot ≤ 300 := by norm_num [polynomialRoot]

theorem polynomialDegree.dimension_le_three_hundred (d : ℕ) :
    (d : ℝ) ≤ (polynomialDegree d : ℝ) ^ 300 := by
  have h := polynomialDegree.dimension_le d
  rcases Nat.eq_zero_or_pos (polynomialDegree d) with hk | hk
  · rw [hk] at h ⊢
    have hR : polynomialRoot ≠ 0 := by norm_num [polynomialRoot]
    simpa [zero_pow hR] using h
  · exact h.trans (pow_le_pow_right₀ (by exact_mod_cast hk) polynomialRoot_le)

/-- `K^n ≤ 2048^n · d^(n·κ)`: a power of the degree against a power of the dimension, with the
exponent written as `n·κ` so that it follows `polynomialRoot`. -/
theorem polynomialDegree.pow_le_rpow {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (polynomialDegree d : ℝ) ^ n ≤ 2048 ^ n * (d : ℝ) ^ ((n : ℝ) * polynomialExponent) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc
    _ ≤ (2048 * (d : ℝ) ^ polynomialExponent) ^ n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (polynomialDegree.bounds hd).2 n
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ polynomialExponent), ← Real.rpow_mul hd0,
        mul_comm polynomialExponent]

/-- The cutoff exponent `616` of the first-exit variance covers `d² ≤ K^(2·polynomialRoot)`. -/
theorem two_polynomialRoot_le : 2 * polynomialRoot ≤ 616 := by norm_num [polynomialRoot]

/-! ## Escape length and tree sizes -/

/-- Exponent of the number of levels: `J + 3 ≤ d^levelExponent`, with `J ≈ (12K + 2)·8 log d`.
The two `1/100000` are the `log d ≤ d^(1/100000)` slack, taken twice. -/
noncomputable def levelExponent : ℝ := polynomialExponent + 1 / 100000 + 1 / 100000

/-- Exponent of the retained tree size: `3·size + 2 ≤ d^sizeExponent`. -/
noncomputable def sizeExponent : ℝ := 1 / 33000 + polynomialExponent

/-- Decay of the long-tree remainder in the fourth moment: `K^24 · J · d^(-1/3) ≤ d^(-longDecay)`. -/
noncomputable def longDecay : ℝ := 1 / 3 - levelExponent - 24 * polynomialExponent

/-- The same for the unpaired remainder, which costs `K^20` against a quarter-power fourth moment. -/
noncomputable def unpairedDecay : ℝ := 1 / 4 - levelExponent - 20 * polynomialExponent

theorem levelExponent_pos : 0 < levelExponent := by
  norm_num [levelExponent, polynomialExponent, polynomialRoot]

/-- Protects `horizontal_log_budget` through `horizontal_collision_of_largeUnpaired_fourth`:
the horizontal remainder must decay. -/
theorem longDecay_pos : 0 < longDecay := by
  norm_num [longDecay, levelExponent, polynomialExponent, polynomialRoot]

theorem unpairedDecay_pos : 0 < unpairedDecay := by
  norm_num [unpairedDecay, levelExponent, polynomialExponent, polynomialRoot]

/-- The local vertex powers of a marked diagram fit in `d^(2/5)`: this is the budget of
`horizontal_unpaired_budget`, with the constant `≤ d^(1/33000)`, `(3 size + 2)^55`, `(J + 3)^23` and
`2^T ≤ d^(1/1024)`. -/
theorem unpaired_budget :
    1 / 33000 + 55 * sizeExponent + 23 * levelExponent + 1 / 1024 ≤ 2 / 5 := by
  norm_num [sizeExponent, levelExponent, polynomialExponent, polynomialRoot]

/-- Same budget at the logarithmic tree cutoff (`horizontal_log_budget`): the constant and
`3 T + 2` are at most `d^(1/100000)` (so `56` powers of it), and `2^(28 T) ≤ d^(1/24)`. -/
theorem log_budget : 56 * (1 / 100000 : ℝ) + 23 * levelExponent + 1 / 24 ≤ 1 / 3 := by
  norm_num [levelExponent, polynomialExponent, polynomialRoot]

/-! ## Collision cost cap and deficit reduction -/

/-- Exponent of the collision cost cap: `240 + 4·(4(J+1)·size) ≤ d^capExponent`. -/
noncomputable def capExponent : ℝ := polynomialExponent + 1 / 60000 + polynomialExponent + 1 / 120000

/-- Largest cap exponent the deficit cone allows: a diagram of deficit `h` with cost `R ≤ 4h` is paid
when `(240 + 4R)^(9R) ≤ d^(9h/25)`, that is `36 · capExponent ≤ 9/25`. This is a constraint on `κ` that
no `pow_div_dimension` call shows: `2κ + 1/60000 + 1/120000 ≤ 1/100`, so root 201 suffices. -/
theorem capExponent_le : capExponent ≤ 1 / 100 := by
  norm_num [capExponent, polynomialExponent, polynomialRoot]

/-- Exponent of the number of columns of one source or tail:
`horizontalProfileVolume ≤ d^volumeExponent`, from `K·K` and one `log d ≤ d^(1/100000)` slack
and a constant `≤ d^(1/100000)`. -/
noncomputable def volumeExponent : ℝ := polynomialExponent + 1 / 100000 + polynomialExponent + 1 / 100000

/-- Downstream estimates budget `d^(1/100)` for the profile volume: `2κ + 2/100000 ≤ 1/100`, so
root 201 suffices with these slacks. The profile cap requires `κ < 1/200`. -/
theorem volumeExponent_le : volumeExponent ≤ 1 / 100 := by
  norm_num [volumeExponent, polynomialExponent, polynomialRoot]

/-- The `log`-cutoff arguments need `(d^(1/1200))^4 ≤ d^κ`, that is `1/300 ≤ κ`: valid for
every `polynomialRoot ≤ 300`. -/
theorem cutoff_fourth_exponent : (1 / 1200 : ℝ) * 4 ≤ polynomialExponent := by
  norm_num [polynomialExponent, polynomialRoot]

/-- `(2·d^κ)^8 ≤ 256·d` needs `8κ ≤ 1`. -/
theorem eight_exponent_le_one : (8 : ℝ) * polynomialExponent ≤ 1 := by
  norm_num [polynomialExponent, polynomialRoot]

/-- Decay of the deficit-reduction remainder: `K^20 · (d^(1/100))^2 · d^(-7/25) ≤ d^(-deficitDecay)`. -/
noncomputable def deficitDecay : ℝ := 7 / 25 - 2 * (1 / 100) - 20 * polynomialExponent

theorem deficitDecay_pos : 0 < deficitDecay := by
  norm_num [deficitDecay, polynomialExponent, polynomialRoot]

/-- Every constraint of this file, in one statement (for a quick `lake build quantitative.polynomial_budget`). -/
theorem budget :
    polynomialRoot ≤ 300 ∧ 2 * polynomialRoot ≤ 616 ∧ 0 < longDecay ∧ 0 < unpairedDecay ∧
      1 / 33000 + 55 * sizeExponent + 23 * levelExponent + 1 / 1024 ≤ 2 / 5 ∧
        56 * (1 / 100000 : ℝ) + 23 * levelExponent + 1 / 24 ≤ 1 / 3 ∧ capExponent ≤ 1 / 100 ∧
      volumeExponent ≤ 1 / 100 ∧ (1 / 1200 : ℝ) * 4 ≤ polynomialExponent ∧
      (8 : ℝ) * polynomialExponent ≤ 1 ∧ 0 < deficitDecay :=
  ⟨polynomialRoot_le, two_polynomialRoot_le, longDecay_pos, unpairedDecay_pos, unpaired_budget,
    log_budget, capExponent_le, volumeExponent_le, cutoff_fourth_exponent, eight_exponent_le_one,
    deficitDecay_pos⟩

end EllipsoidFitting.Quantitative

end

/-! ## `polynomial_energy_margin` -/

section

/-! # Scalar margin for the dual certificate obtained by energy cancellation

The adjusted constant satisfies an exact square identity. The excess above
criticality in the calibrated dual factor pays for the trace and energy errors.
-/

open Filter Topology
namespace EllipsoidFitting.Quantitative.polynomialWitness

/-- The strict inequality used by the dual energy certificate. -/
theorem dual_energy_margin : ∀ᶠ d in atTop, ∀ e t : ℝ,
    e ≤ inverseDegreeCube polynomialDegree d / 10^7 →
    t ≤ inverseDegreeCube polynomialDegree d / 10^7 →
    let γ := polynomialWitness.aspectPlus d
    let C := polynomialWitness.constant d
    let A := polynomialWitness.mass d
    let c := polynomialWitness.dualFactor d
    let δ := inverseDegreeCube polynomialDegree d
    C^2*c*(1+2*(δ/10000)) < 1-dualRatio γ*(A-C^2)-3*e-8*t := by
  let P := polynomialWitness
  filter_upwards [P.eventually_scalar_parameters,P.slack_pos] with d hs hδ
  intro e t he ht
  let γ := P.aspectPlus d
  let C := P.constant d
  let A := P.mass d
  let c := P.dualFactor d
  let ρ := dualRatio γ
  let δ := inverseDegreeCube polynomialDegree d
  have hγ : 0 < γ := by linarith only [hs.2.2.1.1]
  have hγ1 : γ ≤ 3/4 := hs.2.2.1.2
  have hρ : 0 < ρ := hs.2.2.2.1
  have hρ3 : 1/3 ≤ ρ := by
    change 1/3 ≤ (1-γ)/γ
    rw [le_div_iff₀ hγ]
    linarith only [hγ1]
  have hC : 1/2 ≤ C := hs.2.2.2.2.2.2.1
  have hC2 : 1/4 ≤ C^2 := by
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hC 2]
  have hcrit : ρ*A ≤ 1 := hs.2.2.2.2.2.1
  have hgap : ρ*(1+δ/400) ≤ c := hs.2.2.2.2.2.2.2.2.1
  have hc : 1/3 ≤ c := by
    apply hρ3.trans (le_trans _ hgap)
    exact le_mul_of_one_le_right hρ.le (by change 0 < δ at hδ; linarith)
  have hB := mul_le_mul hC2 hc (by norm_num : (0:ℝ) ≤ 1/3) (sq_nonneg _)
  have hC0 : C≠0 := by linarith only [hC]
  have hmass := (eq_div_iff (pow_ne_zero 2 hC0)).mp (cR_sq hρ.le hcrit (C:=C))
  change c^2*C^2 = ρ*(1-ρ*(A-C^2)) at hmass
  have hfactor : 1-ρ*(A-C^2)=C^2*c*(c/ρ) := by
    field_simp [hρ.ne']
    linarith only [hmass]
  have hcρ : 1+δ/400 ≤ c/ρ := (le_div_iff₀ hρ).mpr (by linarith only [hgap])
  have hpay := mul_le_mul_of_nonneg_left hcρ (by linarith only [hB] : 0 ≤ C^2*c)
  change C^2*c*(1+2*(δ/10000)) < 1-ρ*(A-C^2)-3*e-8*t
  change e ≤ δ/10^7 at he
  change t ≤ δ/10^7 at ht
  change 0 < δ at hδ
  rw [hfactor]
  nlinarith only [hpay,mul_le_mul_of_nonneg_right hB hδ.le,he,ht,hδ]

end EllipsoidFitting.Quantitative.polynomialWitness

end
