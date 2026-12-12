import Mathlib
import tighter.features_regularity
import tighter.comparison_conditional

/-!
# Toward `KSRidgeSmallBall`: population small-ball bound, contraction, and reduction

For standard Gaussian `g ∼ stdGaussianPi d`, `W = quadFeature g = (g gᵀ − I)/√d` and
`Y = b − ⟨W, R⟩` with `R` Hermitian, `s² = frobRidge R + b²`:

* `memLp_frobPair_quadFeature`: `⟨W, R⟩ ∈ L⁴`.
* `abs_moment_lower`: if `E Y² = s²` and `E Y⁴ ≤ K s⁴`, then `E|Y| ≥ s / (2√(2K))`. This uses
  the pointwise bound `t² ≤ a t + t⁴/a²`, with no Hölder inequality.
* `population_smallBall`: `E|b − ⟨W, R⟩| ≥ √(frobRidge R + b²) / (2√240)`, from A06's
  `actual_feature_moments` and `actual_feature_F1`.
* `rademacher_contraction`: the Ledoux–Talagrand contraction principle for finite Rademacher
  averages, `∑_ε sup_τ (c τ + ∑ᵢ εᵢ φᵢ(tᵢ(τ))) ≤ ∑_ε sup_τ (c τ + ∑ᵢ εᵢ tᵢ(τ))` for 1-Lipschitz
  `φᵢ` and bounded `t, c`. This is the ingredient needed for the deviation bound.
* `ksRidgeSmallBall_of_deviation`: the deterministic reduction. On the event that the empirical
  `L¹` averages are uniformly within `a s` of their population values (`SmallBallDeviation`),
  A06's small-ball inequality holds with `c = 1/3840`.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

variable {d : ℕ}

/-! ### Integrability of the feature pairing -/

private instance holderTriple_884 : ENNReal.HolderTriple 8 8 4 := ⟨by
  have h8 : (8 : ℝ≥0∞) = ENNReal.ofReal 8 := by simp
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by simp
  rw [h8, h4, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

theorem memLp_coord_std {p : ℝ≥0∞} (hp : p ≠ ∞) (i : Fin d) :
    MemLp (fun g : Fin d → ℝ => g i) p (stdGaussianPi d) :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) p hp).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i)

theorem frobPair_quadFeature_expand (g : Fin d → ℝ) (R : SqMat d) :
    frobPair (quadFeature g) R =
      ∑ i, ∑ j, ((Real.sqrt d)⁻¹ * R i j) * (g i * g j) -
        ∑ i, ∑ j, ((Real.sqrt d)⁻¹ * R i j) * (1 : SqMat d) i j := by
  rw [frobPair_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [quadFeature, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul]
  ring

theorem memLp_frobPair_quadFeature (R : SqMat d) :
    MemLp (fun g : Fin d → ℝ => frobPair (quadFeature g) R) 4 (stdGaussianPi d) := by
  have hprod : ∀ i j : Fin d, MemLp (fun g : Fin d → ℝ => g i * g j) 4 (stdGaussianPi d) :=
    fun i j => (memLp_coord_std (p := 8) (by simp) i).mul (memLp_coord_std (p := 8) (by simp) j)
  have h1 : MemLp (fun g : Fin d → ℝ =>
      ∑ i, ∑ j, ((Real.sqrt d)⁻¹ * R i j) * (g i * g j)) 4 (stdGaussianPi d) :=
    memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => (hprod i j).const_mul _
  have h2 := h1.sub (memLp_const (∑ i, ∑ j, ((Real.sqrt d)⁻¹ * R i j) * (1 : SqMat d) i j))
  refine h2.congr_norm ?_ ?_ |>.mono_exponent le_rfl
  · exact h2.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun g => by
      simp only [Pi.sub_apply]; rw [frobPair_quadFeature_expand])
  · exact Filter.Eventually.of_forall fun g => by
      simp only [Pi.sub_apply]; rw [frobPair_quadFeature_expand]

/-! ### `L¹` lower bound from second and fourth moments -/

/-- If `E Y² = s²` and `E Y⁴ ≤ K s⁴` (`K > 0`, `s ≥ 0`), then `s / (2√(2K)) ≤ E|Y|`. -/
theorem abs_moment_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : MemLp Y 4 μ) {s K : ℝ} (hs : 0 ≤ s) (hK : 0 < K)
    (h2 : ∫ ω, Y ω ^ 2 ∂μ = s ^ 2) (h4 : ∫ ω, Y ω ^ 4 ∂μ ≤ K * s ^ 4) :
    s / (2 * Real.sqrt (2 * K)) ≤ ∫ ω, |Y ω| ∂μ := by
  have hE0 : 0 ≤ ∫ ω, |Y ω| ∂μ := integral_nonneg fun _ => abs_nonneg _
  rcases hs.eq_or_lt with rfl | hs0
  · simpa using hE0
  have hK2 : 0 < Real.sqrt (2 * K) := Real.sqrt_pos.mpr (by linarith)
  set a := Real.sqrt (2 * K) * s with ha
  have ha0 : 0 < a := mul_pos hK2 hs0
  have hY1 : Integrable (fun ω => |Y ω|) μ := (hY.integrable (by norm_num)).abs
  have hY4 : Integrable (fun ω => Y ω ^ 4) μ := by
    have := hY.integrable_norm_pow (p := 4) (by norm_num)
    exact this.congr (Filter.Eventually.of_forall fun ω => by
      show ‖Y ω‖ ^ 4 = Y ω ^ 4
      rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)])
  have hY2 : Integrable (fun ω => Y ω ^ 2) μ := by
    have := (hY.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
    exact this
  have hpt : ∀ ω, Y ω ^ 2 ≤ a * |Y ω| + Y ω ^ 4 / a ^ 2 := by
    intro ω
    have ht := abs_nonneg (Y ω)
    have e2 : Y ω ^ 2 = |Y ω| ^ 2 := (sq_abs _).symm
    have e4 : Y ω ^ 4 = |Y ω| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [e2, e4]
    rcases le_or_gt (|Y ω|) a with h | h
    · have : |Y ω| ^ 2 ≤ a * |Y ω| := by nlinarith
      have : 0 ≤ |Y ω| ^ 4 / a ^ 2 := by positivity
      linarith
    · have : |Y ω| ^ 2 ≤ |Y ω| ^ 4 / a ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have : a ^ 2 ≤ |Y ω| ^ 2 := by nlinarith
        nlinarith
      have : 0 ≤ a * |Y ω| := by positivity
      linarith
  have hsum : Integrable (fun ω => a * |Y ω| + Y ω ^ 4 / a ^ 2) μ :=
    (hY1.const_mul a).add (hY4.div_const (a ^ 2))
  have hint := integral_mono hY2 hsum hpt
  rw [integral_add (f := fun ω => a * |Y ω|) (g := fun ω => Y ω ^ 4 / a ^ 2)
    (hY1.const_mul a) (hY4.div_const _), integral_const_mul, integral_div, h2] at hint
  have hK4 : (∫ ω, Y ω ^ 4 ∂μ) / a ^ 2 ≤ s ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity), ha, mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  have key : s ^ 2 / 2 ≤ a * ∫ ω, |Y ω| ∂μ := by linarith
  rw [div_le_iff₀ (by positivity)]
  rw [ha] at key
  nlinarith

/-- **Population small ball.** For Hermitian `R` and real `b`,
`E|b − ⟨W, R⟩| ≥ √(frobRidge R + b²) / (2√240)` under the standard Gaussian. -/
theorem population_smallBall (hd : 0 < d) {R : SqMat d} (hR : R.IsHermitian) (b : ℝ) :
    Real.sqrt (frobRidge R + b ^ 2) / (2 * Real.sqrt (2 * 120)) ≤
      ∫ g, |b - frobPair (quadFeature g) R| ∂stdGaussianPi d := by
  obtain ⟨X, hXdef⟩ : ∃ X : (Fin d → ℝ) → ℝ, X = fun g => frobPair (quadFeature g) R :=
    ⟨_, rfl⟩
  have hX : MemLp X 4 (stdGaussianPi d) := hXdef ▸ memLp_frobPair_quadFeature (d := d) R
  obtain ⟨m1, m2⟩ := actual_feature_moments hd hR
  have m4 := actual_feature_F1 hd R
  obtain ⟨F, hFdef⟩ : ∃ F, F = frobRidge R := ⟨_, rfl⟩
  have m1' : ∫ g, X g ∂stdGaussianPi d = 0 := by rw [hXdef]; exact m1
  have m2' : ∫ g, X g ^ 2 ∂stdGaussianPi d = F := by rw [hXdef, hFdef]; exact m2
  have m4' : ∫ g, X g ^ 4 ∂stdGaussianPi d ≤ 15 * F ^ 2 := by
    rw [hXdef, hFdef]; exact m4
  have hF0 : 0 ≤ F := hFdef ▸ frobRidge_nonneg R
  have hY : MemLp (fun g => b - X g) 4 (stdGaussianPi d) := (memLp_const b).sub hX
  have hX1 : Integrable X (stdGaussianPi d) := hX.integrable (by norm_num)
  have hX2 : Integrable (fun g => X g ^ 2) (stdGaussianPi d) :=
    (hX.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have hX4 : Integrable (fun g => X g ^ 4) (stdGaussianPi d) := by
    have := hX.integrable_norm_pow (p := 4) (by norm_num)
    exact this.congr (Filter.Eventually.of_forall fun g => by
      show ‖X g‖ ^ 4 = X g ^ 4
      rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)])
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (F + b ^ 2) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = F + b ^ 2 := by rw [hsdef]; exact Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := by rw [hsdef]; exact Real.sqrt_nonneg _
  have h2 : ∫ g, (b - X g) ^ 2 ∂stdGaussianPi d = s ^ 2 := by
    have e : (fun g => (b - X g) ^ 2) = fun g => (b ^ 2 - 2 * b * X g) + X g ^ 2 := by
      funext g; ring
    have hc : Integrable (fun _ : Fin d → ℝ => b ^ 2) (stdGaussianPi d) := integrable_const _
    have hm : Integrable (fun g => 2 * b * X g) (stdGaussianPi d) := hX1.const_mul _
    have hA : Integrable (fun g => b ^ 2 - 2 * b * X g) (stdGaussianPi d) := hc.sub hm
    have i1 : ∫ g, ((b ^ 2 - 2 * b * X g) + X g ^ 2) ∂stdGaussianPi d =
        (∫ g, (b ^ 2 - 2 * b * X g) ∂stdGaussianPi d) + ∫ g, X g ^ 2 ∂stdGaussianPi d :=
      integral_add hA hX2
    have i2 : ∫ g, (b ^ 2 - 2 * b * X g) ∂stdGaussianPi d =
        (∫ _g : Fin d → ℝ, b ^ 2 ∂stdGaussianPi d) - ∫ g, 2 * b * X g ∂stdGaussianPi d :=
      integral_sub hc hm
    have i3 : ∫ g, 2 * b * X g ∂stdGaussianPi d = 2 * b * ∫ g, X g ∂stdGaussianPi d :=
      integral_const_mul _ _
    have i4 : ∫ _g : Fin d → ℝ, b ^ 2 ∂stdGaussianPi d = b ^ 2 := by simp
    rw [e, i1, i2, i3, i4, m1', m2', hs2]
    ring
  have hYi : Integrable (fun g => (b - X g) ^ 4) (stdGaussianPi d) := by
    have := hY.integrable_norm_pow (p := 4) (by norm_num)
    exact this.congr (Filter.Eventually.of_forall fun g => by
      show ‖b - X g‖ ^ 4 = (b - X g) ^ 4
      rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)])
  have h4 : ∫ g, (b - X g) ^ 4 ∂stdGaussianPi d ≤ 120 * s ^ 4 := by
    have hpt : ∀ g, (b - X g) ^ 4 ≤ 8 * b ^ 4 + 8 * X g ^ 4 := fun g => by
      have h1 : (b - X g) ^ 2 ≤ 2 * b ^ 2 + 2 * X g ^ 2 := by nlinarith [sq_nonneg (b + X g)]
      have h2 : (b - X g) ^ 4 = ((b - X g) ^ 2) ^ 2 := by ring
      rw [h2]
      calc ((b - X g) ^ 2) ^ 2 ≤ (2 * b ^ 2 + 2 * X g ^ 2) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ ≤ 8 * b ^ 4 + 8 * X g ^ 4 := by nlinarith [sq_nonneg (b ^ 2 - X g ^ 2)]
    have hrhs : Integrable (fun g => 8 * b ^ 4 + 8 * X g ^ 4) (stdGaussianPi d) :=
      (integrable_const _).add (hX4.const_mul 8)
    have hm := integral_mono hYi hrhs hpt
    rw [integral_add (f := fun _ => 8 * b ^ 4) (g := fun g => 8 * X g ^ 4)
      (integrable_const _) (hX4.const_mul 8), integral_const_mul] at hm
    simp only [integral_const, probReal_univ, one_smul] at hm
    have i8 : ∫ g, 8 * X g ^ 4 ∂stdGaussianPi d = 8 * ∫ g, X g ^ 4 ∂stdGaussianPi d :=
      integral_const_mul _ _
    rw [i8] at hm
    have hs4 : s ^ 4 = (F + b ^ 2) ^ 2 := by rw [← hs2]; ring
    rw [hs4]
    nlinarith [sq_nonneg F, sq_nonneg b, mul_nonneg hF0 (sq_nonneg b), m4']
  have key := abs_moment_lower hY hs0 (by norm_num : (0 : ℝ) < 120) h2 h4
  rw [hsdef, hFdef] at key
  rw [hXdef] at key
  exact key

/-! ### Rademacher contraction principle (finite sign averages) -/

/-- The sign of a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

private theorem bdd_of_abs_le {T : Type*} {f : T → ℝ} {M : ℝ} (h : ∀ τ, |f τ| ≤ M) :
    BddAbove (Set.range f) :=
  ⟨M, by rintro _ ⟨τ, rfl⟩; exact (le_abs_self _).trans (h τ)⟩

/-- One coordinate of the contraction principle. -/
theorem contraction_step {T : Type*} [Nonempty T] (A x : T → ℝ) (φ : ℝ → ℝ)
    (hφ : ∀ u v, |φ u - φ v| ≤ |u - v|) {MA Mx : ℝ} (hA : ∀ τ, |A τ| ≤ MA)
    (hx : ∀ τ, |x τ| ≤ Mx) :
    (⨆ τ, (A τ + φ (x τ))) + (⨆ τ, (A τ - φ (x τ))) ≤
      (⨆ τ, (A τ + x τ)) + (⨆ τ, (A τ - x τ)) := by
  have hφb : ∀ τ, |φ (x τ)| ≤ |φ 0| + Mx := fun τ => by
    have := hφ (x τ) 0
    have h1 : |φ (x τ)| ≤ |φ (x τ) - φ 0| + |φ 0| := by
      have := abs_add_le (φ (x τ) - φ 0) (φ 0); simpa using this
    rw [sub_zero] at this
    linarith [hx τ]
  have b1 : BddAbove (Set.range fun τ => A τ + x τ) :=
    bdd_of_abs_le (M := MA + Mx) fun τ => (abs_add_le _ _).trans (add_le_add (hA τ) (hx τ))
  have b2 : BddAbove (Set.range fun τ => A τ - x τ) :=
    bdd_of_abs_le (M := MA + Mx) fun τ => (abs_sub _ _).trans (add_le_add (hA τ) (hx τ))
  have key : ∀ τ τ', (A τ + φ (x τ)) + (A τ' - φ (x τ')) ≤
      (⨆ τ, (A τ + x τ)) + (⨆ τ, (A τ - x τ)) := by
    intro τ τ'
    have hl := hφ (x τ) (x τ')
    rcases le_total (x τ') (x τ) with h | h
    · rw [abs_of_nonneg (by linarith : 0 ≤ x τ - x τ')] at hl
      have e1 := le_ciSup b1 τ
      have e2 := le_ciSup b2 τ'
      have := (abs_le.mp hl).2
      linarith
    · rw [abs_of_nonpos (by linarith : x τ - x τ' ≤ 0)] at hl
      have e1 := le_ciSup b1 τ'
      have e2 := le_ciSup b2 τ
      have := (abs_le.mp hl).2
      linarith
  have b4 : BddAbove (Set.range fun τ => A τ - φ (x τ)) :=
    bdd_of_abs_le (M := MA + (|φ 0| + Mx)) fun τ =>
      (abs_sub _ _).trans (add_le_add (hA τ) (hφb τ))
  have h1 : ∀ τ, A τ + φ (x τ) ≤
      (⨆ τ, (A τ + x τ)) + (⨆ τ, (A τ - x τ)) - ⨆ τ, (A τ - φ (x τ)) := by
    intro τ
    have : (⨆ τ', (A τ' - φ (x τ'))) ≤
        (⨆ τ, (A τ + x τ)) + (⨆ τ, (A τ - x τ)) - (A τ + φ (x τ)) :=
      ciSup_le fun τ' => by linarith [key τ τ']
    linarith
  have := ciSup_le h1
  linarith

/-- **Contraction principle** (Ledoux–Talagrand), finite Rademacher averages, with offset:
for bounded `t : T → Fin n → ℝ`, bounded `c : T → ℝ`, and 1-Lipschitz `φᵢ`,
`∑_ε sup_τ (c τ + ∑ᵢ εᵢ φᵢ(t τ i)) ≤ ∑_ε sup_τ (c τ + ∑ᵢ εᵢ t τ i)`. -/
theorem rademacher_contraction : ∀ (n : ℕ) {T : Type*} [Nonempty T] (t : T → Fin n → ℝ)
    (c : T → ℝ) (φ : Fin n → ℝ → ℝ) (_hφ : ∀ i u v, |φ i u - φ i v| ≤ |u - v|)
    {M Mc : ℝ} (_ht : ∀ τ i, |t τ i| ≤ M) (_hc : ∀ τ, |c τ| ≤ Mc),
    ∑ ε : Fin n → Bool, (⨆ τ, (c τ + ∑ i, sgn (ε i) * φ i (t τ i))) ≤
      ∑ ε : Fin n → Bool, (⨆ τ, (c τ + ∑ i, sgn (ε i) * t τ i))
  | 0, T, _, t, c, φ, _, M, Mc, _, _ => by simp
  | n + 1, T, _, t, c, φ, hφ, M, Mc, ht, hc => by
    -- bounds for φ
    have hφb : ∀ i τ, |φ i (t τ i)| ≤ |φ i 0| + M := fun i τ => by
      have := hφ i (t τ i) 0
      have h1 : |φ i (t τ i)| ≤ |φ i (t τ i) - φ i 0| + |φ i 0| := by
        have := abs_add_le (φ i (t τ i) - φ i 0) (φ i 0); simpa using this
      rw [sub_zero] at this
      linarith [ht τ i]
    set Mφ := ∑ i, (|φ i 0| + M)
    have hMφ : ∀ i, |φ i 0| + M ≤ Mφ := fun i =>
      Finset.single_le_sum (f := fun i => |φ i 0| + M)
        (fun j _ => add_nonneg (abs_nonneg _) ((abs_nonneg _).trans (ht (Classical.arbitrary T) j)))
        (Finset.mem_univ i)
    have hsumφ : ∀ (ε : Fin n → Bool) τ,
        |∑ i : Fin n, sgn (ε i) * φ i.succ (t τ i.succ)| ≤ Mφ := by
      intro ε τ
      calc |∑ i : Fin n, sgn (ε i) * φ i.succ (t τ i.succ)|
          ≤ ∑ i : Fin n, |sgn (ε i) * φ i.succ (t τ i.succ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, (|φ i.succ 0| + M) := Finset.sum_le_sum fun i _ => by
            rw [abs_mul, abs_sgn, one_mul]; exact hφb _ _
        _ ≤ Mφ := by
            rw [show Mφ = ∑ i : Fin (n + 1), (|φ i 0| + M) from rfl, Fin.sum_univ_succ]
            have : 0 ≤ |φ 0 0| + M := add_nonneg (abs_nonneg _)
              ((abs_nonneg _).trans (ht (Classical.arbitrary T) 0))
            linarith
    have hsumt : ∀ (ε : Fin n → Bool) τ, |∑ i : Fin n, sgn (ε i) * t τ i.succ| ≤ n * M := by
      intro ε τ
      calc |∑ i : Fin n, sgn (ε i) * t τ i.succ| ≤ ∑ i : Fin n, |sgn (ε i) * t τ i.succ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ => by
            rw [abs_mul, abs_sgn, one_mul]; exact ht _ _
        _ = n * M := by simp
    -- split the sign vector
    have hsplit : ∀ F : (Fin (n + 1) → Bool) → ℝ,
        ∑ ε, F ε = ∑ ε' : Fin n → Bool, (F (Fin.cons true ε') + F (Fin.cons false ε')) := by
      intro F
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool, ← Finset.sum_add_distrib]
      rfl
    rw [hsplit, hsplit]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    -- Step A: apply the induction hypothesis to the inner coordinates
    have stepA : ∀ e0 : Bool,
        ∑ ε' : Fin n → Bool, (⨆ τ, (c τ + (sgn e0 * φ 0 (t τ 0) +
          ∑ i : Fin n, sgn (ε' i) * φ i.succ (t τ i.succ)))) ≤
        ∑ ε' : Fin n → Bool, (⨆ τ, (c τ + (sgn e0 * φ 0 (t τ 0) +
          ∑ i : Fin n, sgn (ε' i) * t τ i.succ))) := by
      intro e0
      have := rademacher_contraction n (fun τ i => t τ i.succ)
        (fun τ => c τ + sgn e0 * φ 0 (t τ 0)) (fun i => φ i.succ) (fun i => hφ i.succ)
        (M := M) (Mc := Mc + (|φ 0 0| + M)) (fun τ i => ht τ i.succ) (fun τ => by
          refine (abs_add_le _ _).trans (add_le_add (hc τ) ?_)
          rw [abs_mul, abs_sgn, one_mul]; exact hφb 0 τ)
      simpa only [add_assoc] using this
    -- Step B: the one-coordinate contraction
    have stepB : ∀ ε' : Fin n → Bool,
        (⨆ τ, (c τ + (sgn true * φ 0 (t τ 0) + ∑ i : Fin n, sgn (ε' i) * t τ i.succ))) +
          (⨆ τ, (c τ + (sgn false * φ 0 (t τ 0) + ∑ i : Fin n, sgn (ε' i) * t τ i.succ))) ≤
        (⨆ τ, (c τ + (sgn true * t τ 0 + ∑ i : Fin n, sgn (ε' i) * t τ i.succ))) +
          (⨆ τ, (c τ + (sgn false * t τ 0 + ∑ i : Fin n, sgn (ε' i) * t τ i.succ))) := by
      intro ε'
      have := contraction_step (fun τ => c τ + ∑ i : Fin n, sgn (ε' i) * t τ i.succ)
        (fun τ => t τ 0) (φ 0) (hφ 0) (MA := Mc + n * M) (Mx := M)
        (fun τ => (abs_add_le _ _).trans (add_le_add (hc τ) (hsumt ε' τ))) (fun τ => ht τ 0)
      have e1 : ∀ τ, c τ + (sgn true * φ 0 (t τ 0) + ∑ i : Fin n, sgn (ε' i) * t τ i.succ) =
          (c τ + ∑ i : Fin n, sgn (ε' i) * t τ i.succ) + φ 0 (t τ 0) := fun τ => by
        simp [sgn]; ring
      have e2 : ∀ τ, c τ + (sgn false * φ 0 (t τ 0) + ∑ i : Fin n, sgn (ε' i) * t τ i.succ) =
          (c τ + ∑ i : Fin n, sgn (ε' i) * t τ i.succ) - φ 0 (t τ 0) := fun τ => by
        simp [sgn]; ring
      have e3 : ∀ τ, c τ + (sgn true * t τ 0 + ∑ i : Fin n, sgn (ε' i) * t τ i.succ) =
          (c τ + ∑ i : Fin n, sgn (ε' i) * t τ i.succ) + t τ 0 := fun τ => by
        simp [sgn]; ring
      have e4 : ∀ τ, c τ + (sgn false * t τ 0 + ∑ i : Fin n, sgn (ε' i) * t τ i.succ) =
          (c τ + ∑ i : Fin n, sgn (ε' i) * t τ i.succ) - t τ 0 := fun τ => by
        simp [sgn]; ring
      simp_rw [e1, e2, e3, e4]
      exact this
    calc ∑ ε' : Fin n → Bool,
          ((⨆ τ, (c τ + (sgn true * φ 0 (t τ 0) +
            ∑ i : Fin n, sgn (ε' i) * φ i.succ (t τ i.succ)))) +
          (⨆ τ, (c τ + (sgn false * φ 0 (t τ 0) +
            ∑ i : Fin n, sgn (ε' i) * φ i.succ (t τ i.succ)))))
        ≤ ∑ ε' : Fin n → Bool,
          ((⨆ τ, (c τ + (sgn true * φ 0 (t τ 0) + ∑ i : Fin n, sgn (ε' i) * t τ i.succ))) +
          (⨆ τ, (c τ + (sgn false * φ 0 (t τ 0) + ∑ i : Fin n, sgn (ε' i) * t τ i.succ)))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          exact add_le_add (stepA true) (stepA false)
      _ ≤ _ := Finset.sum_le_sum fun ε' _ => stepB ε'

/-! ### Deterministic reduction to a uniform `L¹` deviation event -/

/-- The population `L¹` value `m(R, b) = E|b − ⟨W(g), R⟩|`, `g ∼ N(0, I_d)`. -/
noncomputable def popL1 (R : SqMat d) (b : ℝ) : ℝ :=
  ∫ g, |b - frobPair (quadFeature g) R| ∂stdGaussianPi d

/-- **Named hypothesis (uniform `L¹` deviation, Koltchinskii–Mendelson empirical-process part).**
Outside an event of probability `≤ p`, for every `R ∈ D` and `b` with `T ≤ frobRidge R + b²`,
the empirical average `(1/n) ∑ᵢ |b − ⟨W(gᵢ), R⟩|` is at least `m(R,b) − a √(frobRidge R + b²)`. -/
def SmallBallDeviation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (D : Set (SqMat d)) (g : Ω → Fin n → Fin d → ℝ) (a T : ℝ) (p : ℝ≥0∞) : Prop :=
  μ {ω | ¬ ∀ R ∈ D, ∀ b, T ≤ frobRidge R + b ^ 2 →
    popL1 R b - a * Real.sqrt (frobRidge R + b ^ 2) ≤
      (1 / n) * ∑ i, |b - frobPair (quadFeature (g ω i)) R|} ≤ p

/-- Cauchy–Schwarz for averages: `((1/n) ∑ |yᵢ|)² ≤ (1/n) ∑ yᵢ²`. -/
theorem sq_mean_abs_le {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    ((1 / n) * ∑ i, |y i|) ^ 2 ≤ (1 / n) * ∑ i, y i ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |y i|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h
  calc ((1 / n) * ∑ i, |y i|) ^ 2 = (1 / (n : ℝ)) ^ 2 * (∑ i, |y i|) ^ 2 := by ring
    _ ≤ (1 / (n : ℝ)) ^ 2 * (n * ∑ i, y i ^ 2) := by gcongr
    _ = (1 / n) * ∑ i, y i ^ 2 := by field_simp

/-- **Reduction.** The uniform `L¹` deviation event with `a = 1/(4√240)` implies A06's
small-ball event on `psdTraceSet d` with `c = 1/3840`, for any threshold `T` and failure bound
`p`. -/
theorem ksRidgeSmallBall_of_deviation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (hd : 0 < d) (hn : 0 < n) (g : Ω → Fin n → Fin d → ℝ) {T : ℝ} {p : ℝ≥0∞}
    (hdev : SmallBallDeviation μ (psdTraceSet d) g (1 / (4 * Real.sqrt 240)) T p) :
    KSRidgeSmallBall μ (psdTraceSet d) (fun ω i => quadFeature (g ω i)) (1 / 3840) T p := by
  refine le_trans (measure_mono ?_) hdev
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro hgood
  apply hω
  intro R hR b hT
  have h1 := hgood R hR b hT
  set s := Real.sqrt (frobRidge R + b ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hpop := population_smallBall hd hR.1.isHermitian b
  have h240 : Real.sqrt (2 * 120) = Real.sqrt 240 := by norm_num
  rw [h240] at hpop
  have hsq : 0 < Real.sqrt 240 := by positivity
  have hmean : (1 / (4 * Real.sqrt 240)) * s ≤ (1 / n) * ∑ i, |b - frobPair (quadFeature (g ω i)) R| := by
    have : s / (2 * Real.sqrt 240) = 2 * ((1 / (4 * Real.sqrt 240)) * s) := by
      field_simp; ring
    unfold popL1 at h1
    linarith
  have hCS := sq_mean_abs_le hn (fun i => b - frobPair (quadFeature (g ω i)) R)
  have hsq240 : Real.sqrt 240 ^ 2 = 240 := Real.sq_sqrt (by norm_num)
  have hs2 : s ^ 2 = frobRidge R + b ^ 2 := Real.sq_sqrt (by
    have := frobRidge_nonneg R; positivity)
  have hm0 : 0 ≤ (1 / (4 * Real.sqrt 240)) * s := by positivity
  have hsqm := pow_le_pow_left₀ hm0 hmean 2
  have hc : ((1 / (4 * Real.sqrt 240)) * s) ^ 2 = 1 / 3840 * (frobRidge R + b ^ 2) := by
    rw [mul_pow, div_pow, mul_pow, hsq240, hs2]; norm_num
  rw [hc] at hsqm
  exact hsqm.trans hCS

/-- The same for A02's repository-sample array `wArr v = (quadFeature (√d vᵢ))ᵢ`. -/
theorem ksRidgeSmallBall_wArr_of_deviation {n : ℕ} (hd : 0 < d) (hn : 0 < n) {T : ℝ}
    {p : ℝ≥0∞}
    (hdev : SmallBallDeviation (gaussianSample d n) (psdTraceSet d)
      (fun v i => Real.sqrt d • v i) (1 / (4 * Real.sqrt 240)) T p) :
    KSRidgeSmallBall (gaussianSample d n) (psdTraceSet d)
      (fun v i => quadFeature (Real.sqrt d • v i)) (1 / 3840) T p :=
  ksRidgeSmallBall_of_deviation hd hn _ hdev

end EllipsoidFitting.TighterWindow
