import tighter.stretch_main_lemma
import tighter.small_ball_hybrid

/-!
# The Main Lemma for ridge coefficients `β ≥ d⁻²`

`tighter/stretch_main_lemma.lean` proves the hybrid leave-one-out scale moments (`MainLemmaHyp`)
for `β ≥ 1/d`. This file extends them to `β ≥ 1/d²`, with a constant still independent of `d`,
`n`, `β`, `γ` and the domain.

The restriction on `β` enters only on the exceptional event where the hybrid small ball fails.
There the comparison with `(I, 0)` gives `S ≤ 2 + Yᵢ/β`, so `S ≤ 2 + d²·Y` when `β ≥ d⁻²` (instead
of `2 + d·Y` when `β ≥ 1/d`). The squared contribution is then `3·d⁴·(ρ·E Y⁴ + P(bad)/ρ)` with
`ρ = exp(−q₀d/2)` and `P(bad) ≤ C_f·ρ²`, and `d⁴·exp(−q₀d/2) ≤ 4096/q₀⁴` keeps it bounded
(`pow4_mul_exp_half_le`). On the small-ball event the bound `S ≤ a₀ + a₁·Y` never involved `β`.
The resulting constant is `mainConst A c C_f (q₀²/16)`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology Real
open scoped ENNReal NNReal

namespace EllipsoidFitting.TighterWindow.Stretch

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Upper

/-- The Main Lemma moments `(H_M)` with `M₁ = M₂ = M̄`, for `β ≥ 1/d²` and `n ≥ d²/8`. -/
def MainLemmaHypSq (Mbar : ℝ) (d1 : ℕ) : Prop :=
  ∀ (d n : ℕ) (D : Set (SqMat d)) (B : SqMat d → ℝ) (β γ : ℝ),
    AdmissiblePair d D B → d1 ≤ d → (d : ℝ) ^ 2 / 8 ≤ n → 1 / (d : ℝ) ^ 2 ≤ β → 0 < γ →
      LOOScaleMoments d n D B β γ Mbar Mbar

/-- `x⁴·exp(−q x/2) ≤ 16/(q²/16)² = 4096/q⁴` for `x ≥ 0`. -/
theorem pow4_mul_exp_half_le {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 2) ^ 2 * exp (-(q * x / 2)) ≤ 16 / (q ^ 2 / 16) ^ 2 := by
  have h := sq_mul_exp_half_le (half_pos hq) hx
  have he : exp (-(q * x / 2)) = exp (-(q / 2 * x / 2)) * exp (-(q / 2 * x / 2)) := by
    rw [← exp_add]; congr 1; ring
  have h0 : 0 ≤ x ^ 2 * exp (-(q / 2 * x / 2)) := by positivity
  have hsq : (x ^ 2 * exp (-(q / 2 * x / 2))) ^ 2 ≤ (16 / (q / 2) ^ 2) ^ 2 :=
    pow_le_pow_left₀ h0 h 2
  have e1 : (x ^ 2) ^ 2 * exp (-(q * x / 2)) = (x ^ 2 * exp (-(q / 2 * x / 2))) ^ 2 := by
    rw [he]; ring
  have e2 : (16 / (q / 2) ^ 2) ^ 2 = 16 / (q ^ 2 / 16) ^ 2 := by
    field_simp; ring
  rw [e1, ← e2]; exact hsq

/-- **The Main Lemma for `β ≥ d⁻²`, from the hybrid small ball.** -/
theorem mainLemmaSq_of_smallBall {A c Cf q0 : ℝ} {dR : ℕ} (hA : 0 < A) (hc : 0 < c)
    (hCf : 0 ≤ Cf) (hq0 : 0 < q0) (hsb : HybridSmallBallHyp A c Cf q0 dR) :
    MainLemmaHypSq (mainConst A c Cf (q0 ^ 2 / 16)) (max dR 1) := by
  intro d n D B β γ hadm hdd hn hβd hγ p i sel hsel
  have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hdd
  have hdR : dR ≤ d := le_trans (le_max_left _ _) hdd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) hβd
  have hdβ : 1 ≤ (d : ℝ) ^ 2 * β := by rw [div_le_iff₀ hd2] at hβd; linarith
  have hn1 : 1 ≤ n := by have := i.2; omega
  have hn9 : (d : ℝ) ^ 2 / 9 ≤ n := by nlinarith
  set μ := hybridLaw d n p with hμ
  set bad := {Z : Fin n → SqMat d | ¬ SmallBallGoodAbsLOO A c Z i}
  set T := toMeasurable μ bad
  have hT : MeasurableSet T := measurableSet_toMeasurable μ bad
  have hbadT : bad ⊆ T := subset_toMeasurable μ bad
  set ρ := exp (-(q0 * d / 2))
  have hρ : 0 < ρ := exp_pos _
  have hρ2 : exp (-(q0 * d)) = ρ * ρ := by rw [← exp_add]; congr 1; ring
  have hμTr : μ.real T ≤ Cf * (ρ * ρ) := by
    have hμT : μ T ≤ ENNReal.ofReal (Cf * exp (-(q0 * d))) := by
      rw [measure_toMeasurable]; exact hsb d n hdR hn9 p i
    rw [← hρ2]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCf (exp_pos _).le) hμT
  have hT1 : μ.real T ≤ 1 := measureReal_le_one
  have hT0 : 0 ≤ μ.real T := measureReal_nonneg
  set a0 := A + 4 / c + 2
  set a1 := 2 / c + 1
  have ha1 : 0 ≤ a1 := by positivity
  set ind : (Fin n → SqMat d) → ℝ := T.indicator fun _ => (1 : ℝ)
  set g : (Fin n → SqMat d) → ℝ := fun Z => 3 * a0 ^ 2 + 3 * a1 ^ 2 * fullY Z ^ 2 + 24 * ind Z +
    3 * ((d : ℝ) ^ 2) ^ 2 * (ρ * fullY Z ^ 4 + ind Z / ρ)
  have hpt : ∀ Z, scaleS d (sel Z) ^ 2 ≤ g Z := by
    intro Z
    have hS := scaleS_nonneg (sel Z)
    have hY := fullY_nonneg Z
    have hAY := anchorY_le_fullY Z i
    have hAY0 := anchorY_nonneg Z i
    by_cases hZ : Z ∈ T
    · have hi : ind Z = 1 := Set.indicator_of_mem hZ _
      refine scale_sq_le (D := (d : ℝ) ^ 2) hS hY hρ (Or.inr hi) ?_
      rw [hi, one_mul]
      have h1 := scale_le_ridge hd1 hadm hβ hγ.le (hsel Z)
      have h2 : anchorY Z i / β ≤ (d : ℝ) ^ 2 * fullY Z := by
        rw [div_le_iff₀ hβ]
        calc anchorY Z i ≤ fullY Z := hAY
          _ = fullY Z * 1 := (mul_one _).symm
          _ ≤ fullY Z * ((d : ℝ) ^ 2 * β) := mul_le_mul_of_nonneg_left hdβ hY
          _ = (d : ℝ) ^ 2 * fullY Z * β := by ring
      have h3 : 0 ≤ a0 + a1 * fullY Z := by positivity
      linarith
    · have hi : ind Z = 0 := Set.indicator_of_notMem hZ _
      refine scale_sq_le (D := (d : ℝ) ^ 2) hS hY hρ (Or.inl hi) ?_
      rw [hi, zero_mul, add_zero]
      have hgood : SmallBallGoodAbsLOO A c Z i := by
        by_contra h; exact hZ (hbadT h)
      have h1 := scale_le_of_smallBall hd1 hadm hβ hγ.le hA hc (hsel Z) hgood
      have h2 : a1 * anchorY Z i ≤ a1 * fullY Z := mul_le_mul_of_nonneg_left hAY ha1
      linarith
  obtain ⟨hY4i, hY4⟩ := hybrid_fullY4 hd1 hn1 p
  have hY2i : Integrable (fun Z : Fin n → SqMat d => fullY Z ^ 2) μ := by
    have hdom : Integrable (fun Z : Fin n → SqMat d => fullY Z ^ 4 + 1) μ :=
      hY4i.add (integrable_const 1)
    refine hdom.mono' (measurable_fullY.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact sq_le_pow4_add_one _
  have hY2 : ∫ Z, fullY Z ^ 2 ∂μ ≤ 1 + K8 / 16 := by
    have hdom : Integrable (fun Z : Fin n → SqMat d => fullY Z ^ 4 + 1) μ :=
      hY4i.add (integrable_const 1)
    have h1 : ∫ Z, fullY Z ^ 2 ∂μ ≤ ∫ Z, (fullY Z ^ 4 + 1) ∂μ :=
      integral_mono hY2i hdom fun Z => sq_le_pow4_add_one _
    rw [integral_add hY4i (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
      mul_one] at h1
    linarith
  have hindi : Integrable ind μ := (integrable_const (1 : ℝ)).indicator hT
  have hindI : ∫ Z, ind Z ∂μ = μ.real T := integral_indicator_one hT
  have i11 : Integrable (fun Z => 3 * a0 ^ 2 + 3 * a1 ^ 2 * fullY Z ^ 2) μ :=
    (integrable_const _).add (hY2i.const_mul _)
  have i12 : Integrable (fun Z => 24 * ind Z) μ := hindi.const_mul _
  have i21 : Integrable (fun Z => ρ * fullY Z ^ 4 + ind Z / ρ) μ :=
    (hY4i.const_mul ρ).add (hindi.div_const ρ)
  have i1 : Integrable (fun Z => 3 * a0 ^ 2 + 3 * a1 ^ 2 * fullY Z ^ 2 + 24 * ind Z) μ :=
    i11.add i12
  have i2 : Integrable (fun Z => 3 * ((d : ℝ) ^ 2) ^ 2 * (ρ * fullY Z ^ 4 + ind Z / ρ)) μ :=
    i21.const_mul _
  have hgi : Integrable g μ := i1.add i2
  have hgI : ∫ Z, g Z ∂μ = 3 * a0 ^ 2 + 3 * a1 ^ 2 * ∫ Z, fullY Z ^ 2 ∂μ + 24 * μ.real T +
      3 * ((d : ℝ) ^ 2) ^ 2 * (ρ * ∫ Z, fullY Z ^ 4 ∂μ + μ.real T / ρ) := by
    simp only [g]
    rw [integral_add i1 i2, integral_add i11 i12, integral_add (integrable_const _)
      (hY2i.const_mul _), integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add (hY4i.const_mul ρ) (hindi.div_const ρ), integral_const_mul, integral_div,
      hindI]
  have hdρ : ((d : ℝ) ^ 2) ^ 2 * ρ ≤ 16 / (q0 ^ 2 / 16) ^ 2 := pow4_mul_exp_half_le hq0 hd0.le
  have hgB : ∫ Z, g Z ∂μ ≤ mainConst A c Cf (q0 ^ 2 / 16) - 1 := by
    rw [hgI]
    have := main_arith (a0 := a0) (q := q0 ^ 2 / 16) hY2 hY4 hT0 hT1 hμTr hρ (by positivity) hdρ ha1
      K8_pos.le hCf
    unfold mainConst
    linarith
  have hg0 : ∀ Z, 0 ≤ g Z := fun Z => (sq_nonneg _).trans (hpt Z)
  have hlg : ∫⁻ Z, ENNReal.ofReal (g Z) ∂μ = ENNReal.ofReal (∫ Z, g Z ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)).symm
  have hgi1 : Integrable (fun Z => 1 + g Z) μ := (integrable_const 1).add hgi
  have hlg1 : ∫⁻ Z, ENNReal.ofReal (1 + g Z) ∂μ = ENNReal.ofReal (∫ Z, (1 + g Z) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hgi1
      (Eventually.of_forall fun Z => by simp only [Pi.zero_apply]; linarith [hg0 Z])).symm
  have hint1 : ∫ Z, (1 + g Z) ∂μ = 1 + ∫ Z, g Z ∂μ := by
    rw [integral_add (integrable_const 1) hgi, integral_const, probReal_univ, smul_eq_mul, one_mul]
  constructor
  · calc ∫⁻ Z, ENNReal.ofReal (scaleS d (sel Z)) ∂μ ≤ ∫⁻ Z, ENNReal.ofReal (1 + g Z) ∂μ := by
          refine lintegral_mono fun Z => ENNReal.ofReal_le_ofReal ?_
          have h1 := le_one_add_sq (scaleS_nonneg (sel Z))
          have h2 := hpt Z
          linarith
      _ ≤ ENNReal.ofReal (mainConst A c Cf (q0 ^ 2 / 16)) := by
          rw [hlg1, hint1]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · calc ∫⁻ Z, ENNReal.ofReal (scaleS d (sel Z) ^ 2) ∂μ ≤ ∫⁻ Z, ENNReal.ofReal (g Z) ∂μ :=
          lintegral_mono fun Z => ENNReal.ofReal_le_ofReal (hpt Z)
      _ ≤ ENNReal.ofReal (mainConst A c Cf (q0 ^ 2 / 16)) := by
          rw [hlg]; exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The `β ≥ d⁻²` lemma contains the `β ≥ 1/d` one. -/
theorem MainLemmaHypSq.toMainLemmaHyp {Mbar : ℝ} {d1 : ℕ} (h : MainLemmaHypSq Mbar (max d1 1)) :
    MainLemmaHyp Mbar (max d1 1) := by
  intro d n D B β γ hadm hdd hn hβd hγ
  refine h d n D B β γ hadm hdd hn ?_ hγ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast le_trans (le_max_right _ _) hdd
  calc 1 / (d : ℝ) ^ 2 ≤ 1 / (d : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
    _ ≤ β := hβd

/-- **Unconditional form**: with the proved hybrid small ball, the leave-one-out scale moments are
bounded by an absolute constant for every `β ≥ d⁻²`, `γ > 0`, admissible domain and
`n ≥ d²/8`, once `d ≥ 10⁴`. -/
theorem mainLemmaSq_holds :
    MainLemmaHypSq (mainConst (10 ^ 14) (1 / 16384) 2 ((1 / 30000000) ^ 2 / 16)) (max 10000 1) :=
  mainLemmaSq_of_smallBall (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    Hybrid.hybridSmallBallHyp

end EllipsoidFitting.TighterWindow.Stretch
