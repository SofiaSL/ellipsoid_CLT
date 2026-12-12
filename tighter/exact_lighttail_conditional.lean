import Mathlib
import tighter.exact_lighttail
import tighter.lower_final4

/-!
# KS Proposition 3.4 from the fixed-pair small-ball bound (worker A11)

**Conditional module.** `KSLightTailHyp m` (tighter/lower_exactifier.lean) is derived from

* `KSUpperHyp m` (KS Proposition 3.1 (45); already a named hypothesis of the lower chain), and
* `KSFixedPairHyp m` — KS (61): for every upper-bound constant `Cu` there are `K, γ, τ > 0` such
  that, for every `C0 > 0`, some good events `G_d` (KS `G_∘`, Corollary 3.13) have
  `P(G_dᶜ) → 0` and, for each fixed admissible pair (support `|I| ≤ C0 d log d`, head `h`
  supported on `I`, unit `K`-light tail `t` supported off `I`),
  `P(G_d ∩ {‖L*(h+t)‖_* ≤ 2γd}) ≤ e^{-τ d²} (1 + 4Cu/γ)^{-m}`.

Everything else of KS Section 3.5 (the `ℓ₂` tail net, the `ℓ₁` head net, the support count,
the norm event `max ‖xᵢ‖² ≤ 2d`, the perturbation argument and the union bound, with the
explicit count `exp(O(d log² d))`) is proved, in tighter/exact_lighttail.lean and here.

`lower_tendsto_one_final4_lighttail` is A03's `lower_tendsto_one_final4` with `KSLightTailHyp`
replaced by `KSFixedPairHyp`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-- **Hypothesis (KS (61), fixed-pair small ball on the good event).** -/
def KSFixedPairHyp (m : ℕ → ℕ) : Prop :=
  ∀ Cu : ℝ, 0 < Cu → ∃ K γ τ : ℝ, 0 < K ∧ 0 < γ ∧ 0 < τ ∧ ∀ C0 : ℝ, 0 < C0 →
    ∃ G : (d : ℕ) → Set (Fin (m d) → Fin d → ℝ),
      Tendsto (fun d => stdGaussianSample d (m d) (G d)ᶜ) atTop (𝓝 0) ∧
      ∀ᶠ d : ℕ in atTop, ∀ I : Finset (Fin (m d)), (I.card : ℝ) ≤ C0 * d * Real.log d →
        ∀ h t : Fin (m d) → ℝ, (∀ i, i ∉ I → h i = 0) → (∀ i, i ∈ I → t i = 0) →
          IsLight K d t → sqSum t = 1 →
          stdGaussianSample d (m d) (G d ∩ {v | NucLe (adjMap v (h + t)) (2 * γ * d)}) ≤
            ENNReal.ofReal (Real.exp (-(τ * d ^ 2)) / (1 + 4 * Cu / γ) ^ (m d))

/-! ### Rates -/

theorem tendsto_normBad_rate (m : ℕ → ℕ) (hm : ∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤ (d : ℝ) ^ 2) :
    Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ NormGood v}) atTop (𝓝 0) := by
  have hexp : Tendsto (fun d : ℕ => 128 * (((d : ℝ) / 8) ^ 2 * Real.exp (-((d : ℝ) / 8))))
      atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 8))).const_mul 128
  have hr := ENNReal.tendsto_ofReal hexp
  rw [ENNReal.ofReal_zero] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm] with d hmd
  refine normBad_le.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have e : 128 * (((d : ℝ) / 8) ^ 2 * Real.exp (-((d : ℝ) / 8))) =
      (d : ℝ) ^ 2 * (2 * Real.exp (-((d : ℝ) / 8))) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hmd (by positivity)

/-- The union-bound count `(k+1)(m+1)^k(2N+1)^k e^{-τd²}`, `k = ⌊C0 d log d⌋`, tends to `0`. -/
theorem tendsto_lightTail_count {γ C0 τ : ℝ} (hγ : 0 < γ) (hC0 : 0 < C0) (hτ : 0 < τ)
    (m : ℕ → ℕ) (hm : ∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤ (d : ℝ) ^ 2) :
    Tendsto (fun d : ℕ => ((⌊C0 * d * Real.log d⌋₊ : ℝ) + 1) *
      ((m d : ℝ) + 1) ^ ⌊C0 * d * Real.log d⌋₊ *
      (2 * (headN γ C0 d : ℝ) + 1) ^ ⌊C0 * d * Real.log d⌋₊ * Real.exp (-(τ * d ^ 2)))
      atTop (𝓝 0) := by
  set A : ℝ := 6 * (C0 + 1) / γ + 1 with hA
  have hA1 : 1 ≤ A := by have : 0 ≤ 6 * (C0 + 1) / γ := by positivity
                         linarith
  set L1 : ℝ := Real.log (2 * (2 * A + 1)) with hL1
  have hL10 : 0 ≤ L1 := Real.log_nonneg (by linarith)
  set B : ℝ := 1 + L1
  have hB : 0 < B := by positivity
  have hlog := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    tendsto_natCast_atTop_atTop).eventually_le_const
      (show (0 : ℝ) < τ / (2 * (C0 * (B + 5))) by positivity)
  have hlin : Tendsto (fun d : ℕ => Real.exp (-(τ / 2) * d)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin
    (Eventually.of_forall fun d => by positivity) ?_
  filter_upwards [hm, hlog, eventually_ge_atTop 3] with d hmd hld hd3
  simp only [Function.comp_apply, one_mul, add_zero] at hld
  have hd3r : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hl1 : 1 ≤ Real.log d := one_le_log_of_three_le hd3r
  have hld' : Real.log d ≤ d := by have := Real.log_le_sub_one_of_pos hd0; linarith
  set k := ⌊C0 * d * Real.log d⌋₊
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk : (k : ℝ) ≤ C0 * d * Real.log d := Nat.floor_le (by positivity)
  have hk2 : (k : ℝ) + 1 ≤ (C0 + 1) * d ^ 2 := by
    have : C0 * d * Real.log d ≤ C0 * d ^ 2 := by
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hld' (by positivity)
    nlinarith
  -- the head grid parameter
  have hH : (headN γ C0 d : ℝ) ≤ A * d ^ 3 := by
    unfold headN
    set X := (d : ℝ) ^ (2 / 3 : ℝ) * (k + 1) / (γ * Real.sqrt d / 6)
    have hX0 : 0 ≤ X := by positivity
    have hc := Nat.ceil_lt_add_one hX0
    have h23 : (d : ℝ) ^ (2 / 3 : ℝ) ≤ d := by
      have := Real.rpow_le_rpow_of_exponent_le hd1 (show (2 / 3 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have hs1 : 1 ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; exact hd1
    have hX : X ≤ 6 * (C0 + 1) / γ * d ^ 3 := by
      simp only [X]
      rw [div_le_iff₀ (by positivity)]
      have e : 6 * (C0 + 1) / γ * (d : ℝ) ^ 3 * (γ * Real.sqrt d / 6) =
          (C0 + 1) * d ^ 2 * d * Real.sqrt d := by field_simp
      rw [e]
      have h1 : (d : ℝ) ^ (2 / 3 : ℝ) * (k + 1) ≤ d * ((C0 + 1) * d ^ 2) :=
        mul_le_mul h23 hk2 (by positivity) hd0.le
      have h2 : d * ((C0 + 1) * d ^ 2) ≤ (C0 + 1) * d ^ 2 * d * Real.sqrt d := by
        have : 0 ≤ d * ((C0 + 1) * d ^ 2) := by positivity
        nlinarith
      linarith
    have hd3' : (1 : ℝ) ≤ d ^ 3 := one_le_pow₀ hd1
    calc ((⌈X⌉₊ : ℕ) : ℝ) ≤ X + 1 := hc.le
      _ ≤ 6 * (C0 + 1) / γ * d ^ 3 + d ^ 3 := by linarith
      _ = A * d ^ 3 := by rw [hA]; ring
  -- the product
  have hP1 : (k : ℝ) + 1 ≤ Real.exp k := by linarith [Real.add_one_le_exp (k : ℝ)]
  have hP2 : ((m d : ℝ) + 1) ^ k ≤ (2 * d ^ 2) ^ k :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) k
  have hP3 : (2 * (headN γ C0 d : ℝ) + 1) ^ k ≤ ((2 * A + 1) * d ^ 3) ^ k :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) k
  have hP23 : (2 * (d : ℝ) ^ 2) ^ k * ((2 * A + 1) * d ^ 3) ^ k =
      Real.exp (k * (L1 + 5 * Real.log d)) := by
    rw [← mul_pow, Real.exp_nat_mul, Real.exp_add, Real.exp_log (by positivity),
      show 5 * Real.log d = (5 : ℕ) * Real.log d by norm_num, Real.exp_nat_mul,
      Real.exp_log hd0]
    congr 1; ring
  have hexpo : (k : ℝ) + k * (L1 + 5 * Real.log d) - τ * d ^ 2 ≤ -(τ / 2) * d := by
    have e1 : (k : ℝ) + k * (L1 + 5 * Real.log d) = k * (B + 5 * Real.log d) := by
      simp only [B]; ring
    have e2 : (k : ℝ) * (B + 5 * Real.log d) ≤ C0 * (B + 5) * d * Real.log d ^ 2 := by
      calc (k : ℝ) * (B + 5 * Real.log d) ≤ (C0 * d * Real.log d) * (B * Real.log d +
            5 * Real.log d) := mul_le_mul hk (by nlinarith) (by positivity) (by positivity)
        _ = C0 * (B + 5) * d * Real.log d ^ 2 := by ring
    have e3 : C0 * (B + 5) * d * Real.log d ^ 2 ≤ τ / 2 * d ^ 2 := by
      rw [div_le_iff₀ hd0] at hld
      have hc : 0 < C0 * (B + 5) := by positivity
      have := mul_le_mul_of_nonneg_left hld hc.le
      have e4 : C0 * (B + 5) * (τ / (2 * (C0 * (B + 5))) * d) = τ / 2 * d := by
        field_simp
      rw [e4] at this
      nlinarith
    have e5 : τ / 2 * (d : ℝ) ≤ τ / 2 * d ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  calc ((k : ℝ) + 1) * ((m d : ℝ) + 1) ^ k * (2 * (headN γ C0 d : ℝ) + 1) ^ k *
        Real.exp (-(τ * d ^ 2))
      ≤ Real.exp k * (2 * d ^ 2) ^ k * ((2 * A + 1) * d ^ 3) ^ k * Real.exp (-(τ * d ^ 2)) := by
        gcongr
    _ = Real.exp ((k : ℝ) + k * (L1 + 5 * Real.log d) - τ * d ^ 2) := by
        rw [mul_assoc (Real.exp k), hP23, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(τ / 2) * d) := Real.exp_le_exp.mpr hexpo

/-! ### The reduction -/

/-- Fixed-pair small-ball bound for one sample-size sequence, at fixed constants. -/
def FixedPairBound (m : ℕ → ℕ) (Cu K γ τ C0 : ℝ) (G : (d : ℕ) → Set (Fin (m d) → Fin d → ℝ)) :
    Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ I : Finset (Fin (m d)), (I.card : ℝ) ≤ C0 * d * Real.log d →
    ∀ h t : Fin (m d) → ℝ, (∀ i, i ∉ I → h i = 0) → (∀ i, i ∈ I → t i = 0) →
      IsLight K d t → sqSum t = 1 →
      stdGaussianSample d (m d) (G d ∩ {v | NucLe (adjMap v (h + t)) (2 * γ * d)}) ≤
        ENNReal.ofReal (Real.exp (-(τ * d ^ 2)) / (1 + 4 * Cu / γ) ^ (m d))

/-- **KS Proposition 3.4 from KS (61), one sequence, explicit constants.** -/
theorem lightTail_tendsto_of_fixedPair {m : ℕ → ℕ}
    (hm : ∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤ (d : ℝ) ^ 2) {Cu K γ τ C0 : ℝ} (hCu : 0 < Cu)
    (hγ : 0 < γ) (hτ : 0 < τ) (hC0 : 0 < C0)
    (hUt : Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ UpperGood Cu v}) atTop (𝓝 0))
    (G : (d : ℕ) → Set (Fin (m d) → Fin d → ℝ))
    (hGc : Tendsto (fun d => stdGaussianSample d (m d) (G d)ᶜ) atTop (𝓝 0))
    (hGp : FixedPairBound m Cu K γ τ C0 G) :
    Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ LightTailGood K γ C0 v}) atTop (𝓝 0) := by
  have hQ := ENNReal.tendsto_ofReal (tendsto_lightTail_count hγ hC0 hτ m hm)
  rw [ENNReal.ofReal_zero] at hQ
  have hsum := ((hUt.add (tendsto_normBad_rate m hm)).add hGc).add hQ
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hGp, eventually_ge_atTop 1] with d hd hd1
  have hd1' : 0 < d := hd1
  refine (lightTailBad_le hd1' hγ hCu (G d) _ hd).trans (add_le_add le_rfl ?_)
  set k := ⌊C0 * d * Real.log d⌋₊
  set T : ℝ := 1 + 4 * Cu / γ
  have hT : 1 + 2 / (γ / (2 * Cu)) = T := by simp only [T]; field_simp; ring
  have hT0 : 0 < T := by positivity
  rw [hT, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  have hfl : (⌊T ^ m d⌋₊ : ℝ) ≤ T ^ m d := Nat.floor_le (by positivity)
  have hTp : 0 < T ^ m d := by positivity
  have hE : 0 ≤ Real.exp (-(τ * d ^ 2)) / T ^ m d := by positivity
  calc ((k : ℝ) + 1) * ((m d : ℝ) + 1) ^ k * (2 * (headN γ C0 d : ℝ) + 1) ^ k *
        (⌊T ^ m d⌋₊ : ℝ) * (Real.exp (-(τ * d ^ 2)) / T ^ m d)
      ≤ ((k : ℝ) + 1) * ((m d : ℝ) + 1) ^ k * (2 * (headN γ C0 d : ℝ) + 1) ^ k *
        T ^ m d * (Real.exp (-(τ * d ^ 2)) / T ^ m d) := by gcongr
    _ = ((k : ℝ) + 1) * ((m d : ℝ) + 1) ^ k * (2 * (headN γ C0 d : ℝ) + 1) ^ k *
        Real.exp (-(τ * d ^ 2)) := by field_simp

/-- **KS Proposition 3.4 from KS (61).** -/
theorem ksLightTailHyp_of_fixedPair {m : ℕ → ℕ} (hm : ∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤ (d : ℝ) ^ 2)
    (hup : KSUpperHyp m) (hfp : KSFixedPairHyp m) : KSLightTailHyp m := by
  obtain ⟨Cu, hCu, hUt⟩ := hup
  obtain ⟨K, γ, τ, hK, hγ, hτ, hG⟩ := hfp Cu hCu
  refine ⟨K, γ, hK, hγ, fun C0 hC0 => ?_⟩
  obtain ⟨G, hGc, hGp⟩ := hG C0 hC0
  exact lightTail_tendsto_of_fixedPair hm hCu hγ hτ hC0 hUt G hGc hGp

/-- Uniform-in-`m` fixed-pair hypothesis (constants independent of the sequence). -/
def KSFixedPairUniform (Cu K γ τ : ℝ) : Prop :=
  ∀ C0 : ℝ, 0 < C0 → ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) →
    ∃ G : (d : ℕ) → Set (Fin (m d) → Fin d → ℝ),
      Tendsto (fun d => stdGaussianSample d (m d) (G d)ᶜ) atTop (𝓝 0) ∧
      FixedPairBound m Cu K γ τ C0 G

theorem le_sq_of_le_three_tenths {m : ℕ → ℕ}
    (hm : ∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) :
    ∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤ (d : ℝ) ^ 2 :=
  hm.mono fun d h => by nlinarith [sq_nonneg (d : ℝ)]

/-- **Uniform KS Proposition 3.4**: for every sequence `m ≤ 3d²/10` and every `C0`, the light-tail
failure probability tends to `0`, with `K, γ` independent of `m`, given the uniform upper bound
for the same `Cu`. (This is A08's `KSLightTailUniform K γ C0`, unfolded.) -/
theorem lightTailUniform_of_fixedPair {Cu K γ τ : ℝ} (hCu : 0 < Cu) (hγ : 0 < γ) (hτ : 0 < τ)
    (hup : ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) →
      Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ UpperGood Cu v}) atTop (𝓝 0))
    (hfp : KSFixedPairUniform Cu K γ τ) {C0 : ℝ} (hC0 : 0 < C0) :
    ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) →
      Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ LightTailGood K γ C0 v}) atTop (𝓝 0) := by
  intro m hm
  obtain ⟨G, hGc, hGp⟩ := hfp C0 hC0 m hm
  exact lightTail_tendsto_of_fixedPair (le_sq_of_le_three_tenths hm) hCu hγ hτ hC0 (hup m hm)
    G hGc hGp

/-! ### Lower side -/

theorem eventually_mMinus_le_sq (K : ℝ) :
    ∀ᶠ d : ℕ in atTop, (mMinus (fK K) d : ℝ) ≤ (d : ℝ) ^ 2 := by
  filter_upwards [eventually_mMinus_mem (tendsto_fK K)] with d h
  nlinarith [h.2, sq_nonneg (d : ℝ)]

/-- **Lower side** (A03's `lower_tendsto_one_final4`) with KS Proposition 3.4 replaced by the
fixed-pair small-ball hypothesis KS (61). -/
theorem lower_tendsto_one_final4_lighttail {K Cm n0 : ℝ} (hK : 0 < K) (hCm : 0 ≤ Cm)
    (hmean : LowerKSMeanInput Cm n0) (hup : KSUpperHyp (mMinus (fK K)))
    (h44 : KS44Hyp (mMinus (fK K))) (hfp : KSFixedPairHyp (mMinus (fK K)))
    (n : ℕ → ℕ) (hn : ∀ᶠ d in atTop, (n d : ℝ) ≤ (1 - fK K d) * center d) :
    Tendsto (fun d => fitProb d (n d)) atTop (𝓝 1) :=
  lower_tendsto_one_final4 hK hCm hmean hup h44
    (ksLightTailHyp_of_fixedPair (eventually_mMinus_le_sq K) hup hfp) n hn

end EllipsoidFitting.TighterWindow
