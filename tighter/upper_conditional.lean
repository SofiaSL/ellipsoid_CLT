import tighter.upper_lemmas

/-!
# Upper side (UNSAT) of the tighter window, conditional on named analytic inputs (worker A02)

Formal assembly of `round_parallel_lean/math/upper/upper_proof.md` (Theorem U, Corollary U-seq).
The analytic inputs are explicit named `Prop` hypotheses (each a cited theorem, NOT proved here):

* `HMean Cm n0`  : KS Theorem 2.9 (25), mean comparison for `Φ(R_d°, B₊; β, γ)`, specialized
  with `Λ_ref ≤ 4/β` and `√dim V (τ/λ + 1)/n ≤ C d^{3/2}/n`.
* `HVar Cv n0`   : KS Theorem 2.9 (26) for the actual array, together with the measurability fact
  `MemLp Φ_W 2`.
* `HIntG n0`     : measurability fact, integrability of `Φ_G(R_d°, B₊; β, γ)`.
* `HSb A c q0 dR`: the small-ball event of the KS Lemma 2.12 proof (KS Lemma 4.3 + KM15 Thm 2.1).
* `HGap`         : the Gaussian escape gap `GAP_G` (Gordon), `Φ_G(R_d°) ≥ f^2/98`.

Model: the repository law `gaussianSample d n` (`𝒩(0, I_d/d)`) and `fitProb`; no scaling bridge is
needed because the features `featW` are defined from `g = √d v` directly. The Gaussian reference
array enters only through the real number `E Φ_G` (decoupled route, no joint probability space).

Main results:

* `fit_subset_bad`: the deterministic chain (fit ∩ good events = ∅).
* `upper_quantitative_conditional`: for `K > upperK0 Cm A`, eventually
  `fitProb d (mPlus (fK K) d) ≤ ofReal (2 e^{-q0² m₊/8} + 3/(m₊ h) + Cv β^{-2}/(m₊ h²))`.
* `upper_tendsto_zero_conditional`: eventually `(1 + f_K(d)) μ_d ≤ m(d)` implies `fitProb → 0`
  (center `μ_d = d(d+1)/4`, `center` of `tighter/rounding.lean`).
* `upper_tendsto_zero_sq_conditional`: the same with the square center `d²/4` for `K > 2 K₀`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal NNReal

namespace EllipsoidFitting.TighterWindow.Upper

open EllipsoidFitting

/-! ### The named hypotheses -/

/-- KS Theorem 2.9 (25), specialized (`Λ_ref ≤ 4/β`, feature term `≤ C d^{3/2}/n`). -/
def HMean (Cm n0 : ℝ) : Prop :=
  ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
    |(∫ v, PhiB (featArr v) β γ ∂gaussianSample d n) - ∫ G, PhiB G β γ ∂frobGaussSample d n| ≤
      Cm / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n)

/-- KS Theorem 2.9 (26) for the actual array, with the `L²` measurability fact. -/
def HVar (Cv n0 : ℝ) : Prop :=
  ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
    MemLp (fun v : Fin n → Fin d → ℝ => PhiB (featArr v) β γ) 2 (gaussianSample d n) ∧
      variance (fun v : Fin n → Fin d → ℝ => PhiB (featArr v) β γ) (gaussianSample d n) ≤
        Cv / (β ^ 2 * n)

/-- Measurability fact: `Φ_G(R_d°, B₊; β, γ)` is integrable under the reference law. -/
def HIntG (n0 : ℝ) : Prop :=
  ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
    Integrable (fun G : Fin n → SqMat d => PhiB G β γ) (frobGaussSample d n)

/-- The small-ball event of the KS Lemma 2.12 proof (KS (76)), uniformly in the window. -/
def HSb (A c q0 : ℝ) (dR : ℕ) : Prop :=
  ∀ d n : ℕ, dR ≤ d → (d : ℝ) ^ 2 / 5 ≤ n → (n : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10 →
    gaussianSample d n {v | ¬ SmallBallGood A c (featArr v)} ≤
      ENNReal.ofReal (2 * Real.exp (-(q0 ^ 2 * n / 8)))

/-- The Gaussian escape gap `GAP_G`. -/
def HGap : Prop :=
  ∀ (d n : ℕ) (f : ℝ), 5 ≤ d → 0 < f → f ≤ 1 / 2 → 168 ≤ f * (d : ℝ) ^ 2 →
    (1 + f) * center d ≤ n → (n : ℝ) ≤ (d : ℝ) ^ 2 / 2 →
      1 - ENNReal.ofReal (Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392))) ≤
        frobGaussSample d n {G | f ^ 2 / 98 ≤ Phi0 G}

/-- The threshold constant `K₀ = (196 (A + 4 + Cm (√5 + 5)))^{1/2}`. -/
noncomputable def upperK0 (Cm A : ℝ) : ℝ := Real.sqrt (196 * (A + 4 + Cm * (Real.sqrt 5 + 5)))

/-! ### The deterministic chain -/

/-- Theorem U, Step 2: on a fit, one of the three good events fails. -/
theorem fit_subset_bad {d n : ℕ} {β γ ε h A c Ew Eg C1 K : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 0 < A) (hc : 0 < c)
    (hh : 0 < h) (hβh : β * Real.log d ≤ h) (hbar : γ * (d * Real.log (1 / ε)) ≤ 2 * h)
    (hmean : Eg ≤ Ew + C1 * h) (hgapE : K ^ 2 * h / 196 ≤ Eg)
    (hK : 196 * (A + 4 + C1) < K ^ 2) :
    {v : Fin n → Fin d → ℝ | HasEllipsoidFit v} ⊆
      ({v | ¬ SmallBallGood A c (featArr v)} ∪ {v | h < ε * anchorF (featArr v) β}) ∪
        {v | PhiB (featArr v) β γ < Ew - h} := by
  intro v hv
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hcon
  obtain ⟨⟨hsb, hanc⟩, hvar⟩ := hcon
  obtain ⟨R, hR, htr, b, hres⟩ := exists_zero_loss_of_fit (by omega) hn hv
  have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hs : ridgeFrob d R + b ^ 2 < A * Real.log d := by
    by_contra hs
    push Not at hs
    have h1 := hsb R hR htr b hs
    simp only [hres, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
      mul_zero] at h1
    nlinarith [mul_pos hA hlog]
  have hobj : objF (frobPair d) (ridgeFrob d) (featArr v) β R b = β * (ridgeFrob d R + b ^ 2) := by
    unfold objF
    simp only [hres, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
      mul_zero, zero_add]
  have hBR := phiB_le_of_psd (featArr v) hβ.le hγ hε0 hε1 hR htr b
  rw [hobj] at hBR
  have h2 : β * (ridgeFrob d R + b ^ 2) ≤ A * h := by
    have := mul_le_mul_of_nonneg_left hs.le hβ.le
    nlinarith
  have hKh : K ^ 2 * h ≤ 196 * (A + 4 + C1) * h := by nlinarith
  have := (mul_le_mul_iff_left₀ hh).1 hKh
  linarith

/-! ### Probability bounds for the three bad events -/

instance (d : ℕ) : IsProbabilityMeasure (frobGaussPoint d) := by
  unfold frobGaussPoint; infer_instance

instance (d n : ℕ) : IsProbabilityMeasure (frobGaussSample d n) := by
  unfold frobGaussSample; infer_instance

/-- Markov for the anchor: `P(h < ε F_W(I,0;β)) ≤ ε (1+2β)/h`. -/
theorem anchor_bad_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {β ε h : ℝ} (hε : 0 < ε)
    (hh : 0 < h) (hβ : 0 ≤ β) :
    gaussianSample d n {v | h < ε * anchorF (featArr v) β} ≤
      ENNReal.ofReal (ε * (1 + 2 * β) / h) := by
  set μ := gaussianSample d n
  have hint : Integrable (fun v : Fin n → Fin d → ℝ => ε * anchorF (featArr v) β) μ :=
    (integrable_anchorF hd β).const_mul ε
  have hnn : 0 ≤ᵐ[μ] fun v : Fin n → Fin d → ℝ => ε * anchorF (featArr v) β :=
    Eventually.of_forall fun v => mul_nonneg hε.le
      (objF_nonneg hβ ridgeFrob_nonneg _ _)
  have hM := mul_meas_ge_le_integral_of_nonneg hnn hint h
  rw [integral_const_mul, integral_anchorF hd hn] at hM
  have hsub : {v : Fin n → Fin d → ℝ | h < ε * anchorF (featArr v) β} ⊆
      {v | h ≤ ε * anchorF (featArr v) β} :=
    Set.ofPred_subset_ofPred.2 fun _ hv => hv.le
  calc μ {v | h < ε * anchorF (featArr v) β} ≤ μ {v | h ≤ ε * anchorF (featArr v) β} :=
        measure_mono hsub
    _ = ENNReal.ofReal (μ.real {v | h ≤ ε * anchorF (featArr v) β}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (ε * (1 + 2 * β) / h) := by
        apply ENNReal.ofReal_le_ofReal
        rw [le_div_iff₀ hh]
        linarith

/-- Chebyshev for the barrier value: `P(Φ_W < EΦ_W - h) ≤ Var/h²`. -/
theorem var_bad_le {d n : ℕ} {β γ h : ℝ} (hh : 0 < h)
    (hL2 : MemLp (fun v : Fin n → Fin d → ℝ => PhiB (featArr v) β γ) 2 (gaussianSample d n)) :
    gaussianSample d n {v | PhiB (featArr v) β γ <
        (∫ w, PhiB (featArr w) β γ ∂gaussianSample d n) - h} ≤
      ENNReal.ofReal (variance (fun v : Fin n → Fin d → ℝ => PhiB (featArr v) β γ)
        (gaussianSample d n) / h ^ 2) := by
  refine le_trans (measure_mono ?_) (meas_ge_le_variance_div_sq hL2 hh)
  intro v hv
  simp only [Set.mem_ofPred_eq] at hv ⊢
  rw [abs_sub_comm, abs_of_pos (by linarith)]
  linarith

/-- The Gaussian expectation is at least `(f²/98) (1 - e)`. -/
theorem gauss_mean_ge {d n : ℕ} {β γ f e : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (he0 : 0 ≤ e)
    (he1 : e ≤ 1)
    (hint : Integrable (fun G : Fin n → SqMat d => PhiB G β γ) (frobGaussSample d n))
    (hgap : 1 - ENNReal.ofReal e ≤ frobGaussSample d n {G | f ^ 2 / 98 ≤ Phi0 G}) :
    f ^ 2 / 98 * (1 - e) ≤ ∫ G, PhiB G β γ ∂frobGaussSample d n := by
  set μ := frobGaussSample d n
  have hnn : 0 ≤ᵐ[μ] fun G : Fin n → SqMat d => PhiB G β γ :=
    Eventually.of_forall fun G =>
      (ridgePhi_nonneg (pair := frobPair d) (Z := G) (D := traceDomain d) (le_refl _)
        ridgeFrob_nonneg).trans (phi0_le_phiB G hβ hγ)
  have hM := mul_meas_ge_le_integral_of_nonneg hnn hint (f ^ 2 / 98)
  have hsub : {G : Fin n → SqMat d | f ^ 2 / 98 ≤ Phi0 G} ⊆ {G | f ^ 2 / 98 ≤ PhiB G β γ} :=
    fun G hG => le_trans hG (phi0_le_phiB G hβ hγ)
  have hreal : 1 - e ≤ μ.real {G | f ^ 2 / 98 ≤ PhiB G β γ} := by
    have h1 : 1 - ENNReal.ofReal e ≤ μ {G | f ^ 2 / 98 ≤ PhiB G β γ} :=
      hgap.trans (measure_mono hsub)
    have h2 := ENNReal.toReal_mono (measure_ne_top μ _) h1
    rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 he1) ENNReal.one_ne_top,
      ENNReal.toReal_one] at h2
    have h3 : (ENNReal.ofReal e).toReal ≤ e := by rw [ENNReal.toReal_ofReal he0]
    exact le_trans (by linarith) h2
  have hf : 0 ≤ f ^ 2 / 98 := by positivity
  calc f ^ 2 / 98 * (1 - e) ≤ f ^ 2 / 98 * μ.real {G | f ^ 2 / 98 ≤ PhiB G β γ} :=
        mul_le_mul_of_nonneg_left hreal hf
    _ ≤ _ := hM

/-! ### Scalar facts along the endpoint sequence -/

theorem betaU_pos {d : ℕ} (hd : 1 ≤ d) : 0 < betaU d :=
  upperBeta_pos (by exact_mod_cast hd) (logScale_pos d)

theorem betaU_le_one {d : ℕ} (hd : 1 ≤ d) : betaU d ≤ 1 := by
  have hid := betaU_identity hd
  have hb := betaU_pos hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL := one_le_logScale d
  have h7 : betaU d ^ 7 ≤ 1 := by
    have : 1 ≤ (d : ℝ) * logScale d ^ 2 := by nlinarith
    nlinarith [pow_pos hb 7]
  exact (pow_le_one_iff_of_nonneg hb.le (by norm_num)).1 h7

theorem hU_eq_mul {d : ℕ} : hU d = betaU d * logScale d := rfl

theorem gammaU_mul {d : ℕ} (hd : 1 ≤ d) : gammaU d * d = betaU d := by
  unfold gammaU betaU upperGamma
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  field_simp

/-- The mean-comparison error is at most `Cm (√5 + 5) h`. -/
theorem mean_term_le {d n : ℕ} (hd : 1 ≤ d) {Cm : ℝ} (hCm : 0 ≤ Cm) (hn : (d : ℝ) ^ 2 / 5 ≤ n) :
    Cm / betaU d ^ 2 * ((Real.sqrt ((n : ℝ) * gammaU d))⁻¹ + (d : ℝ) * Real.sqrt d / n) ≤
      Cm * (Real.sqrt 5 + 5) * hU d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hL := logScale_pos d
  have hb := betaU_pos hd
  have hγ : 0 < gammaU d := by unfold gammaU upperGamma; exact div_pos (upperBeta_pos hd0 hL) hd0
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hbal := (upper_balances hd0 hL).1
  change (betaU d ^ 2)⁻¹ / (d * Real.sqrt (gammaU d)) = hU d at hbal
  -- first term
  have hsq : (d : ℝ) * Real.sqrt (gammaU d) / Real.sqrt 5 ≤ Real.sqrt ((n : ℝ) * gammaU d) := by
    rw [Real.le_sqrt (by positivity) (by positivity), div_pow, mul_pow,
      Real.sq_sqrt hγ.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]
    nlinarith
  have hs5 : 0 < Real.sqrt 5 := by positivity
  have hsg : 0 < Real.sqrt (gammaU d) := Real.sqrt_pos.2 hγ
  have ht1 : (betaU d ^ 2)⁻¹ * (Real.sqrt ((n : ℝ) * gammaU d))⁻¹ ≤ Real.sqrt 5 * hU d := by
    rw [← hbal]
    have hpos : 0 < (d : ℝ) * Real.sqrt (gammaU d) / Real.sqrt 5 := by positivity
    have := inv_anti₀ hpos hsq
    rw [inv_div] at this
    have hbinv : 0 ≤ (betaU d ^ 2)⁻¹ := by positivity
    calc (betaU d ^ 2)⁻¹ * (Real.sqrt ((n : ℝ) * gammaU d))⁻¹ ≤
          (betaU d ^ 2)⁻¹ * (Real.sqrt 5 / (d * Real.sqrt (gammaU d))) :=
          mul_le_mul_of_nonneg_left this hbinv
      _ = Real.sqrt 5 * ((betaU d ^ 2)⁻¹ / (d * Real.sqrt (gammaU d))) := by ring
  -- second term
  have hfr := upper_feature_ratio_eq hd0 hL
  change (betaU d ^ 2)⁻¹ / Real.sqrt d / hU d = _ at hfr
  have hr1 : (d : ℝ) ^ (-(1 / 14 : ℝ)) * logScale d ^ (-(1 / 7 : ℝ)) ≤ 1 := by
    have a1 : (d : ℝ) ^ (-(1 / 14 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd) (by norm_num)
    have a2 : logScale d ^ (-(1 / 7 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_logScale d) (by norm_num)
    have : 0 ≤ (d : ℝ) ^ (-(1 / 14 : ℝ)) := by positivity
    nlinarith [Real.rpow_nonneg (le_of_lt hL) (-(1 / 7 : ℝ))]
  have hh := hU_pos hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  have hfeat : (betaU d ^ 2)⁻¹ / Real.sqrt d ≤ hU d := by
    rw [← div_le_one hh, hfr]; exact hr1
  have ht2 : (betaU d ^ 2)⁻¹ * ((d : ℝ) * Real.sqrt d / n) ≤ 5 * hU d := by
    have hdd : (d : ℝ) * Real.sqrt d / n ≤ 5 / Real.sqrt d := by
      rw [div_le_div_iff₀ hn0 hsd]
      have : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
      nlinarith
    have hbinv : 0 ≤ (betaU d ^ 2)⁻¹ := by positivity
    calc (betaU d ^ 2)⁻¹ * ((d : ℝ) * Real.sqrt d / n) ≤ (betaU d ^ 2)⁻¹ * (5 / Real.sqrt d) :=
          mul_le_mul_of_nonneg_left hdd hbinv
      _ = 5 * ((betaU d ^ 2)⁻¹ / Real.sqrt d) := by ring
      _ ≤ 5 * hU d := by linarith
  rw [div_eq_mul_inv, mul_assoc, mul_add]
  have := add_le_add ht1 ht2
  calc Cm * ((betaU d ^ 2)⁻¹ * (Real.sqrt ((n : ℝ) * gammaU d))⁻¹ +
        (betaU d ^ 2)⁻¹ * ((d : ℝ) * Real.sqrt d / n)) ≤ Cm * (Real.sqrt 5 * hU d + 5 * hU d) :=
        mul_le_mul_of_nonneg_left this hCm
    _ = Cm * (Real.sqrt 5 + 5) * hU d := by ring

/-! ### Theorem U (quantitative) and its sequence corollary -/

/-- Theorem U at a fixed dimension, with the scalar side conditions as hypotheses. -/
theorem upper_fixed {Cm Cv n0 A c q0 : ℝ} {dR : ℕ} (hCv : 0 ≤ Cv)
    (hA : 0 < A) (hc : 0 < c) (hmean : HMean Cm n0) (hvar : HVar Cv n0) (hintG : HIntG n0)
    (hsb : HSb A c q0 dR) (hgap : HGap) {d n : ℕ} {β γ h K f : ℝ}
    (hd5 : 5 ≤ d) (hdR : dR ≤ d) (hnlo : (d : ℝ) ^ 2 / 5 ≤ n) (hnhi : (n : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ) (hh : 0 < h) (hng : n0 ≤ (n : ℝ) * γ)
    (hγd : γ * d = β) (hβL : β * logScale d = h)
    (hmt : Cm / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n) ≤
      Cm * (Real.sqrt 5 + 5) * h)
    (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hfd2 : 168 ≤ f * (d : ℝ) ^ 2)
    (hcen : (1 + f) * center d ≤ n) (he : Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392)) < 1 / 2)
    (hf2 : f ^ 2 = K ^ 2 * h) (hK2 : 196 * (A + 4 + Cm * (Real.sqrt 5 + 5)) < K ^ 2) :
    fitProb d n ≤ ENNReal.ofReal (2 * Real.exp (-(q0 ^ 2 * n / 8)) + 3 / ((n : ℝ) * h) +
      Cv * ((β ^ 2)⁻¹ / ((n : ℝ) * h ^ 2))) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdr5 : (5 : ℝ) ≤ d := by exact_mod_cast hd5
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnlo
  have hn1 : 1 ≤ n := by exact_mod_cast hn0
  have hn2 : (2 : ℝ) ≤ n := by nlinarith
  have hε0 : (0 : ℝ) < 1 / n := by positivity
  have hε1 : (1 : ℝ) / n < 1 := by rw [div_lt_one hn0]; linarith
  obtain ⟨hL2, hV⟩ := hvar d n β γ hd1 hn1 hβ hβ1 hγ hng
  have hlogd : Real.log d ≤ logScale d := by rw [logScale_eq_one_add hd1]; linarith
  have hβh : β * Real.log d ≤ h := by rw [← hβL]; exact mul_le_mul_of_nonneg_left hlogd hβ.le
  have hbar : γ * (d * Real.log (1 / (1 / (n : ℝ)))) ≤ 2 * h := by
    rw [one_div_one_div]
    have hnd : (n : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hlogn : Real.log n ≤ 2 * logScale d :=
      calc Real.log n ≤ Real.log ((d : ℝ) ^ 2) := Real.log_le_log hn0 hnd
        _ = 2 * Real.log d := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * logScale d := by linarith
    calc γ * (d * Real.log n) = (γ * d) * Real.log n := by ring
      _ = β * Real.log n := by rw [hγd]
      _ ≤ β * (2 * logScale d) := mul_le_mul_of_nonneg_left hlogn hβ.le
      _ = 2 * h := by rw [← hβL]; ring
  have hm := hmean d n β γ hd1 hn1 hβ hβ1 hγ hng
  have hmeanE : (∫ G, PhiB G β γ ∂frobGaussSample d n) ≤
      (∫ w, PhiB (featArr w) β γ ∂gaussianSample d n) + Cm * (Real.sqrt 5 + 5) * h := by
    have := (abs_le.1 hm).1
    linarith
  have hgapE : K ^ 2 * h / 196 ≤ ∫ G, PhiB G β γ ∂frobGaussSample d n := by
    have hgp := hgap d n f hd5 hf0 hf1 hfd2 hcen (by nlinarith)
    have := gauss_mean_ge (f := f) hβ.le hγ.le (Real.exp_pos _).le (by linarith)
      (hintG d n β γ hd1 hn1 hβ hβ1 hγ hng) hgp
    have hKh : 0 ≤ f ^ 2 / 98 := by positivity
    have h12 : (1 : ℝ) / 2 ≤ 1 - Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392)) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h12 hKh
    have h4 : K ^ 2 * h / 196 = f ^ 2 / 98 * (1 / 2) := by rw [hf2]; ring
    linarith
  have hsub := fit_subset_bad (d := d) (n := n) (β := β) (γ := γ) (ε := 1 / n) (h := h) (A := A)
    (c := c) (C1 := Cm * (Real.sqrt 5 + 5)) (K := K) (by omega) hn1 hβ hγ.le
    hε0 hε1 hA hc hh hβh hbar hmeanE hgapE hK2
  have p1 := hsb d n hdR hnlo hnhi
  have p2 := anchor_bad_le (d := d) (n := n) hd1 hn1 (β := β) hε0 hh hβ.le
  have p3 := var_bad_le (d := d) (n := n) (β := β) (γ := γ) hh hL2
  have p2' : ENNReal.ofReal (1 / (n : ℝ) * (1 + 2 * β) / h) ≤ ENNReal.ofReal (3 / ((n : ℝ) * h)) := by
    apply ENNReal.ofReal_le_ofReal
    rw [show 1 / (n : ℝ) * (1 + 2 * β) / h = (1 + 2 * β) / ((n : ℝ) * h) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have p3' : ENNReal.ofReal (variance (fun v : Fin n → Fin d → ℝ => PhiB (featArr v) β γ)
      (gaussianSample d n) / h ^ 2) ≤ ENNReal.ofReal (Cv * ((β ^ 2)⁻¹ / ((n : ℝ) * h ^ 2))) := by
    apply ENNReal.ofReal_le_ofReal
    have : Cv * ((β ^ 2)⁻¹ / ((n : ℝ) * h ^ 2)) = Cv / (β ^ 2 * n) / h ^ 2 := by
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_right hV (by positivity)
  have hc3 : 0 ≤ Cv * ((β ^ 2)⁻¹ / ((n : ℝ) * h ^ 2)) := by positivity
  have hc1 : 0 ≤ 2 * Real.exp (-(q0 ^ 2 * n / 8)) := by positivity
  have hc2 : 0 ≤ 3 / ((n : ℝ) * h) := by positivity
  unfold fitProb
  calc gaussianSample d n {v | HasEllipsoidFit v}
      ≤ gaussianSample d n (({v | ¬ SmallBallGood A c (featArr v)} ∪
          {v | h < 1 / (n : ℝ) * anchorF (featArr v) β}) ∪
            {v | PhiB (featArr v) β γ < (∫ w, PhiB (featArr w) β γ ∂gaussianSample d n) - h}) :=
        measure_mono hsub
    _ ≤ gaussianSample d n {v | ¬ SmallBallGood A c (featArr v)} +
          gaussianSample d n {v | h < 1 / (n : ℝ) * anchorF (featArr v) β} +
          gaussianSample d n
            {v | PhiB (featArr v) β γ < (∫ w, PhiB (featArr w) β γ ∂gaussianSample d n) - h} :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(q0 ^ 2 * n / 8))) +
          ENNReal.ofReal (3 / ((n : ℝ) * h)) +
          ENNReal.ofReal (Cv * ((β ^ 2)⁻¹ / ((n : ℝ) * h ^ 2))) :=
        add_le_add (add_le_add p1 (p2.trans p2')) (p3.trans p3')
    _ = _ := by rw [ENNReal.ofReal_add (add_nonneg hc1 hc2) hc3, ENNReal.ofReal_add hc1 hc2]

theorem betaU_mul_logScale (d : ℕ) : betaU d * logScale d = hU d := rfl

/-- **Theorem U** (quantitative, conditional): for `K > K₀ = upperK0 Cm A`, eventually in `d`,
at `m₊ = ⌈(1 + f_K(d)) μ_d⌉`:
`fitProb d m₊ ≤ 2 e^{-q0² m₊/8} + 3/(m₊ h) + Cv β^{-2}/(m₊ h²)`,
with `β = d^{-1/7} L^{-2/7}`, `h = β L`. -/
theorem upper_quantitative_conditional {Cm Cv n0 A c q0 : ℝ} {dR : ℕ} (hCm : 0 ≤ Cm)
    (hCv : 0 ≤ Cv) (hA : 0 < A) (hc : 0 < c) (hmean : HMean Cm n0) (hvar : HVar Cv n0)
    (hintG : HIntG n0) (hsb : HSb A c q0 dR) (hgap : HGap) {K : ℝ} (hK : upperK0 Cm A < K) :
    ∀ᶠ d : ℕ in atTop, fitProb d (mPlus (fK K) d) ≤
      ENNReal.ofReal (2 * Real.exp (-(q0 ^ 2 * (mPlus (fK K) d : ℝ) / 8)) +
        3 / ((mPlus (fK K) d : ℝ) * hU d) +
          Cv * ((betaU d ^ 2)⁻¹ / ((mPlus (fK K) d : ℝ) * hU d ^ 2))) := by
  have hK0 : 0 ≤ upperK0 Cm A := Real.sqrt_nonneg _
  have hKpos : 0 < K := lt_of_le_of_lt hK0 hK
  have hK2 : 196 * (A + 4 + Cm * (Real.sqrt 5 + 5)) < K ^ 2 := (Real.sqrt_lt' hKpos).1 hK
  have hexp := (tendsto_exp_neg_fK_sq (K := K) (c := 1 / 392) hKpos.ne' (by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have hmem := eventually_mPlus_mem (tendsto_fK K)
  filter_upwards [hmem, eventually_fK_lt_half K,
    (tendsto_natCast_mul_fK hKpos).eventually_ge_atTop 168,
    (tendsto_mul_gammaU (mPlus (fK K)) (hmem.mono fun d hd => hd.1)).eventually_ge_atTop n0, hexp,
    eventually_ge_atTop (max 5 dR)] with d hmd hhalf hfd hng he hdge
  have hd5 : 5 ≤ d := le_trans (le_max_left _ _) hdge
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hγ : 0 < gammaU d := by
    unfold gammaU upperGamma; exact div_pos (upperBeta_pos hd0 (logScale_pos d)) hd0
  have hfd2 : 168 ≤ fK K d * (d : ℝ) ^ 2 := by
    have h1 : (d : ℝ) * fK K d ≤ fK K d * (d : ℝ) ^ 2 := by
      have := fK_pos hKpos hd1
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      nlinarith
    linarith
  have he' : Real.exp (-(fK K d ^ 2 * (d : ℝ) ^ 2 / 392)) < 1 / 2 := by
    have : -(fK K d ^ 2 * (d : ℝ) ^ 2 / 392) = -(1 / 392 * fK K d ^ 2 * (d : ℝ) ^ 2) := by ring
    rw [this]; exact he
  exact upper_fixed hCv hA hc hmean hvar hintG hsb hgap hd5 (le_trans (le_max_right _ _) hdge)
    hmd.1 hmd.2 (betaU_pos hd1) (betaU_le_one hd1) hγ (hU_pos hd1) hng (gammaU_mul hd1)
    (betaU_mul_logScale d) (mean_term_le hd1 hCm hmd.1) (fK_pos hKpos hd1) hhalf.le hfd2
    (le_mPlus (f := fK K) (d := d)) he' (slack_sq K hd0 (logScale_pos d)) hK2

/-- The failure bound of Theorem U tends to zero. -/
theorem tendsto_upper_bound {Cv q0 : ℝ} (hq0 : 0 < q0) (K : ℝ) :
    Tendsto (fun d : ℕ => ENNReal.ofReal (2 * Real.exp (-(q0 ^ 2 * (mPlus (fK K) d : ℝ) / 8)) +
        3 / ((mPlus (fK K) d : ℝ) * hU d) +
          Cv * ((betaU d ^ 2)⁻¹ / ((mPlus (fK K) d : ℝ) * hU d ^ 2)))) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  apply ENNReal.tendsto_ofReal
  have hlo := (eventually_mPlus_mem (tendsto_fK K)).mono fun d hd => hd.1
  have t2 := (tendsto_upper_anchor_failure (mPlus (fK K)) hlo).const_mul 3
  have t3 := (tendsto_upper_comparison_failure (mPlus (fK K)) hlo).const_mul Cv
  have t1 : Tendsto (fun d : ℕ => 2 * Real.exp (-(q0 ^ 2 * (mPlus (fK K) d : ℝ) / 8))) atTop
      (𝓝 0) := by
    have hb := (tendsto_exp_neg_mul_natCast_pow (c := q0 ^ 2 / 40) (by positivity) 2
      (by norm_num)).const_mul 2
    rw [mul_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun d => by positivity) ?_
    filter_upwards [hlo] with d hd
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.2
    have : q0 ^ 2 / 40 * (d : ℝ) ^ 2 ≤ q0 ^ 2 * (mPlus (fK K) d : ℝ) / 8 := by
      have := sq_nonneg q0
      nlinarith
    linarith
  have := (t1.add t2).add t3
  simp only [mul_zero, add_zero] at this
  refine this.congr fun d => ?_
  ring

/-- **Corollary U-seq** (conditional): for `K > K₀`, every sample-count sequence with eventually
`(1 + f_K(d)) μ_d ≤ m(d)` (center `μ_d = d(d+1)/4`) has `fitProb d (m d) → 0`. -/
theorem upper_tendsto_zero_conditional {Cm Cv n0 A c q0 : ℝ} {dR : ℕ} (hCm : 0 ≤ Cm)
    (hCv : 0 ≤ Cv) (hA : 0 < A) (hc : 0 < c) (hq0 : 0 < q0) (hmean : HMean Cm n0)
    (hvar : HVar Cv n0) (hintG : HIntG n0) (hsb : HSb A c q0 dR) (hgap : HGap) :
    0 < upperK0 Cm A ∧ ∀ K : ℝ, upperK0 Cm A < K → ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop, (1 + fK K d) * center d ≤ m d) →
        Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := by
  refine ⟨Real.sqrt_pos.2 (by have := Real.sqrt_nonneg 5; positivity), fun K hK m hm => ?_⟩
  have h0 : Tendsto (fun d => fitProb d (mPlus (fK K) d)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_upper_bound hq0 K)
      (Eventually.of_forall fun _ => zero_le)
      (upper_quantitative_conditional hCm hCv hA hc hmean hvar hintG hsb hgap hK)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm] with d hd
  exact fitProb_antitone d (mPlus_le_of_le hd)

/-- Square-center form (conditional): for `K > 2 K₀`, eventually `(1 + f_K(d)) d²/4 ≤ m(d)`
implies `fitProb d (m d) → 0`. -/
theorem upper_tendsto_zero_sq_conditional {Cm Cv n0 A c q0 : ℝ} {dR : ℕ} (hCm : 0 ≤ Cm)
    (hCv : 0 ≤ Cv) (hA : 0 < A) (hc : 0 < c) (hq0 : 0 < q0) (hmean : HMean Cm n0)
    (hvar : HVar Cv n0) (hintG : HIntG n0) (hsb : HSb A c q0 dR) (hgap : HGap) :
    ∀ K : ℝ, 2 * upperK0 Cm A < K → ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop, (1 + fK K d) * ((d : ℝ) ^ 2 / 4) ≤ m d) →
        Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := by
  intro K hK m hm
  have hmain := upper_tendsto_zero_conditional hCm hCv hA hc hq0 hmean hvar hintG hsb hgap
  have hK' : upperK0 Cm A < K / 2 := by linarith
  have hKpos : 0 < K / 2 := lt_trans hmain.1 hK'
  refine hmain.2 (K / 2) hK' m ?_
  filter_upwards [hm, eventually_fK_conversion hKpos] with d hd hconv
  have e : fK K d = 2 * fK (K / 2) d := by
    rw [two_mul_fK]; congr 1; ring
  have := center_upper_le_sq_upper (d := d) hconv.2
  rw [e] at hd
  linarith

end EllipsoidFitting.TighterWindow.Upper
