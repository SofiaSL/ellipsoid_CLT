import tighter.upper_conditional
import tighter.gaussian_gap_adapter_conditional
import tighter.comparison_conditional

/-!
# Upper side (UNSAT): integration with A04 (Gaussian gap) and A06 (KS comparison) — CONDITIONAL

This file re-derives the upper-side window theorem of `tighter/upper_conditional.lean` with the
Gaussian reference realized as A04's design `designMeasure (MatE d) n` with features `featG`, and
with every analytic input phrased in the other workers' vocabulary:

* GAP_G is **derived** from A04's `gap_ridgePhi_conditional`, leaving only
  `GordonEscapeStatement (MatE d)` and the PSD-cone width bound `gaussWidth (psdSphere d) ≤ √μ_d`.
  (The Gaussian norm-mean input of `gap_conditional` is already discharged by A04.)
* The comparison inputs are A06's named `Prop`s `KSMeanBound`, `KSVarianceW`, `KSRidgeSmallBall`
  (`tighter/comparison_conditional.lean`) at the specialized constants, plus the two
  measurability/integrability side conditions (`MemLp` of `Φ_W`, integrability of `Φ_G`).

The adapters prove that A02's objects coincide with A06's on the relevant domain:
`PhiB = barrierPhi traceDomain frobPair frobRidge logDetBarrier` (Frobenius pairing `Tr(ZR)` versus
`∑ Zᵢⱼ Rᵢⱼ` agree on symmetric `R`), `featArr v = (quadFeature (√d vᵢ))ᵢ`, and A06's small-ball
event on `psdTraceSet d` implies A02's `SmallBallGood`.

Main results: `upper_quantitative_integrated`, `upper_tendsto_zero_integrated`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal NNReal

namespace EllipsoidFitting.TighterWindow.Upper

open EllipsoidFitting

variable {d n : ℕ}

/-! ### Adapters between A02, A04 and A06 objects -/

/-- A06 feature array of the repository sample: `Wᵢ = quadFeature (√d vᵢ)`. -/
noncomputable def wArr (v : Fin n → Fin d → ℝ) : Fin n → SqMat d :=
  fun i => quadFeature (Real.sqrt d • v i)

theorem featArr_eq_wArr (v : Fin n → Fin d → ℝ) : featArr v = wArr v := rfl

theorem frobPair_eq_of_isHermitian (Z : SqMat d) {R : SqMat d} (hR : R.IsHermitian) :
    frobPair d Z R = TighterWindow.frobPair Z R := by
  rw [frobPair_apply, TighterWindow.frobPair_apply]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  have h := hR.apply i j
  simp only [star_trivial] at h
  rw [h]

theorem ridgeFrob_eq_frobRidge : ridgeFrob d = frobRidge := rfl

theorem objF_eq_of_isHermitian (Z : Fin n → SqMat d) (β : ℝ) {R : SqMat d} (hR : R.IsHermitian)
    (b : ℝ) : objF (frobPair d) (ridgeFrob d) Z β R b =
      objF TighterWindow.frobPair frobRidge Z β R b := by
  unfold objF
  congr 3
  funext i
  rw [frobPair_eq_of_isHermitian _ hR]

theorem PhiB_eq (Z : Fin n → SqMat d) (β γ : ℝ) :
    PhiB Z β γ = barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier Z β γ := by
  unfold PhiB barrierPhi
  congr 1; funext p
  rw [objF_eq_of_isHermitian Z β p.1.2.1.1]

theorem Phi0_eq (Z : Fin n → SqMat d) :
    Phi0 Z = ridgePhi (traceDomain d) TighterWindow.frobPair frobRidge Z 0 := by
  unfold Phi0 ridgePhi
  congr 1; funext p
  rw [objF_eq_of_isHermitian Z 0 p.1.2.1.1]

/-- A06's small-ball event on `R_d` implies A02's `SmallBallGood`. -/
theorem smallBallGood_of_A06 {A c : ℝ} (Z : Fin n → SqMat d)
    (h : ∀ θ ∈ psdTraceSet d, ∀ b, A * Real.log d ≤ frobRidge θ + b ^ 2 →
      c * (frobRidge θ + b ^ 2) ≤ (1 / n) * ∑ i, (b - TighterWindow.frobPair (Z i) θ) ^ 2) :
    SmallBallGood A c Z := by
  intro R hR htr b hb
  have := h R ⟨hR, htr⟩ b hb
  simp only [ridgeFrob_eq_frobRidge]
  convert this using 3
  rw [frobPair_eq_of_isHermitian _ hR.1]

theorem muD_eq_center (d : ℕ) : muD (d : ℝ) = center d := by
  unfold muD center; ring

/-- Generic Gaussian mean bound from a bad-event bound (probability space, no measurability). -/
theorem mean_ge_of_bad_le {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    [IsProbabilityMeasure ν] {F P : Ω' → ℝ} {a e : ℝ} (he0 : 0 ≤ e)
    (hint : Integrable F ν) (hF0 : ∀ x, 0 ≤ F x) (hPF : ∀ x, P x ≤ F x)
    (hbad : ν {x | P x < a} ≤ ENNReal.ofReal e) (ha : 0 ≤ a) :
    a * (1 - e) ≤ ∫ x, F x ∂ν := by
  have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hF0) hint a
  have hcov : (Set.univ : Set Ω') ⊆ {x | a ≤ F x} ∪ {x | P x < a} := by
    intro x _
    by_cases hx : a ≤ F x
    · exact Or.inl hx
    · exact Or.inr (lt_of_le_of_lt (hPF x) (lt_of_not_ge hx))
  have h1 : (1 : ℝ≥0∞) ≤ ν {x | a ≤ F x} + ENNReal.ofReal e := by
    calc (1 : ℝ≥0∞) = ν Set.univ := measure_univ.symm
      _ ≤ ν {x | a ≤ F x} + ν {x | P x < a} := (measure_mono hcov).trans (measure_union_le _ _)
      _ ≤ _ := add_le_add_right hbad _
  have h2 : 1 - e ≤ ν.real {x | a ≤ F x} := by
    have := ENNReal.toReal_mono (by finiteness) h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he0,
      ENNReal.toReal_one] at this
    change 1 - e ≤ (ν {x | a ≤ F x}).toReal
    linarith
  calc a * (1 - e) ≤ a * ν.real {x | a ≤ F x} := mul_le_mul_of_nonneg_left h2 ha
    _ ≤ _ := hM

/-! ### The integrated fixed-dimension theorem -/

/-- Theorem U at a fixed dimension, general small-ball failure probability `p`. -/
theorem upper_fixed_integrated_p {Cm Cv A c : ℝ} {p : ℝ≥0∞} (hCv : 0 ≤ Cv) (hA : 0 < A) (hc : 0 < c)
    {d n : ℕ} {β γ h K f : ℝ}
    (hd5 : 5 ≤ d) (hnlo : (d : ℝ) ^ 2 / 5 ≤ n) (hnhi : (n : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ) (hh : 0 < h)
    (hγd : γ * d = β) (hβL : β * logScale d = h)
    (hmt : Cm / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n) ≤
      Cm * (Real.sqrt 5 + 5) * h)
    (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hfd : 252 ≤ f * (d : ℝ) ^ 2)
    (hcen : (1 + f) * center d ≤ n) (hcen' : (n : ℝ) ≤ (1 + f) * center d + 1)
    (he : Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392)) < 1 / 2)
    (hf2 : f ^ 2 = K ^ 2 * h) (hK2 : 196 * (A + 4 + Cm * (Real.sqrt 5 + 5)) < K ^ 2)
    (hG : GordonEscapeStatement (MatE d))
    (hwidth : gaussWidth (psdSphere d) ≤ Real.sqrt (muD d))
    (hmean : KSMeanBound (gaussianSample d n) (designMeasure (MatE d) n) (traceDomain d)
      logDetBarrier β γ (fun v => wArr v) (fun X => featG (d := d) X)
      (Cm / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n)))
    (hvar : KSVarianceW (gaussianSample d n) (traceDomain d) logDetBarrier β γ
      (fun v => wArr v) (Cv / (β ^ 2 * n)))
    (hL2 : MemLp (fun v : Fin n → Fin d → ℝ => barrierPhi (traceDomain d) TighterWindow.frobPair
      frobRidge logDetBarrier (wArr v) β γ) 2 (gaussianSample d n))
    (hintG : Integrable (fun X : Fin n → MatE d => barrierPhi (traceDomain d)
      TighterWindow.frobPair frobRidge logDetBarrier (featG X) β γ) (designMeasure (MatE d) n))
    (hsb : KSRidgeSmallBall (gaussianSample d n) (psdTraceSet d) (fun v => wArr v) c
      (A * Real.log d) p) :
    fitProb d n ≤ p + ENNReal.ofReal (3 / ((n : ℝ) * h) +
      Cv * ((β ^ 2)⁻¹ / ((n : ℝ) * h ^ 2))) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdr5 : (5 : ℝ) ≤ d := by exact_mod_cast hd5
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnlo
  have hn1 : 1 ≤ n := by exact_mod_cast hn0
  have hn2 : (2 : ℝ) ≤ n := by nlinarith
  have hε0 : (0 : ℝ) < 1 / n := by positivity
  have hε1 : (1 : ℝ) / n < 1 := by rw [div_lt_one hn0]; linarith
  -- rewrite A06 objects as A02 objects
  have hPW : (fun v : Fin n → Fin d → ℝ => PhiB (featArr v) β γ) =
      fun v => barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
        (wArr v) β γ := by
    funext v; rw [PhiB_eq]; rfl
  have hL2' : MemLp (fun v : Fin n → Fin d → ℝ => PhiB (featArr v) β γ) 2 (gaussianSample d n) := by
    rw [hPW]; exact hL2
  have hV : variance (fun v : Fin n → Fin d → ℝ => PhiB (featArr v) β γ) (gaussianSample d n) ≤
      Cv / (β ^ 2 * n) := by rw [hPW]; exact hvar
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
  set Eg := ∫ X, barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
    (featG (d := d) X) β γ ∂designMeasure (MatE d) n
  have hmeanE : Eg ≤ (∫ w, PhiB (featArr w) β γ ∂gaussianSample d n) +
      Cm * (Real.sqrt 5 + 5) * h := by
    have := (abs_le.1 hmean).1
    have e : (∫ w, PhiB (featArr w) β γ ∂gaussianSample d n) = ∫ ω,
        barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier (wArr ω) β γ
          ∂gaussianSample d n := by rw [hPW]
    rw [e]; linarith
  -- GAP_G from A04
  have hgapE : K ^ 2 * h / 196 ≤ Eg := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hbad := gap_ridgePhi_conditional hG (k := k) (f := f) (β := 0) le_rfl hd5 hf0 hf1 hfd
      (by rw [muD_eq_center]; exact hcen) (by rw [muD_eq_center]; exact hcen') hwidth
    have hm := mean_ge_of_bad_le (designMeasure (MatE d) (k + 1))
      (F := fun X => barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
        (featG (d := d) X) β γ)
      (P := fun X => ridgePhi (traceDomain d) TighterWindow.frobPair frobRidge (featG (d := d) X) 0)
      (a := f ^ 2 / 98) (e := Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392))) (Real.exp_pos _).le
      hintG
      (fun X => by
        rw [← PhiB_eq]
        exact (ridgePhi_nonneg (pair := frobPair d) (Z := featG X) (D := traceDomain d)
          (le_refl _) ridgeFrob_nonneg).trans (phi0_le_phiB _ hβ.le hγ.le))
      (fun X => by rw [← PhiB_eq, ← Phi0_eq]; exact phi0_le_phiB _ hβ.le hγ.le) hbad
      (by positivity)
    have hKh : 0 ≤ f ^ 2 / 98 := by positivity
    have h12 : (1 : ℝ) / 2 ≤ 1 - Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392)) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h12 hKh
    have h4 : K ^ 2 * h / 196 = f ^ 2 / 98 * (1 / 2) := by rw [hf2]; ring
    linarith
  have hsub := fit_subset_bad (d := d) (n := n) (β := β) (γ := γ) (ε := 1 / n) (h := h) (A := A)
    (c := c) (C1 := Cm * (Real.sqrt 5 + 5)) (K := K) (by omega) hn1 hβ hγ.le
    hε0 hε1 hA hc hh hβh hbar hmeanE hgapE hK2
  have p1 : gaussianSample d n {v | ¬ SmallBallGood A c (featArr v)} ≤ p := by
    refine le_trans (measure_mono ?_) hsb
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv ⊢
    exact fun h' => hv (smallBallGood_of_A06 _ h')
  have p2 := anchor_bad_le (d := d) (n := n) hd1 hn1 (β := β) hε0 hh hβ.le
  have p3 := var_bad_le (d := d) (n := n) (β := β) (γ := γ) hh hL2'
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
    _ ≤ p + ENNReal.ofReal (3 / ((n : ℝ) * h)) +
          ENNReal.ofReal (Cv * ((β ^ 2)⁻¹ / ((n : ℝ) * h ^ 2))) :=
        add_le_add (add_le_add p1 (p2.trans p2')) (p3.trans p3')
    _ = _ := by rw [ENNReal.ofReal_add hc2 hc3, add_assoc]

/-- Theorem U at a fixed dimension with the Gaussian side realized by A04's design. -/
theorem upper_fixed_integrated {Cm Cv A c q0 : ℝ} (hCv : 0 ≤ Cv) (hA : 0 < A) (hc : 0 < c)
    {d n : ℕ} {β γ h K f : ℝ}
    (hd5 : 5 ≤ d) (hnlo : (d : ℝ) ^ 2 / 5 ≤ n) (hnhi : (n : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ) (hh : 0 < h)
    (hγd : γ * d = β) (hβL : β * logScale d = h)
    (hmt : Cm / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n) ≤
      Cm * (Real.sqrt 5 + 5) * h)
    (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hfd : 252 ≤ f * (d : ℝ) ^ 2)
    (hcen : (1 + f) * center d ≤ n) (hcen' : (n : ℝ) ≤ (1 + f) * center d + 1)
    (he : Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392)) < 1 / 2)
    (hf2 : f ^ 2 = K ^ 2 * h) (hK2 : 196 * (A + 4 + Cm * (Real.sqrt 5 + 5)) < K ^ 2)
    (hG : GordonEscapeStatement (MatE d))
    (hwidth : gaussWidth (psdSphere d) ≤ Real.sqrt (muD d))
    (hmean : KSMeanBound (gaussianSample d n) (designMeasure (MatE d) n) (traceDomain d)
      logDetBarrier β γ (fun v => wArr v) (fun X => featG (d := d) X)
      (Cm / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n)))
    (hvar : KSVarianceW (gaussianSample d n) (traceDomain d) logDetBarrier β γ
      (fun v => wArr v) (Cv / (β ^ 2 * n)))
    (hL2 : MemLp (fun v : Fin n → Fin d → ℝ => barrierPhi (traceDomain d) TighterWindow.frobPair
      frobRidge logDetBarrier (wArr v) β γ) 2 (gaussianSample d n))
    (hintG : Integrable (fun X : Fin n → MatE d => barrierPhi (traceDomain d)
      TighterWindow.frobPair frobRidge logDetBarrier (featG X) β γ) (designMeasure (MatE d) n))
    (hsb : KSRidgeSmallBall (gaussianSample d n) (psdTraceSet d) (fun v => wArr v) c
      (A * Real.log d) (ENNReal.ofReal (2 * Real.exp (-(q0 ^ 2 * n / 8))))) :
    fitProb d n ≤ ENNReal.ofReal (2 * Real.exp (-(q0 ^ 2 * n / 8)) + 3 / ((n : ℝ) * h) +
      Cv * ((β ^ 2)⁻¹ / ((n : ℝ) * h ^ 2))) := by
  have h0 := upper_fixed_integrated_p hCv hA hc hd5 hnlo hnhi hβ hβ1 hγ hh hγd hβL hmt hf0 hf1
    hfd hcen hcen' he hf2 hK2 hG hwidth hmean hvar hL2 hintG hsb
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnlo
  have hc1 : 0 ≤ 2 * Real.exp (-(q0 ^ 2 * n / 8)) := by positivity
  have hc2 : 0 ≤ 3 / ((n : ℝ) * h) + Cv * ((β ^ 2)⁻¹ / ((n : ℝ) * h ^ 2)) := by positivity
  rw [add_assoc, ENNReal.ofReal_add hc1 hc2]
  exact h0

/-! ### Eventual form and the window corollary -/

/-- Theorem U, integrated (quantitative): hypotheses are exactly the foundational ones. -/
theorem upper_quantitative_integrated {Cm Cv n0 A c q0 : ℝ} {dR : ℕ} (hCm : 0 ≤ Cm)
    (hCv : 0 ≤ Cv) (hA : 0 < A) (hc : 0 < c)
    (hG : ∀ d : ℕ, GordonEscapeStatement (MatE d))
    (hwidth : ∀ d : ℕ, 5 ≤ d → gaussWidth (psdSphere d) ≤ Real.sqrt (muD d))
    (hmean : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
      KSMeanBound (gaussianSample d n) (designMeasure (MatE d) n) (traceDomain d)
        logDetBarrier β γ (fun v => wArr v) (fun X => featG (d := d) X)
        (Cm / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n)))
    (hvar : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
      KSVarianceW (gaussianSample d n) (traceDomain d) logDetBarrier β γ
        (fun v => wArr v) (Cv / (β ^ 2 * n)))
    (hL2 : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
      MemLp (fun v : Fin n → Fin d → ℝ => barrierPhi (traceDomain d) TighterWindow.frobPair
        frobRidge logDetBarrier (wArr v) β γ) 2 (gaussianSample d n))
    (hintG : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
      Integrable (fun X : Fin n → MatE d => barrierPhi (traceDomain d)
        TighterWindow.frobPair frobRidge logDetBarrier (featG X) β γ) (designMeasure (MatE d) n))
    (hsb : ∀ d n : ℕ, dR ≤ d → (d : ℝ) ^ 2 / 5 ≤ n → (n : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10 →
      KSRidgeSmallBall (gaussianSample d n) (psdTraceSet d) (fun v => wArr v) c
        (A * Real.log d) (ENNReal.ofReal (2 * Real.exp (-(q0 ^ 2 * n / 8)))))
    {K : ℝ} (hK : upperK0 Cm A < K) :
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
    (tendsto_natCast_mul_fK hKpos).eventually_ge_atTop 252,
    (tendsto_mul_gammaU (mPlus (fK K)) (hmem.mono fun d hd => hd.1)).eventually_ge_atTop n0, hexp,
    eventually_ge_atTop (max 5 dR)] with d hmd hhalf hfd hng he hdge
  have hd5 : 5 ≤ d := le_trans (le_max_left _ _) hdge
  have hdR : dR ≤ d := le_trans (le_max_right _ _) hdge
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hγ : 0 < gammaU d := by
    unfold gammaU upperGamma; exact div_pos (upperBeta_pos hd0 (logScale_pos d)) hd0
  have hn0 : (0 : ℝ) < mPlus (fK K) d := lt_of_lt_of_le (by positivity) hmd.1
  have hn1 : 1 ≤ mPlus (fK K) d := by exact_mod_cast hn0
  have hfd2 : 252 ≤ fK K d * (d : ℝ) ^ 2 := by
    have h1 : (d : ℝ) * fK K d ≤ fK K d * (d : ℝ) ^ 2 := by
      have := fK_pos hKpos hd1
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      nlinarith
    linarith
  have he' : Real.exp (-(fK K d ^ 2 * (d : ℝ) ^ 2 / 392)) < 1 / 2 := by
    have : -(fK K d ^ 2 * (d : ℝ) ^ 2 / 392) = -(1 / 392 * fK K d ^ 2 * (d : ℝ) ^ 2) := by ring
    rw [this]; exact he
  have hβ := betaU_pos hd1
  have hβ1 := betaU_le_one hd1
  exact upper_fixed_integrated hCv hA hc hd5 hmd.1 hmd.2 hβ hβ1 hγ (hU_pos hd1)
    (gammaU_mul hd1) (betaU_mul_logScale d) (mean_term_le hd1 hCm hmd.1) (fK_pos hKpos hd1)
    hhalf.le hfd2 (le_mPlus (f := fK K) (d := d))
    (mPlus_lt (f := fK K) (d := d) (by linarith [fK_pos hKpos hd1])).le he'
    (slack_sq K hd0 (logScale_pos d)) hK2 (hG d) (hwidth d hd5)
    (hmean d _ _ _ hd1 hn1 hβ hβ1 hγ hng) (hvar d _ _ _ hd1 hn1 hβ hβ1 hγ hng)
    (hL2 d _ _ _ hd1 hn1 hβ hβ1 hγ hng) (hintG d _ _ _ hd1 hn1 hβ hβ1 hγ hng)
    (hsb d _ hdR hmd.1 hmd.2)

/-- **Upper window, integrated** (conditional only on Gordon's escape theorem, the PSD-cone width,
and A06's KS hypotheses with their measurability side conditions): for `K > K₀`, eventually
`(1 + f_K(d)) μ_d ≤ m(d)` implies `fitProb d (m d) → 0`. -/
theorem upper_tendsto_zero_integrated {Cm Cv n0 A c q0 : ℝ} {dR : ℕ} (hCm : 0 ≤ Cm)
    (hCv : 0 ≤ Cv) (hA : 0 < A) (hc : 0 < c) (hq0 : 0 < q0)
    (hG : ∀ d : ℕ, GordonEscapeStatement (MatE d))
    (hwidth : ∀ d : ℕ, 5 ≤ d → gaussWidth (psdSphere d) ≤ Real.sqrt (muD d))
    (hmean : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
      KSMeanBound (gaussianSample d n) (designMeasure (MatE d) n) (traceDomain d)
        logDetBarrier β γ (fun v => wArr v) (fun X => featG (d := d) X)
        (Cm / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n)))
    (hvar : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
      KSVarianceW (gaussianSample d n) (traceDomain d) logDetBarrier β γ
        (fun v => wArr v) (Cv / (β ^ 2 * n)))
    (hL2 : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
      MemLp (fun v : Fin n → Fin d → ℝ => barrierPhi (traceDomain d) TighterWindow.frobPair
        frobRidge logDetBarrier (wArr v) β γ) 2 (gaussianSample d n))
    (hintG : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
      Integrable (fun X : Fin n → MatE d => barrierPhi (traceDomain d)
        TighterWindow.frobPair frobRidge logDetBarrier (featG X) β γ) (designMeasure (MatE d) n))
    (hsb : ∀ d n : ℕ, dR ≤ d → (d : ℝ) ^ 2 / 5 ≤ n → (n : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10 →
      KSRidgeSmallBall (gaussianSample d n) (psdTraceSet d) (fun v => wArr v) c
        (A * Real.log d) (ENNReal.ofReal (2 * Real.exp (-(q0 ^ 2 * n / 8))))) :
    0 < upperK0 Cm A ∧ ∀ K : ℝ, upperK0 Cm A < K → ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop, (1 + fK K d) * center d ≤ m d) →
        Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := by
  refine ⟨Real.sqrt_pos.2 (by have := Real.sqrt_nonneg 5; positivity), fun K hK m hm => ?_⟩
  have h0 : Tendsto (fun d => fitProb d (mPlus (fK K) d)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_upper_bound (Cv := Cv) hq0 K) (Eventually.of_forall fun _ => zero_le)
      (upper_quantitative_integrated hCm hCv hA hc hG hwidth hmean hvar hL2 hintG hsb hK)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm] with d hd
  exact fitProb_antitone d (mPlus_le_of_le hd)

end EllipsoidFitting.TighterWindow.Upper
