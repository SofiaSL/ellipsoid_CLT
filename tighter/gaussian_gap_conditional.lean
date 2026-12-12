import tighter.gaussian_design

/-!
# GAP_G, probabilistic statement — CONDITIONAL on Gordon's escape theorem

**Status: conditional.** The theorem `gap_conditional` takes three explicit named hypotheses:

* `hG : GordonEscapeStatement (MatE d)` — Gordon's escape-through-the-mesh theorem with Gaussian
  concentration (Gordon 1988; MW Lemma 2.4, eq. (17)), in event form: for every compact nonempty
  `T` in the unit sphere and `t ≥ 0`,
  `P(∃ v ∈ T, ‖(⟨Yⱼ, v⟩)ⱼ‖₂ ≤ E‖g_k‖ - w(T) - t) ≤ exp(-t²/2)` for an i.i.d. standard Gaussian
  design `Y₁, …, Y_k`. (The usual statement bounds `P(min_{v ∈ T} ‖Y v‖ ≤ …)`, whose event
  contains ours; so the standard theorem implies this hypothesis.) **Foundational, not in Mathlib.**
* `hmean : √(n - 3) ≤ E‖g_{n-1}‖` — a Gaussian norm moment bound (provable from
  `E‖g‖² = k`, `E‖g‖⁴ = k² + 2k` and Hölder; not yet formalized).
* `hwidth : w(PSD ∩ S_F) ≤ √μ_d` — the PSD-cone width (`sup = ‖Γ₊‖_F`, Jensen and the symmetry
  `Γ ↦ -Γ`; not yet formalized).

Everything else is proved: the rotation (orthogonal Householder `H` with first row `𝟙/√n`, the
rotation invariance of the design and the deletion of the first row,
`tighter/gaussian_rotation.lean`), the centering identity, the Frobenius bound on `R_d`, the
scale/normalization bookkeeping and the margin arithmetic (with the margin `f d/7`, deviation
`t = f d/14`, tail `exp(-f² d²/392)`).
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-- **Gordon's escape theorem (event form), stated as a hypothesis.** -/
def GordonEscapeStatement (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (k : ℕ) (T : Set E), IsCompact T → T.Nonempty → (∀ v ∈ T, ‖v‖ = 1) → ∀ t : ℝ, 0 ≤ t →
    designMeasure E k
        {Y | ∃ v ∈ T, Real.sqrt (∑ j, ⟪Y j, v⟫ ^ 2) ≤ gaussNormMean k - gaussWidth T - t} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2))

variable {d : ℕ}

theorem rotate_inner {k : ℕ} (O : Matrix (Fin k) (Fin k) ℝ) (X : Fin k → MatE d) (v : MatE d)
    (j : Fin k) : ⟪rotate O X j, v⟫ = (O *ᵥ fun i => ⟪X i, v⟫) j := by
  simp [rotate, sum_inner, real_inner_smul_left, mulVec, dotProduct]

/-- **GAP_G (conditional).** At `n = k + 1 ∈ [(1+f) μ_d, (1+f) μ_d + 1]`, `0 < f ≤ 1/2`, `d ≥ 5`,
`f d² ≥ 252`: with probability at least `1 - exp(-f² d²/392)`, every PSD `R` with `Tr R = d` and
every intercept `c` has `(1/(2n)) ∑ (c - ⟨Gᵢ, R⟩)² ≥ f²/98`, where `Gᵢ = √(2/d) Γᵢ` are the
Frobenius-Gaussian features. (So `Φ_G(R_d°) ≥ Φ_G(R_d) ≥ f²/98`.) -/
theorem gap_conditional (hG : GordonEscapeStatement (MatE d)) {k : ℕ} {f : ℝ}
    (hd : 5 ≤ d) (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hfd : 252 ≤ f * (d : ℝ) ^ 2)
    (hn_lo : (1 + f) * muD d ≤ ((k + 1 : ℕ) : ℝ))
    (hn_hi : ((k + 1 : ℕ) : ℝ) ≤ (1 + f) * muD d + 1)
    (hmean : Real.sqrt (((k + 1 : ℕ) : ℝ) - 3) ≤ gaussNormMean k)
    (hwidth : gaussWidth (psdSphere d) ≤ Real.sqrt (muD d)) :
    designMeasure (MatE d) (k + 1)
        {X | ∃ R : Mat d, R.PosSemidef ∧ R.trace = d ∧ ∃ c : ℝ, gapLoss (featG X) R c < f ^ 2 / 98}
      ≤ ENNReal.ofReal (Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392))) := by
  have hd0 : 0 < d := by omega
  set t := f * d / 14 with ht
  have ht0 : 0 ≤ t := by positivity
  set θ := gaussNormMean k - gaussWidth (psdSphere d) - t with hθdef
  have hθ : t ≤ θ := by
    have := gap_escape_margin (d := d) (by exact_mod_cast (show 4 ≤ d by omega)) hf0 hf1 hfd hn_lo
    rw [hθdef, ht]; linarith
  set O := householder k
  obtain ⟨hO, hO0⟩ := householder_spec k
  set S : Set (Fin k → MatE d) :=
    {Y | ∃ v ∈ psdSphere d, Real.sqrt (∑ j, ⟪Y j, v⟫ ^ 2) ≤ θ}
  set F : (Fin (k + 1) → MatE d) → (Fin k → MatE d) := fun X j => rotate O X j.succ
  have hFm : Measurable F :=
    Measurable.of_eval fun j => (measurable_pi_apply j.succ).comp (measurable_rotate O)
  have hsub : {X : Fin (k + 1) → MatE d | ∃ R : Mat d, R.PosSemidef ∧ R.trace = d ∧
      ∃ c : ℝ, gapLoss (featG X) R c < f ^ 2 / 98} ⊆ F ⁻¹' S := by
    intro X hX
    by_contra hnot
    obtain ⟨R, hR, htr, c, hc⟩ := hX
    have hesc : ∀ R' : Mat d, R'.PosSemidef → frobInner R' R' = 1 →
        (f * d / 14) ^ 2 ≤ centeredSq (fun i => frobInner (symPart (toMat (X i))) R') := by
      intro R' hR' hR'F
      have hv : ofMat R' ∈ psdSphere d := by
        refine ⟨by rw [toMat_ofMat]; exact hR', ?_⟩
        have h := norm_sq_ofMat R'
        rw [hR'F] at h
        nlinarith [norm_nonneg (ofMat R'), sq_nonneg (‖ofMat R'‖ - 1)]
      have hlt : θ < Real.sqrt (∑ j, ⟪F X j, ofMat R'⟫ ^ 2) := by
        by_contra hle
        exact hnot ⟨ofMat R', hv, not_lt.mp hle⟩
      have hsym : R'.IsSymm := (isHermitian_iff_isSymm).mp hR'.1
      have hx : (fun i => frobInner (symPart (toMat (X i))) R') = fun i => ⟪X i, ofMat R'⟫ := by
        funext i; rw [frobInner_symPart _ hsym, inner_ofMat]
      rw [hx, centeredSq_eq_tail O hO (by simpa using hO0)]
      have hsq : ∑ j : Fin k, (O *ᵥ fun i => ⟪X i, ofMat R'⟫) j.succ ^ 2 =
          ∑ j, ⟪F X j, ofMat R'⟫ ^ 2 := by
        apply Finset.sum_congr rfl; intro j _
        simp only [F]; rw [rotate_inner]
      rw [hsq]
      have := (Real.lt_sqrt (by linarith)).mp (lt_of_le_of_lt hθ hlt)
      have e : t ^ 2 = (f * d / 14) ^ 2 := by rw [ht]
      linarith
    have key := gap_loss_lower_bound (fun i => symPart (toMat (X i))) hd hf1 (Nat.succ_pos k)
      hn_hi hesc hR htr c
    exact absurd hc (not_lt.mpr key)
  have hmap : (designMeasure (MatE d) (k + 1)).map F = designMeasure (MatE d) k := by
    have : F = (fun Y : Fin (k + 1) → MatE d => fun j : Fin k => Y j.succ) ∘ rotate O := rfl
    have hg : Measurable (fun Y : Fin (k + 1) → MatE d => fun j : Fin k => Y j.succ) :=
      Measurable.of_eval fun j => measurable_pi_apply j.succ
    rw [this, ← Measure.map_map hg (measurable_rotate O), designMeasure_map_rotate O hO,
      designMeasure_map_tail]
  calc designMeasure (MatE d) (k + 1) _ ≤ designMeasure (MatE d) (k + 1) (F ⁻¹' S) :=
        measure_mono hsub
    _ ≤ ((designMeasure (MatE d) (k + 1)).map F) S := Measure.le_map_apply hFm.aemeasurable S
    _ = designMeasure (MatE d) k S := by rw [hmap]
    _ ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) :=
        hG k _ isCompact_psdSphere (psdSphere_nonempty hd0) (fun v hv => hv.2) t ht0
    _ = ENNReal.ofReal (Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392))) := by
        rw [neg_div, ht, gap_tail_exponent]

end EllipsoidFitting.TighterWindow
