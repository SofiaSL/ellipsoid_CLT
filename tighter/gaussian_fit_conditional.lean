import tighter.gaussian_design

/-!
# FIT_G, probabilistic statement — CONDITIONAL on Gordon's min-max theorem

**Status: conditional.** The theorem `fit_conditional` takes three explicit named hypotheses:

* `hG : GordonMinMaxStatement (MatE d)` — the lower tail of Gordon's Gaussian min-max theorem
  (Gordon 1985/1988; MW Lemma 2.3, `P ≤ 2 exp(-t²/4)`), in event form: for every compact nonempty
  `T` in the unit sphere and `t ≥ 0`,
  `P(∃ z ∈ S^{k-1}, ∀ v ∈ T, ∑ zᵢ ⟨Xᵢ, v⟩ ≤ w(T) - E‖g_k‖ - t) ≤ 2 exp(-t²/4)`. (The usual
  statement bounds `P(inf_z sup_{v ∈ T} … ≤ …)`, whose event contains ours.) **Foundational, not
  in Mathlib.**
* `hmean : E‖g_k‖ ≤ √k` — Jensen plus `E‖g‖² = k` (not yet formalized).
* `hwidth : w(B' ∩ S_F) ≥ (1/2 - s) d - 4 s √d - 2`, `s = f/16` — the **corrected** width bound of
  the audit (the uncorrected `-3` version dropped `-4 s √d`). Its proof (prose) takes the
  expectation of the pointwise bound `⟨Z, P_s⟩ ≥ ‖Z₊‖_F - s d - 4 s √d`, which *is* formalized here
  as `witness_mem_T` (with `P_s ∈ T_κ ⊆ B' ∩ S_F`, `ofMat_targetT_subset`), and adds the
  probabilistic inputs (Davidson–Szarek operator norm, chi-square Frobenius bounds,
  `E‖Z₊‖_F ≥ √(D_d/2 - 1)`), which are not yet formalized. Monotonicity of the width
  (`T_κ ⊆ B' ∩ S_F`) means the audited bound for `T_κ` implies this one.

Proved here: the corrected margin `w - √k ≥ f d/8` (`fit_width_margin`), the deviation
`t = f d/16`, the tail `2 exp(-f² d²/1024)`, the normalization of `z`, the convex separation step
on the compact convex box `B'`, the rescaling and the spectral constants.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-- **Gordon's min-max lower tail (event form), stated as a hypothesis.** -/
def GordonMinMaxStatement (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (k : ℕ) (T : Set E), IsCompact T → T.Nonempty → (∀ v ∈ T, ‖v‖ = 1) → ∀ t : ℝ, 0 ≤ t →
    designMeasure E k
        {X | ∃ z : Fin k → ℝ, ∑ i, z i ^ 2 = 1 ∧
          ∀ v ∈ T, ∑ i, z i * ⟪X i, v⟫ ≤ gaussWidth T - gaussNormMean k - t} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 4))

variable {d : ℕ}

/-- The well-conditioned fit event of FIT_G for the features `featG X`. -/
def HasWellConditionedFit {k : ℕ} (d : ℕ) (f : ℝ) (X : Fin k → MatE d) : Prop :=
  ∃ RG : Mat d, RG.trace = d ∧ (∀ i, frobInner (featG X i) RG = 0) ∧ LoewnerLB RG (f / 49) ∧
    LoewnerUB RG (1225 / f) ∧ frobInner RG RG ≤ 625 * d

/-- **FIT_G (conditional).** At `n = k ≤ (1-f) μ_d`, `0 < f ≤ 1`, `d ≥ 64`, `f d ≥ 72`: with
probability at least `1 - 2 exp(-f² d²/1024)`, there is `R_G` with `Tr R_G = d`,
`⟨Gᵢ, R_G⟩ = 0` for all `i`, spectrum in `[f/49, 1225/f]` and `‖R_G‖_F ≤ 25 √d`. (The
`C exp(-c d)` term of the source is inside the proof of the width hypothesis.) -/
theorem fit_conditional (hG : GordonMinMaxStatement (MatE d)) {k : ℕ} {f : ℝ}
    (hd : 64 ≤ d) (hf0 : 0 < f) (hf1 : f ≤ 1) (hfd : 72 ≤ f * d)
    (hk : (k : ℝ) ≤ (1 - f) * muD d)
    (hmean : gaussNormMean k ≤ Real.sqrt k)
    (hwidth : (1 / 2 - f / 16) * d - 4 * (f / 16) * Real.sqrt d - 2 ≤ gaussWidth (boxSphere d f)) :
    designMeasure (MatE d) k {X | ¬ HasWellConditionedFit d f X} ≤
      ENNReal.ofReal (2 * Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 1024))) := by
  have hd0 : 0 < d := by omega
  set r := Real.sqrt d
  have hr2 : r ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg _)
  have hr8 : 8 ≤ r := by
    rw [show (8 : ℝ) = Real.sqrt 64 by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  set t := f * d / 16 with ht
  have ht0 : 0 ≤ t := by positivity
  set w := gaussWidth (boxSphere d f)
  set a := gaussNormMean k
  have hmarg := fit_width_margin (d := d) (n := k) hr2 hr8 hf0 hf1 hfd hk hmean hwidth
  have hθ : t ≤ w - a - t := by rw [ht]; linarith
  have htpos : 0 < t := by positivity
  set S : Set (Fin k → MatE d) := {X | ∃ z : Fin k → ℝ, ∑ i, z i ^ 2 = 1 ∧
    ∀ v ∈ boxSphere d f, ∑ i, z i * ⟪X i, v⟫ ≤ w - a - t}
  have hsub : {X : Fin k → MatE d | ¬ HasWellConditionedFit d f X} ⊆ S := by
    intro X hX
    by_contra hnot
    apply hX
    -- the separation hypothesis on `B'`
    have pow_pos_of_ne_zero' : ∀ {x : ℝ}, x ≠ 0 → 0 < x ^ 2 := fun hx => by positivity
    have hmargin : ∀ z : Fin k → ℝ, z ≠ 0 →
        ∃ R ∈ fitBox d f, 0 ≤ ∑ i, z i * frobInner (toMat (X i)) R := by
      intro z hz
      set ρ := Real.sqrt (∑ i, z i ^ 2)
      have hpos : 0 < ∑ i, z i ^ 2 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
        exact lt_of_lt_of_le (pow_pos_of_ne_zero' hi)
          (Finset.single_le_sum (f := fun i => z i ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ i))
      have hρ : 0 < ρ := Real.sqrt_pos.mpr hpos
      set z' : Fin k → ℝ := fun i => z i / ρ
      have hz' : ∑ i, z' i ^ 2 = 1 := by
        simp only [z', div_pow, ← Finset.sum_div]
        rw [Real.sq_sqrt hpos.le, div_self hpos.ne']
      have : ¬ ∀ v ∈ boxSphere d f, ∑ i, z' i * ⟪X i, v⟫ ≤ w - a - t := fun h => hnot ⟨z', hz', h⟩
      push Not at this
      obtain ⟨v, hv, hlt⟩ := this
      refine ⟨toMat v, hv.1, ?_⟩
      have e : ∑ i, z i * frobInner (toMat (X i)) (toMat v) = ρ * ∑ i, z' i * ⟪X i, v⟫ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        rw [show v = ofMat (toMat v) from (ofMat_toMat v).symm, inner_ofMat, toMat_ofMat]
        simp only [z']; field_simp
      rw [e]
      exact mul_nonneg hρ.le (by linarith)
    obtain ⟨RG, h1, h2, h3, h4, h5⟩ := fit_of_box_margin hd0 (fun i => toMat (X i)) hf0 hf1 hmargin
    refine ⟨RG, h1, fun i => ?_, h3, h4, h5⟩
    simp only [featG]
    rw [frobInner_smul_left, frobInner_symPart _ h3.1, h2 i, mul_zero]
  calc designMeasure (MatE d) k _ ≤ designMeasure (MatE d) k S := measure_mono hsub
    _ ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 4)) :=
        hG k _ (isCompact_boxSphere f) (boxSphere_nonempty hd0 hf0) (fun v hv => hv.2) t ht0
    _ = ENNReal.ofReal (2 * Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 1024))) := by
        rw [neg_div, ht, fit_tail_exponent]

end EllipsoidFitting.TighterWindow
