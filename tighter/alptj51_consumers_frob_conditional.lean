import tighter.alptj51_consumers_bounded_conditional

/-!
# KS (45), Frobenius form, from the centered ALPTJ Theorem 5.1 (worker A16; conditional on `ALPTJ51c`)

* `integral_featVec`: the feature rows `vec(g gᵀ - I)` are centered.
* `prob_not_rip_feat51`: A04's `prob_not_rip_feat` with the hypothesis `ALPTJ33Boundedc`.
* `ksFrobUpperHyp_of_alptj51c : ALPTJ51c → KSFrobUpperHyp`.

The result is uniform in `n ≤ A₀ p²` because `ALPTJ51c` is applied only at the largest sample size
`⌊A₀ p²⌋`. Smaller samples follow by subsample monotonicity (`prob_mono_of_restrict`).
-/

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-! ## Centering -/

theorem integral_sq_gaussianReal_one : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_eq_integral (X := id) (μ := gaussianReal 0 1) measurable_id.aemeasurable
  rw [variance_id_gaussianReal] at h
  simp only [id, integral_id_gaussianReal, sub_zero] at h
  exact_mod_cast h.symm

theorem integral_coord_mul_coord {d : ℕ} (a b : Fin d) :
    ∫ g, g a * g b ∂stdGaussianPoint d = if a = b then 1 else 0 := by
  set f : Fin d → ℝ → ℝ := fun k x => (if k = a then x else 1) * (if k = b then x else 1)
  have hprod : ∀ g : Fin d → ℝ, ∏ k, f k (g k) = g a * g b := by
    intro g
    simp only [f, Finset.prod_mul_distrib]
    rw [Finset.prod_ite_eq' Finset.univ a (fun k => g k), Finset.prod_ite_eq' Finset.univ b]
    simp
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin d => gaussianReal 0 1) f
  simp_rw [hprod] at h
  unfold stdGaussianPoint
  rw [h]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, Finset.prod_eq_single a]
    · simp only [f, ite_true, ← sq]; exact integral_sq_gaussianReal_one
    · intro k _ hk; simp [f, hk]
    · simp
  · simp only [hab, ite_false]
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    show ∫ x, (if a = a then x else 1) * (if a = b then x else 1) ∂gaussianReal 0 1 = 0
    simp [hab]

theorem integral_featVec {d : ℕ} (k : Fin (d * d)) :
    ∫ x, x k ∂((stdGaussianPoint d).map featVec) = 0 := by
  rw [integral_map measurable_featVec.aemeasurable (continuous_apply k).aestronglyMeasurable]
  simp only [featVec, Matrix.sub_apply, vecMulVec_apply, Matrix.one_apply]
  have hint : ∀ a b : Fin d, Integrable (fun g : Fin d → ℝ => g a * g b) (stdGaussianPoint d) := by
    intro a b
    by_contra hni
    have := integral_undef hni
    rw [integral_coord_mul_coord] at this
    by_cases hab : a = b
    · simp [hab] at this
    · -- in the off-diagonal case use integrability of the squares
      have ha := (integrable_of_integral_eq_one (μ := stdGaussianPoint d) (f := fun g => g a * g a)
        (by rw [integral_coord_mul_coord]; simp))
      have hb := (integrable_of_integral_eq_one (μ := stdGaussianPoint d) (f := fun g => g b * g b)
        (by rw [integral_coord_mul_coord]; simp))
      refine hni (((ha.add hb).div_const 2).mono' (by fun_prop) (ae_of_all _ fun g => ?_))
      rw [Real.norm_eq_abs, abs_mul]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (|g a| - |g b|), sq_abs (g a), sq_abs (g b)]
  rw [integral_sub (hint _ _) (integrable_const _), integral_coord_mul_coord]
  simp

/-! ## The probabilistic core -/

theorem prob_not_rip_feat51 {C c : ℝ} (hC : 0 < C) (hc : 0 < c) {A0 : ℝ} (hA0 : 1 ≤ A0)
    (hALP : ALPTJ33Boundedc (1 + Real.log A0) C c)
    {p N : ℕ} (hp : 10 ≤ p) (hN : 1 ≤ N) (hNA : (N : ℝ) ≤ A0 * (p * p : ℕ)) :
    stdGaussianSample p N {z | ¬ RIPLe (fun i => featVec (z i)) (min N (p * p))
        (C * (8 * 2 + 2) ^ 2 * (1 + Real.log A0) + 1 / 2)} ≤
      ENNReal.ofReal (C * Real.exp (-(c * 2 * Real.sqrt (min N (p * p) : ℕ))) +
        4 * N * Real.exp (-((p : ℝ) / 1000))) := by
  set n := p * p
  set mm := min N n
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hmm1 : 1 ≤ mm := le_min hN hn1
  have : ∀ i : Fin N, IsProbabilityMeasure ((stdGaussianPoint p).map (featVec (d := p))) :=
    fun _ => (Measure.isProbabilityMeasure_map_iff measurable_featVec.aemeasurable).mpr inferInstance
  obtain ⟨hr1, hr2⟩ := rate_general_le hA0 hN hn1 hNA
  have h := hALP n N mm (fun _ => (stdGaussianPoint p).map featVec) 8 (1 / 2) 2 2 hmm1
    (min_le_left _ _) (min_le_right _ _) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hr1 (fun _ k => integral_featVec k) (fun i y hy => psi1_featVec y hy)
  set δ := C * (8 * 2 + 2) ^ 2 * (Real.sqrt ((mm : ℝ) / n) * alptjLog n N mm) + 1 / 2
  have hδ : δ ≤ C * (8 * 2 + 2) ^ 2 * (1 + Real.log A0) + 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hr1 (by positivity : (0 : ℝ) ≤ C * (8 * 2 + 2) ^ 2)
    simp only [δ]; linarith
  set F : (Fin N → Fin p → ℝ) → (Fin N → Fin n → ℝ) := fun v i => featVec (v i)
  have hF : Measurable F := measurable_pi_iff.mpr fun i =>
    measurable_featVec.comp (measurable_pi_apply i)
  have hS1 : MeasurableSet {x : Fin n → ℝ | 2 * Real.sqrt n ≤ Real.sqrt (∑ k, x k ^ 2)} :=
    measurableSet_le measurable_const (by fun_prop)
  have hS2 : MeasurableSet {x : Fin n → ℝ | (1 / 2 : ℝ) ≤ |(∑ k, x k ^ 2) / n - 1|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hN1 := pi_exists_le (fun _ : Fin N => (stdGaussianPoint p).map featVec) hS1
    (b := ENNReal.ofReal (2 * Real.exp (-((p : ℝ) / 1000)))) fun _ =>
      featVec_bad_le hp hS1 fun g hg hx => by
        have := (featVec_norm_good hp hg).2
        change 2 * Real.sqrt n ≤ Real.sqrt (∑ k, featVec g k ^ 2) at hx
        linarith
  have hN2 := pi_exists_le (fun _ : Fin N => (stdGaussianPoint p).map featVec) hS2
    (b := ENNReal.ofReal (2 * Real.exp (-((p : ℝ) / 1000)))) fun _ =>
      featVec_bad_le hp hS2 fun g hg hx => by
        have := (featVec_norm_good hp hg).1
        change (1 / 2 : ℝ) ≤ |(∑ k, featVec g k ^ 2) / n - 1| at hx
        linarith
  have hexp : C * Real.exp (-(c * 2 * Real.sqrt mm * alptjLog n N mm)) ≤
      C * Real.exp (-(c * 2 * Real.sqrt mm)) := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    have : c * 2 * Real.sqrt mm * 1 ≤ c * 2 * Real.sqrt mm * alptjLog n N mm :=
      mul_le_mul_of_nonneg_left hr2 (by positivity)
    linarith
  have e1 : (N : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-((p : ℝ) / 1000))) =
      ENNReal.ofReal (N * (2 * Real.exp (-((p : ℝ) / 1000)))) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc stdGaussianSample p N {z | ¬ RIPLe (fun i => featVec (z i)) mm
        (C * (8 * 2 + 2) ^ 2 * (1 + Real.log A0) + 1 / 2)}
      ≤ stdGaussianSample p N (F ⁻¹' {X | ¬ RIPLe X mm δ}) :=
        measure_mono fun z hz hr => hz (RIPLe.mono hr hδ)
    _ ≤ ((stdGaussianSample p N).map F) {X | ¬ RIPLe X mm δ} :=
        Measure.le_map_apply hF.aemeasurable _
    _ = Measure.pi (fun _ : Fin N => (stdGaussianPoint p).map featVec) {X | ¬ RIPLe X mm δ} := by
        rw [stdGaussianSample_map_feat]
    _ ≤ _ := h
    _ ≤ ENNReal.ofReal (C * Real.exp (-(c * 2 * Real.sqrt mm))) +
          N * ENNReal.ofReal (2 * Real.exp (-((p : ℝ) / 1000))) +
          N * ENNReal.ofReal (2 * Real.exp (-((p : ℝ) / 1000))) :=
        add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hexp)
          (le_trans (measure_mono fun X hX => hX) hN1)) (le_trans (measure_mono fun X hX => hX) hN2)
    _ = _ := by
        rw [e1, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **KS (45), Frobenius form, uniform in `n ≤ A₀ p²`, from the centered ALPTJ Theorem 5.1.** -/
theorem ksFrobUpperHyp_of_alptj51c (hA : ALPTJ51c) : KSFrobUpperHyp := by
  intro A0 hA0
  set A1 := max A0 1
  have hA1 : 1 ≤ A1 := le_max_right _ _
  obtain ⟨C, c, hC, hc, hALP⟩ :=
    alptj33Boundedc_of_51c hA (R := 1 + Real.log A1) (by have := Real.log_nonneg hA1; linarith)
  set δ := C * (8 * 2 + 2) ^ 2 * (1 + Real.log A1) + 1 / 2
  have hδ : 0 ≤ δ := by have := Real.log_nonneg hA1; positivity
  set B := (A1 + 1) * (1 + δ)
  have hB : 0 < B := by positivity
  refine ⟨Real.sqrt B, Real.sqrt_pos.mpr hB, ?_⟩
  set Nmax : ℕ → ℕ := fun p => ⌊A0 * (p : ℝ) ^ 2⌋₊
  set g : ℕ → ℝ := fun p => C * Real.exp (-(c * 2 * Real.sqrt (min (Nmax p) (p * p) : ℕ))) +
    4 * Nmax p * Real.exp (-((p : ℝ) / 1000))
  set φ : ℕ → ℝ≥0∞ := fun p => if 10 ≤ p ∧ 1 ≤ Nmax p then ENNReal.ofReal (g p) else 1
  refine ⟨φ, ?_, ?_⟩
  · -- `φ → 0`
    have hNmax : Tendsto (fun p => (Nmax p : ℝ)) atTop atTop := by
      have h0 : Tendsto (fun p : ℕ => A0 * (p : ℝ) ^ 2) atTop atTop :=
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop hA0
      have h1 : Tendsto (fun p : ℕ => A0 * (p : ℝ) ^ 2 - 1) atTop atTop := by
        have := h0.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
        simpa [sub_eq_add_neg] using this
      refine tendsto_atTop_mono (fun p => ?_) h1
      have := Nat.lt_floor_add_one (A0 * (p : ℝ) ^ 2)
      simp only [Nmax]; linarith
    have hmin : Tendsto (fun p => ((min (Nmax p) (p * p) : ℕ) : ℝ)) atTop atTop := by
      have hpp : Tendsto (fun p : ℕ => ((p * p : ℕ) : ℝ)) atTop atTop := by
        push_cast; exact tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [tendsto_atTop.1 hNmax b, tendsto_atTop.1 hpp b] with p h1 h2
      rw [Nat.cast_min]
      exact le_min h1 h2
    have h1 : Tendsto (fun p => C * Real.exp (-(c * 2 * Real.sqrt (min (Nmax p) (p * p) : ℕ))))
        atTop (𝓝 0) := by
      have hs := Real.tendsto_sqrt_atTop.comp hmin
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hs.const_mul_atTop (by positivity : (0 : ℝ) < c * 2))).const_mul C
      simpa [Function.comp_def] using this
    have h2 : Tendsto (fun p : ℕ => 4 * (Nmax p : ℝ) * Real.exp (-((p : ℝ) / 1000))) atTop
        (𝓝 0) := by
      have hx : Tendsto (fun p : ℕ => (p : ℝ) / 1000) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
      have hb := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hx).const_mul
        (4 * A0 * 1000 ^ 2)
      rw [mul_zero] at hb
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
        (Eventually.of_forall fun p => by positivity) (Eventually.of_forall fun p => ?_)
      have hN : (Nmax p : ℝ) ≤ A0 * (p : ℝ) ^ 2 := Nat.floor_le (by positivity)
      simp only [Function.comp_apply]
      have : 4 * (Nmax p : ℝ) * Real.exp (-((p : ℝ) / 1000)) ≤
          4 * (A0 * (p : ℝ) ^ 2) * Real.exp (-((p : ℝ) / 1000)) := by gcongr
      calc _ ≤ 4 * (A0 * (p : ℝ) ^ 2) * Real.exp (-((p : ℝ) / 1000)) := this
        _ = _ := by ring
    have hg : Tendsto g atTop (𝓝 0) := by
      have := h1.add h2
      rw [add_zero] at this
      exact this
    have hev : ∀ᶠ p in atTop, φ p = ENNReal.ofReal (g p) := by
      have hN1 : ∀ᶠ p in atTop, 1 ≤ Nmax p := by
        have := hNmax.eventually_ge_atTop 1
        filter_upwards [this] with p hp; exact_mod_cast hp
      filter_upwards [eventually_ge_atTop 10, hN1] with p hp hN
      simp [φ, hp, hN]
    have := (ENNReal.tendsto_ofReal hg)
    rw [ENNReal.ofReal_zero] at this
    exact this.congr' (hev.mono fun p hp => hp.symm)
  · intro p n hn
    by_cases hp : 10 ≤ p ∧ 1 ≤ Nmax p
    · obtain ⟨hp10, hN1⟩ := hp
      have hnN : n ≤ Nmax p := Nat.le_floor hn
      have hNA : (Nmax p : ℝ) ≤ A1 * (p * p : ℕ) := by
        have : (Nmax p : ℝ) ≤ A0 * (p : ℝ) ^ 2 := Nat.floor_le (by positivity)
        push_cast
        nlinarith [le_max_left A0 1, sq_nonneg (p : ℝ)]
      have hcore := prob_not_rip_feat51 hC hc hA1 hALP hp10 hN1 hNA
      have hmeas : MeasurableSet {z : Fin n → Fin p → ℝ | ¬ FrobUpperGood (Real.sqrt B) z} :=
        (isClosed_frobUpperGood _).measurableSet.compl
      refine (prob_mono_of_restrict hnN hmeas (SN := FrobUpperGood (Real.sqrt B))
        fun z hz => frobUpperGood_restrict hnN hz).trans ?_
      have hp0 : 0 < p := by omega
      have hsub : {z : Fin (Nmax p) → Fin p → ℝ | ¬ FrobUpperGood (Real.sqrt B) z} ⊆
          {z | ¬ RIPLe (fun i => featVec (z i)) (min (Nmax p) (p * p)) δ} := by
        intro z hz hrip
        refine hz (frobUpperGood_of_rip hp0 hδ (RIPLe.of_min hrip) ?_ hB.le)
        have hNp : (Nmax p : ℝ) / (p * p : ℕ) ≤ A1 := by
          rw [div_le_iff₀ (by positivity)]; exact hNA
        push_cast at hNp ⊢
        have hp2 : ((p : ℝ) * p) = (p : ℝ) ^ 2 := by ring
        rw [hp2] at hNp ⊢
        simp only [B]
        have : (0 : ℝ) ≤ (1 + δ) * (p : ℝ) ^ 2 := by positivity
        nlinarith
      refine (measure_mono hsub).trans (hcore.trans ?_)
      simp only [φ, hp10, hN1, and_self, ite_true, g]
      exact le_rfl
    · simp only [φ, hp, ite_false]
      exact prob_le_one

end EllipsoidFitting.TighterWindow
