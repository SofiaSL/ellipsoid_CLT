import tighter.alptj51_consumers_frob_conditional
import tighter.exact_ks44fix_conditional

/-!
# KS (44), uniform in `m ≤ 3d²/10`, from the centered ALPTJ Theorem 5.1 (worker A16; conditional)

* `prob_not_gram51` (step 3): the Gram half of (44) from `ALPTJ33Boundedc 1`. Its rate is
  `≤ 4√C₀ θ_d ≤ 1` for large `d`.
* `ColBoundGaussianHyp`: the column half of (44), `‖X_I‖² ≤ C² d log² d` for all
  `|I| ≤ C₀ d log d`, for Gaussian points. It is stated so that it can be proved directly
  (step 4, `colBound_gaussian`), without ALPTJ. Theorem 5.1 is one log too weak here.
* `ks44UniformLog2Hyp_of_alptj51c_col : ALPTJ51c → ColBoundGaussianHyp → KS44UniformLog2Hyp`
  (step 5, modulo step 4).

Uniformity: both halves are applied only at the largest sample `⌊3d²/10⌋`. Smaller samples follow
by `prob_mono_of_restrict` and `ks44GoodLog2_restrict`.
-/

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d : ℕ}

/-- The column half of KS (44) for Gaussian points (step 4's target). -/
def ColBoundGaussianHyp : Prop :=
  ∀ C0 : ℝ, 0 < C0 → ∃ C : ℝ, 0 < C ∧ ∃ φ : ℕ → ℝ≥0∞, Tendsto φ atTop (𝓝 0) ∧
    ∀ d N : ℕ, N ≤ d * d →
      stdGaussianSample d N {v | ∃ I : Finset (Fin N), (I.card : ℝ) ≤ C0 * d * Real.log d ∧
        ¬ ColBound v I (C ^ 2 * d * Real.log d ^ 2)} ≤ φ d

/-- The Gram constant. -/
noncomputable def gram51Const (C C0 : ℝ) : ℝ := C * (8 * 2 + 2) ^ 2 * (4 * Real.sqrt C0) + 1

/-- **Step 3: the Gram half of (44)** from the bounded-rate ALPTJ at `R = 1`. -/
theorem prob_not_gram51 {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (hALP : ALPTJ33Boundedc 1 C c)
    {C0 : ℝ} (hC0 : 0 < C0) {N : ℕ} (hd10 : 10 ≤ d) (hL : 1 ≤ Real.log d)
    (hθ1 : Real.log d * Real.sqrt (Real.log d / d) < 1)
    (hθd : 4 / (d : ℝ) ≤ Real.log d * Real.sqrt (Real.log d / d))
    (hrate : 4 * Real.sqrt C0 * (Real.log d * Real.sqrt (Real.log d / d)) ≤ 1)
    (hdmm : d ≤ ⌊C0 * d * Real.log d⌋₊) (hmmN : ⌊C0 * d * Real.log d⌋₊ ≤ N) (hNn : N ≤ d * d) :
    stdGaussianSample d N {v | ¬ ∀ I : Finset (Fin N), (I.card : ℝ) ≤ C0 * d * Real.log d →
        GramRIP v I (gram51Const C C0 * Real.log d * Real.sqrt (Real.log d / d))} ≤
      ENNReal.ofReal (C * Real.exp (-(c * 2 * Real.sqrt d)) +
        2 * N * Real.exp (-((d : ℝ) / 1000)) + 2 * N * Real.exp (-(Real.log d ^ 3 / 256))) := by
  classical
  set mm := ⌊C0 * d * Real.log d⌋₊
  set θ := Real.log d * Real.sqrt (Real.log d / d)
  set L := Real.log d
  have hd0 : 0 < d := by omega
  have hm1 : 1 ≤ mm := le_trans (by omega) hdmm
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθd
  have hθsq : θ ^ 2 * d = L ^ 3 := by
    simp only [θ, L, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Real.log d / d)]
    field_simp
  set n := d * d
  have : ∀ i : Fin N, IsProbabilityMeasure ((stdGaussianPoint d).map (featVec (d := d))) :=
    fun _ => (Measure.isProbabilityMeasure_map_iff measurable_featVec.aemeasurable).mpr inferInstance
  have hrG := rate_gram hC0 (by omega) hL hm1 hmmN hNn (Nat.floor_le (by positivity))
  have hG := hALP n N mm (fun _ => (stdGaussianPoint d).map featVec) 8 θ 2 2 hm1 hmmN
    (hmmN.trans hNn) hθ0 hθ1 (by norm_num) (by norm_num) (hrG.trans hrate)
    (fun _ k => integral_featVec k) (fun i y hy => psi1_featVec y hy)
  set δG := C * (8 * 2 + 2) ^ 2 * (Real.sqrt ((mm : ℝ) / n) * alptjLog n N mm) + θ
  have hLG := alptjLog_ge_one hm1 hmmN (hmmN.trans hNn)
  have hδG0 : 0 ≤ δG := by
    have : 0 ≤ alptjLog n N mm := by linarith
    positivity
  set F : (Fin N → Fin d → ℝ) → (Fin N → Fin n → ℝ) := fun v i => featVec (v i)
  have hsub : {v : Fin N → Fin d → ℝ | ¬ ∀ I : Finset (Fin N), (I.card : ℝ) ≤ C0 * d * L →
      GramRIP v I (gram51Const C C0 * L * Real.sqrt (L / d))} ⊆ F ⁻¹' {X | ¬ RIPLe X mm δG} := by
    intro v hv hRG
    apply hv
    intro I hI
    have hImm : I.card ≤ mm := Nat.le_floor hI
    refine (gramRIP_of_rip hd0 hδG0 hRG hImm).mono' hδG0 ?_
    have h1 : δG ≤ gram51Const C C0 * θ := by
      have := mul_le_mul_of_nonneg_left hrG (by positivity : (0 : ℝ) ≤ C * (8 * 2 + 2) ^ 2)
      simp only [δG, gram51Const]; nlinarith
    calc δG ≤ gram51Const C C0 * θ := h1
      _ = gram51Const C C0 * L * Real.sqrt (L / d) := by simp only [θ]; ring
  have hF : Measurable F := measurable_pi_iff.mpr fun i =>
    measurable_featVec.comp (measurable_pi_apply i)
  have hS1 : MeasurableSet {x : Fin n → ℝ | 2 * Real.sqrt n ≤ Real.sqrt (∑ k, x k ^ 2)} :=
    measurableSet_le measurable_const (by fun_prop)
  have hS2 : MeasurableSet {x : Fin n → ℝ | θ ≤ |(∑ k, x k ^ 2) / n - 1|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hN1 := pi_exists_le (fun _ : Fin N => (stdGaussianPoint d).map featVec) hS1
    (b := ENNReal.ofReal (2 * Real.exp (-((d : ℝ) / 1000)))) fun _ =>
      featVec_bad_le hd10 hS1 fun g hg hx => by
        have := (featVec_norm_good hd10 hg).2
        change 2 * Real.sqrt n ≤ Real.sqrt (∑ k, featVec g k ^ 2) at hx
        linarith
  have hN2 := pi_exists_le (fun _ : Fin N => (stdGaussianPoint d).map featVec) hS2
    (b := ENNReal.ofReal (2 * Real.exp (-(θ ^ 2 * d / 256)))) fun _ => by
      rw [Measure.map_apply measurable_featVec hS2]
      refine le_trans (measure_mono fun g hg => ?_) (prob_chiSq_fine (by omega) hθ0 hθ1.le)
      by_contra hc'
      simp only [Set.mem_ofPred_eq, not_le] at hc'
      have := featVec_norm_fine hd10 hθ1.le hθd hc'
      change θ ≤ |(∑ k, featVec g k ^ 2) / n - 1| at hg
      linarith
  have hsq : Real.sqrt d ≤ Real.sqrt mm := Real.sqrt_le_sqrt (by exact_mod_cast hdmm)
  have hexpG : C * Real.exp (-(c * 2 * Real.sqrt mm * alptjLog n N mm)) ≤
      C * Real.exp (-(c * 2 * Real.sqrt d)) := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    have h1 : c * 2 * Real.sqrt d ≤ c * 2 * Real.sqrt mm :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h2 : c * 2 * Real.sqrt mm * 1 ≤ c * 2 * Real.sqrt mm * alptjLog n N mm :=
      mul_le_mul_of_nonneg_left hLG (by positivity)
    linarith
  have hθe : Real.exp (-(θ ^ 2 * d / 256)) = Real.exp (-(L ^ 3 / 256)) := by rw [hθsq]
  have eN : ∀ r : ℝ, 0 ≤ r → (N : ℝ≥0∞) * ENNReal.ofReal r = ENNReal.ofReal (N * r) := by
    intro r _; rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc _ ≤ stdGaussianSample d N (F ⁻¹' {X | ¬ RIPLe X mm δG}) := measure_mono hsub
    _ ≤ ((stdGaussianSample d N).map F) {X | ¬ RIPLe X mm δG} :=
        Measure.le_map_apply hF.aemeasurable _
    _ = Measure.pi (fun _ : Fin N => (stdGaussianPoint d).map featVec)
          {X | ¬ RIPLe X mm δG} := by rw [stdGaussianSample_map_feat]
    _ ≤ _ := hG
    _ ≤ ENNReal.ofReal (C * Real.exp (-(c * 2 * Real.sqrt d))) +
          N * ENNReal.ofReal (2 * Real.exp (-((d : ℝ) / 1000))) +
          N * ENNReal.ofReal (2 * Real.exp (-(θ ^ 2 * d / 256))) :=
        add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hexpG)
          (le_trans (measure_mono fun X hX => hX) hN1))
          (le_trans (measure_mono fun X hX => hX) hN2)
    _ = _ := by
        rw [hθe, eN _ (by positivity), eN _ (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ## Step 5 -/

/-- **KS (44) uniform in `m ≤ 3d²/10`, from `ALPTJ51c` and the Gaussian column bound.** -/
theorem ks44UniformLog2Hyp_of_alptj51c_col (hA : ALPTJ51c) (hcol : ColBoundGaussianHyp) :
    KS44UniformLog2Hyp := by
  obtain ⟨C, c, hC, hc, hALP⟩ := alptj33Boundedc_of_51c hA (R := 1) zero_le_one
  intro C0 hC0
  obtain ⟨Cc, hCc, φ, hφ, hφb⟩ := hcol C0 hC0
  set CG := gram51Const C C0
  have hCG : 0 < CG := by simp only [CG, gram51Const]; positivity
  set C44 := max CG Cc
  have hC44 : 0 < C44 := lt_of_lt_of_le hCG (le_max_left _ _)
  refine ⟨C44, hC44, fun m hm => ?_⟩
  set Nmax : ℕ → ℕ := fun d => ⌊3 * (d : ℝ) ^ 2 / 10⌋₊
  set g : ℕ → ℝ := fun d => C * Real.exp (-(c * 2 * Real.sqrt d)) +
    2 * (d : ℝ) ^ 2 * Real.exp (-((d : ℝ) / 1000)) +
    2 * (d : ℝ) ^ 2 * Real.exp (-(Real.log d ^ 3 / 256))
  have hlog : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hθsq : Tendsto (fun d : ℕ => Real.log d ^ 3 / (d : ℝ)) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  have hLd : Tendsto (fun d : ℕ => Real.log d / (d : ℝ)) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  have key : ∀ᶠ d in atTop, stdGaussianSample d (m d) {v | ¬ KS44GoodLog2 C44 C0 v}
      ≤ ENNReal.ofReal (g d) + φ d := by
    filter_upwards [hm, eventually_ge_atTop 16, hlog.eventually_ge_atTop 1,
      hlog.eventually_ge_atTop (1 / C0),
      hθsq.eventually (ge_mem_nhds (show (0:ℝ) < 1 / (16 * C0 + 1) by positivity)),
      hLd.eventually (ge_mem_nhds (show (0:ℝ) < 3 / (10 * C0) by positivity))]
      with d hmd hd16 hL hLC hθ2 hLd'
    have hd' : (16 : ℝ) ≤ d := by exact_mod_cast hd16
    have hd0 : (0 : ℝ) < d := by positivity
    set L := Real.log d
    set θ := L * Real.sqrt (L / d)
    have hθsq' : θ ^ 2 = L ^ 3 / d := by
      simp only [θ, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ L / d)]; ring
    have hθ0 : 0 ≤ θ := by positivity
    have h16 : 1 / (16 * C0 + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hθ1 : θ < 1 := by
      have : θ ^ 2 < 1 := by rw [hθsq']; linarith
      nlinarith
    have hrate : 4 * Real.sqrt C0 * θ ≤ 1 := by
      have hs : Real.sqrt C0 ^ 2 = C0 := Real.sq_sqrt hC0.le
      have h1 : (4 * Real.sqrt C0 * θ) ^ 2 ≤ 1 := by
        rw [mul_pow, mul_pow, hs, hθsq']
        have : L ^ 3 / d * (16 * C0 + 1) ≤ 1 := by
          rw [le_div_iff₀ (by positivity)] at hθ2; linarith
        nlinarith
      nlinarith [Real.sqrt_nonneg C0]
    have hθd : 4 / (d : ℝ) ≤ θ := by
      have h1 : Real.sqrt (1 / d) ≤ Real.sqrt (L / d) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hL hd0.le)
      have h2 : Real.sqrt (L / d) ≤ θ := by
        simp only [θ]; nlinarith [Real.sqrt_nonneg (L / d)]
      have h3 : 4 / (d : ℝ) ≤ Real.sqrt (1 / d) := by
        rw [Real.le_sqrt (by positivity) (by positivity), div_pow, div_le_div_iff₀ (by positivity)
          hd0]
        nlinarith
      linarith
    have hCL : 1 ≤ C0 * L := by
      rw [div_le_iff₀ hC0] at hLC; linarith
    have hdmm : d ≤ ⌊C0 * d * L⌋₊ := by
      apply Nat.le_floor; nlinarith
    have hmmN : ⌊C0 * d * L⌋₊ ≤ Nmax d := by
      apply Nat.floor_mono
      rw [div_le_iff₀ hd0] at hLd'
      have h1 := mul_le_mul_of_nonneg_left hLd' hC0.le
      have e : C0 * (3 / (10 * C0) * d) = 3 * d / 10 := by field_simp
      rw [e] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hd0.le
      nlinarith
    have hNn : Nmax d ≤ d * d := by
      have : (Nmax d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10 := Nat.floor_le (by positivity)
      have : (Nmax d : ℝ) ≤ ((d * d : ℕ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast this
    have hmN : m d ≤ Nmax d := Nat.le_floor hmd
    have hgram := prob_not_gram51 hC hc hALP hC0 (by omega) hL hθ1 hθd hrate hdmm hmmN hNn
    have hcolb := hφb d (Nmax d) hNn
    -- the good event at the largest sample
    have hsub : {v : Fin (Nmax d) → Fin d → ℝ | ¬ KS44GoodLog2 C44 C0 v} ⊆
        {v | ¬ ∀ I : Finset (Fin (Nmax d)), (I.card : ℝ) ≤ C0 * d * L →
          GramRIP v I (CG * L * Real.sqrt (L / d))} ∪
        {v | ∃ I : Finset (Fin (Nmax d)), (I.card : ℝ) ≤ C0 * d * L ∧
          ¬ ColBound v I (Cc ^ 2 * d * L ^ 2)} := by
      intro v hv
      by_contra hc'
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_exists, not_and] at hc'
      obtain ⟨h1, h2⟩ := hc'
      apply hv
      intro I hI
      refine ⟨(h1 I hI).mono' (by positivity) ?_, (h2 I hI).mono' ?_⟩
      · have : CG ≤ C44 := le_max_left _ _
        have : 0 ≤ L * Real.sqrt (L / d) := by positivity
        nlinarith
      · have h3 : Cc ^ 2 ≤ C44 ^ 2 := pow_le_pow_left₀ hCc.le (le_max_right _ _) 2
        have : 0 ≤ (d : ℝ) * L ^ 2 := by positivity
        nlinarith
    have hN2 : (Nmax d : ℝ) ≤ (d : ℝ) ^ 2 := by
      have : (Nmax d : ℝ) ≤ ((d * d : ℕ) : ℝ) := by exact_mod_cast hNn
      push_cast at this; nlinarith
    refine (prob_mono_of_restrict hmN (isClosed_ks44GoodLog2 _ _).measurableSet.compl
      (SN := KS44GoodLog2 C44 C0) fun v hv => ks44GoodLog2_restrict hmN hv).trans ?_
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ hcolb))
    refine hgram.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [g]
    have e1 := mul_le_mul_of_nonneg_right hN2 (by positivity : (0:ℝ) ≤ Real.exp (-((d : ℝ) / 1000)))
    have e2 := mul_le_mul_of_nonneg_right hN2
      (by positivity : (0:ℝ) ≤ Real.exp (-(Real.log d ^ 3 / 256)))
    nlinarith
  have hg : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ => C * Real.exp (-(c * 2 * Real.sqrt d))) atTop (𝓝 0) := by
      have hs : Tendsto (fun d : ℕ => Real.sqrt d) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hs.const_mul_atTop (by positivity : (0 : ℝ) < c * 2))).const_mul C
      simpa [Function.comp_def] using this
    have h2 : Tendsto (fun d : ℕ => 2 * (d : ℝ) ^ 2 * Real.exp (-((d : ℝ) / 1000))) atTop
        (𝓝 0) := by
      have hx : Tendsto (fun d : ℕ => (d : ℝ) / 1000) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
      have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hx).const_mul (2 * 1000 ^ 2)
      rw [mul_zero] at this
      refine this.congr' (Eventually.of_forall fun d => ?_)
      simp only [Function.comp_apply]; ring
    have h3 := tendsto_sq_mul_exp_neg_log_cube.const_mul 2
    rw [mul_zero] at h3
    have := (h1.add h2).add h3
    rw [add_zero, add_zero] at this
    refine this.congr' (Eventually.of_forall fun d => ?_)
    simp only [g]; ring
  have hg' : Tendsto (fun d => ENNReal.ofReal (g d) + φ d) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_ofReal hg).add hφ
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg'
    (Eventually.of_forall fun _ => bot_le) key

end EllipsoidFitting.TighterWindow
