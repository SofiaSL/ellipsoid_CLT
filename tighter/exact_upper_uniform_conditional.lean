import tighter.exact_upper44b_conditional

/-!
# KS Proposition 3.1 (45) in generic dimension, uniform in the sample count (conditional on `ALPTJ33`)

* `FrobUpperGood C z`: `∑ᵢ (zᵢᵀ A zᵢ - Tr A)² ≤ C² p² ‖A‖_F²` for every symmetric `A`. This is the
  Frobenius form of KS (45), `Λ ≤ C₁ p`.
* `ksFrobUpperHyp_of_alptj : ALPTJ33 → KSFrobUpperHyp`. For every `A₀ > 0` there are `C` and `φ → 0`
  with `P_{p,n}(¬FrobUpperGood C) ≤ φ p` for all `n ≤ A₀ p²` (A11's interface).
* `upperGood_of_frob`: `FrobUpperGood C v → UpperGood C v`.
* `ksUpperUniform_of_alptj : ALPTJ33 → ∃ C > 0, KSUpperUniform C` (A08's interface).

Uniformity in `n` comes from monotonicity: failure for the first `n` samples implies failure for
`N ≥ n` samples, and the marginal of an i.i.d. sample is i.i.d. (`stdGaussianSample_map_castLE`).
-/

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-! ## Marginals of i.i.d. samples -/

theorem pi_map_comp_injective' {ι ι' E : Type*} [Fintype ι] [Fintype ι']
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (e : ι' → ι) (he : Function.Injective e) :
    (Measure.pi (fun _ : ι => μ)).map (fun v => v ∘ e) = Measure.pi (fun _ : ι' => μ) := by
  have hmeas : Measurable (fun v : ι → E => v ∘ e) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  refine (Measure.pi_eq (μ := fun _ : ι' => μ) fun s hs => ?_).symm
  classical
  set t : ι → Set E := Function.extend e s (fun _ => Set.univ) with ht
  have hpre : (fun v : ι → E => v ∘ e) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext v
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    constructor
    · intro hv j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [ht, he.extend_apply]; exact hv i
      · rw [ht, Function.extend_apply' _ _ _ hj]; trivial
    · intro hv i
      have := hv (e i)
      rwa [ht, he.extend_apply] at this
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  symm
  refine Fintype.prod_of_injective e he _ _ (fun j hj => ?_) (fun i => ?_)
  · rw [ht, Function.extend_apply' _ _ _ (by simpa using hj)]; exact measure_univ
  · rw [ht, he.extend_apply]

theorem stdGaussianSample_map_castLE {d n N : ℕ} (h : n ≤ N) :
    (stdGaussianSample d N).map (fun v => v ∘ Fin.castLE h) = stdGaussianSample d n :=
  pi_map_comp_injective' _ _ (Fin.castLE_injective h)

/-- Monotone failure events: if `S_n v'` fails whenever `S_N v` fails for the restriction
`v' = v ∘ castLE`, then `P_n(¬S_n) ≤ P_N(¬S_N)`. -/
theorem prob_mono_of_restrict {d n N : ℕ} (h : n ≤ N) {Sn : (Fin n → Fin d → ℝ) → Prop}
    {SN : (Fin N → Fin d → ℝ) → Prop} (hS : MeasurableSet {v | ¬ Sn v})
    (hmono : ∀ v, SN v → Sn (v ∘ Fin.castLE h)) :
    stdGaussianSample d n {v | ¬ Sn v} ≤ stdGaussianSample d N {v | ¬ SN v} := by
  have hf : Measurable (fun v : Fin N → Fin d → ℝ => v ∘ Fin.castLE h) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  rw [← stdGaussianSample_map_castLE h, Measure.map_apply hf hS]
  exact measure_mono fun v hv hSN => hv (hmono v hSN)

/-! ## The Frobenius form of (45) -/

/-- KS (45) in Frobenius form, dimension `p`: `‖∑ λᵢ (zᵢzᵢᵀ - I)‖_F ≤ C p ‖λ‖₂`, equivalently
`∑ᵢ (zᵢᵀAzᵢ - Tr A)² ≤ C² p² ‖A‖_F²` for symmetric `A`. -/
def FrobUpperGood {n p : ℕ} (C : ℝ) (z : Fin n → Fin p → ℝ) : Prop :=
  ∀ A : Matrix (Fin p) (Fin p) ℝ, A.IsSymm →
    ∑ i, (z i ⬝ᵥ (A *ᵥ z i) - A.trace) ^ 2 ≤ C ^ 2 * (p : ℝ) ^ 2 * frobInner A A

/-- **A11's interface.** -/
def KSFrobUpperHyp : Prop :=
  ∀ A0 : ℝ, 0 < A0 → ∃ C : ℝ, 0 < C ∧ ∃ φ : ℕ → ℝ≥0∞, Tendsto φ atTop (𝓝 0) ∧
    ∀ p n : ℕ, (n : ℝ) ≤ A0 * (p : ℝ) ^ 2 → stdGaussianSample p n {z | ¬ FrobUpperGood C z} ≤ φ p

theorem frobUpperGood_restrict {p n N : ℕ} (h : n ≤ N) {C : ℝ} {z : Fin N → Fin p → ℝ}
    (hz : FrobUpperGood C z) : FrobUpperGood C (z ∘ Fin.castLE h) := by
  intro A hA
  refine le_trans ?_ (hz A hA)
  simp only [Function.comp_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.univ.map (Fin.castLEEmb h))
    (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _) |>.trans_eq' (by
      rw [Finset.sum_map]; rfl)

/-- `vec A`, the inverse of `yMat`. -/
noncomputable def matVec {p : ℕ} (A : Mat p) : Fin (p * p) → ℝ := fun k => A ((upIdx p) k).1 ((upIdx p) k).2

theorem yMat_matVec {p : ℕ} (A : Mat p) : yMat (matVec A) = A := by
  ext a b; simp [yMat, matVec]

theorem sum_sq_matVec {p : ℕ} (A : Mat p) : ∑ k, matVec A k ^ 2 = frobInner A A := by
  rw [frobInner_eq_sum]
  simp only [matVec, sq]
  exact sum_over_upIdx (fun a b => A a b * A a b)

/-- **Frobenius (45) from RIP of order `p²` of the features.** -/
theorem frobUpperGood_of_rip {p N : ℕ} (hp : 0 < p) {z : Fin N → Fin p → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : RIPLe (fun i => featVec (z i)) (p * p) δ) {B : ℝ}
    (hB : ((N : ℝ) / (p * p : ℕ) + 1) * ((1 + δ) * (p * p : ℕ)) ≤ B * (p : ℝ) ^ 2)
    (hB0 : 0 ≤ B) : FrobUpperGood (Real.sqrt B) z := by
  intro A _
  have hcb := colBound_of_rip (d := p * p) (v := fun i => featVec (z i)) hδ (by positivity) h
    Finset.univ (matVec A)
  have hdot : ∀ i, featVec (z i) ⬝ᵥ matVec A = z i ⬝ᵥ (A *ᵥ z i) - A.trace := by
    intro i
    have := featVec_dot (z i) (matVec A)
    rw [yMat_matVec] at this
    rw [← this]; rfl
  have hmm : matVec A ⬝ᵥ matVec A = frobInner A A := by
    rw [← sum_sq_matVec]; simp [dotProduct, sq]
  simp only [hdot, hmm, Finset.card_univ, Fintype.card_fin] at hcb
  rw [Real.sq_sqrt hB0]
  calc ∑ i, (z i ⬝ᵥ (A *ᵥ z i) - A.trace) ^ 2
      ≤ ((N : ℝ) / (p * p : ℕ) + 1) * ((1 + δ) * (p * p : ℕ)) * frobInner A A := hcb
    _ ≤ B * (p : ℝ) ^ 2 * frobInner A A :=
        mul_le_mul_of_nonneg_right hB (frobInner_self_nonneg A)

/-- RIP of order `min N n` implies RIP of order `n` (supports have size `≤ N`). -/
theorem RIPLe.of_min {n N : ℕ} {X : Fin N → Fin n → ℝ} {δ : ℝ} (h : RIPLe X (min N n) δ) :
    RIPLe X n δ := by
  intro z hz
  apply h z
  have : (Finset.univ.filter fun i => z i ≠ 0).card ≤ N :=
    (Finset.card_filter_le _ _).trans (by simp)
  exact le_min this hz

/-! ## (45) of KS from the Frobenius form -/

theorem upperGood_of_frob {d m : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 ≤ C) {v : Fin m → Fin d → ℝ}
    (h : FrobUpperGood C v) : UpperGood C v := by
  intro z Δ hΔ
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hsd2 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hpair : frobInner (adjMap v z) Δ =
      (∑ i, z i * (v i ⬝ᵥ (Δ *ᵥ v i) - Δ.trace)) / Real.sqrt d := by
    have e : ∀ i, frobInner (vecMulVec (v i) (v i) - 1) Δ = v i ⬝ᵥ (Δ *ᵥ v i) - Δ.trace := by
      intro i
      rw [frobInner_eq_sum, quadForm_eq_sum]
      simp only [Matrix.sub_apply, vecMulVec_apply, Matrix.one_apply, sub_mul,
        Finset.sum_sub_distrib, Matrix.trace, Matrix.diag]
      congr 1
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      · simp [ite_mul]
    simp only [adjMap, features, feature]
    simp only [frobInner, Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul,
      Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    have := e i
    simp only [frobInner] at this
    rw [this]; field_simp
  have hsymm := hΔ.1
  have hF := h Δ hsymm
  have hΔF := frob_le_of_QFBound_one hΔ
  rw [hpair, div_le_iff₀ hsd]
  calc ∑ i, z i * (v i ⬝ᵥ (Δ *ᵥ v i) - Δ.trace)
      ≤ Real.sqrt (∑ i, z i ^ 2) * Real.sqrt (∑ i, (v i ⬝ᵥ (Δ *ᵥ v i) - Δ.trace) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (∑ i, z i ^ 2) * Real.sqrt (C ^ 2 * (d : ℝ) ^ 2 * d) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        apply Real.sqrt_le_sqrt
        exact hF.trans (mul_le_mul_of_nonneg_left hΔF (by positivity))
    _ = C * d * l2 z * Real.sqrt d := by
        rw [show C ^ 2 * (d : ℝ) ^ 2 * d = (C * d) ^ 2 * d by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), l2, sqSum]
        ring

/-! ## The probabilistic core: RIP of the features at order `min N p²` -/

theorem rate_general_le {n N : ℕ} {A0 : ℝ} (hA0 : 1 ≤ A0) (hN : 1 ≤ N) (hn : 1 ≤ n)
    (hNA : (N : ℝ) ≤ A0 * n) :
    Real.sqrt ((min N n : ℕ) / (n : ℝ)) * alptjLog n N (min N n) ≤ 1 + Real.log A0 ∧
      1 ≤ alptjLog n N (min N n) := by
  have hlog0 : 0 ≤ Real.log A0 := Real.log_nonneg hA0
  rcases le_total N n with h | h
  · rw [min_eq_left h]
    obtain ⟨h1, h2⟩ := rate_full_le hN h
    exact ⟨by linarith, h2⟩
  · rw [min_eq_right h]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : alptjLog n N n = 1 + Real.log (N / n) := by
      unfold alptjLog
      rw [div_self hn'.ne', Real.sqrt_one, mul_one,
        show Real.exp 1 * N / n = Real.exp 1 * (N / n) by ring,
        Real.log_mul (exp_pos 1).ne' (by positivity), Real.log_exp]
    have hNn : (1 : ℝ) ≤ N / n := by
      rw [le_div_iff₀ hn']; exact_mod_cast (by simpa using h)
    rw [hL, div_self hn'.ne', Real.sqrt_one, one_mul]
    refine ⟨?_, by linarith [Real.log_nonneg hNn]⟩
    have : Real.log (N / n) ≤ Real.log A0 :=
      Real.log_le_log (by positivity) (by rw [div_le_iff₀ hn']; linarith)
    linarith

/-- **Core.** RIP of order `min N p²` of the features of `N ≤ A₀ p²` Gaussian points. -/
theorem prob_not_rip_feat {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hALP : ∀ (n N m : ℕ) (ν : Fin N → Measure (Fin n → ℝ)) [∀ i, IsProbabilityMeasure (ν i)]
      (ψ θ K K' : ℝ), 1 ≤ m → m ≤ N → m ≤ n → 0 < θ → θ < 1 → 1 ≤ K → 1 ≤ K' →
      (∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ) →
      Measure.pi ν {X | ¬ RIPLe X m
          (C * (ψ * K + K') ^ 2 * (Real.sqrt ((m : ℝ) / n) * alptjLog n N m) + θ)} ≤
        ENNReal.ofReal (C * Real.exp (-(c * K * Real.sqrt m * alptjLog n N m))) +
        Measure.pi ν {X | ∃ i, K' * Real.sqrt n ≤ Real.sqrt (∑ k, X i k ^ 2)} +
        Measure.pi ν {X | ∃ i, θ ≤ |(∑ k, X i k ^ 2) / n - 1|})
    {A0 : ℝ} (hA0 : 1 ≤ A0) {p N : ℕ} (hp : 10 ≤ p) (hN : 1 ≤ N) (hNA : (N : ℝ) ≤ A0 * (p * p : ℕ)) :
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
  have h := hALP n N mm (fun _ => (stdGaussianPoint p).map featVec) 8 (1 / 2) 2 2 hmm1
    (min_le_left _ _) (min_le_right _ _) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i y hy => psi1_featVec y hy)
  obtain ⟨hr1, hr2⟩ := rate_general_le hA0 hN hn1 hNA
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

theorem isClosed_frobUpperGood {p n : ℕ} (C : ℝ) :
    IsClosed {z : Fin n → Fin p → ℝ | FrobUpperGood C z} := by
  have e : {z : Fin n → Fin p → ℝ | FrobUpperGood C z} = ⋂ A : Mat p,
      {z : Fin n → Fin p → ℝ | A.IsSymm →
        ∑ i, (z i ⬝ᵥ (A *ᵥ z i) - A.trace) ^ 2 ≤ C ^ 2 * (p : ℝ) ^ 2 * frobInner A A} := by
    ext z; simp [FrobUpperGood]
  rw [e]
  refine isClosed_iInter fun A => ?_
  by_cases hA : A.IsSymm
  · simp only [hA, true_implies]
    refine isClosed_le ?_ continuous_const
    simp only [quadForm_eq_sum]; fun_prop
  · simp [hA]

/-- **KS (45), Frobenius form, generic dimension, uniform in `n ≤ A₀ p²` (A11's interface).** -/
theorem ksFrobUpperHyp_of_alptj (hA : ALPTJ33) : KSFrobUpperHyp := by
  obtain ⟨C, c, hC, hc, hALP⟩ := hA
  intro A0 hA0
  set A1 := max A0 1
  have hA1 : 1 ≤ A1 := le_max_right _ _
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
      have hcore := prob_not_rip_feat hC hc hALP hA1 hp10 hN1 hNA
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

/-! ## KS (45), uniform in `m ≤ 3d²/10` -/

/-- **KS (45) uniform in the sample count** (the content of A08's `KSUpperUniform C`):
`∃ C > 0, ∀ m, (m d ≤ 3d²/10 eventually) → P(¬UpperGood C) → 0`. -/
theorem ksUpperUniform_of_frob (h : KSFrobUpperHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) →
      Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ UpperGood C v}) atTop (𝓝 0) := by
  obtain ⟨C, hC, φ, hφ, hb⟩ := h (3 / 10) (by norm_num)
  refine ⟨C, hC, fun m hm => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hφ
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hm, eventually_ge_atTop 1] with d hd hd1
  have hsub : {v : Fin (m d) → Fin d → ℝ | ¬ UpperGood C v} ⊆ {z | ¬ FrobUpperGood C z} :=
    fun v hv hF => hv (upperGood_of_frob (by omega) hC.le hF)
  exact (measure_mono hsub).trans (hb d (m d) (by linarith))

theorem ksUpperUniform_of_alptj (hA : ALPTJ33) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) →
      Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ UpperGood C v}) atTop (𝓝 0) :=
  ksUpperUniform_of_frob (ksFrobUpperHyp_of_alptj hA)

/-- KS (45) for any sequence with `m d ≤ 3d²/10` eventually. -/
theorem ksUpperHyp_of_alptj' (hA : ALPTJ33) {m : ℕ → ℕ}
    (hm : ∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) : KSUpperHyp m := by
  obtain ⟨C, hC, h⟩ := ksUpperUniform_of_alptj hA
  exact ⟨C, hC, h m hm⟩

end EllipsoidFitting.TighterWindow
