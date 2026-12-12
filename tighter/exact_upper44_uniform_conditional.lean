import tighter.exact_upper_uniform_conditional

/-!
# KS (44) uniform in `m ≤ 3d²/10` (conditional only on `ALPTJ33`)

`ks44UniformLog2_of_alptj : ALPTJ33 → ∀ C₀ > 0, ∃ C > 0, ∀ m, (m d ≤ 3d²/10 eventually) →
P(¬KS44GoodLog2 C C₀) → 0`.

The `X_I` constant is `C² d (log d)²`, which is KS (44) `‖X_I‖ ≤ C √d log d`; see the correction note in
`tighter/exact_upper44_conditional.lean`.
-/

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d : ℕ}

/-! ## Monotonicity under restriction -/

theorem sum_castLE {n N : ℕ} (h : n ≤ N) (f : Fin N → ℝ) (hf : ∀ k, (∀ i, Fin.castLE h i ≠ k) → f k = 0) :
    ∑ k, f k = ∑ i, f (Fin.castLE h i) := by
  rw [show ∑ i, f (Fin.castLE h i) = ∑ k ∈ Finset.univ.map (Fin.castLEEmb h), f k by
    rw [Finset.sum_map]; rfl]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hf k fun i hi => hk ?_
  exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩

theorem ks44GoodLog2_restrict {n N : ℕ} (h : n ≤ N) {C C0 : ℝ} {v : Fin N → Fin d → ℝ}
    (hv : KS44GoodLog2 C C0 v) : KS44GoodLog2 C C0 (v ∘ Fin.castLE h) := by
  classical
  intro I hI
  set e := Fin.castLE h
  have he : Function.Injective e := Fin.castLE_injective h
  set J := I.map (Fin.castLEEmb h)
  have hJ : J.card = I.card := Finset.card_map _
  obtain ⟨hG, hCol⟩ := hv J (by rw [hJ]; exact hI)
  refine ⟨?_, ?_⟩
  · intro y hy
    set Y : Fin N → ℝ := Function.extend e y 0
    have hYe : ∀ i, Y (e i) = y i := fun i => he.extend_apply _ _ i
    have hY0 : ∀ k, (∀ i, e i ≠ k) → Y k = 0 := fun k hk => by
      simp only [Y]; rw [Function.extend_apply' _ _ _ (by simpa using hk)]; rfl
    have hYs : ∀ k, k ∉ J → Y k = 0 := by
      intro k hk
      by_cases hk' : ∃ i, e i = k
      · obtain ⟨i, rfl⟩ := hk'
        rw [hYe]; apply hy; intro hi; exact hk (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
      · exact hY0 k (by push Not at hk'; exact hk')
    have hgram : ∀ j, gramApply (v ∘ e) y j = gramApply v Y (e j) := by
      intro j
      simp only [gramApply]
      congr 1
      rw [sum_castLE h (fun k => frobInner (features v k) (features v (e j)) * Y k)
        (fun k hk => by rw [hY0 k hk, mul_zero])]
      exact Finset.sum_congr rfl fun i _ => by rw [hYe]; rfl
    have hsq : sqSum Y = sqSum y := by
      simp only [sqSum]
      rw [sum_castLE h (fun k => Y k ^ 2) (fun k hk => by rw [hY0 k hk]; ring)]
      exact Finset.sum_congr rfl fun i _ => by rw [hYe]
    have := hG Y hYs
    rw [hsq] at this
    calc ∑ j ∈ I, (gramApply (v ∘ e) y j - y j) ^ 2
        = ∑ j ∈ J, (gramApply v Y j - Y j) ^ 2 := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun j _ => by
            show _ = (gramApply v Y (e j) - Y (e j)) ^ 2
            rw [hgram, hYe]
      _ ≤ _ := this
  · intro z
    have := hCol z
    calc ∑ i ∈ I, ((v ∘ e) i ⬝ᵥ z) ^ 2 = ∑ k ∈ J, (v k ⬝ᵥ z) ^ 2 := by
          rw [Finset.sum_map]; rfl
      _ ≤ _ := this

/-! ## Closedness of the good event -/

theorem continuous_features_apply {m : ℕ} (i : Fin m) :
    Continuous fun v : Fin m → Fin d → ℝ => features v i := by
  have hM : Continuous fun v : Fin m → Fin d → ℝ => vecMulVec (v i) (v i) - (1 : Mat d) := by
    refine Continuous.sub (continuous_pi fun a => continuous_pi fun b => ?_) continuous_const
    show Continuous fun v : Fin m → Fin d → ℝ => v i a * v i b
    fun_prop
  exact hM.const_smul ((Real.sqrt d)⁻¹ : ℝ)

theorem continuous_frobInner_features {m : ℕ} (i j : Fin m) :
    Continuous fun v : Fin m → Fin d → ℝ => frobInner (features v i) (features v j) := by
  simp only [frobInner_eq_sum]
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  exact ((continuous_apply b).comp ((continuous_apply a).comp (continuous_features_apply i))).mul
    ((continuous_apply b).comp ((continuous_apply a).comp (continuous_features_apply j)))

theorem isClosed_imp {α : Type*} [TopologicalSpace α] (P : Prop) {S : Set α} (hS : IsClosed S) :
    IsClosed {v | P → v ∈ S} := by
  by_cases hP : P
  · have : {v | P → v ∈ S} = S := by ext v; exact ⟨fun h => h hP, fun h _ => h⟩
    rw [this]; exact hS
  · have : {v | P → v ∈ S} = Set.univ := by
      ext v; exact ⟨fun _ => trivial, fun _ h => absurd h hP⟩
    rw [this]; exact isClosed_univ

theorem isClosed_ks44GoodLog2 {m : ℕ} (C C0 : ℝ) :
    IsClosed {v : Fin m → Fin d → ℝ | KS44GoodLog2 C C0 v} := by
  classical
  have e : {v : Fin m → Fin d → ℝ | KS44GoodLog2 C C0 v} = ⋂ I : Finset (Fin m),
      {v | (I.card : ℝ) ≤ C0 * d * Real.log d → v ∈ ({w : Fin m → Fin d → ℝ |
        GramRIP w I (C * Real.log d * Real.sqrt (Real.log d / d))} ∩
          {w | ColBound w I (C ^ 2 * d * Real.log d ^ 2)})} := by
    ext v; simp [KS44GoodLog2]
  rw [e]
  refine isClosed_iInter fun I => isClosed_imp _ ?_
  refine IsClosed.inter ?_ ?_
  · have e2 : {v : Fin m → Fin d → ℝ | GramRIP v I (C * Real.log d * Real.sqrt (Real.log d / d))} =
        ⋂ y : Fin m → ℝ, {v | (∀ i, i ∉ I → y i = 0) → v ∈ {w : Fin m → Fin d → ℝ |
          ∑ j ∈ I, (gramApply w y j - y j) ^ 2 ≤
            (C * Real.log d * Real.sqrt (Real.log d / d)) ^ 2 * sqSum y}} := by
      ext v; simp [GramRIP]
    rw [e2]
    refine isClosed_iInter fun y => isClosed_imp _ ?_
    refine isClosed_le ?_ continuous_const
    refine continuous_finsetSum _ fun j _ => ?_
    refine ((Continuous.sub ?_ continuous_const).pow 2)
    have hf : ∀ i, Continuous fun w : Fin m → Fin d → ℝ => frobInner (features w i) (features w j) :=
      fun i => continuous_frobInner_features i j
    have hc : Continuous fun w : Fin m → Fin d → ℝ => gramApply w y j := by
      unfold gramApply; fun_prop
    exact hc
  · have e3 : {v : Fin m → Fin d → ℝ | ColBound v I (C ^ 2 * d * Real.log d ^ 2)} =
        ⋂ z : Fin d → ℝ, {v | ∑ i ∈ I, (v i ⬝ᵥ z) ^ 2 ≤ C ^ 2 * d * Real.log d ^ 2 * (z ⬝ᵥ z)} := by
      ext v; simp [ColBound]
    rw [e3]
    refine isClosed_iInter fun z => isClosed_le ?_ continuous_const
    refine continuous_finsetSum _ fun i _ => ?_
    simp only [dotProduct]
    exact (continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp (continuous_apply i)).mul continuous_const).pow 2

/-! ## Auxiliary bounds -/

theorem GramRIP.mono' {m : ℕ} {v : Fin m → Fin d → ℝ} {I : Finset (Fin m)} {ε ε' : ℝ}
    (h : GramRIP v I ε) (h0 : 0 ≤ ε) (hε : ε ≤ ε') : GramRIP v I ε' := fun y hy =>
  (h y hy).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hε 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem ColBound.mono' {m : ℕ} {v : Fin m → Fin d → ℝ} {I : Finset (Fin m)} {B B' : ℝ}
    (h : ColBound v I B) (hB : B ≤ B') : ColBound v I B' := fun z =>
  (h z).trans (mul_le_mul_of_nonneg_right hB (by simpa using dotProduct_star_self_nonneg z))

theorem gauss_norm_good {x : Fin d → ℝ} (hd : 10 ≤ d) (hx : |∑ a, x a ^ 2 - d| < d / 10) :
    Real.sqrt (∑ k, x k ^ 2) < 2 * Real.sqrt d ∧ |(∑ k, x k ^ 2) / d - 1| < 1 / 2 := by
  have hd' : (10 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  constructor
  · rw [Real.sqrt_lt' (by positivity), mul_pow, Real.sq_sqrt (by positivity)]; linarith
  · rw [abs_lt]; constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]; linarith

theorem alptjLog_ge_one {n N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (hmn : m ≤ n) :
    1 ≤ alptjLog n N m := by
  unfold alptjLog
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hm hmn
  have hs : Real.sqrt ((m : ℝ) / n) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one hn']; exact_mod_cast hmn
  have hs0 : 0 < Real.sqrt ((m : ℝ) / n) := Real.sqrt_pos.mpr (by positivity)
  have hN' : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le hm hmN
  rw [Real.le_log_iff_exp_le (by positivity)]
  rw [le_div_iff₀ (mul_pos hm' hs0)]
  have : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have := mul_le_mul_of_nonneg_left hs hm'.le
  nlinarith [exp_pos 1]

theorem alptjLog_le {n N m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hN : 1 ≤ N) {U : ℝ}
    (hU : Real.exp 1 * N / (m * Real.sqrt ((m : ℝ) / n)) ≤ U) : alptjLog n N m ≤ Real.log U := by
  unfold alptjLog
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hm hmn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs0 : 0 < Real.sqrt ((m : ℝ) / n) := Real.sqrt_pos.mpr (by positivity)
  exact Real.log_le_log (div_pos (by positivity) (mul_pos hm' hs0)) hU

theorem rate_gram {N mm : ℕ} {C0 : ℝ} (hC0 : 0 < C0) (hd3 : 3 ≤ d) (hL : 1 ≤ Real.log d)
    (hm1 : 1 ≤ mm) (hmN : mm ≤ N) (hNn : N ≤ d * d) (hmC : (mm : ℝ) ≤ C0 * d * Real.log d) :
    Real.sqrt ((mm : ℝ) / (d * d : ℕ)) * alptjLog (d * d) N mm ≤
      4 * Real.sqrt C0 * (Real.log d * Real.sqrt (Real.log d / d)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hm' : (1 : ℝ) ≤ mm := by exact_mod_cast hm1
  have hmn : mm ≤ d * d := hmN.trans hNn
  have hN1 : 1 ≤ N := hm1.trans hmN
  have h1 : Real.sqrt ((mm : ℝ) / (d * d : ℕ)) ≤ Real.sqrt C0 * Real.sqrt (Real.log d / d) := by
    rw [← Real.sqrt_mul hC0.le]
    apply Real.sqrt_le_sqrt
    push_cast
    rw [div_le_iff₀ (by positivity)]
    calc (mm : ℝ) ≤ C0 * d * Real.log d := hmC
      _ = C0 * (Real.log d / d) * (d * d) := by field_simp
  have h2 : alptjLog (d * d) N mm ≤ 4 * Real.log d := by
    have hU : Real.exp 1 * N / (mm * Real.sqrt ((mm : ℝ) / (d * d : ℕ))) ≤
        Real.exp 1 * (d : ℝ) ^ 3 := by
      have hs : 1 / (d : ℝ) ≤ Real.sqrt ((mm : ℝ) / (d * d : ℕ)) := by
        rw [show 1 / (d : ℝ) = Real.sqrt (1 / ((d * d : ℕ) : ℝ)) by
          push_cast; rw [Real.sqrt_div' 1 (by positivity), Real.sqrt_one,
            Real.sqrt_mul_self (by positivity)]]
        apply Real.sqrt_le_sqrt
        exact div_le_div_of_nonneg_right hm' (by positivity)
      have hden : 1 / (d : ℝ) ≤ mm * Real.sqrt ((mm : ℝ) / (d * d : ℕ)) := by
        nlinarith [Real.sqrt_nonneg ((mm : ℝ) / (d * d : ℕ))]
      have hNd : (N : ℝ) ≤ d * d := by exact_mod_cast hNn
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
      calc Real.exp 1 * N ≤ Real.exp 1 * (d * d) := by gcongr
        _ = Real.exp 1 * (d : ℝ) ^ 3 * (1 / d) := by field_simp
        _ ≤ _ := by gcongr
    refine (alptjLog_le hm1 hmn hN1 hU).trans ?_
    rw [Real.log_mul (exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow]
    push_cast; linarith
  have h0 : 0 ≤ alptjLog (d * d) N mm := le_trans zero_le_one (alptjLog_ge_one hm1 hmN hmn)
  calc Real.sqrt ((mm : ℝ) / (d * d : ℕ)) * alptjLog (d * d) N mm
      ≤ (Real.sqrt C0 * Real.sqrt (Real.log d / d)) * (4 * Real.log d) :=
        mul_le_mul h1 h2 h0 (by positivity)
    _ = _ := by ring

theorem rate_col {N : ℕ} (hd1 : 1 ≤ d) (hL : 1 ≤ Real.log d) (hdN : d ≤ N) (hNn : N ≤ d * d) :
    Real.sqrt ((d : ℝ) / d) * alptjLog d N d ≤ 2 * Real.log d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
  rw [div_self hd'.ne', Real.sqrt_one, one_mul]
  have hU : Real.exp 1 * N / (d * Real.sqrt ((d : ℝ) / d)) ≤ Real.exp 1 * d := by
    rw [div_self hd'.ne', Real.sqrt_one, mul_one, div_le_iff₀ hd']
    have : (N : ℝ) ≤ d * d := by exact_mod_cast hNn
    nlinarith [exp_pos 1]
  refine (alptjLog_le hd1 le_rfl (hd1.trans hdN) hU).trans ?_
  rw [Real.log_mul (exp_pos 1).ne' hd'.ne', Real.log_exp]
  linarith

/-! ## The probabilistic core for (44) -/

/-- The body of `ALPTJ33` for fixed constants. -/
def ALPTJ33Body (C c : ℝ) : Prop :=
  ∀ (n N m : ℕ) (ν : Fin N → Measure (Fin n → ℝ)) [∀ i, IsProbabilityMeasure (ν i)]
    (ψ θ K K' : ℝ), 1 ≤ m → m ≤ N → m ≤ n → 0 < θ → θ < 1 → 1 ≤ K → 1 ≤ K' →
    (∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ) →
    Measure.pi ν {X | ¬ RIPLe X m
        (C * (ψ * K + K') ^ 2 * (Real.sqrt ((m : ℝ) / n) * alptjLog n N m) + θ)} ≤
      ENNReal.ofReal (C * Real.exp (-(c * K * Real.sqrt m * alptjLog n N m))) +
      Measure.pi ν {X | ∃ i, K' * Real.sqrt n ≤ Real.sqrt (∑ k, X i k ^ 2)} +
      Measure.pi ν {X | ∃ i, θ ≤ |(∑ k, X i k ^ 2) / n - 1|}

/-- The (44) constant. -/
noncomputable def ks44Const (C C0 : ℝ) : ℝ :=
  max (C * (8 * 2 + 2) ^ 2 * (4 * Real.sqrt C0) + 1) (Real.sqrt ((C0 + 1) * (200 * C + 2)))

theorem prob_not_ks44 {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (hALP : ALPTJ33Body C c)
    {C0 : ℝ} (hC0 : 0 < C0) {N : ℕ} (hd10 : 10 ≤ d) (hL : 1 ≤ Real.log d)
    (hθ1 : Real.log d * Real.sqrt (Real.log d / d) < 1)
    (hθd : 4 / (d : ℝ) ≤ Real.log d * Real.sqrt (Real.log d / d))
    (hdmm : d ≤ ⌊C0 * d * Real.log d⌋₊) (hmmN : ⌊C0 * d * Real.log d⌋₊ ≤ N) (hNn : N ≤ d * d) :
    stdGaussianSample d N {v | ¬ KS44GoodLog2 (ks44Const C C0) C0 v} ≤
      ENNReal.ofReal (2 * C * Real.exp (-(c * 2 * Real.sqrt d)) +
        8 * N * Real.exp (-((d : ℝ) / 1000)) + 2 * N * Real.exp (-(Real.log d ^ 3 / 256))) := by
  classical
  set mm := ⌊C0 * d * Real.log d⌋₊
  set θ := Real.log d * Real.sqrt (Real.log d / d)
  set L := Real.log d
  have hd0 : 0 < d := by omega
  have hd' : (10 : ℝ) ≤ d := by exact_mod_cast hd10
  have hm1 : 1 ≤ mm := le_trans (by omega) hdmm
  have hdN : d ≤ N := hdmm.trans hmmN
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθd
  have hθsq : θ ^ 2 * d = L ^ 3 := by
    simp only [θ, L, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Real.log d / d)]
    field_simp
  set n := d * d
  -- the two ALPTJ applications
  have : ∀ i : Fin N, IsProbabilityMeasure ((stdGaussianPoint d).map (featVec (d := d))) :=
    fun _ => (Measure.isProbabilityMeasure_map_iff measurable_featVec.aemeasurable).mpr inferInstance
  have hG := hALP n N mm (fun _ => (stdGaussianPoint d).map featVec) 8 θ 2 2 hm1 hmmN
    (hmmN.trans hNn) hθ0 hθ1 (by norm_num) (by norm_num) (fun i y hy => psi1_featVec y hy)
  have hCo := hALP d N d (fun _ => stdGaussianPoint d) 4 (1 / 2) 2 2 (by omega) hdN le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun i y hy => psi1_gaussLinear y hy)
  set δG := C * (8 * 2 + 2) ^ 2 * (Real.sqrt ((mm : ℝ) / n) * alptjLog n N mm) + θ
  set δC := C * (4 * 2 + 2) ^ 2 * (Real.sqrt ((d : ℝ) / d) * alptjLog d N d) + 1 / 2
  have hrG := rate_gram hC0 (by omega) hL hm1 hmmN hNn (Nat.floor_le (by positivity))
  have hrC := rate_col (by omega) hL hdN hNn
  have hLG := alptjLog_ge_one hm1 hmmN (hmmN.trans hNn)
  have hLC := alptjLog_ge_one (by omega : 1 ≤ d) hdN le_rfl
  have hδG0 : 0 ≤ δG := by
    have : 0 ≤ alptjLog n N mm := by linarith
    positivity
  have hδC0 : 0 ≤ δC := by
    have : 0 ≤ alptjLog d N d := by linarith
    positivity
  set C44 := ks44Const C C0
  -- deterministic: good RIPs give the good event
  set F : (Fin N → Fin d → ℝ) → (Fin N → Fin n → ℝ) := fun v i => featVec (v i)
  have hgood : ∀ v : Fin N → Fin d → ℝ, RIPLe (F v) mm δG → RIPLe v d δC →
      KS44GoodLog2 C44 C0 v := by
    intro v hRG hRC I hI
    have hImm : I.card ≤ mm := Nat.le_floor hI
    refine ⟨?_, ?_⟩
    · refine (gramRIP_of_rip hd0 hδG0 hRG hImm).mono' hδG0 ?_
      have h1 : δG ≤ (C * (8 * 2 + 2) ^ 2 * (4 * Real.sqrt C0) + 1) * θ := by
        have := mul_le_mul_of_nonneg_left hrG (by positivity : (0 : ℝ) ≤ C * (8 * 2 + 2) ^ 2)
        simp only [δG]; nlinarith
      have h2 : (C * (8 * 2 + 2) ^ 2 * (4 * Real.sqrt C0) + 1) ≤ C44 := le_max_left _ _
      calc δG ≤ (C * (8 * 2 + 2) ^ 2 * (4 * Real.sqrt C0) + 1) * θ := h1
        _ ≤ C44 * θ := mul_le_mul_of_nonneg_right h2 hθ0.le
        _ = C44 * Real.log d * Real.sqrt (Real.log d / d) := by simp only [θ]; ring
    · refine (colBound_of_rip hδC0 hd0 hRC I).mono' ?_
      have hcard : (I.card : ℝ) / d ≤ C0 * L := by
        rw [div_le_iff₀ (by positivity)]; simp only [L]; linarith
      have hδC : δC ≤ 200 * C * L + 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hrC (by positivity : (0 : ℝ) ≤ C * (4 * 2 + 2) ^ 2)
        simp only [δC]; nlinarith
      have hB2 : (C0 + 1) * (200 * C + 2) ≤ C44 ^ 2 := by
        have h := le_max_right (C * (8 * 2 + 2) ^ 2 * (4 * Real.sqrt C0) + 1)
          (Real.sqrt ((C0 + 1) * (200 * C + 2)))
        have h0 : 0 ≤ Real.sqrt ((C0 + 1) * (200 * C + 2)) := Real.sqrt_nonneg _
        have := pow_le_pow_left₀ h0 h 2
        rwa [Real.sq_sqrt (by positivity)] at this
      calc ((I.card : ℝ) / d + 1) * ((1 + δC) * d)
          ≤ (C0 * L + 1) * ((1 + (200 * C * L + 1 / 2)) * d) := by gcongr
        _ ≤ ((C0 + 1) * L) * (((200 * C + 2) * L) * d) := by
            gcongr
            · nlinarith
            · nlinarith
        _ = (C0 + 1) * (200 * C + 2) * d * L ^ 2 := by ring
        _ ≤ C44 ^ 2 * d * L ^ 2 := by gcongr
  have hsub : {v : Fin N → Fin d → ℝ | ¬ KS44GoodLog2 C44 C0 v} ⊆
      F ⁻¹' {X | ¬ RIPLe X mm δG} ∪ {v | ¬ RIPLe v d δC} := by
    intro v hv
    by_contra h
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hv (hgood v h.1 h.2)
  have hF : Measurable F := measurable_pi_iff.mpr fun i =>
    measurable_featVec.comp (measurable_pi_apply i)
  -- the norm events
  have hS1 : MeasurableSet {x : Fin n → ℝ | 2 * Real.sqrt n ≤ Real.sqrt (∑ k, x k ^ 2)} :=
    measurableSet_le measurable_const (by fun_prop)
  have hS2 : MeasurableSet {x : Fin n → ℝ | θ ≤ |(∑ k, x k ^ 2) / n - 1|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hS3 : MeasurableSet {x : Fin d → ℝ | 2 * Real.sqrt d ≤ Real.sqrt (∑ k, x k ^ 2)} :=
    measurableSet_le measurable_const (by fun_prop)
  have hS4 : MeasurableSet {x : Fin d → ℝ | (1 / 2 : ℝ) ≤ |(∑ k, x k ^ 2) / d - 1|} :=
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
  have hN3 := pi_exists_le (fun _ : Fin N => stdGaussianPoint d) hS3
    (b := ENNReal.ofReal (2 * Real.exp (-((d : ℝ) / 1000)))) fun _ => by
      refine le_trans (measure_mono fun g hg => ?_) (prob_chiSq_far hd10)
      by_contra hc'
      simp only [Set.mem_ofPred_eq, not_le] at hc'
      have := (gauss_norm_good hd10 hc').1
      change 2 * Real.sqrt d ≤ Real.sqrt (∑ k, g k ^ 2) at hg
      linarith
  have hN4 := pi_exists_le (fun _ : Fin N => stdGaussianPoint d) hS4
    (b := ENNReal.ofReal (2 * Real.exp (-((d : ℝ) / 1000)))) fun _ => by
      refine le_trans (measure_mono fun g hg => ?_) (prob_chiSq_far hd10)
      by_contra hc'
      simp only [Set.mem_ofPred_eq, not_le] at hc'
      have := (gauss_norm_good hd10 hc').2
      change (1 / 2 : ℝ) ≤ |(∑ k, g k ^ 2) / d - 1| at hg
      linarith
  -- the exponential terms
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
  have hexpC : C * Real.exp (-(c * 2 * Real.sqrt d * alptjLog d N d)) ≤
      C * Real.exp (-(c * 2 * Real.sqrt d)) := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    have h2 : c * 2 * Real.sqrt d * 1 ≤ c * 2 * Real.sqrt d * alptjLog d N d :=
      mul_le_mul_of_nonneg_left hLC (by positivity)
    linarith
  have hθe : Real.exp (-(θ ^ 2 * d / 256)) = Real.exp (-(L ^ 3 / 256)) := by rw [hθsq]
  have eN : ∀ r : ℝ, 0 ≤ r → (N : ℝ≥0∞) * ENNReal.ofReal r = ENNReal.ofReal (N * r) := by
    intro r _; rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc stdGaussianSample d N {v | ¬ KS44GoodLog2 C44 C0 v}
      ≤ stdGaussianSample d N (F ⁻¹' {X | ¬ RIPLe X mm δG}) +
          stdGaussianSample d N {v | ¬ RIPLe v d δC} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ (ENNReal.ofReal (C * Real.exp (-(c * 2 * Real.sqrt d))) +
          N * ENNReal.ofReal (2 * Real.exp (-((d : ℝ) / 1000))) +
          N * ENNReal.ofReal (2 * Real.exp (-(θ ^ 2 * d / 256)))) +
        (ENNReal.ofReal (C * Real.exp (-(c * 2 * Real.sqrt d))) +
          N * ENNReal.ofReal (2 * Real.exp (-((d : ℝ) / 1000))) +
          N * ENNReal.ofReal (2 * Real.exp (-((d : ℝ) / 1000)))) := by
        refine add_le_add ?_ ?_
        · calc stdGaussianSample d N (F ⁻¹' {X | ¬ RIPLe X mm δG})
              ≤ ((stdGaussianSample d N).map F) {X | ¬ RIPLe X mm δG} :=
                Measure.le_map_apply hF.aemeasurable _
            _ = Measure.pi (fun _ : Fin N => (stdGaussianPoint d).map featVec)
                  {X | ¬ RIPLe X mm δG} := by rw [stdGaussianSample_map_feat]
            _ ≤ _ := hG
            _ ≤ _ := add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hexpG)
                (le_trans (measure_mono fun X hX => hX) hN1))
                (le_trans (measure_mono fun X hX => hX) hN2)
        · calc stdGaussianSample d N {v | ¬ RIPLe v d δC}
              = Measure.pi (fun _ : Fin N => stdGaussianPoint d) {v | ¬ RIPLe v d δC} := rfl
            _ ≤ _ := hCo
            _ ≤ _ := add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hexpC)
                (le_trans (measure_mono fun X hX => hX) hN3))
                (le_trans (measure_mono fun X hX => hX) hN4)
    _ = ENNReal.ofReal (2 * C * Real.exp (-(c * 2 * Real.sqrt d)) +
          6 * N * Real.exp (-((d : ℝ) / 1000)) + 2 * N * Real.exp (-(L ^ 3 / 256))) := by
        rw [hθe, eN _ (by positivity), eN _ (by positivity)]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have : (0 : ℝ) ≤ N * Real.exp (-((d : ℝ) / 1000)) := by positivity
        simp only [L]; linarith

/-! ## Asymptotics and the uniform theorem -/

theorem tendsto_sq_mul_exp_neg_log_cube :
    Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * Real.exp (-(Real.log d ^ 3 / 256))) atTop (𝓝 0) := by
  have hlog : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun d : ℕ => 1 / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.of_forall fun d => by positivity) ?_
  filter_upwards [hlog.eventually_ge_atTop 28, eventually_ge_atTop 1] with d hL hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set L := Real.log d
  have hdL : (d : ℝ) = Real.exp L := (Real.exp_log hd').symm
  rw [le_div_iff₀ hd', show (d : ℝ) ^ 2 * Real.exp (-(L ^ 3 / 256)) * d =
    Real.exp (3 * L - L ^ 3 / 256) by
      rw [hdL, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring]
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg L]

/-- **KS (44) uniform in `m ≤ 3d²/10`, from ALPTJ Thm 3.3.** -/
theorem ks44UniformLog2_of_alptj (hA : ALPTJ33) :
    ∀ C0 : ℝ, 0 < C0 → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ → ℕ,
      (∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) →
      Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ KS44GoodLog2 C C0 v}) atTop (𝓝 0) := by
  obtain ⟨C, c, hC, hc, hALP⟩ := hA
  intro C0 hC0
  have hK : 0 < ks44Const C C0 :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨ks44Const C C0, hK, fun m hm => ?_⟩
  set Nmax : ℕ → ℕ := fun d => ⌊3 * (d : ℝ) ^ 2 / 10⌋₊
  set g : ℕ → ℝ := fun d => 2 * C * Real.exp (-(c * 2 * Real.sqrt d)) +
    8 * (d : ℝ) ^ 2 * Real.exp (-((d : ℝ) / 1000)) +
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
  have key : ∀ᶠ d in atTop, stdGaussianSample d (m d) {v | ¬ KS44GoodLog2 (ks44Const C C0) C0 v}
      ≤ ENNReal.ofReal (g d) := by
    filter_upwards [hm, eventually_ge_atTop 16, hlog.eventually_ge_atTop 1,
      hlog.eventually_ge_atTop (1 / C0), hθsq.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
      hLd.eventually (ge_mem_nhds (show (0:ℝ) < 3 / (10 * C0) by positivity))]
      with d hmd hd16 hL hLC hθ2 hLd'
    have hd' : (16 : ℝ) ≤ d := by exact_mod_cast hd16
    have hd0 : (0 : ℝ) < d := by positivity
    set L := Real.log d
    set θ := L * Real.sqrt (L / d)
    have hθsq' : θ ^ 2 = L ^ 3 / d := by
      simp only [θ, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ L / d)]; ring
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ < 1 := by
      have : θ ^ 2 < 1 := by rw [hθsq']; exact hθ2
      nlinarith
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
    have hcore := prob_not_ks44 hC hc hALP hC0 (by omega) hL hθ1 hθd hdmm hmmN hNn
    refine (prob_mono_of_restrict hmN (isClosed_ks44GoodLog2 _ _).measurableSet.compl
      (SN := KS44GoodLog2 (ks44Const C C0) C0) fun v hv => ks44GoodLog2_restrict hmN hv).trans
      (hcore.trans (ENNReal.ofReal_le_ofReal ?_))
    have hN2 : (Nmax d : ℝ) ≤ (d : ℝ) ^ 2 := by
      have : (Nmax d : ℝ) ≤ ((d * d : ℕ) : ℝ) := by exact_mod_cast hNn
      push_cast at this; nlinarith
    simp only [g]
    have e1 := mul_le_mul_of_nonneg_right hN2 (by positivity : (0:ℝ) ≤ Real.exp (-((d : ℝ) / 1000)))
    have e2 := mul_le_mul_of_nonneg_right hN2
      (by positivity : (0:ℝ) ≤ Real.exp (-(Real.log d ^ 3 / 256)))
    nlinarith
  have hg : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ => 2 * C * Real.exp (-(c * 2 * Real.sqrt d))) atTop (𝓝 0) := by
      have hs : Tendsto (fun d : ℕ => Real.sqrt d) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hs.const_mul_atTop (by positivity : (0 : ℝ) < c * 2))).const_mul (2 * C)
      simpa [Function.comp_def] using this
    have h2 : Tendsto (fun d : ℕ => 8 * (d : ℝ) ^ 2 * Real.exp (-((d : ℝ) / 1000))) atTop
        (𝓝 0) := by
      have hx : Tendsto (fun d : ℕ => (d : ℝ) / 1000) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
      have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hx).const_mul (8 * 1000 ^ 2)
      rw [mul_zero] at this
      refine this.congr' (Eventually.of_forall fun d => ?_)
      simp only [Function.comp_apply]; ring
    have h3 := tendsto_sq_mul_exp_neg_log_cube.const_mul 2
    rw [mul_zero] at h3
    have := (h1.add h2).add h3
    rw [add_zero, add_zero] at this
    refine this.congr' (Eventually.of_forall fun d => ?_)
    simp only [g]; ring
  have hg' : Tendsto (fun d => ENNReal.ofReal (g d)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg'
    (Eventually.of_forall fun _ => bot_le) key

end EllipsoidFitting.TighterWindow
