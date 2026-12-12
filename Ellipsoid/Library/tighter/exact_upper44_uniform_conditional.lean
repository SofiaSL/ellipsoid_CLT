import Mathlib
import Ellipsoid.Library.tighter.exact_upper_uniform_conditional

/-! # KS (44) uniform in `m ≤ 3d²/10` (conditional only on `ALPTJ33`) -/

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d : ℕ}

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

theorem GramRIP.mono' {m : ℕ} {v : Fin m → Fin d → ℝ} {I : Finset (Fin m)} {ε ε' : ℝ}
    (h : GramRIP v I ε) (h0 : 0 ≤ ε) (hε : ε ≤ ε') : GramRIP v I ε' := fun y hy =>
  (h y hy).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hε 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem ColBound.mono' {m : ℕ} {v : Fin m → Fin d → ℝ} {I : Finset (Fin m)} {B B' : ℝ}
    (h : ColBound v I B) (hB : B ≤ B') : ColBound v I B' := fun z =>
  (h z).trans (mul_le_mul_of_nonneg_right hB (by simpa using dotProduct_star_self_nonneg z))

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

end EllipsoidFitting.TighterWindow
