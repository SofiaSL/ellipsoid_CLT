import Mathlib
import Ellipsoid.Library.tighter.exact_upper44b_conditional

/-! # KS Proposition 3.1 (45) in generic dimension, uniform in the sample count (conditional on `ALPTJ33`) -/

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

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

end EllipsoidFitting.TighterWindow
