import tighter.exact_upper44_uniform_conditional
import tighter.alptj_w1_net
import tighter.alptj_w2_cross

/-!
# Column bound for Gaussian points, uniformly over small index sets (ALPTJ plan, step 4)

`colBound_gaussian`: for i.i.d. `N(0, I_d)` points `v₁, …, v_N` with `N ≤ d²`, with probability
`→ 1`, every `I` with `|I| ≤ C₀ d log d` satisfies `∑_{i∈I} ⟪vᵢ, z⟫² ≤ C² d log²d ‖z‖²`.
Unconditional (no ALPTJ hypothesis).

Route.
* `bilin_tail`: for fixed `‖w‖, ‖z‖ ≤ 1`, `Y = ∑ᵢ wᵢ⟪vᵢ, z⟫` has `E e^{tY} ≤ e^{t²/2}` (product
  MGF), so `P(t ≤ Y) ≤ e^{-t²/2}`.
* `colBound_of_net`: if `Y ≤ c` on `N_I × N_d` (1/4-nets of the two unit balls), then
  `ColBound v I (4c²)` (max of the bilinear form on a compact set).
* `colBound_fin`: union bound over `|I| ≤ s`, the two nets (W1's `alptj_exists_net_abs`,
  `9^{|I|}·9^d` points), and the count `alptj_w2_count`.
* `colBound_gaussian`: the asymptotic form with `t² = (12C₀ + 8) d log²d`.
-/

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-- The bilinear form `∑ᵢ wᵢ ⟪vᵢ, z⟫`. -/
noncomputable def colBilin {d N : ℕ} (v : Fin N → Fin d → ℝ) (w : Fin N → ℝ) (z : Fin d → ℝ) :
    ℝ := ∑ i, w i * ∑ k, v i k * z k

theorem continuous_colBilin {d N : ℕ} (v : Fin N → Fin d → ℝ) :
    Continuous fun p : (Fin N → ℝ) × (Fin d → ℝ) => colBilin v p.1 p.2 := by
  unfold colBilin; fun_prop

theorem measurable_colBilin {d N : ℕ} (w : Fin N → ℝ) (z : Fin d → ℝ) :
    Measurable fun v : Fin N → Fin d → ℝ => colBilin v w z := by
  unfold colBilin; fun_prop

/-- MGF of a Gaussian linear form in one point. -/
theorem integral_exp_lin_point {d : ℕ} (a : Fin d → ℝ) :
    ∫ x, ∏ k, Real.exp (a k * x k) ∂stdGaussianPoint d = Real.exp (∑ k, a k ^ 2 / 2) := by
  unfold stdGaussianPoint
  rw [integral_fintype_prod_eq_prod (fun k (x : ℝ) => Real.exp (a k * x)), Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h := mgf_gaussianReal (μ := 0) (v := 1) (X := id) (p := gaussianReal 0 1) HasLaw.id (a k)
  simp only [mgf, id, zero_mul, NNReal.coe_one, one_mul, zero_add] at h
  exact h

theorem integrable_exp_lin_point {d : ℕ} (a : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ => ∏ k, Real.exp (a k * x k)) (stdGaussianPoint d) :=
  Integrable.fintype_prod (f := fun k (x : ℝ) => Real.exp (a k * x))
    fun k => integrable_exp_mul_gaussianReal (a k)

/-- **Gaussian tail of the bilinear form.** -/
theorem bilin_tail {d N : ℕ} (w : Fin N → ℝ) (z : Fin d → ℝ) (hw : ∑ i, w i ^ 2 ≤ 1)
    (hz : ∑ k, z k ^ 2 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    stdGaussianSample d N {v | t ≤ colBilin v w z} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / 2))) := by
  set F : (Fin N → Fin d → ℝ) → ℝ := fun v => ∏ i, ∏ k, Real.exp (t * w i * z k * v i k) with hF
  have hexp : ∀ v, Real.exp (t * colBilin v w z) = F v := by
    intro v
    simp only [hF, colBilin, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ => ?_
    ring_nf
  have hFi : Integrable F (stdGaussianSample d N) := by
    unfold stdGaussianSample
    exact Integrable.fintype_prod (f := fun i (x : Fin d → ℝ) => ∏ k, Real.exp (t * w i * z k * x k))
      fun i => integrable_exp_lin_point (fun k => t * w i * z k)
  have hFint : ∫ v, F v ∂stdGaussianSample d N ≤ Real.exp (t ^ 2 / 2) := by
    unfold stdGaussianSample
    rw [integral_fintype_prod_eq_prod (fun i (x : Fin d → ℝ) => ∏ k, Real.exp (t * w i * z k * x k))]
    simp_rw [integral_exp_lin_point]
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have e : ∑ i, ∑ k, (t * w i * z k) ^ 2 / 2 = t ^ 2 / 2 * ((∑ i, w i ^ 2) * ∑ k, z k ^ 2) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e]
    have h1 : (∑ i, w i ^ 2) * ∑ k, z k ^ 2 ≤ 1 :=
      calc (∑ i, w i ^ 2) * ∑ k, z k ^ 2 ≤ 1 * 1 :=
            mul_le_mul hw hz (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    nlinarith [sq_nonneg t]
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := stdGaussianSample d N)
    (ae_of_all _ fun v => Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun k _ =>
      (Real.exp_pos _).le) hFi (Real.exp (t ^ 2))
  have hsub : {v : Fin N → Fin d → ℝ | t ≤ colBilin v w z} ⊆ {v | Real.exp (t ^ 2) ≤ F v} := by
    intro v hv
    simp only [Set.mem_setOf_eq] at hv ⊢
    rw [← hexp]
    apply Real.exp_le_exp.mpr
    nlinarith
  haveI : IsProbabilityMeasure (stdGaussianSample d N) := by
    unfold stdGaussianSample stdGaussianPoint; infer_instance
  have hreal : (stdGaussianSample d N).real {v | Real.exp (t ^ 2) ≤ F v} ≤
      Real.exp (-(t ^ 2 / 2)) := by
    have h := hmk.trans hFint
    rw [show -(t ^ 2 / 2) = t ^ 2 / 2 - t ^ 2 by ring, Real.exp_sub,
      le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h
  calc stdGaussianSample d N {v | t ≤ colBilin v w z}
      ≤ stdGaussianSample d N {v | Real.exp (t ^ 2) ≤ F v} := measure_mono hsub
    _ = ENNReal.ofReal ((stdGaussianSample d N).real {v | Real.exp (t ^ 2) ≤ F v}) :=
        (ofReal_measureReal).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

theorem colBilin_sub_left {d N : ℕ} (v : Fin N → Fin d → ℝ) (w w' : Fin N → ℝ) (z : Fin d → ℝ) :
    colBilin v (w - w') z = colBilin v w z - colBilin v w' z := by
  unfold colBilin; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

theorem colBilin_add_left {d N : ℕ} (v : Fin N → Fin d → ℝ) (w w' : Fin N → ℝ) (z : Fin d → ℝ) :
    colBilin v w z = colBilin v (w - w') z + colBilin v w' z := by
  rw [colBilin_sub_left]; ring

theorem colBilin_sub_right {d N : ℕ} (v : Fin N → Fin d → ℝ) (w : Fin N → ℝ) (z z' : Fin d → ℝ) :
    colBilin v w (z - z') = colBilin v w z - colBilin v w z' := by
  unfold colBilin; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by simp only [Pi.sub_apply]; ring

theorem colBilin_smul_left {d N : ℕ} (v : Fin N → Fin d → ℝ) (a : ℝ) (w : Fin N → ℝ)
    (z : Fin d → ℝ) : colBilin v (a • w) z = a * colBilin v w z := by
  unfold colBilin; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem colBilin_smul_right {d N : ℕ} (v : Fin N → Fin d → ℝ) (a : ℝ) (w : Fin N → ℝ)
    (z : Fin d → ℝ) : colBilin v w (a • z) = a * colBilin v w z := by
  unfold colBilin; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem sq_sum_le_of_sqrt_le {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (h : Real.sqrt (∑ i, u i ^ 2) ≤ 1 / 4) : ∑ i, (4 * u i) ^ 2 ≤ 1 := by
  have h0 : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ i, u i ^ 2 ≤ 1 / 16 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt h0] at this; linarith
  have e : ∑ i, (4 * u i) ^ 2 = 16 * ∑ i, u i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]; linarith

/-- **Deterministic net step.** If `∑ᵢ wᵢ⟪vᵢ, z⟫ ≤ c` for `w` in a `1/4`-net of the unit ball of
`ℝ^I` and `z` in a `1/4`-net of the unit ball of `ℝᵈ`, then `ColBound v I (4c²)`. -/
theorem colBound_of_net {d N : ℕ} (v : Fin N → Fin d → ℝ) (I : Finset (Fin N))
    (TW : Finset (Fin N → ℝ)) (TZ : Finset (Fin d → ℝ))
    (hTW' : ∀ y ∈ TW, (∀ i, i ∉ I → y i = 0) ∧ ∑ i, y i ^ 2 ≤ 1)
    (hTW : ∀ w : Fin N → ℝ, (∀ i, i ∉ I → w i = 0) → ∑ i, w i ^ 2 ≤ 1 →
      ∃ y ∈ TW, Real.sqrt (∑ i, (w i - y i) ^ 2) ≤ 1 / 4)
    (hTZ' : ∀ y ∈ TZ, ∑ k, y k ^ 2 ≤ 1)
    (hTZ : ∀ z : Fin d → ℝ, ∑ k, z k ^ 2 ≤ 1 →
      ∃ y ∈ TZ, Real.sqrt (∑ k, (z k - y k) ^ 2) ≤ 1 / 4)
    {c : ℝ} (hc : ∀ w ∈ TW, ∀ z ∈ TZ, colBilin v w z ≤ c) : ColBound v I (4 * c ^ 2) := by
  classical
  set K : Set ((Fin N → ℝ) × (Fin d → ℝ)) :=
    {p | (∀ i, i ∉ I → p.1 i = 0) ∧ ∑ i, p.1 i ^ 2 ≤ 1 ∧ ∑ k, p.2 k ^ 2 ≤ 1} with hKdef
  have hKcl : IsClosed K := by
    have e : K = (⋂ i ∈ (Iᶜ : Finset (Fin N)), {p : (Fin N → ℝ) × (Fin d → ℝ) | p.1 i = 0}) ∩
        ({p : (Fin N → ℝ) × (Fin d → ℝ) | ∑ i, p.1 i ^ 2 ≤ 1} ∩
          {p : (Fin N → ℝ) × (Fin d → ℝ) | ∑ k, p.2 k ^ 2 ≤ 1}) := by
      ext p; simp [hKdef]
    rw [e]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_biInter fun i _ => isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
  have hab : ∀ {ι : Type} [Fintype ι] (u : ι → ℝ), ∑ i, u i ^ 2 ≤ 1 → ∀ i, ‖u i‖ ≤ 1 := by
    intro ι _ u hu i
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    exact le_trans (Finset.single_le_sum (f := fun i => u i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)) hu
  have hKb : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : (Fin N → ℝ) × (Fin d → ℝ))) (r := 1)).subset ?_
    rintro ⟨w, z⟩ ⟨-, hw, hz⟩
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr (hab w hw),
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hab z hz)⟩
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKcl hKb
  have hK0 : ((0 : Fin N → ℝ), (0 : Fin d → ℝ)) ∈ K := by simp [hKdef]
  obtain ⟨p, hpK, hmax⟩ := hKc.exists_isMaxOn ⟨_, hK0⟩ (continuous_colBilin v).continuousOn
  set M := colBilin v p.1 p.2 with hM
  have hle : ∀ q ∈ K, colBilin v q.1 q.2 ≤ M := fun q hq => isMaxOn_iff.mp hmax q hq
  have hM0 : 0 ≤ M := by
    have := hle _ hK0; simpa [colBilin] using this
  -- `f ≤ c + M/2` on `K`
  have hkey : ∀ q ∈ K, colBilin v q.1 q.2 ≤ c + M / 2 := by
    rintro ⟨w, z⟩ ⟨hwI, hw, hz⟩
    simp only at hwI hw hz
    obtain ⟨y, hyT, hy⟩ := hTW w hwI hw
    obtain ⟨y', hyT', hy'⟩ := hTZ z hz
    obtain ⟨hyI, hy1⟩ := hTW' y hyT
    have hy'1 := hTZ' y' hyT'
    have h1 : 4 * colBilin v (w - y) z ≤ M := by
      rw [← colBilin_smul_left]
      refine hle ((4 : ℝ) • (w - y), z) ⟨fun i hi => ?_, ?_, hz⟩
      · simp [hwI i hi, hyI i hi]
      · simpa using sq_sum_le_of_sqrt_le (fun i => w i - y i) hy
    have h2 : 4 * colBilin v y (z - y') ≤ M := by
      rw [← colBilin_smul_right]
      refine hle (y, (4 : ℝ) • (z - y')) ⟨hyI, hy1, ?_⟩
      simpa using sq_sum_le_of_sqrt_le (fun k => z k - y' k) hy'
    have h3 := hc y hyT y' hyT'
    have e1 := colBilin_add_left v w y z
    have e2 : colBilin v y z = colBilin v y (z - y') + colBilin v y y' := by
      rw [colBilin_sub_right]; ring
    simp only
    linarith
  have hM2 : M ≤ 2 * c := by have := hkey p hpK; linarith
  -- conclusion
  intro z
  simp only [dotProduct]
  set S := ∑ i ∈ I, (∑ k, v i k * z k) ^ 2 with hS
  set Q := ∑ k, z k * z k with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases hQz : Q = 0
  · have hz0 : ∀ k, z k = 0 := fun k => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (z k))).mp hQz k
        (Finset.mem_univ k)
      exact mul_self_eq_zero.mp this
    have : S = 0 := by simp [hS, hz0]
    rw [this, hQz]; simp
  by_cases hSz : S = 0
  · rw [hSz]; positivity
  have hQp : 0 < Q := lt_of_le_of_ne hQ0 (Ne.symm hQz)
  have hSp : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSz)
  set r := Real.sqrt S
  set q := Real.sqrt Q
  have hr : 0 < r := Real.sqrt_pos.mpr hSp
  have hq : 0 < q := Real.sqrt_pos.mpr hQp
  set w : Fin N → ℝ := fun i => (if i ∈ I then ∑ k, v i k * z k else 0) / r with hw
  set zz : Fin d → ℝ := fun k => z k / q with hzz
  have hwK : (w, zz) ∈ K := by
    refine ⟨fun i hi => by simp [hw, hi], ?_, ?_⟩
    · have e : ∑ i, w i ^ 2 = S / r ^ 2 := by
        simp only [hw, div_pow, ← Finset.sum_div, ite_pow, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_ite_mem, Finset.univ_inter]
        rfl
      rw [e, Real.sq_sqrt hS0, div_self hSz]
    · have e : ∑ k, zz k ^ 2 = Q / q ^ 2 := by
        simp only [hzz, hQ, sq]
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [e, Real.sq_sqrt hQ0, div_self hQz]
  have hval : colBilin v w zz = r / q := by
    have e : colBilin v w zz = S / (r * q) := by
      simp only [colBilin, hw, hzz, hS]
      rw [Finset.sum_div]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter fun i => i ∉ I)
        (fun i hi => by simp only [Finset.mem_filter] at hi; simp [hi.2]), add_zero]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [if_pos hi]
      have : ∑ k, v i k * (z k / q) = (∑ k, v i k * z k) / q := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]; field_simp
    rw [e, show S = r * r by rw [Real.mul_self_sqrt hS0]]
    field_simp
  have hrq : r / q ≤ 2 * c := hval ▸ (hle _ hwK).trans hM2
  have hrq' : r ≤ 2 * c * q := by rwa [div_le_iff₀ hq] at hrq
  have : S = r ^ 2 := (Real.sq_sqrt hS0).symm
  have hQq : Q = q ^ 2 := (Real.sq_sqrt hQ0).symm
  rw [this, hQq]
  calc r ^ 2 ≤ (2 * c * q) ^ 2 := pow_le_pow_left₀ hr.le hrq' 2
    _ = 4 * c ^ 2 * q ^ 2 := by ring

/-- `∑_{|I| ≤ s} 9^{|I|} ≤ (27 (N + 1))^s`. -/
theorem count_nine_le {N s : ℕ} :
    ∑ I ∈ (univ : Finset (Finset (Fin N))).filter (fun I => I.card ≤ s), (9 : ℝ) ^ I.card ≤
      (27 * (N + 1)) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : (univ : Finset (Finset (Fin N))).filter (fun I => I.card ≤ 0) = {∅} := by
      ext I; simp [Finset.card_eq_zero]
    rw [this]; simp
  have hN1 : (1 : ℝ) ≤ N + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  rcases le_or_gt s N with hsN | hNs
  · refine (alptj_w2_count (N := N) hs hsN (x := 9) (by norm_num)).trans ?_
    apply pow_le_pow_left₀ (by positivity)
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    rw [div_le_iff₀ (by positivity)]
    have he : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  · have hall : ∑ I : Finset (Fin N), (9 : ℝ) ^ I.card = 10 ^ N := by
      have := Finset.sum_pow_mul_eq_add_pow (9 : ℝ) 1 (univ : Finset (Fin N))
      simp only [one_pow, mul_one, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at this
      rw [this]; norm_num
    calc ∑ I ∈ (univ : Finset (Finset (Fin N))).filter (fun I => I.card ≤ s), (9 : ℝ) ^ I.card
        ≤ ∑ I : Finset (Fin N), (9 : ℝ) ^ I.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ = 10 ^ N := hall
      _ ≤ 10 ^ s := pow_le_pow_right₀ (by norm_num) hNs.le
      _ ≤ (27 * (N + 1)) ^ s := pow_le_pow_left₀ (by norm_num) (by linarith) s

/-- **Finite-`d` column bound.** For `t ≥ 0`:
`P(∃ I, |I| ≤ s, ¬ ColBound v I (4t²)) ≤ (27(N+1))^s · 9^d · e^{-t²/2}`. -/
theorem colBound_fin {d N s : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    stdGaussianSample d N {v | ∃ I : Finset (Fin N), I.card ≤ s ∧ ¬ ColBound v I (4 * t ^ 2)} ≤
      ENNReal.ofReal ((27 * (N + 1)) ^ s * 9 ^ d * Real.exp (-(t ^ 2 / 2))) := by
  classical
  have hW : ∀ I : Finset (Fin N), ∃ T : Finset (Fin N → ℝ),
      (∀ y ∈ T, (∀ i, i ∉ I → y i = 0) ∧ ∑ i, y i ^ 2 ≤ 1 ^ 2) ∧
      (T.card : ℝ) ≤ (1 + 2 * 1 / (1 / 4)) ^ I.card ∧
      ∀ z : Fin N → ℝ, (∀ i, i ∉ I → z i = 0) → ∑ i, z i ^ 2 ≤ 1 ^ 2 →
        ∃ y ∈ T, Real.sqrt (∑ i, (z i - y i) ^ 2) ≤ 1 / 4 :=
    fun I => alptj_exists_net_abs I (by norm_num) zero_le_one
  choose TW hTW1 hTW2 hTW3 using hW
  obtain ⟨TZ, hTZ1, hTZ2, hTZ3⟩ := alptj_exists_net_abs (N := d) (univ : Finset (Fin d))
    (δ := 1 / 4) (α := 1) (by norm_num) zero_le_one
  set 𝓘 := (univ : Finset (Finset (Fin N))).filter (fun I => I.card ≤ s)
  have hsub : {v : Fin N → Fin d → ℝ | ∃ I : Finset (Fin N), I.card ≤ s ∧
      ¬ ColBound v I (4 * t ^ 2)} ⊆
      ⋃ I ∈ 𝓘, ⋃ w ∈ TW I, ⋃ z ∈ TZ, {v | t ≤ colBilin v w z} := by
    rintro v ⟨I, hI, hnot⟩
    by_contra hno
    apply hnot
    refine colBound_of_net v I (TW I) TZ (fun y hy => ?_) (fun w hw1 hw2 => ?_)
      (fun y hy => ?_) (fun z hz => ?_) (c := t) (fun w hw z hz => ?_)
    · obtain ⟨h1, h2⟩ := hTW1 I y hy; exact ⟨h1, by simpa using h2⟩
    · exact hTW3 I w hw1 (by simpa using hw2)
    · simpa using (hTZ1 y hy).2
    · exact hTZ3 z (fun i hi => absurd (Finset.mem_univ i) hi) (by simpa using hz)
    · by_contra hlt
      push Not at hlt
      apply hno
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨I, by simp [𝓘, hI], w, hw, z, hz, hlt.le⟩
  have hunion : stdGaussianSample d N (⋃ I ∈ 𝓘, ⋃ w ∈ TW I, ⋃ z ∈ TZ,
      {v | t ≤ colBilin v w z}) ≤
      ∑ I ∈ 𝓘, ∑ w ∈ TW I, ∑ z ∈ TZ, ENNReal.ofReal (Real.exp (-(t ^ 2 / 2))) := by
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun w hw => ?_)
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
    refine bilin_tail w z ?_ ?_ ht
    · simpa using (hTW1 I w hw).2
    · simpa using (hTZ1 z hz).2
  refine (measure_mono hsub).trans (hunion.trans ?_)
  rw [ENNReal.sum_ofReal_triple (g := fun _ => Real.exp (-(t ^ 2 / 2))) fun _ => (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hZ : (TZ.card : ℝ) ≤ 9 ^ d := by
    have := hTZ2; norm_num at this; simpa using this
  have hcnt := count_nine_le (N := N) (s := s)
  have he : 0 < Real.exp (-(t ^ 2 / 2)) := exp_pos _
  calc ∑ I ∈ 𝓘, ((TW I).card : ℝ) * ((TZ.card : ℝ) * Real.exp (-(t ^ 2 / 2)))
      ≤ ∑ I ∈ 𝓘, (9 : ℝ) ^ I.card * (9 ^ d * Real.exp (-(t ^ 2 / 2))) := by
        apply Finset.sum_le_sum; intro I _
        have hI : ((TW I).card : ℝ) ≤ 9 ^ I.card := by
          have := hTW2 I; norm_num at this; simpa using this
        exact mul_le_mul hI (mul_le_mul_of_nonneg_right hZ he.le) (by positivity) (by positivity)
    _ = (∑ I ∈ 𝓘, (9 : ℝ) ^ I.card) * (9 ^ d * Real.exp (-(t ^ 2 / 2))) := by
        rw [Finset.sum_mul]
    _ ≤ (27 * (N + 1)) ^ s * (9 ^ d * Real.exp (-(t ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_right hcnt (by positivity)
    _ = _ := by ring

/-- The exponent bookkeeping: for `d ≥ 3`, `s ≤ C₀ d log d`, `N ≤ d²`, and
`t² = (12C₀ + 8) d log²d`: `(27(N+1))^s 9^d e^{-t²/2} ≤ e^{-d}`. -/
theorem colBound_rate {C0 : ℝ} (hC0 : 0 < C0) {d N s : ℕ} (hd : 3 ≤ d) (hN : N ≤ d * d)
    (hs : (s : ℝ) ≤ C0 * d * Real.log d) :
    (27 * ((N : ℝ) + 1)) ^ s * 9 ^ d *
        Real.exp (-((12 * C0 + 8) * d * Real.log d ^ 2 / 2)) ≤ Real.exp (-(d : ℝ)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set L := Real.log d with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hd0]
    exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hd3
  have hNd : (N : ℝ) ≤ d * d := by exact_mod_cast hN
  have hpow : ∀ n : ℕ, (d : ℝ) ^ n = Real.exp (n * L) := by
    intro n; rw [Real.exp_nat_mul, hLdef, Real.exp_log hd0]
  have h1 : (27 * ((N : ℝ) + 1)) ^ s ≤ (d : ℝ) ^ (6 * s) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    have h81 : (81 : ℝ) ≤ d ^ 4 := by
      have : (3 : ℝ) ^ 4 ≤ (d : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hd3 4
      norm_num at this; linarith
    have hd2 : (1 : ℝ) ≤ d * d := by nlinarith
    nlinarith
  have h2 : (9 : ℝ) ^ d ≤ (d : ℝ) ^ (2 * d) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by norm_num)
    nlinarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  rw [hpow] at h1 h2
  calc (27 * ((N : ℝ) + 1)) ^ s * 9 ^ d * Real.exp (-((12 * C0 + 8) * d * L ^ 2 / 2))
      ≤ Real.exp (((6 * s : ℕ) : ℝ) * L) * Real.exp (((2 * d : ℕ) : ℝ) * L) *
          Real.exp (-((12 * C0 + 8) * d * L ^ 2 / 2)) := by
        gcongr
    _ = Real.exp (((6 * s : ℕ) : ℝ) * L + ((2 * d : ℕ) : ℝ) * L -
          (12 * C0 + 8) * d * L ^ 2 / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(d : ℝ)) := by
        apply Real.exp_le_exp.mpr
        push_cast
        have hsL : (s : ℝ) * L ≤ C0 * d * L * L := mul_le_mul_of_nonneg_right hs (by linarith)
        have hdL : (d : ℝ) * L ≤ d * L * L := by nlinarith
        have hdLL : (d : ℝ) ≤ d * L * L := by nlinarith
        nlinarith

/-- **Step 4 of the ALPTJ plan: the `(44)` column bound for Gaussian points (unconditional).** -/
theorem colBound_gaussian {C0 : ℝ} (hC0 : 0 < C0) :
    ∃ C : ℝ, 0 < C ∧ ∃ φ : ℕ → ℝ≥0∞, Tendsto φ atTop (𝓝 0) ∧
      ∀ d N : ℕ, N ≤ d * d →
        stdGaussianSample d N {v | ∃ I : Finset (Fin N), (I.card : ℝ) ≤ C0 * d * Real.log d ∧
          ¬ ColBound v I (C ^ 2 * d * Real.log d ^ 2)} ≤ φ d := by
  set A := 12 * C0 + 8 with hA
  have hA0 : 0 < A := by linarith
  refine ⟨2 * Real.sqrt A, by positivity,
    fun d => if 3 ≤ d then ENNReal.ofReal (Real.exp (-(d : ℝ))) else 1, ?_, ?_⟩
  · have h : Tendsto (fun d : ℕ => ENNReal.ofReal (Real.exp (-(d : ℝ)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with d hd
    simp [hd]
  · intro d N hN
    haveI : IsProbabilityMeasure (stdGaussianSample d N) := by
      unfold stdGaussianSample stdGaussianPoint; infer_instance
    show _ ≤ if 3 ≤ d then ENNReal.ofReal (Real.exp (-(d : ℝ))) else 1
    split_ifs with hd
    swap
    · exact prob_le_one
    have hd0 : (0 : ℝ) < d := by have : (3 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
    set s := ⌊C0 * d * Real.log d⌋₊ with hsdef
    have hlog0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    have hs : (s : ℝ) ≤ C0 * d * Real.log d := Nat.floor_le (by positivity)
    set t := Real.sqrt (A * d * Real.log d ^ 2) with htdef
    have ht2 : t ^ 2 = A * d * Real.log d ^ 2 := Real.sq_sqrt (by positivity)
    have hC : (2 * Real.sqrt A) ^ 2 * d * Real.log d ^ 2 = 4 * t ^ 2 := by
      rw [ht2, mul_pow, Real.sq_sqrt hA0.le]; ring
    have hsub : {v : Fin N → Fin d → ℝ | ∃ I : Finset (Fin N),
        (I.card : ℝ) ≤ C0 * d * Real.log d ∧
          ¬ ColBound v I ((2 * Real.sqrt A) ^ 2 * d * Real.log d ^ 2)} ⊆
        {v | ∃ I : Finset (Fin N), I.card ≤ s ∧ ¬ ColBound v I (4 * t ^ 2)} := by
      rintro v ⟨I, hI, hnot⟩
      exact ⟨I, Nat.le_floor hI, by rwa [hC] at hnot⟩
    refine (measure_mono hsub).trans ((colBound_fin (Real.sqrt_nonneg _)).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    rw [ht2]
    exact colBound_rate hC0 hd hN hs

end EllipsoidFitting.TighterWindow
