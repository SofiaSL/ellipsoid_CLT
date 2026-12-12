import tighter.alptj_defs

/-!
# ALPTJ Lemmas 5.2 and 5.3 (r = 1): diagonal and cross blocks (plan items L4, L5)

Source: Adamczak–Litvak–Pajor–Tomczak-Jaegermann, arXiv:0904.4723, Lemmas 5.2, 5.3 (proved in
ALPT, JAMS 23 (2010), for r = 1). Plan: round_parallel_lean/geometry/ALPTJ_PLAN.md.

The proof used here is the crude one, which already gives the stated rates for r = 1:
condition on the block `(Xᵢ)_{i∈E}`; then `w = ∑_E zᵢXᵢ` is fixed with `‖w‖ ≤ A_m`, and
`⟪w, ∑_{F∖E} zⱼXⱼ⟫ ≤ α‖w‖ ∑_{j∈F∖E} |⟪u, Xⱼ⟫|` with `u = w/‖w‖`. Markov's inequality on
`exp(∑ |⟪u, Xⱼ⟫|/ψ)` (a product of independent factors, each of mean `≤ 2`) gives
`P(⟪w, ∑ zⱼXⱼ⟫ > ψαL‖w‖) ≤ 2^{|F|} e^{-L}`. A union bound over `F`, `E ⊆ F` and the net finishes.

* `alptj_w2_markov`: the Markov/product bound for a fixed direction.
* `alptj_w2_cond`: the conditioning step (Fubini over `piEquivPiSubtypeProd`).
* `alptj_w2_count`: `∑_{|F| ≤ m} x^{|F|} ≤ (e N x/m)^m` for `x ≥ 1`.
* `alptj_lemma52` (L4) and `alptj_lemma53` (L5).

The random quantity `A_m` is encoded by quantifying over all `a` with `AmLe X m a`: the bad event
is `∃ a, AmLe X m a ∧ ∃ F E z, ψ α L a < ⟪…⟫`, so on its complement `⟪…⟫ ≤ ψ α L a` holds for
every valid `a`, in particular for `a = A_m`. The inequality is strict (`<`), as it must be: for
`X = 0` the non-strict version of the paper's event has probability one.
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace EllipsoidFitting.TighterWindow

/-- **Markov/product step.** For a fixed vector `w`, independent coordinates `bⱼ ~ μⱼ` with
`‖⟪·, y⟫‖_{ψ₁} ≤ ψ` for unit `y`, and weights `|cⱼ| ≤ 1`:
`P(ψ L ‖w‖ < ⟪w, ∑ cⱼ bⱼ⟫) ≤ 2^{#{cⱼ ≠ 0}} e^{-L}`. -/
theorem alptj_w2_markov {ι : Type*} [Fintype ι] {n : ℕ} (μ : ι → Measure (Fin n → ℝ))
    [∀ j, IsProbabilityMeasure (μ j)] {ψ : ℝ} (hψ0 : 0 < ψ)
    (hψ : ∀ j (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (μ j) (fun x => ∑ k, x k * y k) ψ)
    (c : ι → ℝ) (hc : ∀ j, |c j| ≤ 1) (w : Fin n → ℝ) (L : ℝ) :
    Measure.pi μ {b | ψ * L * Real.sqrt (∑ k, w k ^ 2) < ∑ k, w k * ∑ j, c j * b j k} ≤
      ENNReal.ofReal (2 ^ (univ.filter fun j => c j ≠ 0).card * Real.exp (-L)) := by
  classical
  by_cases hw : ∑ k, w k ^ 2 = 0
  · have hw0 : ∀ k, w k = 0 := fun k => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (w k))).mp hw k
        (Finset.mem_univ k)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have : {b : ι → Fin n → ℝ | ψ * L * Real.sqrt (∑ k, w k ^ 2) <
        ∑ k, w k * ∑ j, c j * b j k} = ∅ := by
      ext b; simp [hw, hw0]
    rw [this, measure_empty]; exact bot_le
  have hpos : 0 < ∑ k, w k ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun k _ => sq_nonneg _) (Ne.symm hw)
  set r := Real.sqrt (∑ k, w k ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
  set u : Fin n → ℝ := fun k => w k / r with hu
  have hu1 : ∑ k, u k ^ 2 = 1 := by
    simp only [hu, div_pow, ← Finset.sum_div]
    rw [hr, Real.sq_sqrt hpos.le, div_self hw]
  set Y : (Fin n → ℝ) → ℝ := fun x => ∑ k, x k * u k with hY
  set f : ι → (Fin n → ℝ) → ℝ := fun j y => Real.exp (|c j| * |Y y| / ψ) with hf
  -- the key pointwise inclusion
  have hsub : {b : ι → Fin n → ℝ | ψ * L * r < ∑ k, w k * ∑ j, c j * b j k} ⊆
      {b | Real.exp L ≤ ∏ j, f j (b j)} := by
    intro b hb
    simp only [Set.mem_setOf_eq] at hb ⊢
    have e1 : ∑ k, w k * ∑ j, c j * b j k = r * ∑ j, c j * Y (b j) := by
      simp only [hY, hu, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _
      field_simp
    have e2 : ∑ j, c j * Y (b j) ≤ ψ * ∑ j, |c j| * |Y (b j)| / ψ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      rw [mul_div_cancel₀ _ hψ0.ne', ← abs_mul]
      exact le_abs_self _
    have hL : L < ∑ j, |c j| * |Y (b j)| / ψ := by
      rw [e1] at hb
      have h3 : ψ * L * r < r * (ψ * ∑ j, |c j| * |Y (b j)| / ψ) :=
        lt_of_lt_of_le hb (mul_le_mul_of_nonneg_left e2 hr0.le)
      have h4 : ψ * L < ψ * ∑ j, |c j| * |Y (b j)| / ψ := by nlinarith
      exact lt_of_mul_lt_mul_left h4 hψ0.le
    simp only [hf]
    rw [← Real.exp_sum]
    exact Real.exp_le_exp.mpr hL.le
  have hYm : Measurable Y := by simp only [hY]; fun_prop
  have hfm : ∀ j, Measurable (f j) := fun j => by simp only [hf]; fun_prop
  have hfi : ∀ j, Integrable (f j) (μ j) := by
    intro j
    obtain ⟨-, hint, -⟩ := hψ j u hu1
    refine hint.mono' (hfm j).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hψ0.le
    nlinarith [hc j, abs_nonneg (Y y), abs_nonneg (c j)]
  have hfint : ∀ j, ∫ y, f j y ∂μ j ≤ if c j = 0 then 1 else 2 := by
    intro j
    split_ifs with hcj
    · simp [hf, hcj]
    · obtain ⟨-, hint, hle⟩ := hψ j u hu1
      refine le_trans (integral_mono (hfi j) hint fun y => ?_) hle
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ hψ0.le
      nlinarith [hc j, abs_nonneg (Y y), abs_nonneg (c j)]
  have hprodi : Integrable (fun b : ι → Fin n → ℝ => ∏ j, f j (b j)) (Measure.pi μ) :=
    Integrable.fintype_prod hfi
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi μ)
    (ae_of_all _ fun b => Finset.prod_nonneg fun j _ => (Real.exp_pos _).le) hprodi
    (Real.exp L)
  have hfub : ∫ b : ι → Fin n → ℝ, ∏ j, f j (b j) ∂Measure.pi μ = ∏ j, ∫ y, f j y ∂μ j :=
    integral_fintype_prod_eq_prod (μ := μ) f
  replace hmk : Real.exp L * (Measure.pi μ).real {b | Real.exp L ≤ ∏ j, f j (b j)} ≤
      ∏ j, ∫ y, f j y ∂μ j := hfub ▸ hmk
  have hprod : ∏ j, ∫ y, f j y ∂μ j ≤ 2 ^ (univ.filter fun j => c j ≠ 0).card := by
    calc ∏ j, ∫ y, f j y ∂μ j ≤ ∏ j, (if c j = 0 then (1 : ℝ) else 2) :=
          Finset.prod_le_prod₀ (fun j _ => integral_nonneg fun y => (Real.exp_pos _).le)
            fun j _ => hfint j
      _ = 2 ^ (univ.filter fun j => c j ≠ 0).card := by
          rw [Finset.prod_ite]; simp
  have hreal : (Measure.pi μ).real {b | Real.exp L ≤ ∏ j, f j (b j)} ≤
      2 ^ (univ.filter fun j => c j ≠ 0).card * Real.exp (-L) := by
    have h := hmk.trans hprod
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos L), mul_comm]
    exact h
  calc Measure.pi μ {b | ψ * L * r < ∑ k, w k * ∑ j, c j * b j k}
      ≤ Measure.pi μ {b | Real.exp L ≤ ∏ j, f j (b j)} := measure_mono hsub
    _ = ENNReal.ofReal ((Measure.pi μ).real {b | Real.exp L ≤ ∏ j, f j (b j)}) :=
        (ofReal_measureReal).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- **Conditioning step.** If `W` depends only on the coordinates in `E` and `c` vanishes on `E`,
then `P(ψ L ‖W X‖ < ⟪W X, ∑ cⱼ Xⱼ⟫) ≤ 2^{#{cⱼ ≠ 0}} e^{-L}` (Fubini over `X = (X_E, X_{Eᶜ})`). -/
theorem alptj_w2_cond {n N : ℕ} (ν : Fin N → Measure (Fin n → ℝ))
    [∀ i, IsProbabilityMeasure (ν i)] {ψ : ℝ} (hψ0 : 0 < ψ)
    (hψ : ∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ)
    (E : Finset (Fin N)) (c : Fin N → ℝ) (hcE : ∀ j ∈ E, c j = 0) (hc : ∀ j, |c j| ≤ 1)
    (W : (Fin N → Fin n → ℝ) → Fin n → ℝ) (hWm : Measurable W)
    (hWE : ∀ X Y : Fin N → Fin n → ℝ, (∀ i ∈ E, X i = Y i) → W X = W Y) (L : ℝ) :
    Measure.pi ν {X | ψ * L * Real.sqrt (∑ k, W X k ^ 2) < ∑ k, W X k * ∑ j, c j * X j k} ≤
      ENNReal.ofReal (2 ^ (univ.filter fun j => c j ≠ 0).card * Real.exp (-L)) := by
  classical
  set S := {X : Fin N → Fin n → ℝ |
    ψ * L * Real.sqrt (∑ k, W X k ^ 2) < ∑ k, W X k * ∑ j, c j * X j k} with hS
  have h1 : ∀ k, Measurable fun X => W X k := fun k => (measurable_pi_apply k).comp hWm
  have hSm : MeasurableSet S := by
    apply measurableSet_lt
    · fun_prop
    · fun_prop
  let p : Fin N → Prop := fun i => i ∈ E
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Fin n → ℝ) p
  have hmp := measurePreserving_piEquivPiSubtypeProd ν p
  set T := e.symm ⁻¹' S with hTdef
  have hT : MeasurableSet T := e.symm.measurable hSm
  have hST : S = e ⁻¹' T := by
    ext X; simp only [hTdef, Set.mem_preimage, MeasurableEquiv.symm_apply_apply]
  rw [hST, hmp.measure_preimage hT.nullMeasurableSet, Measure.prod_apply hT]
  set R := ENNReal.ofReal (2 ^ (univ.filter fun j => c j ≠ 0).card * Real.exp (-L)) with hR
  have hsec : ∀ a, (Measure.pi fun i : {i // ¬ p i} => ν i) (Prod.mk a ⁻¹' T) ≤ R := by
    intro a
    set w := W (e.symm (a, fun _ => 0))
    have happ : ∀ (b : ∀ i : {i // ¬ p i}, Fin n → ℝ) (i : Fin N),
        e.symm (a, b) i = if h : p i then a ⟨i, h⟩ else b ⟨i, h⟩ := fun b i => rfl
    have hset : Prod.mk a ⁻¹' T = {b : ∀ i : {i // ¬ p i}, Fin n → ℝ |
        ψ * L * Real.sqrt (∑ k, w k ^ 2) < ∑ k, w k * ∑ j : {i // ¬ p i}, c j * b j k} := by
      ext b
      have hW : W (e.symm (a, b)) = w :=
        hWE _ _ fun i hi => by
          rw [happ, happ]; simp only [p, hi, dif_pos]
      have hsum : ∀ k, ∑ j, c j * e.symm (a, b) j k = ∑ j : {i // ¬ p i}, c j * b j k := by
        intro k
        rw [← Fintype.sum_subtype_add_sum_subtype p]
        rw [Finset.sum_eq_zero (fun (j : {i // p i}) _ => by rw [hcE j j.2, zero_mul]), zero_add]
        apply Finset.sum_congr rfl; intro j _
        rw [happ, dif_neg j.2]
      simp only [Set.mem_preimage, hTdef, hS, Set.mem_setOf_eq, hW, hsum]
    rw [hset]
    refine (alptj_w2_markov (fun i : {i // ¬ p i} => ν i) hψ0 (fun j y hy => hψ j y hy)
      (fun j => c j) (fun j => hc j) w L).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply pow_le_pow_right₀ (by norm_num)
    apply Finset.card_le_card_of_injOn (fun j => j.val)
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h; exact Subtype.ext h
  refine (lintegral_mono hsec).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- `‖∑ zᵢXᵢ‖ ≤ β a` for `m`-sparse `z` with `‖z‖ ≤ β`, when `A_m ≤ a` (and `1 ≤ m ≤ N`). -/
theorem alptj_w2_norm_le {n N m : ℕ} {X : Fin N → Fin n → ℝ} {a β : ℝ} (hm : 1 ≤ m)
    (hmN : m ≤ N) (hA : AmLe X m a) (hβ : 0 ≤ β) (z : Fin N → ℝ)
    (hz : (univ.filter fun i => z i ≠ 0).card ≤ m) (hz2 : ∑ i, z i ^ 2 ≤ β ^ 2) :
    Real.sqrt (∑ k, (∑ i, z i * X i k) ^ 2) ≤ β * a := by
  classical
  have ha : 0 ≤ a := by
    set i0 : Fin N := ⟨0, by omega⟩
    have h := hA (Pi.single i0 1) (by
      refine le_trans (Finset.card_le_one.mpr fun x hx y hy => ?_) hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      rw [Pi.single_apply] at hx hy
      split_ifs at hx hy with h1 h2 <;> simp_all) (by simp [Pi.single_apply])
    exact (Real.sqrt_nonneg _).trans h
  by_cases hs : ∑ i, z i ^ 2 = 0
  · have hz0 : ∀ i, z i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i))).mp hs i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    simp only [hz0, zero_mul, Finset.sum_const_zero]
    norm_num
    exact mul_nonneg hβ ha
  have hpos : 0 < ∑ i, z i ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hs)
  set t := Real.sqrt (∑ i, z i ^ 2) with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr hpos
  have htβ : t ≤ β := by
    rw [ht, ← Real.sqrt_sq hβ]; exact Real.sqrt_le_sqrt hz2
  set u : Fin N → ℝ := fun i => z i / t with hu
  have hu1 : ∑ i, u i ^ 2 = 1 := by
    simp only [hu, div_pow, ← Finset.sum_div]
    rw [ht, Real.sq_sqrt hpos.le, div_self hs]
  have hucard : (univ.filter fun i => u i ≠ 0).card ≤ m := by
    refine le_trans (le_of_eq (congrArg Finset.card ?_)) hz
    ext i; simp [hu, ht0.ne']
  have h := hA u hucard hu1
  have e1 : ∑ k, (∑ i, u i * X i k) ^ 2 = (∑ k, (∑ i, z i * X i k) ^ 2) / t ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro k _
    rw [← div_pow]; congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    simp only [hu]; ring
  rw [e1, Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq ht0.le, div_le_iff₀ ht0] at h
  calc Real.sqrt (∑ k, (∑ i, z i * X i k) ^ 2) ≤ a * t := h
    _ ≤ β * a := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right htβ ha

/-- **Counting.** `∑_{|F| ≤ m} x^{|F|} ≤ (e N x / m)^m` for `x ≥ 1`, `1 ≤ m ≤ N`. -/
theorem alptj_w2_count {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) {x : ℝ} (hx : 1 ≤ x) :
    ∑ F ∈ (univ : Finset (Finset (Fin N))).filter (fun F => F.card ≤ m), x ^ F.card ≤
      (Real.exp 1 * N * x / m) ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set s : ℝ := m / N with hs
  have hs0 : 0 < s := div_pos hm0 hN0
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hN0]; exact_mod_cast hmN
  have hterm : ∀ F ∈ (univ : Finset (Finset (Fin N))).filter (fun F => F.card ≤ m),
      x ^ F.card ≤ x ^ m * (s ^ m)⁻¹ * s ^ F.card := by
    intro F hF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
    have h1 : x ^ F.card ≤ x ^ m := pow_le_pow_right₀ hx hF
    have h2 : s ^ m ≤ s ^ F.card := pow_le_pow_of_le_one hs0.le hs1 hF
    have h3 : 1 ≤ (s ^ m)⁻¹ * s ^ F.card := by
      rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hs0 m), one_mul]; exact h2
    have hxm : 0 ≤ x ^ m := pow_nonneg (by linarith) m
    calc x ^ F.card ≤ x ^ m := h1
      _ = x ^ m * 1 := (mul_one _).symm
      _ ≤ x ^ m * ((s ^ m)⁻¹ * s ^ F.card) := mul_le_mul_of_nonneg_left h3 hxm
      _ = _ := by ring
  have hall : ∑ F : Finset (Fin N), s ^ F.card = (s + 1) ^ N := by
    have := Finset.sum_pow_mul_eq_add_pow s 1 (univ : Finset (Fin N))
    simp only [one_pow, mul_one, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at this
    exact this
  have hexp : (s + 1) ^ N ≤ Real.exp 1 ^ m := by
    calc (s + 1) ^ N ≤ Real.exp s ^ N :=
          pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp s) N
      _ = Real.exp 1 ^ m := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hs]; congr 1; field_simp
  have hc : 0 ≤ x ^ m * (s ^ m)⁻¹ :=
    mul_nonneg (pow_nonneg (by linarith) m) (inv_nonneg.mpr (pow_nonneg hs0.le m))
  calc ∑ F ∈ (univ : Finset (Finset (Fin N))).filter (fun F => F.card ≤ m), x ^ F.card
      ≤ ∑ F ∈ (univ : Finset (Finset (Fin N))).filter (fun F => F.card ≤ m),
          x ^ m * (s ^ m)⁻¹ * s ^ F.card := Finset.sum_le_sum hterm
    _ ≤ ∑ F : Finset (Fin N), x ^ m * (s ^ m)⁻¹ * s ^ F.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun F _ _ => mul_nonneg hc (pow_nonneg hs0.le _)
    _ = x ^ m * (s ^ m)⁻¹ * (s + 1) ^ N := by rw [← Finset.mul_sum, hall]
    _ ≤ x ^ m * (s ^ m)⁻¹ * Real.exp 1 ^ m := mul_le_mul_of_nonneg_left hexp hc
    _ = (Real.exp 1 * N * x / m) ^ m := by
        rw [hs, div_pow, inv_div, ← div_pow, ← mul_pow, ← mul_pow]
        congr 1; field_simp

/-- Moving `ofReal` out of a triple sum of a nonnegative quantity depending on the outer index. -/
theorem _root_.ENNReal.sum_ofReal_triple {α β γ : Type*} {A : Finset α} {B : α → Finset β}
    {C : α → Finset γ} {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) :
    ∑ a ∈ A, ∑ _b ∈ B a, ∑ _c ∈ C a, ENNReal.ofReal (g a) =
      ENNReal.ofReal (∑ a ∈ A, ∑ _b ∈ B a, ∑ _c ∈ C a, g a) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg a]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => hg a]

/-- `Q^m e^{-L} ≤ e^{-L/2}` when `2 m log Q ≤ L`, `Q > 0`. -/
theorem alptj_w2_pow_exp {Q L : ℝ} {m : ℕ} (hQ : 0 < Q) (hL : (m : ℝ) * 2 * Real.log Q ≤ L) :
    Q ^ m * Real.exp (-L) ≤ Real.exp (-(L / 2)) := by
  rw [show Q ^ m = Real.exp (m * Real.log Q) by
    rw [← Real.log_pow, Real.exp_log (pow_pos hQ m)], ← Real.exp_add]
  apply Real.exp_le_exp.mpr; linarith

/-- The single-block event for L4, as an instance of `alptj_w2_cond`. -/
theorem alptj_w2_block52 {n N : ℕ} (ν : Fin N → Measure (Fin n → ℝ))
    [∀ i, IsProbabilityMeasure (ν i)] {ψ α : ℝ} (hψ0 : 0 < ψ) (hα : 0 < α)
    (hψ : ∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ)
    (F E : Finset (Fin N)) (z : Fin N → ℝ) (hz : ∀ i, |z i| ≤ α) (L : ℝ) :
    Measure.pi ν {X | ψ * L * Real.sqrt (∑ k, (∑ i ∈ E, z i * X i k) ^ 2) <
        ∑ k, (∑ i ∈ E, z i * X i k) *
          ∑ j, (if j ∈ F \ E then z j / α else 0) * X j k} ≤
      ENNReal.ofReal (2 ^ F.card * Real.exp (-L)) := by
  classical
  refine (alptj_w2_cond ν hψ0 hψ E (fun j => if j ∈ F \ E then z j / α else 0)
    (fun j hj => by simp [hj]) (fun j => ?_) (fun X k => ∑ i ∈ E, z i * X i k) (by fun_prop)
    (fun X Y h => by funext k; exact Finset.sum_congr rfl fun i hi => by rw [h i hi]) L).trans ?_
  · split_ifs
    · rw [abs_div, abs_of_pos hα, div_le_one hα]; exact hz j
    · simp
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply pow_le_pow_right₀ (by norm_num)
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hjF
    exact hj (by simp [hjF])

/-- **ALPTJ Lemma 5.2 (r = 1), plan item L4, explicit count.**
`P(∃ F, |F| ≤ m, ∃ E ⊆ F, ∃ z ∈ N(F), ψ α L A_m < ⟪∑_E zᵢXᵢ, ∑_{F∖E} zⱼXⱼ⟫)
  ≤ (12 e N/(m ε))^m e^{-L}`. -/
theorem alptj_lemma52_count {n N m : ℕ} (ν : Fin N → Measure (Fin n → ℝ))
    [∀ i, IsProbabilityMeasure (ν i)] {ψ ε α L : ℝ} (hm : 1 ≤ m) (hmN : m ≤ N)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 < α) (hψ0 : 0 < ψ) (hL0 : 0 ≤ L)
    (hψ : ∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ)
    (net : Finset (Fin N) → Finset (Fin N → ℝ))
    (hnet_card : ∀ F, ((net F).card : ℝ) ≤ (3 / ε) ^ F.card)
    (hnet : ∀ F, ∀ z ∈ net F, (∀ i, i ∉ F → z i = 0) ∧ ∑ i, z i ^ 2 ≤ 1 ∧ ∀ i, |z i| ≤ α) :
    Measure.pi ν {X | ∃ a, AmLe X m a ∧ ∃ F : Finset (Fin N), F.card ≤ m ∧ ∃ E ⊆ F,
        ∃ z ∈ net F,
          ψ * α * L * a < ∑ k, (∑ i ∈ E, z i * X i k) * (∑ j ∈ F \ E, z j * X j k)} ≤
      ENNReal.ofReal ((12 * Real.exp 1 * N / (m * ε)) ^ m * Real.exp (-L)) := by
  classical
  set 𝓕 := (univ : Finset (Finset (Fin N))).filter (fun F => F.card ≤ m)
  set S : Finset (Fin N) → Finset (Fin N) → (Fin N → ℝ) → Set (Fin N → Fin n → ℝ) :=
    fun F E z => {X | ψ * L * Real.sqrt (∑ k, (∑ i ∈ E, z i * X i k) ^ 2) <
        ∑ k, (∑ i ∈ E, z i * X i k) * ∑ j, (if j ∈ F \ E then z j / α else 0) * X j k}
  have hsub : {X : Fin N → Fin n → ℝ | ∃ a, AmLe X m a ∧ ∃ F : Finset (Fin N), F.card ≤ m ∧
      ∃ E ⊆ F, ∃ z ∈ net F,
        ψ * α * L * a < ∑ k, (∑ i ∈ E, z i * X i k) * (∑ j ∈ F \ E, z j * X j k)} ⊆
      ⋃ F ∈ 𝓕, ⋃ E ∈ F.powerset, ⋃ z ∈ net F, S F E z := by
    rintro X ⟨a, hA, F, hF, E, hEF, z, hz, hlt⟩
    simp only [Set.mem_iUnion, Finset.mem_powerset, exists_prop]
    refine ⟨F, by simp [𝓕, hF], E, hEF, z, hz, ?_⟩
    obtain ⟨hzF, hz2, hzα⟩ := hnet F z hz
    simp only [S, Set.mem_setOf_eq]
    have hv : ∀ k, ∑ j, (if j ∈ F \ E then z j / α else 0) * X j k =
        (∑ j ∈ F \ E, z j * X j k) / α := by
      intro k
      simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [hv, ← mul_div_assoc, ← Finset.sum_div]
    rw [lt_div_iff₀ hα]
    -- `‖w‖ ≤ a`
    set z' : Fin N → ℝ := fun i => if i ∈ E then z i else 0
    have hw : ∀ k, ∑ i ∈ E, z i * X i k = ∑ i, z' i * X i k := by
      intro k; simp only [z', ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    have hcard : (univ.filter fun i => z' i ≠ 0).card ≤ m := by
      refine le_trans (Finset.card_le_card fun i hi => ?_) hF
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, z'] at hi
      by_contra h; exact hi (by simp [show i ∉ E from fun h' => h (hEF h')])
    have hz'2 : ∑ i, z' i ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [one_pow]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) hz2
      simp only [z']; split_ifs <;> simp [sq_nonneg]
    have hnorm := alptj_w2_norm_le hm hmN hA zero_le_one z' hcard hz'2
    simp only [← hw, one_mul] at hnorm
    have : ψ * α * L * Real.sqrt (∑ k, (∑ i ∈ E, z i * X i k) ^ 2) ≤ ψ * α * L * a :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    linarith
  have hS : ∀ F E z, (∀ i, |z i| ≤ α) →
      Measure.pi ν (S F E z) ≤ ENNReal.ofReal (2 ^ F.card * Real.exp (-L)) :=
    fun F E z hz => alptj_w2_block52 ν hψ0 hα hψ F E z hz L
  have hunion : Measure.pi ν (⋃ F ∈ 𝓕, ⋃ E ∈ F.powerset, ⋃ z ∈ net F, S F E z) ≤
      ∑ F ∈ 𝓕, ∑ E ∈ F.powerset, ∑ z ∈ net F, ENNReal.ofReal (2 ^ F.card * Real.exp (-L)) := by
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun F _ => ?_)
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun E _ => ?_)
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
    exact hS F E z (hnet F z hz).2.2
  refine (measure_mono hsub).trans (hunion.trans ?_)
  have hg : ∀ F : Finset (Fin N), 0 ≤ (2 : ℝ) ^ F.card * Real.exp (-L) := fun F => by positivity
  rw [ENNReal.sum_ofReal_triple hg]
  · apply ENNReal.ofReal_le_ofReal
    simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    have hx : (1 : ℝ) ≤ 12 / ε := by rw [le_div_iff₀ hε]; linarith
    have hcnt := alptj_w2_count (N := N) hm hmN hx
    calc ∑ F ∈ 𝓕, ((2 : ℕ) ^ F.card : ℕ) * (((net F).card : ℝ) * (2 ^ F.card * Real.exp (-L)))
        ≤ ∑ F ∈ 𝓕, (12 / ε) ^ F.card * Real.exp (-L) := by
          apply Finset.sum_le_sum; intro F _
          have h12 : (12 / ε) ^ F.card = 2 ^ F.card * (3 / ε) ^ F.card * 2 ^ F.card := by
            rw [← mul_pow, ← mul_pow]; congr 1; ring
          rw [h12]; push_cast
          have := hnet_card F
          have h0 : (0 : ℝ) ≤ 2 ^ F.card * Real.exp (-L) := by positivity
          have h2 : (0 : ℝ) ≤ 2 ^ F.card := by positivity
          calc (2 : ℝ) ^ F.card * (((net F).card : ℝ) * (2 ^ F.card * Real.exp (-L)))
              ≤ 2 ^ F.card * ((3 / ε) ^ F.card * (2 ^ F.card * Real.exp (-L))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this h0) h2
            _ = _ := by ring
      _ = (∑ F ∈ 𝓕, (12 / ε) ^ F.card) * Real.exp (-L) := by rw [Finset.sum_mul]
      _ ≤ (Real.exp 1 * N * (12 / ε) / m) ^ m * Real.exp (-L) :=
          mul_le_mul_of_nonneg_right hcnt (Real.exp_pos _).le
      _ = (12 * Real.exp 1 * N / (m * ε)) ^ m * Real.exp (-L) := by
          congr 2; field_simp

/-- **ALPTJ Lemma 5.2 (r = 1), plan item L4.** For `L ≥ 2 m log(12eN/(mε))`:
`P(∃ F, |F| ≤ m, ∃ E ⊆ F, ∃ z ∈ N(F,ε,α), ψ α L A_m < ⟪∑_E zᵢXᵢ, ∑_{F∖E} zⱼXⱼ⟫) ≤ e^{-L/2}`.
The net `N(F,ε,α)` enters only through its cardinality and membership properties. -/
theorem alptj_lemma52 {n N m : ℕ} (ν : Fin N → Measure (Fin n → ℝ))
    [∀ i, IsProbabilityMeasure (ν i)] {ψ ε α L : ℝ} (hm : 1 ≤ m) (hmN : m ≤ N)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 < α) (hψ0 : 0 < ψ)
    (hψ : ∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ)
    (net : Finset (Fin N) → Finset (Fin N → ℝ))
    (hnet_card : ∀ F, ((net F).card : ℝ) ≤ (3 / ε) ^ F.card)
    (hnet : ∀ F, ∀ z ∈ net F, (∀ i, i ∉ F → z i = 0) ∧ ∑ i, z i ^ 2 ≤ 1 ∧ ∀ i, |z i| ≤ α)
    (hL : (m : ℝ) * 2 * Real.log (12 * Real.exp 1 * N / (m * ε)) ≤ L) :
    Measure.pi ν {X | ∃ a, AmLe X m a ∧ ∃ F : Finset (Fin N), F.card ≤ m ∧ ∃ E ⊆ F,
        ∃ z ∈ net F,
          ψ * α * L * a < ∑ k, (∑ i ∈ E, z i * X i k) * (∑ j ∈ F \ E, z j * X j k)} ≤
      ENNReal.ofReal (Real.exp (-(L / 2))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hQ1 : 1 ≤ 12 * Real.exp 1 * N / (m * ε) := by
    rw [le_div_iff₀ (mul_pos hm0 hε), one_mul]
    have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    nlinarith
  have hL0 : 0 ≤ L := le_trans (by have := Real.log_nonneg hQ1; positivity) hL
  refine (alptj_lemma52_count ν hm hmN hε hε1 hα hψ0 hL0 hψ net hnet_card hnet).trans ?_
  exact ENNReal.ofReal_le_ofReal (alptj_w2_pow_exp (by linarith) hL)

/-- The single-block event for L5, as an instance of `alptj_w2_cond` (conditioning on `X_{Fᶜ}`). -/
theorem alptj_w2_block53 {n N : ℕ} (ν : Fin N → Measure (Fin n → ℝ))
    [∀ i, IsProbabilityMeasure (ν i)] {ψ α : ℝ} (hψ0 : 0 < ψ) (hα : 0 < α)
    (hψ : ∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ)
    (F : Finset (Fin N)) (x z : Fin N → ℝ) (hz : ∀ i, |z i| ≤ α) (L : ℝ) :
    Measure.pi ν {X | ψ * L * Real.sqrt (∑ l, (∑ j ∈ Fᶜ, x j * X j l) ^ 2) <
        ∑ l, (∑ j ∈ Fᶜ, x j * X j l) * ∑ i, (if i ∈ F then z i / α else 0) * X i l} ≤
      ENNReal.ofReal (2 ^ F.card * Real.exp (-L)) := by
  classical
  refine (alptj_w2_cond ν hψ0 hψ Fᶜ (fun i => if i ∈ F then z i / α else 0)
    (fun j hj => by simp only [Finset.mem_compl] at hj; simp [hj]) (fun j => ?_)
    (fun X l => ∑ j ∈ Fᶜ, x j * X j l) (by fun_prop)
    (fun X Y h => by funext l; exact Finset.sum_congr rfl fun j hj => by rw [h j hj]) L).trans ?_
  · split_ifs
    · rw [abs_div, abs_of_pos hα, div_le_one hα]; exact hz j
    · simp
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply pow_le_pow_right₀ (by norm_num)
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hjF
    exact hj (by simp [hjF])

/-- **ALPTJ Lemma 5.3 (r = 1), plan item L5, with the rate `e^{-L}`.** For `B` a finite set of
`m`-sparse vectors of norm `≤ β`:
`P(∃ F, |F| ≤ k, ∃ x ∈ B, ∃ z ∈ N(F), ψ α β L A_m < ⟪∑_F zᵢXᵢ, ∑_{j∉F} xⱼXⱼ⟫)
  ≤ |B| (6eN/(kε))^k e^{-L}`. -/
theorem alptj_lemma53_strong {n N m k : ℕ} (ν : Fin N → Measure (Fin n → ℝ))
    [∀ i, IsProbabilityMeasure (ν i)] {ψ ε α β L : ℝ} (hk : 1 ≤ k) (hkN : k ≤ N) (hm : 1 ≤ m)
    (hmN : m ≤ N) (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 < α) (hβ : 0 < β) (hL : 0 < L)
    (hψ0 : 0 < ψ)
    (hψ : ∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ)
    (net : Finset (Fin N) → Finset (Fin N → ℝ))
    (hnet_card : ∀ F, ((net F).card : ℝ) ≤ (3 / ε) ^ F.card)
    (hnet : ∀ F, ∀ z ∈ net F, (∀ i, i ∉ F → z i = 0) ∧ ∑ i, z i ^ 2 ≤ 1 ∧ ∀ i, |z i| ≤ α)
    (B : Finset (Fin N → ℝ))
    (hB : ∀ x ∈ B, (univ.filter fun i => x i ≠ 0).card ≤ m ∧ ∑ i, x i ^ 2 ≤ β ^ 2) :
    Measure.pi ν {X | ∃ a, AmLe X m a ∧ ∃ F : Finset (Fin N), F.card ≤ k ∧ ∃ x ∈ B,
        ∃ z ∈ net F,
          ψ * α * β * L * a < ∑ l, (∑ i ∈ F, z i * X i l) * (∑ j ∈ Fᶜ, x j * X j l)} ≤
      ENNReal.ofReal (B.card * (6 * Real.exp 1 * N / (k * ε)) ^ k * Real.exp (-L)) := by
  classical
  set 𝓕 := (univ : Finset (Finset (Fin N))).filter (fun F => F.card ≤ k)
  set S : Finset (Fin N) → (Fin N → ℝ) → (Fin N → ℝ) → Set (Fin N → Fin n → ℝ) :=
    fun F x z => {X | ψ * L * Real.sqrt (∑ l, (∑ j ∈ Fᶜ, x j * X j l) ^ 2) <
        ∑ l, (∑ j ∈ Fᶜ, x j * X j l) * ∑ i, (if i ∈ F then z i / α else 0) * X i l}
  have hsub : {X : Fin N → Fin n → ℝ | ∃ a, AmLe X m a ∧ ∃ F : Finset (Fin N), F.card ≤ k ∧
      ∃ x ∈ B, ∃ z ∈ net F,
        ψ * α * β * L * a < ∑ l, (∑ i ∈ F, z i * X i l) * (∑ j ∈ Fᶜ, x j * X j l)} ⊆
      ⋃ F ∈ 𝓕, ⋃ x ∈ B, ⋃ z ∈ net F, S F x z := by
    rintro X ⟨a, hA, F, hF, x, hx, z, hz, hlt⟩
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨F, by simp [𝓕, hF], x, hx, z, hz, ?_⟩
    obtain ⟨hxm, hx2⟩ := hB x hx
    simp only [S, Set.mem_setOf_eq]
    have hv : ∀ l, ∑ i, (if i ∈ F then z i / α else 0) * X i l =
        (∑ i ∈ F, z i * X i l) / α := by
      intro l
      simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [hv, ← mul_div_assoc, ← Finset.sum_div]
    rw [lt_div_iff₀ hα]
    set x' : Fin N → ℝ := fun j => if j ∈ Fᶜ then x j else 0
    have hw : ∀ l, ∑ j ∈ Fᶜ, x j * X j l = ∑ j, x' j * X j l := by
      intro l; simp only [x', ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    have hcard : (univ.filter fun i => x' i ≠ 0).card ≤ m := by
      refine le_trans (Finset.card_le_card fun i hi => ?_) hxm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x'] at hi ⊢
      intro h; exact hi (by simp [h])
    have hx'2 : ∑ i, x' i ^ 2 ≤ β ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) hx2
      simp only [x']; split_ifs <;> simp [sq_nonneg]
    have hnorm := alptj_w2_norm_le hm hmN hA hβ.le x' hcard hx'2
    simp only [← hw] at hnorm
    have : ψ * α * L * Real.sqrt (∑ l, (∑ j ∈ Fᶜ, x j * X j l) ^ 2) ≤ ψ * α * L * (β * a) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    have e : ∑ l, (∑ i ∈ F, z i * X i l) * (∑ j ∈ Fᶜ, x j * X j l) =
        ∑ l, (∑ j ∈ Fᶜ, x j * X j l) * (∑ i ∈ F, z i * X i l) :=
      Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [e] at hlt
    nlinarith
  have hunion : Measure.pi ν (⋃ F ∈ 𝓕, ⋃ x ∈ B, ⋃ z ∈ net F, S F x z) ≤
      ∑ F ∈ 𝓕, ∑ x ∈ B, ∑ z ∈ net F, ENNReal.ofReal (2 ^ F.card * Real.exp (-L)) := by
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun F _ => ?_)
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
    exact alptj_w2_block53 ν hψ0 hα hψ F x z (hnet F z hz).2.2 L
  refine (measure_mono hsub).trans (hunion.trans ?_)
  have hg : ∀ F : Finset (Fin N), 0 ≤ (2 : ℝ) ^ F.card * Real.exp (-L) := fun F => by positivity
  rw [ENNReal.sum_ofReal_triple hg]
  apply ENNReal.ofReal_le_ofReal
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hx : (1 : ℝ) ≤ 6 / ε := by rw [le_div_iff₀ hε]; linarith
  have hcnt := alptj_w2_count (N := N) hk hkN hx
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  calc ∑ F ∈ 𝓕, (B.card : ℝ) * (((net F).card : ℝ) * (2 ^ F.card * Real.exp (-L)))
      ≤ ∑ F ∈ 𝓕, B.card * ((6 / ε) ^ F.card * Real.exp (-L)) := by
        apply Finset.sum_le_sum; intro F _
        have h6 : (6 / ε) ^ F.card = (3 / ε) ^ F.card * 2 ^ F.card := by
          rw [← mul_pow]; congr 1; ring
        have h0 : (0 : ℝ) ≤ 2 ^ F.card * Real.exp (-L) := by positivity
        rw [h6, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hnet_card F) h0) hB0
    _ = B.card * (∑ F ∈ 𝓕, (6 / ε) ^ F.card) * Real.exp (-L) := by
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    _ ≤ B.card * (Real.exp 1 * N * (6 / ε) / k) ^ k * Real.exp (-L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcnt hB0) (Real.exp_pos _).le
    _ = B.card * (6 * Real.exp 1 * N / (k * ε)) ^ k * Real.exp (-L) := by
        congr 3; field_simp

/-- **ALPTJ Lemma 5.3 (r = 1), plan item L5**, in the paper's form with `exp(-L/2)`:
`P(sup_{|F| ≤ k} sup_{x ∈ B} sup_{z ∈ N(F,ε,α)} ⟪∑_F zᵢXᵢ, ∑_{j∉F} xⱼXⱼ⟫ > ψαβL A_m)
  ≤ M (6eN/(kε))^k exp(-L/2)`, `M = |B|`. -/
theorem alptj_lemma53 {n N m k : ℕ} (ν : Fin N → Measure (Fin n → ℝ))
    [∀ i, IsProbabilityMeasure (ν i)] {ψ ε α β L : ℝ} (hk : 1 ≤ k) (hkN : k ≤ N) (hm : 1 ≤ m)
    (hmN : m ≤ N) (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 < α) (hβ : 0 < β) (hL : 0 < L)
    (hψ0 : 0 < ψ)
    (hψ : ∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ)
    (net : Finset (Fin N) → Finset (Fin N → ℝ))
    (hnet_card : ∀ F, ((net F).card : ℝ) ≤ (3 / ε) ^ F.card)
    (hnet : ∀ F, ∀ z ∈ net F, (∀ i, i ∉ F → z i = 0) ∧ ∑ i, z i ^ 2 ≤ 1 ∧ ∀ i, |z i| ≤ α)
    (B : Finset (Fin N → ℝ))
    (hB : ∀ x ∈ B, (univ.filter fun i => x i ≠ 0).card ≤ m ∧ ∑ i, x i ^ 2 ≤ β ^ 2) :
    Measure.pi ν {X | ∃ a, AmLe X m a ∧ ∃ F : Finset (Fin N), F.card ≤ k ∧ ∃ x ∈ B,
        ∃ z ∈ net F,
          ψ * α * β * L * a < ∑ l, (∑ i ∈ F, z i * X i l) * (∑ j ∈ Fᶜ, x j * X j l)} ≤
      ENNReal.ofReal (B.card * (6 * Real.exp 1 * N / (k * ε)) ^ k * Real.exp (-(L / 2))) := by
  refine (alptj_lemma53_strong ν hk hkN hm hmN hε hε1 hα hβ hL hψ0 hψ net hnet_card hnet B
    hB).trans (ENNReal.ofReal_le_ofReal ?_)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hQ : 0 ≤ (B.card : ℝ) * (6 * Real.exp 1 * N / (k * ε)) ^ k := by positivity
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hQ

end EllipsoidFitting.TighterWindow
