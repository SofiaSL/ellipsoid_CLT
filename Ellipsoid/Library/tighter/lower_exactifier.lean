import Mathlib
import Ellipsoid.Library.tighter.exactification
import Ellipsoid.Library.tighter.model_bridge
import Ellipsoid.Library.tighter.rate_asymptotics

/-! # Greedy head selection and the dual estimate for the full adjoint -/

open MeasureTheory Filter Topology Matrix
open scoped ENNReal BigOperators

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d m : ℕ}

/-- `L*_X λ = ∑ᵢ λᵢ Wᵢ`. -/
noncomputable def adjMap (v : Fin m → Fin d → ℝ) (x : Fin m → ℝ) : Mat d :=
  ∑ i, x i • features v i

noncomputable def l1 (x : Fin m → ℝ) : ℝ := ∑ i, |x i|
noncomputable def sqSum (x : Fin m → ℝ) : ℝ := ∑ i, x i ^ 2
noncomputable def l2 (x : Fin m → ℝ) : ℝ := Real.sqrt (sqSum x)

/-- `K`-light: `‖t‖_∞² ≤ ‖t‖₂²/(K d)`. -/
def IsLight (K : ℝ) (d : ℕ) (t : Fin m → ℝ) : Prop := ∀ i, t i ^ 2 ≤ sqSum t / (K * d)

noncomputable def suppCard (x : Fin m → ℝ) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card

/-- `x` restricted to `I` and to `Iᶜ`. -/
def onI (I : Finset (Fin m)) (x : Fin m → ℝ) : Fin m → ℝ := fun i => if i ∈ I then x i else 0
def offI (I : Finset (Fin m)) (x : Fin m → ℝ) : Fin m → ℝ := fun i => if i ∈ I then 0 else x i

/-- `‖M‖_* ≤ s` in dual form. -/
def NucLe (M : Mat d) (s : ℝ) : Prop := ∀ Δ : Mat d, QFBound Δ 1 → frobInner M Δ ≤ s

/-- `‖M‖_* ≥ s` in dual (approximate certificate) form. -/
def NucGe (M : Mat d) (s : ℝ) : Prop := ∀ s' < s, ∃ Δ : Mat d, QFBound Δ 1 ∧ s' ≤ frobInner M Δ

theorem adjMap_add (v : Fin m → Fin d → ℝ) (x y : Fin m → ℝ) :
    adjMap v (x + y) = adjMap v x + adjMap v y := by
  simp [adjMap, add_smul, Finset.sum_add_distrib]

theorem adjMap_neg (v : Fin m → Fin d → ℝ) (x : Fin m → ℝ) : adjMap v (-x) = -adjMap v x := by
  simp [adjMap, neg_smul, Finset.sum_neg_distrib]

theorem onI_add_offI (I : Finset (Fin m)) (x : Fin m → ℝ) : onI I x + offI I x = x := by
  funext i; simp only [onI, offI, Pi.add_apply]; split_ifs <;> simp

theorem nucGe_add {A B : Mat d} {s r : ℝ} (hA : NucGe A s) (hB : NucLe (-B) r) :
    NucGe (A + B) (s - r) := by
  intro s' hs'
  obtain ⟨Δ, hΔ, h⟩ := hA (s' + r) (by linarith)
  refine ⟨Δ, hΔ, ?_⟩
  have h2 := hB Δ hΔ
  have e : frobInner (-B) Δ = -frobInner B Δ := by
    have := frobInner_smul_left (-1) B Δ
    simpa using this
  rw [frobInner_add_left]
  linarith

theorem le_of_nucGe_nucLe {A : Mat d} {s r : ℝ} (hs : NucGe A s) (hr : NucLe A r) : s ≤ r := by
  by_contra h
  rw [not_le] at h
  obtain ⟨Δ, hΔ, h'⟩ := hs ((r + s) / 2) (by linarith)
  have := hr Δ hΔ
  linarith

theorem sqSum_nonneg (x : Fin m → ℝ) : 0 ≤ sqSum x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem l1_nonneg (x : Fin m → ℝ) : 0 ≤ l1 x := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l2_nonneg (x : Fin m → ℝ) : 0 ≤ l2 x := Real.sqrt_nonneg _

theorem l2_neg (x : Fin m → ℝ) : l2 (-x) = l2 x := by simp [l2, sqSum]

theorem sqSum_le_l1_sq (x : Fin m → ℝ) : sqSum x ≤ l1 x ^ 2 := by
  unfold sqSum l1
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have : |x i| * |x i| ≤ ∑ j, |x i| * |x j| :=
    Finset.single_le_sum (f := fun j => |x i| * |x j|)
      (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
  calc x i ^ 2 = |x i| * |x i| := by rw [abs_mul_abs_self, sq]
    _ ≤ _ := this

theorem sqSum_onI_add_offI (I : Finset (Fin m)) (x : Fin m → ℝ) :
    sqSum x = sqSum (onI I x) + sqSum (offI I x) := by
  unfold sqSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [onI, offI]; split_ifs <;> simp

theorem sqSum_offI_insert {I : Finset (Fin m)} {i : Fin m} (hi : i ∉ I) (x : Fin m → ℝ) :
    sqSum (offI (insert i I) x) = sqSum (offI I x) - x i ^ 2 := by
  unfold sqSum
  have : ∀ j, (offI (insert i I) x j) ^ 2 = (offI I x j) ^ 2 - if j = i then x i ^ 2 else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [offI, hi]
    · simp [offI, Finset.mem_insert, hj]
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem suppCard_onI_le (I : Finset (Fin m)) (x : Fin m → ℝ) : suppCard (onI I x) ≤ I.card := by
  unfold suppCard
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi
  by_contra h
  exact hi.2 (by simp [onI, h])

/-- For every `k`, some `I` with `|I| ≤ k` has a `K`-light tail, or a tail with
`‖t‖₂² ≤ (1 - 1/(Kd))^k ‖λ‖₂²`. -/
theorem greedy_shelling {K : ℝ} (hKd : 1 ≤ K * d) (x : Fin m → ℝ) (k : ℕ) :
    ∃ I : Finset (Fin m), I.card ≤ k ∧
      (IsLight K d (offI I x) ∨ sqSum (offI I x) ≤ (1 - 1 / (K * d)) ^ k * sqSum x) := by
  have hKd0 : 0 < K * d := by linarith
  have hq : 0 ≤ 1 - 1 / (K * d) := by
    rw [sub_nonneg, div_le_one hKd0]; exact hKd
  induction k with
  | zero =>
    refine ⟨∅, by simp, Or.inr ?_⟩
    have : offI (∅ : Finset (Fin m)) x = x := by funext i; simp [offI]
    rw [this]; simp
  | succ k ih =>
    obtain ⟨I, hI, h⟩ := ih
    by_cases hl : IsLight K d (offI I x)
    · exact ⟨I, by omega, Or.inl hl⟩
    rcases h with h | h
    · exact absurd h hl
    simp only [IsLight, not_forall, not_le] at hl
    obtain ⟨i, hi⟩ := hl
    have hiI : i ∉ I := by
      intro hm
      have : offI I x i = 0 := by simp [offI, hm]
      rw [this] at hi
      have : 0 ≤ sqSum (offI I x) / (K * d) := div_nonneg (sqSum_nonneg _) hKd0.le
      norm_num at hi; linarith
    have hxi : offI I x i = x i := by simp [offI, hiI]
    refine ⟨insert i I, (Finset.card_insert_le _ _).trans (by omega), Or.inr ?_⟩
    rw [sqSum_offI_insert hiI, ← hxi]
    have hS := sqSum_nonneg (offI I x)
    have e1 : sqSum (offI I x) - offI I x i ^ 2 ≤ (1 - 1 / (K * d)) * sqSum (offI I x) := by
      have : sqSum (offI I x) / (K * d) = 1 / (K * d) * sqSum (offI I x) := by ring
      nlinarith
    calc sqSum (offI I x) - offI I x i ^ 2 ≤ (1 - 1 / (K * d)) * sqSum (offI I x) := e1
      _ ≤ (1 - 1 / (K * d)) * ((1 - 1 / (K * d)) ^ k * sqSum x) :=
          mul_le_mul_of_nonneg_left h hq
      _ = (1 - 1 / (K * d)) ^ (k + 1) * sqSum x := by ring

/-- KS (45) good event. -/
def UpperGood (C : ℝ) (v : Fin m → Fin d → ℝ) : Prop :=
  ∀ z : Fin m → ℝ, NucLe (adjMap v z) (C * d * l2 z)

/-- KS (48) good event. -/
def SparseGood (c C0 : ℝ) (v : Fin m → Fin d → ℝ) : Prop :=
  ∀ h : Fin m → ℝ, (suppCard h : ℝ) ≤ C0 * d * Real.log d →
    NucGe (adjMap v h) (c * (Real.sqrt d / Real.log d ^ 4) * l1 h)

/-- A light tail remains visible after adding arbitrary coefficients on a
sparse head. Paper: Lemma 6.18, using the full centered adjoint. -/
def LightTailGood (K γ C0 : ℝ) (v : Fin m → Fin d → ℝ) : Prop :=
  ∀ I : Finset (Fin m), (I.card : ℝ) ≤ C0 * d * Real.log d →
    ∀ h t : Fin m → ℝ, (∀ i, i ∉ I → h i = 0) → (∀ i, i ∈ I → t i = 0) → IsLight K d t →
      NucGe (adjMap v (h + t)) (γ * d * l2 t)

theorem sum_mul_le_l2_mul_l2 (x y : Fin m → ℝ) : ∑ i, x i * y i ≤ l2 x * l2 y := by
  unfold l2 sqSum
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _))

theorem sum_mul_le_l1_mul {x y : Fin m → ℝ} {B : ℝ} (hB : ∀ i, |y i| ≤ B) :
    ∑ i, x i * y i ≤ l1 x * B := by
  unfold l1
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc x i * y i ≤ |x i * y i| := le_abs_self _
    _ = |x i| * |y i| := abs_mul _ _
    _ ≤ |x i| * B := mul_le_mul_of_nonneg_left (hB i) (abs_nonneg _)

/-- The head and tail estimates imply the uniform pairing bound. Lean uses
the full centered matrix and the logarithmic sparse estimate from KS.
Paper: Proposition 6.16 and Corollary 6.19. -/
theorem exact_core (v : Fin m → Fin d → ℝ) {K γ c C a : ℝ} (k : ℕ) (hγ : 0 < γ) (hc : 0 < c)
    (ha : 0 < a) (hC : 0 ≤ C)
    (hup : ∀ z : Fin m → ℝ, NucLe (adjMap v z) (C * d * l2 z))
    (hsp : ∀ h : Fin m → ℝ, suppCard h ≤ k → NucGe (adjMap v h) (c * a * l1 h))
    (hlt : ∀ I : Finset (Fin m), I.card ≤ k → ∀ h t : Fin m → ℝ, (∀ i, i ∉ I → h i = 0) →
      (∀ i, i ∈ I → t i = 0) → IsLight K d t →
      NucGe (adjMap v (h + t)) (γ * d * l2 t))
    (hd2 : (2 : ℝ) ≤ d) (hKd : 1 ≤ K * d) (hpow : (1 - 1 / (K * d)) ^ k ≤ 1 / (d : ℝ) ^ 4)
    (hscale : C ≤ c / 2 * a) (ha1 : 1 ≤ a)
    (x : Fin m → ℝ) (hx : NucLe (adjMap v x) 1) (y : Fin m → ℝ) {B : ℝ}
    (hB : ∀ i, |y i| ≤ B) (hB0 : 0 ≤ B) :
    ∑ i, x i * y i ≤ max ((1 + C / γ) / c) (max (1 / γ) (2 / c)) * (B / a + l2 y / d) := by
  set Kc := max ((1 + C / γ) / c) (max (1 / γ) (2 / c))
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨I, hI, hsh⟩ := greedy_shelling hKd x k
  set h := onI I x
  set t := offI I x
  have hht : h + t = x := onI_add_offI I x
  have hh0 : ∀ i, i ∉ I → h i = 0 := fun i hi => by simp [h, onI, hi]
  have ht0 : ∀ i, i ∈ I → t i = 0 := fun i hi => by simp [t, offI, hi]
  have hsupp : suppCard h ≤ k := (suppCard_onI_le I x).trans hI
  have hl1 := l1_nonneg h
  have hl2 := l2_nonneg t
  -- s₂ ≤ 1
  have hs2 : NucGe (adjMap v x) (c * a * l1 h - C * d * l2 t) := by
    rw [← hht, adjMap_add]
    refine nucGe_add (hsp h hsupp) ?_
    rw [← adjMap_neg, ← l2_neg t]
    exact hup (-t)
  have hs2' := le_of_nucGe_nucLe hs2 hx
  -- the two cases
  have hbound : a * l1 h ≤ Kc ∧ d * l2 t ≤ Kc := by
    rcases hsh with hA | hsm
    · have hs1 := le_of_nucGe_nucLe (by rw [← hht]; exact hlt I hI h t hh0 ht0 hA) hx
      have e1 : d * l2 t ≤ 1 / γ := by
        rw [le_div_iff₀ hγ]; nlinarith
      have e2 : a * l1 h ≤ (1 + C / γ) / c := by
        rw [le_div_iff₀ hc]
        have : C * d * l2 t ≤ C / γ := by
          have := mul_le_mul_of_nonneg_left e1 hC
          calc C * d * l2 t = C * (d * l2 t) := by ring
            _ ≤ C * (1 / γ) := this
            _ = C / γ := by ring
        nlinarith
      exact ⟨e2.trans (le_max_left _ _),
        e1.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    · -- At the cutoff, the squared mass of the tail is at most d⁻⁴ of the total.
      have hB' : d * l2 t ≤ l1 h := by
        have hsq := sqSum_onI_add_offI I x
        have hd4 : (16 : ℝ) ≤ (d : ℝ) ^ 4 := by
          have : (2 : ℝ) ^ 4 ≤ (d : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hd2 4
          norm_num at this; linarith
        have hd4p : (0 : ℝ) < (d : ℝ) ^ 4 := by positivity
        have hT : sqSum t ≤ (sqSum h + sqSum t) / (d : ℝ) ^ 4 := by
          have := hsm.trans (mul_le_mul_of_nonneg_right hpow (sqSum_nonneg x))
          rw [hsq] at this
          calc sqSum t ≤ 1 / (d : ℝ) ^ 4 * (sqSum h + sqSum t) := this
            _ = _ := by ring
        have hT2 : (d : ℝ) ^ 2 * sqSum t ≤ sqSum h := by
          rw [le_div_iff₀ hd4p] at hT
          have hSt := sqSum_nonneg t
          have hSh := sqSum_nonneg h
          have hdd : (d : ℝ) ^ 4 = (d : ℝ) ^ 2 * (d : ℝ) ^ 2 := by ring
          have hd2' : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
          nlinarith
        apply le_of_sq_le_sq _ hl1
        rw [mul_pow, l2, Real.sq_sqrt (sqSum_nonneg _)]
        exact hT2.trans (sqSum_le_l1_sq h)
      have hCt : C * d * l2 t ≤ c / 2 * a * l1 h := by
        rw [mul_assoc C]
        exact (mul_le_mul_of_nonneg_left hB' hC).trans
          (mul_le_mul_of_nonneg_right hscale hl1)
      have hah : a * l1 h ≤ 2 / c := by
        rw [le_div_iff₀ hc]
        linarith only [hs2', hCt]
      have hdt : d * l2 t ≤ 2 / c :=
        hB'.trans ((le_mul_of_one_le_left hl1 ha1).trans hah)
      exact ⟨hah.trans ((le_max_right _ _).trans (le_max_right _ _)),
        hdt.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  -- final estimate
  have hsum : ∑ i, x i * y i = ∑ i, h i * y i + ∑ i, t i * y i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul]; congr 1; exact (congrFun hht i).symm
  have e1 := sum_mul_le_l1_mul (x := h) hB
  have e2 := sum_mul_le_l2_mul_l2 t y
  have hBa : 0 ≤ B / a := div_nonneg hB0 ha.le
  have hyd : 0 ≤ l2 y / d := div_nonneg (l2_nonneg y) hd0.le
  have r1 : l1 h * B = (a * l1 h) * (B / a) := by field_simp
  have r2 : l2 t * l2 y = (d * l2 t) * (l2 y / d) := by field_simp
  rw [hsum]
  calc ∑ i, h i * y i + ∑ i, t i * y i ≤ l1 h * B + l2 t * l2 y := add_le_add e1 e2
    _ = (a * l1 h) * (B / a) + (d * l2 t) * (l2 y / d) := by rw [r1, r2]
    _ ≤ Kc * (B / a) + Kc * (l2 y / d) :=
        add_le_add (mul_le_mul_of_nonneg_right hbound.1 hBa)
          (mul_le_mul_of_nonneg_right hbound.2 hyd)
    _ = Kc * (B / a + l2 y / d) := by ring

theorem one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

/-- The eventual scalar conditions of `exact_core` for `k = ⌈4 K d log d⌉₊`,
`a = √d/(log d)⁴`. -/
theorem eventually_exact_conditions {K c C : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, (2 : ℝ) ≤ d ∧ 1 ≤ K * d ∧ 0 < Real.log d ∧
      ((⌈4 * K * d * Real.log d⌉₊ : ℕ) : ℝ) ≤ 5 * K * d * Real.log d ∧
      (1 - 1 / (K * d)) ^ ⌈4 * K * d * Real.log d⌉₊ ≤ 1 / (d : ℝ) ^ 4 ∧
      C ≤ c / 2 * (Real.sqrt d / Real.log d ^ 4) ∧
      1 ≤ Real.sqrt d / Real.log d ^ 4 := by
  have hl : Tendsto (fun d : ℕ => (Real.log d)^4 / Real.sqrt d) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 8 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hs := h.sqrt
    rw [Real.sqrt_zero] at hs
    refine hs.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    simp only [Function.comp_apply, one_mul, add_zero]
    rw [Real.sqrt_div (by positivity), show 8 = 4 * (2 : ℕ) by decide,
      pow_mul, Real.sqrt_sq (by positivity)]
  have hKe : ∀ᶠ d : ℕ in atTop, (1 / K + 3 : ℝ) ≤ d :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hm := (hl.const_mul C)
  rw [mul_zero] at hm
  filter_upwards [hKe, hm.eventually_le_const (half_pos hc), hl.eventually_le_const one_pos]
    with d hd h1 h2
  have hd3 : (3 : ℝ) ≤ d := by have : 0 < 1 / K := by positivity
                               linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hKd : 1 ≤ K * d := by
    have : 1 / K ≤ d := by linarith
    rw [div_le_iff₀ hK] at this; linarith
  have hlog1 : 1 ≤ Real.log d := one_le_log_of_three_le hd3
  have hlog : 0 < Real.log d := by linarith
  have hKdl : 1 ≤ K * d * Real.log d := by nlinarith
  have hl4 : 0 < Real.log d ^ 4 := by positivity
  refine ⟨by linarith, hKd, hlog, ?_, ?_, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * K * d * Real.log d by positivity)
    nlinarith
  · set q := 1 / (K * d)
    set k := ⌈4 * K * d * Real.log d⌉₊
    have hq0 : 0 ≤ 1 - q := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hKd
    have hk : 4 * K * d * Real.log d ≤ (k : ℝ) := Nat.le_ceil _
    have hqk : 4 * Real.log d ≤ (k : ℝ) * q := by
      have hKd0 : 0 < K * d := by linarith
      rw [show (k : ℝ) * q = k / (K * d) by simp [q, div_eq_mul_inv], le_div_iff₀ hKd0]
      nlinarith
    calc (1 - q) ^ k ≤ Real.exp (-q) ^ k :=
          pow_le_pow_left₀ hq0 (by linarith [Real.add_one_le_exp (-q)]) k
      _ = Real.exp ((k : ℝ) * (-q)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(4 * Real.log d)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (d : ℝ) ^ 4 := by
          rw [Real.exp_neg, show 4 * Real.log d = ((4 : ℕ) : ℝ) * Real.log d by norm_num,
            Real.exp_nat_mul, Real.exp_log hd0]; simp
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h1
    rwa [← mul_div_assoc, le_div_iff₀ hl4]
  · rw [div_le_iff₀ (by positivity), one_mul] at h2
    rwa [le_div_iff₀ hl4, one_mul]

end EllipsoidFitting.TighterWindow
