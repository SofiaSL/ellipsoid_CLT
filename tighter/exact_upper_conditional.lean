import tighter.lower_exactifier
import tighter.exact_upper_psi1
import tighter.gaussian_linalg

/-!
# KS Proposition 3.1 (45) from ALPTJ Theorem 3.3 (conditional only on ALPTJ Thm 3.3)

**External input (exact).** `ALPTJ33` states Theorem 3.3 of Adamczak–Litvak–Pajor–Tomczak-
Jaegermann, *Restricted isometry property of matrices with independent columns and neighborly
polytopes by random sampling*, arXiv:0904.4723, for `r = 1`, with the universal constants `C, c`
existentially quantified:

for independent `X₁, …, X_N ∈ ℝⁿ` with `‖⟨Xᵢ, y⟩‖_{ψ₁} ≤ ψ` for all unit `y`, `1 ≤ m ≤ min(N, n)`,
`θ' ∈ (0,1)` and `K, K' ≥ 1`, setting `ξ = ψ K + K'`,
`δ_m(A/√n) ≤ C ξ² √(m/n) log(e N/(m √(m/n))) + θ'`
with probability at least
`1 - C exp(-c K √m log(e N/(m √(m/n)))) - P(maxᵢ |Xᵢ| ≥ K'√n) - P(maxᵢ ||Xᵢ|²/n - 1| ≥ θ')`.

Here `δ_m` is the restricted-isometry constant (ALPTJ Def. 3.1) of the `n × N` matrix `A` with
columns `Xᵢ`: `(1 - δ)|z|² ≤ |Az|²/n ≤ (1 + δ)|z|²` for `m`-sparse `z` (`RIPLe`).

**Proved here.**
* `featVec g = vec(g gᵀ - I) ∈ ℝ^{d²}`, with `‖⟨featVec g, y⟩‖_{ψ₁} ≤ 8` (`psi1_featVec`, from
  `psi1_quadForm`). This is ALPTJ's condition H1(1, 8).
* Norm concentration of `|featVec g|²/d²` from A05's chi-square tails (`prob_featVec_norm_bad`).
* The deterministic step `upperGood_of_rip`: `RIPLe` of order `N` (all `z`), with `N ≤ d²`, gives
  `UpperGood √(1+δ)`. The argument is `‖Σ zᵢ Wᵢ‖_* ≤ √d ‖Σ zᵢ Wᵢ‖_F`.
* `ksUpperHyp_of_alptj : ALPTJ33 → Tendsto m atTop atTop → (∀ᶠ d, m d ≤ d²) → KSUpperHyp m`.
-/

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-! ## The ALPTJ input -/

/-- `δ`-RIP of order `m` of the columns `X i ∈ ℝⁿ`, normalized by `n`. -/
def RIPLe {n N : ℕ} (X : Fin N → Fin n → ℝ) (m : ℕ) (δ : ℝ) : Prop :=
  ∀ z : Fin N → ℝ, (Finset.univ.filter fun i => z i ≠ 0).card ≤ m →
    |(∑ k, (∑ i, z i * X i k) ^ 2) / n - ∑ i, z i ^ 2| ≤ δ * ∑ i, z i ^ 2

/-- `log(e N / (m √(m/n)))`. -/
noncomputable def alptjLog (n N m : ℕ) : ℝ :=
  Real.log (Real.exp 1 * N / (m * Real.sqrt ((m : ℝ) / n)))

/-- **ALPTJ, arXiv:0904.4723, Theorem 3.3 (r = 1)**, as an explicit hypothesis. -/
def ALPTJ33 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n N m : ℕ) (ν : Fin N → Measure (Fin n → ℝ)) [∀ i, IsProbabilityMeasure (ν i)]
      (ψ θ K K' : ℝ), 1 ≤ m → m ≤ N → m ≤ n → 0 < θ → θ < 1 → 1 ≤ K → 1 ≤ K' →
      (∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ) →
      Measure.pi ν {X | ¬ RIPLe X m
          (C * (ψ * K + K') ^ 2 * (Real.sqrt ((m : ℝ) / n) * alptjLog n N m) + θ)} ≤
        ENNReal.ofReal (C * Real.exp (-(c * K * Real.sqrt m * alptjLog n N m))) +
        Measure.pi ν {X | ∃ i, K' * Real.sqrt n ≤ Real.sqrt (∑ k, X i k ^ 2)} +
        Measure.pi ν {X | ∃ i, θ ≤ |(∑ k, X i k ^ 2) / n - 1|}

/-! ## The feature vectors -/

variable {d : ℕ}

/-- Index identification `Fin (d*d) ≃ Fin d × Fin d`. -/
def upIdx (d : ℕ) : Fin (d * d) ≃ Fin d × Fin d := finProdFinEquiv.symm

/-- `vec(g gᵀ - I)`. -/
noncomputable def featVec (g : Fin d → ℝ) : Fin (d * d) → ℝ :=
  fun k => (vecMulVec g g - 1) ((upIdx d) k).1 ((upIdx d) k).2

theorem measurable_featVec : Measurable (featVec (d := d)) := by
  apply measurable_pi_iff.mpr; intro k
  simp only [featVec, Matrix.sub_apply, vecMulVec_apply]
  fun_prop

theorem sum_over_upIdx (F : Fin d → Fin d → ℝ) :
    ∑ k, F ((upIdx d) k).1 ((upIdx d) k).2 = ∑ a, ∑ b, F a b := by
  rw [Equiv.sum_comp (upIdx d) (fun p => F p.1 p.2), Fintype.sum_prod_type]

/-- `⟨featVec g, y⟩ = gᵀ B g - Tr B` with `B_{ab} = y_{(a,b)}`. -/
noncomputable def yMat (y : Fin (d * d) → ℝ) : Mat d := Matrix.of fun a b => y ((upIdx d).symm (a, b))

theorem featVec_dot (g : Fin d → ℝ) (y : Fin (d * d) → ℝ) :
    ∑ k, featVec g k * y k = g ⬝ᵥ (yMat y *ᵥ g) - (yMat y).trace := by
  have hy : ∀ k, y k = yMat y ((upIdx d) k).1 ((upIdx d) k).2 := fun k => by simp [yMat]
  simp_rw [featVec]
  rw [show (∑ k, (vecMulVec g g - 1) ((upIdx d) k).1 ((upIdx d) k).2 * y k) =
    ∑ k, ((vecMulVec g g - 1) ((upIdx d) k).1 ((upIdx d) k).2 *
      yMat y ((upIdx d) k).1 ((upIdx d) k).2) from Finset.sum_congr rfl fun k _ => by rw [← hy],
    sum_over_upIdx (fun a b => (vecMulVec g g - 1) a b * yMat y a b), quadForm_eq_sum]
  simp only [Matrix.sub_apply, vecMulVec_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · simp [Matrix.trace, ite_mul]

/-- The symmetric part of `yMat y` has Frobenius norm at most `|y|`. -/
noncomputable def ySym (y : Fin (d * d) → ℝ) : Mat d := (1 / 2 : ℝ) • (yMat y + (yMat y)ᵀ)

theorem ySym_isSymm (y : Fin (d * d) → ℝ) : (ySym y).IsSymm := by
  unfold ySym IsSymm
  rw [transpose_smul, transpose_add, transpose_transpose, add_comm]

theorem quad_ySym (g : Fin d → ℝ) (y : Fin (d * d) → ℝ) :
    g ⬝ᵥ (ySym y *ᵥ g) - (ySym y).trace = g ⬝ᵥ (yMat y *ᵥ g) - (yMat y).trace := by
  have h1 : g ⬝ᵥ ((yMat y)ᵀ *ᵥ g) = g ⬝ᵥ (yMat y *ᵥ g) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  simp only [ySym, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, h1, trace_smul,
    trace_add, trace_transpose, smul_eq_mul]
  ring

theorem frob_ySym_le (y : Fin (d * d) → ℝ) : frobInner (ySym y) (ySym y) ≤ ∑ k, y k ^ 2 := by
  have hy : ∑ k, y k ^ 2 = ∑ a, ∑ b, yMat y a b ^ 2 := by
    rw [← sum_over_upIdx (fun a b => yMat y a b ^ 2)]; simp [yMat]
  rw [hy, frobInner_eq_sum]
  simp only [ySym, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  have hsw : ∑ a, ∑ b, yMat y b a ^ 2 = ∑ a, ∑ b, yMat y a b ^ 2 := Finset.sum_comm
  have : ∑ a, ∑ b, (1 / 2 * (yMat y a b + yMat y b a)) * (1 / 2 * (yMat y a b + yMat y b a)) ≤
      ∑ a, ∑ b, (yMat y a b ^ 2 / 2 + yMat y b a ^ 2 / 2) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      nlinarith [sq_nonneg (yMat y a b - yMat y b a)]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, hsw] at this
  linarith

/-- **ALPTJ condition H1(1, 8)** for the feature vectors. -/
theorem psi1_featVec (y : Fin (d * d) → ℝ) (hy : ∑ k, y k ^ 2 = 1) :
    Psi1Le ((stdGaussianPoint d).map featVec) (fun x => ∑ k, x k * y k) 8 := by
  have h := psi1_quadForm (ySym_isSymm y) (hy ▸ frob_ySym_le y)
  have hc : Continuous fun x : Fin (d * d) → ℝ => exp (|∑ k, x k * y k| / 8) := by fun_prop
  have he : (fun g : Fin d → ℝ => exp (|∑ k, featVec g k * y k| / 8)) =
      fun g => exp (|g ⬝ᵥ (ySym y *ᵥ g) - (ySym y).trace| / 8) := by
    funext g; rw [featVec_dot, quad_ySym]
  obtain ⟨h0, hi, hint⟩ := h
  refine ⟨h0, ?_, ?_⟩
  · rw [integrable_map_measure hc.aestronglyMeasurable measurable_featVec.aemeasurable]
    show Integrable (fun g : Fin d → ℝ => exp (|∑ k, featVec g k * y k| / 8)) _
    rw [he]; exact hi
  · rw [integral_map measurable_featVec.aemeasurable hc.aestronglyMeasurable]
    show ∫ g, exp (|∑ k, featVec g k * y k| / 8) ∂stdGaussianPoint d ≤ 2
    rw [he]; exact hint

/-! ## Norms of the feature vectors -/

theorem sum_sq_featVec (g : Fin d → ℝ) :
    ∑ k, featVec g k ^ 2 = (∑ a, g a ^ 2) ^ 2 - 2 * ∑ a, g a ^ 2 + d := by
  simp_rw [featVec]
  rw [sum_over_upIdx (fun a b => (vecMulVec g g - 1) a b ^ 2)]
  simp only [Matrix.sub_apply, vecMulVec_apply, Matrix.one_apply]
  have : ∀ a b : Fin d, (g a * g b - if a = b then 1 else 0) ^ 2 =
      g a ^ 2 * g b ^ 2 - 2 * (if a = b then g a ^ 2 else 0) + (if a = b then 1 else 0) := by
    intro a b; by_cases h : a = b
    · subst h; simp; ring
    · simp [h]; ring
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [Finset.sum_ite_eq, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Outside `|‖g‖² - d| ≥ d/10` the feature norm is within `1/2` of `d²` (for `d ≥ 10`). -/
theorem featVec_norm_good (hd : 10 ≤ d) {g : Fin d → ℝ}
    (hg : |∑ a, g a ^ 2 - d| < d / 10) :
    |(∑ k, featVec g k ^ 2) / ((d * d : ℕ) : ℝ) - 1| < 1 / 2 ∧
      Real.sqrt (∑ k, featVec g k ^ 2) < 2 * Real.sqrt ((d * d : ℕ) : ℝ) := by
  have hd' : (10 : ℝ) ≤ d := by exact_mod_cast hd
  set s := ∑ a, g a ^ 2
  obtain ⟨h1, h2⟩ := abs_lt.mp hg
  rw [sum_sq_featVec]
  push_cast
  have hD : (0 : ℝ) < d * d := by positivity
  constructor
  · rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hD]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hD]; nlinarith
  · rw [Real.sqrt_lt' (by positivity)]
    rw [mul_pow, Real.sq_sqrt hD.le]
    nlinarith

theorem prob_chiSq_far (hd : 10 ≤ d) :
    stdGaussianPoint d {g | d / 10 ≤ |∑ a, g a ^ 2 - d|} ≤
      ENNReal.ofReal (2 * Real.exp (-((d : ℝ) / 1000))) := by
  have hd' : (10 : ℝ) ≤ d := by exact_mod_cast hd
  have hsub : {g : Fin d → ℝ | (d : ℝ) / 10 ≤ |∑ a, g a ^ 2 - d|} ⊆
      {g | (d : ℝ) + 2 * √(d * (d / 1000)) + 2 * (d / 1000) ≤ chiSq d g} ∪
        {g | chiSq d g ≤ (d : ℝ) - 2 * √(d * (d / 400))} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hg ⊢
    have hs1 : √((d : ℝ) * (d / 1000)) ≤ d / 30 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hs2 : √((d : ℝ) * (d / 400)) = d / 20 := by
      rw [show (d : ℝ) * (d / 400) = (d / 20) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    unfold chiSq
    rcases le_abs'.mp hg with h | h
    · right; rw [hs2]; linarith
    · left; nlinarith
  have hγ : stdGaussianPoint d = stdGaussianPi d := rfl
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hγ, ← ofReal_measureReal, ← ofReal_measureReal]
  rw [← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  have h1 := chiSq_upper_tail d (x := d / 1000) (by positivity)
  have h2 := chiSq_lower_tail (k := d) (by omega) (x := d / 400) (by positivity)
  have h3 : exp (-((d : ℝ) / 400)) ≤ exp (-((d : ℝ) / 1000)) := exp_le_exp.mpr (by linarith)
  linarith

/-! ## Deterministic: RIP of full order gives (45) -/

theorem frob_le_of_QFBound_one {Δ : Mat d} (h : QFBound Δ 1) : frobInner Δ Δ ≤ d := by
  have hH := isHermitian_of_isSymm' h.1
  rw [frobInner_self_eq_sum_eigenvalues_sq hH]
  calc ∑ j, hH.eigenvalues j ^ 2 ≤ ∑ _j : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => by
          have := abs_eigenvalues_le_of_QFBound h hH j
          nlinarith [abs_nonneg (hH.eigenvalues j), sq_abs (hH.eigenvalues j)]
    _ = d := by simp

theorem frobInner_le_sqrt_mul (A B : Mat d) :
    frobInner A B ≤ Real.sqrt (frobInner A A) * Real.sqrt (frobInner B B) := by
  simp only [frobInner_eq_sum]
  rw [← Fintype.sum_prod_type' (f := fun a b => A a b * B a b),
    ← Fintype.sum_prod_type' (f := fun a b => A a b * A a b),
    ← Fintype.sum_prod_type' (f := fun a b => B a b * B a b)]
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p : Fin d × Fin d => A p.1 p.2)
    (fun p => B p.1 p.2)
  simpa [sq] using this

theorem sum_sq_comb (hd : 0 < d) {m : ℕ} (v : Fin m → Fin d → ℝ) (z : Fin m → ℝ) :
    ∑ k, (∑ i, z i * featVec (v i) k) ^ 2 = d * frobInner (adjMap v z) (adjMap v z) := by
  set M : Mat d := ∑ i, z i • (vecMulVec (v i) (v i) - 1)
  have hM : ∀ k, ∑ i, z i * featVec (v i) k = M ((upIdx d) k).1 ((upIdx d) k).2 := by
    intro k; simp [M, featVec, Matrix.sum_apply]
  simp_rw [hM]
  rw [sum_over_upIdx (fun a b => M a b ^ 2)]
  have hadj : adjMap v z = (Real.sqrt d)⁻¹ • M := by
    simp only [adjMap, features, feature, M, Finset.smul_sum, smul_smul, mul_comm]
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs0 : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd)).ne'
  rw [hadj, frobInner_smul_smul, frobInner_eq_sum, inv_pow, hs]
  field_simp

/-- **(45) from full-order RIP.** -/
theorem upperGood_of_rip (hd : 0 < d) {m : ℕ} (v : Fin m → Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : RIPLe (fun i => featVec (v i)) m δ) : UpperGood (Real.sqrt (1 + δ)) v := by
  intro z Δ hΔ
  have hcard : (Finset.univ.filter fun i => z i ≠ 0).card ≤ m :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hz := h z hcard
  have hD : (0 : ℝ) < ((d * d : ℕ) : ℝ) := by positivity
  have hF : frobInner (adjMap v z) (adjMap v z) ≤ (1 + δ) * d * sqSum z := by
    rw [sum_sq_comb hd] at hz
    have := (abs_le.mp hz).2
    rw [sub_le_iff_le_add, div_le_iff₀ hD] at this
    push_cast at this
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    unfold sqSum
    nlinarith
  have hΔF := frob_le_of_QFBound_one hΔ
  calc frobInner (adjMap v z) Δ
      ≤ Real.sqrt (frobInner (adjMap v z) (adjMap v z)) * Real.sqrt (frobInner Δ Δ) :=
        frobInner_le_sqrt_mul _ _
    _ ≤ Real.sqrt ((1 + δ) * d * sqSum z) * Real.sqrt d :=
        mul_le_mul (Real.sqrt_le_sqrt hF) (Real.sqrt_le_sqrt hΔF) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (1 + δ) * d * l2 z := by
        rw [l2, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        have : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg _)
        linear_combination (Real.sqrt (1 + δ) * Real.sqrt (sqSum z)) * this

/-! ## The ALPTJ rate at full order -/

theorem rate_full_le {n N : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n) :
    Real.sqrt ((N : ℝ) / n) * alptjLog n N N ≤ 1 ∧ 1 ≤ alptjLog n N N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hN hNn)
  set x := Real.sqrt ((N : ℝ) / n)
  have hx0 : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hx1 : x ≤ 1 := by
    rw [Real.sqrt_le_one]; rw [div_le_one hn']; exact_mod_cast hNn
  have hL : alptjLog n N N = 1 - Real.log x := by
    unfold alptjLog
    rw [show Real.exp 1 * N / (N * x) = Real.exp 1 / x by field_simp,
      Real.log_div (exp_pos 1).ne' hx0.ne', Real.log_exp]
  rw [hL]
  have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  refine ⟨?_, by linarith⟩
  -- `x (1 - log x) ≤ 1` ⟸ `log (1/x) ≤ 1/x - 1`
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
  rw [Real.log_inv] at h1
  have : x * (1 / x) = 1 := by field_simp
  have h2 : x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 hx0.le
  rw [mul_sub, mul_inv_cancel₀ hx0.ne', mul_one] at h2
  nlinarith

/-! ## Probabilistic assembly -/

theorem stdGaussianSample_map_feat (d N : ℕ) :
    (stdGaussianSample d N).map (fun v i => featVec (v i)) =
      Measure.pi (fun _ : Fin N => (stdGaussianPoint d).map featVec) := by
  unfold stdGaussianSample
  exact Measure.pi_map_pi (fun _ => measurable_featVec.aemeasurable)

theorem pi_exists_le {n N : ℕ} (ν : Fin N → Measure (Fin n → ℝ)) [∀ i, IsProbabilityMeasure (ν i)]
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) {b : ℝ≥0∞} (hb : ∀ i, ν i S ≤ b) :
    Measure.pi ν {X | ∃ i, X i ∈ S} ≤ N * b := by
  have : {X : Fin N → Fin n → ℝ | ∃ i, X i ∈ S} = ⋃ i, (fun X => X i) ⁻¹' S := by ext; simp
  rw [this]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc ∑ i, Measure.pi ν ((fun X => X i) ⁻¹' S) = ∑ i, ν i S := by
        congr 1; funext i
        exact (measurePreserving_eval ν i).measure_preimage hS.nullMeasurableSet
    _ ≤ ∑ _i : Fin N, b := Finset.sum_le_sum fun i _ => hb i
    _ = N * b := by simp

theorem RIPLe.mono {n N : ℕ} {X : Fin N → Fin n → ℝ} {m : ℕ} {δ δ' : ℝ} (h : RIPLe X m δ)
    (hδ : δ ≤ δ') : RIPLe X m δ' := fun z hz =>
  (h z hz).trans (mul_le_mul_of_nonneg_right hδ (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem featVec_bad_le (hd : 10 ≤ d) {S : Set (Fin (d * d) → ℝ)} (hS : MeasurableSet S)
    (hsub : ∀ g : Fin d → ℝ, |∑ a, g a ^ 2 - d| < d / 10 → featVec g ∉ S) :
    (stdGaussianPoint d).map featVec S ≤ ENNReal.ofReal (2 * Real.exp (-((d : ℝ) / 1000))) := by
  rw [Measure.map_apply measurable_featVec hS]
  refine le_trans (measure_mono fun g hg => ?_) (prob_chiSq_far hd)
  by_contra h
  simp only [Set.mem_ofPred_eq, not_le] at h
  exact hsub g h hg

/-- **KS Proposition 3.1 (45) from ALPTJ Theorem 3.3.** -/
theorem ksUpperHyp_of_alptj (hA : ALPTJ33) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hmd : ∀ᶠ d in atTop, m d ≤ d * d) : KSUpperHyp m := by
  obtain ⟨C, c, hC, hc, hALP⟩ := hA
  set δ0 : ℝ := C * (8 * 2 + 2) ^ 2 * 1 + 1 / 2
  have hδ0 : 0 ≤ δ0 := by positivity
  refine ⟨Real.sqrt (1 + δ0), Real.sqrt_pos.mpr (by linarith), ?_⟩
  set g : ℕ → ℝ := fun d => C * Real.exp (-(c * 2 * Real.sqrt (m d))) +
    4 * ((d : ℝ) * d) * Real.exp (-((d : ℝ) / 1000))
  have key : ∀ᶠ d in atTop, stdGaussianSample d (m d)
      {v | ¬ UpperGood (Real.sqrt (1 + δ0)) v} ≤ ENNReal.ofReal (g d) := by
    filter_upwards [hmd, hm.eventually_ge_atTop 1, eventually_ge_atTop 10] with d hmd' hm1 hd10
    set N := m d
    set n := d * d
    have hd0 : 0 < d := by omega
    have : ∀ i : Fin N, IsProbabilityMeasure ((stdGaussianPoint d).map (featVec (d := d))) :=
      fun _ => (Measure.isProbabilityMeasure_map_iff measurable_featVec.aemeasurable).mpr inferInstance
    have h := hALP n N N (fun _ => (stdGaussianPoint d).map featVec) 8 (1 / 2) 2 2 hm1 le_rfl
      hmd' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun i y hy => psi1_featVec y hy)
    obtain ⟨hr1, hr2⟩ := rate_full_le hm1 hmd'
    set δ := C * (8 * 2 + 2) ^ 2 * (Real.sqrt ((N : ℝ) / n) * alptjLog n N N) + 1 / 2
    have hδ : δ ≤ δ0 := by
      simp only [δ, δ0]
      have := mul_le_mul_of_nonneg_left hr1 (by positivity : (0 : ℝ) ≤ C * (8 * 2 + 2) ^ 2)
      linarith
    set F : (Fin N → Fin d → ℝ) → (Fin N → Fin n → ℝ) := fun v i => featVec (v i)
    have hF : Measurable F := measurable_pi_iff.mpr fun i =>
      measurable_featVec.comp (measurable_pi_apply i)
    have hsub : {v : Fin N → Fin d → ℝ | ¬ UpperGood (Real.sqrt (1 + δ0)) v} ⊆
        F ⁻¹' {X | ¬ RIPLe X N δ} := by
      intro v hv hrip
      exact hv (upperGood_of_rip hd0 v hδ0 ((show RIPLe (F v) N δ from hrip).mono hδ))
    -- the two norm events
    have hd10' : (10 : ℝ) ≤ d := by exact_mod_cast hd10
    have hS1 : MeasurableSet {x : Fin n → ℝ | 2 * Real.sqrt n ≤ Real.sqrt (∑ k, x k ^ 2)} :=
      measurableSet_le measurable_const (by fun_prop)
    have hS2 : MeasurableSet {x : Fin n → ℝ | (1 / 2 : ℝ) ≤ |(∑ k, x k ^ 2) / n - 1|} :=
      measurableSet_le measurable_const (by fun_prop)
    have hN1 := pi_exists_le (fun _ : Fin N => (stdGaussianPoint d).map featVec) hS1
      (b := ENNReal.ofReal (2 * Real.exp (-((d : ℝ) / 1000)))) fun _ =>
        featVec_bad_le hd10 hS1 fun g hg hx => by
          have := (featVec_norm_good hd10 hg).2
          change 2 * Real.sqrt n ≤ Real.sqrt (∑ k, featVec g k ^ 2) at hx
          linarith
    have hN2 := pi_exists_le (fun _ : Fin N => (stdGaussianPoint d).map featVec) hS2
      (b := ENNReal.ofReal (2 * Real.exp (-((d : ℝ) / 1000)))) fun _ =>
        featVec_bad_le hd10 hS2 fun g hg hx => by
          have := (featVec_norm_good hd10 hg).1
          change (1 / 2 : ℝ) ≤ |(∑ k, featVec g k ^ 2) / n - 1| at hx
          linarith
    have hexp : C * Real.exp (-(c * 2 * Real.sqrt N * alptjLog n N N)) ≤
        C * Real.exp (-(c * 2 * Real.sqrt N)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.exp_le_exp.mpr
      have : c * 2 * Real.sqrt N * 1 ≤ c * 2 * Real.sqrt N * alptjLog n N N :=
        mul_le_mul_of_nonneg_left hr2 (by positivity)
      linarith
    have hNd : (N : ℝ) ≤ d * d := by exact_mod_cast hmd'
    calc stdGaussianSample d N {v | ¬ UpperGood (Real.sqrt (1 + δ0)) v}
        ≤ stdGaussianSample d N (F ⁻¹' {X | ¬ RIPLe X N δ}) := measure_mono hsub
      _ ≤ ((stdGaussianSample d N).map F) {X | ¬ RIPLe X N δ} :=
          Measure.le_map_apply hF.aemeasurable _
      _ = Measure.pi (fun _ : Fin N => (stdGaussianPoint d).map featVec) {X | ¬ RIPLe X N δ} := by
          rw [stdGaussianSample_map_feat]
      _ ≤ _ := h
      _ ≤ ENNReal.ofReal (C * Real.exp (-(c * 2 * Real.sqrt N))) +
            N * ENNReal.ofReal (2 * Real.exp (-((d : ℝ) / 1000))) +
            N * ENNReal.ofReal (2 * Real.exp (-((d : ℝ) / 1000))) :=
          add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hexp)
            (le_trans (measure_mono fun X hX => hX) hN1)) (le_trans (measure_mono fun X hX => hX) hN2)
      _ ≤ ENNReal.ofReal (g d) := by
          have e1 : (N : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-((d : ℝ) / 1000))) =
              ENNReal.ofReal (N * (2 * Real.exp (-((d : ℝ) / 1000)))) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          rw [e1, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          simp only [g]
          have : (N : ℝ) * (2 * Real.exp (-((d : ℝ) / 1000))) ≤
              (d * d) * (2 * Real.exp (-((d : ℝ) / 1000))) :=
            mul_le_mul_of_nonneg_right hNd (by positivity)
          linarith
  -- `g → 0`
  have hg : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun d => C * Real.exp (-(c * 2 * Real.sqrt (m d)))) atTop (𝓝 0) := by
      have hs : Tendsto (fun d => Real.sqrt (m d)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hs.const_mul_atTop (by positivity : (0 : ℝ) < c * 2))).const_mul C
      simpa [Function.comp_def] using this
    have h2 : Tendsto (fun d : ℕ => 4 * ((d : ℝ) * d) * Real.exp (-((d : ℝ) / 1000))) atTop
        (𝓝 0) := by
      have hx : Tendsto (fun d : ℕ => (d : ℝ) / 1000) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
      have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hx).const_mul (4 * 1000 ^ 2)
      rw [mul_zero] at this
      refine this.congr' (Eventually.of_forall fun d => ?_)
      simp only [Function.comp_apply]; ring
    simpa using h1.add h2
  have hg' : Tendsto (fun d => ENNReal.ofReal (g d)) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_ofReal hg)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg'
    (Eventually.of_forall fun _ => bot_le) key

end EllipsoidFitting.TighterWindow
