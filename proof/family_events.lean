import proof.framed_family
import proof.geometric.word_combination

/-!
# Failure probabilities of shape combinations and of family sequences

Markov's inequality through an even trace moment turns the geometric word bound into a Frobenius
failure bound for combinations of shape matrices. A combination of admissible shape matrices with
uniform degree, index, exceptional-count and root bounds, sizes `O(log d)` and traversal-free
mass `O((log d)^p d^(-a))` violates a Frobenius or quadratic-form bound at radius `d^(-c)` with
probability at most `d^(-b)` (for `b` below the trace-moment gap), eventually in `d` and uniformly
in the family. Hence, for a family sequence `Y = Σ_i c_i framedWrap(τ_i)`, non-rooted or rooted,
`(1 − Π) Y₀` and `𝓡 Y₀` are polylogarithmic multiples of `d^e` on the off-diagonal window for every fixed `e > -1/2`,
except with probability `O(K d^(-5) + d^(-4))`.
-/

open Matrix MeasureTheory Filter
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

namespace GeometricWord

open OriginalEstimatesProof PatternExpansion JacobiKernel CompressedLiftGram

/-! ### Frobenius Markov -/

/-- For symmetric `X`, `‖X‖_F^{2q} ≤ d^{q−1} Tr X^{2q}` (eigenvalues and the power mean). -/
theorem frobInner_pow_le_trace_pow {d : ℕ} {X : Mat d} (hX : X.IsSymm) (q : ℕ) (hq : 0 < q) :
    frobInner X X ^ q ≤ (d : ℝ) ^ (q - 1) * (X ^ (2 * q)).trace := by
  have hH : X.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hX
  have hF : frobInner X X = (X ^ 2).trace := by
    rw [frobInner, hX.eq, sq]
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  rw [hF, trace_pow_eq_sum_eigenvalues hH, trace_pow_eq_sum_eigenvalues hH, Nat.add_sub_cancel]
  -- the power mean inequality for the squared eigenvalues
  have h := pow_sum_le_card_mul_sum_pow (s := Finset.univ)
    (f := fun i => hH.eigenvalues i ^ 2) (fun i _ => sq_nonneg _) n
  rw [Finset.card_univ, Fintype.card_fin] at h
  calc (∑ i, hH.eigenvalues i ^ 2) ^ (n + 1)
      ≤ (d : ℝ) ^ n * ∑ i, (hH.eigenvalues i ^ 2) ^ (n + 1) := h
    _ = (d : ℝ) ^ n * ∑ i, hH.eigenvalues i ^ (2 * (n + 1)) := by
        simp_rw [← pow_mul]

/-- Markov's inequality for the Frobenius norm through an even trace moment. -/
theorem measure_not_frob_le_trace_moment {d m : ℕ} (X : (Fin m → Fin d → ℝ) → Mat d)
    (hX : ∀ v, (X v).IsSymm) (hpoly : ∀ a b, IsPolyFn (fun v => X v a b)) (q : ℕ) (hq : 0 < q)
    {ρ : ℝ} (hρ : 0 < ρ) :
    gaussianSample d m {v | ¬frobInner (X v) (X v) ≤ ρ ^ 2} ≤
      ENNReal.ofReal ((d : ℝ) ^ (q - 1) *
        (∫ v, ((X v) ^ (2 * q)).trace ∂gaussianSample d m) / ρ ^ (2 * q)) := by
  rw [← integral_const_mul]
  -- the bad event lies in `{ρ^(2q) ≤ d^(q-1) Tr X^(2q)}`
  refine measure_le_ofReal_integral_div
    (fun v => mul_nonneg (pow_nonneg (Nat.cast_nonneg d) _) (trace_pow_two_mul_nonneg (hX v) q))
    ((IsPolyFn.trace_pow hpoly (2 * q)).smul ((d : ℝ) ^ (q - 1))).integrable (pow_pos hρ _)
    fun v hv => ?_
  have h1 : ρ ^ (2 * q) < frobInner (X v) (X v) ^ q := by
    rw [pow_mul]
    exact pow_lt_pow_left₀ (not_le.mp hv) (by positivity) (by omega)
  exact (h1.trans_le (frobInner_pow_le_trace_pow (hX v) q hq)).le

/-- The entries of a combination of shape matrices are polynomial statistics. -/
theorem combination_entry_isPolyFn {J : Type*} [Fintype J] {d m : ℕ}
    (σ : J → BipartiteShape) (c : J → ℝ) (a b : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => (∑ j, c j • (σ j).matrix v) a b) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact IsPolyFn.sum _ fun j _ => ((σ j).matrix_isPolyFn a b).smul (c j)

/-- **Frobenius GW for combinations.** A symmetric combination `X = Σ_j c_j M(σ_j)` satisfying the
GW hypotheses has `‖X‖_F > ρ` with probability at most `d^{q−1} · 4 Q^{2q} d 𝔪^{2q} / ρ^{2q}`,
where `Q` is the rooted word loss and `𝔪 = Σ_j |c_j| d^{e(σ_j)} geometricWeight(σ_j, T_j)` is the
geometric mass (`2e = twiceExponent`). -/
theorem measure_not_frob_le_combination {J : Type*} [Fintype J] {d m : ℕ}
    (σ : J → BipartiteShape) (T : ∀ j, Traversal (σ j)) (c : J → ℝ) (q : ℕ) (hq : 1 ≤ q)
    (hsymm : ∀ v : Fin m → Fin d → ℝ, (∑ j, c j • (σ j).matrix v).IsSymm)
    (hadm : ∀ j, c j ≠ 0 → Admissible (σ j)) {Δ I nmax r : ℕ}
    (hdeg : ∀ j x, activeDegree (σ j) x ≤ Δ) (hidx : ∀ j s t, (σ j).index s t ≤ I)
    (hsize : ∀ j, (σ j).squares + (σ j).circles ≤ nmax) (hroots : ∀ j, (T j).roots.card ≤ r)
    {γ : ℝ} (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 1)
    (hd : 0 < d) (hQ : wordLoss (2 * q) (2 * q * nmax) Δ I ≤ Real.sqrt d / 2) {ρ : ℝ}
    (hρ : 0 < ρ) :
    gaussianSample d m
        {v | ¬frobInner (∑ j, c j • (σ j).matrix v) (∑ j, c j • (σ j).matrix v) ≤ ρ ^ 2} ≤
      ENNReal.ofReal ((d : ℝ) ^ (q - 1) *
        (4 * rootedWordLoss (2 * q) (2 * q * nmax) Δ I r ^ (2 * q) * (d : ℝ) *
          (∑ j, |c j| * ((d : ℝ) ^ ((twiceExponent (σ j) : ℝ) / 2) *
            geometricWeight γ Δ (σ j) (T j))) ^ (2 * q)) / ρ ^ (2 * q)) := by
  refine (measure_not_frob_le_trace_moment (fun v => ∑ j, c j • (σ j).matrix v) hsymm
    (combination_entry_isPolyFn σ c) q (by omega) hρ).trans (ENNReal.ofReal_le_ofReal ?_)
  have hGW := integral_trace_combination_pow_le σ T c q hq hadm hdeg hidx hsize hroots hcal hγ
    hγ1 hd hQ
  have hc : 0 < ρ ^ (2 * q) := pow_pos hρ _
  have hD : (0 : ℝ) ≤ (d : ℝ) ^ (q - 1) := pow_nonneg (Nat.cast_nonneg d) _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hGW hD) hc.le

/-! ### Failure probabilities of combinations -/

/-- With at most `E` exceptional vertices, the geometric weight of `σ` is at most
`γ^{s/2} √(∏ index!) (Δ!)^E`, where `s` is the number of squares of `σ`. -/
theorem geometricWeight_le_of_exceptionalCount_le {γ : ℝ} (hγ : 0 ≤ γ) (Δ : ℕ) (σ : BipartiteShape)
    (T : Traversal σ) {E : ℕ} (hE : T.exceptionalCount ≤ E) :
    geometricWeight γ Δ σ T ≤ γ ^ ((σ.squares : ℝ) / 2) * Real.sqrt (hermiteFactorialWeight σ) *
      ((Nat.factorial Δ : ℕ) : ℝ) ^ E := by
  unfold geometricWeight
  have h1 : (1 : ℝ) ≤ ((Nat.factorial Δ : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos Δ
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hE)
    (mul_nonneg (Real.rpow_nonneg hγ _) (Real.sqrt_nonneg _))

/-- The geometric mass is nonnegative. -/
theorem sum_geometricWeight_nonneg {J : Type*} [Fintype J] {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (σ : J → BipartiteShape) (T : ∀ j, Traversal (σ j)) (c : J → ℝ) (Δ : ℕ) :
    0 ≤ ∑ j, |c j| * ((d : ℝ) ^ ((twiceExponent (σ j) : ℝ) / 2) *
      geometricWeight γ Δ (σ j) (T j)) :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (geometricWeight_nonneg hγ _ _ _))

/-- The Markov bound `x^k · 4 Q^(2q) x M^(2q) / (x^(-c))^(2q)` is at most `x^(-b)` if
`0 ≤ M ≤ P x^(-a)` and `4 Q^(2q) P^(2q) ≤ x^g` for the gap `g = 2q(a − c) − k − 1 − b`. -/
theorem markov_bound_le_rpow {x Q M P a c b g : ℝ} {q k : ℕ} (hx : 1 ≤ x) (hM0 : 0 ≤ M)
    (hM : M ≤ P * x ^ (-a)) (hQP : 4 * Q ^ (2 * q) * P ^ (2 * q) ≤ x ^ g)
    (hg : g = 2 * (q : ℝ) * (a - c) - k - 1 - b) :
    x ^ k * (4 * Q ^ (2 * q) * x * M ^ (2 * q)) / (x ^ (-c)) ^ (2 * q) ≤ x ^ (-b) := by
  subst hg
  have hx0 : 0 < x := by linarith
  have hQ0 : 0 ≤ Q ^ (2 * q) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg Q) q
  have hMP : M ^ (2 * q) ≤ P ^ (2 * q) * (x ^ (-a)) ^ (2 * q) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hM0 hM _
  have hxa : (x ^ (-a)) ^ (2 * q) = x ^ (-a * ((2 * q : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
  have hxc : (x ^ (-c)) ^ (2 * q) = x ^ (-c * ((2 * q : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
  have hxk : x ^ k * x = x ^ ((k : ℝ) + 1) := by
    rw [Real.rpow_add hx0, Real.rpow_natCast, Real.rpow_one]
  have hpos : 0 < (x ^ (-c)) ^ (2 * q) := pow_pos (Real.rpow_pos_of_pos hx0 _) _
  have hxa0 : 0 ≤ (x ^ (-a)) ^ (2 * q) := pow_nonneg (Real.rpow_nonneg hx0.le _) _
  have hxk0 : 0 ≤ x ^ k * x := mul_nonneg (pow_nonneg hx0.le _) hx0.le
  rw [div_le_iff₀ hpos]
  calc x ^ k * (4 * Q ^ (2 * q) * x * M ^ (2 * q))
      = (x ^ k * x) * (4 * Q ^ (2 * q) * M ^ (2 * q)) := by ring
    _ ≤ (x ^ k * x) * (x ^ (2 * (q : ℝ) * (a - c) - k - 1 - b) * (x ^ (-a)) ^ (2 * q)) := by
        refine mul_le_mul_of_nonneg_left ?_ hxk0
        calc 4 * Q ^ (2 * q) * M ^ (2 * q)
            ≤ 4 * Q ^ (2 * q) * (P ^ (2 * q) * (x ^ (-a)) ^ (2 * q)) :=
              mul_le_mul_of_nonneg_left hMP (mul_nonneg (by norm_num) hQ0)
          _ = (4 * Q ^ (2 * q) * P ^ (2 * q)) * (x ^ (-a)) ^ (2 * q) := by ring
          _ ≤ x ^ (2 * (q : ℝ) * (a - c) - k - 1 - b) * (x ^ (-a)) ^ (2 * q) :=
              mul_le_mul_of_nonneg_right hQP hxa0
    _ = x ^ (-b) * (x ^ (-c)) ^ (2 * q) := by
        rw [hxk, hxa, hxc, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
        congr 1
        push_cast
        ring

/-- The polylogarithmic losses at size bound `nmax = max 1 ⌊A log d + B⌋₊`: eventually the word
loss is below `√d / 2` and `4 Q^(2q) ((Δ!)^E |C| (log d + 1)^p)^(2q) ≤ d^g` for the rooted loss
`Q`, for any fixed `g > 0`. -/
private theorem eventually_wordLoss_le_and_rootedWordLoss_le (Δ I E r q p : ℕ) (hq : 1 ≤ q)
    (A B C : ℝ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ d : ℕ in atTop, 1 ≤ d ∧
      wordLoss (2 * q) (2 * q * max 1 ⌊A * Real.log d + B⌋₊) Δ I ≤ Real.sqrt d / 2 ∧
      4 * rootedWordLoss (2 * q) (2 * q * max 1 ⌊A * Real.log d + B⌋₊) Δ I r ^ (2 * q) *
        (((Nat.factorial Δ : ℕ) : ℝ) ^ E * |C| * (Real.log d + 1) ^ p) ^ (2 * q) ≤
          (d : ℝ) ^ g := by
  obtain ⟨C1, hC10, hC1⟩ := rootedWordLoss_le_poly (2 * q) Δ I r
  obtain ⟨C0, hC00, hC0'⟩ := rootedWordLoss_le_poly (2 * q) Δ I 0
  have hC0 : ∀ n : ℕ, 1 ≤ n → wordLoss (2 * q) n Δ I ≤ C0 * (n : ℝ) ^ (4 * Δ + 2) :=
    fun n hn => by simpa [rootedWordLoss] using hC0' n hn
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 4 * Δ + 2 + 2 * r := ⟨_, rfl⟩
  rw [← hD] at hC1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * q * D + 2 * q * p := ⟨_, rfl⟩
  have hDN : 4 * Δ + 2 + 1 ≤ N + 1 := by
    have h : D ≤ 2 * q * D := Nat.le_mul_of_pos_left D (by omega)
    omega
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min g (1 / 2) / ((N : ℝ) + 1) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact div_pos (lt_min hg (by norm_num)) (by positivity)
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = 1 + |A| / ε + |B| := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 = 1 / ε + 1 := ⟨_, rfl⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
    eventually_const_le_rpow (2 * C0 * (2 * (q : ℝ) * K1) ^ (4 * Δ + 2)) hε0,
    eventually_const_le_rpow (4 * C1 ^ (2 * q) * (2 * (q : ℝ) * K1) ^ (2 * q * D) *
      (((Nat.factorial Δ : ℕ) : ℝ) ^ E * |C|) ^ (2 * q) * K2 ^ (2 * q * p)) hε0]
    with d hd1 hd2 hd3
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hx0 : (0 : ℝ) < d := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (d : ℝ) ^ ε := ⟨_, rfl⟩
  rw [← hy] at hd2 hd3
  have hy1 : 1 ≤ y := by
    rw [hy]
    exact Real.one_le_rpow hx1 hε0.le
  have hy0 : 0 ≤ y := by linarith
  have hyN : y ^ (N + 1) = (d : ℝ) ^ (min g (1 / 2)) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, hε]
    congr 1
    push_cast
    exact div_mul_cancel₀ _ (by positivity)
  have hyg : y ^ (N + 1) ≤ (d : ℝ) ^ g := by
    rw [hyN]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (min_le_left _ _)
  have hys : y ^ (N + 1) ≤ Real.sqrt d := by
    rw [hyN, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (min_le_right _ _)
  -- the logarithm is below `y / ε`
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg hx1
  have hlog : Real.log d ≤ y / ε := by
    rw [hy]
    exact Real.log_le_rpow_div hx0.le hε0
  have hlog1 : Real.log d + 1 ≤ K2 * y := by
    rw [hK2]
    calc Real.log d + 1 ≤ y / ε + y := by linarith
      _ = (1 / ε + 1) * y := by ring
  -- the size bound is below `K1 y`
  have hnmax : ((max 1 ⌊A * Real.log d + B⌋₊ : ℕ) : ℝ) ≤ K1 * y := by
    have hfl : ((⌊A * Real.log d + B⌋₊ : ℕ) : ℝ) ≤ |A| * Real.log d + |B| := by
      rcases le_or_gt 0 (A * Real.log d + B) with h | h
      · refine (Nat.floor_le h).trans ?_
        have h1 : A * Real.log d ≤ |A| * Real.log d :=
          mul_le_mul_of_nonneg_right (le_abs_self A) hlog0
        have h2 := le_abs_self B
        linarith
      · rw [Nat.floor_of_nonpos h.le, Nat.cast_zero]
        exact add_nonneg (mul_nonneg (abs_nonneg A) hlog0) (abs_nonneg B)
    have h1 : ((max 1 ⌊A * Real.log d + B⌋₊ : ℕ) : ℝ) ≤ 1 + |A| * Real.log d + |B| := by
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) (by linarith)
    have h2 : |A| * Real.log d ≤ |A| / ε * y := by
      calc |A| * Real.log d ≤ |A| * (y / ε) := mul_le_mul_of_nonneg_left hlog (abs_nonneg A)
        _ = |A| / ε * y := by ring
    have h3 : |B| ≤ |B| * y := le_mul_of_one_le_right (abs_nonneg B) hy1
    rw [hK1]
    calc ((max 1 ⌊A * Real.log d + B⌋₊ : ℕ) : ℝ) ≤ 1 + |A| * Real.log d + |B| := h1
      _ ≤ y + |A| / ε * y + |B| * y := by linarith
      _ = (1 + |A| / ε + |B|) * y := by ring
  set n := 2 * q * max 1 ⌊A * Real.log d + B⌋₊ with hn
  have hn1 : 1 ≤ n := by
    calc 1 = 1 * 1 := rfl
      _ ≤ 2 * q * max 1 ⌊A * Real.log d + B⌋₊ := Nat.mul_le_mul (by omega) (le_max_left _ _)
  have hnK : (n : ℝ) ≤ 2 * (q : ℝ) * K1 * y := by
    have h1 : (n : ℝ) = 2 * (q : ℝ) * ((max 1 ⌊A * Real.log d + B⌋₊ : ℕ) : ℝ) := by
      rw [hn, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [h1, mul_assoc (2 * (q : ℝ)) K1 y]
    exact mul_le_mul_of_nonneg_left hnmax (by positivity)
  refine ⟨hd1, ?_, ?_⟩
  · -- the word loss
    have h1 : wordLoss (2 * q) n Δ I ≤ C0 * (2 * (q : ℝ) * K1 * y) ^ (4 * Δ + 2) :=
      (hC0 n hn1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hnK _) hC00)
    have h2 : 2 * (C0 * (2 * (q : ℝ) * K1 * y) ^ (4 * Δ + 2)) ≤ y ^ (N + 1) := by
      calc 2 * (C0 * (2 * (q : ℝ) * K1 * y) ^ (4 * Δ + 2))
          = (2 * C0 * (2 * (q : ℝ) * K1) ^ (4 * Δ + 2)) * y ^ (4 * Δ + 2) := by ring
        _ ≤ y * y ^ (4 * Δ + 2) := mul_le_mul_of_nonneg_right hd2 (pow_nonneg hy0 _)
        _ = y ^ (4 * Δ + 2 + 1) := by ring
        _ ≤ y ^ (N + 1) := pow_le_pow_right₀ hy1 hDN
    linarith
  · -- the rooted loss and the polylogarithmic mass factor
    have hR0 := rootedWordLoss_nonneg (2 * q) n Δ I r
    have hR : rootedWordLoss (2 * q) n Δ I r ≤ C1 * (2 * (q : ℝ) * K1 * y) ^ D :=
      (hC1 n hn1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hnK _) hC10)
    have hP0 : 0 ≤ ((Nat.factorial Δ : ℕ) : ℝ) ^ E * |C| :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (abs_nonneg C)
    have hL0 : 0 ≤ ((Nat.factorial Δ : ℕ) : ℝ) ^ E * |C| * (Real.log d + 1) ^ p :=
      mul_nonneg hP0 (pow_nonneg (by linarith) _)
    have hL : ((Nat.factorial Δ : ℕ) : ℝ) ^ E * |C| * (Real.log d + 1) ^ p ≤
        ((Nat.factorial Δ : ℕ) : ℝ) ^ E * |C| * (K2 * y) ^ p :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlog1 p) hP0
    calc 4 * rootedWordLoss (2 * q) n Δ I r ^ (2 * q) *
          (((Nat.factorial Δ : ℕ) : ℝ) ^ E * |C| * (Real.log d + 1) ^ p) ^ (2 * q)
        ≤ 4 * (C1 * (2 * (q : ℝ) * K1 * y) ^ D) ^ (2 * q) *
          (((Nat.factorial Δ : ℕ) : ℝ) ^ E * |C| * (K2 * y) ^ p) ^ (2 * q) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 hR _) (by norm_num))
            (pow_le_pow_left₀ hL0 hL _) (pow_nonneg hL0 _)
            (mul_nonneg (by norm_num) (pow_nonneg (hR0.trans hR) _))
      _ = (4 * C1 ^ (2 * q) * (2 * (q : ℝ) * K1) ^ (2 * q * D) *
            (((Nat.factorial Δ : ℕ) : ℝ) ^ E * |C|) ^ (2 * q) * K2 ^ (2 * q * p)) * y ^ N := by
          rw [hN]
          ring
      _ ≤ y * y ^ N := mul_le_mul_of_nonneg_right hd3 (pow_nonneg hy0 _)
      _ = y ^ (N + 1) := by ring
      _ ≤ (d : ℝ) ^ g := hyg

/-- The traversal-free mass bound gives the geometric mass bound with `E` factorial factors. -/
private theorem sum_geometricWeight_le_of_mass_le {J : Type} [Fintype J] {d : ℕ} {γ : ℝ}
    (hx1 : (1 : ℝ) ≤ d) (hγ0 : 0 ≤ γ) (σ : J → BipartiteShape) (T : ∀ j, Traversal (σ j))
    (w : J → ℝ) {Δ E p : ℕ} {C a : ℝ} (hexc : ∀ j, (T j).exceptionalCount ≤ E)
    (hmass : ∑ j, |w j| * shapeWeight d γ (σ j) ≤ C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-a)) :
    ∑ j, |w j| * ((d : ℝ) ^ ((twiceExponent (σ j) : ℝ) / 2) * geometricWeight γ Δ (σ j) (T j)) ≤
      ((Nat.factorial Δ : ℕ) : ℝ) ^ E * |C| * (Real.log d + 1) ^ p * (d : ℝ) ^ (-a) := by
  have hx0 : (0 : ℝ) < d := by linarith
  have hF0 : (0 : ℝ) ≤ ((Nat.factorial Δ : ℕ) : ℝ) ^ E := pow_nonneg (Nat.cast_nonneg _) _
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg hx1
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (geometricWeight_le_of_exceptionalCount_le hγ0 Δ (σ j) (T j) (hexc j))
    (Real.rpow_nonneg hx0.le _)) (abs_nonneg _)).trans ?_
  have hrw : ∑ j, |w j| * ((d : ℝ) ^ ((twiceExponent (σ j) : ℝ) / 2) *
      (γ ^ (((σ j).squares : ℝ) / 2) * Real.sqrt (hermiteFactorialWeight (σ j)) *
        ((Nat.factorial Δ : ℕ) : ℝ) ^ E)) =
      ((Nat.factorial Δ : ℕ) : ℝ) ^ E * ∑ j, |w j| * shapeWeight d γ (σ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold shapeWeight
    ring
  rw [hrw]
  have hL0 : 0 ≤ (Real.log d + 1) ^ p * (d : ℝ) ^ (-a) :=
    mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hx0.le _)
  have hC : C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-a) ≤
      |C| * (Real.log d + 1) ^ p * (d : ℝ) ^ (-a) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) hL0
  calc ((Nat.factorial Δ : ℕ) : ℝ) ^ E * ∑ j, |w j| * shapeWeight d γ (σ j)
      ≤ ((Nat.factorial Δ : ℕ) : ℝ) ^ E * (|C| * (Real.log d + 1) ^ p * (d : ℝ) ^ (-a)) :=
        mul_le_mul_of_nonneg_left (hmass.trans hC) hF0
    _ = _ := by ring

/-- A fixed high trace order absorbs any strict gap from the half-power radius,
for both Frobenius and quadratic-form Markov bounds. -/
theorem exists_family_trace_order {e : ℝ} (he : -(1/2) < e) :
    ∃ q : ℕ, 1 ≤ q ∧ 5 < (q : ℝ)*(2*(1-(-e))-1) ∧
      4 < 2*(q : ℝ)*(1/2-(-e))-1 := by
  have hp : 0 < 1+2*e := by linarith
  obtain ⟨q,hq⟩ := exists_nat_gt (5/(1+2*e))
  have hpos : 0 < (q : ℝ) := lt_trans (by positivity) hq
  have hn : 0 < q := by exact_mod_cast hpos
  have hgap := (div_lt_iff₀ hp).mp hq
  exact ⟨q,hn,by nlinarith,by nlinarith⟩

/-- **Frobenius failure of a combination.** For trace order `2q` and radius `d^(-c)`: if
`b < q(2(a−c)−1)`, every symmetric combination of shapes that are admissible where the coefficient
is nonzero, with uniform degree, index, exceptional-count and root bounds, sizes `≤ A log d + B`
and traversal-free mass `≤ C (log d + 1)^p d^(-a)`, fails with probability `≤ d^(-b)`, eventually
in `d`, uniformly in the family. -/
theorem eventually_combination_frob_failure_le (Δ I E r q p : ℕ) (hq : 1 ≤ q) (A B C a c b : ℝ)
    (hb : b < (q : ℝ) * (2 * (a - c) - 1)) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ {J : Type} [Fintype J] (σ : J → BipartiteShape)
        (T : ∀ j, Traversal (σ j)) (w : J → ℝ),
        (∀ v : Fin m → Fin d → ℝ, (∑ j, w j • (σ j).matrix v).IsSymm) →
        (∀ j, w j ≠ 0 → Admissible (σ j)) → (∀ j x, activeDegree (σ j) x ≤ Δ) →
        (∀ j s t, (σ j).index s t ≤ I) →
        (∀ j, (((σ j).squares + (σ j).circles : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ j, (T j).exceptionalCount ≤ E) → (∀ j, (T j).roots.card ≤ r) →
        ∑ j, |w j| * shapeWeight d γ (σ j) ≤ C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-a) →
        gaussianSample d m {v | ¬frobInner (∑ j, w j • (σ j).matrix v)
            (∑ j, w j • (σ j).matrix v) ≤ ((d : ℝ) ^ (-c)) ^ 2} ≤
          ENNReal.ofReal ((d : ℝ) ^ (-b)) := by
  filter_upwards [eventually_wordLoss_le_and_rootedWordLoss_le Δ I E r q p hq A B C
    (g := (q : ℝ) * (2 * (a - c) - 1) - b) (by linarith)] with d hd
  obtain ⟨hd1, hQ, hcore⟩ := hd
  intro m γ hcal hγ hγ1 J _ σ T w hsymm hadm hdeg hidx hsize hexc hroots hmass
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hx0 : (0 : ℝ) < d := by linarith
  have hγ0 : 0 ≤ γ := by linarith
  have hsize' : ∀ j, (σ j).squares + (σ j).circles ≤ max 1 ⌊A * Real.log d + B⌋₊ :=
    fun j => le_max_of_le_right (Nat.le_floor (hsize j))
  have hρ : (0 : ℝ) < (d : ℝ) ^ (-c) := Real.rpow_pos_of_pos hx0 _
  refine (measure_not_frob_le_combination σ T w q hq hsymm hadm hdeg hidx hsize' hroots hcal hγ
    (by linarith) (by omega) hQ hρ).trans (ENNReal.ofReal_le_ofReal ?_)
  exact markov_bound_le_rpow hx1 (sum_geometricWeight_nonneg hγ0 σ T w Δ)
    (sum_geometricWeight_le_of_mass_le hx1 hγ0 σ T w hexc hmass) hcore
    (by rw [Nat.cast_sub hq, Nat.cast_one]; ring)

/-- **Quadratic-form failure of a combination.** The same for the quadratic-form bound at radius
`d^(-c)`, under the gap `b < 2q(a − c) − 1`. -/
theorem eventually_combination_qf_failure_le (Δ I E r q p : ℕ) (hq : 1 ≤ q) (A B C a c b : ℝ)
    (hb : b < 2 * (q : ℝ) * (a - c) - 1) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ {J : Type} [Fintype J] (σ : J → BipartiteShape)
        (T : ∀ j, Traversal (σ j)) (w : J → ℝ),
        (∀ v : Fin m → Fin d → ℝ, (∑ j, w j • (σ j).matrix v).IsSymm) →
        (∀ j, w j ≠ 0 → Admissible (σ j)) → (∀ j x, activeDegree (σ j) x ≤ Δ) →
        (∀ j s t, (σ j).index s t ≤ I) →
        (∀ j, (((σ j).squares + (σ j).circles : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ j, (T j).exceptionalCount ≤ E) → (∀ j, (T j).roots.card ≤ r) →
        ∑ j, |w j| * shapeWeight d γ (σ j) ≤ C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-a) →
        gaussianSample d m {v | ¬QFBound (∑ j, w j • (σ j).matrix v) ((d : ℝ) ^ (-c))} ≤
          ENNReal.ofReal ((d : ℝ) ^ (-b)) := by
  filter_upwards [eventually_wordLoss_le_and_rootedWordLoss_le Δ I E r q p hq A B C
    (g := 2 * (q : ℝ) * (a - c) - 1 - b) (by linarith)] with d hd
  obtain ⟨hd1, hQ, hcore⟩ := hd
  intro m γ hcal hγ hγ1 J _ σ T w hsymm hadm hdeg hidx hsize hexc hroots hmass
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hx0 : (0 : ℝ) < d := by linarith
  have hγ0 : 0 ≤ γ := by linarith
  have hsize' : ∀ j, (σ j).squares + (σ j).circles ≤ max 1 ⌊A * Real.log d + B⌋₊ :=
    fun j => le_max_of_le_right (Nat.le_floor (hsize j))
  have hρ : (0 : ℝ) < (d : ℝ) ^ (-c) := Real.rpow_pos_of_pos hx0 _
  refine (measure_not_qfBound_le_trace_moment (fun v => ∑ j, w j • (σ j).matrix v) hsymm
    (combination_entry_isPolyFn σ w) q (by omega) hρ).trans (ENNReal.ofReal_le_ofReal ?_)
  have hGW := integral_trace_combination_pow_le σ T w q hq hadm hdeg hidx hsize' hroots hcal hγ
    (by linarith) (by omega) hQ
  refine (div_le_div_of_nonneg_right hGW (pow_pos hρ _).le).trans ?_
  have h := markov_bound_le_rpow (k := 0) (c := c) (b := b) hx1
    (sum_geometricWeight_nonneg hγ0 σ T w Δ)
    (sum_geometricWeight_le_of_mass_le hx1 hγ0 σ T w hexc hmass) hcore
    (by simp only [Nat.cast_zero, sub_zero])
  rwa [pow_zero, one_mul] at h

/-! ### Logarithmic growth, masses and the union bound -/

/-- `k + 3 ≤ (10000 max κ 0 + 3) d^(1/10000)` whenever `k ≤ κ log d`. -/
theorem add_three_le_mul_rpow_of_le_mul_log {κ : ℝ} {d : ℕ} (hd : 1 ≤ d) {k : ℕ}
    (hk : (k : ℝ) ≤ κ * Real.log (d : ℝ)) :
    (k : ℝ) + 3 ≤ (10000 * max κ 0 + 3) * (d : ℝ) ^ (1 / 10000 : ℝ) := by
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx0 : (0 : ℝ) < d := by linarith
  have hlog := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 10000)
  have hy1 : 1 ≤ (d : ℝ) ^ (1 / 10000 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg hx1
  have hκ0 : 0 ≤ max κ 0 := le_max_right _ _
  have h1 : (k : ℝ) ≤ max κ 0 * Real.log d :=
    hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0)
  have h2 : max κ 0 * Real.log d ≤ max κ 0 * ((d : ℝ) ^ (1 / 10000 : ℝ) / (1 / 10000)) :=
    mul_le_mul_of_nonneg_left hlog hκ0
  have h3 : (d : ℝ) ^ (1 / 10000 : ℝ) / (1 / 10000) = 10000 * (d : ℝ) ^ (1 / 10000 : ℝ) := by
    ring
  rw [h3] at h2
  nlinarith

/-- `(87/100)^K ≤ x⁻¹` once `8 log x ≤ K`, since `87/100 ≤ 7/8 ≤ exp(-1/8)`. -/
theorem pow_le_inv_of_eight_mul_log_le {x : ℝ} (hx : 0 < x) {K : ℕ} (hK : 8 * Real.log x ≤ K) :
    (87 / 100 : ℝ) ^ K ≤ x⁻¹ := by
  have h1 : (87 / 100 : ℝ) ≤ Real.exp (-1 / 8) := by
    have := Real.add_one_le_exp (-1 / 8 : ℝ)
    linarith
  have h2 : (87 / 100 : ℝ) ^ K ≤ Real.exp (-1 / 8) ^ K := pow_le_pow_left₀ (by norm_num) h1 K
  rw [← Real.exp_nat_mul] at h2
  have h3 : Real.exp ((K : ℝ) * (-1 / 8)) ≤ Real.exp (-Real.log x) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log hx] at h3
  exact h2.trans h3

/-- `C (log d + 1) ≤ d`, eventually. -/
theorem eventually_mul_log_add_one_le (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, C * (Real.log d + 1) ≤ d := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
    eventually_const_le_rpow (3 * |C|) (by norm_num : (0 : ℝ) < 1 / 2)] with d hd1 hd2
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hx0 : (0 : ℝ) < d := by linarith
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg hx1
  have hlog := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 : (d : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (d : ℝ) ^ (1 / 2 : ℝ) := by ring
  rw [h2] at hlog
  have hy1 : 1 ≤ (d : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hyy : (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) = d := by
    rw [← Real.rpow_add hx0]
    norm_num
  have h1 : C * (Real.log d + 1) ≤ |C| * (Real.log d + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  have h3 : |C| * (Real.log d + 1) ≤ |C| * (3 * (d : ℝ) ^ (1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  have h4 : 3 * |C| * (d : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right hd2 (by linarith)
  linarith

/-- `γ^{k/2} ≤ x^{-1/2}` for `0 ≤ γ ≤ 3/4`, once `8 log x ≤ k`. -/
theorem rpow_half_le_of_eight_mul_log_le {γ x : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hx : 0 < x) {k : ℕ} (hk : 8 * Real.log x ≤ k) :
    γ ^ ((k : ℝ) / 2) ≤ x ^ (-1 / 2 : ℝ) := by
  have h1 : γ ^ k ≤ x⁻¹ :=
    (pow_le_pow_left₀ hγ0 (by linarith : γ ≤ 87 / 100) k).trans
      (pow_le_inv_of_eight_mul_log_le hx hk)
  have h2 : γ ^ ((k : ℝ) / 2) = (γ ^ k) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ0]
    congr 1
    ring
  have h3 : x ^ (-1 / 2 : ℝ) = (x⁻¹) ^ (1 / 2 : ℝ) := by
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
    norm_num
  rw [h2, h3]
  exact Real.rpow_le_rpow (pow_nonneg hγ0 _) h1 (by norm_num)

/-- `f ≤ g ∘ fst` termwise over `ι × κ` gives `Σ f ≤ #κ · Σ g`. -/
theorem sum_prod_le_card_mul_sum {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι × κ → ℝ)
    (g : ι → ℝ) (h : ∀ j, f j ≤ g j.1) : ∑ j, f j ≤ (Fintype.card κ : ℝ) * ∑ i, g i := by
  calc ∑ j, f j ≤ ∑ j : ι × κ, g j.1 := Finset.sum_le_sum fun j _ => h j
    _ = ∑ i, ∑ _k : κ, g i := Fintype.sum_prod_type _
    _ = (Fintype.card κ : ℝ) * ∑ i, g i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The mass of a combination over `Σ i, α i` with coefficients `c_i a_⟨i, j⟩`: at most `Q X`
if the blocks have masses `Σ_j |a_⟨i, j⟩| u_⟨i, j⟩ ≤ Q w_i` and `Σ_i |c_i| w_i ≤ X`. -/
private theorem sum_sigma_mass_le {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, Fintype (α i)]
    (c : ι → ℝ) (a u : Sigma α → ℝ) (w : ι → ℝ) {Q X : ℝ}
    (hf : ∀ i, ∑ j : α i, |a ⟨i, j⟩| * u ⟨i, j⟩ ≤ Q * w i) (hQ : 0 ≤ Q)
    (hX : ∑ i, |c i| * w i ≤ X) :
    ∑ j, |c j.1 * a j| * u j ≤ Q * X := by
  rw [Fintype.sum_sigma]
  calc ∑ i, ∑ j : α i, |c i * a ⟨i, j⟩| * u ⟨i, j⟩ =
        ∑ i, |c i| * ∑ j : α i, |a ⟨i, j⟩| * u ⟨i, j⟩ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, mul_assoc]
    _ ≤ ∑ i, |c i| * (Q * w i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
    _ = Q * ∑ i, |c i| * w i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ Q * X := mul_le_mul_of_nonneg_left hX hQ

/-- **The union bound.** If every point of `S` lies in `Z` (probability `≤ a`) or in one of `C`,
`F k` for `k < K`, `T₀`, `T₁` (probability `≤ b` each), then `μ S ≤ (K + 3) b + a`. -/
theorem measure_le_of_events {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {S Z C T₀ T₁ : Set α} {F : ℕ → Set α} {K : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : ∀ v ∈ S, v ∉ Z → v ∉ C → (∀ k < K, v ∉ F k) → v ∉ T₀ → v ∉ T₁ → False)
    (hZ : μ Z ≤ ENNReal.ofReal a) (hC : μ C ≤ ENNReal.ofReal b)
    (hF : ∀ k < K, μ (F k) ≤ ENNReal.ofReal b) (hT₀ : μ T₀ ≤ ENNReal.ofReal b)
    (hT₁ : μ T₁ ≤ ENNReal.ofReal b) :
    μ S ≤ ENNReal.ofReal (((K : ℝ) + 3) * b + a) := by
  have hsub : S ⊆ Z ∪ C ∪ (⋃ k ∈ Finset.range K, F k) ∪ T₀ ∪ T₁ := by
    intro v hv
    by_contra h
    exact hS v hv (fun hv' => h (Or.inl (Or.inl (Or.inl (Or.inl hv')))))
      (fun hv' => h (Or.inl (Or.inl (Or.inl (Or.inr hv')))))
      (fun k hk hv' => h (Or.inl (Or.inl (Or.inr
        (Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, hv'⟩)))))
      (fun hv' => h (Or.inl (Or.inr hv'))) (fun hv' => h (Or.inr hv'))
  have hU : μ (Z ∪ C ∪ (⋃ k ∈ Finset.range K, F k) ∪ T₀ ∪ T₁) ≤
      μ Z + μ C + (∑ k ∈ Finset.range K, μ (F k)) + μ T₀ + μ T₁ :=
    (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) (measure_biUnion_finset_le _ _))) le_rfl)) le_rfl)
  have hsum : ∑ k ∈ Finset.range K, μ (F k) ≤ ∑ _k ∈ Finset.range K, ENNReal.ofReal b :=
    Finset.sum_le_sum fun k hk => hF k (Finset.mem_range.1 hk)
  have hK3 : (0 : ℝ) ≤ (K : ℝ) + 3 := by positivity
  have hKb : 0 ≤ ((K : ℝ) + 3) * b := mul_nonneg hK3 hb
  calc μ S ≤ μ (Z ∪ C ∪ (⋃ k ∈ Finset.range K, F k) ∪ T₀ ∪ T₁) := measure_mono hsub
    _ ≤ μ Z + μ C + (∑ k ∈ Finset.range K, μ (F k)) + μ T₀ + μ T₁ := hU
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal b + (∑ _k ∈ Finset.range K, ENNReal.ofReal b) +
          ENNReal.ofReal b + ENNReal.ofReal b :=
        add_le_add (add_le_add (add_le_add (add_le_add hZ hC) hsum) hT₀) hT₁
    _ = ENNReal.ofReal (((K : ℝ) + 3) * b + a) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_add hKb ha,
          ENNReal.ofReal_mul hK3,
          ENNReal.ofReal_add (Nat.cast_nonneg K) (by norm_num : (0 : ℝ) ≤ 3),
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        ring

/-! ### Forcings of a family as combinations of terms -/

/-- **Frobenius failure of a family forcing.** Let `X = Σ_i c_i X_i` be symmetric, where each
member `X_i = Σ_{j : α i} a_⟨i, j⟩ M(σ_⟨i, j⟩)` is a combination of terms. Let the term shapes
be admissible where `a_⟨i, j⟩ ≠ 0` and have uniform degree, index, exceptional-count and root
bounds and sizes `≤ A log d + B`, and let `C ≥ 0`, `w_i ≥ 0` and
`Σ_{j : α i} |a_⟨i, j⟩| w(σ_⟨i, j⟩) ≤ C (n_i + 1)³ d^(-1/2) w_i` whenever `C (n_i + 1) ≤ d`,
where `0 ≤ n_i ≤ A₀ log d + B₀`. If `Σ_i |c_i| w_i ≤ M d^(-1/2)`, then `X` has Frobenius norm
`≤ d^(-1/4)` except with probability `d^(-5)`, eventually in `d`, uniformly in the data. -/
private theorem eventually_sigma_combination_frob_failure_le (Δ I E r : ℕ) (A B A₀ B₀ C M : ℝ)
    (hC : 0 ≤ C) (e : ℝ) (he : -(1/2) < e) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, Fintype (α i)]
        {X : (Fin m → Fin d → ℝ) → Mat d} {Xi : ι → (Fin m → Fin d → ℝ) → Mat d}
        (σ : Sigma α → BipartiteShape) (T : ∀ j, Traversal (σ j)) (a : Sigma α → ℝ)
        (c w n : ι → ℝ),
        (∀ v, X v = ∑ i, c i • Xi i v) →
        (∀ i v, Xi i v = ∑ j : α i, a ⟨i, j⟩ • (σ ⟨i, j⟩).matrix v) → (∀ v, (X v).IsSymm) →
        (∀ j, a j ≠ 0 → Admissible (σ j)) → (∀ j x, activeDegree (σ j) x ≤ Δ) →
        (∀ j s t, (σ j).index s t ≤ I) →
        (∀ j, (((σ j).squares + (σ j).circles : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ j, (T j).exceptionalCount ≤ E) → (∀ j, (T j).roots.card ≤ r) →
        (∀ i, 0 ≤ n i) → (∀ i, n i ≤ A₀ * Real.log d + B₀) →
        (∀ i, C * (n i + 1) ≤ d → ∑ j : α i, |a ⟨i, j⟩| * shapeWeight d γ (σ ⟨i, j⟩) ≤
          C * (n i + 1) ^ 3 * (d : ℝ) ^ (-1 / 2 : ℝ) * w i) →
        (∀ i, 0 ≤ w i) → ∑ i, |c i| * w i ≤ M * (d : ℝ) ^ (-1 / 2 : ℝ) →
        gaussianSample d m {v | ¬frobInner (X v) (X v) ≤ ((d : ℝ) ^ e) ^ 2} ≤
          ENNReal.ofReal ((d : ℝ) ^ (-5 : ℝ)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = |A₀| + |B₀| + 1 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨q,hq,hgap,-⟩ := exists_family_trace_order he
  filter_upwards [eventually_combination_frob_failure_le Δ I E r q 3 hq A B
      (C * L ^ 3 * M) 1 (-e) 5 hgap, eventually_mul_log_add_one_le (C * L),
    Filter.eventually_ge_atTop 1] with d hL1 hdC hd1
  intro m γ hcal hγ hγ1 ι _ α _ X Xi σ T a c w n hX hXi hsymm hadm hdeg hidx hsize hexc hroots
    hn0 hn hrel hw hmass
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hx0 : (0 : ℝ) < d := by linarith
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg hx1
  have hcomb : ∀ v, X v = ∑ j, (c j.1 * a j) • (σ j).matrix v := fun v => by
    rw [hX v, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hXi i v, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul]
  simp only [hcomb]
  simp only [neg_neg] at hL1
  refine hL1 m γ hcal hγ hγ1 σ T (fun j => c j.1 * a j) (fun v => by rw [← hcomb v]; exact hsymm v)
    (fun j hj => hadm j (right_ne_zero_of_mul hj)) hdeg hidx hsize hexc hroots ?_
  have hnL : ∀ i, n i + 1 ≤ L * (Real.log d + 1) := by
    intro i
    have h1 : A₀ * Real.log d ≤ |A₀| * Real.log d :=
      mul_le_mul_of_nonneg_right (le_abs_self A₀) hlog0
    have h2 : 0 ≤ |A₀| := abs_nonneg A₀
    have h3 : 0 ≤ |B₀| * Real.log d := mul_nonneg (abs_nonneg B₀) hlog0
    rw [hL]
    nlinarith [hn i, le_abs_self B₀]
  have hr0 : 0 ≤ (d : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  have hlL : 0 ≤ L * (Real.log d + 1) := mul_nonneg hL0 (by linarith)
  have hQ0 : 0 ≤ C * (L * (Real.log d + 1)) ^ 3 * (d : ℝ) ^ (-1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg hC (pow_nonneg hlL 3)) hr0
  have hper : ∀ i, ∑ j : α i, |a ⟨i, j⟩| * shapeWeight d γ (σ ⟨i, j⟩) ≤
      (C * (L * (Real.log d + 1)) ^ 3 * (d : ℝ) ^ (-1 / 2 : ℝ)) * w i := by
    intro i
    have hCd : C * (n i + 1) ≤ d :=
      calc C * (n i + 1) ≤ C * (L * (Real.log d + 1)) := mul_le_mul_of_nonneg_left (hnL i) hC
        _ = C * L * (Real.log d + 1) := by ring
        _ ≤ d := hdC
    have hp : (n i + 1) ^ 3 ≤ (L * (Real.log d + 1)) ^ 3 :=
      pow_le_pow_left₀ (by linarith [hn0 i]) (hnL i) 3
    exact (hrel i hCd).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC) hr0) (hw i))
  refine (sum_sigma_mass_le c a (fun j => shapeWeight d γ (σ j)) w hper hQ0 hmass).trans_eq ?_
  have hd12 : (d : ℝ) ^ (-1 / 2 : ℝ) * (d : ℝ) ^ (-1 / 2 : ℝ) = (d : ℝ) ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hx0]
    norm_num
  rw [← hd12]
  ring

/-- A pattern term has at most three more vertices than its shape. -/
theorem termShape_size_le_of_le {A B x : ℝ} (σ : BipartiteShape)
    (hσ : ((σ.squares + σ.circles : ℕ) : ℝ) ≤ A * x + B) (π : Pattern σ) (b : Fin 4 → Bool) :
    (((termShape σ π b).squares + (termShape σ π b).circles : ℕ) : ℝ) ≤ A * x + (B + 3) := by
  have h : (((termShape σ π b).squares + (termShape σ π b).circles : ℕ) : ℝ) ≤
      ((σ.squares + σ.circles : ℕ) : ℝ) + 3 := by
    exact_mod_cast termShape_size_le σ π b
  linarith

/-! ### Stems and their two orientations -/

/-- `wrap^k τ` has `3k` more vertices than `τ`. -/
theorem stem_squares_add_circles (τ : FramedShape) (k : ℕ) :
    (FramedShape.stem k τ).toShape.squares + (FramedShape.stem k τ).toShape.circles =
      τ.squares + (τ.interior + 2) + 3 * k := by
  rw [FramedShape.toShape_squares, FramedShape.toShape_circles, FramedShape.stem_squares,
    FramedShape.stem_interior]
  ring

/-- If `τ` has at most `A x + B` vertices and `k ≤ κ x + 1`, then `wrap^k τ` has at most
`(A + 3κ) x + (B + 3)` vertices. -/
theorem stem_size_le {A B κ x : ℝ} (τ : FramedShape) {k : ℕ} (hk : (k : ℝ) ≤ κ * x + 1)
    (hτ : ((τ.squares + (τ.interior + 2) : ℕ) : ℝ) ≤ A * x + B) :
    (((FramedShape.stem k τ).toShape.squares + (FramedShape.stem k τ).toShape.circles : ℕ) :
      ℝ) ≤ (A + 3 * κ) * x + (B + 3) := by
  rw [stem_squares_add_circles]
  push_cast at hτ ⊢
  linarith

/-- The two orientations `wrap^k τ` (`true`) and `(wrap^k τ)ᵀ` (`false`). -/
def orientedStem (τ : FramedShape) (k : ℕ) : Bool → BipartiteShape
  | true => (FramedShape.stem k τ).toShape
  | false => (FramedShape.stem k τ).toShape.transpose

/-- Their traversals: the stem traversal of `T`, transposed for the second orientation. -/
noncomputable def orientedStemTraversal (τ : FramedShape) (T : Traversal τ.toShape)
    (k : ℕ) : ∀ b : Bool, Traversal (orientedStem τ k b)
  | true => stemTraversal τ T k
  | false => (stemTraversal τ T k).transpose

/-- If `τ` has at most `A x + B` vertices and `k ≤ κ x + 1`, then both orientations of
`wrap^k τ` have at most `(A + 3κ) x + (B + 3)` vertices. -/
theorem orientedStem_size_le {A B κ x : ℝ} (τ : FramedShape) {k : ℕ}
    (hk : (k : ℝ) ≤ κ * x + 1) (hτ : ((τ.squares + (τ.interior + 2) : ℕ) : ℝ) ≤ A * x + B)
    (b : Bool) :
    (((orientedStem τ k b).squares + (orientedStem τ k b).circles : ℕ) : ℝ) ≤
      (A + 3 * κ) * x + (B + 3) := by
  cases b <;> exact stem_size_le τ hk hτ

/-- Both orientations of `wrap^k τ` have active degrees `≤ max (Δ + 1) 4` if `τ` has active
degrees `≤ Δ`. -/
theorem orientedStem_activeDegree_le (τ : FramedShape) (k : ℕ) {Δ : ℕ}
    (hΔ : ∀ x, activeDegree τ.toShape x ≤ Δ) (b : Bool) :
    ∀ x, activeDegree (orientedStem τ k b) x ≤ max (Δ + 1) 4 := by
  cases b
  · intro x
    exact (activeDegree_transpose (FramedShape.stem k τ).toShape x).trans_le
      (FramedShape.activeDegree_stem_le k τ hΔ x)
  · exact FramedShape.activeDegree_stem_le k τ hΔ

/-- Both orientations of `wrap^k τ` have indices `≤ max I 1` if `τ` has indices `≤ I`. -/
theorem orientedStem_index_le (τ : FramedShape) (k : ℕ) {I : ℕ}
    (hI : ∀ s c, τ.toShape.index s c ≤ I) (b : Bool) :
    ∀ s c, (orientedStem τ k b).index s c ≤ max I 1 := by
  cases b <;> exact FramedShape.index_stem_le k τ hI

/-- Both orientations of `wrap^k τ` are admissible if `τ` is. -/
theorem orientedStem_admissible (τ : FramedShape) (hτ : Admissible τ.toShape)
    (k : ℕ) (b : Bool) : Admissible (orientedStem τ k b) := by
  cases b
  · exact admissible_transpose (FramedShape.admissible_stem k hτ)
  · exact FramedShape.admissible_stem k hτ

/-- Both orientations of `wrap^k τ` have weight `γ^{k/2} w(τ)`. -/
theorem shapeWeight_orientedStem (d k : ℕ) {γ : ℝ} (hγ : 0 < γ) (τ : FramedShape)
    (b : Bool) :
    shapeWeight d γ (orientedStem τ k b) = γ ^ ((k : ℝ) / 2) * shapeWeight d γ τ.toShape := by
  cases b
  · exact (shapeWeight_transpose d γ _).trans (FramedShape.shapeWeight_stem d k hγ τ)
  · exact FramedShape.shapeWeight_stem d k hγ τ

/-- The traversals of both orientations have at most two more exceptional vertices than `T`. -/
theorem orientedStemTraversal_exceptionalCount_le (τ : FramedShape)
    (T : Traversal τ.toShape) (k : ℕ) (b : Bool) :
    (orientedStemTraversal τ T k b).exceptionalCount ≤ T.exceptionalCount + 2 := by
  cases b
  · exact (Traversal.exceptionalCount_transpose _).trans_le
      (stemTraversal_exceptionalCount_le τ T k)
  · exact stemTraversal_exceptionalCount_le τ T k

/-- The traversals of both orientations have at most as many roots as `T`. -/
theorem orientedStemTraversal_roots_card_le (τ : FramedShape) (T : Traversal τ.toShape)
    (k : ℕ) (b : Bool) : (orientedStemTraversal τ T k b).roots.card ≤ T.roots.card := by
  cases b <;> exact stemTraversal_roots_card_le τ T k

/-- `Y_k = ½ (M(wrap^k τ) + M(wrap^k τ)ᵀ)` for every `k` (`M(wrap^k τ)` is symmetric for
`k ≥ 1`). -/
theorem sum_orientedStem_matrix_eq_framedWrap {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (τ : FramedShape) (k : ℕ) :
    ∑ b : Bool, (1 / 2 : ℝ) • (orientedStem τ k b).matrix v = framedWrap v τ k := by
  rw [Fintype.sum_bool]
  show (1 / 2 : ℝ) • (FramedShape.stem k τ).toShape.matrix v +
      (1 / 2 : ℝ) • (FramedShape.stem k τ).toShape.transpose.matrix v = framedWrap v τ k
  rw [BipartiteShape.matrix_transpose]
  rcases k with _ | k
  · show (1 / 2 : ℝ) • τ.toShape.matrix v + (1 / 2 : ℝ) • (τ.toShape.matrix v)ᵀ =
      (1 / 2 : ℝ) • (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ)
    rw [smul_add]
  · have hs : ((FramedShape.stem (k + 1) τ).toShape.matrix v)ᵀ =
        (FramedShape.stem (k + 1) τ).toShape.matrix v :=
      (framedWrap_isSymm v τ (k + 1)).eq
    rw [hs]
    show _ = (FramedShape.stem (k + 1) τ).toShape.matrix v
    rw [← add_smul]
    norm_num

/-- The family sequence `Y_k` as a combination of both orientations of the stems `wrap^k τ_i`,
over `ι × Bool`. -/
theorem familyWrap_eq_sum_orientedStem {ι : Type} [Fintype ι] {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (τ : ι → FramedShape) (c : ι → ℝ) (k : ℕ) :
    familyWrap v τ c k =
      ∑ j : ι × Bool, (c j.1 / 2) • (orientedStem (τ j.1) k j.2).matrix v := by
  show ∑ i, c i • framedWrap v (τ i) k = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_orientedStem_matrix_eq_framedWrap v (τ i) k, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul, mul_one_div]

/-- A series `Σ_{k ≤ K} β_k Y_k` of the family sequence as a combination of both orientations of
the stems `wrap^k τ_i`, over `ι × (Fin (K+1) × Bool)`. -/
theorem sum_smul_familyWrap_eq_sum_orientedStem {ι : Type} [Fintype ι] {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (τ : ι → FramedShape) (c : ι → ℝ) (β : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), β k • familyWrap v τ c k =
      ∑ j : ι × (Fin (K + 1) × Bool), (c j.1 * (β j.2.1 / 2)) •
        (orientedStem (τ j.1) j.2.1 j.2.2).matrix v := by
  have h1 : ∀ (i : ι) (k : ℕ), ∑ b : Bool, (c i * (β k / 2)) •
      (orientedStem (τ i) k b).matrix v = (β k * c i) • framedWrap v (τ i) k := by
    intro i k
    rw [← sum_orientedStem_matrix_eq_framedWrap v (τ i) k, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul]
    congr 1
    ring
  rw [Fintype.sum_prod_type, Finset.sum_range]
  simp only [Fintype.sum_prod_type, h1, familyWrap, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The mass of `Y_k` as a combination of oriented stems: `γ^{k/2} Σ_i |c_i| w(τ_i)`. -/
theorem sum_shapeWeight_orientedStem_eq {ι : Type} [Fintype ι] {d : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (τ : ι → FramedShape) (c : ι → ℝ) (k : ℕ) :
    ∑ j : ι × Bool, |c j.1 / 2| * shapeWeight d γ (orientedStem (τ j.1) k j.2) =
      γ ^ ((k : ℝ) / 2) * ∑ i, |c i| * shapeWeight d γ (τ i).toShape := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, shapeWeight_orientedStem d k hγ0, shapeWeight_orientedStem d k hγ0,
    abs_div, abs_two]
  ring

/-- The mass of a series with `|β_k| ≤ K + 5` as a combination of oriented stems: at most
`(K+1)(K+5) Σ_i |c_i| w(τ_i)`. -/
theorem sum_shapeWeight_orientedStem_series_le {ι : Type} [Fintype ι] {d : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (τ : ι → FramedShape) (c : ι → ℝ) (β : ℕ → ℝ) (K : ℕ)
    (hβ : ∀ k ≤ K, |β k| ≤ (K : ℝ) + 5) :
    ∑ j : ι × (Fin (K + 1) × Bool), |c j.1 * (β j.2.1 / 2)| *
        shapeWeight d γ (orientedStem (τ j.1) j.2.1 j.2.2) ≤
      ((K : ℝ) + 1) * ((K : ℝ) + 5) * ∑ i, |c i| * shapeWeight d γ (τ i).toShape := by
  have h := sum_prod_le_card_mul_sum
    (fun j : ι × (Fin (K + 1) × Bool) => |c j.1 * (β j.2.1 / 2)| *
        shapeWeight d γ (orientedStem (τ j.1) j.2.1 j.2.2))
    (fun i => |c i| * (((K : ℝ) + 5) / 2 * shapeWeight d γ (τ i).toShape)) ?_
  · refine h.trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  · rintro ⟨i, k, b⟩
    have hk : (k : ℕ) ≤ K := by
      have := k.isLt
      omega
    have hw := shapeWeight_orientedStem d k hγ0 (τ i) b
    have hg1 : γ ^ (((k : ℕ) : ℝ) / 2) ≤ 1 := Real.rpow_le_one hγ0.le hγ1 (by positivity)
    have hg0 : 0 ≤ γ ^ (((k : ℕ) : ℝ) / 2) := Real.rpow_nonneg hγ0.le _
    have hW0 := shapeWeight_nonneg d hγ0.le (τ i).toShape
    have hβk := hβ k hk
    show |c i * (β k / 2)| * shapeWeight d γ (orientedStem (τ i) k b) ≤
      |c i| * (((K : ℝ) + 5) / 2 * shapeWeight d γ (τ i).toShape)
    rw [hw, abs_mul, abs_div, abs_two]
    have h1 : γ ^ (((k : ℕ) : ℝ) / 2) * shapeWeight d γ (τ i).toShape ≤
        shapeWeight d γ (τ i).toShape := by
      calc γ ^ (((k : ℕ) : ℝ) / 2) * shapeWeight d γ (τ i).toShape
          ≤ 1 * shapeWeight d γ (τ i).toShape := mul_le_mul_of_nonneg_right hg1 hW0
        _ = shapeWeight d γ (τ i).toShape := one_mul _
    have h2 : |β k| / 2 * (γ ^ (((k : ℕ) : ℝ) / 2) * shapeWeight d γ (τ i).toShape) ≤
        ((K : ℝ) + 5) / 2 * shapeWeight d γ (τ i).toShape :=
      calc |β k| / 2 * (γ ^ (((k : ℕ) : ℝ) / 2) * shapeWeight d γ (τ i).toShape)
          ≤ ((K : ℝ) + 5) / 2 * (γ ^ (((k : ℕ) : ℝ) / 2) * shapeWeight d γ (τ i).toShape) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hg0 hW0)
        _ ≤ ((K : ℝ) + 5) / 2 * shapeWeight d γ (τ i).toShape :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    calc |c i| * (|β k| / 2) * (γ ^ (((k : ℕ) : ℝ) / 2) * shapeWeight d γ (τ i).toShape)
        = |c i| * (|β k| / 2 * (γ ^ (((k : ℕ) : ℝ) / 2) * shapeWeight d γ (τ i).toShape)) := by
          ring
      _ ≤ |c i| * (((K : ℝ) + 5) / 2 * shapeWeight d γ (τ i).toShape) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

/-! ### The events of a family sequence -/

/-- **The seed forcing `C₀`** of a non-rooted family has Frobenius norm `≤ d^e` except with
probability `d^(-5)`: `C₀ = Σ_i c_i C₀(τ_i)`, where `C₀(τ_i)` is a combination of the terms
`FreeTerm τ_i` of mass `≲ (n_i + 1)³ d^(-1/2) w(τ_i)` and `n_i` is the size of `τ_i`. -/
private theorem eventually_familyWrap_seedForcing_frob_failure_le (Δ I E r : ℕ) (A B M : ℝ)
    (e : ℝ) (he : -(1/2) < e) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (c : ι → ℝ),
        (∀ i, Admissible (τ i).toShape) →
        (∀ i t, (τ i).toShape.index t (τ i).toShape.left = 1 →
          (τ i).toShape.index t (τ i).toShape.right = 1 →
          ∃ u, u ≠ t ∧ ((τ i).toShape.index u (τ i).toShape.left ≠ 0 ∨
            (τ i).toShape.index u (τ i).toShape.right ≠ 0)) →
        (∀ i (π : Pattern (τ i).toShape) (b : Fin 4 → Bool), TermValid _ π b →
          (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (τ i).toShape π b)) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s t, (τ i).toShape.index s t ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i, (T i).exceptionalCount ≤ E) → (∀ i, (T i).roots.card ≤ r) →
        ∑ i, |c i| * shapeWeight d γ (τ i).toShape ≤ M * (d : ℝ) ^ (-1 / 2 : ℝ) →
        gaussianSample d m {v | ¬frobInner (seedForcing v γ (familyWrap v τ c))
            (seedForcing v γ (familyWrap v τ c)) ≤ ((d : ℝ) ^ e) ^ 2} ≤
          ENNReal.ofReal ((d : ℝ) ^ (-5 : ℝ)) := by
  obtain ⟨Cf, hCf0, hCf⟩ := freeTerm_mass_le I
  filter_upwards [eventually_sigma_combination_frob_failure_le (Δ + 4) (I + 4) (E + 5) (r + 8) A
    (B + 3) A B Cf M hCf0.le e he] with d hd
  intro m γ hcal hγ hγ1 ι _ τ T c hadm hroot hterm hdeg hidx hsize hexc hroots hmass
  have hγ0 : 0 ≤ γ := by linarith
  refine hd m γ hcal hγ hγ1 (α := fun i => FreeTerm (τ i)) (fun j => freeTermShape (τ j.1) j.2)
    (fun j => freeTermTraversal (τ j.1) (T j.1) j.2) (fun j => freeTermCoeff (τ j.1) d m γ j.2)
    c (fun i => shapeWeight d γ (τ i).toShape)
    (fun i => (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ))
    (fun v => seedForcing_familyWrap v γ τ c) (fun i v => seedForcing_framedWrap_eq v (τ i) γ)
    (fun v => seedForcing_isSymm v γ (familyWrap_isSymm v τ c)) ?_ ?_ ?_ ?_ ?_ ?_
    (fun i => Nat.cast_nonneg _) hsize
    (fun i hCd => hCf (τ i) _ (hadm i) (hroot i) (hidx i) le_rfl hcal hγ hγ1 hCd)
    (fun i => shapeWeight_nonneg d hγ0 _) hmass
  · intro j hj
    exact freeTermShape_admissible (τ j.1) (hadm j.1) (hterm j.1) j.2 hj
  · rintro ⟨i, (p | _ | _)⟩ x
    · exact termShape_activeDegree_le _ (hdeg i) p.1 p.2 x
    · exact ((activeDegree_transpose (τ i).toShape x).trans_le (hdeg i x)).trans (by omega)
    · exact (hdeg i x).trans (by omega)
  · rintro ⟨i, (p | _ | _)⟩ s t
    · exact termShape_index_le _ (hidx i) p.1 p.2 s t
    · exact (hidx i s t).trans (by omega)
    · exact (hidx i s t).trans (by omega)
  · rintro ⟨i, (p | _ | _)⟩
    · exact termShape_size_le_of_le (τ i).toShape (hsize i) p.1 p.2
    · exact (hsize i).trans (by linarith)
    · exact (hsize i).trans (by linarith)
  · intro j
    exact (freeTermTraversal_exceptionalCount_le (τ j.1) (T j.1) j.2).trans
      (Nat.add_le_add_right (hexc j.1) 5)
  · intro j
    exact (freeTermTraversal_roots_card_le (τ j.1) (T j.1) j.2).trans
      (Nat.add_le_add_right (hroots j.1) 8)

/-- **The residual `F₀`** of a rooted family (roots `t_i` without an inner pair) has Frobenius
norm `≤ d^e` except with probability `d^(-5)`: `F₀ = Σ_i c_i F₀(τ_i)`, where `F₀(τ_i)` is a
combination of the terms `RootTerm τ_i` of mass `≲ (n_i + 1)³ d^(-1/2) w(τ_i)` and `n_i` is the
size of `τ_i`. -/
private theorem eventually_familyWrap_mpResidual_frob_failure_le (Δ I E r : ℕ) (A B M : ℝ)
    (e : ℝ) (he : -(1/2) < e) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (c : ι → ℝ) (t : ∀ i, Fin (τ i).toShape.squares),
        (∀ i, Admissible (τ i).toShape) →
        (∀ i, (τ i).toShape.index (t i) (τ i).toShape.left = 1) →
        (∀ i, (τ i).toShape.index (t i) (τ i).toShape.right = 1) →
        (∀ i u, u ≠ t i → (τ i).toShape.index u (τ i).toShape.left = 0 ∧
          (τ i).toShape.index u (τ i).toShape.right = 0) →
        (∀ i, (∑ w, (τ i).toShape.index (t i) w) ≠ 4 ∨ ∃ w, 1 < (τ i).toShape.index (t i) w) →
        (∀ i (π : Pattern (τ i).toShape) (b : Fin 4 → Bool), TermValid _ π b →
          (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (τ i).toShape π b)) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s t, (τ i).toShape.index s t ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i, (T i).exceptionalCount ≤ E) → (∀ i, (T i).roots.card ≤ r) →
        ∑ i, |c i| * shapeWeight d γ (τ i).toShape ≤ M * (d : ℝ) ^ (-1 / 2 : ℝ) →
        gaussianSample d m {v | ¬frobInner (mpResidual v γ (familyWrap v τ c) 0)
            (mpResidual v γ (familyWrap v τ c) 0) ≤ ((d : ℝ) ^ e) ^ 2} ≤
          ENNReal.ofReal ((d : ℝ) ^ (-5 : ℝ)) := by
  obtain ⟨Cr, hCr0, hCr⟩ := rootTerm_mass_le I
  filter_upwards [eventually_sigma_combination_frob_failure_le (Δ + 4) (I + 4) (E + 5) (r + 8) A
    (B + 3) A B Cr M hCr0.le e he] with d hd
  intro m γ hcal hγ hγ1 ι _ τ T c t hadm hL hR hu hinner hterm hdeg hidx hsize hexc hroots hmass
  have hγ0 : 0 ≤ γ := by linarith
  refine hd m γ hcal hγ hγ1 (α := fun i => RootTerm (τ i)) (fun j => rootTermShape (τ j.1) j.2)
    (fun j => rootTermTraversal (τ j.1) (T j.1) j.2)
    (fun j => rootTermCoeff (τ j.1) (t j.1) d m γ j.2) c (fun i => shapeWeight d γ (τ i).toShape)
    (fun i => (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ))
    (fun v => mpResidual_familyWrap v γ τ c 0)
    (fun i v => mpResidual_framedWrap_eq v (τ i) (t i) (hL i) (hR i) (hu i) γ)
    (fun v => mpResidual_isSymm v γ (familyWrap_isSymm v τ c) 0) ?_ ?_ ?_ ?_ ?_ ?_
    (fun i => Nat.cast_nonneg _) hsize
    (fun i hCd => hCr (τ i) (t i) _ (hadm i) (hL i) (hR i) (hu i) (hinner i) (hidx i) le_rfl
      hcal hγ hγ1 hCd)
    (fun i => shapeWeight_nonneg d hγ0 _) hmass
  · intro j hj
    exact rootTermShape_admissible (τ j.1) (t j.1) (hadm j.1) (hterm j.1) j.2 hj
  · rintro ⟨i, (p | _)⟩ x
    · exact termShape_activeDegree_le _ (hdeg i) p.1 p.2 x
    · exact (hdeg i x).trans (Nat.le_add_right _ _)
  · rintro ⟨i, (p | _)⟩ s u
    · exact termShape_index_le _ (hidx i) p.1 p.2 s u
    · exact (hidx i s u).trans (Nat.le_add_right _ _)
  · rintro ⟨i, (p | _)⟩
    · exact termShape_size_le_of_le (τ i).toShape (hsize i) p.1 p.2
    · exact (hsize i).trans (by linarith)
  · intro j
    exact (rootTermTraversal_exceptionalCount_le (τ j.1) (T j.1) j.2).trans
      (by have := hexc j.1; omega)
  · intro j
    exact (rootTermTraversal_roots_card_le (τ j.1) (T j.1) j.2).trans
      (by have := hroots j.1; omega)

/-- **The forcings `E_{k+1}`** (`k < K ≤ κ log d`) of a family have Frobenius norm `≤ d^e`
except with probability `d^(-5)`: `E_{k+1} = Σ_i c_i E_{k+1}(τ_i)`, where `E_{k+1}(τ_i)` is a
combination of the terms `WrapTerm τ_i k` of mass `≲ (n_i + k + 1)³ d^(-1/2) w(τ_i)` and `n_i` is
the size of `τ_i`. -/
private theorem eventually_familyWrap_mpForcing_frob_failure_le (Δ I E r : ℕ) (A B M κ : ℝ)
    (e : ℝ) (he : -(1/2) < e) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ K : ℕ, (K : ℝ) ≤ κ * Real.log d → ∀ k < K,
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (c : ι → ℝ),
        (∀ i, Admissible (τ i).toShape) →
        (∀ i (π : Pattern (FramedShape.stem (k + 1) (τ i)).toShape) (b : Fin 4 → Bool),
          TermValid _ π b → (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (FramedShape.stem (k + 1) (τ i)).toShape π b)) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s t, (τ i).toShape.index s t ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i, (T i).exceptionalCount ≤ E) → (∀ i, (T i).roots.card ≤ r) →
        ∑ i, |c i| * shapeWeight d γ (τ i).toShape ≤ M * (d : ℝ) ^ (-1 / 2 : ℝ) →
        gaussianSample d m {v | ¬frobInner (mpForcing v γ (familyWrap v τ c) k)
            (mpForcing v γ (familyWrap v τ c) k) ≤ ((d : ℝ) ^ e) ^ 2} ≤
          ENNReal.ofReal ((d : ℝ) ^ (-5 : ℝ)) := by
  obtain ⟨Cw, hCw0, hCw⟩ := wrapTerm_mass_le I
  filter_upwards [eventually_sigma_combination_frob_failure_le (max (Δ + 1) 4 + 4) (max I 1 + 4)
    (E + 7) (r + 8) (A + 3 * κ) (B + 3) (A + κ) B Cw M hCw0.le e he] with d hd
  intro m γ hcal hγ hγ1 K hK k hkK ι _ τ T c hadm hstem hdeg hidx hsize hexc hroots hmass
  have hγ0 : 0 < γ := by linarith
  have hk : (k : ℝ) + 1 ≤ κ * Real.log d := by
    have h : ((k + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hkK
    push_cast at h
    linarith
  have hn : ∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) + k ≤
      (A + κ) * Real.log d + B := fun i => by linarith [hsize i]
  refine hd m γ hcal hγ hγ1 (α := fun i => WrapTerm (τ i) k)
    (fun j => wrapTermShape (τ j.1) k j.2) (fun j => wrapTermTraversal (τ j.1) (T j.1) k j.2)
    (fun j => wrapTermCoeff (τ j.1) d m γ k j.2) c (fun i => shapeWeight d γ (τ i).toShape)
    (fun i => (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) + k)
    (fun v => mpForcing_familyWrap v γ τ c k) (fun i v => mpForcing_framedWrap_eq v (τ i) γ k)
    (fun v => mpForcing_isSymm v γ (familyWrap_isSymm v τ c) k) ?_ ?_ ?_ ?_ ?_ ?_
    (fun i => add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hn ?_
    (fun i => shapeWeight_nonneg d hγ0.le _) hmass
  · intro j hj
    exact wrapTermShape_admissible (τ j.1) (hadm j.1) k (hstem j.1) j.2 hj
  · rintro ⟨i, (p | _ | _ | _)⟩ x
    · exact termShape_activeDegree_le _ (FramedShape.activeDegree_stem_le (k + 1) (τ i) (hdeg i))
        p.1 p.2 x
    · exact (FramedShape.activeDegree_stem_le (k + 1) (τ i) (hdeg i) x).trans (by omega)
    · exact ((activeDegree_transpose (FramedShape.stem k (τ i)).toShape x).trans_le
        (FramedShape.activeDegree_stem_le k (τ i) (hdeg i) x)).trans (by omega)
    · exact (FramedShape.activeDegree_stem_le k (τ i) (hdeg i) x).trans (by omega)
  · rintro ⟨i, (p | _ | _ | _)⟩ s t
    · exact termShape_index_le _ (FramedShape.index_stem_le (k + 1) (τ i) (hidx i)) p.1 p.2 s t
    · exact (FramedShape.index_stem_le (k + 1) (τ i) (hidx i) s t).trans (by omega)
    · exact (FramedShape.index_stem_le k (τ i) (hidx i) s t).trans (by omega)
    · exact (FramedShape.index_stem_le k (τ i) (hidx i) s t).trans (by omega)
  · have hk1 : ((k + 1 : ℕ) : ℝ) ≤ κ * Real.log d + 1 := by
      push_cast
      linarith
    have hk0 : (k : ℝ) ≤ κ * Real.log d + 1 := by linarith
    rintro ⟨i, (p | _ | _ | _)⟩
    · have hst : (((FramedShape.stem (k + 1) (τ i)).toShape.squares +
          (FramedShape.stem (k + 1) (τ i)).toShape.circles : ℕ) : ℝ) ≤
          (A + 3 * κ) * Real.log d + B := by
        have h := hsize i
        rw [stem_squares_add_circles]
        push_cast at h ⊢
        linarith
      exact termShape_size_le_of_le _ hst p.1 p.2
    · exact stem_size_le (τ i) hk1 (hsize i)
    · exact stem_size_le (τ i) hk0 (hsize i)
    · exact stem_size_le (τ i) hk0 (hsize i)
  · intro j
    exact (wrapTermTraversal_exceptionalCount_le (τ j.1) (T j.1) k j.2).trans
      (Nat.add_le_add_right (hexc j.1) 7)
  · intro j
    exact (wrapTermTraversal_roots_card_le (τ j.1) (T j.1) k j.2).trans
      (Nat.add_le_add_right (hroots j.1) 8)
  · intro i hCd
    have hg1 : γ ^ ((k : ℝ) / 2) ≤ 1 := Real.rpow_le_one hγ0.le (by linarith) (by positivity)
    have h0 : 0 ≤ Cw * ((((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) + k + 1) ^ 3 :=
      mul_nonneg hCw0.le (pow_nonneg (by positivity) 3)
    exact (hCw (τ i) k _ (hadm i) (hidx i) le_rfl hcal hγ hγ1 hCd).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h0 hg1)
        (Real.rpow_nonneg (Nat.cast_nonneg d) _)) (shapeWeight_nonneg d hγ0.le _))

/-- **The tails `Y_k`** (`8 log d ≤ k ≤ κ log d + 1`) of a family have Frobenius norm
`≤ d^e` except with probability `d^(-5)`: as a combination of both orientations of the stems
`wrap^k τ_i`, `Y_k` has mass `≤ γ^{k/2} M d^(-1/2) ≤ M d^(-1)`. -/
private theorem eventually_familyWrap_frob_failure_le (Δ I E r : ℕ) (A B M κ : ℝ)
    (e : ℝ) (he : -(1/2) < e) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ k : ℕ, 8 * Real.log d ≤ k → (k : ℝ) ≤ κ * Real.log d + 1 →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (c : ι → ℝ),
        (∀ i, Admissible (τ i).toShape) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s t, (τ i).toShape.index s t ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i, (T i).exceptionalCount ≤ E) → (∀ i, (T i).roots.card ≤ r) →
        ∑ i, |c i| * shapeWeight d γ (τ i).toShape ≤ M * (d : ℝ) ^ (-1 / 2 : ℝ) →
        gaussianSample d m {v | ¬frobInner (familyWrap v τ c k) (familyWrap v τ c k) ≤
            ((d : ℝ) ^ e) ^ 2} ≤ ENNReal.ofReal ((d : ℝ) ^ (-5 : ℝ)) := by
  obtain ⟨q,hq,hgap,-⟩ := exists_family_trace_order he
  have hL1 := eventually_combination_frob_failure_le (max (Δ + 1) 4) (max I 1) (E + 2) r q 0
    hq (A + 3 * κ) (B + 3) M 1 (-e) 5 hgap
  filter_upwards [hL1, Filter.eventually_ge_atTop 1] with d hL1 hd1
  intro m γ hcal hγ hγ1 k hk8 hk ι _ τ T c hadm hdeg hidx hsize hexc hroots hmass
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hx0 : (0 : ℝ) < d := by linarith
  have hγ0 : 0 < γ := by linarith
  have hcomb := fun v : Fin m → Fin d → ℝ => familyWrap_eq_sum_orientedStem v τ c k
  simp only [hcomb]
  simp only [neg_neg] at hL1
  refine hL1 m γ hcal hγ hγ1 (J := ι × Bool)
    (fun j : ι × Bool => orientedStem (τ j.1) k j.2)
    (fun j : ι × Bool => orientedStemTraversal (τ j.1) (T j.1) k j.2)
    (fun j : ι × Bool => c j.1 / 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro v
    rw [← hcomb v]
    exact familyWrap_isSymm v τ c k
  · intro j _
    exact orientedStem_admissible (τ j.1) (hadm j.1) k j.2
  · intro j x
    exact orientedStem_activeDegree_le (τ j.1) k (hdeg j.1) j.2 x
  · intro j s t
    exact orientedStem_index_le (τ j.1) k (hidx j.1) j.2 s t
  · intro j
    exact orientedStem_size_le (τ j.1) hk (hsize j.1) j.2
  · intro j
    exact (orientedStemTraversal_exceptionalCount_le (τ j.1) (T j.1) k j.2).trans
      (Nat.add_le_add_right (hexc j.1) 2)
  · intro j
    exact (orientedStemTraversal_roots_card_le (τ j.1) (T j.1) k j.2).trans (hroots j.1)
  · have hW0 : ∀ i, 0 ≤ shapeWeight d γ (τ i).toShape :=
      fun i => shapeWeight_nonneg d hγ0.le _
    have hX0 : 0 ≤ ∑ i, |c i| * shapeWeight d γ (τ i).toShape :=
      Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hW0 i)
    have hg := rpow_half_le_of_eight_mul_log_le hγ0.le hγ1 hx0 hk8
    have hr0 : 0 ≤ (d : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
    have hd12 : (d : ℝ) ^ (-1 / 2 : ℝ) * (d : ℝ) ^ (-1 / 2 : ℝ) = (d : ℝ) ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hx0]
      norm_num
    refine (sum_shapeWeight_orientedStem_eq hγ0 τ c k).le.trans ?_
    calc γ ^ ((k : ℝ) / 2) * ∑ i, |c i| * shapeWeight d γ (τ i).toShape
        ≤ (d : ℝ) ^ (-1 / 2 : ℝ) * ∑ i, |c i| * shapeWeight d γ (τ i).toShape :=
          mul_le_mul_of_nonneg_right hg hX0
      _ ≤ (d : ℝ) ^ (-1 / 2 : ℝ) * (M * (d : ℝ) ^ (-1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hmass hr0
      _ = M * (Real.log d + 1) ^ 0 * (d : ℝ) ^ (-(1 : ℝ)) := by
          rw [pow_zero, ← hd12]
          ring

/-- **The series** `Σ_{k ≤ K} β_k Y_k` (`|β_k| ≤ K + 5`, `K ≤ κ log d`) of a family have
quadratic form `≤ d^e` except with probability `d^(-4)`: as a combination of both
orientations of the stems `wrap^k τ_i` (`k ≤ K`), the series has mass
`≤ (K + 1)(K + 5) M d^(-1/2)`. -/
private theorem eventually_familyWrap_series_qf_failure_le (Δ I E r : ℕ) (A B M κ : ℝ)
    (e : ℝ) (he : -(1/2) < e) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ K : ℕ, (K : ℝ) ≤ κ * Real.log d → ∀ β : ℕ → ℝ,
      (∀ k ≤ K, |β k| ≤ (K : ℝ) + 5) →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (c : ι → ℝ),
        (∀ i, Admissible (τ i).toShape) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s t, (τ i).toShape.index s t ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i, (T i).exceptionalCount ≤ E) → (∀ i, (T i).roots.card ≤ r) →
        ∑ i, |c i| * shapeWeight d γ (τ i).toShape ≤ M * (d : ℝ) ^ (-1 / 2 : ℝ) →
        gaussianSample d m {v | ¬QFBound (∑ k ∈ Finset.range (K + 1), β k • familyWrap v τ c k)
            ((d : ℝ) ^ e)} ≤ ENNReal.ofReal ((d : ℝ) ^ (-4 : ℝ)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = |κ| + 5 := ⟨_, rfl⟩
  obtain ⟨q,hq,-,hgap⟩ := exists_family_trace_order he
  have hL1 := eventually_combination_qf_failure_le (max (Δ + 1) 4) (max I 1) (E + 2) r q 2
    hq (A + 3 * κ) (B + 3) (L ^ 2 * M) (1 / 2) (-e) 4 hgap
  filter_upwards [hL1, Filter.eventually_ge_atTop 1] with d hL1 hd1
  intro m γ hcal hγ hγ1 K hK β hβ ι _ τ T c hadm hdeg hidx hsize hexc hroots hmass
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg hx1
  have hγ0 : 0 < γ := by linarith
  have hcomb := fun v : Fin m → Fin d → ℝ => sum_smul_familyWrap_eq_sum_orientedStem v τ c β K
  simp only [hcomb]
  simp only [neg_neg] at hL1
  refine hL1 m γ hcal hγ hγ1 (J := ι × (Fin (K + 1) × Bool))
    (fun j : ι × (Fin (K + 1) × Bool) => orientedStem (τ j.1) j.2.1 j.2.2)
    (fun j : ι × (Fin (K + 1) × Bool) => orientedStemTraversal (τ j.1) (T j.1) j.2.1 j.2.2)
    (fun j : ι × (Fin (K + 1) × Bool) => c j.1 * (β j.2.1 / 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro v
    rw [← hcomb v]
    show (∑ k ∈ Finset.range (K + 1), β k • familyWrap v τ c k)ᵀ =
      ∑ k ∈ Finset.range (K + 1), β k • familyWrap v τ c k
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_smul, (familyWrap_isSymm v τ c k).eq]
  · intro j _
    exact orientedStem_admissible (τ j.1) (hadm j.1) j.2.1 j.2.2
  · intro j x
    exact orientedStem_activeDegree_le (τ j.1) j.2.1 (hdeg j.1) j.2.2 x
  · intro j s t
    exact orientedStem_index_le (τ j.1) j.2.1 (hidx j.1) j.2.2 s t
  · intro j
    have hk : ((j.2.1 : ℕ) : ℝ) ≤ κ * Real.log d + 1 := by
      have : ((j.2.1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp j.2.1.isLt
      linarith
    exact orientedStem_size_le (τ j.1) hk (hsize j.1) j.2.2
  · intro j
    exact (orientedStemTraversal_exceptionalCount_le (τ j.1) (T j.1) j.2.1 j.2.2).trans
      (Nat.add_le_add_right (hexc j.1) 2)
  · intro j
    exact (orientedStemTraversal_roots_card_le (τ j.1) (T j.1) j.2.1 j.2.2).trans (hroots j.1)
  · have hW0 : ∀ i, 0 ≤ shapeWeight d γ (τ i).toShape :=
      fun i => shapeWeight_nonneg d hγ0.le _
    have hX0 : 0 ≤ ∑ i, |c i| * shapeWeight d γ (τ i).toShape :=
      Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hW0 i)
    have hMX : 0 ≤ M * (d : ℝ) ^ (-1 / 2 : ℝ) := hX0.trans hmass
    have h1 := sum_shapeWeight_orientedStem_series_le (d := d) hγ0 (by linarith) τ c β K hβ
    have hKL : (K : ℝ) + 5 ≤ L * (Real.log d + 1) := by
      have h2 : κ * Real.log d ≤ |κ| * Real.log d :=
        mul_le_mul_of_nonneg_right (le_abs_self κ) hlog0
      have h3 : 0 ≤ |κ| := abs_nonneg κ
      rw [hL]
      nlinarith
    have h2 : ((K : ℝ) + 1) * ((K : ℝ) + 5) ≤ L ^ 2 * (Real.log d + 1) ^ 2 := by
      have h3 : ((K : ℝ) + 5) ^ 2 ≤ (L * (Real.log d + 1)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hKL 2
      rw [mul_pow] at h3
      linarith
    have hr : (d : ℝ) ^ (-(1 / 2 : ℝ)) = (d : ℝ) ^ (-1 / 2 : ℝ) := by rw [neg_div]
    rw [hr]
    refine h1.trans ?_
    calc ((K : ℝ) + 1) * ((K : ℝ) + 5) * ∑ i, |c i| * shapeWeight d γ (τ i).toShape
        ≤ ((K : ℝ) + 1) * ((K : ℝ) + 5) * (M * (d : ℝ) ^ (-1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hmass (by positivity)
      _ ≤ L ^ 2 * (Real.log d + 1) ^ 2 * (M * (d : ℝ) ^ (-1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 hMX
      _ = L ^ 2 * M * (Real.log d + 1) ^ 2 * (d : ℝ) ^ (-1 / 2 : ℝ) := by ring

/-! ### Non-rooted and rooted families -/

/-- **A non-rooted family (type (a)).** On the window, `(1 − Π) Y₀` and `𝓡 Y₀` of the family
sequence `Y = Σ_i c_i framedWrap(τ_i)` are polylogarithmic multiples of `d^e`, except with
probability `(K+3) d^(-5) + 2 d^(-4)`: two static quadratic-form events (`Z_K` and
`(1−γ)⁻¹ Z_K − W_K`) and `K + 3` Frobenius events (`C₀`, `E_{k+1}` for `k < K`, `Y_K`,
`Y_{K+1}`). -/
theorem eventually_freeFamily_failure_le_rate (Δ I E r : ℕ) (A B M κ : ℝ)
    (e : ℝ) (he : -(1/2) < e) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ K : ℕ, 8 * Real.log d ≤ K → (K : ℝ) ≤ κ * Real.log d →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (c : ι → ℝ),
        (∀ i, Admissible (τ i).toShape) →
        (∀ i t, (τ i).toShape.index t (τ i).toShape.left = 1 →
          (τ i).toShape.index t (τ i).toShape.right = 1 →
          ∃ u, u ≠ t ∧ ((τ i).toShape.index u (τ i).toShape.left ≠ 0 ∨
            (τ i).toShape.index u (τ i).toShape.right ≠ 0)) →
        (∀ i (π : Pattern (τ i).toShape) (b : Fin 4 → Bool), TermValid _ π b →
          (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (τ i).toShape π b)) →
        (∀ i (k : ℕ) (π : Pattern (FramedShape.stem (k + 1) (τ i)).toShape) (b : Fin 4 → Bool),
          TermValid _ π b → (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (FramedShape.stem (k + 1) (τ i)).toShape π b)) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s t, (τ i).toShape.index s t ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i, (T i).exceptionalCount ≤ E) → (∀ i, (T i).roots.card ≤ r) →
        ∑ i, |c i| * shapeWeight d γ (τ i).toShape ≤ M * (d : ℝ) ^ (-1 / 2 : ℝ) →
        gaussianSample d m {v | RemainingScaffold.OffdiagWindowGood γ v ∧
          ¬(QFBound (familyWrap v τ c 0 - offdiagInverseProjection v (familyWrap v τ c 0))
              (2101 * ((K : ℝ) + 3) ^ 2 * (d : ℝ) ^ e) ∧
            QFBound (offdiagReceiver v (familyWrap v τ c 0))
              (500001 * ((K : ℝ) + 3) ^ 3 * (d : ℝ) ^ e))} ≤
          ENNReal.ofReal (((K : ℝ) + 3) * (d : ℝ) ^ (-5 : ℝ) + 2 * (d : ℝ) ^ (-4 : ℝ)) := by
  filter_upwards [eventually_familyWrap_seedForcing_frob_failure_le Δ I E r A B M e he,
    eventually_familyWrap_mpForcing_frob_failure_le Δ I E r A B M κ e he,
    eventually_familyWrap_frob_failure_le Δ I E r A B M κ e he,
    eventually_familyWrap_series_qf_failure_le Δ I E r A B M κ e he] with d hC hE hT hS
  intro m γ hcal hγ hγ1 K hK8 hK ι _ τ T c hadm hroot hterm hstem hdeg hidx hsize hexc hroots
    hmass
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hρ0 : 0 ≤ (d : ℝ) ^ e := Real.rpow_nonneg hd0 _
  -- the static series `Z_K` and `(1 − γ)⁻¹ Z_K − W_K`, and their events
  have hinv : (1 - γ)⁻¹ ≤ 4 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hinv0 : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hβW : ∀ k ≤ K, |(1 - γ)⁻¹ * (-1 : ℝ) ^ k - ((k : ℝ) + 1) * (-1 : ℝ) ^ k| ≤ (K : ℝ) + 5 := by
    intro k hk
    have hkK : (k : ℝ) ≤ K := by exact_mod_cast hk
    have h1 : (1 - γ)⁻¹ * (-1 : ℝ) ^ k - ((k : ℝ) + 1) * (-1 : ℝ) ^ k =
        ((1 - γ)⁻¹ - ((k : ℝ) + 1)) * (-1 : ℝ) ^ k := by ring
    rw [h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_le]
    constructor <;> linarith
  have hWid : ∀ v : Fin m → Fin d → ℝ,
      (1 - γ)⁻¹ • alternatingSeries (familyWrap v τ c) K - weightedSeries (familyWrap v τ c) K =
        ∑ k ∈ Finset.range (K + 1),
          ((1 - γ)⁻¹ * (-1 : ℝ) ^ k - ((k : ℝ) + 1) * (-1 : ℝ) ^ k) • familyWrap v τ c k := by
    intro v
    simp only [alternatingSeries, weightedSeries]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, ← sub_smul]
  have hZm : gaussianSample d m {v | ¬QFBound (alternatingSeries (familyWrap v τ c) K)
      ((d : ℝ) ^ e)} ≤ ENNReal.ofReal ((d : ℝ) ^ (-4 : ℝ)) :=
    hS m γ hcal hγ hγ1 K hK (fun k => (-1 : ℝ) ^ k) (fun k _ => by rw [abs_neg_one_pow]; linarith)
      τ T c hadm hdeg hidx hsize hexc hroots hmass
  have hWm : gaussianSample d m {v | ¬QFBound (∑ k ∈ Finset.range (K + 1),
      ((1 - γ)⁻¹ * (-1 : ℝ) ^ k - ((k : ℝ) + 1) * (-1 : ℝ) ^ k) • familyWrap v τ c k)
      ((d : ℝ) ^ e)} ≤ ENNReal.ofReal ((d : ℝ) ^ (-4 : ℝ)) :=
    hS m γ hcal hγ hγ1 K hK (fun k => (1 - γ)⁻¹ * (-1 : ℝ) ^ k - ((k : ℝ) + 1) * (-1 : ℝ) ^ k)
      hβW τ T c hadm hdeg hidx hsize hexc hroots hmass
  have hZW := ((measure_union_le _ _).trans (add_le_add hZm hWm)).trans_eq
    (ENNReal.ofReal_add (Real.rpow_nonneg hd0 _) (Real.rpow_nonneg hd0 _)).symm
  rw [← two_mul] at hZW
  -- the union bound, then the deterministic type-(a) assembly off the bad events
  refine measure_le_of_events (gaussianSample d m)
    (F := fun k => {v | ¬frobInner (mpForcing v γ (familyWrap v τ c) k)
      (mpForcing v γ (familyWrap v τ c) k) ≤ ((d : ℝ) ^ e) ^ 2})
    (by positivity) (Real.rpow_nonneg hd0 _) ?_ hZW
    (hC m γ hcal hγ hγ1 τ T c hadm hroot hterm hdeg hidx hsize hexc hroots hmass)
    (fun k hk => hE m γ hcal hγ hγ1 K hK k hk τ T c hadm (fun i => hstem i k) hdeg hidx hsize
      hexc hroots hmass)
    (hT m γ hcal hγ hγ1 K hK8 (by linarith) τ T c hadm hdeg hidx hsize hexc hroots hmass)
    (hT m γ hcal hγ hγ1 (K + 1) (by push_cast; linarith) (by push_cast; linarith) τ T c hadm hdeg
      hidx hsize hexc hroots hmass)
  rintro v ⟨hW, hbad⟩ hZWv hCv hEv hT0v hT1v
  obtain ⟨hZv, hWv⟩ := not_or.mp hZWv
  obtain ⟨hA1, hA2⟩ := qfBound_typeA v hγ hγ1 hW (familyWrap v τ c) (familyWrap_isSymm v τ c)
    (familyWrap_offDiag v τ c) K hρ0 (not_not.mp hCv) (fun k hk => not_not.mp (hEv k hk))
    (not_not.mp hT0v) (not_not.mp hT1v)
  have hK3 : (1 : ℝ) ≤ (K : ℝ) + 3 := by linarith
  have hc1 : |1 - γ| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  refine hbad ⟨?_, ?_⟩
  · have h := hA1.add ((not_not.mp hZv).smul (1 - γ))
    rw [sub_add_cancel] at h
    refine h.mono ?_
    have h1 : |1 - γ| * (d : ℝ) ^ e ≤ ((K : ℝ) + 3) ^ 2 * (d : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (hc1.trans (one_le_pow₀ hK3)) hρ0
    linarith
  · have hWv' : QFBound ((1 - γ)⁻¹ • alternatingSeries (familyWrap v τ c) K -
        weightedSeries (familyWrap v τ c) K) ((d : ℝ) ^ e) := by
      rw [hWid v]
      exact not_not.mp hWv
    have h := hA2.add hWv'
    rw [sub_add_cancel] at h
    refine h.mono ?_
    have h1 : (d : ℝ) ^ e ≤ ((K : ℝ) + 3) ^ 3 * (d : ℝ) ^ e :=
      le_mul_of_one_le_left hρ0 (one_le_pow₀ hK3)
    linarith

/-- The original quarter-power radius as a specialization of the trace-order estimate. -/
theorem eventually_freeFamily_failure_le (Δ I E r : ℕ) (A B M κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ K : ℕ, 8 * Real.log d ≤ K → (K : ℝ) ≤ κ * Real.log d →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (c : ι → ℝ),
        (∀ i, Admissible (τ i).toShape) →
        (∀ i t, (τ i).toShape.index t (τ i).toShape.left = 1 →
          (τ i).toShape.index t (τ i).toShape.right = 1 →
          ∃ u, u ≠ t ∧ ((τ i).toShape.index u (τ i).toShape.left ≠ 0 ∨
            (τ i).toShape.index u (τ i).toShape.right ≠ 0)) →
        (∀ i (π : Pattern (τ i).toShape) (b : Fin 4 → Bool), TermValid _ π b →
          (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (τ i).toShape π b)) →
        (∀ i (k : ℕ) (π : Pattern (FramedShape.stem (k + 1) (τ i)).toShape) (b : Fin 4 → Bool),
          TermValid _ π b → (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (FramedShape.stem (k + 1) (τ i)).toShape π b)) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s t, (τ i).toShape.index s t ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i, (T i).exceptionalCount ≤ E) → (∀ i, (T i).roots.card ≤ r) →
        ∑ i, |c i| * shapeWeight d γ (τ i).toShape ≤ M * (d : ℝ) ^ (-1 / 2 : ℝ) →
        gaussianSample d m {v | RemainingScaffold.OffdiagWindowGood γ v ∧
          ¬(QFBound (familyWrap v τ c 0 - offdiagInverseProjection v (familyWrap v τ c 0))
              (2101 * ((K : ℝ) + 3) ^ 2 * (d : ℝ) ^ (-1 / 4 : ℝ)) ∧
            QFBound (offdiagReceiver v (familyWrap v τ c 0))
              (500001 * ((K : ℝ) + 3) ^ 3 * (d : ℝ) ^ (-1 / 4 : ℝ)))} ≤
          ENNReal.ofReal (((K : ℝ) + 3) * (d : ℝ) ^ (-5 : ℝ) + 2 * (d : ℝ) ^ (-4 : ℝ)) :=
  eventually_freeFamily_failure_le_rate Δ I E r A B M κ (-1/4) (by norm_num)

/-- **A rooted family (type (b)).** If every member `τ_i` is rooted at a square `t_i` without an
inner pair, then on the window `(1 − Π) Y₀` and `𝓡 Y₀` are polylogarithmic multiples of `d^e`,
except with probability `(K+3) d^(-5) + d^(-4)`: one static quadratic-form event (`Z_K`) and `K + 3`
Frobenius events (`F₀`, `E_{k+1}` for `k < K`, `Y_K`, `Y_{K+1}`). -/
theorem eventually_rootedFamily_failure_le_rate (Δ I E r : ℕ) (A B M κ : ℝ)
    (e : ℝ) (he : -(1/2) < e) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ K : ℕ, 8 * Real.log d ≤ K → (K : ℝ) ≤ κ * Real.log d →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (c : ι → ℝ) (t : ∀ i, Fin (τ i).toShape.squares),
        (∀ i, Admissible (τ i).toShape) →
        (∀ i, (τ i).toShape.index (t i) (τ i).toShape.left = 1) →
        (∀ i, (τ i).toShape.index (t i) (τ i).toShape.right = 1) →
        (∀ i u, u ≠ t i → (τ i).toShape.index u (τ i).toShape.left = 0 ∧
          (τ i).toShape.index u (τ i).toShape.right = 0) →
        (∀ i, (∑ w, (τ i).toShape.index (t i) w) ≠ 4 ∨ ∃ w, 1 < (τ i).toShape.index (t i) w) →
        (∀ i (π : Pattern (τ i).toShape) (b : Fin 4 → Bool), TermValid _ π b →
          (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (τ i).toShape π b)) →
        (∀ i (k : ℕ) (π : Pattern (FramedShape.stem (k + 1) (τ i)).toShape) (b : Fin 4 → Bool),
          TermValid _ π b → (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (FramedShape.stem (k + 1) (τ i)).toShape π b)) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s t, (τ i).toShape.index s t ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i, (T i).exceptionalCount ≤ E) → (∀ i, (T i).roots.card ≤ r) →
        ∑ i, |c i| * shapeWeight d γ (τ i).toShape ≤ M * (d : ℝ) ^ (-1 / 2 : ℝ) →
        gaussianSample d m {v | RemainingScaffold.OffdiagWindowGood γ v ∧
          ¬(QFBound (familyWrap v τ c 0 - offdiagInverseProjection v (familyWrap v τ c 0))
              (2 * ((K : ℝ) + 3) * (d : ℝ) ^ e) ∧
            QFBound (offdiagReceiver v (familyWrap v τ c 0))
              (2101 * ((K : ℝ) + 3) ^ 2 * (d : ℝ) ^ e))} ≤
          ENNReal.ofReal (((K : ℝ) + 3) * (d : ℝ) ^ (-5 : ℝ) + (d : ℝ) ^ (-4 : ℝ)) := by
  filter_upwards [eventually_familyWrap_mpResidual_frob_failure_le Δ I E r A B M e he,
    eventually_familyWrap_mpForcing_frob_failure_le Δ I E r A B M κ e he,
    eventually_familyWrap_frob_failure_le Δ I E r A B M κ e he,
    eventually_familyWrap_series_qf_failure_le Δ I E r A B M κ e he] with d hF hE hT hS
  intro m γ hcal hγ hγ1 K hK8 hK ι _ τ T c t hadm hL hR hu hinner hterm hstem hdeg hidx hsize
    hexc hroots hmass
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hρ0 : 0 ≤ (d : ℝ) ^ e := Real.rpow_nonneg hd0 _
  have hZm : gaussianSample d m {v | ¬QFBound (alternatingSeries (familyWrap v τ c) K)
      ((d : ℝ) ^ e)} ≤ ENNReal.ofReal ((d : ℝ) ^ (-4 : ℝ)) :=
    hS m γ hcal hγ hγ1 K hK (fun k => (-1 : ℝ) ^ k) (fun k _ => by rw [abs_neg_one_pow]; linarith)
      τ T c hadm hdeg hidx hsize hexc hroots hmass
  -- the union bound, then the deterministic type-(b) assembly off the bad events
  refine measure_le_of_events (gaussianSample d m)
    (F := fun k => {v | ¬frobInner (mpForcing v γ (familyWrap v τ c) k)
      (mpForcing v γ (familyWrap v τ c) k) ≤ ((d : ℝ) ^ e) ^ 2})
    (Real.rpow_nonneg hd0 _) (Real.rpow_nonneg hd0 _) ?_ hZm
    (hF m γ hcal hγ hγ1 τ T c t hadm hL hR hu hinner hterm hdeg hidx hsize hexc hroots hmass)
    (fun k hk => hE m γ hcal hγ hγ1 K hK k hk τ T c hadm (fun i => hstem i k) hdeg hidx hsize
      hexc hroots hmass)
    (hT m γ hcal hγ hγ1 K hK8 (by linarith) τ T c hadm hdeg hidx hsize hexc hroots hmass)
    (hT m γ hcal hγ hγ1 (K + 1) (by push_cast; linarith) (by push_cast; linarith) τ T c hadm hdeg
      hidx hsize hexc hroots hmass)
  rintro v ⟨hW, hbad⟩ hZv hCv hEv hT0v hT1v
  obtain ⟨h1, h2⟩ := qfBound_typeB v hγ hγ1 hW (familyWrap v τ c) (familyWrap_isSymm v τ c)
    (familyWrap_offDiag v τ c) K hρ0 (not_not.mp hCv) (fun k hk => not_not.mp (hEv k hk))
    (not_not.mp hT0v) (not_not.mp hT1v)
  refine hbad ⟨h1, ?_⟩
  have h3 := h2.add (not_not.mp hZv)
  rw [sub_add_cancel] at h3
  refine h3.mono ?_
  have hK3 : (1 : ℝ) ≤ ((K : ℝ) + 3) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hK3 hρ0]

/-- The original quarter-power radius as a specialization of the trace-order estimate. -/
theorem eventually_rootedFamily_failure_le (Δ I E r : ℕ) (A B M κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ K : ℕ, 8 * Real.log d ≤ K → (K : ℝ) ≤ κ * Real.log d →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (c : ι → ℝ) (t : ∀ i, Fin (τ i).toShape.squares),
        (∀ i, Admissible (τ i).toShape) →
        (∀ i, (τ i).toShape.index (t i) (τ i).toShape.left = 1) →
        (∀ i, (τ i).toShape.index (t i) (τ i).toShape.right = 1) →
        (∀ i u, u ≠ t i → (τ i).toShape.index u (τ i).toShape.left = 0 ∧
          (τ i).toShape.index u (τ i).toShape.right = 0) →
        (∀ i, (∑ w, (τ i).toShape.index (t i) w) ≠ 4 ∨ ∃ w, 1 < (τ i).toShape.index (t i) w) →
        (∀ i (π : Pattern (τ i).toShape) (b : Fin 4 → Bool), TermValid _ π b →
          (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (τ i).toShape π b)) →
        (∀ i (k : ℕ) (π : Pattern (FramedShape.stem (k + 1) (τ i)).toShape) (b : Fin 4 → Bool),
          TermValid _ π b → (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (FramedShape.stem (k + 1) (τ i)).toShape π b)) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s t, (τ i).toShape.index s t ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i, (T i).exceptionalCount ≤ E) → (∀ i, (T i).roots.card ≤ r) →
        ∑ i, |c i| * shapeWeight d γ (τ i).toShape ≤ M * (d : ℝ) ^ (-1 / 2 : ℝ) →
        gaussianSample d m {v | RemainingScaffold.OffdiagWindowGood γ v ∧
          ¬(QFBound (familyWrap v τ c 0 - offdiagInverseProjection v (familyWrap v τ c 0))
              (2 * ((K : ℝ) + 3) * (d : ℝ) ^ (-1 / 4 : ℝ)) ∧
            QFBound (offdiagReceiver v (familyWrap v τ c 0))
              (2101 * ((K : ℝ) + 3) ^ 2 * (d : ℝ) ^ (-1 / 4 : ℝ)))} ≤
          ENNReal.ofReal (((K : ℝ) + 3) * (d : ℝ) ^ (-5 : ℝ) + (d : ℝ) ^ (-4 : ℝ)) :=
  eventually_rootedFamily_failure_le_rate Δ I E r A B M κ (-1/4) (by norm_num)

end GeometricWord

end EllipsoidFitting.Graph
