import tighter.alptj51_consumers
import tighter.exact_upper44_uniform_conditional

/-!
# Bounded-rate ALPTJ Theorem 3.3 from the centered Theorem 5.1 (worker A16; conditional on `ALPTJ51c`)

* `ALPTJ33Boundedc R C c`: A04's `ALPTJ33Bounded R C c` for centered rows, i.e. the conclusion
  of ALPTJ Thm 3.3 at rates `ρ = √(m/n) log(eN/(m√(m/n))) ≤ R`.
* `alptj33Boundedc_of_51c : ALPTJ51c → ∀ R ≥ 0, ∃ C c > 0, ALPTJ33Boundedc R C c`, with
  `C = max 48 (9C₀²R + 3C₀ + 24)` and `c = 1/8`.

Proof: take `θ = min(ρ, 1/8)` and `c = K'√n`. Then `ℓ = log(2N/(θm))` satisfies `√(m/n) ℓ ≤ 3ρ`
and `ℓ ≥ L/8`. So `max(B², cB, 24θc²)/n ≤ (9C₀²R + 3C₀ + 24)(ψK+K')²ρ`, and the failure
probability is at most `48 e^{-K√m L/8}`. Finally apply `rip_of_bm` off the two norm events.
-/

open MeasureTheory ProbabilityTheory Real

namespace EllipsoidFitting.TighterWindow

/-- The conclusion of ALPTJ Thm 3.3 at rates `≤ R`, for centered rows. -/
def ALPTJ33Boundedc (R C c : ℝ) : Prop :=
  ∀ (n N m : ℕ) (ν : Fin N → Measure (Fin n → ℝ)) [∀ i, IsProbabilityMeasure (ν i)]
    (ψ θ K K' : ℝ), 1 ≤ m → m ≤ N → m ≤ n → 0 < θ → θ < 1 → 1 ≤ K → 1 ≤ K' →
    Real.sqrt ((m : ℝ) / n) * alptjLog n N m ≤ R →
    (∀ i k, ∫ x, x k ∂(ν i) = 0) →
    (∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ) →
    Measure.pi ν {X | ¬ RIPLe X m
        (C * (ψ * K + K') ^ 2 * (Real.sqrt ((m : ℝ) / n) * alptjLog n N m) + θ)} ≤
      ENNReal.ofReal (C * Real.exp (-(c * K * Real.sqrt m * alptjLog n N m))) +
      Measure.pi ν {X | ∃ i, K' * Real.sqrt n ≤ Real.sqrt (∑ k, X i k ^ 2)} +
      Measure.pi ν {X | ∃ i, θ ≤ |(∑ k, X i k ^ 2) / n - 1|}

/-! ## Scalar facts -/

theorem log_le_half_self {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h1
  have h2 := Real.sq_sqrt hx.le
  nlinarith [sq_nonneg (Real.sqrt x - 2)]

/-- The two bounds on `ℓ = log 2 + a - log θ` for `θ = min(sL, 1/8)`, `L = 1 + a - log s`. -/
theorem ell_bounds {s L a : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (ha : 0 ≤ a) (hL : L = 1 + a - Real.log s)
    (hL1 : 1 ≤ L) :
    s * (Real.log 2 + a - Real.log (min (s * L) (1 / 8))) ≤ 3 * (s * L) ∧
      L / 8 ≤ Real.log 2 + a - Real.log (min (s * L) (1 / 8)) ∧
      min (s * L) (1 / 8) ≤ s * L := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hls : Real.log s ≤ 0 := Real.log_nonpos hs0.le hs1
  have hLh := log_le_half_self (by linarith : (0 : ℝ) < L)
  have hL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  refine ⟨?_, ?_, min_le_left _ _⟩
  · rcases le_total (s * L) (1 / 8) with h | h
    · rw [min_eq_left h, Real.log_mul hs0.ne' (by linarith)]
      have : Real.log 2 + a - (Real.log s + Real.log L) ≤ L := by linarith
      nlinarith
    · rw [min_eq_right h, show (1 / 8 : ℝ) = 2⁻¹ ^ 3 by norm_num, Real.log_pow, Real.log_inv]
      have : Real.log 2 + a - (3 : ℕ) * -Real.log 2 ≤ 3 * L := by push_cast; linarith
      nlinarith
  · rcases le_total (s * L) (1 / 8) with h | h
    · rw [min_eq_left h, Real.log_mul hs0.ne' (by linarith)]
      linarith
    · rw [min_eq_right h, show (1 / 8 : ℝ) = 2⁻¹ ^ 3 by norm_num, Real.log_pow, Real.log_inv]
      -- `-log s ≤ log (8L) = 3 log 2 + log L`
      have h8 : 1 / (8 * L) ≤ s := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hlog : -Real.log s ≤ 3 * Real.log 2 + Real.log L := by
        have := Real.log_le_log (by positivity) h8
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by linarith),
          show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at this
        push_cast at this; linarith
      push_cast
      have : L ≤ 2 + 2 * a + 6 * Real.log 2 := by linarith
      linarith

/-- `(1 + 3 log m) e^{-2x'} ≤ 48 e^{-x}` when `x' ≥ x ≥ √m/8`. -/
theorem fail_le {m : ℕ} (hm : 1 ≤ m) {x x' : ℝ} (hx : Real.sqrt m ≤ 8 * x) (hxx : x ≤ x') :
    (1 + 3 * Real.log m) * Real.exp (-(2 * x')) ≤ 48 * Real.exp (-x) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm'
  have hsq : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
  have h1 : Real.log m ≤ 2 * Real.sqrt m := by
    have := Real.log_le_sub_one_of_pos hsq
    rw [Real.log_sqrt (by linarith)] at this; linarith
  have h2 : 1 + 3 * Real.log m ≤ 48 * Real.exp x := by
    have := Real.add_one_le_exp x; nlinarith
  have h3 : Real.exp (-(2 * x')) ≤ Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  calc (1 + 3 * Real.log m) * Real.exp (-(2 * x'))
      ≤ (48 * Real.exp x) * (Real.exp (-x) * Real.exp (-x)) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = 48 * Real.exp (-x) := by
        rw [← mul_assoc, mul_assoc 48, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- `log (e N/(m s)) = 1 + log(N/m) - log s`. -/
theorem alptjLog_eq {n N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (hmn : m ≤ n) :
    alptjLog n N m = 1 + Real.log ((N : ℝ) / m) - Real.log (Real.sqrt ((m : ℝ) / n)) := by
  unfold alptjLog
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN' : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le hm hmN
  have hn' : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hm hmn
  have hs : 0 < Real.sqrt ((m : ℝ) / n) := Real.sqrt_pos.mpr (by positivity)
  rw [show Real.exp 1 * N / (m * Real.sqrt ((m : ℝ) / n)) =
    Real.exp 1 * ((N : ℝ) / m) / Real.sqrt ((m : ℝ) / n) by field_simp,
    Real.log_div (by positivity) hs.ne', Real.log_mul (exp_pos 1).ne' (by positivity), Real.log_exp]

/-- The algebra of `max(B², cB, 24θc²) ≤ C' (x+K')² ρ n`, with `x = ψK`, `sn = √n`. -/
theorem max_bound_alg {C₀ R x K' ρ u θ sn : ℝ} (hC₀ : 0 < C₀) (hx : 0 ≤ x) (hK' : 1 ≤ K')
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hu0 : 0 ≤ u) (hu : u ≤ 3 * ρ) (hθ : θ ≤ ρ) (hsn : 0 ≤ sn) :
    max ((C₀ * x * sn * u) ^ 2) (max (K' * sn * (C₀ * x * sn * u)) (24 * θ * (K' * sn) ^ 2)) ≤
      (9 * C₀ ^ 2 * R + 3 * C₀ + 24) * (x + K') ^ 2 * ρ * sn ^ 2 := by
  have hR : 0 ≤ R := hρ.le.trans hρR
  have hK1 : x ^ 2 ≤ (x + K') ^ 2 := pow_le_pow_left₀ hx (by linarith) 2
  have hK2 : x * K' ≤ (x + K') ^ 2 := by
    have e : (x + K') ^ 2 = x * K' + (x ^ 2 + x * K' + K' ^ 2) := by ring
    have : 0 ≤ x ^ 2 + x * K' + K' ^ 2 := by positivity
    linarith
  have hK3 : K' ^ 2 ≤ (x + K') ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hu2 : u ^ 2 ≤ 9 * R * ρ := by
    have h1 := pow_le_pow_left₀ hu0 hu 2
    have h2 : (3 * ρ) ^ 2 ≤ 9 * R * ρ := by
      have := mul_le_mul_of_nonneg_left hρR (by positivity : (0 : ℝ) ≤ 9 * ρ)
      nlinarith
    linarith
  have hξ : 0 ≤ (x + K') ^ 2 * ρ * sn ^ 2 := by positivity
  refine max_le ?_ (max_le ?_ ?_)
  · have k1 : x ^ 2 * u ^ 2 ≤ (x + K') ^ 2 * (9 * R * ρ) :=
      mul_le_mul hK1 hu2 (sq_nonneg _) (by positivity)
    have k2 : C₀ ^ 2 * (x ^ 2 * u ^ 2) * sn ^ 2 ≤ C₀ ^ 2 * ((x + K') ^ 2 * (9 * R * ρ)) * sn ^ 2 := by
      gcongr
    have e1 : (C₀ * x * sn * u) ^ 2 = C₀ ^ 2 * (x ^ 2 * u ^ 2) * sn ^ 2 := by ring
    have e2 : (9 * C₀ ^ 2 * R + 3 * C₀ + 24) * (x + K') ^ 2 * ρ * sn ^ 2 =
        C₀ ^ 2 * ((x + K') ^ 2 * (9 * R * ρ)) * sn ^ 2 + (3 * C₀ + 24) * ((x + K') ^ 2 * ρ * sn ^ 2) := by
      ring
    have : 0 ≤ (3 * C₀ + 24) * ((x + K') ^ 2 * ρ * sn ^ 2) := by positivity
    rw [e1, e2]; linarith
  · have k1 : x * K' * u ≤ (x + K') ^ 2 * (3 * ρ) := mul_le_mul hK2 hu hu0 (by positivity)
    have k2 : C₀ * (x * K' * u) * sn ^ 2 ≤ C₀ * ((x + K') ^ 2 * (3 * ρ)) * sn ^ 2 := by gcongr
    have e1 : K' * sn * (C₀ * x * sn * u) = C₀ * (x * K' * u) * sn ^ 2 := by ring
    have e2 : (9 * C₀ ^ 2 * R + 3 * C₀ + 24) * (x + K') ^ 2 * ρ * sn ^ 2 =
        C₀ * ((x + K') ^ 2 * (3 * ρ)) * sn ^ 2 + (9 * C₀ ^ 2 * R + 24) * ((x + K') ^ 2 * ρ * sn ^ 2) := by
      ring
    have : 0 ≤ (9 * C₀ ^ 2 * R + 24) * ((x + K') ^ 2 * ρ * sn ^ 2) := by positivity
    rw [e1, e2]; linarith
  · have k1 : θ * K' ^ 2 ≤ ρ * (x + K') ^ 2 := mul_le_mul hθ hK3 (sq_nonneg _) hρ.le
    have k2 : 24 * (θ * K' ^ 2) * sn ^ 2 ≤ 24 * (ρ * (x + K') ^ 2) * sn ^ 2 := by gcongr
    have e1 : 24 * θ * (K' * sn) ^ 2 = 24 * (θ * K' ^ 2) * sn ^ 2 := by ring
    have e2 : (9 * C₀ ^ 2 * R + 3 * C₀ + 24) * (x + K') ^ 2 * ρ * sn ^ 2 =
        24 * (ρ * (x + K') ^ 2) * sn ^ 2 + (9 * C₀ ^ 2 * R + 3 * C₀) * ((x + K') ^ 2 * ρ * sn ^ 2) := by
      ring
    have : 0 ≤ (9 * C₀ ^ 2 * R + 3 * C₀) * ((x + K') ^ 2 * ρ * sn ^ 2) := by positivity
    rw [e1, e2]; linarith

/-! ## Step 1 -/

theorem alptj33Boundedc_of_51c (h : ALPTJ51c) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ALPTJ33Boundedc R C c := by
  obtain ⟨C₀, hC₀, hA⟩ := h
  set C := max 48 (9 * C₀ ^ 2 * R + 3 * C₀ + 24)
  refine ⟨C, 1 / 8, lt_of_lt_of_le (by norm_num) (le_max_left _ _), by norm_num, ?_⟩
  intro n N m ν _ ψ θ' K K' hm hmN hmn hθ' hθ'1 hK hK' hρR hcen hψ
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le hm hmN
  have hψ0 : 0 < ψ := by
    have := hψ ⟨0, by omega⟩ (Pi.single ⟨0, hn⟩ 1) (by
      rw [Finset.sum_eq_single ⟨0, hn⟩ (fun b _ hb => by simp [hb]) (by simp)]; simp)
    exact this.1
  set s := Real.sqrt ((m : ℝ) / n) with hs_def
  set L := alptjLog n N m with hL_def
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs1 : s ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one hn']; exact_mod_cast hmn
  have hL1 : 1 ≤ L := alptjLog_ge_one hm hmN hmn
  set a := Real.log ((N : ℝ) / m)
  have ha : 0 ≤ a := Real.log_nonneg (by rw [le_div_iff₀ hm']; simpa using (by exact_mod_cast hmN))
  have hLe : L = 1 + a - Real.log s := alptjLog_eq hm hmN hmn
  set ρ := s * L
  have hρ0 : 0 < ρ := by positivity
  set θ := min ρ (1 / 8)
  have hθ0 : 0 < θ := lt_min hρ0 (by norm_num)
  have hθ8 : θ ≤ 1 / 8 := min_le_right _ _
  set ℓ := Real.log (2 * N / (θ * m))
  have hℓe : ℓ = Real.log 2 + a - Real.log θ := by
    simp only [ℓ, a]
    rw [show (2 : ℝ) * N / (θ * m) = 2 * ((N : ℝ) / m) / θ by field_simp,
      Real.log_div (by positivity) hθ0.ne', Real.log_mul (by norm_num) (by positivity)]
  obtain ⟨hsℓ, hℓL, hθρ⟩ := ell_bounds hs0 hs1 ha hLe hL1
  rw [← hℓe] at hsℓ hℓL
  have hℓ0 : 0 < ℓ := by linarith
  -- the ALPTJ51c application
  set c := K' * Real.sqrt n
  have hc0 : 0 ≤ c := by positivity
  set B := C₀ * ψ * K * Real.sqrt m * ℓ
  set b := Real.sqrt (max (B ^ 2) (max (c * B) (24 * θ * c ^ 2)))
  have hfail := hA n N m ν ψ θ K hm hmN hθ0 (by linarith) hK hcen hψ c hc0
  -- deterministic: `b²/n ≤ C (ψK+K')² ρ`
  have hsm : Real.sqrt m = s * Real.sqrt n := by
    rw [hs_def, Real.sqrt_div' _ hn'.le, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn').ne']
  have hsn : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn'.le
  set u := s * ℓ
  have hu0 : 0 ≤ u := by positivity
  have hB : B = C₀ * ψ * K * Real.sqrt n * u := by simp only [B, u, hsm]; ring
  have hξ0 : 0 ≤ ψ * K := by positivity
  have hb2 : b ^ 2 / n ≤ C * (ψ * K + K') ^ 2 * ρ := by
    have hmax : 0 ≤ max (B ^ 2) (max (c * B) (24 * θ * c ^ 2)) :=
      le_max_of_le_left (sq_nonneg _)
    rw [Real.sq_sqrt hmax, div_le_iff₀ hn']
    have hC' : 9 * C₀ ^ 2 * R + 3 * C₀ + 24 ≤ C := le_max_right _ _
    have hal := max_bound_alg (x := ψ * K) (sn := Real.sqrt n) hC₀ hξ0 hK' hρ0 hρR hu0 hsℓ hθρ
      (Real.sqrt_nonneg _)
    rw [hsn] at hal
    have hB' : B = C₀ * (ψ * K) * Real.sqrt n * u := by rw [hB]; ring
    rw [hB']
    refine hal.trans ?_
    have hξ2 : 0 ≤ (ψ * K + K') ^ 2 * ρ * n := by positivity
    have := mul_le_mul_of_nonneg_right hC' hξ2
    calc (9 * C₀ ^ 2 * R + 3 * C₀ + 24) * (ψ * K + K') ^ 2 * ρ * n
        = (9 * C₀ ^ 2 * R + 3 * C₀ + 24) * ((ψ * K + K') ^ 2 * ρ * n) := by ring
      _ ≤ C * ((ψ * K + K') ^ 2 * ρ * n) := this
      _ = C * (ψ * K + K') ^ 2 * ρ * n := by ring
  -- the events
  have hsub : {X : Fin N → Fin n → ℝ | ¬ RIPLe X m (C * (ψ * K + K') ^ 2 * ρ + θ')} ⊆
      ({X | (∀ i, Real.sqrt (∑ k, X i k ^ 2) ≤ c) ∧ ¬ BmLe X m b} ∪
        {X | ∃ i, K' * Real.sqrt n ≤ Real.sqrt (∑ k, X i k ^ 2)}) ∪
        {X | ∃ i, θ' ≤ |(∑ k, X i k ^ 2) / n - 1|} := by
    intro X hX
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_and, not_not, not_exists,
      not_le] at hc
    obtain ⟨⟨h3, h1⟩, h2⟩ := hc
    have hBm := h3 fun i => (h1 i).le
    exact hX ((rip_of_bm hn hBm fun i => (h2 i).le).mono (by linarith))
  have hexp : (1 + 3 * Real.log m) * Real.exp (-(2 * K * Real.sqrt m * ℓ)) ≤
      C * Real.exp (-(1 / 8 * K * Real.sqrt m * L)) := by
    have h1 := fail_le hm (x := 1 / 8 * K * Real.sqrt m * L) (x' := K * Real.sqrt m * ℓ)
      (by
        have hKL : 1 ≤ K * L := one_le_mul_of_one_le_of_one_le hK hL1
        have := mul_le_mul_of_nonneg_left hKL (Real.sqrt_nonneg (m : ℝ))
        linarith)
      (by
        have := mul_le_mul_of_nonneg_left hℓL (by positivity : (0 : ℝ) ≤ K * Real.sqrt m)
        linarith)
    rw [show 2 * K * Real.sqrt m * ℓ = 2 * (K * Real.sqrt m * ℓ) by ring]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  calc Measure.pi ν {X | ¬ RIPLe X m (C * (ψ * K + K') ^ 2 * ρ + θ')}
      ≤ Measure.pi ν {X | (∀ i, Real.sqrt (∑ k, X i k ^ 2) ≤ c) ∧ ¬ BmLe X m b} +
        Measure.pi ν {X | ∃ i, K' * Real.sqrt n ≤ Real.sqrt (∑ k, X i k ^ 2)} +
        Measure.pi ν {X | ∃ i, θ' ≤ |(∑ k, X i k ^ 2) / n - 1|} :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ _ := by
        gcongr
        exact hfail.trans (ENNReal.ofReal_le_ofReal hexp)

end EllipsoidFitting.TighterWindow
