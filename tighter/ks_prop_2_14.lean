import tighter.ks_prop_2_14_selfconcordant

/-!
# KS Lemma 4.2 and Proposition 2.14 (38)–(39) (worker A05)

Koehler–Sohn (arXiv:2608.27372), Section 4.1. Continues `tighter.ks_prop_2_14_selfconcordant`
(Lemma 2.15).

* `dikin_feasible` : Dikin-ellipsoid feasibility (the part of Lemma 2.15 (ii) that gives
  `θ + u ∈ D`) in line form: on the open parameter set `S = {t | θ + t u ∈ D}` with barrier
  blow-up at the boundary of `S`, `‖u‖²_{B,θ} < 1` implies `[0, 1] ⊆ S`.
* `remainder_bound_of_norm_sq_le` : if `‖u‖²_B ≤ 3r²/(2nγ)` and `‖u‖_B ≤ 1/2`, the barrier
  remainder satisfies `γ |R| ≤ 2 |r|³ γ^{-1/2} n^{-3/2}`.
* `lemma_4_2_hat`, `lemma_4_2_loo` : KS Lemma 4.2 in line form, for `û` (the quadratic
  minimizer; inputs `γ ‖û‖² ≤ r²/(4n)`) and for `uᵢ` (the inserted minimizer; input
  `γ D_B ≤ r²/(2n)`), with `n₀ = 64`.
* `abs_sub_le_of_sandwich` and `prop_2_14_39_pointwise` : the two-competitor sandwich and the
  pointwise form of (39), `|Δ - r²/(2(n+ℓ))| ≤ 2 (1 + 2 r⁴) γ^{-1/2} n^{-3/2}`.
* `prop_2_14_39` : (39) under a probability law of the inserted row.
* `prop_2_14_38` : (38) from (F1), `E (b - ⟨Z, θ⟩)⁴ ≤ 8 max(1, K⁴) (b² + λ‖θ‖²)²`.
-/

open Real Set Filter Topology MeasureTheory

namespace EllipsoidFitting.TighterWindow.KS214

/-! ## Dikin feasibility along a line -/

section Dikin

variable {φ φ1 φ2 φ3 : ℝ → ℝ} {S : Set ℝ}

/-- Quadratic upper bound from a bounded second derivative on `[0, t]`. -/
theorem le_quadratic_of_second_le {t K : ℝ} (hd1 : ∀ s ∈ Icc 0 t, HasDerivAt φ (φ1 s) s)
    (hd2 : ∀ s ∈ Icc 0 t, HasDerivAt φ1 (φ2 s) s) (hK : ∀ s ∈ Icc 0 t, φ2 s ≤ K) (ht : 0 ≤ t) :
    φ t ≤ φ 0 + φ1 0 * t + K * t ^ 2 / 2 := by
  let ψ : ℝ → ℝ := fun s => φ 0 + φ1 0 * s + K * s ^ 2 / 2 - φ s
  let ψ1 : ℝ → ℝ := fun s => φ1 0 + K * s - φ1 s
  have h1 : ∀ s ∈ Icc 0 t, HasDerivAt ψ (ψ1 s) s := by
    intro s hs
    have hq : HasDerivAt (fun s : ℝ => K * s ^ 2 / 2) (K * s) s := by
      have := ((hasDerivAt_pow 2 s).const_mul K).div_const 2
      convert this using 1; push_cast; ring
    have hlin : HasDerivAt (fun s : ℝ => φ1 0 * s) (φ1 0) s := by
      simpa using (hasDerivAt_id s).const_mul (φ1 0)
    exact (((hlin.const_add (φ 0)).add hq).sub (hd1 s hs)).congr_deriv (by simp [ψ1])
  have h2 : ∀ s ∈ Icc 0 t, HasDerivAt ψ1 (K - φ2 s) s := by
    intro s hs
    have hlin : HasDerivAt (fun s : ℝ => K * s) K s := by simpa using (hasDerivAt_id s).const_mul K
    exact ((hlin.const_add (φ1 0)).sub (hd2 s hs))
  have := nonneg_of_second_deriv_nonneg h1 h2 (by simp [ψ]) (by simp [ψ1])
    (fun s hs => sub_nonneg.mpr (hK s hs)) (right_mem_Icc.mpr ht)
  simp only [ψ] at this
  linarith

/-- **Dikin feasibility.** If `φ = B(θ + t u)` on the open set `S ∋ 0` of feasible `t`, `B`
blows up at the boundary of `S`, and `φ2 0 = ‖u‖²_{B,θ} < 1`, then `[0, 1] ⊆ S`. -/
theorem dikin_feasible (hS : IsOpen S) (h0 : (0 : ℝ) ∈ S)
    (hd1 : ∀ t ∈ S, HasDerivAt φ (φ1 t) t) (hd2 : ∀ t ∈ S, HasDerivAt φ1 (φ2 t) t)
    (hd3 : ∀ t ∈ S, HasDerivAt φ2 (φ3 t) t) (hg0 : ∀ t ∈ S, 0 ≤ φ2 t)
    (hsc : ∀ t ∈ S, |φ3 t| ≤ 2 * (φ2 t * √(φ2 t)))
    (hblow : ∀ t₀ : ℝ, 0 < t₀ → Ico 0 t₀ ⊆ S → t₀ ∉ S → Tendsto φ (𝓝[<] t₀) atTop)
    (hr : φ2 0 < 1) : Icc 0 1 ⊆ S := by
  by_contra hsub
  set T := Icc (0 : ℝ) 1 \ S with hT
  have hTne : T.Nonempty := by
    rw [Set.not_subset] at hsub
    obtain ⟨t, ht, hts⟩ := hsub
    exact ⟨t, ht, hts⟩
  have hTcl : IsClosed T := isClosed_Icc.sdiff hS
  have hTbdd : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  set t₀ := sInf T with ht₀
  have ht₀T : t₀ ∈ T := hTcl.csInf_mem hTne hTbdd
  have ht₀pos : 0 < t₀ := by
    rcases ht₀T.1.1.eq_or_lt with h | h
    · exact absurd (h ▸ h0) ht₀T.2
    · exact h
  have hIco : Ico 0 t₀ ⊆ S := by
    intro s hs
    by_contra hsS
    have : s ∈ T := ⟨⟨hs.1, (hs.2.le.trans ht₀T.1.2)⟩, hsS⟩
    exact absurd (csInf_le hTbdd this) (not_le.mpr hs.2)
  -- a uniform bound on `φ2` on `[0, t₀)`
  set ε := (1 - φ2 0) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  set ρ := √(φ2 0 + ε) with hρ
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.sqrt_lt' one_pos]; rw [hε]; nlinarith
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (by linarith [hg0 0 h0])
  set K := ρ ^ 2 / (1 - ρ) ^ 2 with hK
  have hbound : ∀ t ∈ Ico 0 t₀, φ t ≤ φ 0 + φ1 0 * t + K * t ^ 2 / 2 := by
    intro t ht
    have hsubt : Icc 0 t ⊆ S := fun s hs => hIco ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    refine le_quadratic_of_second_le (fun s hs => hd1 s (hsubt hs)) (fun s hs => hd2 s (hsubt hs))
      (fun s hs => ?_) ht.1
    have hs1 : s ≤ 1 := hs.2.trans (ht.2.le.trans ht₀T.1.2)
    have hsρ : s * ρ < 1 := by nlinarith [hs.1]
    have := sc_upper_pointwise (a := t) (fun x hx => hd3 x (hsubt hx)) (fun x hx => hg0 x (hsubt hx))
      (fun x hx => hsc x (hsubt hx)) hεpos hs hsρ
    rw [← hρ] at this
    have hd : 1 - ρ ≤ 1 - s * ρ := by nlinarith [hs.1]
    have : ρ ^ 2 / (1 - s * ρ) ^ 2 ≤ K := by
      rw [hK]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by nlinarith) (pow_le_pow_left₀ (by linarith) hd 2)
    linarith
  have hM : ∀ t ∈ Ico 0 t₀, φ t ≤ |φ 0| + |φ1 0| + K := by
    intro t ht
    have ht1 : t ≤ 1 := (ht.2.le.trans ht₀T.1.2)
    have hK0 : 0 ≤ K := by positivity
    have := hbound t ht
    have h1 : φ1 0 * t ≤ |φ1 0| := by
      calc φ1 0 * t ≤ |φ1 0 * t| := le_abs_self _
        _ = |φ1 0| * t := by rw [abs_mul, abs_of_nonneg ht.1]
        _ ≤ |φ1 0| := by nlinarith [abs_nonneg (φ1 0)]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1]
    have h2 : K * t ^ 2 / 2 ≤ K := by nlinarith [mul_le_mul_of_nonneg_left ht2 hK0]
    linarith [le_abs_self (φ 0)]
  have htend := hblow t₀ ht₀pos hIco ht₀T.2
  have hev := htend.eventually_gt_atTop (|φ 0| + |φ1 0| + K)
  have hmem : ∀ᶠ t in 𝓝[<] t₀, t ∈ Ico 0 t₀ := by
    have : Ioo 0 t₀ ∈ 𝓝[<] t₀ := Ioo_mem_nhdsLT ht₀pos
    filter_upwards [this] with t ht using ⟨ht.1.le, ht.2⟩
  obtain ⟨t, h1, h2⟩ := (hev.and hmem).exists
  linarith [hM t h2]

end Dikin

/-! ## Lemma 4.2 -/

/-- Remainder bound: if `0 ≤ N ≤ 3 r²/(2nγ)`, then `γ (2/3) N^{3/2} ≤ 2 |r|³/(√γ n √n)`. -/
theorem remainder_bound_of_norm_sq_le {n γ r N : ℝ} (hn : 0 < n) (hγ : 0 < γ) (_hN0 : 0 ≤ N)
    (hN : N ≤ 3 * r ^ 2 / (2 * n * γ)) :
    γ * (2 / 3 * (√N) ^ 3) ≤ 2 * |r| ^ 3 / (√γ * n * √n) := by
  set X := √(3 / 2) * |r| / (√n * √γ) with hX
  have hsn : 0 < √n := Real.sqrt_pos.mpr hn
  have hsg : 0 < √γ := Real.sqrt_pos.mpr hγ
  have hX0 : 0 ≤ X := by positivity
  have hXX : X ^ 2 = 3 * r ^ 2 / (2 * n * γ) := by
    rw [hX, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hn.le,
      Real.sq_sqrt hγ.le, sq_abs]
    field_simp
  have hA : √N ≤ X := by
    rw [← Real.sqrt_sq hX0]; exact Real.sqrt_le_sqrt (by rw [hXX]; exact hN)
  have hA3 : (√N) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA 3
  have hc : √(3 / 2 : ℝ) ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hval : γ * (2 / 3 * X ^ 3) = 2 / 3 * (√(3 / 2)) ^ 3 * |r| ^ 3 / (√γ * n * √n) := by
    rw [hX]
    have hgg : γ = √γ ^ 2 := (Real.sq_sqrt hγ.le).symm
    have hnn : n = √n ^ 2 := (Real.sq_sqrt hn.le).symm
    rw [hgg, hnn]
    field_simp
    simp only [Real.sqrt_sq hsn.le, Real.sqrt_sq hsg.le]
    ring
  have hcube : 2 / 3 * (√(3 / 2 : ℝ)) ^ 3 ≤ 2 := by
    have h0 : (0 : ℝ) ≤ √(3 / 2) := Real.sqrt_nonneg _
    have hsq : (√(3 / 2 : ℝ)) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  calc γ * (2 / 3 * (√N) ^ 3) ≤ γ * (2 / 3 * X ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ hγ.le; linarith
    _ = 2 / 3 * (√(3 / 2)) ^ 3 * |r| ^ 3 / (√γ * n * √n) := hval
    _ ≤ 2 * |r| ^ 3 / (√γ * n * √n) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hcube (by positivity)

/-- Smallness: `r⁴ ≤ nγ`, `nγ ≥ 64` give `r²/(nγ) ≤ 1/8`. -/
theorem small_of_r_le {n γ r : ℝ} (hnγ : 64 ≤ n * γ) (hr : r ^ 4 ≤ n * γ) :
    r ^ 2 / (n * γ) ≤ 1 / 8 := by
  have hpos : 0 < n * γ := by linarith
  rw [div_le_iff₀ hpos]
  have h1 : r ^ 2 ≤ √(n * γ) := by
    rw [Real.le_sqrt (sq_nonneg _) hpos.le]; nlinarith
  have h2 : 8 ≤ √(n * γ) := by
    rw [Real.le_sqrt (by norm_num) hpos.le]; linarith
  have h3 : √(n * γ) * √(n * γ) = n * γ := Real.mul_self_sqrt hpos.le
  nlinarith

section Lemma42

variable {φ φ1 φ2 φ3 : ℝ → ℝ} {n γ r : ℝ}

/-- **KS Lemma 4.2 for `ûᵢ`.** Line data of `B(θ⁽ⁱ⁾ + t ûᵢ^θ)` on the open feasible parameter
set `S`; `γ ‖û‖²_B ≤ r²/(4n)` (from (63) and `⟨û, Hû⟩ = ℓ r²/(n+ℓ)² ≤ r²/(4n)`). If `nγ ≥ 64`
and `r⁴ ≤ nγ`, then `û` is feasible, `‖û‖²_B ≤ r²/(4nγ)` and `γ |R(û)| ≤ 2|r|³/(√γ n √n)`. -/
theorem lemma_4_2_hat {S : Set ℝ} (hn : 0 < n) (hγ : 0 < γ) (hnγ : 64 ≤ n * γ)
    (hr : r ^ 4 ≤ n * γ) (hS : IsOpen S) (h0 : (0 : ℝ) ∈ S)
    (hd1 : ∀ t ∈ S, HasDerivAt φ (φ1 t) t) (hd2 : ∀ t ∈ S, HasDerivAt φ1 (φ2 t) t)
    (hd3 : ∀ t ∈ S, HasDerivAt φ2 (φ3 t) t) (hg0 : ∀ t ∈ S, 0 ≤ φ2 t)
    (hsc : ∀ t ∈ S, |φ3 t| ≤ 2 * (φ2 t * √(φ2 t)))
    (hblow : ∀ t₀ : ℝ, 0 < t₀ → Ico 0 t₀ ⊆ S → t₀ ∉ S → Tendsto φ (𝓝[<] t₀) atTop)
    (hquad : γ * φ2 0 ≤ r ^ 2 / (4 * n)) :
    Icc 0 1 ⊆ S ∧ φ2 0 ≤ r ^ 2 / (4 * n * γ) ∧
      γ * |φ 1 - φ 0 - φ1 0 - φ2 0 / 2| ≤ 2 * |r| ^ 3 / (√γ * n * √n) := by
  have hN : φ2 0 ≤ r ^ 2 / (4 * n * γ) := by
    rw [le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 4 * n)).mp hquad
    nlinarith
  have hsmall := small_of_r_le hnγ hr
  have hN8 : φ2 0 ≤ 1 / 32 := by
    refine hN.trans ?_
    rw [show r ^ 2 / (4 * n * γ) = (r ^ 2 / (n * γ)) / 4 by field_simp]
    linarith
  have hfeas := dikin_feasible hS h0 hd1 hd2 hd3 hg0 hsc hblow (by linarith)
  refine ⟨hfeas, hN, ?_⟩
  have hr12 : √(φ2 0) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have h215 := lemma_2_15_ii (fun t ht => hd1 t (hfeas ht)) (fun t ht => hd2 t (hfeas ht))
    (fun t ht => hd3 t (hfeas ht)) (fun t ht => hg0 t (hfeas ht)) (fun t ht => hsc t (hfeas ht))
    hr12
  have hg00 := hg0 0 h0
  have hrem := remainder_bound_of_norm_sq_le hn hγ hg00
    (hN.trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg r]))
  calc γ * |φ 1 - φ 0 - φ1 0 - φ2 0 / 2| ≤ γ * (2 / 3 * (√(φ2 0)) ^ 3) :=
        mul_le_mul_of_nonneg_left h215 hγ.le
    _ ≤ _ := hrem

/-- **KS Lemma 4.2 for `uᵢ`.** Line data of `B(θ⁽ⁱ⁾ + t uᵢ^θ)` on `[0, 1]` (feasible since
`θᵢ(z) ∈ D`); `γ D_B(θ⁽ⁱ⁾ + uᵢ^θ, θ⁽ⁱ⁾) ≤ r²/(2n)` (Bregman additivity and optimality). If
`nγ ≥ 64` and `r⁴ ≤ nγ`, then `‖uᵢ‖²_B ≤ 3r²/(2nγ)` and `γ |R(uᵢ)| ≤ 2|r|³/(√γ n √n)`. -/
theorem lemma_4_2_loo (hn : 0 < n) (hγ : 0 < γ) (hnγ : 64 ≤ n * γ) (hr : r ^ 4 ≤ n * γ)
    (hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ1 t) t)
    (hd2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ1 (φ2 t) t)
    (hd3 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ2 (φ3 t) t)
    (hg0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ2 t)
    (hsc : ∀ t ∈ Icc (0 : ℝ) 1, |φ3 t| ≤ 2 * (φ2 t * √(φ2 t)))
    (hbreg : γ * (φ 1 - φ 0 - φ1 0) ≤ r ^ 2 / (2 * n)) :
    φ2 0 ≤ 3 * r ^ 2 / (2 * n * γ) ∧
      γ * |φ 1 - φ 0 - φ1 0 - φ2 0 / 2| ≤ 2 * |r| ^ 3 / (√γ * n * √n) := by
  have hsmall := small_of_r_le hnγ hr
  have hD : φ 1 - φ 0 - φ1 0 ≤ r ^ 2 / (2 * n * γ) := by
    rw [le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * n)).mp hbreg
    nlinarith
  have hD16 : φ 1 - φ 0 - φ1 0 ≤ omega (1 / 2) := by
    refine hD.trans ?_
    have h12 := omega_ge_sq_div_three (by norm_num : (0:ℝ) ≤ 1 / 2) (le_refl _)
    rw [show r ^ 2 / (2 * n * γ) = (r ^ 2 / (n * γ)) / 2 by field_simp]
    linarith
  obtain ⟨hr12, hlow⟩ := lemma_2_15_i hd1 hd2 hd3 hg0 hsc hD16
  have hg00 := hg0 0 (left_mem_Icc.mpr zero_le_one)
  have hsq : (√(φ2 0)) ^ 2 = φ2 0 := Real.sq_sqrt hg00
  have hN : φ2 0 ≤ 3 * r ^ 2 / (2 * n * γ) := by
    rw [hsq] at hlow
    have : φ2 0 ≤ 3 * (r ^ 2 / (2 * n * γ)) := by linarith
    rwa [mul_div_assoc]
  refine ⟨hN, ?_⟩
  have h215 := lemma_2_15_ii hd1 hd2 hd3 hg0 hsc hr12
  calc γ * |φ 1 - φ 0 - φ1 0 - φ2 0 / 2| ≤ γ * (2 / 3 * (√(φ2 0)) ^ 3) :=
        mul_le_mul_of_nonneg_left h215 hγ.le
    _ ≤ _ := remainder_bound_of_norm_sq_le hn hγ hg00 hN

end Lemma42

/-! ## Proposition 2.14 (39) -/

/-- The two-competitor sandwich: `q + Rᵢ ≤ Δ ≤ q + R̂`, `|Rᵢ|, |R̂| ≤ E` give `|Δ - q| ≤ E`. -/
theorem abs_sub_le_of_sandwich {Δ q Ri Rh E : ℝ} (hlo : q + Ri ≤ Δ) (hhi : Δ ≤ q + Rh)
    (hRi : |Ri| ≤ E) (hRh : |Rh| ≤ E) : |Δ - q| ≤ E := by
  rw [abs_le] at hRi hRh ⊢; constructor <;> linarith

/-- The sandwich from the representation (40)–(42): if the insertion cost is the value
`Δ = Q(uᵢ) + R(uᵢ)` at the inserted minimizer, `Δ ≤ Q(û) + R(û)` (feasible competitor `û`),
and the quadratic part satisfies `Q(uᵢ) ≥ q`, `Q(û) = q` (`q = r²/(2(n+ℓ))`, KS (42)), then
`q + R(uᵢ) ≤ Δ ≤ q + R(û)`. -/
theorem sandwich_of_representation {Δ q Qi Qh Ri Rh : ℝ} (hΔ : Δ = Qi + Ri) (hcomp : Δ ≤ Qh + Rh)
    (hQi : q ≤ Qi) (hQh : Qh = q) : q + Ri ≤ Δ ∧ Δ ≤ q + Rh := by
  constructor <;> [linarith; (rw [← hQh]; exact hcomp)]

/-- **(39), pointwise.** If on `{r⁴ ≤ nγ}` the error is at most `2|r|³/(√γ n √n)`, and
always `Δ, q ∈ [0, r²/(2n)]`, then `|Δ - q| ≤ 2 (1 + 2 r⁴)/(√γ n √n)`. -/
theorem prop_2_14_39_pointwise {n γ r Δ q : ℝ} (hn : 0 < n) (hγ : 0 < γ)
    (hloc : r ^ 4 ≤ n * γ → |Δ - q| ≤ 2 * |r| ^ 3 / (√γ * n * √n))
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ r ^ 2 / (2 * n)) (hq0 : 0 ≤ q) (hq1 : q ≤ r ^ 2 / (2 * n)) :
    |Δ - q| ≤ 2 * (1 + 2 * r ^ 4) / (√γ * n * √n) := by
  have hsn : 0 < √n := Real.sqrt_pos.mpr hn
  have hsg : 0 < √γ := Real.sqrt_pos.mpr hγ
  have hden : 0 < √γ * n * √n := by positivity
  have hr3 : |r| ^ 3 ≤ 1 + r ^ 4 := by
    have ha := abs_nonneg r
    have h4 : r ^ 4 = |r| ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [h4]
    rcases le_total |r| 1 with h | h
    · have : |r| ^ 3 ≤ 1 := pow_le_one₀ ha h
      nlinarith [pow_nonneg ha 4]
    · have : |r| ^ 3 ≤ |r| ^ 4 := pow_le_pow_right₀ h (by norm_num)
      linarith
  by_cases hloc' : r ^ 4 ≤ n * γ
  · refine (hloc hloc').trans ?_
    apply div_le_div_of_nonneg_right _ hden.le
    nlinarith [pow_nonneg (abs_nonneg r) 3, sq_nonneg (r ^ 2)]
  · push Not at hloc'
    have hab : |Δ - q| ≤ r ^ 2 / (2 * n) := by
      rw [abs_le]; constructor <;> linarith
    refine hab.trans ?_
    -- `r²/(2n) ≤ r⁴/(2n √(nγ))` since `r² ≥ √(nγ)`, and `√(nγ) = √γ √n`
    have hsq : √(n * γ) = √n * √γ := Real.sqrt_mul hn.le γ
    have hr2 : √(n * γ) ≤ r ^ 2 := by
      rw [Real.sqrt_le_left (sq_nonneg _)]; nlinarith
    rw [div_le_div_iff₀ (by positivity) hden]
    have h1 : r ^ 2 * (√γ * n * √n) ≤ r ^ 2 * r ^ 2 * n := by
      have : √γ * √n ≤ r ^ 2 := by rw [mul_comm, ← hsq]; exact hr2
      calc r ^ 2 * (√γ * n * √n) = (r ^ 2 * n) * (√γ * √n) := by ring
        _ ≤ (r ^ 2 * n) * r ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
        _ = r ^ 2 * r ^ 2 * n := by ring
    have e : r ^ 2 * r ^ 2 = r ^ 4 := by ring
    nlinarith [sq_nonneg (r ^ 2)]

/-- **Proposition 2.14 (39)** (conditional on `F⁽ⁱ⁾`, as an integral over the law `ν` of the
inserted row): `∫ |Δ - r²/(2(n+ℓ))| dν ≤ 2 (1 + 2 ∫ r⁴ dν)/(√γ n √n)`. -/
theorem prop_2_14_39 {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {n γ : ℝ} {Δ q r : X → ℝ}
    (hint : Integrable (fun z => Δ z - q z) ν) (hr4 : Integrable (fun z => r z ^ 4) ν)
    (hpt : ∀ z, |Δ z - q z| ≤ 2 * (1 + 2 * r z ^ 4) / (√γ * n * √n)) :
    ∫ z, |Δ z - q z| ∂ν ≤ 2 * (1 + 2 * ∫ z, r z ^ 4 ∂ν) / (√γ * n * √n) := by
  have hrhs : Integrable (fun z => 2 * (1 + 2 * r z ^ 4) / (√γ * n * √n)) ν :=
    (((integrable_const 1).add (hr4.const_mul 2)).const_mul 2).div_const _
  refine (integral_mono hint.abs hrhs hpt).trans (le_of_eq ?_)
  rw [integral_div, integral_const_mul, integral_add (integrable_const 1) (hr4.const_mul 2),
    integral_const_mul, integral_const]
  simp

/-! ## Proposition 2.14 (38) -/

/-- **Proposition 2.14 (38)** from (F1): if `Y = ⟨Z, θ⟩` has `E Y⁴ ≤ K⁴ s²` with
`s = λ‖θ‖² ≥ 0`, then `E (b - Y)⁴ ≤ 8 max(1, K⁴) (b² + s)²`. -/
theorem prop_2_14_38 {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {Y : X → ℝ} (hY : AEStronglyMeasurable Y ν) (hY4 : Integrable (fun z => Y z ^ 4) ν)
    {K s b : ℝ} (hs : 0 ≤ s) (hF1 : ∫ z, Y z ^ 4 ∂ν ≤ K ^ 4 * s ^ 2) :
    ∫ z, (b - Y z) ^ 4 ∂ν ≤ 8 * max 1 (K ^ 4) * (b ^ 2 + s) ^ 2 := by
  have hpt : ∀ z, (b - Y z) ^ 4 ≤ 8 * b ^ 4 + 8 * Y z ^ 4 := fun z => by
    nlinarith [sq_nonneg (b + Y z), sq_nonneg (b - Y z), sq_nonneg (b ^ 2 - Y z ^ 2),
      sq_nonneg (b * Y z), sq_nonneg b, sq_nonneg (Y z)]
  have hbd : Integrable (fun z => 8 * b ^ 4 + 8 * Y z ^ 4) ν :=
    (integrable_const _).add (hY4.const_mul 8)
  have hmeas : AEStronglyMeasurable (fun z => (b - Y z) ^ 4) ν :=
    (continuous_pow 4).comp_aestronglyMeasurable (aestronglyMeasurable_const.sub hY)
  have hint : Integrable (fun z => (b - Y z) ^ 4) ν :=
    Integrable.mono' hbd hmeas (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt z)
  refine (integral_mono hint hbd hpt).trans ?_
  rw [integral_add (integrable_const _) (hY4.const_mul 8), integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul]
  have e8 : ∫ z, 8 * Y z ^ 4 ∂ν = 8 * ∫ z, Y z ^ 4 ∂ν := integral_const_mul _ _
  rw [e8]
  set M := max 1 (K ^ 4)
  have hK : K ^ 4 ≤ M := le_max_right _ _
  have h1 : (1 : ℝ) ≤ M := le_max_left _ _
  have hsum : b ^ 4 + s ^ 2 ≤ (b ^ 2 + s) ^ 2 := by nlinarith [sq_nonneg b]
  have hb : b ^ 4 ≤ M * b ^ 4 := le_mul_of_one_le_left (by positivity) h1
  have hs : K ^ 4 * s ^ 2 ≤ M * s ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg _)
  have hM0 : 0 ≤ M := by linarith
  have := mul_le_mul_of_nonneg_left hsum hM0
  nlinarith

end EllipsoidFitting.TighterWindow.KS214
