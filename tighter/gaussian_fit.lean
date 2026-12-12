import tighter.gaussian_scalars
import tighter.gaussian_spectral

/-!
# FIT_G: the well-conditioned Gaussian fit, deterministic part

Source: `geometric_and_exactification_inputs[FIT_G]` of the tighter-window handoff, i.e.
`slack_A_literature.proof.S1_gaussian_well_conditioned_fit_NEW` with the audit correction
(`slack_A_literature_AUDIT.first_invalid_step`: the width keeps the term `-4 s √d`).

Everything in this file is deterministic and unconditional:

1. `spectral_witness_bounds` (eigenvalue level) and `witness_mem_T` (matrix level): on the good
   event for a symmetric `Z` (eigenvalue bounds `|λᵢ| ≤ 3√d`, `|Tr Z| ≤ d`, `‖Z₊‖_F ≥ d/4`,
   `d/2 ≤ ‖Z‖_F ≤ 0.8 d`), the matrix `P_s = Q_s/‖Q_s‖_F`, `Q_s = Z₊ + s√d I`, lies in
   `T_κ = K_κ ∩ S_F ∩ {Tr ≥ √d/25}` with `κ = (3+s)/s` and satisfies the corrected pointwise bound
   `⟨Z, P_s⟩ ≥ ‖Z₊‖_F - s d - 4 s √d` (item (iii) of S1).
2. `T_subset_specBox`: `T_κ ⊆ B' = {I/(κ√d) ⪯ R ⪯ κ I/√d, Tr R ≥ √d/25, ‖R‖_F ≤ 1}`.
3. `rescale_specBox`: `R ∈ B'` ⇒ `R_G = d R / Tr R` has `Tr R_G = d`, spectrum in `[1/κ, 25κ]` and
   `‖R_G‖_F² ≤ 625 d`.
4. `fit_of_margin`: **FIT_G, deterministic core.** If for every nonzero `z` some `R ∈ T_κ` has
   `∑ zᵢ ⟨Γᵢ, R⟩ ≥ 0` (the conclusion of a positive Gordon min-max margin), then there is `R_G` with
   `Tr R_G = d`, `⟨Γᵢ, R_G⟩ = 0` for all `i`, `R_G ⪰ (f/49) I`, `R_G ⪯ (1225/f) I` and
   `‖R_G‖_F ≤ 25 √d`.

The probabilistic inputs (Gordon's min-max lower tail, the corrected width bound and the good-event
probability) are in `tighter/gaussian_fit_conditional.lean`.
-/

open Matrix

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d : ℕ}

/-! ## Eigenvalue-level estimates -/

theorem sum_sq_le_card_mul {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, x i) ^ 2 ≤ s.card * ∑ i ∈ s, x i ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) x
  simpa [Finset.sum_const, nsmul_eq_mul] using this

/-- **S1 (i)–(iii) at the eigenvalue level.** `r = √d`, `q = λ₊ + s r`, `N = ‖q‖₂`,
`a = ‖λ₊‖₂`. -/
theorem spectral_witness_bounds (lam : Fin d → ℝ) {s r : ℝ} (hr2 : r ^ 2 = d) (hr : 300 ≤ r)
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 5) (hop : ∀ i, |lam i| ≤ 3 * r)
    (htr : |∑ i, lam i| ≤ d) (hpos : (d : ℝ) ^ 2 / 16 ≤ ∑ i, max (lam i) 0 ^ 2)
    (hF1 : (d : ℝ) ^ 2 / 4 ≤ ∑ i, lam i ^ 2) (hF2 : ∑ i, lam i ^ 2 ≤ 16 / 25 * (d : ℝ) ^ 2) :
    let q : Fin d → ℝ := fun i => max (lam i) 0 + s * r
    let N := Real.sqrt (∑ i, q i ^ 2)
    let a := Real.sqrt (∑ i, max (lam i) 0 ^ 2)
    (∀ i, s * r ≤ q i ∧ q i ≤ (3 + s) * r) ∧ 0 < N ∧ N ≤ a + s * d ∧ N ≤ d ∧
      r / 25 ≤ (∑ i, q i) / N ∧ a - s * d - 4 * s * r ≤ (∑ i, lam i * q i) / N := by
  intro q N a
  have hr0 : 0 < r := by linarith
  have hd : (d : ℝ) = r ^ 2 := hr2.symm
  set P := ∑ i, max (lam i) 0 with hP
  set A2 := ∑ i, max (lam i) 0 ^ 2 with hA2
  have hA2nn : 0 ≤ A2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have ha2 : a ^ 2 = A2 := Real.sq_sqrt hA2nn
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  -- `∑ λ₊ ≤ r a`
  have hPnn : 0 ≤ P := Finset.sum_nonneg fun i _ => le_max_right _ _
  have hP2 : P ^ 2 ≤ d * A2 := by
    have := sum_sq_le_card_mul Finset.univ (fun i => max (lam i) 0)
    simpa using this
  have hPa : P ≤ r * a := by
    have : P ^ 2 ≤ (r * a) ^ 2 := by rw [mul_pow, ha2, hr2]; exact hP2
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) this
  -- `N² = a² + 2 s r P + s² d²`
  have hN2 : ∑ i, q i ^ 2 = A2 + 2 * (s * r) * P + s ^ 2 * d ^ 2 := by
    have e : ∀ i, q i ^ 2 = max (lam i) 0 ^ 2 + 2 * (s * r) * max (lam i) 0 + (s * r) ^ 2 := by
      intro i; simp only [q]; ring
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← hA2, ← hP]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hd]; ring
  have hNnn : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hNsq : N ^ 2 = ∑ i, q i ^ 2 := Real.sq_sqrt hNnn
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hdpos : (0 : ℝ) < d := by rw [hd]; positivity
  -- `N ≤ a + s d`
  have hNle : N ≤ a + s * d := by
    have : N ^ 2 ≤ (a + s * d) ^ 2 := by
      rw [hNsq, hN2]
      have h1 : 2 * (s * r) * P ≤ 2 * (s * r) * (r * a) :=
        mul_le_mul_of_nonneg_left hPa (by positivity)
      have h2 : 2 * (s * r) * (r * a) = 2 * s * d * a := by rw [hd]; ring
      have e : (a + s * d) ^ 2 = a ^ 2 + 2 * s * d * a + s ^ 2 * d ^ 2 := by ring
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) this
  -- `a ≤ 0.8 d`
  have hA2le : A2 ≤ ∑ i, lam i ^ 2 := by
    apply Finset.sum_le_sum; intro i _
    rcases le_total (lam i) 0 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (lam i)]
    · rw [max_eq_left h]
  have hale : a ≤ 4 / 5 * d := by
    have : a ^ 2 ≤ (4 / 5 * d) ^ 2 := by rw [ha2]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) this
  have hage : (d : ℝ) / 4 ≤ a := by
    have : ((d : ℝ) / 4) ^ 2 ≤ a ^ 2 := by rw [ha2]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero ha0 this
  have hNd : N ≤ d := by
    have : s * d ≤ 1 / 5 * d := mul_le_mul_of_nonneg_right hs1 hdpos.le
    linarith
  have hNpos : 0 < N := by
    apply Real.sqrt_pos.mpr
    rw [hN2]; have : 0 < s ^ 2 * (d : ℝ) ^ 2 := by positivity
    have : 0 ≤ 2 * (s * r) * P := by positivity
    linarith
  refine ⟨fun i => ⟨?_, ?_⟩, hNpos, hNle, hNd, ?_, ?_⟩
  · simp only [q]; linarith [le_max_right (lam i) 0]
  · simp only [q]
    have := hop i
    have : max (lam i) 0 ≤ 3 * r := max_le (le_trans (le_abs_self _) this) (by linarith)
    linarith
  · -- trace floor
    have habs : ∀ i, lam i ^ 2 ≤ 3 * r * |lam i| := by
      intro i; rw [← sq_abs]; nlinarith [abs_nonneg (lam i), hop i]
    have hS : (d : ℝ) ^ 2 / 4 ≤ 3 * r * ∑ i, |lam i| := by
      rw [Finset.mul_sum]; exact hF1.trans (Finset.sum_le_sum fun i _ => habs i)
    have hpp : ∀ i, max (lam i) 0 = (lam i + |lam i|) / 2 := by
      intro i; rcases le_total (lam i) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, abs_of_nonneg h]; ring
    have hPeq : P = ((∑ i, lam i) + ∑ i, |lam i|) / 2 := by
      rw [hP, Finset.sum_congr rfl (fun i _ => hpp i), ← Finset.sum_div, Finset.sum_add_distrib]
    have hlow : -(d : ℝ) ≤ ∑ i, lam i := (abs_le.mp htr).1
    have hsumq : P ≤ ∑ i, q i := by
      simp only [q, Finset.sum_add_distrib]
      have : 0 ≤ ∑ _i : Fin d, s * r := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    rw [le_div_iff₀ hNpos]
    -- `P ≥ r³/25 ≥ (r/25) N`
    have hS' : r ^ 3 / 12 ≤ ∑ i, |lam i| := by
      rw [hd] at hS
      have e : 3 * r * (r ^ 3 / 12) = (r ^ 2) ^ 2 / 4 := by ring
      have : 3 * r * (r ^ 3 / 12) ≤ 3 * r * ∑ i, |lam i| := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    have hP3 : r ^ 3 / 25 ≤ P := by
      rw [hPeq]; rw [hd] at hlow
      have h300 : 300 * r ^ 2 ≤ r * r ^ 2 := mul_le_mul_of_nonneg_right hr (sq_nonneg r)
      have e : r ^ 3 = r * r ^ 2 := by ring
      linarith
    have : r / 25 * N ≤ r / 25 * d := mul_le_mul_of_nonneg_left hNd (by positivity)
    rw [hd] at this
    have e : r / 25 * r ^ 2 = r ^ 3 / 25 := by ring
    linarith
  · -- corrected inner-product bound
    have hlq : ∑ i, lam i * q i = A2 + s * r * ∑ i, lam i := by
      simp only [q, mul_add, Finset.sum_add_distrib, hA2, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro i _
        rcases le_total (lam i) 0 with h | h
        · rw [max_eq_right h]; ring
        · rw [max_eq_left h]; ring
      · apply Finset.sum_congr rfl; intro i _; ring
    set c := s * r * d with hc
    have hc0 : 0 ≤ c := by positivity
    have hnum : A2 - c ≤ ∑ i, lam i * q i := by
      rw [hlq]
      have : -(d : ℝ) ≤ ∑ i, lam i := (abs_le.mp htr).1
      have h := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ s * r)
      have e : s * r * -(d : ℝ) = -c := by rw [hc]; ring
      linarith
    have hnum0 : 0 ≤ A2 - c := by
      rw [hc, hd]; rw [hd] at hpos
      have h1 : 300 * r ^ 3 ≤ r * r ^ 3 := mul_le_mul_of_nonneg_right hr (by positivity)
      have h2 : s * r ^ 3 ≤ 1 / 5 * r ^ 3 := mul_le_mul_of_nonneg_right hs1 (by positivity)
      have e1 : (r ^ 2) ^ 2 = r * r ^ 3 := by ring
      have e2 : s * r * r ^ 2 = s * r ^ 3 := by ring
      linarith
    have hapos : 0 < a := by linarith
    have step1 : (A2 - c) / (a + s * d) ≤ (∑ i, lam i * q i) / N := by
      calc (A2 - c) / (a + s * d) ≤ (A2 - c) / N :=
            div_le_div_of_nonneg_left hnum0 hNpos hNle
        _ ≤ _ := div_le_div_of_nonneg_right hnum hN0
    have step2 := div_ge_sub_sub hapos (by positivity : (0:ℝ) ≤ s * d) hc0
    rw [ha2] at step2
    have step3 : c / a ≤ 4 * s * r := by
      rw [div_le_iff₀ hapos, hc]
      rw [hd] at hage ⊢
      have h := mul_le_mul_of_nonneg_left hage (by positivity : (0:ℝ) ≤ 4 * s * r)
      have e : 4 * s * r * (r ^ 2 / 4) = s * r * r ^ 2 := by ring
      linarith
    linarith

/-! ## The target set `T_κ` and the spectral box -/

/-- `T_κ = K_κ ∩ S_F ∩ {Tr R ≥ √d/25}`: unit Frobenius norm, condition number at most `κ`
(witnessed by `m I ⪯ R ⪯ κ m I`, `m > 0`), and the trace floor. -/
def targetT (d : ℕ) (κ : ℝ) : Set (Mat d) :=
  {R | frobInner R R = 1 ∧ (∃ m : ℝ, 0 < m ∧ LoewnerLB R m ∧ LoewnerUB R (κ * m)) ∧
    Real.sqrt d / 25 ≤ R.trace}

/-- **`T_κ ⊆ B'`** (MW eq. (72)): every `R ∈ T_κ` has spectrum in `[1/(κ√d), κ/√d]`. -/
theorem T_subset_specBox (hd : 0 < d) {κ : ℝ} (hκ : 0 < κ) :
    targetT d κ ⊆ specBox d (1 / (κ * Real.sqrt d)) (κ / Real.sqrt d) (Real.sqrt d / 25) := by
  rintro R ⟨hF, ⟨m, hm, hLB, hUB⟩, htr⟩
  have hR := isHermitian_of_isSymm hLB.1
  set ρ := hR.eigenvalues
  have hρ1 : ∀ i, m ≤ ρ i := eigenvalues_ge_of_loewnerLB hR hLB
  have hρ2 : ∀ i, ρ i ≤ κ * m := eigenvalues_le_of_loewnerUB hR hUB
  have hsum : ∑ i, ρ i * ρ i = 1 := by
    rw [← frobInner_specMat hR, ← eq_specMat_eigenvalues hR, hF]
  have hr := Real.sqrt_pos.mpr (show (0:ℝ) < d by exact_mod_cast hd)
  have hr2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg _)
  -- `d m² ≤ 1 ≤ d (κ m)²`
  have h1 : (d : ℝ) * (m * m) ≤ 1 := by
    rw [← hsum]
    have : ∑ _i : Fin d, m * m ≤ ∑ i, ρ i * ρ i :=
      Finset.sum_le_sum fun i _ => mul_le_mul (hρ1 i) (hρ1 i) hm.le (hm.le.trans (hρ1 i))
    simpa using this
  have h2 : 1 ≤ (d : ℝ) * ((κ * m) * (κ * m)) := by
    rw [← hsum]
    have : ∑ i, ρ i * ρ i ≤ ∑ _i : Fin d, (κ * m) * (κ * m) :=
      Finset.sum_le_sum fun i _ => mul_le_mul (hρ2 i) (hρ2 i) (hm.le.trans (hρ1 i))
        (by positivity)
    simpa using this
  have hm_le : m ≤ 1 / Real.sqrt d := by
    have h3 : m ^ 2 ≤ (1 / Real.sqrt d) ^ 2 := by
      rw [div_pow, hr2, le_div_iff₀ (by exact_mod_cast hd)]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h3
  have hkm_ge : 1 / Real.sqrt d ≤ κ * m := by
    have h3 : (1 / Real.sqrt d) ^ 2 ≤ (κ * m) ^ 2 := by
      rw [div_pow, hr2, div_le_iff₀ (by exact_mod_cast hd)]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h3
  refine ⟨LoewnerLB.mono hLB ?_, hUB.mono ?_, htr, hF.le⟩
  · rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hr] at hkm_ge
    linarith [mul_comm κ m]
  · calc κ * m ≤ κ * (1 / Real.sqrt d) := mul_le_mul_of_nonneg_left hm_le hκ.le
      _ = κ / Real.sqrt d := by ring

/-- **Rescaling** `R_G = (d / Tr R) R` of a box element. -/
theorem rescale_specBox (hd : 0 < d) {κ : ℝ} (hκ : 0 < κ) {R : Mat d}
    (hR : R ∈ specBox d (1 / (κ * Real.sqrt d)) (κ / Real.sqrt d) (Real.sqrt d / 25)) :
    let RG := ((d : ℝ) / R.trace) • R
    RG.trace = d ∧ LoewnerLB RG (1 / κ) ∧ LoewnerUB RG (25 * κ) ∧
      frobInner RG RG ≤ 625 * d := by
  intro RG
  obtain ⟨hLB, hUB, htr, hF⟩ := hR
  have hr := Real.sqrt_pos.mpr (show (0:ℝ) < d by exact_mod_cast hd)
  have hr2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg _)
  set r := Real.sqrt d
  have htpos : 0 < R.trace := lt_of_lt_of_le (by positivity) htr
  have htle : R.trace ≤ r := by
    have := trace_le_sqrt_mul R
    have : Real.sqrt (frobInner R R) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hF
    nlinarith
  set c := (d : ℝ) / R.trace with hc
  have hc_ge : r ≤ c := by
    rw [hc, le_div_iff₀ htpos, ← hr2]; nlinarith
  have hc_le : c ≤ 25 * r := by
    rw [hc, div_le_iff₀ htpos, ← hr2]; nlinarith
  have hc0 : 0 ≤ c := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [RG, trace_smul, smul_eq_mul]; field_simp
  · refine LoewnerLB.mono (LoewnerLB.smul' hLB hc0) ?_
    rw [show c * (1 / (κ * r)) = c / r * (1 / κ) by field_simp]
    have : 1 ≤ c / r := by rw [le_div_iff₀ hr]; linarith
    have : 0 < 1 / κ := by positivity
    nlinarith
  · refine (hUB.smul' hc0).mono ?_
    rw [show c * (κ / r) = c / r * κ by field_simp]
    have : c / r ≤ 25 := by rw [div_le_iff₀ hr]; linarith
    nlinarith
  · simp only [RG]
    rw [frobInner_smul_smul]
    have hF0 := frobInner_self_nonneg R
    have : c ^ 2 ≤ 625 * d := by rw [← hr2]; nlinarith
    nlinarith

/-! ## Matrix-level witness `P_s` -/

/-- The witness `P_s = Q_s / ‖Q_s‖_F` with `Q_s = Z₊ + s√d I`, built from the spectral data. -/
noncomputable def witnessP {Z : Mat d} (hZ : Z.IsHermitian) (s : ℝ) : Mat d :=
  let q : Fin d → ℝ := fun i => max (hZ.eigenvalues i) 0 + s * Real.sqrt d
  (1 / Real.sqrt (∑ i, q i ^ 2)) • specMat hZ q

/-- The positive part `Z₊`. -/
noncomputable def posPart {Z : Mat d} (hZ : Z.IsHermitian) : Mat d :=
  specMat hZ fun i => max (hZ.eigenvalues i) 0

/-- `frobInner (c • A) B = c * frobInner A B` and in the other slot. -/
theorem frobInner_smul_right (A B : Mat d) (c : ℝ) : frobInner A (c • B) = c * frobInner A B := by
  simp only [frobInner_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [Matrix.smul_apply, smul_eq_mul]; ring

theorem frobInner_smul_left (A B : Mat d) (c : ℝ) : frobInner (c • A) B = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_right, frobInner_comm]

/-- The good event for `Z` in eigenvalue form. -/
def GoodZ {Z : Mat d} (hZ : Z.IsHermitian) : Prop :=
  (∀ i, |hZ.eigenvalues i| ≤ 3 * Real.sqrt d) ∧ |Z.trace| ≤ d ∧
    (d : ℝ) / 4 ≤ Real.sqrt (frobInner (posPart hZ) (posPart hZ)) ∧
    (d : ℝ) / 2 ≤ Real.sqrt (frobInner Z Z) ∧ Real.sqrt (frobInner Z Z) ≤ 4 / 5 * d

/-- **S1 on the good event (matrix level).** For `300 ≤ √d`, `0 < s ≤ 1/5`, the witness `P_s`
lies in `T_κ` with `κ = (3+s)/s` and obeys the corrected bound
`⟨Z, P_s⟩ ≥ ‖Z₊‖_F - s d - 4 s √d`. -/
theorem witness_mem_T {Z : Mat d} (hZ : Z.IsHermitian) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 5)
    (hr : 300 ≤ Real.sqrt d) (hgood : GoodZ hZ) :
    witnessP hZ s ∈ targetT d ((3 + s) / s) ∧
      Real.sqrt (frobInner (posPart hZ) (posPart hZ)) - s * d - 4 * s * Real.sqrt d ≤
        frobInner Z (witnessP hZ s) := by
  obtain ⟨hop, htr, hpos, hF1, hF2⟩ := hgood
  set lam := hZ.eigenvalues
  set r := Real.sqrt d
  have hr2 : r ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg _)
  have hZeq := eq_specMat_eigenvalues hZ
  have htr' : |∑ i, lam i| ≤ d := by rw [← trace_specMat hZ, ← hZeq]; exact htr
  have hposF : frobInner (posPart hZ) (posPart hZ) = ∑ i, max (lam i) 0 ^ 2 := by
    rw [posPart, frobInner_specMat]; simp only [sq]; rfl
  have hZF : frobInner Z Z = ∑ i, lam i ^ 2 := by
    have : frobInner Z Z = frobInner (specMat hZ lam) (specMat hZ lam) :=
      congrArg (fun X => frobInner X X) hZeq
    rw [this, frobInner_specMat]; simp only [sq]
  have hdd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hpos' : (d : ℝ) ^ 2 / 16 ≤ ∑ i, max (lam i) 0 ^ 2 := by
    rw [← hposF]
    have h0 := frobInner_self_nonneg (posPart hZ)
    have := Real.sq_sqrt h0
    nlinarith
  have hF1' : (d : ℝ) ^ 2 / 4 ≤ ∑ i, lam i ^ 2 := by
    rw [← hZF]; have := Real.sq_sqrt (frobInner_self_nonneg Z); nlinarith
  have hF2' : ∑ i, lam i ^ 2 ≤ 16 / 25 * (d : ℝ) ^ 2 := by
    rw [← hZF]; have := Real.sq_sqrt (frobInner_self_nonneg Z)
    nlinarith [Real.sqrt_nonneg (frobInner Z Z)]
  obtain ⟨hq, hNpos, -, -, htrace, hinner⟩ :=
    spectral_witness_bounds lam hr2 hr hs0 hs1 hop htr' hpos' hF1' hF2'
  set q : Fin d → ℝ := fun i => max (lam i) 0 + s * r
  set N := Real.sqrt (∑ i, q i ^ 2)
  have hW : witnessP hZ s = (1 / N) • specMat hZ q := rfl
  have hNsq : N ^ 2 = ∑ i, q i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hinvN : 0 ≤ 1 / N := by positivity
  refine ⟨⟨?_, ⟨s * r / N, by positivity, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [hW, frobInner_smul_smul, frobInner_specMat]
    have : ∑ i, q i * q i = N ^ 2 := by rw [hNsq]; simp only [sq]
    rw [this]; field_simp
  · rw [hW]
    have := LoewnerLB.smul' (loewnerLB_specMat hZ (fun i => (hq i).1)) hinvN
    convert this using 2; ring
  · rw [hW]
    have := (loewnerUB_specMat hZ (fun i => (hq i).2)).smul' hinvN
    convert this using 1; field_simp
  · rw [hW, trace_smul, trace_specMat, smul_eq_mul]
    rw [one_div_mul_eq_div]; exact htrace
  · rw [hW, frobInner_smul_right]
    conv_lhs => rw [show frobInner (posPart hZ) (posPart hZ) = ∑ i, max (lam i) 0 ^ 2 from hposF]
    have : frobInner Z (specMat hZ q) = ∑ i, lam i * q i := by
      have h : frobInner Z (specMat hZ q) = frobInner (specMat hZ lam) (specMat hZ q) :=
        congrArg (fun X => frobInner X (specMat hZ q)) hZeq
      rw [h, frobInner_specMat]
    rw [this, one_div_mul_eq_div]; exact hinner

/-! ## FIT_G deterministic core -/

/-- The measurement map `R ↦ (⟨Γᵢ, R⟩)ᵢ`. -/
noncomputable def measMap {n : ℕ} (Γ : Fin n → Mat d) : Mat d →ₗ[ℝ] (Fin n → ℝ) where
  toFun R i := frobInner (Γ i) R
  map_add' R S := by
    ext i; simp only [Pi.add_apply, frobInner, Matrix.mul_add, trace_add]
  map_smul' c R := by
    ext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    exact frobInner_smul_right _ _ _

theorem continuous_measMap {n : ℕ} (Γ : Fin n → Mat d) : Continuous (measMap Γ) := by
  apply continuous_pi; intro i
  exact continuous_frobInner_left (Γ i)

/-- `I/√d ∈ B'` when `κ ≥ 1`. -/
theorem identity_mem_specBox (hd : 0 < d) {κ : ℝ} (hκ : 1 ≤ κ) :
    (1 / Real.sqrt d) • (1 : Mat d) ∈
      specBox d (1 / (κ * Real.sqrt d)) (κ / Real.sqrt d) (Real.sqrt d / 25) := by
  have hr := Real.sqrt_pos.mpr (show (0:ℝ) < d by exact_mod_cast hd)
  have hr2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg _)
  have hxx : ∀ x : Fin d → ℝ, 0 ≤ x ⬝ᵥ x := fun x => by simpa using dotProduct_star_self_nonneg x
  have hq : ∀ x : Fin d → ℝ, x ⬝ᵥ (((1 / Real.sqrt d) • (1 : Mat d)) *ᵥ x) =
      1 / Real.sqrt d * (x ⬝ᵥ x) := by
    intro x; rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have hsym : ((1 / Real.sqrt d) • (1 : Mat d)).IsSymm := (isSymm_one).smul _
  refine ⟨⟨hsym, fun x => ?_⟩, ⟨hsym, fun x => ?_⟩, ?_, ?_⟩
  · rw [hq]; apply mul_le_mul_of_nonneg_right _ (hxx x)
    rw [div_le_div_iff₀ (by positivity) hr]; nlinarith
  · rw [hq]; apply mul_le_mul_of_nonneg_right _ (hxx x)
    rw [div_le_div_iff₀ hr hr]; nlinarith [mul_le_mul_of_nonneg_right hκ hr.le]
  · rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    have e : (1 / Real.sqrt d) * (d : ℝ) = Real.sqrt d := by
      rw [div_mul_eq_mul_div, one_mul, div_eq_iff hr.ne', Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [e]; linarith
  · rw [frobInner_smul_smul]
    have : frobInner (1 : Mat d) 1 = d := by
      rw [frobInner, transpose_one, Matrix.mul_one, trace_one, Fintype.card_fin]
    rw [this, div_pow, hr2]; field_simp; rfl

/-- The spectral box `B'` for the parameter `f` (`κ = kappaOf f`). -/
noncomputable def fitBox (d : ℕ) (f : ℝ) : Set (Mat d) :=
  specBox d (1 / (kappaOf f * Real.sqrt d)) (kappaOf f / Real.sqrt d) (Real.sqrt d / 25)

theorem kappaOf_ge_one {f : ℝ} (hf0 : 0 < f) : 1 ≤ kappaOf f := by
  rw [kappaOf_eq hf0]; have : 0 < 48 / f := by positivity
  linarith

/-- **FIT_G, deterministic core (box form).** If for every nonzero `z ∈ ℝⁿ` some `R ∈ B'` has
`∑ zᵢ ⟨Γᵢ, R⟩ ≥ 0`, then some `R_G` satisfies `Tr R_G = d`, `⟨Γᵢ, R_G⟩ = 0` for all `i`,
`(f/49) I ⪯ R_G ⪯ (1225/f) I` and `‖R_G‖_F² ≤ 625 d`. -/
theorem fit_of_box_margin (hd : 0 < d) {n : ℕ} (Γ : Fin n → Mat d) {f : ℝ} (hf0 : 0 < f)
    (hf1 : f ≤ 1)
    (hmargin : ∀ z : Fin n → ℝ, z ≠ 0 →
      ∃ R ∈ fitBox d f, 0 ≤ ∑ i, z i * frobInner (Γ i) R) :
    ∃ RG : Mat d, RG.trace = d ∧ (∀ i, frobInner (Γ i) RG = 0) ∧ LoewnerLB RG (f / 49) ∧
      LoewnerUB RG (1225 / f) ∧ frobInner RG RG ≤ 625 * d := by
  have hκ : 0 < kappaOf f := kappaOf_pos hf0
  obtain ⟨R, hRB, hR0⟩ := exists_common_zero_of_forall_exists_nonneg (measMap Γ)
    (continuous_measMap Γ) (isCompact_specBox _ _ _) (convex_specBox _ _ _)
    ⟨_, identity_mem_specBox hd (kappaOf_ge_one hf0)⟩ hmargin
  obtain ⟨h1, h2, h3, h4⟩ := rescale_specBox hd hκ hRB
  refine ⟨_, h1, fun i => ?_, LoewnerLB.mono h2 (inv_kappaOf_ge hf0 hf1), h3.mono
    (twentyFive_kappaOf_le hf0 hf1), h4⟩
  rw [frobInner_smul_right]
  have : measMap Γ R i = 0 := by rw [hR0]; rfl
  change _ * frobInner (Γ i) R = 0
  rw [show frobInner (Γ i) R = measMap Γ R i from rfl, this, mul_zero]

/-- **FIT_G, deterministic core (target-set form).** Let `0 < f ≤ 1`, `κ = (3 + f/16)/(f/16)`.
If for every nonzero `z ∈ ℝⁿ` some `R ∈ T_κ` has `∑ zᵢ ⟨Γᵢ, R⟩ ≥ 0`, then the conclusion of
`fit_of_box_margin` holds. -/
theorem fit_of_margin (hd : 0 < d) {n : ℕ} (Γ : Fin n → Mat d) {f : ℝ} (hf0 : 0 < f)
    (hf1 : f ≤ 1)
    (hmargin : ∀ z : Fin n → ℝ, z ≠ 0 →
      ∃ R ∈ targetT d (kappaOf f), 0 ≤ ∑ i, z i * frobInner (Γ i) R) :
    ∃ RG : Mat d, RG.trace = d ∧ (∀ i, frobInner (Γ i) RG = 0) ∧ LoewnerLB RG (f / 49) ∧
      LoewnerUB RG (1225 / f) ∧ frobInner RG RG ≤ 625 * d := by
  have hTB := T_subset_specBox hd (kappaOf_pos hf0)
  exact fit_of_box_margin hd Γ hf0 hf1 fun z hz => by
    obtain ⟨R, hRT, hR⟩ := hmargin z hz
    exact ⟨R, hTB hRT, hR⟩

end EllipsoidFitting.TighterWindow
