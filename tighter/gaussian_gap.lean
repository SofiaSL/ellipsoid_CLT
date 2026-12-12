import tighter.gaussian_scalars
import tighter.gaussian_linalg

/-!
# GAP_G: the Gaussian escape gap, deterministic part

Source: `geometric_and_exactification_inputs[GAP_G]` of the tighter-window handoff
(`slack_A_literature.proof.U2_gaussian_escape_NEW`, audited in `slack_A_literature_AUDIT`).

Statement (prose): at `n = ⌈(1+f) μ_d⌉`, `0 < f ≤ 1/2`, `f d` large,
`Φ_G(R_d°) ≥ f²/98` except with probability `exp(-f² d²/392)`.

This file proves, unconditionally:

* `gapLoss`: the unregularized objective `(1/(2n)) ∑ (c - ⟨Gᵢ, R⟩)²` with `Gᵢ = √(2/d) Γᵢ`.
* `gap_loss_lower_bound`: **GAP_G deterministic core.** If every PSD `R` with `‖R‖_F = 1` has
  centered residual `∑ (⟨Γᵢ,R⟩ - mean)² ≥ (f d/14)²` (the escape event), then every PSD `R` with
  `Tr R = d` and every intercept `c` has `gapLoss ≥ f²/98`. This uses `‖R‖_F² ≥ d` on `R_d`, the
  feature scale `2/d`, the loss normalization `1/(2n)` and `n ≤ d²/2`; it covers the closed set
  `R_d`, hence also `R_d°`.
* `householder`, `householder_orthogonal`, `householder_row_zero`: an explicit orthogonal matrix `H`
  whose first row is `𝟙/√n`.
* `centeredSq_eq_tail`: for such an orthogonal `O`, `∑ (xᵢ - x̄)² = ∑_{j ≥ 1} (O x)_j²`. This is the
  deterministic half of the rotation step: centering deletes one rotated row simultaneously for all
  `R`.

The probabilistic half (Gordon's escape theorem and the rotation invariance of the Gaussian design)
is in `tighter/gaussian_rotation.lean` (proved) and `tighter/gaussian_gap_conditional.lean`
(conditional on Gordon).
-/

open Matrix

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d : ℕ}

/-- The unregularized Gaussian objective at `(R, c)`: `(1/(2n)) ∑ᵢ (c - ⟨Gᵢ, R⟩)²`. -/
noncomputable def gapLoss {n : ℕ} (G : Fin n → Mat d) (R : Mat d) (c : ℝ) : ℝ :=
  1 / (2 * n) * ∑ i, (c - frobInner (G i) R) ^ 2

theorem centeredSq_smul {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    centeredSq (fun i => a * x i) = a ^ 2 * centeredSq x := by
  unfold centeredSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.mul_sum, mul_div_assoc]; ring

/-- **GAP_G, deterministic core.** -/
theorem gap_loss_lower_bound {n : ℕ} (Γ : Fin n → Mat d) {f : ℝ} (hd : 5 ≤ d)
    (hf1 : f ≤ 1 / 2) (hn0 : 0 < n) (hn : (n : ℝ) ≤ (1 + f) * muD d + 1)
    (hesc : ∀ R : Mat d, R.PosSemidef → frobInner R R = 1 →
      (f * d / 14) ^ 2 ≤ centeredSq (fun i => frobInner (Γ i) R))
    {R : Mat d} (hR : R.PosSemidef) (htr : R.trace = d) (c : ℝ) :
    f ^ 2 / 98 ≤ gapLoss (fun i => Real.sqrt (2 / d) • Γ i) R c := by
  have hd0 : 0 < d := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hF := trace_eq_d_frob_ge hd0 htr
  set F := frobInner R R
  have hFpos : 0 < F := lt_of_lt_of_le hdr hF
  set ν := Real.sqrt F
  have hν : 0 < ν := Real.sqrt_pos.mpr hFpos
  have hν2 : ν ^ 2 = F := Real.sq_sqrt hFpos.le
  set R' := (1 / ν) • R
  have hR' : R'.PosSemidef := hR.smul (by positivity)
  have hR'F : frobInner R' R' = 1 := by
    rw [frobInner_smul_smul, div_pow, hν2]; field_simp; rfl
  have hesc' := hesc R' hR' hR'F
  -- residual of `R` = `ν ×` residual of `R'`
  have hx : (fun i => frobInner (Γ i) R) = fun i => ν * frobInner (Γ i) R' := by
    funext i
    simp only [R', frobInner_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro k _
    field_simp
  have hcen : F * (f * d / 14) ^ 2 ≤ centeredSq (fun i => frobInner (Γ i) R) := by
    rw [hx, centeredSq_smul, hν2]
    exact mul_le_mul_of_nonneg_left hesc' hFpos.le
  -- features scaled by `√(2/d)`
  set a := Real.sqrt (2 / d)
  have ha2 : a ^ 2 = 2 / d := Real.sq_sqrt (by positivity)
  have hfeat : ∀ i, frobInner (a • Γ i) R = a * frobInner (Γ i) R := by
    intro i
    simp only [frobInner_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro k _; ring
  have hsum : 2 / d * centeredSq (fun i => frobInner (Γ i) R) ≤
      ∑ i, (c - frobInner (a • Γ i) R) ^ 2 := by
    simp_rw [hfeat]
    rw [← ha2, ← centeredSq_smul]
    exact sum_sq_sub_ge_centered _ c
  have hn2 := gap_n_le_half_sq (by exact_mod_cast hd) hf1 hn
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have key := gap_objective_bookkeeping hdr hn0' hn2 hF hcen
  unfold gapLoss
  calc f ^ 2 / 98 ≤ 1 / (2 * n) * (2 / d * centeredSq (fun i => frobInner (Γ i) R)) := key
    _ ≤ 1 / (2 * n) * ∑ i, (c - frobInner (a • Γ i) R) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-! ## The rotation (deterministic part) -/

/-- `∑ (xᵢ - x̄)² = ∑ xᵢ² - (∑ xᵢ)²/n`. -/
theorem centeredSq_eq {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    centeredSq x = ∑ i, x i ^ 2 - (∑ i, x i) ^ 2 / n := by
  unfold centeredSq
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set S := ∑ i, x i
  have : ∀ i, (x i - S / n) ^ 2 = x i ^ 2 - 2 * (S / n) * x i + (S / n) ^ 2 := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **Centering deletes one rotated row.** If `Oᵀ O = 1` and the first row of `O` is `𝟙/√n`,
then `∑ (xᵢ - x̄)² = ∑_{j} (O x)_{j+1}²`. -/
theorem centeredSq_eq_tail {k : ℕ} (O : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hO : Oᵀ * O = 1) (h0 : ∀ i, O 0 i = 1 / Real.sqrt (k + 1)) (x : Fin (k + 1) → ℝ) :
    centeredSq x = ∑ j : Fin k, (O *ᵥ x) j.succ ^ 2 := by
  have hnorm : ∑ j, (O *ᵥ x) j ^ 2 = ∑ i, x i ^ 2 := by
    have : (O *ᵥ x) ⬝ᵥ (O *ᵥ x) = x ⬝ᵥ x := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO, one_mulVec, dotProduct_comm]
    simpa [dotProduct, sq] using this
  have hfirst : (O *ᵥ x) 0 = (∑ i, x i) / Real.sqrt (k + 1) := by
    simp only [mulVec, dotProduct, h0]
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
  rw [centeredSq_eq (Nat.succ_pos k), ← hnorm, Fin.sum_univ_succ, hfirst, div_pow,
    Real.sq_sqrt (by positivity)]
  push_cast
  ring

/-- The Householder reflection `H = 1 - (2/‖w‖²) w wᵀ`, `w = e₀ - 𝟙/√n`. -/
noncomputable def householder (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  let u : Fin (k + 1) → ℝ := fun _ => 1 / Real.sqrt (k + 1)
  let w : Fin (k + 1) → ℝ := Pi.single 0 1 - u
  1 - (2 / (w ⬝ᵥ w)) • vecMulVec w w

theorem householder_spec (k : ℕ) :
    (householder k)ᵀ * householder k = 1 ∧ ∀ i, householder k 0 i = 1 / Real.sqrt (k + 1) := by
  set u : Fin (k + 1) → ℝ := fun _ => 1 / Real.sqrt (k + 1) with hu
  set w : Fin (k + 1) → ℝ := Pi.single 0 1 - u with hw
  have hr : 0 < Real.sqrt (k + 1) := Real.sqrt_pos.mpr (by positivity)
  have hr2 : Real.sqrt (k + 1) ^ 2 = k + 1 := Real.sq_sqrt (by positivity)
  have huu : u ⬝ᵥ u = 1 := by
    simp only [hu, dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← sq, div_pow, hr2]; push_cast; field_simp
  have hu0 : (Pi.single 0 1 : Fin (k + 1) → ℝ) ⬝ᵥ u = 1 / Real.sqrt (k + 1) := by
    simp [hu, dotProduct, Pi.single_apply]
  have he : (Pi.single 0 1 : Fin (k + 1) → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  have hww : w ⬝ᵥ w = 2 - 2 / Real.sqrt (k + 1) := by
    rw [hw, sub_dotProduct, dotProduct_sub, dotProduct_sub, he, huu, dotProduct_comm u, hu0]; ring
  have hHsym : (householder k)ᵀ = householder k := by
    simp only [householder]
    rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  have hvv : ∀ a b c e : Fin (k + 1) → ℝ, vecMulVec a b * vecMulVec c e = (b ⬝ᵥ c) • vecMulVec a e := by
    intro a b c e; ext i j
    simp [vecMulVec, Matrix.mul_apply, dotProduct, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro l _; ring
  rcases eq_or_ne (w ⬝ᵥ w) 0 with h | h
  · -- `w = 0` (the case `k = 0`): `H = 1`
    have hw0 : w = 0 := dotProduct_self_eq_zero.mp h
    have hH : householder k = 1 := by
      simp only [householder]; rw [← hw, hw0]; simp
    have hk : Real.sqrt (k + 1) = 1 := by
      have := congrFun hw0 0
      simp [hw, hu] at this
      rw [sub_eq_zero] at this
      field_simp at this; linarith
    refine ⟨by rw [hH]; simp, fun i => ?_⟩
    rw [hk, hH, Matrix.one_apply]
    have := congrFun hw0 i
    simp only [hw, hu, hk, Pi.sub_apply, Pi.zero_apply] at this
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · simp [hi] at this
  · refine ⟨?_, fun i => ?_⟩
    · rw [hHsym]
      simp only [householder]
      rw [← hw]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, hvv, smul_smul]
      have hc : 2 / (w ⬝ᵥ w) * (w ⬝ᵥ w) = 2 := div_mul_cancel₀ 2 h
      rw [hc, smul_sub, smul_smul, mul_two, add_smul]
      abel
    · simp only [householder]
      rw [← hw]
      rw [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.one_apply, smul_eq_mul]
      have hw0 : w 0 = 1 - 1 / Real.sqrt (k + 1) := by simp [hw, hu]
      have hwi : ∀ i, w i = (if (0 : Fin (k + 1)) = i then 1 else 0) - 1 / Real.sqrt (k + 1) := by
        intro i; simp [hw, hu, Pi.single_apply, eq_comm]
      rw [hwi i, hw0, hww]
      have hne : Real.sqrt (k + 1) ≠ 1 := by
        intro h1; apply h; rw [hww, h1]; norm_num
      have hne' : Real.sqrt (k + 1) - 1 ≠ 0 := sub_ne_zero.mpr hne
      split_ifs with h0
      · field_simp; ring
      · field_simp; ring

end EllipsoidFitting.TighterWindow
