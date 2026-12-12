import Mathlib
import definitions
import tighter.barriers
import tighter.comparison

/-!
# Quadratic features, the Frobenius pairing and the UNSAT reduction (KS (12), (15), (16))

For standard points `gᵢ ∈ ℝᵈ` the KS quadratic features are `Wᵢ = (gᵢ gᵢᵀ - I)/√d` (KS (12)),
paired with parameters `R` through the Frobenius inner product. The ridge penalty is
`λ ‖R‖_F²` with `λ = ‖Σ₃‖_op = 2/d` (Gaussian reference covariance `(2/d) Id` on `Sym_d`).

This file gives the concrete instances of the abstract objective of `tighter/comparison.lean`:

* `frobPair z : SqMat d →ₗ[ℝ] ℝ`, `frobPair z R = ∑ᵢⱼ zᵢⱼ Rᵢⱼ`;
* `frobRidge R = (2/d) ∑ᵢⱼ Rᵢⱼ²`, with `frobRidge 1 = 2` (so `λ ‖I‖_F² = 2`);
* `quadFeature g = (√d)⁻¹ • (g gᵀ - I)` and `frobPair (quadFeature g) R = (gᵀ R g - Tr R)/√d`;

and proves the deterministic UNSAT reduction (KS (16) and the slack-round step U1):

* `ridgePhi_eq_zero_of_hasEllipsoidFit`: if the points `g` have a (possibly degenerate) PSD fit,
  then `Φ_W(R_d°; 0) = 0`;
* `not_hasEllipsoidFit_of_ridgePhi_pos`: `Φ_W(R_d°; 0) > 0` excludes every fit.

Feature regularity (KS Definition 2.5, Proposition 2.6: `K_feat = O(1)`, `τ_d ≤ C d^{-1/2}`) is a
probabilistic moment statement and is NOT formalized; it is the named hypothesis
`KSFeatureRegularity` of `tighter/comparison_conditional.lean`.
-/

open Matrix Finset

namespace EllipsoidFitting.TighterWindow

variable {d : ℕ}

/-- Frobenius pairing `⟨z, R⟩ = ∑ᵢⱼ zᵢⱼ Rᵢⱼ` as a linear functional of `R`. -/
def frobPair (z : SqMat d) : SqMat d →ₗ[ℝ] ℝ where
  toFun R := ∑ i, ∑ j, z i j * R i j
  map_add' R S := by simp [mul_add, sum_add_distrib]
  map_smul' c R := by simp [mul_sum, mul_left_comm]

@[simp] theorem frobPair_apply (z R : SqMat d) : frobPair z R = ∑ i, ∑ j, z i j * R i j := rfl

/-- Ridge penalty `λ ‖R‖_F²` with `λ = 2/d`. -/
noncomputable def frobRidge (R : SqMat d) : ℝ := (2 / d) * ∑ i, ∑ j, R i j ^ 2

theorem frobRidge_nonneg (R : SqMat d) : 0 ≤ frobRidge R := by
  unfold frobRidge
  have : 0 ≤ ∑ i, ∑ j, R i j ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  positivity

/-- `λ ‖I‖_F² = (2/d) d = 2`. -/
theorem frobRidge_one (hd : 0 < d) : frobRidge (1 : SqMat d) = 2 := by
  unfold frobRidge
  have : ∑ i : Fin d, ∑ j : Fin d, (1 : SqMat d) i j ^ 2 = d := by
    simp [Matrix.one_apply]
  rw [this]
  field_simp

/-- Convexity of the ridge penalty along segments. -/
theorem frobRidge_segment_le (R S : SqMat d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    frobRidge ((1 - ε) • R + ε • S) ≤ (1 - ε) * frobRidge R + ε * frobRidge S := by
  unfold frobRidge
  have hs : ∑ i, ∑ j, ((1 - ε) • R + ε • S) i j ^ 2 ≤
      (1 - ε) * ∑ i, ∑ j, R i j ^ 2 + ε * ∑ i, ∑ j, S i j ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro i _
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro j _
    simpa using sq_segment_le (R i j) (S i j) h0 h1
  have : 0 ≤ (2 / (d : ℝ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs this]

/-- `⟨I, R⟩ = Tr R`. -/
theorem frobPair_one (R : SqMat d) : frobPair (1 : SqMat d) R = R.trace := by
  simp [Matrix.one_apply, Matrix.trace]

/-- KS (12): the quadratic feature `W = (g gᵀ - I)/√d`. -/
noncomputable def quadFeature (g : Fin d → ℝ) : SqMat d :=
  (Real.sqrt d)⁻¹ • (vecMulVec g g - 1)

/-- `⟨W(g), R⟩ = (gᵀ R g - Tr R)/√d`. -/
theorem frobPair_quadFeature (g : Fin d → ℝ) (R : SqMat d) :
    frobPair (quadFeature g) R = (Real.sqrt d)⁻¹ * (g ⬝ᵥ (R *ᵥ g) - R.trace) := by
  have h1 : ∑ i, ∑ j, vecMulVec g g i j * R i j = g ⬝ᵥ (R *ᵥ g) := by
    simp only [vecMulVec_apply, dotProduct, mulVec, mul_sum]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  have h2 : ∑ i, ∑ j, (1 : SqMat d) i j * R i j = R.trace := frobPair_one R
  calc frobPair (quadFeature g) R
      = (Real.sqrt d)⁻¹ * (∑ i, ∑ j, vecMulVec g g i j * R i j -
          ∑ i, ∑ j, (1 : SqMat d) i j * R i j) := by
        simp only [frobPair_apply, quadFeature, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
          mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
    _ = _ := by rw [h1, h2]

/-- The closed trace slice `R_d = {R ⪰ 0, Tr R = d}`. -/
def psdTraceSet (d : ℕ) : Set (SqMat d) := {R | R.PosSemidef ∧ R.trace = d}

/-- Fit point (A02 Lemma FR, first half): for `n ≥ 1`, a PSD fit `S` of the points `g` yields
`R* = (d / Tr S) S ∈ R_d` at which every residual `⟨Wᵢ, R*⟩` equals a common constant `b*`,
so `F_W(R*, b*; 0) = 0`. -/
theorem exists_zero_loss_of_hasEllipsoidFit {n : ℕ} (hn : 0 < n) {g : Fin n → Fin d → ℝ}
    (hfit : HasEllipsoidFit g) :
    ∃ R : SqMat d, ∃ b : ℝ, R ∈ psdTraceSet d ∧ ∀ i, frobPair (quadFeature (g i)) R = b := by
  obtain ⟨S, hS, hSg⟩ := hfit
  rcases (hS.trace_nonneg).lt_or_eq with htr | htr
  · refine ⟨((d : ℝ) / S.trace) • S, (Real.sqrt d)⁻¹ * ((d : ℝ) / S.trace - d),
      ⟨hS.smul (by positivity), ?_⟩, ?_⟩
    · rw [trace_smul, smul_eq_mul]; field_simp
    · intro i
      have htr' : (((d : ℝ) / S.trace) • S).trace = d := by
        rw [trace_smul, smul_eq_mul]; field_simp
      rw [frobPair_quadFeature, htr', smul_mulVec, dotProduct_smul, hSg i, smul_eq_mul, mul_one]
  · exfalso
    have hS0 : S = 0 := (hS.trace_eq_zero_iff).1 htr.symm
    have := hSg ⟨0, hn⟩
    simp [hS0] at this

theorem objF_eq_of_const_residual {n : ℕ} {Z : Fin n → SqMat d} {R : SqMat d} {b β : ℝ}
    (h : ∀ i, frobPair (Z i) R = b) :
    objF frobPair frobRidge Z β R b = β * (frobRidge R + b ^ 2) := by
  unfold objF; simp [h]

/-- Barrier removal with one competitor (A02 Lemma BR; KS Lemma 2.11 at a closed-domain point):
for `R ⪰ 0` with `Tr R = d`, any `b`, `β, γ ≥ 0`, `0 < ε < 1`,
`Φ_Z(R_d°, B₊; β, γ) ≤ F_Z(R, b; β) + ε F_Z(I, 0; β) + γ d log(1/ε)`. -/
theorem barrierPhi_le_of_psd {n : ℕ} (Z : Fin n → SqMat d) {β γ ε : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hε0 : 0 < ε) (hε1 : ε < 1) {R : SqMat d} (hR : R ∈ psdTraceSet d) (b : ℝ) :
    barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier Z β γ ≤
      objF frobPair frobRidge Z β R b + ε * objF frobPair frobRidge Z β 1 0 +
        γ * (d * Real.log (1 / ε)) := by
  have hmem := contract_psd_mem_traceDomain hR.1 hR.2 hε0 hε1
  have h1 := barrierPhi_le (pair := frobPair) (Z := Z) hβ hγ frobRidge_nonneg
    (fun R hR => logDetBarrier_nonneg hR) hmem ((1 - ε) * b + ε * 0)
  have h2 := objF_contract_le (pair := frobPair) (Z := Z) hβ frobRidge_nonneg hε0.le hε1.le R 1 b 0
    (frobRidge_segment_le R 1 hε0.le hε1.le)
  have h3 := mul_le_mul_of_nonneg_left (logDetBarrier_contract_le_of_psd hR.1 hR.2 hε0 hε1) hγ
  linarith

/-- The objective of the actual model: features `Wᵢ = quadFeature gᵢ`, Frobenius pairing, ridge
`(2/d)‖R‖_F²`, on the domain `D`. -/
noncomputable def actualRidgePhi {n : ℕ} (D : Set (SqMat d)) (g : Fin n → Fin d → ℝ) (β : ℝ) :
    ℝ :=
  ridgePhi D frobPair frobRidge (fun i => quadFeature (g i)) β

/-- KS (16) (slack-round step U1): a PSD fit forces `Φ_W(R_d°; 0) = 0`. -/
theorem ridgePhi_eq_zero_of_hasEllipsoidFit {n : ℕ} (hd : 0 < d) {g : Fin n → Fin d → ℝ}
    (hfit : HasEllipsoidFit g) : actualRidgePhi (traceDomain d) g 0 = 0 := by
  obtain ⟨S, hS, hSg⟩ := hfit
  refine le_antisymm ?_ (ridgePhi_nonneg le_rfl frobRidge_nonneg)
  have hρc : ∀ (R : SqMat d) (ε : ℝ), 0 < ε → ε < 1 →
      frobRidge ((1 - ε) • R + ε • (1 : SqMat d)) ≤ (1 - ε) * frobRidge R + ε * frobRidge 1 :=
    fun R ε h0 h1 => frobRidge_segment_le R 1 h0.le h1.le
  rcases (hS.trace_nonneg).lt_or_eq with htr | htr
  · -- normalize `R = (d / Tr S) S`, then every residual is the constant `c`
    set R : SqMat d := ((d : ℝ) / S.trace) • S with hR
    have hRpsd : R.PosSemidef := hS.smul (by positivity)
    have hRtr : R.trace = d := by
      rw [hR, trace_smul, smul_eq_mul]; field_simp
    set c : ℝ := (Real.sqrt d)⁻¹ * ((d : ℝ) / S.trace - d) with hc
    have hres : ∀ i, frobPair (quadFeature (g i)) R = c := by
      intro i
      rw [frobPair_quadFeature, hRtr, hR, smul_mulVec, dotProduct_smul, hSg i, smul_eq_mul,
        mul_one]
    have hmem : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) • R + ε • (1 : SqMat d) ∈ traceDomain d :=
      fun ε h0 h1 => contract_psd_mem_traceDomain hRpsd hRtr h0 h1
    have := ridgePhi_le_objF_of_contract (pair := frobPair) (Z := fun i => quadFeature (g i))
      (D := traceDomain d) le_rfl frobRidge_nonneg c 0 hmem (fun ε h0 h1 => hρc R ε h0 h1)
    refine this.trans (le_of_eq ?_)
    unfold objF
    simp [hres]
  · -- `Tr S = 0` forces `S = 0`, impossible unless there are no points
    have hS0 : S = 0 := (hS.trace_eq_zero_iff).1 htr.symm
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      refine (ridgePhi_le_objF le_rfl frobRidge_nonneg one_mem_traceDomain 0).trans (le_of_eq ?_)
      simp [objF]
    · exfalso
      have := hSg ⟨0, hn⟩
      simp [hS0] at this

/-- UNSAT reduction: `Φ_W(R_d°; 0) > 0` excludes every PSD fit of the standard points `g`. -/
theorem not_hasEllipsoidFit_of_ridgePhi_pos {n : ℕ} (hd : 0 < d) {g : Fin n → Fin d → ℝ}
    (hpos : 0 < actualRidgePhi (traceDomain d) g 0) : ¬ HasEllipsoidFit g := fun h => by
  rw [ridgePhi_eq_zero_of_hasEllipsoidFit hd h] at hpos
  exact lt_irrefl _ hpos

end EllipsoidFitting.TighterWindow
