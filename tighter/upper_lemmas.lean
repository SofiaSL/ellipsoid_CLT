import tighter.comparison
import tighter.barriers
import tighter.window_predicate
import proof.polynomial.angular
import proof.ridge.gaussian
import random_matrix.gaussian

/-!
# Upper side (UNSAT) of the tighter window: unconditional ingredients (worker A02)

Matrix specialization of the abstract objective of `tighter/comparison.lean` to the actual model,
and the deterministic / elementary probabilistic steps of the upper-side proof
(`round_parallel_lean/math/upper/upper_proof.md`, Section 3):

* `frobPair`, `ridgeFrob`, `featW`, `featArr`, `PhiB`, `Phi0`: the KS objective on `R_d°` with the
  log-det barrier, features `W_i = (g_i g_iᵀ - I)/√d`, `g_i = √d v_i` for the repository sample
  `v_i ∼ 𝒩(0, I_d/d)`, ridge `(2/d)‖R‖_F²`.
* `frobGaussPoint`, `frobGaussSample`: the Gaussian reference features `G = √(2/d) (X + Xᵀ)/2`,
  `X` with i.i.d. `𝒩(0,1)` entries (covariance `(2/d) Id` in Frobenius coordinates).
* `SmallBallGood`: the deterministic small-ball event of the KS Lemma 2.12 proof.
* `phiB_le_of_psd` (Lemma BR, one competitor, PSD point): `Φ_W(R_d°, B₊; β, γ) ≤
  F(R, b; β) + ε F(I, 0; β) + γ d log(1/ε)` for every PSD `R` of trace `d`.
* `exists_zero_loss_of_fit` (first half of Lemma FR): a fit gives a PSD trace-`d` matrix with zero
  loss for a common intercept.
* `integral_anchorF` (anchor mean): `E F_W(I, 0; β) = 1 + 2β`.
* `phi0_le_phiB`: `Φ_Z(R_d°) ≤ Φ_Z(R_d°, B₊; β, γ)`.

Everything here is proved without hypotheses beyond the stated scalar side conditions.
-/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

namespace EllipsoidFitting.TighterWindow.Upper

open EllipsoidFitting

variable {d n : ℕ}

/-! ### The matrix objective -/

/-- Frobenius pairing `⟨Z, R⟩ = Tr(Z R)` as a linear functional of `R`. -/
noncomputable def frobPair (d : ℕ) (Z : SqMat d) : SqMat d →ₗ[ℝ] ℝ :=
  (Matrix.traceLinearMap (Fin d) ℝ ℝ).comp (LinearMap.mulLeft ℝ Z)

theorem frobPair_apply (Z R : SqMat d) : frobPair d Z R = (Z * R).trace := rfl

/-- Ridge `λ ‖R‖_F²` with `λ = 2/d` (KS `λ_Σ ‖θ‖²`). -/
noncomputable def ridgeFrob (d : ℕ) (R : SqMat d) : ℝ := (2 / (d : ℝ)) * ∑ i, ∑ j, R i j ^ 2

theorem ridgeFrob_nonneg (R : SqMat d) : 0 ≤ ridgeFrob d R := by
  unfold ridgeFrob
  have : 0 ≤ ∑ i, ∑ j, R i j ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  positivity

theorem ridgeFrob_one (hd : 1 ≤ d) : ridgeFrob d (1 : SqMat d) = 2 := by
  unfold ridgeFrob
  have : ∑ i : Fin d, ∑ j : Fin d, (1 : SqMat d) i j ^ 2 = d := by
    simp [Matrix.one_apply]
  rw [this]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  field_simp

theorem ridgeFrob_segment_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (R S : SqMat d) :
    ridgeFrob d ((1 - ε) • R + ε • S) ≤ (1 - ε) * ridgeFrob d R + ε * ridgeFrob d S := by
  unfold ridgeFrob
  have hs : ∑ i, ∑ j, ((1 - ε) • R + ε • S) i j ^ 2 ≤
      (1 - ε) * ∑ i, ∑ j, R i j ^ 2 + ε * ∑ i, ∑ j, S i j ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro i _
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro j _
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact sq_segment_le _ _ h0 h1
  have hc : 0 ≤ 2 / (d : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs hc]

/-- Actual feature `W(v) = (g gᵀ - I)/√d` with `g = √d v` (repository sample `v ∼ 𝒩(0, I_d/d)`). -/
noncomputable def featW (d : ℕ) (v : Fin d → ℝ) : SqMat d :=
  (Real.sqrt d)⁻¹ • (vecMulVec (Real.sqrt d • v) (Real.sqrt d • v) - 1)

/-- The feature array of a sample. -/
noncomputable def featArr (v : Fin n → Fin d → ℝ) : Fin n → SqMat d := fun i => featW d (v i)

/-- KS `Φ_Z(R_d°, B₊; β, γ)` for the matrix problem. -/
noncomputable def PhiB (Z : Fin n → SqMat d) (β γ : ℝ) : ℝ :=
  barrierPhi (traceDomain d) (frobPair d) (ridgeFrob d) logDetBarrier Z β γ

/-- KS `Φ_Z(R_d°) = Φ_Z(R_d°; 0)` (no ridge, no barrier). -/
noncomputable def Phi0 (Z : Fin n → SqMat d) : ℝ :=
  ridgePhi (traceDomain d) (frobPair d) (ridgeFrob d) Z 0

/-- The anchor value `F_Z(I, 0; β)`. -/
noncomputable def anchorF (Z : Fin n → SqMat d) (β : ℝ) : ℝ :=
  objF (frobPair d) (ridgeFrob d) Z β 1 0

/-- The Gaussian reference feature law on `Sym_d`: `G = √(2/d) (X + Xᵀ)/2`, `X` with i.i.d.
standard entries (diagonal variance `2/d`, off-diagonal variance `1/d`). -/
noncomputable def frobGaussPoint (d : ℕ) : Measure (SqMat d) :=
  (Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin d => gaussianReal 0 1).map
    (fun X : Fin d → Fin d → ℝ =>
      Real.sqrt (2 / (d : ℝ)) • ((1 / 2 : ℝ) • (Matrix.of X + (Matrix.of X)ᵀ)))

/-- `n` i.i.d. Gaussian reference features. -/
noncomputable def frobGaussSample (d n : ℕ) : Measure (Fin n → SqMat d) :=
  Measure.pi fun _ : Fin n => frobGaussPoint d

/-- The deterministic small-ball event (KS (76), on the closed trace-`d` slice). -/
def SmallBallGood (A c : ℝ) (Z : Fin n → SqMat d) : Prop :=
  ∀ R : SqMat d, R.PosSemidef → R.trace = d → ∀ b : ℝ,
    A * Real.log d ≤ ridgeFrob d R + b ^ 2 →
      c * (ridgeFrob d R + b ^ 2) ≤ (1 / (n : ℝ)) * ∑ i, (b - frobPair d (Z i) R) ^ 2

/-! ### Deterministic lemmas -/

theorem traceDomain_nonempty : (traceDomain d).Nonempty := ⟨1, one_mem_traceDomain⟩

theorem logDetBarrier_nonneg' : ∀ R ∈ traceDomain d, 0 ≤ logDetBarrier R :=
  fun _ hR => logDetBarrier_nonneg hR

/-- The PSD contraction `(1-ε) R + ε I` lies in `R_d°`. -/
theorem contract_mem_traceDomain_of_psd {R : SqMat d} (hR : R.PosSemidef) (htr : R.trace = d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : (1 - ε) • R + ε • (1 : SqMat d) ∈ traceDomain d := by
  refine ⟨?_, ?_⟩
  · rw [add_comm]
    exact (PosDef.one.smul hε0).add_posSemidef (hR.smul (by linarith))
  · rw [trace_add, trace_smul, trace_smul, htr, trace_one, Fintype.card_fin, smul_eq_mul,
      smul_eq_mul]
    ring

/-- Barrier cost of the PSD contraction: `B₊((1-ε) R + ε I) ≤ d log(1/ε)`. -/
theorem logDetBarrier_contract_le_of_psd {R : SqMat d} (hR : R.PosSemidef) (htr : R.trace = d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    logDetBarrier ((1 - ε) • R + ε • (1 : SqMat d)) ≤ d * Real.log (1 / ε) := by
  have hH := hR.1
  have e : (1 - ε) • R + ε • (1 : SqMat d) = ε • (1 : SqMat d) + (1 - ε) • R := by module
  have hpd := (contract_mem_traceDomain_of_psd hR htr hε0 hε1).1
  rw [e] at hpd ⊢
  unfold logDetBarrier
  rw [log_det_smul_one_add_smul hH hpd, one_div, Real.log_inv]
  have : ∑ _i : Fin d, Real.log ε ≤ ∑ i, Real.log (ε + (1 - ε) * hH.eigenvalues i) := by
    apply Finset.sum_le_sum; intro i _
    have := hR.eigenvalues_nonneg i
    exact Real.log_le_log hε0 (by nlinarith)
  simp at this
  linarith

/-- Lemma BR (one competitor): for PSD `R` with `Tr R = d`, any `b`, `β, γ ≥ 0`, `0 < ε < 1`,
`Φ_Z(R_d°, B₊; β, γ) ≤ F_Z(R, b; β) + ε F_Z(I, 0; β) + γ d log(1/ε)`. -/
theorem phiB_le_of_psd (Z : Fin n → SqMat d) {β γ ε : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hε0 : 0 < ε) (hε1 : ε < 1) {R : SqMat d} (hR : R.PosSemidef) (htr : R.trace = d) (b : ℝ) :
    PhiB Z β γ ≤ objF (frobPair d) (ridgeFrob d) Z β R b + ε * anchorF Z β +
      γ * (d * Real.log (1 / ε)) := by
  have hmem := contract_mem_traceDomain_of_psd hR htr hε0 hε1
  have h1 := barrierPhi_le (pair := frobPair d) (ρ := ridgeFrob d) (Z := Z) (B := logDetBarrier)
    hβ hγ ridgeFrob_nonneg logDetBarrier_nonneg' hmem ((1 - ε) * b + ε * 0)
  have h2 := objF_contract_le (pair := frobPair d) (Z := Z) hβ ridgeFrob_nonneg hε0.le hε1.le
    R 1 b 0 (ridgeFrob_segment_le hε0.le hε1.le R 1)
  have h3 := mul_le_mul_of_nonneg_left (logDetBarrier_contract_le_of_psd hR htr hε0 hε1) hγ
  unfold PhiB anchorF
  linarith

/-- `Φ_Z(R_d°) ≤ Φ_Z(R_d°, B₊; β, γ)` for `β, γ ≥ 0`. -/
theorem phi0_le_phiB (Z : Fin n → SqMat d) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    Phi0 Z ≤ PhiB Z β γ := by
  have : Nonempty ((traceDomain d) × ℝ) := ⟨(⟨1, one_mem_traceDomain⟩, 0)⟩
  unfold Phi0 PhiB barrierPhi
  refine le_ciInf fun p => ?_
  have h1 := ridgePhi_le_objF (pair := frobPair d) (Z := Z) (le_refl (0 : ℝ)) ridgeFrob_nonneg
    p.1.2 p.2
  have h2 : objF (frobPair d) (ridgeFrob d) Z 0 p.1 p.2 ≤ objF (frobPair d) (ridgeFrob d) Z β p.1 p.2 := by
    unfold objF
    have := mul_nonneg hβ (add_nonneg (ridgeFrob_nonneg (p.1 : SqMat d)) (sq_nonneg p.2))
    linarith
  have h3 := mul_nonneg hγ (logDetBarrier_nonneg p.1.2)
  linarith

/-- `Tr(a aᵀ R) = a ⬝ (R a)`. -/
theorem trace_vecMulVec_mul (a : Fin d → ℝ) (R : SqMat d) :
    (vecMulVec a a * R).trace = a ⬝ᵥ (R *ᵥ a) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

/-- `⟨W(v), R⟩ = (√d)⁻¹ (d · v ⬝ (R v) - Tr R)`. -/
theorem frobPair_featW (v : Fin d → ℝ) (R : SqMat d) :
    frobPair d (featW d v) R = (Real.sqrt d)⁻¹ * (d * (v ⬝ᵥ (R *ᵥ v)) - R.trace) := by
  rw [frobPair_apply, featW, Matrix.smul_mul, trace_smul, Matrix.sub_mul, trace_sub,
    trace_vecMulVec_mul, Matrix.one_mul, smul_eq_mul]
  congr 2
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg d)]

/-- First half of Lemma FR: a fit gives a PSD trace-`d` matrix with zero residuals for a common
intercept. -/
theorem exists_zero_loss_of_fit (hd : 1 ≤ d) (hn : 1 ≤ n) {v : Fin n → Fin d → ℝ}
    (hv : HasEllipsoidFit v) :
    ∃ R : SqMat d, R.PosSemidef ∧ R.trace = d ∧ ∃ b : ℝ,
      ∀ i, b - frobPair d (featArr v i) R = 0 := by
  obtain ⟨Λ, hΛ, hfit⟩ := hv
  have htr0 : Λ.trace ≠ 0 := by
    intro h
    have h0 := (hΛ.trace_eq_zero_iff).1 h
    have := hfit ⟨0, by omega⟩
    rw [h0] at this
    simp at this
  have htrpos : 0 < Λ.trace := lt_of_le_of_ne hΛ.trace_nonneg (Ne.symm htr0)
  set t := Λ.trace
  refine ⟨((d : ℝ) / t) • Λ, hΛ.smul (by positivity), ?_, ?_⟩
  · rw [trace_smul, smul_eq_mul]
    change (d : ℝ) / t * t = d
    field_simp
  · refine ⟨(Real.sqrt d)⁻¹ * (d * ((d : ℝ) / t) - d), fun i => ?_⟩
    simp only [featArr]
    rw [frobPair_featW, Matrix.smul_mulVec, dotProduct_smul, hfit i, trace_smul, smul_eq_mul,
      smul_eq_mul]
    have : (d : ℝ) / t * t = d := by field_simp
    rw [mul_one, this]
    ring

/-! ### The anchor mean `E F_W(I, 0; β) = 1 + 2β` -/

theorem anchorF_eq (hd : 1 ≤ d) (v : Fin n → Fin d → ℝ) (β : ℝ) :
    anchorF (featArr v) β =
      (1 / (2 * (n : ℝ))) * ∑ i, (d : ℝ) * (v i ⬝ᵥ v i - 1) ^ 2 + 2 * β := by
  unfold anchorF objF
  rw [ridgeFrob_one hd]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl; intro i _
    simp only [featArr]
    rw [frobPair_featW, Matrix.one_mulVec, trace_one, Fintype.card_fin]
    have hs : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
    have hs0 : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
    field_simp
    rw [hs]; ring
  · ring

theorem integral_dotProduct_self_gaussianPoint (hd : 1 ≤ d) :
    ∫ x, x ⬝ᵥ x ∂gaussianPoint d = 1 := by
  simp only [dotProduct]
  rw [integral_finsetSum]
  · have hi : ∀ j : Fin d, ∫ x : Fin d → ℝ, x j * x j ∂gaussianPoint d = (d : ℝ)⁻¹ := by
      intro j
      have := integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 ((d : ℝ≥0))⁻¹) (i := j)
        (f := fun y : ℝ => y * y) (by fun_prop)
      unfold gaussianPoint
      rw [this]
      have h2 := Graph.gaussian_moment_two ((d : ℝ≥0))⁻¹
      simp only [pow_two] at h2
      rw [h2]; simp
    simp only [hi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    field_simp
  · intro j _
    have h := (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 ((d : ℝ≥0))⁻¹)
      j).integrable_comp_of_integrable (Graph.gaussian_pow_integrable ((d : ℝ≥0))⁻¹ 2)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [pow_two]

theorem integral_sq_dotProduct_self_gaussianPoint :
    ∫ x, (x ⬝ᵥ x) ^ 2 ∂gaussianPoint d = (2 * d + (d : ℝ) ^ 2) / (d : ℝ) ^ 2 := by
  have h := Graph.RemainingScaffold.integral_gaussianPoint_quadratic_sq (d := d) 1
    (by simp [Matrix.IsSymm])
  simp only [Matrix.one_mulVec, trace_one, Fintype.card_fin] at h
  rw [h]
  congr 2
  simp [frobInner, Matrix.trace_one]

theorem integrable_dotProduct_self_pow (k : ℕ) :
    Integrable (fun x : Fin d → ℝ => (x ⬝ᵥ x) ^ k) (gaussianPoint d) := by
  have h := Graph.RemainingScaffold.GaussianRidgeMoments.integrable_gaussianPoint_quadratic_pow
    (1 : SqMat d) k
  simpa only [Matrix.one_mulVec] using h

/-- `E (v ⬝ v - 1)^2 = 2/d` under `𝒩(0, I_d/d)`. -/
theorem integral_sq_dotProduct_sub_one (hd : 1 ≤ d) :
    ∫ x : Fin d → ℝ, (x ⬝ᵥ x - 1 : ℝ) ^ 2 ∂gaussianPoint d = 2 / (d : ℝ) := by
  have i2 := integrable_dotProduct_self_pow (d := d) 2
  have i1 := (integrable_dotProduct_self_pow (d := d) 1).const_mul 2
  have h12 := integral_sub i2 i1
  have e : (fun x : Fin d → ℝ => (x ⬝ᵥ x - 1 : ℝ) ^ 2) =
      fun a => (a ⬝ᵥ a) ^ 2 - 2 * (a ⬝ᵥ a) ^ 1 + 1 := by
    funext x; ring
  have i3 : Integrable (fun a : Fin d → ℝ => (a ⬝ᵥ a) ^ 2 - 2 * (a ⬝ᵥ a) ^ 1) (gaussianPoint d) :=
    i2.sub i1
  rw [e, integral_add i3 (integrable_const _), h12, integral_const_mul, integral_sq_dotProduct_self_gaussianPoint]
  simp only [pow_one, integral_dotProduct_self_gaussianPoint hd, integral_const, probReal_univ,
    smul_eq_mul, one_mul]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  field_simp
  ring

theorem integrable_sq_dotProduct_sub_one :
    Integrable (fun x : Fin d → ℝ => (x ⬝ᵥ x - 1) ^ 2) (gaussianPoint d) := by
  have e : (fun x : Fin d → ℝ => (x ⬝ᵥ x - 1) ^ 2) =
      fun x => (x ⬝ᵥ x) ^ 2 - 2 * (x ⬝ᵥ x) ^ 1 + 1 := by
    funext x; ring
  rw [e]
  exact ((integrable_dotProduct_self_pow 2).sub
      ((integrable_dotProduct_self_pow 1).const_mul 2)).add (integrable_const _)

theorem integrable_anchorF (hd : 1 ≤ d) (β : ℝ) :
    Integrable (fun v : Fin n → Fin d → ℝ => anchorF (featArr v) β) (gaussianSample d n) := by
  simp_rw [anchorF_eq hd]
  have hs : Integrable (fun v : Fin n → Fin d → ℝ => ∑ i, (d : ℝ) * (v i ⬝ᵥ v i - 1) ^ 2)
      (gaussianSample d n) := integrable_finsetSum _ fun i _ =>
    ((measurePreserving_eval (fun _ : Fin n => gaussianPoint d) i).integrable_comp_of_integrable
      integrable_sq_dotProduct_sub_one).const_mul _
  exact (hs.const_mul _).add (integrable_const _)

/-- Anchor mean: `E F_W(I, 0; β) = 1 + 2β` (`n ≥ 1`, `d ≥ 1`). -/
theorem integral_anchorF (hd : 1 ≤ d) (hn : 1 ≤ n) (β : ℝ) :
    ∫ v, anchorF (featArr v) β ∂gaussianSample d n = 1 + 2 * β := by
  simp_rw [anchorF_eq hd]
  have hint : ∀ i : Fin n, Integrable (fun v : Fin n → Fin d → ℝ =>
      (d : ℝ) * (v i ⬝ᵥ v i - 1) ^ 2) (gaussianSample d n) := fun i =>
    ((measurePreserving_eval (fun _ : Fin n => gaussianPoint d) i).integrable_comp_of_integrable
      integrable_sq_dotProduct_sub_one).const_mul _
  rw [integral_add ((integrable_finsetSum _ fun i _ => hint i).const_mul _) (integrable_const _),
    integral_const_mul, integral_finsetSum _ fun i _ => hint i]
  have hi : ∀ i : Fin n, ∫ v : Fin n → Fin d → ℝ, (d : ℝ) * (v i ⬝ᵥ v i - 1) ^ 2
      ∂gaussianSample d n = 2 := by
    intro i
    rw [integral_const_mul]
    unfold gaussianSample
    rw [integral_comp_eval (μ := fun _ : Fin n => gaussianPoint d) (i := i)
      (f := fun x : Fin d → ℝ => (x ⬝ᵥ x - 1) ^ 2) integrable_sq_dotProduct_sub_one.1,
      integral_sq_dotProduct_sub_one hd]
    have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    field_simp
  simp only [hi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp

end EllipsoidFitting.TighterWindow.Upper
