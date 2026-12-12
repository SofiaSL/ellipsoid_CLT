import Mathlib

/-!
# Log-determinant barriers on the trace-`d` slice (KS Lemma 2.8 and the consequence of 2.10)

Koehler-Sohn (arXiv:2608.27372, Lemma 2.8) use two barriers on the trace-`d` slice of `Sym_d`:

* `B₊(R) = -log det R` on `R_d° = {R ≻ 0, Tr R = d}` (barrier parameter `d`);
* `B_{m,M}(R) = -log det(R - m I) - log det(M I - R) + d log((1-m)(M-1))` on the spectral box
  `{m I ≺ R ≺ M I, Tr R = d}`, `0 < m < 1 < M` (barrier parameter `2d`).

Both are nonnegative on their domain and vanish at `I`. In the comparison argument the barrier
parameter `ϑ` is used for exactly one purpose outside the Lindeberg step (KS Lemma 2.11): the bound
`B((1-ε) R + ε I) ≤ B(I) + ϑ log(1/ε)` along the contraction toward the reference point `I`
(KS Lemma 2.10 specialised to `x₀ = I`). This file proves that bound directly from the spectral
theorem, with `ϑ = d` for `B₊` and `ϑ = 2d` for `B_{m,M}`, uniformly in the box endpoints `m, M`.

The self-concordance inequality `(SC)` itself (used only inside the Lindeberg step, KS
Proposition 2.14 and Lemma 2.15) is not formalized here; it enters the conditional development in
`tighter/comparison_conditional.lean` as part of a named hypothesis.

## Main statements

* `det_smul_one_add_smul_eq_prod`: `det(c I + a R) = ∏ (c + a λᵢ)` for symmetric `R`.
* `logDetBarrier_one`, `boxBarrier_one`: both barriers vanish at `I`.
* `logDetBarrier_nonneg`, `boxBarrier_nonneg`: nonnegativity on the domains.
* `contract_mem_traceDomain`, `contract_mem_boxDomain`: the contraction `(1-ε) R + ε I` stays in
  the domain.
* `logDetBarrier_contract_le`, `boxBarrier_contract_le`: the log costs `d log(1/ε)` and
  `2d log(1/ε)`.
-/

open Matrix Finset

namespace EllipsoidFitting.TighterWindow

/-- Real `d × d` matrices (the parameter and feature space; symmetry is imposed by the domains). -/
abbrev SqMat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {d : ℕ}

/-! ### Spectral determinant formulas -/

/-- `det(c I + a R) = ∏ᵢ (c + a λᵢ(R))` for a symmetric real matrix `R`. -/
theorem det_smul_one_add_smul_eq_prod {R : SqMat d} (hR : R.IsHermitian) (c a : ℝ) :
    (c • (1 : SqMat d) + a • R).det = ∏ i, (c + a * hR.eigenvalues i) := by
  set U := hR.eigenvectorUnitary
  have hspec := hR.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hUU : (U : SqMat d) * star (U : SqMat d) = 1 := Unitary.mul_star_self_of_mem U.2
  have hdiag : diagonal (fun i => c + a * hR.eigenvalues i) =
      c • (1 : SqMat d) + a • diagonal (RCLike.ofReal ∘ hR.eigenvalues) := by
    ext i j; by_cases h : i = j <;> simp [diagonal, h]
  have hrep : c • (1 : SqMat d) + a • R =
      (U : SqMat d) * (diagonal fun i => c + a * hR.eigenvalues i) * star (U : SqMat d) := by
    conv_lhs => rw [hspec]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hUU, Matrix.mul_smul, Matrix.smul_mul]
  have hdet : (star (U : SqMat d)).det * (U : SqMat d).det = 1 := by
    rw [← det_mul, Unitary.coe_star_mul_self, det_one]
  rw [hrep, det_mul, det_mul, det_diagonal, mul_comm, ← mul_assoc, hdet, one_mul]

/-- If `c I + a R` is positive definite, every factor `c + a λᵢ(R)` is positive. -/
theorem factor_pos_of_posDef {R : SqMat d} (hR : R.IsHermitian) {c a : ℝ}
    (h : (c • (1 : SqMat d) + a • R).PosDef) (i : Fin d) :
    0 < c + a * hR.eigenvalues i := by
  set v : Fin d → ℝ := ⇑(hR.eigenvectorBasis i)
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 <| hR.eigenvectorBasis.orthonormal.ne_zero i
  have hmul : (c • (1 : SqMat d) + a • R) *ᵥ v = (c + a * hR.eigenvalues i) • v := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hR.mulVec_eigenvectorBasis, smul_smul, add_smul]
  have hnorm : star v ⬝ᵥ v = 1 := by
    have h1 : inner ℝ (hR.eigenvectorBasis i) (hR.eigenvectorBasis i) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, hR.eigenvectorBasis.orthonormal.1 i]; norm_num
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    exact h1
  have := h.dotProduct_mulVec_pos hv
  rw [hmul, dotProduct_smul, hnorm] at this
  simpa using this

/-- `log det(c I + a R) = ∑ᵢ log(c + a λᵢ)` when `c I + a R` is positive definite. -/
theorem log_det_smul_one_add_smul {R : SqMat d} (hR : R.IsHermitian) {c a : ℝ}
    (h : (c • (1 : SqMat d) + a • R).PosDef) :
    Real.log (c • (1 : SqMat d) + a • R).det = ∑ i, Real.log (c + a * hR.eigenvalues i) := by
  rw [det_smul_one_add_smul_eq_prod hR, Real.log_prod]
  intro i _
  exact (factor_pos_of_posDef hR h i).ne'

/-- The trace of a symmetric real matrix is the sum of its eigenvalues. -/
theorem trace_eq_sum_eigenvalues_real {R : SqMat d} (hR : R.IsHermitian) :
    R.trace = ∑ i, hR.eigenvalues i := by
  simpa using hR.trace_eq_sum_eigenvalues

/-! ### Domains -/

/-- `R_d° = {R ≻ 0, Tr R = d}` (KS `R_d°`). -/
def traceDomain (d : ℕ) : Set (SqMat d) := {R | R.PosDef ∧ R.trace = d}

/-- The spectral box `{m I ≺ R ≺ M I, Tr R = d}` (KS (20), `R_d^{(m,M)}`). -/
def boxDomain (d : ℕ) (m M : ℝ) : Set (SqMat d) :=
  {R | R.IsHermitian ∧ (R - m • (1 : SqMat d)).PosDef ∧ (M • (1 : SqMat d) - R).PosDef ∧
    R.trace = d}

theorem one_mem_traceDomain : (1 : SqMat d) ∈ traceDomain d :=
  ⟨PosDef.one, by simp⟩

theorem one_mem_boxDomain {m M : ℝ} (hm : m < 1) (hM : 1 < M) : (1 : SqMat d) ∈ boxDomain d m M := by
  refine ⟨isHermitian_one, ?_, ?_, by simp⟩
  · have : (1 : SqMat d) - m • 1 = (1 - m) • (1 : SqMat d) := by module
    rw [this]; exact PosDef.one.smul (by linarith)
  · have : M • (1 : SqMat d) - 1 = (M - 1) • (1 : SqMat d) := by module
    rw [this]; exact PosDef.one.smul (by linarith)

/-- The contraction toward `I` stays in `R_d°`. -/
theorem contract_mem_traceDomain {R : SqMat d} (hR : R ∈ traceDomain d) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) : (1 - ε) • R + ε • (1 : SqMat d) ∈ traceDomain d := by
  refine ⟨(hR.1.smul (by linarith)).add (PosDef.one.smul hε0), ?_⟩
  rw [trace_add, trace_smul, trace_smul, hR.2, trace_one, Fintype.card_fin, smul_eq_mul,
    smul_eq_mul]
  ring

/-- The contraction toward `I` stays in the spectral box. -/
theorem contract_mem_boxDomain {m M : ℝ} (hm : m < 1) (hM : 1 < M) {R : SqMat d}
    (hR : R ∈ boxDomain d m M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 - ε) • R + ε • (1 : SqMat d) ∈ boxDomain d m M := by
  obtain ⟨hH, hlo, hhi, htr⟩ := hR
  refine ⟨(hH.smul (IsSelfAdjoint.all _)).add (isHermitian_one.smul (IsSelfAdjoint.all _)), ?_, ?_, ?_⟩
  · have : (1 - ε) • R + ε • (1 : SqMat d) - m • 1 =
        (1 - ε) • (R - m • 1) + (ε * (1 - m)) • (1 : SqMat d) := by module
    rw [this]
    exact (hlo.smul (by linarith)).add (PosDef.one.smul (mul_pos hε0 (by linarith)))
  · have : M • (1 : SqMat d) - ((1 - ε) • R + ε • 1) =
        (1 - ε) • (M • 1 - R) + (ε * (M - 1)) • (1 : SqMat d) := by module
    rw [this]
    exact (hhi.smul (by linarith)).add (PosDef.one.smul (mul_pos hε0 (by linarith)))
  · rw [trace_add, trace_smul, trace_smul, htr, trace_one, Fintype.card_fin, smul_eq_mul,
      smul_eq_mul]
    ring

/-- The contraction of a trace-`d` PSD matrix toward `I` lies in `R_d°` (density of `R_d°` in
`R_d`). -/
theorem contract_psd_mem_traceDomain {R : SqMat d} (hR : R.PosSemidef) (htr : R.trace = d)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : (1 - ε) • R + ε • (1 : SqMat d) ∈ traceDomain d := by
  refine ⟨Matrix.PosDef.posSemidef_add (Matrix.PosSemidef.smul hR (by linarith : (0:ℝ) ≤ 1 - ε))
    (PosDef.one.smul h0), ?_⟩
  rw [trace_add, trace_smul, trace_smul, htr, trace_one, Fintype.card_fin, smul_eq_mul,
    smul_eq_mul]
  ring

/-- Eigenvalues of a point of the spectral box lie in `(m, M)`. -/
theorem eigenvalues_mem_box {m M : ℝ} {R : SqMat d} (hR : R ∈ boxDomain d m M) (i : Fin d) :
    m < hR.1.eigenvalues i ∧ hR.1.eigenvalues i < M := by
  obtain ⟨hH, hlo, hhi, -⟩ := hR
  have e1 : R - m • (1 : SqMat d) = (-m) • (1 : SqMat d) + (1 : ℝ) • R := by module
  have e2 : M • (1 : SqMat d) - R = M • (1 : SqMat d) + (-1 : ℝ) • R := by module
  rw [e1] at hlo; rw [e2] at hhi
  have h1 := factor_pos_of_posDef hH hlo i
  have h2 := factor_pos_of_posDef hH hhi i
  constructor <;> linarith

/-! ### The barriers -/

/-- `B₊(R) = -log det R` (KS (21)). -/
noncomputable def logDetBarrier (R : SqMat d) : ℝ := -Real.log R.det

/-- `B_{m,M}(R) = -log det(R - mI) - log det(MI - R) + d log((1-m)(M-1))` (KS (22)). -/
noncomputable def boxBarrier (m M : ℝ) (R : SqMat d) : ℝ :=
  -Real.log (R - m • (1 : SqMat d)).det - Real.log (M • (1 : SqMat d) - R).det +
    d * Real.log ((1 - m) * (M - 1))

@[simp] theorem logDetBarrier_one : logDetBarrier (1 : SqMat d) = 0 := by
  simp [logDetBarrier]

theorem boxBarrier_one {m M : ℝ} (hm : m < 1) (hM : 1 < M) :
    boxBarrier m M (1 : SqMat d) = 0 := by
  have e1 : (1 : SqMat d) - m • 1 = (1 - m) • (1 : SqMat d) := by module
  have e2 : M • (1 : SqMat d) - 1 = (M - 1) • (1 : SqMat d) := by module
  unfold boxBarrier
  rw [e1, e2, det_smul, det_smul, det_one, mul_one, mul_one, Fintype.card_fin,
    Real.log_pow, Real.log_pow, Real.log_mul (by linarith) (by linarith)]
  ring

/-- `B₊ ≥ 0` on `R_d°` (AM-GM in the form `log x ≤ x - 1`). -/
theorem logDetBarrier_nonneg {R : SqMat d} (hR : R ∈ traceDomain d) : 0 ≤ logDetBarrier R := by
  obtain ⟨hpd, htr⟩ := hR
  have hH := hpd.1
  have e : R = (0 : ℝ) • (1 : SqMat d) + (1 : ℝ) • R := by simp
  have hpd' : ((0 : ℝ) • (1 : SqMat d) + (1 : ℝ) • R).PosDef := by rw [← e]; exact hpd
  have hlog := log_det_smul_one_add_smul hH hpd'
  rw [← e] at hlog
  have hlog' : Real.log R.det = ∑ i, Real.log (hH.eigenvalues i) := by simpa using hlog
  unfold logDetBarrier
  rw [hlog']
  have hsum : ∑ i, Real.log (hH.eigenvalues i) ≤ ∑ i, (hH.eigenvalues i - 1) := by
    apply Finset.sum_le_sum; intro i _
    have := hpd.eigenvalues_pos i
    simpa using Real.log_le_sub_one_of_pos this
  have htr' := trace_eq_sum_eigenvalues_real hH
  rw [htr] at htr'
  rw [Finset.sum_sub_distrib, ← htr'] at hsum
  simp at hsum
  linarith

/-- Scalar tangent-line bound behind `B_{m,M} ≥ 0`. -/
theorem box_scalar_tangent {m M s : ℝ} (hm : m < 1) (hM : 1 < M) (hs1 : m < s) (hs2 : s < M) :
    (s - 1) * (1 / (M - 1) - 1 / (1 - m)) ≤
      -Real.log (s - m) - Real.log (M - s) + Real.log ((1 - m) * (M - 1)) := by
  have h1m : 0 < 1 - m := by linarith
  have hM1 : 0 < M - 1 := by linarith
  have a1 := Real.log_le_sub_one_of_pos (div_pos (sub_pos.2 hs1) h1m)
  have a2 := Real.log_le_sub_one_of_pos (div_pos (sub_pos.2 hs2) hM1)
  rw [Real.log_div (by linarith) h1m.ne'] at a1
  rw [Real.log_div (by linarith) hM1.ne'] at a2
  rw [Real.log_mul h1m.ne' hM1.ne']
  have k1 : (s - m) / (1 - m) - 1 = (s - 1) * (1 / (1 - m)) := by field_simp; ring
  have k2 : (M - s) / (M - 1) - 1 = -((s - 1) * (1 / (M - 1))) := by field_simp; ring
  rw [k1] at a1; rw [k2] at a2
  nlinarith

/-- `B_{m,M} ≥ 0` on the spectral box. -/
theorem boxBarrier_nonneg {m M : ℝ} (hm : m < 1) (hM : 1 < M) {R : SqMat d}
    (hR : R ∈ boxDomain d m M) : 0 ≤ boxBarrier m M R := by
  have hev := eigenvalues_mem_box hR
  obtain ⟨hH, hlo, hhi, htr⟩ := hR
  have e1 : R - m • (1 : SqMat d) = (-m) • (1 : SqMat d) + (1 : ℝ) • R := by module
  have e2 : M • (1 : SqMat d) - R = M • (1 : SqMat d) + (-1 : ℝ) • R := by module
  have l1 := log_det_smul_one_add_smul hH (e1 ▸ hlo)
  have l2 := log_det_smul_one_add_smul hH (e2 ▸ hhi)
  rw [← e1] at l1; rw [← e2] at l2
  unfold boxBarrier
  rw [l1, l2]
  have htr' := trace_eq_sum_eigenvalues_real hH
  rw [htr] at htr'
  have key : ∑ i, (hH.eigenvalues i - 1) * (1 / (M - 1) - 1 / (1 - m)) ≤
      ∑ i, (-Real.log (-m + 1 * hH.eigenvalues i) - Real.log (M + -1 * hH.eigenvalues i) +
        Real.log ((1 - m) * (M - 1))) := by
    apply Finset.sum_le_sum; intro i _
    have := box_scalar_tangent hm hM (hev i).1 (hev i).2
    convert this using 3 <;> ring_nf
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← htr'] at key
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    sub_self, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    at key
  linarith

/-! ### Log cost of the contraction (KS Lemma 2.10 at the reference point `I`) -/

/-- `B₊((1-ε) R + ε I) ≤ B₊(I) + d log(1/ε)` on `R_d°`: barrier parameter `d`. -/
theorem logDetBarrier_contract_le {R : SqMat d} (hR : R ∈ traceDomain d) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    logDetBarrier ((1 - ε) • R + ε • (1 : SqMat d)) ≤
      logDetBarrier (1 : SqMat d) + d * Real.log (1 / ε) := by
  have hH := hR.1.1
  have e : (1 - ε) • R + ε • (1 : SqMat d) = ε • (1 : SqMat d) + (1 - ε) • R := by module
  have hpd := (contract_mem_traceDomain hR hε0 hε1).1
  rw [e] at hpd ⊢
  rw [logDetBarrier_one]
  unfold logDetBarrier
  rw [log_det_smul_one_add_smul hH hpd, one_div, Real.log_inv]
  have : ∑ _i : Fin d, Real.log ε ≤ ∑ i, Real.log (ε + (1 - ε) * hH.eigenvalues i) := by
    apply Finset.sum_le_sum; intro i _
    have := hR.1.eigenvalues_pos i
    exact Real.log_le_log hε0 (by nlinarith)
  simp at this
  linarith

/-- The log cost also holds from a closed-domain point: for `R ⪰ 0` with `Tr R = d`,
`B₊((1-ε) R + ε I) ≤ d log(1/ε)` (KS-free elementary form: `(1-ε) R + ε I ⪰ ε I`). -/
theorem logDetBarrier_contract_le_of_psd {R : SqMat d} (hR : R.PosSemidef) (htr : R.trace = d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    logDetBarrier ((1 - ε) • R + ε • (1 : SqMat d)) ≤ d * Real.log (1 / ε) := by
  have hH := hR.1
  have e : (1 - ε) • R + ε • (1 : SqMat d) = ε • (1 : SqMat d) + (1 - ε) • R := by module
  have hpd := (contract_psd_mem_traceDomain hR htr hε0 hε1).1
  rw [e] at hpd ⊢
  unfold logDetBarrier
  rw [log_det_smul_one_add_smul hH hpd, one_div, Real.log_inv]
  have : ∑ _i : Fin d, Real.log ε ≤ ∑ i, Real.log (ε + (1 - ε) * hH.eigenvalues i) := by
    apply Finset.sum_le_sum; intro i _
    have := hR.eigenvalues_nonneg i
    exact Real.log_le_log hε0 (by nlinarith)
  simp at this
  linarith

/-- `B_{m,M}((1-ε) R + ε I) ≤ B_{m,M}(I) + 2d log(1/ε)` on the box: barrier parameter `2d`,
uniformly in the endpoints `0 < m < 1 < M`. -/
theorem boxBarrier_contract_le {m M : ℝ} (hm : m < 1) (hM : 1 < M) {R : SqMat d}
    (hR : R ∈ boxDomain d m M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    boxBarrier m M ((1 - ε) • R + ε • (1 : SqMat d)) ≤
      boxBarrier m M (1 : SqMat d) + (2 * d) * Real.log (1 / ε) := by
  have hev := eigenvalues_mem_box hR
  have hH := hR.1
  obtain ⟨-, hlo, hhi, -⟩ := contract_mem_boxDomain hm hM hR hε0 hε1
  have e1 : (1 - ε) • R + ε • (1 : SqMat d) - m • 1 = (ε - m) • (1 : SqMat d) + (1 - ε) • R := by
    module
  have e2 : M • (1 : SqMat d) - ((1 - ε) • R + ε • 1) =
      (M - ε) • (1 : SqMat d) + (-(1 - ε)) • R := by module
  rw [e1] at hlo; rw [e2] at hhi
  rw [boxBarrier_one hm hM]
  unfold boxBarrier
  rw [e1, e2, log_det_smul_one_add_smul hH hlo, log_det_smul_one_add_smul hH hhi]
  have h1m : 0 < 1 - m := by linarith
  have hM1 : 0 < M - 1 := by linarith
  have s1 : ∑ _i : Fin d, Real.log (ε * (1 - m)) ≤
      ∑ i, Real.log (ε - m + (1 - ε) * hH.eigenvalues i) := by
    apply Finset.sum_le_sum; intro i _
    have := (hev i).1
    exact Real.log_le_log (mul_pos hε0 h1m) (by nlinarith)
  have s2 : ∑ _i : Fin d, Real.log (ε * (M - 1)) ≤
      ∑ i, Real.log (M - ε + -(1 - ε) * hH.eigenvalues i) := by
    apply Finset.sum_le_sum; intro i _
    have := (hev i).2
    exact Real.log_le_log (mul_pos hε0 hM1) (by nlinarith)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s1 s2
  rw [Real.log_mul hε0.ne' h1m.ne'] at s1
  rw [Real.log_mul hε0.ne' hM1.ne'] at s2
  rw [Real.log_mul h1m.ne' hM1.ne', one_div, Real.log_inv]
  nlinarith

end EllipsoidFitting.TighterWindow
