import tighter.ks_prop_2_14_matrix

/-!
# The box barrier along lines (worker A05)

`B_{m,M}(R) = -log det(R - mI) - log det(MI - R) + d log((1-m)(M-1))` is, along `t ↦ R + tS`,
the sum of two `-log det` lines: `(R - mI) + tS` and `(MI - R) + t(-S)`. This file transfers
the line data of `tighter.ks_logdet_line` (`boxBarrier_line`) and gives
`BarrierLineData` for the box in coordinates (`barrierLineData_box`) with
`K = hessK(R - mI) + hessK(MI - R)`.
-/

open Matrix Real Set Filter Topology

set_option maxRecDepth 10000

namespace EllipsoidFitting.TighterWindow.KS214

variable {d : ℕ}

/-- A `-log det` line is bounded below on `[0, t₀]` while it stays feasible. -/
theorem logDet_line_lower {R S : SqMat d} (hR : R.PosDef) (hS : S.IsHermitian) {t t₀ : ℝ}
    (ht0 : 0 ≤ t) (htt : t ≤ t₀) (hpd : (R + t • S).PosDef) :
    -Real.log R.det - t₀ * ∑ k, |(lineM_isHermitian hR hS).eigenvalues k| ≤
      logDetBarrier (R + t • S) := by
  set μ := (lineM_isHermitian hR hS).eigenvalues
  have hf : lineFeas μ t := (lineFeas_iff hR hS t).mpr hpd
  rw [logDet_line_eq hR hS hf]
  have : ∑ k, Real.log (1 + t * μ k) ≤ ∑ k, t₀ * |μ k| := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := Real.log_le_sub_one_of_pos (hf k)
    have h2 : t * μ k ≤ t₀ * |μ k| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) ht0).trans
        (mul_le_mul_of_nonneg_right htt (abs_nonneg _))
    linarith
  rw [Finset.mul_sum]; linarith

theorem sc_add {a2 a3 b2 b3 : ℝ} (ha : 0 ≤ a2) (hb : 0 ≤ b2) (h1 : |a3| ≤ 2 * (a2 * √a2))
    (h2 : |b3| ≤ 2 * (b2 * √b2)) : |a3 + b3| ≤ 2 * ((a2 + b2) * √(a2 + b2)) := by
  have hsa : √a2 ≤ √(a2 + b2) := Real.sqrt_le_sqrt (by linarith)
  have hsb : √b2 ≤ √(a2 + b2) := Real.sqrt_le_sqrt (by linarith)
  have := abs_add_le a3 b3
  nlinarith [mul_le_mul_of_nonneg_left hsa ha, mul_le_mul_of_nonneg_left hsb hb]

section Box

variable {m M : ℝ} {R S : SqMat d}

theorem box_line_lo (t : ℝ) : R + t • S - m • (1 : SqMat d) = (R - m • 1) + t • S := by abel
theorem box_line_hi (t : ℝ) : M • (1 : SqMat d) - (R + t • S) = (M • 1 - R) + t • (-S) := by
  rw [smul_neg]; abel

theorem boxBarrier_line_eq (t : ℝ) :
    boxBarrier m M (R + t • S) = logDetBarrier ((R - m • 1) + t • S) +
      logDetBarrier ((M • 1 - R) + t • (-S)) + d * Real.log ((1 - m) * (M - 1)) := by
  unfold boxBarrier logDetBarrier
  rw [box_line_lo, box_line_hi]
  ring

theorem mem_boxDomain_line_iff (hR : R ∈ boxDomain d m M) (hS : S.IsHermitian)
    (hStr : S.trace = 0) (t : ℝ) :
    R + t • S ∈ boxDomain d m M ↔
      ((R - m • 1) + t • S).PosDef ∧ ((M • 1 - R) + t • (-S)).PosDef := by
  constructor
  · rintro ⟨_, h1, h2, _⟩; rw [box_line_lo] at h1; rw [box_line_hi] at h2; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hR.1.add (hS.smul (IsSelfAdjoint.all _)), by rw [box_line_lo]; exact h1,
      by rw [box_line_hi]; exact h2, ?_⟩
    rw [Matrix.trace_add, Matrix.trace_smul, hStr, hR.2.2.2]; simp

/-- **Line data of the box barrier.** -/
theorem boxBarrier_line (hR : R ∈ boxDomain d m M) (hS : S.IsHermitian) (hStr : S.trace = 0) :
    ∃ φ1 φ2 φ3 : ℝ → ℝ,
      IsOpen {t : ℝ | R + t • S ∈ boxDomain d m M} ∧
      (∀ t, R + t • S ∈ boxDomain d m M →
        HasDerivAt (fun s : ℝ => boxBarrier m M (R + s • S)) (φ1 t) t ∧ HasDerivAt φ1 (φ2 t) t ∧
        HasDerivAt φ2 (φ3 t) t ∧ 0 ≤ φ2 t ∧ |φ3 t| ≤ 2 * (φ2 t * √(φ2 t))) ∧
      (∀ t₀ : ℝ, 0 < t₀ → Ico 0 t₀ ⊆ {t : ℝ | R + t • S ∈ boxDomain d m M} →
        R + t₀ • S ∉ boxDomain d m M →
        Tendsto (fun s : ℝ => boxBarrier m M (R + s • S)) (𝓝[<] t₀) atTop) ∧
      φ2 0 = (S * (R - m • 1)⁻¹ * S * (R - m • 1)⁻¹).trace +
        (S * (M • 1 - R)⁻¹ * S * (M • 1 - R)⁻¹).trace := by
  have h1 : (R - m • (1 : SqMat d)).PosDef := hR.2.1
  have h2 : (M • (1 : SqMat d) - R).PosDef := hR.2.2.1
  have hS' : (-S).IsHermitian := hS.neg
  set μ := (lineM_isHermitian h1 hS).eigenvalues
  set ν := (lineM_isHermitian h2 hS').eigenvalues
  have hiff : ∀ t, R + t • S ∈ boxDomain d m M ↔ lineFeas μ t ∧ lineFeas ν t := by
    intro t
    rw [mem_boxDomain_line_iff hR hS hStr, lineFeas_iff h1 hS, lineFeas_iff h2 hS']
  have hfun : (fun s : ℝ => boxBarrier m M (R + s • S)) = fun s =>
      logDetBarrier ((R - m • 1) + s • S) + logDetBarrier ((M • 1 - R) + s • (-S)) +
        d * Real.log ((1 - m) * (M - 1)) := by
    funext s; exact boxBarrier_line_eq s
  refine ⟨fun t => ld1 μ t + ld1 ν t, fun t => ld2 μ t + ld2 ν t, fun t => ld3 μ t + ld3 ν t,
    ?_, ?_, ?_, ?_⟩
  · have : {t : ℝ | R + t • S ∈ boxDomain d m M} = {t | lineFeas μ t} ∩ {t | lineFeas ν t} := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hiff]
    rw [this]; exact (isOpen_lineFeas μ).inter (isOpen_lineFeas ν)
  · intro t ht
    obtain ⟨hμ, hν⟩ := (hiff t).mp ht
    obtain ⟨a1, a2, a3, a4, a5⟩ := logDet_line_deriv h1 hS ((lineFeas_iff h1 hS t).mp hμ)
    obtain ⟨b1, b2, b3, b4, b5⟩ := logDet_line_deriv h2 hS' ((lineFeas_iff h2 hS' t).mp hν)
    rw [hfun]
    exact ⟨(a1.add b1).add_const _, a2.add b2, a3.add b3, add_nonneg a4 b4, sc_add a4 b4 a5 b5⟩
  · intro t₀ ht₀ hIco hnot
    rw [hfun]
    have hfe : ∀ t ∈ Ico 0 t₀, lineFeas μ t ∧ lineFeas ν t := fun t ht => (hiff t).mp (hIco ht)
    have hmem : ∀ᶠ t in 𝓝[<] t₀, t ∈ Ico 0 t₀ := by
      filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht using ⟨ht.1.le, ht.2⟩
    have hlo1 : ∀ᶠ t in 𝓝[<] t₀, -Real.log (R - m • 1).det -
        t₀ * ∑ k, |μ k| ≤ logDetBarrier ((R - m • 1) + t • S) := by
      filter_upwards [hmem] with t ht
      exact logDet_line_lower h1 hS ht.1 ht.2.le ((lineFeas_iff h1 hS t).mp (hfe t ht).1)
    have hlo2 : ∀ᶠ t in 𝓝[<] t₀, -Real.log (M • 1 - R).det -
        t₀ * ∑ k, |ν k| ≤ logDetBarrier ((M • 1 - R) + t • (-S)) := by
      filter_upwards [hmem] with t ht
      exact logDet_line_lower h2 hS' ht.1 ht.2.le ((lineFeas_iff h2 hS' t).mp (hfe t ht).2)
    rw [hiff, not_and_or] at hnot
    refine Filter.tendsto_atTop_add_const_right _ _ ?_
    rcases hnot with hn | hn
    · have hb := logDet_line_blowup h1 hS ht₀
        (fun t ht => (lineFeas_iff h1 hS t).mp (hfe t ht).1)
        (fun h => hn ((lineFeas_iff h1 hS t₀).mpr h))
      refine (Filter.tendsto_atTop_add_left_of_le' _ _ hlo2 hb).congr' ?_
      exact Eventually.of_forall fun t => add_comm _ _
    · have hb := logDet_line_blowup h2 hS' ht₀
        (fun t ht => (lineFeas_iff h2 hS' t).mp (hfe t ht).2)
        (fun h => hn ((lineFeas_iff h2 hS' t₀).mpr h))
      exact Filter.tendsto_atTop_add_left_of_le' _ _ hlo1 hb
  · simp only
    rw [logDet_line_second_zero h1 hS, logDet_line_second_zero h2 hS']
    congr 1
    simp

end Box

/-! ## Coordinates on the box -/

/-- Feasible coordinates of the box. -/
def coordDomBox (d : ℕ) (m M : ℝ) : Set (Fin (dirDim d) → ℝ) := {c | coordθ c ∈ boxDomain d m M}

/-- The box barrier in coordinates. -/
noncomputable def coordBBox (m M : ℝ) (c : Fin (dirDim d) → ℝ) : ℝ := boxBarrier m M (coordθ c)

/-- `K = hessK(R - mI) + hessK(MI - R)`. -/
noncomputable def hessKBox (m M : ℝ) (R : SqMat d) : Matrix (Fin (dirDim d)) (Fin (dirDim d)) ℝ :=
  hessK (R - m • 1) + hessK (M • 1 - R)

theorem barrierLineData_box {m M : ℝ} {c : Fin (dirDim d) → ℝ} (hc : c ∈ coordDomBox d m M) :
    BarrierLineData (coordBBox m M) (coordDomBox d m M) c (hessKBox m M (coordθ c)) := by
  intro v
  obtain ⟨φ1, φ2, φ3, hopen, hder, hblow, h20⟩ :=
    boxBarrier_line (m := m) (M := M) hc (dirS_isHermitian v) (dirS_trace v)
  have hset : ∀ t : ℝ, c + t • v ∈ coordDomBox d m M ↔ coordθ c + t • dirS v ∈ boxDomain d m M := by
    intro t; simp only [coordDomBox, Set.mem_ofPred_eq, coordθ_add_smul]
  have hfun : (fun s : ℝ => coordBBox m M (c + s • v)) =
      fun s : ℝ => boxBarrier m M (coordθ c + s • dirS v) := by
    funext s; simp only [coordBBox, coordθ_add_smul]
  refine ⟨φ1, φ2, φ3, ?_, ?_, ?_, ?_⟩
  · have : {t : ℝ | c + t • v ∈ coordDomBox d m M} = {t | coordθ c + t • dirS v ∈ boxDomain d m M} := by
      ext t; exact hset t
    rw [this]; exact hopen
  · intro t ht; rw [hfun]; exact hder t ((hset t).mp ht)
  · intro t₀ ht₀ hIco hnot
    rw [hfun]
    exact hblow t₀ ht₀ (fun t ht => (hset t).mp (hIco ht)) (fun h => hnot ((hset t₀).mpr h))
  · rw [h20, hessKBox, add_mulVec, dotProduct_add, hessK_quad, hessK_quad]

theorem hessKBox_isSymm (m M : ℝ) (R : SqMat d) : (hessKBox m M R).IsSymm := by
  unfold hessKBox Matrix.IsSymm
  rw [transpose_add, (hessK_isSymm _).eq, (hessK_isSymm _).eq]

theorem hessKBox_psd {m M : ℝ} {c : Fin (dirDim d) → ℝ} (hc : c ∈ coordDomBox d m M)
    (v : Fin (dirDim d) → ℝ) : 0 ≤ v ⬝ᵥ (hessKBox m M (coordθ c) *ᵥ v) := by
  obtain ⟨φ1, φ2, φ3, _, hder, _, h20⟩ := barrierLineData_box hc v
  have h0 : c + (0 : ℝ) • v ∈ coordDomBox d m M := by simpa using hc
  rw [← h20]; exact (hder 0 h0).2.2.2.1

theorem convex_coordDomBox {m M : ℝ} : Convex ℝ (coordDomBox d m M) := by
  intro x hx y hy s t hs ht hst
  have hθ : coordθ (s • x + t • y) = s • coordθ x + t • coordθ y := by
    unfold coordθ
    rw [smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
    have h1 : s • (1 : SqMat d) + t • (1 : SqMat d) = 1 := by rw [← add_smul, hst, one_smul]
    rw [show s • (1 : SqMat d) + ∑ a, s • x a • dirE a + (t • 1 + ∑ a, t • y a • dirE a) =
      (s • (1 : SqMat d) + t • 1) + (∑ a, s • x a • dirE a + ∑ a, t • y a • dirE a) by abel, h1,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]
  show coordθ (s • x + t • y) ∈ boxDomain d m M
  rw [hθ]
  obtain ⟨hxH, hx1, hx2, hxt⟩ := hx
  obtain ⟨hyH, hy1, hy2, hyt⟩ := hy
  have ht' : t = 1 - s := by linarith
  have e1 : s • coordθ x + t • coordθ y - m • (1 : SqMat d) =
      s • (coordθ x - m • 1) + t • (coordθ y - m • 1) := by rw [ht']; module
  have e2 : M • (1 : SqMat d) - (s • coordθ x + t • coordθ y) =
      s • (M • 1 - coordθ x) + t • (M • 1 - coordθ y) := by rw [ht']; module
  have hpd : ∀ {A B : SqMat d}, A.PosDef → B.PosDef → (s • A + t • B).PosDef := by
    intro A B hA hB
    rcases hs.eq_or_lt with h0 | h0
    · subst h0; simp only [zero_smul, zero_add] at hst ⊢; subst hst; simpa using hB
    · rcases ht.eq_or_lt with h1 | h1
      · subst h1; simp only [zero_smul, add_zero] at hst ⊢; subst hst; simpa using hA
      · exact (hA.smul h0).add (hB.smul h1)
  refine ⟨(hxH.smul (IsSelfAdjoint.all _)).add (hyH.smul (IsSelfAdjoint.all _)),
    by rw [e1]; exact hpd hx1 hy1, by rw [e2]; exact hpd hx2 hy2, ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hxt, hyt, smul_eq_mul, smul_eq_mul,
    ← add_mul, hst, one_mul]

end EllipsoidFitting.TighterWindow.KS214
