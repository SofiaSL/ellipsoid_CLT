import Ellipsoid.CLT.covariance_original

/-! # Comparing the ray factors on compact time intervals

The positive part contracts the error in the derivative of the quadratic
approximation. Changing trace levels costs the distance between the two
row directions times a bound on the projection norms. The two separate
L² errors then control the product on every bounded time interval.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow

variable {d : ℕ} {a b c σ R : ℝ} {K M : SectionCone (MatE d)}

/-! ## From the factor bounds to the product bound -/

/-- Control each sign separately. The two errors may have different rates.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem compactCost_le {η ζ B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B)
    (h : ∀ σ, σ = 1 ∨ σ = -1 →
      rms R (raySpeed a K σ - proxySpeed a K σ) ≤ η ∧
      rms R (rayChange c a M σ - proxyChange c b K M σ) ≤ ζ ∧
      rms R (proxySpeed a K σ) ≤ B ∧ rms R (rayChange c a M σ) ≤ B) :
    compactCost c a b R K M ≤ 4 * (η + ζ) * B := by
  have hp (σ) (hs : σ = 1 ∨ σ = -1) :
      productCost c a b R K M σ ≤ η * B + B * ζ := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h σ hs
    exact add_le_add (mul_le_mul h₁ h₄ (Real.sqrt_nonneg _) hη)
      (mul_le_mul h₃ h₂ (Real.sqrt_nonneg _) hB)
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (hp 1 (.inl rfl)) (hp (-1) (.inr rfl))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring)

/-- For each bounded interval the two L² errors vanish uniformly over the
correlation and both signs. The other two factors have bounded L² norms.
Paper: Companion Lemma 8.2, equation (8.5). -/
def CompactRays (a b : ℕ → ℝ) (K M : ∀ d, SectionCone (MatE d)) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η →
    ∀ᶠ d in atTop, ∀ c ∈ Icc (0:ℝ) 1, ∀ σ, σ = 1 ∨ σ = -1 →
      rms R (raySpeed (a d) (K d) σ - proxySpeed (a d) (K d) σ) ≤ η ∧
      rms R (rayChange c (a d) (M d) σ - proxyChange c (b d) (K d) (M d) σ) ≤ η ∧
      rms R (proxySpeed (a d) (K d) σ) ≤ B ∧ rms R (rayChange c (a d) (M d) σ) ≤ B

theorem CompactRays.small {a b : ℕ → ℝ} {K M : ∀ d, SectionCone (MatE d)}
    (h : CompactRays a b K M) (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ c ∈ Icc (0:ℝ) 1, compactCost c (a d) (b d) R (K d) (M d) < ε := by
  obtain ⟨B, hB, hb⟩ := h R hR
  let η := ε / (8*B + 1)
  have hη : 0 < η := by unfold η; positivity
  have hu : 4 * (η + η) * B < ε := by
    have he : η * (8*B + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [he, hη]
  filter_upwards [hb η hη] with d hd
  exact fun c hc => (compactCost_le hη.le hB (hd c hc)).trans_lt hu

/-! ## Positive part of the directional derivative -/

/-- Remainder after subtracting the linear term and the deterministic
curvature in the quadratic approximation.
Paper: Companion Lemma 8.1. -/
def lineRemainder (K : SectionCone (MatE d)) (x A : MatE d) (t : ℝ) :=
  K.energy (x + t • A) - K.energy x - 2*t * ⟪A,K.proj x⟫ - t^2 * radius K ^ 2

lemma lineRemainder_deriv (K : SectionCone (MatE d)) (x A : MatE d) (t : ℝ) :
    HasDerivAt (lineRemainder K x A)
      (2 * (⟪A,K.proj (x + t • A)⟫ - ⟪A,K.proj x⟫ - t * radius K ^ 2)) t := by
  have h := hasDerivAt_id' t
  convert (((K.energy_deriv x A t).sub_const (K.energy x)).sub
    ((h.const_mul 2).mul_const ⟪A,K.proj x⟫)).sub ((h.pow 2).mul_const (radius K ^ 2)) using 1
  · rfl
  norm_num
  ring

/-- The speed discrepancy is at most half the derivative discrepancy on
the same oriented ray, even if the actual and predicted stops differ.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem raySpeed_error (hk : 0 < radius K) (hs : σ = 1 ∨ σ = -1)
    (a : ℝ) (z : Joint d × ℝ) :
    |raySpeed a K σ z - proxySpeed a K σ z| ≤
      |deriv (lineRemainder K z.1.2.1 (Level.rowVector a z.1.1)) (-(σ*z.2))| / 2 := by
  rw [(lineRemainder_deriv _ _ _ _).deriv, neg_smul, ← sub_eq_add_neg, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2), mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  unfold raySpeed proxySpeed Level.rise modelSpeed leftStat statistic
  refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
  rcases hs with rfl | rfl
  · congr 1
    field_simp
    ring
  · rw [← abs_neg (_ - _ - _)]
    congr 1
    field_simp
    ring

/-! ## Changing the level of the shift -/

/-- The common rank-one part cancels. The identity component of the
normalized row changes by order d to the power −3/2 at fixed levels.
Paper: Companion Lemma 8.2, equation (8.5). -/
lemma rowVector_distance (hd : 0 < d) (a b : ℝ) (g : Fin d → ℝ) :
    ‖Level.rowVector a g - Level.rowVector b g‖ =
      |a-b| / (Real.sqrt 2 * d * Real.sqrt d) := by
  have he : Level.rowVector a g - Level.rowVector b g =
      ((Real.sqrt 2*d)⁻¹ * ((a-b)/d)) • ofMat (1:Mat d) := by
    have hm : Level.row a g - Level.row b g =
        ((Real.sqrt 2*d)⁻¹ * ((a-b)/d)) • (1:Mat d) := by
      rw [Level.row, Level.row, ← smul_sub, sub_sub_sub_cancel_left, ← sub_smul, smul_smul]
      congr 2
      ring
    change ofMat (Level.row a g - Level.row b g) = _
    rw [hm]
    rfl
  rw [he, norm_smul, Spectral.identity_norm, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < (Real.sqrt 2 * d)⁻¹), abs_div,
    abs_of_pos (by positivity : 0 < (d:ℝ))]
  field_simp
  rw [Real.sq_sqrt (by positivity), mul_comm]

private lemma energy_diff (M : SectionCone (MatE d)) (x y : MatE d) :
    |M.energy x - M.energy y| ≤ ‖x-y‖ * (‖x‖ + ‖y‖) := by
  have h : ‖M.proj x - M.proj y‖ ≤ ‖x-y‖ := by
    simpa using M.proj_lipschitz.norm_sub_le x y
  rw [M.energy_eq, M.energy_eq, sq_sub_sq, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖M.proj x‖ + ‖M.proj y‖), mul_comm (‖M.proj x‖ + ‖M.proj y‖)]
  exact mul_le_mul ((abs_norm_sub_norm_le _ _).trans h)
    (add_le_add (M.proj_norm_le _) (M.proj_norm_le _)) (by positivity) (norm_nonneg _)

/-- Effect of changing the translation from one row direction to another,
using nonexpansiveness of projection. -/
lemma energy_shift_le (M : SectionCone (MatE d)) (x A B : MatE d) (t : ℝ) :
    |M.energy (x + t • A) - M.energy (x + t • B)| ≤
    |t| * ‖A-B‖ * (2 * ‖x‖ + |t| * (‖A‖ + ‖B‖)) := by
  have h := energy_diff M (x + t • A) (x + t • B)
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs]
  ring

private lemma modelChange_eq (hk : 0 < radius K) (hm : 0 < radius M) (hs : σ = 1 ∨ σ = -1)
    (c b : ℝ) (z : Joint d × ℝ) :
    proxyChange c b K M σ z =
      -(2 * (-(σ*c*z.2)) * ⟪Level.rowVector b z.1.1, M.proj (mix c z.1.2)⟫ +
        (-(σ*c*z.2))^2 * radius M ^ 2) := by
  unfold proxyChange modelChange rightStat statistic
  rcases hs with rfl | rfl <;> field_simp <;> ring

/-- For the old energy the model uses its own level `b`, while the
translation uses the level `a` of the loss. Separate the quadratic
remainder at level `b` from the cost of changing the translation.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem rayChange_error (hd : 0 < d) (hk : 0 < radius K) (hm : 0 < radius M)
    (hs : σ = 1 ∨ σ = -1) (c a b : ℝ) (z : Joint d × ℝ) :
    let x := mix c z.1.2
    let t := -(σ*c*z.2)
    let A := Level.rowVector a z.1.1
    let B := Level.rowVector b z.1.1
    |rayChange c a M σ z - proxyChange c b K M σ z| ≤
      |lineRemainder M x B t| + |t| * (|a-b| / (Real.sqrt 2 * d * Real.sqrt d)) *
        (2 * ‖x‖ + |t| * (‖A‖ + ‖B‖)) := by
  intro x t A B
  have he : rayChange c a M σ z - proxyChange c b K M σ z =
      -(lineRemainder M x B t) - (M.energy (x + t • A) - M.energy (x + t • B)) := by
    rw [modelChange_eq hk hm hs, rayChange, lineRemainder]
    unfold x A B t
    simp only [neg_smul, ← sub_eq_add_neg]
    ring
  rw [he, ← rowVector_distance hd a b z.1.1]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  exact add_le_add le_rfl (energy_shift_le M x A B t)

end EllipsoidFitting.CriticalCLT.CovarianceCut
