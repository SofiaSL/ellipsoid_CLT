import Mathlib
import Ellipsoid.Library.tighter.gaussian_linalg
import Ellipsoid.Library.tighter.lower_exactifier

/-! # KS Lemma 2.2 (duality for minimum-operator-norm interpolation), proved (worker A03) -/

open Matrix Filter Topology

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d m : ℕ}

theorem single_quad (Δ : Mat d) (i j : Fin d) :
    Pi.single i (1 : ℝ) ⬝ᵥ (Δ *ᵥ Pi.single j 1) = Δ i j := by
  simp [mulVec, dotProduct, Pi.single_apply]

theorem single_dot (i j : Fin d) :
    Pi.single i (1 : ℝ) ⬝ᵥ Pi.single j 1 = if i = j then 1 else 0 := by
  simp [dotProduct, Pi.single_apply, eq_comm]

/-- Entries of a matrix with `‖Δ‖_op ≤ T` are bounded by `T`. -/
theorem abs_entry_le_of_qfBound {Δ : Mat d} {T : ℝ} (h : QFBound Δ T) (i j : Fin d) :
    |Δ i j| ≤ T := by
  obtain ⟨hs, hq⟩ := h
  have hsym : Δ j i = Δ i j := by
    have := congrFun (congrFun hs i) j
    simpa [transpose_apply] using this
  by_cases hij : i = j
  · subst hij
    have := hq (Pi.single i 1)
    rw [single_quad, single_dot, if_pos rfl, mul_one] at this
    exact this
  · set u : Fin d → ℝ := Pi.single i 1
    set w : Fin d → ℝ := Pi.single j 1
    have e1 : (u + w) ⬝ᵥ (Δ *ᵥ (u + w)) = Δ i i + Δ i j + Δ j i + Δ j j := by
      simp only [mulVec_add, dotProduct_add, add_dotProduct, u, w, single_quad]; ring
    have e2 : (u - w) ⬝ᵥ (Δ *ᵥ (u - w)) = Δ i i - Δ i j - Δ j i + Δ j j := by
      simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, u, w, single_quad]; ring
    have n1 : (u + w) ⬝ᵥ (u + w) = 2 := by
      simp only [dotProduct_add, add_dotProduct, u, w, single_dot, if_pos rfl, if_neg hij,
        if_neg (Ne.symm hij)]; norm_num
    have n2 : (u - w) ⬝ᵥ (u - w) = 2 := by
      simp only [dotProduct_sub, sub_dotProduct, u, w, single_dot, if_pos rfl, if_neg hij,
        if_neg (Ne.symm hij)]; norm_num
    have h1 := hq (u + w)
    have h2 := hq (u - w)
    rw [e1, n1] at h1
    rw [e2, n2] at h2
    rw [hsym] at h1 h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith

/-- `K_T = {Δ : QFBound Δ T}`. -/
def qfBall (d : ℕ) (T : ℝ) : Set (Mat d) := {Δ | QFBound Δ T}

theorem isClosed_qfBall (T : ℝ) : IsClosed (qfBall d T) := by
  have : qfBall d T = {Δ : Mat d | Δᵀ = Δ} ∩
      ⋂ x : Fin d → ℝ, {Δ : Mat d | |x ⬝ᵥ (Δ *ᵥ x)| ≤ T * (x ⬝ᵥ x)} := by
    ext Δ; simp [qfBall, QFBound, Matrix.IsSymm]
  rw [this]
  refine (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_iInter fun x => ?_)
  exact isClosed_le (by simp only [dotProduct, mulVec]; fun_prop) continuous_const

theorem isCompact_qfBall (T : ℝ) : IsCompact (qfBall d T) := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin d => Set.univ.pi fun _ : Fin d => Set.Icc (-T) T :
      Set (Fin d → Fin d → ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset (hbox : IsCompact (_ : Set (Mat d))) (isClosed_qfBall T) ?_
  intro Δ hΔ i _ j _
  exact abs_le.mp (abs_entry_le_of_qfBound hΔ i j)

theorem convex_qfBall (T : ℝ) : Convex ℝ (qfBall d T) := by
  intro Δ₁ h₁ Δ₂ h₂ s t hs ht hst
  refine ⟨(h₁.1.smul s).add (h₂.1.smul t), fun x => ?_⟩
  have e : x ⬝ᵥ ((s • Δ₁ + t • Δ₂) *ᵥ x) = s * (x ⬝ᵥ (Δ₁ *ᵥ x)) + t * (x ⬝ᵥ (Δ₂ *ᵥ x)) := by
    simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
  rw [e]
  have a1 := h₁.2 x
  have a2 := h₂.2 x
  calc |s * (x ⬝ᵥ (Δ₁ *ᵥ x)) + t * (x ⬝ᵥ (Δ₂ *ᵥ x))|
      ≤ s * |x ⬝ᵥ (Δ₁ *ᵥ x)| + t * |x ⬝ᵥ (Δ₂ *ᵥ x)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    _ ≤ s * (T * (x ⬝ᵥ x)) + t * (T * (x ⬝ᵥ x)) :=
        add_le_add (mul_le_mul_of_nonneg_left a1 hs) (mul_le_mul_of_nonneg_left a2 ht)
    _ = T * (x ⬝ᵥ x) := by rw [← add_mul, hst, one_mul]

theorem continuous_frobInner_right' (Z : Mat d) : Continuous fun R : Mat d => frobInner Z R := by
  simp only [frobInner_eq_sum]
  fun_prop

theorem frobInner_adjMap (v : Fin m → Fin d → ℝ) (x : Fin m → ℝ) (Δ : Mat d) :
    frobInner (adjMap v x) Δ = ∑ i, x i * frobInner (features v i) Δ := by
  unfold adjMap
  simp only [frobInner, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mul,
    Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

end EllipsoidFitting.TighterWindow
