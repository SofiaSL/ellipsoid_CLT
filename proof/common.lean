import graph.offdiag.inverse_projection_energy
import graph.horizontal.mp_whole_terminal_bound
import graph.original.estimates_support
import definitions
import quantitative.witness_calibration

/-!
# Common

This module collects the following parts, each in its own section:

- `offdiag_jacobi_kernel`: Jacobi kernel identity and window receivers
- `common`: Shared interfaces of the proof layers
-/

/-! ## `offdiag_jacobi_kernel` -/

section

/-!
# Jacobi kernel identity and window receivers

Write `A = offdiagLift v`, `L = constraintMap v`, `P = offdiagLiftConstraint v = A L`,
`G = offdiagGram v = L A` and `Π = offdiagInverseProjection v = A G⁻¹ L`.
For any sequence `Y`, with the forcings `C₀ = P Y₀ − Y₁ − γ Y₀` (`seedForcing`) and
`E_{k+1} = P Y_{k+1} − Y_{k+2} − (1+γ) Y_{k+1} − γ Y_k` (`mpForcing`), the alternating series
`Z_K` and the tail `𝒯_K`, the kernel part of `Y₀` is, when `G` is invertible,

  `(1 − Π) Y₀ = (1 − γ)(Z_K − A G⁻² L (P Z_K)) + γ(−1)^K (1 − Π) Y_K`
  `             + Σ_{k< K} (k+1)(−1)^{k+1} (1 − Π) E_{k+1} + K (1 − Π) 𝒯_K`.

On the off-diagonal window, `1 − Π` and the receiver `A G⁻² L` cost the factors `2` and `2000`
from Frobenius to quadratic-form norm.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.JacobiKernel

open CompressedLiftGram WrapTelescope

variable {d m : ℕ}

/-- `C₀ = P Y₀ − Y₁ − γ Y₀`. -/
noncomputable def seedForcing (v : Fin m → Fin d → ℝ) (γ : ℝ) (Y : ℕ → Mat d) : Mat d :=
  offdiagLiftConstraint v (Y 0) - Y 1 - γ • Y 0

/-- `E_{k+1} = P Y_{k+1} − Y_{k+2} − (1+γ) Y_{k+1} − γ Y_k`. -/
noncomputable def mpForcing (v : Fin m → Fin d → ℝ) (γ : ℝ) (Y : ℕ → Mat d) (k : ℕ) : Mat d :=
  offdiagLiftConstraint v (Y (k + 1)) - Y (k + 2) - (1 + γ) • Y (k + 1) - γ • Y k

/-- `Z_K = Σ_{k ≤ K} (−1)^k Y_k`. -/
noncomputable def alternatingSeries (Y : ℕ → Mat d) (K : ℕ) : Mat d :=
  ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k • Y k

/-- `𝒯_K = (−1)^K (Y_{K+1} + γ Y_K)`. -/
noncomputable def seriesTail (γ : ℝ) (Y : ℕ → Mat d) (K : ℕ) : Mat d :=
  (-1 : ℝ) ^ K • (Y (K + 1) + γ • Y K)

/-- The receiver `A G⁻² L`. -/
noncomputable def offdiagReceiver (v : Fin m → Fin d → ℝ) (X : Mat d) : Mat d :=
  offdiagLift v ((offdiagGram v)⁻¹ *ᵥ ((offdiagGram v)⁻¹ *ᵥ constraintMap v X))

/-- `P Z_K = C₀ + Σ_{k< K} (−1)^{k+1} E_{k+1} + 𝒯_K` (pure algebra, any `Y`). -/
theorem offdiagLiftConstraint_alternatingSeries (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (Y : ℕ → Mat d) (K : ℕ) :
    offdiagLiftConstraint v (alternatingSeries Y K) =
      seedForcing v γ Y + ∑ k ∈ Finset.range K, (-1 : ℝ) ^ (k + 1) • mpForcing v γ Y k +
        seriesTail γ Y K := by
  induction K with
  | zero =>
    simp only [alternatingSeries, seedForcing, seriesTail, zero_add, Finset.sum_range_one,
      Finset.sum_range_zero, pow_zero, one_smul]
    module
  | succ K ih =>
    have hZ : alternatingSeries Y (K + 1) =
        alternatingSeries Y K + (-1 : ℝ) ^ (K + 1) • Y (K + 1) :=
      Finset.sum_range_succ _ _
    rw [hZ, map_add, ih, Finset.sum_range_succ]
    simp only [seriesTail, mpForcing, map_smul]
    rw [show K + 1 + 1 = K + 2 from rfl]
    module

/-- `Π P = P`. -/
theorem offdiagInverseProjection_offdiagLiftConstraint (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (X : Mat d) :
    offdiagInverseProjection v (offdiagLiftConstraint v X) = offdiagLiftConstraint v X := by
  rw [offdiagLiftConstraint_eq_comp, LinearMap.comp_apply]
  change offdiagLift v ((offdiagGram v)⁻¹ *ᵥ
      constraintMap v (offdiagLift v (constraintMap v X))) = offdiagLift v (constraintMap v X)
  rw [constraintMap_offdiagLift, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG,
    Matrix.one_mulVec]

/-- `Π = A G⁻² L P`. -/
theorem offdiagInverseProjection_eq_offdiagReceiver (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (X : Mat d) :
    offdiagInverseProjection v X = offdiagReceiver v (offdiagLiftConstraint v X) := by
  change offdiagLift v ((offdiagGram v)⁻¹ *ᵥ constraintMap v X) =
    offdiagReceiver v (offdiagLiftConstraint v X)
  rw [offdiagReceiver, offdiagLiftConstraint_eq_comp, LinearMap.comp_apply,
    constraintMap_offdiagLift,
    Matrix.mulVec_mulVec (constraintMap v X) (offdiagGram v)⁻¹ (offdiagGram v),
    Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec]

/-- `1 − Π` commutes with finite linear combinations. -/
theorem sum_smul_sub_offdiagInverseProjection (v : Fin m → Fin d → ℝ) (s : Finset ℕ)
    (c : ℕ → ℝ) (Y : ℕ → Mat d) :
    ∑ k ∈ s, c k • Y k - offdiagInverseProjection v (∑ k ∈ s, c k • Y k) =
      ∑ k ∈ s, c k • (Y k - offdiagInverseProjection v (Y k)) := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_sub]

/-- `(1 − Π) E_{k+1}` through the kernel parts of `Y`. -/
theorem sub_offdiagInverseProjection_mpForcing (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (γ : ℝ) (Y : ℕ → Mat d) (k : ℕ) :
    mpForcing v γ Y k - offdiagInverseProjection v (mpForcing v γ Y k) =
      -(Y (k + 2) - offdiagInverseProjection v (Y (k + 2))) -
        (1 + γ) • (Y (k + 1) - offdiagInverseProjection v (Y (k + 1))) -
          γ • (Y k - offdiagInverseProjection v (Y k)) := by
  simp only [mpForcing, map_sub, map_smul, offdiagInverseProjection_offdiagLiftConstraint v hG]
  module

/-- `(1 − Π) 𝒯_K` through the kernel parts of `Y`. -/
theorem sub_offdiagInverseProjection_seriesTail (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (Y : ℕ → Mat d) (K : ℕ) :
    seriesTail γ Y K - offdiagInverseProjection v (seriesTail γ Y K) =
      (-1 : ℝ) ^ K • ((Y (K + 1) - offdiagInverseProjection v (Y (K + 1))) +
        γ • (Y K - offdiagInverseProjection v (Y K))) := by
  simp only [seriesTail, map_smul, map_add]
  module

/-- The Jacobi identity for an arbitrary sequence `q` (here `q_k = (1 − Π) Y_k`), with the
forcings already written through `q`. -/
private theorem apply_zero_eq_jacobi {M : Type*} [AddCommGroup M] [Module ℝ M] (γ : ℝ)
    (q : ℕ → M) (K : ℕ) :
    q 0 = (1 - γ) • (∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k • q k) +
        (γ * (-1 : ℝ) ^ K) • q K +
      (∑ k ∈ Finset.range K, (((k : ℝ) + 1) * (-1 : ℝ) ^ (k + 1)) •
        (-q (k + 2) - (1 + γ) • q (k + 1) - γ • q k)) +
      (K : ℝ) • ((-1 : ℝ) ^ K • (q (K + 1) + γ • q K)) := by
  induction K with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Finset.sum_range_zero, pow_zero, Nat.cast_zero,
      zero_smul, mul_one, one_smul, add_zero]
    module
  | succ K ih =>
    rw [ih]
    simp only [Finset.sum_range_succ]
    push_cast
    rw [show K + 1 + 1 = K + 2 from rfl]
    module

/-- **Jacobi kernel identity (exact, any `Y`).** -/
theorem sub_offdiagInverseProjection_eq_jacobi (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (γ : ℝ) (Y : ℕ → Mat d) (K : ℕ) :
    Y 0 - offdiagInverseProjection v (Y 0) =
      (1 - γ) • (alternatingSeries Y K -
          offdiagReceiver v (offdiagLiftConstraint v (alternatingSeries Y K))) +
        (γ * (-1 : ℝ) ^ K) • (Y K - offdiagInverseProjection v (Y K)) +
        ∑ k ∈ Finset.range K, (((k : ℝ) + 1) * (-1 : ℝ) ^ (k + 1)) •
          (mpForcing v γ Y k - offdiagInverseProjection v (mpForcing v γ Y k)) +
        (K : ℝ) • (seriesTail γ Y K - offdiagInverseProjection v (seriesTail γ Y K)) := by
  have hZ : alternatingSeries Y K -
      offdiagReceiver v (offdiagLiftConstraint v (alternatingSeries Y K)) =
        ∑ k ∈ Finset.range (K + 1),
          (-1 : ℝ) ^ k • (Y k - offdiagInverseProjection v (Y k)) := by
    rw [← offdiagInverseProjection_eq_offdiagReceiver v hG, alternatingSeries]
    exact sum_smul_sub_offdiagInverseProjection v _ (fun k => (-1 : ℝ) ^ k) Y
  rw [hZ, sub_offdiagInverseProjection_seriesTail]
  simp only [sub_offdiagInverseProjection_mpForcing v hG]
  exact apply_zero_eq_jacobi γ (fun k => Y k - offdiagInverseProjection v (Y k)) K

/-- `1 − Π` costs a factor two from Frobenius to quadratic form: for symmetric off-diagonal `X` with
`‖X‖_F ≤ ρ`, `(1 − Π) X` has quadratic-form radius `2ρ`. -/
theorem qfBound_sub_offdiagInverseProjection (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) {X : Mat d} (hXs : X.IsSymm)
    (hXo : offdiagProjection d X = X) {ρ : ℝ} (hρ : 0 ≤ ρ) (hF : frobInner X X ≤ ρ ^ 2) :
    QFBound (X - offdiagInverseProjection v X) (2 * ρ) := by
  have h1 : QFBound X ρ := QFBound_of_frobInner_self_le hXs hρ hF
  have hs : (offdiagInverseProjection v X).IsSymm := by
    show (offdiagLift v ((offdiagGram v)⁻¹ *ᵥ constraintMap v X)).IsSymm
    exact offdiagLift_isSymm v _
  have h2 : QFBound (offdiagInverseProjection v X) ρ :=
    QFBound_of_frobInner_self_le hs hρ ((offdiagInverseProjection_frob_le v hG X hXo).trans hF)
  exact (h1.sub h2).mono (by linarith)

open scoped Matrix.Norms.L2Operator in
/-- `|M u|² ≤ C² |u|²` from the operator-norm bound `‖M‖ ≤ C`. -/
theorem dotProduct_mulVec_self_le_of_l2_opNorm_le {n : ℕ} (M : Mat n) (u : Fin n → ℝ) {C : ℝ}
    (hM : ‖M‖ ≤ C) : (M *ᵥ u) ⬝ᵥ (M *ᵥ u) ≤ C ^ 2 * (u ⬝ᵥ u) := by
  have h := dotProduct_mulVec_self_le_l2_opNorm M u
  have hu : 0 ≤ u ⬝ᵥ u := by simpa using dotProduct_star_self_nonneg u
  have hp : ‖M‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM 2
  exact h.trans (mul_le_mul_of_nonneg_right hp hu)

/-- On the window the receiver `A G⁻² L` costs `2000` from Frobenius to Frobenius norm
(`|L X|² ≤ 4 ‖X‖_F²` for off-diagonal `X`, `‖G⁻¹‖ ≤ 100` and `‖A w‖_F² = w ⬝ G w`). -/
theorem frobInner_offdiagReceiver_le (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (hγ1 : γ ≤ 3 / 4)
    (hW : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    {X : Mat d} (hXo : offdiagProjection d X = X) {ρ : ℝ} (hF : frobInner X X ≤ ρ ^ 2) :
    frobInner (offdiagReceiver v X) (offdiagReceiver v X) ≤ (2000 * ρ) ^ 2 := by
  have hG : IsUnit (offdiagGram v).det := MPInverse.isUnit_det_of_mp_window hγ hγ1 hW
  have hN := MPInverse.norm_inverse_le_of_mp_window hγ hγ1 hW
  obtain ⟨u, hu⟩ : ∃ u : Fin m → ℝ, u = (offdiagGram v)⁻¹ *ᵥ constraintMap v X := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin m → ℝ, w = (offdiagGram v)⁻¹ *ᵥ u := ⟨_, rfl⟩
  have hR : offdiagReceiver v X = offdiagLift v w := by
    subst hw hu
    rfl
  have hL : constraintMap v X ⬝ᵥ constraintMap v X ≤ 4 * frobInner X X :=
    constraintMap_energy_le_frob_of_mp_window v hγ hγ1 hW X hXo
  have hu2 : u ⬝ᵥ u ≤ 100 ^ 2 * (constraintMap v X ⬝ᵥ constraintMap v X) := by
    rw [hu]
    exact dotProduct_mulVec_self_le_of_l2_opNorm_le _ _ hN
  have hw2 : w ⬝ᵥ w ≤ 100 ^ 2 * (u ⬝ᵥ u) := by
    rw [hw]
    exact dotProduct_mulVec_self_le_of_l2_opNorm_le _ _ hN
  have hGw : offdiagGram v *ᵥ w = u := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
  have hfrob : frobInner (offdiagLift v w) (offdiagLift v w) = w ⬝ᵥ u := by
    rw [frobInner_offdiagLift_self, hGw]
  have hwu0 : 0 ≤ w ⬝ᵥ u := by
    rw [← hfrob]
    exact frobInner_self_nonneg _
  have huu0 : 0 ≤ u ⬝ᵥ u := by simpa using dotProduct_star_self_nonneg u
  have hwu : w ⬝ᵥ u ≤ 100 * (u ⬝ᵥ u) := by
    have hsq : (w ⬝ᵥ u) ^ 2 ≤ (100 * (u ⬝ᵥ u)) ^ 2 :=
      calc (w ⬝ᵥ u) ^ 2 ≤ (w ⬝ᵥ w) * (u ⬝ᵥ u) := by
            simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w u
        _ ≤ (100 ^ 2 * (u ⬝ᵥ u)) * (u ⬝ᵥ u) := mul_le_mul_of_nonneg_right hw2 huu0
        _ = (100 * (u ⬝ᵥ u)) ^ 2 := by ring
    exact (sq_le_sq₀ hwu0 (by positivity)).mp hsq
  have hLX : constraintMap v X ⬝ᵥ constraintMap v X ≤ 4 * ρ ^ 2 := hL.trans (by linarith)
  have huu : u ⬝ᵥ u ≤ 100 ^ 2 * (4 * ρ ^ 2) :=
    hu2.trans (mul_le_mul_of_nonneg_left hLX (by norm_num))
  rw [hR, hfrob]
  calc w ⬝ᵥ u ≤ 100 * (u ⬝ᵥ u) := hwu
    _ ≤ 100 * (100 ^ 2 * (4 * ρ ^ 2)) := mul_le_mul_of_nonneg_left huu (by norm_num)
    _ = (2000 * ρ) ^ 2 := by ring

/-- On the window the receiver `A G⁻² L` costs `2000` from Frobenius to quadratic form. -/
theorem qfBound_offdiagReceiver (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (hγ1 : γ ≤ 3 / 4)
    (hW : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    {X : Mat d} (hXo : offdiagProjection d X = X) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : frobInner X X ≤ ρ ^ 2) : QFBound (offdiagReceiver v X) (2000 * ρ) :=
  QFBound_of_frobInner_self_le (offdiagLift_isSymm v _) (by positivity)
    (frobInner_offdiagReceiver_le v hγ hγ1 hW hXo hF)

/-- The receiver is a linear map. -/
theorem exists_linearMap_eq_offdiagReceiver (v : Fin m → Fin d → ℝ) :
    ∃ R : Mat d →ₗ[ℝ] Mat d, ∀ X, R X = offdiagReceiver v X :=
  ⟨(offdiagLift v).comp ((Matrix.mulVecLin (offdiagGram v)⁻¹).comp
      ((Matrix.mulVecLin (offdiagGram v)⁻¹).comp (constraintMap v))), fun _ => rfl⟩

/-- `P X` is off-diagonal. -/
theorem offdiagLiftConstraint_offDiag (v : Fin m → Fin d → ℝ)
    (X : Mat d) :
    offdiagProjection d (offdiagLiftConstraint v X) = offdiagLiftConstraint v X := by
  rw [offdiagLiftConstraint_eq_comp, LinearMap.comp_apply]
  exact offdiagProjection_idempotent (liftMap v (constraintMap v X))

/-- The seed forcing of an off-diagonal sequence is off-diagonal. -/
theorem seedForcing_offDiag (v : Fin m → Fin d → ℝ) (γ : ℝ) (Y : ℕ → Mat d)
    (hYo : ∀ k, offdiagProjection d (Y k) = Y k) :
    offdiagProjection d (seedForcing v γ Y) = seedForcing v γ Y := by
  simp only [seedForcing, map_sub, map_smul, offdiagLiftConstraint_offDiag,
    hYo]

/-- The seed forcing of a symmetric sequence is symmetric (`P X` always is). -/
theorem seedForcing_isSymm (v : Fin m → Fin d → ℝ) (γ : ℝ) {Y : ℕ → Mat d}
    (hY : ∀ k, (Y k).IsSymm) : (seedForcing v γ Y).IsSymm :=
  ((HorizontalMPEvolution.offdiagLiftConstraint_isSymm_apply v (Y 0)).sub (hY 1)).sub
    ((hY 0).smul γ)

/-- The MP forcings of a symmetric sequence are symmetric. -/
theorem mpForcing_isSymm (v : Fin m → Fin d → ℝ) (γ : ℝ) {Y : ℕ → Mat d}
    (hY : ∀ k, (Y k).IsSymm) (k : ℕ) : (mpForcing v γ Y k).IsSymm :=
  (((HorizontalMPEvolution.offdiagLiftConstraint_isSymm_apply v (Y (k + 1))).sub
    (hY (k + 2))).sub ((hY (k + 1)).smul (1 + γ))).sub ((hY k).smul γ)

/-- The MP forcings of an off-diagonal sequence are off-diagonal. -/
theorem mpForcing_offDiag (v : Fin m → Fin d → ℝ) (γ : ℝ) (Y : ℕ → Mat d)
    (hYo : ∀ k, offdiagProjection d (Y k) = Y k) (k : ℕ) :
    offdiagProjection d (mpForcing v γ Y k) = mpForcing v γ Y k := by
  simp only [mpForcing, map_sub, map_smul, offdiagLiftConstraint_offDiag,
    hYo]

/-- Scaling a `QFBound` by a coefficient of absolute value at most `a`. -/
theorem qfBound_smul_of_abs_le {E : Mat d} {e c a : ℝ} (hE : QFBound E e)
    (he : 0 ≤ e) (hc : |c| ≤ a) : QFBound (c • E) (a * e) :=
  (hE.smul c).mono (mul_le_mul_of_nonneg_right hc he)

/-- A sum of `K` terms with a common radius. -/
theorem qfBound_sum_range {K : ℕ} {E : ℕ → Mat d} {e : ℝ}
    (h : ∀ k < K, QFBound (E k) e) : QFBound (∑ k ∈ Finset.range K, E k) ((K : ℝ) * e) := by
  have hs := QFBound.sum (Finset.range K) (e := fun _ => e)
    fun k hk => h k (Finset.mem_range.mp hk)
  rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs

end EllipsoidFitting.Graph.JacobiKernel

end

/-! ## `common` -/

section

/-!
# Shared interfaces of the proof layers

The two analytic interfaces are explicit proposition parameters of the assembly
(`proof.assembly`). The `proof.progress` layer supplies them from the five numbered
estimates, all of which are proved.

`main` imports the progress assembly. This shared module imports only the
statement definitions from `definitions`, keeping that dependency acyclic.

All radii below retain the original target cutoff N, even when a matrix
is evaluated at an auxiliary logarithmic cap. Constants and geometric
ratios must be chosen before the eventual dimension and the input H.
-/
open Matrix Polynomial MeasureTheory Filter Topology Asymptotics
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation

abbrev Sample (d m : ℕ) := Fin m → Fin d → ℝ

noncomputable def verticalRadius (ε : ℝ) (d N Dv : ℕ) (A RH r : ℝ) : ℝ :=
  rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A +
    (1+RH)*tailEnvelope r N

noncomputable def seedRadius (ε : ℝ) (d N : ℕ) (r : ℝ) : ℝ :=
  rawGraphNoise d (sharpenedTraceOrder ε d) N 0 1 + tailEnvelope r N

/-- Exact output type of the existing vertical admission. -/
def VerticalLongGoal (ε : ℝ) (m : ℕ→ℕ) (γ : ℕ→ℝ) : Prop :=
  ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ VerticalLongBounds ε m γ κ C r

/-- Exact output type of the existing seed admission. -/
def SeedLongGoal (ε : ℝ) (m : ℕ→ℕ) (γ : ℕ→ℝ) : Prop :=
  ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ SeedLongBounds ε m γ κ C r


theorem rawGraphNoise_nonneg {d q N Dv : ℕ} {A : ℝ} (hA : 0≤ A) :
    0≤ rawGraphNoise d q N Dv A := by
  unfold rawGraphNoise coefficientMomentFactor rawCoefficientBudget
  positivity

/-- The positive original budget includes seven vertices and a coefficient
unit, so the quotient-radius argument also covers A=0 and Dv=0. -/
theorem rawGraphNoise_pos {d q N Dv : ℕ} {A : ℝ}
    (hd : 0< d) (hq : 0< q) (hA : 0≤ A) :
    0< rawGraphNoise d q N Dv A := by
  unfold rawGraphNoise coefficientMomentFactor rawCoefficientBudget rawVertexBudget
  positivity

theorem tailEnvelope_nonneg {r : ℝ} (hr : 0≤ r) (N : ℕ) :
    0≤ tailEnvelope r N := by
  unfold tailEnvelope
  positivity

theorem verticalRadius_nonneg {ε : ℝ} {d N Dv : ℕ} {A RH r : ℝ}
    (hA : 0≤ A) (hRH : 0≤ RH) (hr : 0≤ r) :
    0≤ verticalRadius ε d N Dv A RH r := by
  exact add_nonneg (rawGraphNoise_nonneg hA)
    (mul_nonneg (by linarith) (tailEnvelope_nonneg hr N))

theorem seedRadius_nonneg {ε : ℝ} {d N : ℕ} {r : ℝ} (hr : 0≤ r) :
    0 ≤ seedRadius ε d N r := by
  exact add_nonneg (rawGraphNoise_nonneg (by norm_num)) (tailEnvelope_nonneg hr N)

end EllipsoidFitting.Graph.RemainingScaffold

end
