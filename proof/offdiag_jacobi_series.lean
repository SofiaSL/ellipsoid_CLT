import proof.common
import proof.seed.defect

/-!
# Weighted Jacobi series and the exact seed decomposition

With `A = offdiagLift v`, `L = constraintMap v`, `P = A L`, `G = offdiagGram v`, `Π = A G⁻¹ L`
and the receiver `𝓡 = A G⁻² L`, invertibility of `G` gives `𝓡 Π = 𝓡` and `𝓡 A = A G⁻¹`. The
notation `Z_K`, `𝒯_K`, `C₀`, `E_{k+1}` is that of `offdiag_jacobi_kernel`, and the MP step of a
sequence `q` is `r_k = q_{k+1} + (1+γ) q_k + γ q_{k−1}` (with `q_{−1} = 0`). For any sequence `Y`,
the weighted series `W_K = Σ_{k≤ K} (k+1)(−1)^k Y_k` and the MP residuals `F_k` express `(1 − Π) Y₀`
and `𝓡 Y₀` exactly, both for a seed start (type (a)) and for an MP start (type (b)). On the window
these identities turn Frobenius bounds on the forcings and tails into quadratic-form bounds. The
seed collision response at cap `L + 2` (here `L : ℕ`) is written exactly through these receivers
and residuals.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.JacobiKernel

open CompressedLiftGram WrapTelescope

variable {d m : ℕ}

/-! ## Receivers -/

/-- `𝓡 Π = 𝓡`. -/
theorem offdiagReceiver_offdiagInverseProjection (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (X : Mat d) :
    offdiagReceiver v (offdiagInverseProjection v X) = offdiagReceiver v X := by
  change offdiagLift v ((offdiagGram v)⁻¹ *ᵥ ((offdiagGram v)⁻¹ *ᵥ
      constraintMap v (offdiagLift v ((offdiagGram v)⁻¹ *ᵥ constraintMap v X)))) =
    offdiagLift v ((offdiagGram v)⁻¹ *ᵥ ((offdiagGram v)⁻¹ *ᵥ constraintMap v X))
  rw [constraintMap_offdiagLift, Matrix.mulVec_mulVec (constraintMap v X) (offdiagGram v),
    Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]

/-- `𝓡 A = A G⁻¹`. -/
theorem offdiagReceiver_offdiagLift (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (u : Fin m → ℝ) :
    offdiagReceiver v (offdiagLift v u) = offdiagLift v ((offdiagGram v)⁻¹ *ᵥ u) := by
  rw [offdiagReceiver, constraintMap_offdiagLift,
    Matrix.mulVec_mulVec u (offdiagGram v)⁻¹ (offdiagGram v), Matrix.nonsing_inv_mul _ hG,
    Matrix.one_mulVec]

/-- On the window `𝓡 𝓡` costs `2000²` from Frobenius to quadratic form. -/
theorem qfBound_offdiagReceiver_offdiagReceiver (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hW : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    {X : Mat d} (hXo : offdiagProjection d X = X) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : frobInner X X ≤ ρ ^ 2) :
    QFBound (offdiagReceiver v (offdiagReceiver v X)) (2000 * (2000 * ρ)) :=
  qfBound_offdiagReceiver v hγ hγ1 hW
    (offdiagProjection_idempotent (liftMap v ((offdiagGram v)⁻¹ *ᵥ
      ((offdiagGram v)⁻¹ *ᵥ constraintMap v X)))) (by positivity)
    (frobInner_offdiagReceiver_le v hγ hγ1 hW hXo hF)

/-! ## Linear combinations -/

/-- `P (Σ c_k Y_k) = Σ c_k (P Y_k − F_k) + Σ c_k F_k` for any sequence `F`. -/
private theorem offdiagLiftConstraint_sum_smul (v : Fin m → Fin d → ℝ) (s : Finset ℕ)
    (c : ℕ → ℝ) (Y F : ℕ → Mat d) :
    offdiagLiftConstraint v (∑ k ∈ s, c k • Y k) =
      ∑ k ∈ s, c k • (offdiagLiftConstraint v (Y k) - F k) + ∑ k ∈ s, c k • F k := by
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, ← smul_add, sub_add_cancel]

/-! ## Pure sequence identities -/

/-- `Σ_{k≤ K} (−1)^k r_k = q₀ + (−1)^K (q_{K+1} + γ q_K)` when `r` is the MP step of `q`
(with `q_{−1} = 0`). -/
private theorem alternating_sum_mpStep {M : Type*} [AddCommGroup M] [Module ℝ M] (γ : ℝ)
    (q r : ℕ → M) (hr0 : r 0 = q 1 + (1 + γ) • q 0)
    (hr : ∀ k, r (k + 1) = q (k + 2) + (1 + γ) • q (k + 1) + γ • q k) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k • r k =
      q 0 + (-1 : ℝ) ^ K • (q (K + 1) + γ • q K) := by
  induction K with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_smul]
    rw [hr0]
    module
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, hr K, show K + 1 + 1 = K + 2 from rfl]
    module

/-- `(1−γ) Σ_{k≤ K} (−1)^k q_k = Σ_{k≤ K} (k+1)(−1)^k r_k − (−1)^K ((K+1) q_{K+1} + (K+2) γ q_K)`
when `r` is the MP step of `q`. -/
private theorem alternating_sum_eq_weighted_sum_mpStep {M : Type*} [AddCommGroup M] [Module ℝ M]
    (γ : ℝ) (q r : ℕ → M) (hr0 : r 0 = q 1 + (1 + γ) • q 0)
    (hr : ∀ k, r (k + 1) = q (k + 2) + (1 + γ) • q (k + 1) + γ • q k) (K : ℕ) :
    (1 - γ) • ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k • q k =
      ∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 1) * (-1 : ℝ) ^ k) • r k -
        (-1 : ℝ) ^ K • (((K : ℝ) + 1) • q (K + 1) + (((K : ℝ) + 2) * γ) • q K) := by
  induction K with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_smul, Nat.cast_zero, mul_one]
    rw [hr0]
    module
  | succ K ih =>
    have h1 : ∑ k ∈ Finset.range (K + 1 + 1), (-1 : ℝ) ^ k • q k =
        ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k • q k + (-1 : ℝ) ^ (K + 1) • q (K + 1) :=
      Finset.sum_range_succ _ _
    have h2 : ∑ k ∈ Finset.range (K + 1 + 1), (((k : ℝ) + 1) * (-1 : ℝ) ^ k) • r k =
        ∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 1) * (-1 : ℝ) ^ k) • r k +
          ((((K + 1 : ℕ) : ℝ) + 1) * (-1 : ℝ) ^ (K + 1)) • r (K + 1) :=
      Finset.sum_range_succ _ _
    rw [h1, h2, smul_add, ih, hr K, show K + 1 + 1 = K + 2 from rfl]
    push_cast
    module

/-- The weighted Jacobi identity for an arbitrary sequence `q` (here `q_k = (1 − Π) Y_k`), with
the forcings already written through `q`. -/
private theorem weighted_sum_eq_jacobi {M : Type*} [AddCommGroup M] [Module ℝ M] (γ : ℝ)
    (q : ℕ → M) (K : ℕ) :
    (1 - γ) • ∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 1) * (-1 : ℝ) ^ k) • q k =
      ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k • q k -
        ∑ k ∈ Finset.range K, ((((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * (-1 : ℝ) ^ (k + 1)) •
          (-q (k + 2) - (1 + γ) • q (k + 1) - γ • q k) -
        (-1 : ℝ) ^ K • ((((K : ℝ) * ((K : ℝ) + 1)) / 2) • q (K + 1) +
          ((((K : ℝ) + 1) * ((K : ℝ) + 2) / 2) * γ) • q K) := by
  induction K with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Finset.sum_range_zero, pow_zero, Nat.cast_zero,
      mul_one, one_smul, sub_zero]
    module
  | succ K ih =>
    have h1 : ∑ k ∈ Finset.range (K + 1 + 1), (((k : ℝ) + 1) * (-1 : ℝ) ^ k) • q k =
        ∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 1) * (-1 : ℝ) ^ k) • q k +
          ((((K + 1 : ℕ) : ℝ) + 1) * (-1 : ℝ) ^ (K + 1)) • q (K + 1) :=
      Finset.sum_range_succ _ _
    have h2 : ∑ k ∈ Finset.range (K + 1 + 1), (-1 : ℝ) ^ k • q k =
        ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k • q k + (-1 : ℝ) ^ (K + 1) • q (K + 1) :=
      Finset.sum_range_succ _ _
    have h3 : ∑ k ∈ Finset.range (K + 1), ((((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) *
          (-1 : ℝ) ^ (k + 1)) • (-q (k + 2) - (1 + γ) • q (k + 1) - γ • q k) =
        ∑ k ∈ Finset.range K, ((((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * (-1 : ℝ) ^ (k + 1)) •
          (-q (k + 2) - (1 + γ) • q (k + 1) - γ • q k) +
        ((((K : ℝ) + 1) * ((K : ℝ) + 2) / 2) * (-1 : ℝ) ^ (K + 1)) •
          (-q (K + 2) - (1 + γ) • q (K + 1) - γ • q K) :=
      Finset.sum_range_succ _ _
    rw [h1, smul_add, ih, h2, h3, show K + 1 + 1 = K + 2 from rfl]
    push_cast
    module

/-! ## Type (a): `P Y₀ = Y₁ + γ Y₀ + C₀` -/

/-- `W_K = Σ_{k ≤ K} (k+1)(−1)^k Y_k`. -/
noncomputable def weightedSeries (Y : ℕ → Mat d) (K : ℕ) : Mat d :=
  ∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 1) * (-1 : ℝ) ^ k) • Y k

/-- `P W_K = (1−γ) Z_K − Y₀ + C₀ + Σ_{k< K} (k+2)(−1)^{k+1} E_{k+1}
  + (−1)^K ((K+1) Y_{K+1} + (K+2) γ Y_K)` (pure algebra, any `Y`). -/
theorem offdiagLiftConstraint_weightedSeries (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (Y : ℕ → Mat d) (K : ℕ) :
    offdiagLiftConstraint v (weightedSeries Y K) =
      (1 - γ) • alternatingSeries Y K - Y 0 + seedForcing v γ Y +
        ∑ k ∈ Finset.range K, (((k : ℝ) + 2) * (-1 : ℝ) ^ (k + 1)) • mpForcing v γ Y k +
        (-1 : ℝ) ^ K • (((K : ℝ) + 1) • Y (K + 1) + (((K : ℝ) + 2) * γ) • Y K) := by
  induction K with
  | zero =>
    simp only [weightedSeries, alternatingSeries, seedForcing, zero_add, Finset.sum_range_one,
      Finset.sum_range_zero, pow_zero, Nat.cast_zero, mul_one, one_smul, add_zero]
    module
  | succ K ih =>
    have hW : weightedSeries Y (K + 1) =
        weightedSeries Y K + ((((K + 1 : ℕ) : ℝ) + 1) * (-1 : ℝ) ^ (K + 1)) • Y (K + 1) :=
      Finset.sum_range_succ _ _
    have hZ : alternatingSeries Y (K + 1) =
        alternatingSeries Y K + (-1 : ℝ) ^ (K + 1) • Y (K + 1) :=
      Finset.sum_range_succ _ _
    rw [hW, map_add, ih, hZ, Finset.sum_range_succ, map_smul]
    simp only [mpForcing]
    rw [show K + 1 + 1 = K + 2 from rfl]
    push_cast
    module

/-- **Weighted kernel identity (exact, any `Y`).**
`(1−γ)(1−Π) W_K = (1−Π) Z_K − Σ_{k< K} ((k+1)(k+2)/2)(−1)^{k+1} (1−Π) E_{k+1}
  − (−1)^K (1−Π)((K(K+1)/2) Y_{K+1} + ((K+1)(K+2)/2) γ Y_K)`. -/
theorem sub_offdiagInverseProjection_weightedSeries (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (γ : ℝ) (Y : ℕ → Mat d) (K : ℕ) :
    (1 - γ) • (weightedSeries Y K - offdiagInverseProjection v (weightedSeries Y K)) =
      (alternatingSeries Y K - offdiagInverseProjection v (alternatingSeries Y K)) -
        ∑ k ∈ Finset.range K, ((((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * (-1 : ℝ) ^ (k + 1)) •
          (mpForcing v γ Y k - offdiagInverseProjection v (mpForcing v γ Y k)) -
        (-1 : ℝ) ^ K • ((((K : ℝ) * ((K : ℝ) + 1)) / 2) •
            (Y (K + 1) - offdiagInverseProjection v (Y (K + 1))) +
          ((((K : ℝ) + 1) * ((K : ℝ) + 2) / 2) * γ) •
            (Y K - offdiagInverseProjection v (Y K))) := by
  have hW : weightedSeries Y K - offdiagInverseProjection v (weightedSeries Y K) =
      ∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 1) * (-1 : ℝ) ^ k) •
        (Y k - offdiagInverseProjection v (Y k)) :=
    sum_smul_sub_offdiagInverseProjection v _ (fun k => ((k : ℝ) + 1) * (-1 : ℝ) ^ k) Y
  have hZ : alternatingSeries Y K - offdiagInverseProjection v (alternatingSeries Y K) =
      ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k • (Y k - offdiagInverseProjection v (Y k)) :=
    sum_smul_sub_offdiagInverseProjection v _ (fun k => (-1 : ℝ) ^ k) Y
  rw [hW, hZ]
  simp only [sub_offdiagInverseProjection_mpForcing v hG]
  exact weighted_sum_eq_jacobi γ (fun k => Y k - offdiagInverseProjection v (Y k)) K

/-- **Type-(a) receiver identity (exact, any `Y`).** The static part is `Z_K/(1−γ) − W_K`; every
other term is a receiver (`1 − Π`, `𝓡`, `𝓡 𝓡`) applied to `C₀`, `E_{k+1}` or the tails
`Y_K, Y_{K+1}`, since `P Z_K = C₀ + Σ_{k< K} (−1)^{k+1} E_{k+1} + 𝒯_K`. -/
theorem offdiagReceiver_eq_typeA (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) {γ : ℝ} (hγ : γ ≠ 1) (Y : ℕ → Mat d) (K : ℕ) :
    offdiagReceiver v (Y 0) =
      (1 - γ)⁻¹ • (alternatingSeries Y K -
          offdiagReceiver v (offdiagLiftConstraint v (alternatingSeries Y K)) -
          ∑ k ∈ Finset.range K, ((((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * (-1 : ℝ) ^ (k + 1)) •
            (mpForcing v γ Y k - offdiagInverseProjection v (mpForcing v γ Y k)) -
          (-1 : ℝ) ^ K • ((((K : ℝ) * ((K : ℝ) + 1)) / 2) •
              (Y (K + 1) - offdiagInverseProjection v (Y (K + 1))) +
            ((((K : ℝ) + 1) * ((K : ℝ) + 2) / 2) * γ) •
              (Y K - offdiagInverseProjection v (Y K)))) -
        weightedSeries Y K +
        (1 - γ) • offdiagReceiver v (offdiagReceiver v
          (offdiagLiftConstraint v (alternatingSeries Y K))) +
        offdiagReceiver v (seedForcing v γ Y) +
        ∑ k ∈ Finset.range K, (((k : ℝ) + 2) * (-1 : ℝ) ^ (k + 1)) •
          offdiagReceiver v (mpForcing v γ Y k) +
        (-1 : ℝ) ^ K • (((K : ℝ) + 1) • offdiagReceiver v (Y (K + 1)) +
          (((K : ℝ) + 2) * γ) • offdiagReceiver v (Y K)) := by
  have h1γ : (1 - γ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
  have hPW := congrArg R (offdiagLiftConstraint_weightedSeries v γ Y K)
  simp only [map_add, map_sub, map_smul, map_sum] at hPW
  simp only [hR] at hPW
  rw [← offdiagInverseProjection_eq_offdiagReceiver v hG] at hPW
  have hRZ : offdiagReceiver v (alternatingSeries Y K) =
      offdiagReceiver v (offdiagReceiver v (offdiagLiftConstraint v (alternatingSeries Y K))) := by
    rw [← offdiagInverseProjection_eq_offdiagReceiver v hG,
      offdiagReceiver_offdiagInverseProjection v hG]
  rw [hRZ] at hPW
  have hKW := sub_offdiagInverseProjection_weightedSeries v hG γ Y K
  rw [offdiagInverseProjection_eq_offdiagReceiver v hG (alternatingSeries Y K)] at hKW
  have hWW : weightedSeries Y K - offdiagInverseProjection v (weightedSeries Y K) =
      (1 - γ)⁻¹ • ((1 - γ) • (weightedSeries Y K -
        offdiagInverseProjection v (weightedSeries Y K))) := by
    rw [smul_smul, inv_mul_cancel₀ h1γ, one_smul]
  rw [hKW] at hWW
  linear_combination (norm := module) hPW + hWW

/-! ## Type (b): `P Y₀ = Y₁ + (1+γ) Y₀ + F₀` -/

/-- The MP residuals from `Y_{−1} = 0`: `F₀ = P Y₀ − Y₁ − (1+γ) Y₀` and
`F_{k+1} = mpForcing v γ Y k = P Y_{k+1} − Y_{k+2} − (1+γ) Y_{k+1} − γ Y_k`. -/
noncomputable def mpResidual (v : Fin m → Fin d → ℝ) (γ : ℝ) (Y : ℕ → Mat d) : ℕ → Mat d
  | 0 => offdiagLiftConstraint v (Y 0) - Y 1 - (1 + γ) • Y 0
  | k + 1 => mpForcing v γ Y k

/-- The MP residuals of a symmetric sequence are symmetric. -/
theorem mpResidual_isSymm (v : Fin m → Fin d → ℝ) (γ : ℝ) {Y : ℕ → Mat d}
    (hY : ∀ k, (Y k).IsSymm) (k : ℕ) : (mpResidual v γ Y k).IsSymm :=
  match k with
  | 0 => ((HorizontalMPEvolution.offdiagLiftConstraint_isSymm_apply v (Y 0)).sub (hY 1)).sub
      ((hY 0).smul (1 + γ))
  | k + 1 => mpForcing_isSymm v γ hY k

/-- `(1 − Π) F₀` through the kernel parts of `Y`. -/
private theorem sub_offdiagInverseProjection_mpResidual_zero (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (γ : ℝ) (Y : ℕ → Mat d) :
    mpResidual v γ Y 0 - offdiagInverseProjection v (mpResidual v γ Y 0) =
      -((Y 1 - offdiagInverseProjection v (Y 1)) +
        (1 + γ) • (Y 0 - offdiagInverseProjection v (Y 0))) := by
  simp only [mpResidual, map_sub, map_smul, offdiagInverseProjection_offdiagLiftConstraint v hG]
  module

/-- **Type-(b) kernel identity (exact, any `Y`).**
`(1−Π) Y₀ = −Σ_{k≤ K} (−1)^k (1−Π) F_k − (1−Π) 𝒯_K`. -/
theorem sub_offdiagInverseProjection_eq_typeB (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (γ : ℝ) (Y : ℕ → Mat d) (K : ℕ) :
    Y 0 - offdiagInverseProjection v (Y 0) =
      -∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k •
          (mpResidual v γ Y k - offdiagInverseProjection v (mpResidual v γ Y k)) -
        (seriesTail γ Y K - offdiagInverseProjection v (seriesTail γ Y K)) := by
  have h : ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k •
        -(mpResidual v γ Y k - offdiagInverseProjection v (mpResidual v γ Y k)) =
      (Y 0 - offdiagInverseProjection v (Y 0)) + (-1 : ℝ) ^ K •
        ((Y (K + 1) - offdiagInverseProjection v (Y (K + 1))) +
          γ • (Y K - offdiagInverseProjection v (Y K))) :=
    alternating_sum_mpStep γ (fun k => Y k - offdiagInverseProjection v (Y k))
      (fun k => -(mpResidual v γ Y k - offdiagInverseProjection v (mpResidual v γ Y k)))
      (by simp only [sub_offdiagInverseProjection_mpResidual_zero v hG, neg_neg])
      (fun k => by simp only [mpResidual, sub_offdiagInverseProjection_mpForcing v hG]; module) K
  simp only [smul_neg, Finset.sum_neg_distrib] at h
  rw [sub_offdiagInverseProjection_seriesTail]
  linear_combination (norm := module) (-1 : ℝ) • h

/-- **Type-(b) receiver identity (exact, any `Y`).** The static part is `Z_K`; the rest are
receivers applied to the residuals `F_k` and to the tails. -/
theorem offdiagReceiver_eq_typeB (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) {γ : ℝ} (hγ : γ ≠ 1) (Y : ℕ → Mat d) (K : ℕ) :
    offdiagReceiver v (Y 0) =
      alternatingSeries Y K -
        ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k • offdiagReceiver v (mpResidual v γ Y k) -
        offdiagReceiver v (seriesTail γ Y K) +
        (1 - γ)⁻¹ • (∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 1) * (-1 : ℝ) ^ k) •
            (mpResidual v γ Y k - offdiagInverseProjection v (mpResidual v γ Y k)) +
          (-1 : ℝ) ^ K • (((K : ℝ) + 1) • (Y (K + 1) - offdiagInverseProjection v (Y (K + 1))) +
            (((K : ℝ) + 2) * γ) • (Y K - offdiagInverseProjection v (Y K)))) := by
  have h1γ : (1 - γ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
  -- `P Z_K = Y₀ + Σ_{k≤ K} (−1)^k F_k + 𝒯_K`
  have hs : ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k •
        (offdiagLiftConstraint v (Y k) - mpResidual v γ Y k) =
      Y 0 + (-1 : ℝ) ^ K • (Y (K + 1) + γ • Y K) :=
    alternating_sum_mpStep γ Y (fun k => offdiagLiftConstraint v (Y k) - mpResidual v γ Y k)
      (by simp only [mpResidual]; module)
      (fun k => by simp only [mpResidual, mpForcing]; module) K
  have hsplit : offdiagLiftConstraint v (alternatingSeries Y K) =
      ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k •
          (offdiagLiftConstraint v (Y k) - mpResidual v γ Y k) +
        ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k • mpResidual v γ Y k :=
    offdiagLiftConstraint_sum_smul v _ (fun k => (-1 : ℝ) ^ k) Y (mpResidual v γ Y)
  have hPZ : offdiagLiftConstraint v (alternatingSeries Y K) =
      Y 0 + ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k • mpResidual v γ Y k +
        seriesTail γ Y K := by
    rw [hsplit, hs, seriesTail]
    abel
  -- `Π Z_K = 𝓡 Y₀ + Σ (−1)^k 𝓡 F_k + 𝓡 𝒯_K`
  have hPiZ := congrArg R hPZ
  simp only [map_add, map_sum, map_smul] at hPiZ
  simp only [hR] at hPiZ
  rw [← offdiagInverseProjection_eq_offdiagReceiver v hG] at hPiZ
  -- `(1−γ)(1−Π) Z_K = −Σ (k+1)(−1)^k (1−Π) F_k − (−1)^K (1−Π)((K+1) Y_{K+1} + (K+2)γ Y_K)`
  have hq : (1 - γ) • ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k •
        (Y k - offdiagInverseProjection v (Y k)) =
      ∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 1) * (-1 : ℝ) ^ k) •
          -(mpResidual v γ Y k - offdiagInverseProjection v (mpResidual v γ Y k)) -
        (-1 : ℝ) ^ K • (((K : ℝ) + 1) • (Y (K + 1) - offdiagInverseProjection v (Y (K + 1))) +
          (((K : ℝ) + 2) * γ) • (Y K - offdiagInverseProjection v (Y K))) :=
    alternating_sum_eq_weighted_sum_mpStep γ (fun k => Y k - offdiagInverseProjection v (Y k))
      (fun k => -(mpResidual v γ Y k - offdiagInverseProjection v (mpResidual v γ Y k)))
      (by simp only [sub_offdiagInverseProjection_mpResidual_zero v hG, neg_neg])
      (fun k => by simp only [mpResidual, sub_offdiagInverseProjection_mpForcing v hG]; module) K
  have hZq : alternatingSeries Y K - offdiagInverseProjection v (alternatingSeries Y K) =
      ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k • (Y k - offdiagInverseProjection v (Y k)) :=
    sum_smul_sub_offdiagInverseProjection v _ (fun k => (-1 : ℝ) ^ k) Y
  rw [← hZq] at hq
  simp only [smul_neg, Finset.sum_neg_distrib] at hq
  have hZZ : alternatingSeries Y K - offdiagInverseProjection v (alternatingSeries Y K) =
      (1 - γ)⁻¹ • ((1 - γ) • (alternatingSeries Y K -
        offdiagInverseProjection v (alternatingSeries Y K))) := by
    rw [smul_smul, inv_mul_cancel₀ h1γ, one_smul]
  rw [hq] at hZZ
  linear_combination (norm := module) (-1 : ℝ) • hPiZ - hZZ

/-! ## Window assemblies -/

/-- On the window `γ ≤ 3/4`, `|(1 − γ)⁻¹| ≤ 4`. -/
private theorem abs_inv_one_sub_le_four {γ : ℝ} (hγ1 : γ ≤ 3 / 4) : |(1 - γ)⁻¹| ≤ 4 := by
  rw [abs_of_pos (inv_pos.mpr (by linarith : (0 : ℝ) < 1 - γ)),
    inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- The MP residuals of an off-diagonal sequence are off-diagonal. -/
private theorem mpResidual_offDiag (v : Fin m → Fin d → ℝ) (γ : ℝ) (Y : ℕ → Mat d)
    (hYo : ∀ k, offdiagProjection d (Y k) = Y k) :
    ∀ k, offdiagProjection d (mpResidual v γ Y k) = mpResidual v γ Y k
  | 0 => by simp only [mpResidual, map_sub, map_smul, offdiagLiftConstraint_offDiag, hYo]
  | k + 1 => mpForcing_offDiag v γ Y hYo k

/-- **Type (b) on the window.** If the residuals `F₀ = mpResidual 0`, `E_{k+1}` (`k < K`) and
the tails `Y_K, Y_{K+1}` have Frobenius norm `≤ ρ`, then `(1−Π) Y₀` is `≤ 2(K+3)ρ` and the
receiver part is `Z_K` up to `2100 (K+3)² ρ`. -/
theorem qfBound_typeB (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hW : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (Y : ℕ → Mat d) (hYs : ∀ k, (Y k).IsSymm) (hYo : ∀ k, offdiagProjection d (Y k) = Y k)
    (K : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hC : frobInner (mpResidual v γ Y 0) (mpResidual v γ Y 0) ≤ ρ ^ 2)
    (hE : ∀ k < K, frobInner (mpForcing v γ Y k) (mpForcing v γ Y k) ≤ ρ ^ 2)
    (hT0 : frobInner (Y K) (Y K) ≤ ρ ^ 2) (hT1 : frobInner (Y (K + 1)) (Y (K + 1)) ≤ ρ ^ 2) :
    QFBound (Y 0 - offdiagInverseProjection v (Y 0)) (2 * ((K : ℝ) + 3) * ρ) ∧
      QFBound (offdiagReceiver v (Y 0) - alternatingSeries Y K)
        (2100 * ((K : ℝ) + 3) ^ 2 * ρ) := by
  have hG : IsUnit (offdiagGram v).det := MPInverse.isUnit_det_of_mp_window hγ hγ1 hW
  have hγ0 : 0 ≤ γ := by linarith
  have hγne : γ ≠ 1 := by intro h; linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h2ρ : 0 ≤ 2 * ρ := by positivity
  have h2000ρ : 0 ≤ 2000 * ρ := by positivity
  have hcγ : |γ| ≤ 1 := by rw [abs_of_nonneg hγ0]; linarith
  have hR1 : ∀ X : Mat d, X.IsSymm → offdiagProjection d X = X → frobInner X X ≤ ρ ^ 2 →
      QFBound (X - offdiagInverseProjection v X) (2 * ρ) :=
    fun X hs ho hf => qfBound_sub_offdiagInverseProjection v hG hs ho hρ hf
  have hR2 : ∀ X : Mat d, offdiagProjection d X = X → frobInner X X ≤ ρ ^ 2 →
      QFBound (offdiagReceiver v X) (2000 * ρ) :=
    fun X ho hf => qfBound_offdiagReceiver v hγ hγ1 hW ho hρ hf
  have hF : ∀ k < K + 1, frobInner (mpResidual v γ Y k) (mpResidual v γ Y k) ≤ ρ ^ 2 := by
    intro k hk
    cases k with
    | zero => exact hC
    | succ j => exact hE j (by omega)
  have hFs := mpResidual_isSymm v γ hYs
  have hFo := mpResidual_offDiag v γ Y hYo
  refine ⟨?_, ?_⟩
  · have hKS : QFBound (∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k •
        (mpResidual v γ Y k - offdiagInverseProjection v (mpResidual v γ Y k)))
        (((K + 1 : ℕ) : ℝ) * (1 * (2 * ρ))) :=
      qfBound_sum_range fun k hk => qfBound_smul_of_abs_le (hR1 _ (hFs k) (hFo k) (hF k hk))
        h2ρ (abs_neg_one_pow k).le
    have hKT : QFBound ((-1 : ℝ) ^ K • ((Y (K + 1) - offdiagInverseProjection v (Y (K + 1))) +
        γ • (Y K - offdiagInverseProjection v (Y K)))) (1 * (2 * ρ + 1 * (2 * ρ))) :=
      qfBound_smul_of_abs_le ((hR1 _ (hYs _) (hYo _) hT1).add
        (qfBound_smul_of_abs_le (hR1 _ (hYs _) (hYo _) hT0) h2ρ hcγ)) (by positivity)
        (abs_neg_one_pow K).le
    rw [sub_offdiagInverseProjection_eq_typeB v hG γ Y K, sub_offdiagInverseProjection_seriesTail]
    refine (hKS.neg.sub hKT).mono ?_
    push_cast
    nlinarith [mul_nonneg hK0 hρ]
  · have h4 : |(1 - γ)⁻¹| ≤ 4 := abs_inv_one_sub_le_four hγ1
    obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
    have hid : offdiagReceiver v (Y 0) - alternatingSeries Y K =
        -(∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k • offdiagReceiver v (mpResidual v γ Y k)) -
          (-1 : ℝ) ^ K • (offdiagReceiver v (Y (K + 1)) + γ • offdiagReceiver v (Y K)) +
          (1 - γ)⁻¹ • (∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 1) * (-1 : ℝ) ^ k) •
              (mpResidual v γ Y k - offdiagInverseProjection v (mpResidual v γ Y k)) +
            (-1 : ℝ) ^ K • (((K : ℝ) + 1) •
                (Y (K + 1) - offdiagInverseProjection v (Y (K + 1))) +
              (((K : ℝ) + 2) * γ) • (Y K - offdiagInverseProjection v (Y K)))) := by
      have hT : offdiagReceiver v (seriesTail γ Y K) =
          (-1 : ℝ) ^ K • (offdiagReceiver v (Y (K + 1)) + γ • offdiagReceiver v (Y K)) := by
        rw [seriesTail, ← hR, map_smul, map_add, map_smul, hR, hR]
      rw [offdiagReceiver_eq_typeB v hG hγne Y K, hT]
      module
    rw [hid]
    have hRS : QFBound (∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k •
        offdiagReceiver v (mpResidual v γ Y k)) (((K + 1 : ℕ) : ℝ) * (1 * (2000 * ρ))) :=
      qfBound_sum_range fun k hk => qfBound_smul_of_abs_le (hR2 _ (hFo k) (hF k hk)) h2000ρ
        (abs_neg_one_pow k).le
    have hRT : QFBound ((-1 : ℝ) ^ K •
        (offdiagReceiver v (Y (K + 1)) + γ • offdiagReceiver v (Y K)))
        (1 * (2000 * ρ + 1 * (2000 * ρ))) :=
      qfBound_smul_of_abs_le ((hR2 _ (hYo _) hT1).add
        (qfBound_smul_of_abs_le (hR2 _ (hYo _) hT0) h2000ρ hcγ)) (by positivity)
        (abs_neg_one_pow K).le
    have hWS : QFBound (∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 1) * (-1 : ℝ) ^ k) •
        (mpResidual v γ Y k - offdiagInverseProjection v (mpResidual v γ Y k)))
        (((K + 1 : ℕ) : ℝ) * (((K : ℝ) + 1) * (2 * ρ))) :=
      qfBound_sum_range fun k hk => qfBound_smul_of_abs_le (hR1 _ (hFs k) (hFo k) (hF k hk))
        h2ρ (by
          rw [abs_mul, abs_neg_one_pow, mul_one, abs_of_nonneg (by positivity)]
          have hk' : (k : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp hk
          linarith)
    have hWT : QFBound ((-1 : ℝ) ^ K • (((K : ℝ) + 1) •
          (Y (K + 1) - offdiagInverseProjection v (Y (K + 1))) +
        (((K : ℝ) + 2) * γ) • (Y K - offdiagInverseProjection v (Y K))))
        (1 * (((K : ℝ) + 1) * (2 * ρ) + ((K : ℝ) + 2) * (2 * ρ))) :=
      qfBound_smul_of_abs_le ((qfBound_smul_of_abs_le (hR1 _ (hYs _) (hYo _) hT1) h2ρ
          (by rw [abs_of_nonneg (by positivity)])).add
        (qfBound_smul_of_abs_le (hR1 _ (hYs _) (hYo _) hT0) h2ρ
          (by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) + 2)]
            exact mul_le_of_le_one_right (by positivity) hcγ))) (by positivity)
        (abs_neg_one_pow K).le
    have hsm := qfBound_smul_of_abs_le (hWS.add hWT) (by positivity) h4
    refine ((hRS.neg.sub hRT).add hsm).mono ?_
    push_cast
    nlinarith [mul_nonneg hK0 hρ, mul_nonneg (mul_nonneg hK0 hK0) hρ]

/-- **Type (a) on the window.** If `C₀ = seedForcing`, `E_{k+1}` (`k < K`) and the tails
`Y_K, Y_{K+1}` have Frobenius norm `≤ ρ`, then the kernel part is `(1−γ) Z_K` up to
`2100 (K+3)² ρ` and the receiver part is `Z_K/(1−γ) − W_K` up to `500000 (K+3)³ ρ`. -/
theorem qfBound_typeA (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hW : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (Y : ℕ → Mat d) (hYs : ∀ k, (Y k).IsSymm) (hYo : ∀ k, offdiagProjection d (Y k) = Y k)
    (K : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hC : frobInner (seedForcing v γ Y) (seedForcing v γ Y) ≤ ρ ^ 2)
    (hE : ∀ k < K, frobInner (mpForcing v γ Y k) (mpForcing v γ Y k) ≤ ρ ^ 2)
    (hT0 : frobInner (Y K) (Y K) ≤ ρ ^ 2) (hT1 : frobInner (Y (K + 1)) (Y (K + 1)) ≤ ρ ^ 2) :
    QFBound (Y 0 - offdiagInverseProjection v (Y 0) - (1 - γ) • alternatingSeries Y K)
        (2100 * ((K : ℝ) + 3) ^ 2 * ρ) ∧
      QFBound (offdiagReceiver v (Y 0) -
          ((1 - γ)⁻¹ • alternatingSeries Y K - weightedSeries Y K))
        (500000 * ((K : ℝ) + 3) ^ 3 * ρ) := by
  have hG : IsUnit (offdiagGram v).det := MPInverse.isUnit_det_of_mp_window hγ hγ1 hW
  have hγ0 : 0 ≤ γ := by linarith
  have hγne : γ ≠ 1 := by intro h; linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h2ρ : 0 ≤ 2 * ρ := by positivity
  have h2000ρ : 0 ≤ 2000 * ρ := by positivity
  have hcγ : |γ| ≤ 1 := by rw [abs_of_nonneg hγ0]; linarith
  have hc1 : |1 - γ| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hR1 : ∀ X : Mat d, X.IsSymm → offdiagProjection d X = X → frobInner X X ≤ ρ ^ 2 →
      QFBound (X - offdiagInverseProjection v X) (2 * ρ) :=
    fun X hs ho hf => qfBound_sub_offdiagInverseProjection v hG hs ho hρ hf
  have hR2 : ∀ X : Mat d, offdiagProjection d X = X → frobInner X X ≤ ρ ^ 2 →
      QFBound (offdiagReceiver v X) (2000 * ρ) :=
    fun X ho hf => qfBound_offdiagReceiver v hγ hγ1 hW ho hρ hf
  have hEs := mpForcing_isSymm v γ hYs
  have hEo := mpForcing_offDiag v γ Y hYo
  have hCo := seedForcing_offDiag v γ Y hYo
  obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
  have hRsplit : offdiagReceiver v (offdiagLiftConstraint v (alternatingSeries Y K)) =
      offdiagReceiver v (seedForcing v γ Y) +
        ∑ k ∈ Finset.range K, (-1 : ℝ) ^ (k + 1) • offdiagReceiver v (mpForcing v γ Y k) +
        (-1 : ℝ) ^ K • (offdiagReceiver v (Y (K + 1)) + γ • offdiagReceiver v (Y K)) := by
    rw [offdiagLiftConstraint_alternatingSeries v γ Y K]
    simp only [← hR, seriesTail, map_add, map_sum, map_smul]
  have hRRsplit : offdiagReceiver v (offdiagReceiver v
      (offdiagLiftConstraint v (alternatingSeries Y K))) =
      offdiagReceiver v (offdiagReceiver v (seedForcing v γ Y)) +
        ∑ k ∈ Finset.range K, (-1 : ℝ) ^ (k + 1) •
          offdiagReceiver v (offdiagReceiver v (mpForcing v γ Y k)) +
        (-1 : ℝ) ^ K • (offdiagReceiver v (offdiagReceiver v (Y (K + 1))) +
          γ • offdiagReceiver v (offdiagReceiver v (Y K))) := by
    rw [hRsplit]
    simp only [← hR, map_add, map_sum, map_smul]
  have hRC := hR2 _ hCo hC
  have hRE : QFBound (∑ k ∈ Finset.range K, (-1 : ℝ) ^ (k + 1) •
      offdiagReceiver v (mpForcing v γ Y k)) ((K : ℝ) * (1 * (2000 * ρ))) :=
    qfBound_sum_range fun k hk => qfBound_smul_of_abs_le (hR2 _ (hEo k) (hE k hk)) h2000ρ
      (abs_neg_one_pow (k + 1)).le
  have hRT : QFBound ((-1 : ℝ) ^ K •
      (offdiagReceiver v (Y (K + 1)) + γ • offdiagReceiver v (Y K)))
      (1 * (2000 * ρ + 1 * (2000 * ρ))) :=
    qfBound_smul_of_abs_le ((hR2 _ (hYo _) hT1).add
      (qfBound_smul_of_abs_le (hR2 _ (hYo _) hT0) h2000ρ hcγ)) (by positivity)
      (abs_neg_one_pow K).le
  have hRPZ := (hRC.add hRE).add hRT
  refine ⟨?_, ?_⟩
  · have hid : Y 0 - offdiagInverseProjection v (Y 0) - (1 - γ) • alternatingSeries Y K =
        -((1 - γ) • (offdiagReceiver v (seedForcing v γ Y) +
          ∑ k ∈ Finset.range K, (-1 : ℝ) ^ (k + 1) • offdiagReceiver v (mpForcing v γ Y k) +
          (-1 : ℝ) ^ K • (offdiagReceiver v (Y (K + 1)) + γ • offdiagReceiver v (Y K)))) +
        (γ * (-1 : ℝ) ^ K) • (Y K - offdiagInverseProjection v (Y K)) +
        ∑ k ∈ Finset.range K, (((k : ℝ) + 1) * (-1 : ℝ) ^ (k + 1)) •
          (mpForcing v γ Y k - offdiagInverseProjection v (mpForcing v γ Y k)) +
        (K : ℝ) • ((-1 : ℝ) ^ K • ((Y (K + 1) - offdiagInverseProjection v (Y (K + 1))) +
          γ • (Y K - offdiagInverseProjection v (Y K)))) := by
      rw [sub_offdiagInverseProjection_eq_jacobi v hG γ Y K, hRsplit,
        sub_offdiagInverseProjection_seriesTail]
      module
    rw [hid]
    have hcγK : |γ * (-1 : ℝ) ^ K| ≤ 1 := by
      rw [abs_mul, abs_neg_one_pow, mul_one]
      exact hcγ
    have hcK : |(K : ℝ)| ≤ K := (Nat.abs_cast K).le
    have hck : ∀ k < K, |((k : ℝ) + 1) * (-1 : ℝ) ^ (k + 1)| ≤ K := by
      intro k hk
      rw [abs_mul, abs_neg_one_pow, mul_one,
        abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)]
      exact_mod_cast Nat.succ_le_of_lt hk
    have hB1 := qfBound_smul_of_abs_le hRPZ (by positivity) hc1
    have hB2 := qfBound_smul_of_abs_le (hR1 _ (hYs K) (hYo K) hT0) h2ρ hcγK
    have hB3 : QFBound (∑ k ∈ Finset.range K, (((k : ℝ) + 1) * (-1 : ℝ) ^ (k + 1)) •
        (mpForcing v γ Y k - offdiagInverseProjection v (mpForcing v γ Y k)))
        ((K : ℝ) * ((K : ℝ) * (2 * ρ))) :=
      qfBound_sum_range fun k hk => qfBound_smul_of_abs_le
        (hR1 _ (hEs k) (hEo k) (hE k hk)) h2ρ (hck k hk)
    have hB4 := qfBound_smul_of_abs_le (qfBound_smul_of_abs_le
      ((hR1 _ (hYs _) (hYo _) hT1).add (qfBound_smul_of_abs_le (hR1 _ (hYs _) (hYo _) hT0) h2ρ hcγ))
      (by positivity) (abs_neg_one_pow K).le) (by positivity) hcK
    refine (((hB1.neg.add hB2).add hB3).add hB4).mono ?_
    nlinarith [mul_nonneg hK0 hρ, mul_nonneg (mul_nonneg hK0 hK0) hρ]
  · have h4 : |(1 - γ)⁻¹| ≤ 4 := abs_inv_one_sub_le_four hγ1
    have hid : offdiagReceiver v (Y 0) -
        ((1 - γ)⁻¹ • alternatingSeries Y K - weightedSeries Y K) =
        (1 - γ)⁻¹ • (-(offdiagReceiver v (seedForcing v γ Y) +
            ∑ k ∈ Finset.range K, (-1 : ℝ) ^ (k + 1) • offdiagReceiver v (mpForcing v γ Y k) +
            (-1 : ℝ) ^ K • (offdiagReceiver v (Y (K + 1)) + γ • offdiagReceiver v (Y K))) -
          ∑ k ∈ Finset.range K, ((((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * (-1 : ℝ) ^ (k + 1)) •
            (mpForcing v γ Y k - offdiagInverseProjection v (mpForcing v γ Y k)) -
          (-1 : ℝ) ^ K • ((((K : ℝ) * ((K : ℝ) + 1)) / 2) •
              (Y (K + 1) - offdiagInverseProjection v (Y (K + 1))) +
            ((((K : ℝ) + 1) * ((K : ℝ) + 2) / 2) * γ) •
              (Y K - offdiagInverseProjection v (Y K)))) +
        (1 - γ) • (offdiagReceiver v (offdiagReceiver v (seedForcing v γ Y)) +
          ∑ k ∈ Finset.range K, (-1 : ℝ) ^ (k + 1) •
            offdiagReceiver v (offdiagReceiver v (mpForcing v γ Y k)) +
          (-1 : ℝ) ^ K • (offdiagReceiver v (offdiagReceiver v (Y (K + 1))) +
            γ • offdiagReceiver v (offdiagReceiver v (Y K)))) +
        offdiagReceiver v (seedForcing v γ Y) +
        ∑ k ∈ Finset.range K, (((k : ℝ) + 2) * (-1 : ℝ) ^ (k + 1)) •
          offdiagReceiver v (mpForcing v γ Y k) +
        (-1 : ℝ) ^ K • (((K : ℝ) + 1) • offdiagReceiver v (Y (K + 1)) +
          (((K : ℝ) + 2) * γ) • offdiagReceiver v (Y K)) := by
      rw [offdiagReceiver_eq_typeA v hG hγne Y K, hRRsplit, hRsplit]
      module
    rw [hid]
    have hck2 : ∀ k < K, |(((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * (-1 : ℝ) ^ (k + 1)| ≤
        (K : ℝ) * ((K : ℝ) + 1) / 2 := by
      intro k hk
      rw [abs_mul, abs_neg_one_pow, mul_one, abs_of_nonneg (by positivity)]
      have hk' : (k : ℝ) + 1 ≤ K := by exact_mod_cast Nat.succ_le_of_lt hk
      nlinarith
    have hck3 : ∀ k < K, |((k : ℝ) + 2) * (-1 : ℝ) ^ (k + 1)| ≤ (K : ℝ) + 1 := by
      intro k hk
      rw [abs_mul, abs_neg_one_pow, mul_one, abs_of_nonneg (by positivity)]
      have hk' : (k : ℝ) + 1 ≤ K := by exact_mod_cast Nat.succ_le_of_lt hk
      linarith
    have hS1 : QFBound (∑ k ∈ Finset.range K,
        ((((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * (-1 : ℝ) ^ (k + 1)) •
          (mpForcing v γ Y k - offdiagInverseProjection v (mpForcing v γ Y k)))
        ((K : ℝ) * ((K : ℝ) * ((K : ℝ) + 1) / 2 * (2 * ρ))) :=
      qfBound_sum_range fun k hk => qfBound_smul_of_abs_le
        (hR1 _ (hEs k) (hEo k) (hE k hk)) h2ρ (hck2 k hk)
    have hT1' : QFBound ((-1 : ℝ) ^ K • ((((K : ℝ) * ((K : ℝ) + 1)) / 2) •
          (Y (K + 1) - offdiagInverseProjection v (Y (K + 1))) +
        ((((K : ℝ) + 1) * ((K : ℝ) + 2) / 2) * γ) • (Y K - offdiagInverseProjection v (Y K))))
        (1 * ((K : ℝ) * ((K : ℝ) + 1) / 2 * (2 * ρ) +
          ((K : ℝ) + 1) * ((K : ℝ) + 2) / 2 * (2 * ρ))) :=
      qfBound_smul_of_abs_le ((qfBound_smul_of_abs_le (hR1 _ (hYs _) (hYo _) hT1) h2ρ
          (by rw [abs_of_nonneg (by positivity)])).add
        (qfBound_smul_of_abs_le (hR1 _ (hYs _) (hYo _) hT0) h2ρ
          (by
            rw [abs_mul, abs_of_nonneg (by positivity :
              (0 : ℝ) ≤ ((K : ℝ) + 1) * ((K : ℝ) + 2) / 2)]
            exact mul_le_of_le_one_right (by positivity) hcγ))) (by positivity)
        (abs_neg_one_pow K).le
    have hinner := qfBound_smul_of_abs_le ((hRPZ.neg.sub hS1).sub hT1') (by positivity) h4
    have hRRC := qfBound_offdiagReceiver_offdiagReceiver v hγ hγ1 hW hCo hρ hC
    have hRRE : QFBound (∑ k ∈ Finset.range K, (-1 : ℝ) ^ (k + 1) •
        offdiagReceiver v (offdiagReceiver v (mpForcing v γ Y k)))
        ((K : ℝ) * (1 * (2000 * (2000 * ρ)))) :=
      qfBound_sum_range fun k hk => qfBound_smul_of_abs_le
        (qfBound_offdiagReceiver_offdiagReceiver v hγ hγ1 hW (hEo k) hρ (hE k hk))
        (by positivity) (abs_neg_one_pow (k + 1)).le
    have hRRT : QFBound ((-1 : ℝ) ^ K • (offdiagReceiver v (offdiagReceiver v (Y (K + 1))) +
        γ • offdiagReceiver v (offdiagReceiver v (Y K))))
        (1 * (2000 * (2000 * ρ) + 1 * (2000 * (2000 * ρ)))) :=
      qfBound_smul_of_abs_le
        ((qfBound_offdiagReceiver_offdiagReceiver v hγ hγ1 hW (hYo _) hρ hT1).add
          (qfBound_smul_of_abs_le
            (qfBound_offdiagReceiver_offdiagReceiver v hγ hγ1 hW (hYo _) hρ hT0)
            (by positivity) hcγ)) (by positivity) (abs_neg_one_pow K).le
    have hRR := qfBound_smul_of_abs_le ((hRRC.add hRRE).add hRRT) (by positivity) hc1
    have hS2 : QFBound (∑ k ∈ Finset.range K, (((k : ℝ) + 2) * (-1 : ℝ) ^ (k + 1)) •
        offdiagReceiver v (mpForcing v γ Y k)) ((K : ℝ) * (((K : ℝ) + 1) * (2000 * ρ))) :=
      qfBound_sum_range fun k hk => qfBound_smul_of_abs_le (hR2 _ (hEo k) (hE k hk)) h2000ρ
        (hck3 k hk)
    have hT2 : QFBound ((-1 : ℝ) ^ K • (((K : ℝ) + 1) • offdiagReceiver v (Y (K + 1)) +
        (((K : ℝ) + 2) * γ) • offdiagReceiver v (Y K)))
        (1 * (((K : ℝ) + 1) * (2000 * ρ) + ((K : ℝ) + 2) * (2000 * ρ))) :=
      qfBound_smul_of_abs_le ((qfBound_smul_of_abs_le (hR2 _ (hYo _) hT1) h2000ρ
          (by rw [abs_of_nonneg (by positivity)])).add
        (qfBound_smul_of_abs_le (hR2 _ (hYo _) hT0) h2000ρ
          (by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) + 2)]
            exact mul_le_of_le_one_right (by positivity) hcγ))) (by positivity)
        (abs_neg_one_pow K).le
    refine ((((hinner.add hRR).add hRC).add hS2).add hT2).mono ?_
    nlinarith [mul_nonneg hK0 hρ, mul_nonneg (mul_nonneg hK0 hK0) hρ,
      mul_nonneg (mul_nonneg (mul_nonneg hK0 hK0) hK0) hρ]

end EllipsoidFitting.Graph.JacobiKernel

/-! ## The exact seed decomposition

Here the cap is `L + 2` (`L : ℕ`), the cut multipliers are `c_l = rawPathCutMultiplier γ (L + 2) l`
and the raw seed polynomial is `p = seedRawInversePolynomial γ (L + 2)`. -/

namespace EllipsoidFitting.Graph.RemainingScaffold

open JacobiKernel CompressedLiftGram WrapTelescope VerticalRawEvaluation

/-- The cut multipliers on an alternating sequence:
`Σ_{l≤ L+2} c_l (−1)^l q_l = Σ_{l≤ L} (−1)^l q_l + ((1−2γ)/(1−γ)²) (−1)^{L+1} q_{L+1}
  + (1−γ)^{−2} (−1)^{L+2} q_{L+2}`. -/
private theorem rawPathCut_alternating_sum {M : Type*} [AddCommGroup M] [Module ℝ M] {γ : ℝ}
    (hγ : γ ≠ 1) (q : ℕ → M) (L : ℕ) :
    ∑ l ∈ Finset.range (L + 3), (rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) • q l =
      (∑ l ∈ Finset.range (L + 1), (-1 : ℝ) ^ l • q l) +
        ((1 - 2 * γ) / (1 - γ) ^ 2) • ((-1 : ℝ) ^ (L + 1) • q (L + 1)) +
        (1 / (1 - γ) ^ 2) • ((-1 : ℝ) ^ (L + 2) • q (L + 2)) :=
  (Finset.sum_congr rfl fun _ _ => mul_smul _ _ _).trans
    (rawPathCut_sum γ hγ L (fun l => (-1 : ℝ) ^ l • q l))

/-- With `r` the MP step of `q`: `Σ_{l≤ L+2} c_l (−1)^l q_l
  = (1−γ)⁻¹ Σ_{l≤ L+1} (l+1)(−1)^l r_l + (−1)^L ((L+2)(1−γ)+1)/(1−γ)² (q_{L+2} + γ q_{L+1})`. -/
private theorem rawPathCut_alternating_sum_eq_sum_mpStep {M : Type*} [AddCommGroup M] [Module ℝ M]
    {γ : ℝ} (hγ : γ ≠ 1) (q r : ℕ → M) (hr0 : r 0 = q 1 + (1 + γ) • q 0)
    (hr : ∀ k, r (k + 1) = q (k + 2) + (1 + γ) • q (k + 1) + γ • q k) (L : ℕ) :
    ∑ l ∈ Finset.range (L + 3), (rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) • q l =
      (1 - γ)⁻¹ • ∑ l ∈ Finset.range (L + 2), (((l : ℝ) + 1) * (-1 : ℝ) ^ l) • r l +
        ((-1 : ℝ) ^ L * (((L : ℝ) + 2) * (1 - γ) + 1) / (1 - γ) ^ 2) •
          (q (L + 2) + γ • q (L + 1)) := by
  have h1γ : (1 - γ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  have hsplit : ∑ l ∈ Finset.range (L + 2), (((l : ℝ) + 1) * (-1 : ℝ) ^ l) • r l =
      ∑ l ∈ Finset.range (L + 1), (((l : ℝ) + 1) * (-1 : ℝ) ^ l) • r l +
        ((((L + 1 : ℕ) : ℝ) + 1) * (-1 : ℝ) ^ (L + 1)) • r (L + 1) :=
    Finset.sum_range_succ _ _
  have hw := alternating_sum_eq_weighted_sum_mpStep γ q r hr0 hr L
  have hX : ∑ l ∈ Finset.range (L + 1), (((l : ℝ) + 1) * (-1 : ℝ) ^ l) • r l =
      (1 - γ) • ∑ l ∈ Finset.range (L + 1), (-1 : ℝ) ^ l • q l +
        (-1 : ℝ) ^ L • (((L : ℝ) + 1) • q (L + 1) + (((L : ℝ) + 2) * γ) • q L) := by
    rw [hw]
    abel
  rw [rawPathCut_alternating_sum hγ, hsplit, hX, hr L]
  push_cast
  match_scalars <;> field_simp <;> ring

/-- For the MP step `y` of `x`: `Σ_{l≤ L+2} c_l (−1)^l y_l
  = x₀ + (−1)^L/(1−γ)² (x_{L+3} + 3γ x_{L+2} + 3γ² x_{L+1} + γ³ x_L)`. -/
private theorem rawPathCut_alternating_sum_mpStep {M : Type*} [AddCommGroup M] [Module ℝ M]
    {γ : ℝ} (hγ : γ ≠ 1) (x y : ℕ → M) (hy0 : y 0 = x 1 + (1 + γ) • x 0)
    (hy : ∀ k, y (k + 1) = x (k + 2) + (1 + γ) • x (k + 1) + γ • x k) (L : ℕ) :
    ∑ l ∈ Finset.range (L + 3), (rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) • y l =
      x 0 + ((-1 : ℝ) ^ L / (1 - γ) ^ 2) •
        (x (L + 3) + (3 * γ) • x (L + 2) + (3 * γ ^ 2) • x (L + 1) + γ ^ 3 • x L) := by
  have h1γ : (1 - γ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  have hy2 : y (L + 2) = x (L + 3) + (1 + γ) • x (L + 2) + γ • x (L + 1) := hy (L + 1)
  rw [rawPathCut_alternating_sum hγ, alternating_sum_mpStep γ x y hy0 hy L, hy L, hy2]
  match_scalars <;> field_simp <;> ring

/-- The seed decomposition for any sequence `g` with `g₀ = A η − B`: the cut sum
`Σ_{l≤ L+2} c_l (−1)^l g_l − A p(G) η` is a combination of `1 − Π` and `𝓡` of the MP residuals of
`g`, of `B` and of the tails, minus the polynomial error `A ((p(G) − G⁻¹) η)`. -/
private theorem rawPathCut_alternating_sum_sub_offdiagLift_eq {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) {γ : ℝ} (hγ : γ ≠ 1) (g : ℕ → Mat d) (B : Mat d)
    (hg0 : g 0 = offdiagLift v (eta v) - B) (L : ℕ) :
    ∑ l ∈ Finset.range (L + 3), (rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) • g l -
        offdiagLift v (aeval (offdiagGram v) (seedRawInversePolynomial γ (L + 2)) *ᵥ eta v) =
      -((1 - γ)⁻¹ • ∑ l ∈ Finset.range (L + 2), (((l : ℝ) + 1) * (-1 : ℝ) ^ l) •
          (mpResidual v γ g l - offdiagInverseProjection v (mpResidual v γ g l))) -
        offdiagReceiver v B +
        ∑ l ∈ Finset.range (L + 3), (rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) •
          offdiagReceiver v (mpResidual v γ g l) +
        ((-1 : ℝ) ^ L * (((L : ℝ) + 2) * (1 - γ) + 1) / (1 - γ) ^ 2) •
          (g (L + 2) + γ • g (L + 1) - offdiagInverseProjection v (g (L + 2) + γ • g (L + 1))) +
        ((-1 : ℝ) ^ L / (1 - γ) ^ 2) • offdiagReceiver v
          (g (L + 3) + (3 * γ) • g (L + 2) + (3 * γ ^ 2) • g (L + 1) + γ ^ 3 • g L) -
        offdiagLift v ((aeval (offdiagGram v) (seedRawInversePolynomial γ (L + 2)) -
          (offdiagGram v)⁻¹) *ᵥ eta v) := by
  obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
  set Rr : Mat d := ∑ l ∈ Finset.range (L + 3),
    (rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) • g l with hRr
  set kt : Mat d := g (L + 2) + γ • g (L + 1) with hkt
  set gt : Mat d := g (L + 3) + (3 * γ) • g (L + 2) + (3 * γ ^ 2) • g (L + 1) + γ ^ 3 • g L
  -- kernel part
  have hker : Rr - offdiagInverseProjection v Rr =
      -((1 - γ)⁻¹ • ∑ l ∈ Finset.range (L + 2), (((l : ℝ) + 1) * (-1 : ℝ) ^ l) •
          (mpResidual v γ g l - offdiagInverseProjection v (mpResidual v γ g l))) +
        ((-1 : ℝ) ^ L * (((L : ℝ) + 2) * (1 - γ) + 1) / (1 - γ) ^ 2) •
          (kt - offdiagInverseProjection v kt) := by
    have hq : Rr - offdiagInverseProjection v Rr = ∑ l ∈ Finset.range (L + 3),
        (rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) •
          (g l - offdiagInverseProjection v (g l)) := by
      rw [hRr]
      exact sum_smul_sub_offdiagInverseProjection v _
        (fun l => rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) g
    have hs : ∑ l ∈ Finset.range (L + 3), (rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) •
          (g l - offdiagInverseProjection v (g l)) =
        (1 - γ)⁻¹ • ∑ l ∈ Finset.range (L + 2), (((l : ℝ) + 1) * (-1 : ℝ) ^ l) •
            -(mpResidual v γ g l - offdiagInverseProjection v (mpResidual v γ g l)) +
          ((-1 : ℝ) ^ L * (((L : ℝ) + 2) * (1 - γ) + 1) / (1 - γ) ^ 2) •
            ((g (L + 2) - offdiagInverseProjection v (g (L + 2))) +
              γ • (g (L + 1) - offdiagInverseProjection v (g (L + 1)))) :=
      rawPathCut_alternating_sum_eq_sum_mpStep hγ (fun l => g l - offdiagInverseProjection v (g l))
        (fun l => -(mpResidual v γ g l - offdiagInverseProjection v (mpResidual v γ g l)))
        (by simp only [sub_offdiagInverseProjection_mpResidual_zero v hG, neg_neg])
        (fun k => by simp only [mpResidual, sub_offdiagInverseProjection_mpForcing v hG]; module) L
    simp only [smul_neg, Finset.sum_neg_distrib] at hs
    rw [hq, hs, hkt, map_add, map_smul]
    module
  -- image part
  have hPR : offdiagLiftConstraint v Rr - offdiagLift v (eta v) =
      -B + ((-1 : ℝ) ^ L / (1 - γ) ^ 2) • gt +
        ∑ l ∈ Finset.range (L + 3), (rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) •
          mpResidual v γ g l := by
    have hsplit : offdiagLiftConstraint v Rr =
        ∑ l ∈ Finset.range (L + 3), (rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) •
            (offdiagLiftConstraint v (g l) - mpResidual v γ g l) +
          ∑ l ∈ Finset.range (L + 3), (rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) •
            mpResidual v γ g l := by
      rw [hRr]
      exact offdiagLiftConstraint_sum_smul v _
        (fun l => rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) g (mpResidual v γ g)
    have hs : ∑ l ∈ Finset.range (L + 3), (rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) •
          (offdiagLiftConstraint v (g l) - mpResidual v γ g l) =
        g 0 + ((-1 : ℝ) ^ L / (1 - γ) ^ 2) • gt :=
      rawPathCut_alternating_sum_mpStep hγ g
        (fun l => offdiagLiftConstraint v (g l) - mpResidual v γ g l)
        (by simp only [mpResidual]; module)
        (fun k => by simp only [mpResidual, mpForcing]; module) L
    rw [hsplit, hs, hg0]
    abel
  have hRimg : offdiagReceiver v (offdiagLiftConstraint v Rr - offdiagLift v (eta v)) =
      -offdiagReceiver v B + ((-1 : ℝ) ^ L / (1 - γ) ^ 2) • offdiagReceiver v gt +
        ∑ l ∈ Finset.range (L + 3), (rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) •
          offdiagReceiver v (mpResidual v γ g l) := by
    have h := congrArg R hPR
    simp only [map_add, map_neg, map_smul, map_sum] at h
    simp only [hR] at h
    exact h
  have hRsub : offdiagReceiver v (offdiagLiftConstraint v Rr - offdiagLift v (eta v)) =
      offdiagReceiver v (offdiagLiftConstraint v Rr) -
        offdiagReceiver v (offdiagLift v (eta v)) := by
    rw [← hR, ← hR, ← hR, map_sub]
  have hPi : offdiagInverseProjection v Rr = offdiagReceiver v (offdiagLiftConstraint v Rr) :=
    offdiagInverseProjection_eq_offdiagReceiver v hG Rr
  have hRA : offdiagReceiver v (offdiagLift v (eta v)) =
      offdiagLift v ((offdiagGram v)⁻¹ *ᵥ eta v) :=
    offdiagReceiver_offdiagLift v hG (eta v)
  have hpoly : offdiagLift v (aeval (offdiagGram v) (seedRawInversePolynomial γ (L + 2)) *ᵥ
        eta v) = offdiagLift v ((offdiagGram v)⁻¹ *ᵥ eta v) +
      offdiagLift v ((aeval (offdiagGram v) (seedRawInversePolynomial γ (L + 2)) -
        (offdiagGram v)⁻¹) *ᵥ eta v) := by
    rw [Matrix.sub_mulVec, map_sub]
    abel
  rw [hpoly]
  linear_combination (norm := module) hker + hPi + hRA - hRsub + hRimg

/-- **Exact seed decomposition.** If `G` is invertible and `γ ≠ 1`, then with
`g_l = M(stem l leaf)`, `F_l = mpResidual v γ g l = P g_l − g_{l+1} − (1+γ) g_l − γ g_{l−1}` and
`B = leafBoundaryCollision v`, the seed collision response at cap `L + 2` is
`S = −(1−γ)⁻¹ Σ_{l≤ L+1} (l+1)(−1)^l (1−Π) F_l − 𝓡 B + Σ_{l≤ L+2} c_l (−1)^l 𝓡 F_l`
`  + (−1)^L ((L+2)(1−γ)+1)/(1−γ)² (1−Π)(g_{L+2} + γ g_{L+1})`
`  + (−1)^L/(1−γ)² 𝓡 (g_{L+3} + 3γ g_{L+2} + 3γ² g_{L+1} + γ³ g_L) − A ((p(G) − G⁻¹) η)`. -/
theorem seedCollisionResponse_eq {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) {γ : ℝ} (hγ : γ ≠ 1) (L : ℕ) :
    seedCollisionResponse v γ (L + 2) =
      -((1 - γ)⁻¹ • ∑ l ∈ Finset.range (L + 2), (((l : ℝ) + 1) * (-1 : ℝ) ^ l) •
          (mpResidual v γ (fun n => (FramedShape.stem n FramedShape.leaf).toShape.matrix v) l -
            offdiagInverseProjection v
              (mpResidual v γ (fun n => (FramedShape.stem n FramedShape.leaf).toShape.matrix v)
                l))) -
        offdiagReceiver v (SeedAlgebra.leafBoundaryCollision v) +
        ∑ l ∈ Finset.range (L + 3), (rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) •
          offdiagReceiver v
            (mpResidual v γ (fun n => (FramedShape.stem n FramedShape.leaf).toShape.matrix v) l) +
        ((-1 : ℝ) ^ L * (((L : ℝ) + 2) * (1 - γ) + 1) / (1 - γ) ^ 2) •
          ((FramedShape.stem (L + 2) FramedShape.leaf).toShape.matrix v +
              γ • (FramedShape.stem (L + 1) FramedShape.leaf).toShape.matrix v -
            offdiagInverseProjection v
              ((FramedShape.stem (L + 2) FramedShape.leaf).toShape.matrix v +
                γ • (FramedShape.stem (L + 1) FramedShape.leaf).toShape.matrix v)) +
        ((-1 : ℝ) ^ L / (1 - γ) ^ 2) • offdiagReceiver v
          ((FramedShape.stem (L + 3) FramedShape.leaf).toShape.matrix v +
            (3 * γ) • (FramedShape.stem (L + 2) FramedShape.leaf).toShape.matrix v +
            (3 * γ ^ 2) • (FramedShape.stem (L + 1) FramedShape.leaf).toShape.matrix v +
            γ ^ 3 • (FramedShape.stem L FramedShape.leaf).toShape.matrix v) -
        offdiagLift v ((aeval (offdiagGram v) (seedRawInversePolynomial γ (L + 2)) -
          (offdiagGram v)⁻¹) *ᵥ eta v) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd'
  · exact Subsingleton.elim _ _
  have hd : d ≠ 0 := hd'.ne'
  have hraw : rawSeedLeading v γ (L + 2) = ∑ l ∈ Finset.range (L + 3),
      (rawPathCutMultiplier γ (L + 2) l * (-1 : ℝ) ^ l) •
        (FramedShape.stem l FramedShape.leaf).toShape.matrix v := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [seedLevel, mul_smul]
  have hleaf : (FramedShape.stem 0 FramedShape.leaf).toShape.matrix v =
      offdiagLift v (eta v) - SeedAlgebra.leafBoundaryCollision v := by
    rw [offdiagLift_apply]
    exact SeedAlgebra.leaf_matrix_eq_offdiag_lift_eta_sub hd v
  rw [seedCollisionResponse, hraw]
  exact rawPathCut_alternating_sum_sub_offdiagLift_eq v hG hγ
    (fun n => (FramedShape.stem n FramedShape.leaf).toShape.matrix v)
    (SeedAlgebra.leafBoundaryCollision v) hleaf L

end EllipsoidFitting.Graph.RemainingScaffold
