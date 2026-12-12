import roadmap.angular_projection_gap
import proof.seed.trace_bound
import roadmap.critical_chain_orthogonality
import graph.lifted_inverse_energy_event
import proof.seed.identity_lift
import graph.compressed.inverse_actual_residual
import graph.compressed.mp_inverse_identity
import graph.projected.identity_source_feedback_probability
import graph.polynomial.vertical.diagonal

/-!
# Projection gap reduction

This module collects the following parts, each in its own section:

- `critical_spectral_scores`: Two spectral observables for the upper witness
- `projection_gap_reduction`: Telescoping identity and sharp diagonal bound
- `seed_identity`: The inverse lift of the identity at square-root scale
- `identity_levels`: Sharp bound for the full sum of identity-attached levels
-/

/-! ## `critical_spectral_scores` -/

section

/-! # Two spectral observables for the upper witness

The mixed score tests the odd part of the empirical spectral measure. The
nonlinear energy can be compared to the even product of the activation at
opposite arguments. Its leading quadratic term is already measured by the
first collision, and the trace of the injective nonlinear source vanishes.
-/
open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof

/-- The product of the two activation values after reflection. -/
noncomputable def reflectedProduct (K : ℕ) : Polynomial ℝ :=
  positiveLocalizedActivation K * (positiveLocalizedActivation K - 2*X)

theorem reflectedProduct_eval (K : ℕ) (x : ℝ) :
    (reflectedProduct K).eval x =
    (positiveLocalizedActivation K).eval x * (positiveLocalizedActivation K).eval (-x) := by
  have h := localizedActivation_odd_part K x
  simp only [reflectedProduct, positiveLocalizedActivation, eval_mul, eval_sub, eval_add, eval_C,
    eval_ofNat, eval_X]
  congr 1
  linarith only [h]

theorem reflectedProduct_nonneg (K : ℕ) {x : ℝ} (hx : |x| ≤ 2) :
    0 ≤ (reflectedProduct K).eval x := by
  rw [reflectedProduct_eval]
  exact mul_nonneg (positiveLocalizedActivation_pos K (abs_le.mp hx).1).le
    (positiveLocalizedActivation_pos K (by linarith only [(abs_le.mp hx).2])).le

/-- The spectral observable for the mixed score is odd, at each finite degree. -/
theorem mixed_polynomial_odd (K : ℕ) (x : ℝ) :
    (X * nonlinearPolynomial K).eval (-x) = -(X * nonlinearPolynomial K).eval x := by
  simp only [nonlinearPolynomial, positiveLocalizedActivation, eval_mul, eval_X, eval_sub,
    eval_C, eval_add]
  have h := localizedActivation_odd_part K x
  ring_nf at *
  nlinarith only [congrArg (fun z : ℝ => z*x) h]

/-- Exact trace decomposition into the reflected product, the first collision
and the trace of the nonlinear spectral approximation. -/
theorem quadratic_spectral_identity {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (K : ℕ) :
    let W := evaluate v f
    let q := nonlinearPolynomial K
    let c := activationCoefficients K 0
    let b := ∑ j ∈ modes K, (activationCoefficients K j.val)^2
    (aeval W (q^2)).trace - d*b =
      ((aeval W (reflectedProduct K)).trace - d*(b+c^2-1)) +
      (semicircleCollision f 1 v).trace - 2*c*(aeval W q).trace := by
  intro W q c b
  have halg : q^2 + C (2*c)*q + C (c^2) = reflectedProduct K + X^2 := by
    simp only [q, c, nonlinearPolynomial, reflectedProduct, map_mul, map_ofNat, map_pow]
    ring
  have he := congrArg (fun P : ℝ[X] => (aeval W P).trace) halg
  simp only [map_add, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, map_pow, aeval_X, _root_.smul_pow, one_pow] at he
  have hc := first_row f v 0
  simp only [Nat.zero_add, defect, horizontalRecurrenceLevel_one, ite_true, frobInner,
    (evaluate_isSymm f v).eq, ←sq] at hc
  change (W^2).trace - d = _ at hc
  rw [map_pow]
  linarith only [he,hc]

/-- With a signed horizon bound of radius r, controlling the centered product
trace suffices for the nonlinear energy test. -/
theorem quadraticDefect_reflected_bound {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (K : ℕ) {r M B : ℝ} (hW : ‖evaluate v f‖ ≤ M)
    (hQ : ‖aeval (evaluate v f) (nonlinearPolynomial K)‖ ≤ B)
    (hE : ‖horizonErr (activationCoefficients K 0) (positiveLocalizedActivation K)
      (evaluate v f) (evaluateFramed v (properHorizontalPolynomial (activationCoefficients K)
        (12*K+2) f))‖ ≤ r) :
    let W := evaluate v f
    let c := activationCoefficients K 0
    let b := ∑ j ∈ modes K, (activationCoefficients K j.val)^2
    |quadraticDefect f v K| ≤ |(aeval W (reflectedProduct K)).trace - d*(b+c^2-1)| +
      |(semicircleCollision f 1 v).trace| + (d:ℝ)*(2*B*r+r^2+2*|c| * r) := by
  intro W c b
  let q := nonlinearPolynomial K
  let H := evaluateFramed v (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f)
  have he : ‖aeval W q - H‖ ≤ r := by
    simpa only [H,W,q,nonlinearPolynomial,map_sub,aeval_C,Algebra.algebraMap_eq_smul_one,
      aeval_X,horizonErr] using hE
  have ht : |(aeval W q-H).trace| ≤ (d:ℝ)*r := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun a _ =>
      (VerticalInverse.abs_entry_le_l2_opNorm (aeval W q-H) a a).trans he)).trans_eq (by simp)
  rw [Matrix.trace_sub, show H.trace = 0 from VerticalMPCollision.evaluateFramed_trace_eq_zero _ _, sub_zero] at ht
  have h := (spectral_score_transfer f v K hW hQ hE).2
  let P := (aeval W (reflectedProduct K)).trace - d*(b+c^2-1)
  let L := (semicircleCollision f 1 v).trace
  have h' : |quadraticDefect f v K - (P+L-2*c*(aeval W q).trace)| ≤ (d:ℝ)*(2*B*r+r^2) := by
    rw [← quadratic_spectral_identity f v K]
    exact h
  have hab := abs_add_le (quadraticDefect f v K - (P+L-2*c*(aeval W q).trace))
    (P+L-2*c*(aeval W q).trace)
  rw [sub_add_cancel] at hab
  have hhigh := (abs_sub (P+L) (2*c*(aeval W q).trace)).trans
    (add_le_add (abs_add_le P L) (le_refl _))
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hhigh
  change |quadraticDefect f v K| ≤ |P| + |L| + _
  linarith only [hab,hhigh,h',mul_le_mul_of_nonneg_left ht (show 0≤2*|c| by positivity)]

end EllipsoidFitting.Roadmap.CriticalGram

end

/-! ## `projection_gap_reduction` -/

section

/-! # Reduction of the sharp projection gap to graph-matrix levels attached to the identity

For `Y = Π^⊥ I`, `P₁ = offdiagInverseProjection v 1` (the offdiagonal inverse lift of the identity),
`τ = Tr Y`:

* (exact, repo) `P₁ = −(d/τ)(offdiag Y + P(diag y))`, `y_i = Y_ii − τ/d`;
  so `offdiag Y = −(τ/d) P₁ − P(diag y)` and, with `‖P₁‖ ≲ d^(1/2+ε)`, `τ = O(1)`, one gets
  `‖offdiag Y‖ ≲ d^(−1/2+ε)`.
* (exact, repo telescoping) `P₁ = offdiag[(1−γ) S_L + γ(−1)^L T_{L+1}] − (1−γ) E_L`, where
  `S_L = (mpGraphPartialSum γ L)(𝓛*_off 𝓛) I`, `T_{L+1} = (mpGraphPolynomial γ (L+1))(𝓛*_off 𝓛) I`
  are the MP graph levels *attached to the identity* (the paper attaches `η`; here `I = 𝟙 + η`-attachment),
  and `E_L` is the compressed inverse polynomial error, already bounded by `128(1+R)/d²` in the repo.

The diagonal length bound and the inverse lift estimate below give a square-root scale bound
for the sum of identity-attached levels at logarithmic depth. -/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProjectionGapReduction

open CompressedLiftGram MPInverse WrapTelescope HorizontalMPEvolution

variable {d m : ℕ}

/-- `offdiag Y = −(Tr Y/d) P₁ − P(diag y)`. -/
theorem offdiag_projPerp_one_eq {d s : ℕ} (hd : 0 < d) (v : Fin s → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det)
    (htr : (projPerp v (1 : Mat d)).trace ≠ 0) :
    offdiagProjection d (projPerp v (1 : Mat d)) =
      -((projPerp v (1 : Mat d)).trace / d) • offdiagInverseProjection v (1 : Mat d) -
        offdiagInverseProjection v (Matrix.diagonal fun i =>
          projPerp v (1 : Mat d) i i - (projPerp v (1 : Mat d)).trace / d) := by
  have h := RemainingScaffold.offdiagInverseProjection_one_eq v hG hM htr
  set Y := projPerp v (1 : Mat d) with hY
  set P := offdiagInverseProjection v (Matrix.diagonal fun i => Y i i - Y.trace / d) with hP
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hk : (-(Y.trace / d)) * (-(d / Y.trace)) = 1 := by field_simp
  rw [h, smul_smul, hk, one_smul, add_sub_cancel_right]

/-- **Operator-norm assembly.** With `Y = Π^⊥ I`, `τ = Tr Y`: bounds `‖P₁‖ ≤ ρ₁`, `‖P(diag y)‖ ≤ ρ₂` and
`|y_i| ≤ ρ₃` give `‖Y‖ ≤ (T/d)(ρ₁ + 1) + ρ₂ + ρ₃` when `|τ| ≤ T`. -/
theorem qfBound_projPerp_one {d s : ℕ} (hd : 0 < d) (v : Fin s → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det)
    (htr : (projPerp v (1 : Mat d)).trace ≠ 0) {T ρ₁ ρ₂ ρ₃ : ℝ}
    (hT : |(projPerp v (1 : Mat d)).trace| ≤ T) (hρ₁ : 0 ≤ ρ₁)
    (h₁ : QFBound (offdiagInverseProjection v (1 : Mat d)) ρ₁)
    (h₂ : QFBound (offdiagInverseProjection v (Matrix.diagonal fun i =>
      projPerp v (1 : Mat d) i i - (projPerp v (1 : Mat d)).trace / d)) ρ₂)
    (h₃ : ∀ i, |projPerp v (1 : Mat d) i i - (projPerp v (1 : Mat d)).trace / d| ≤ ρ₃) :
    QFBound (projPerp v (1 : Mat d)) (T / d * (ρ₁ + 1) + ρ₂ + ρ₃) := by
  set Y := projPerp v (1 : Mat d) with hY
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hTd : |Y.trace / d| ≤ T / d := by
    rw [abs_div, abs_of_pos hdR]; exact div_le_div_of_nonneg_right hT hdR.le
  have hoff : QFBound (offdiagProjection d Y) (T / d * ρ₁ + ρ₂) := by
    rw [offdiag_projPerp_one_eq hd v hG hM htr]
    have h1 := (h₁.smul (-(Y.trace / d)))
    rw [abs_neg] at h1
    have h1' := h1.mono (mul_le_mul_of_nonneg_right hTd hρ₁)
    exact h1'.sub h₂
  have hdiag : QFBound (diagonalPart Y) (T / d + ρ₃) := by
    have e : diagonalPart Y = Matrix.diagonal fun i => Y i i := by
      ext a b; rw [diagonalPart_apply]; by_cases h : a = b
      · subst h; simp
      · simp [h]
    rw [e]
    refine PolynomialDiagonal.diagonal_qf_of_coords _ fun i => ?_
    have : Y i i = Y.trace / d + (Y i i - Y.trace / d) := by ring
    rw [this]
    exact (abs_add_le _ _).trans (add_le_add hTd (h₃ i))
  have hsplit : Y = offdiagProjection d Y + diagonalPart Y := by
    unfold diagonalPart; abel
  have := hoff.add hdiag
  rw [← hsplit] at this
  refine this.mono (le_of_eq ?_)
  ring

/-- **The MP telescoping decomposition of the identity lift** (`H = I`). With
`S_L = (mpGraphPartialSum γ L)(𝓛*_off 𝓛) I`, `T_{L+1} = (mpGraphPolynomial γ (L+1))(𝓛*_off 𝓛) I` the MP
graph levels attached to the identity, `E_L` the compressed inverse polynomial error and
`G_off` invertible:
`P₁ = offdiag[(1−γ) S_L + γ(−1)^L T_{L+1}] − (1−γ) E_L`. -/
theorem identity_lift_telescope {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) (hγ : γ ≠ 1) :
    offdiagInverseProjection v (1 : Mat d) =
      offdiagProjection d
        ((1 - γ) • aeval (offdiagLiftConstraint v) (mpGraphPartialSum γ L) (1 : Mat d) +
          (γ * (-1 : ℝ) ^ L) • aeval (offdiagLiftConstraint v) (mpGraphPolynomial γ (L + 1))
            (1 : Mat d)) -
      (1 - γ) • compressedInversePolynomialError v γ L (1 : Mat d) := by
  have hpos : (1 - γ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  have h := mpGraphPartialSum_actual_compressed_identity v γ L (1 : Mat d)
  set S := aeval (offdiagLiftConstraint v) (mpGraphPartialSum γ L) (1 : Mat d) with hS
  set T := aeval (offdiagLiftConstraint v) (mpGraphPolynomial γ (L + 1)) (1 : Mat d) with hT
  set W := offdiagLift v ((aeval (offdiagGram v) (mpInversePolynomial γ L)) *ᵥ
    constraintMap v (1 : Mat d)) with hW
  have hW' : W = (1 - γ) • S + γ • (1 : Mat d) + (γ * (-1 : ℝ) ^ L) • T := by
    rw [h]; abel
  have hE : (1 - γ) • compressedInversePolynomialError v γ L (1 : Mat d) =
      W - offdiagInverseProjection v (1 : Mat d) := by
    unfold compressedInversePolynomialError offdiagInverseProjection
    rw [smul_smul, mul_inv_cancel₀ hpos, one_smul, Matrix.sub_mulVec, map_sub]
    rfl
  have hWoff : offdiagProjection d W = W := by
    rw [hW]
    exact offdiagProjection_idempotent _
  have hoff1 : offdiagProjection d (1 : Mat d) = 0 := by
    ext a b; by_cases hab : a = b <;> simp [SeedAlgebra.seedOffDiag, hab]
  have hP : offdiagInverseProjection v (1 : Mat d) = W - (1 - γ) • compressedInversePolynomialError v γ L (1 : Mat d) := by
    rw [hE]; abel
  rw [hP]
  congr 1
  rw [← hWoff, hW']
  simp only [map_add, map_smul, hoff1, smul_zero, add_zero]

open MeasureTheory Filter Topology

/-- The MP graph levels attached to the identity, as one off-diagonal matrix:
`offdiag[(1−γ) S_L + γ(−1)^L T_{L+1}]`. -/
noncomputable def identityLevels {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : Mat d :=
  offdiagProjection d
    ((1 - γ) • aeval (offdiagLiftConstraint v) (mpGraphPartialSum γ L) (1 : Mat d) +
      (γ * (-1 : ℝ) ^ L) • aeval (offdiagLiftConstraint v) (mpGraphPolynomial γ (L + 1)) (1 : Mat d))

/-- **From the level bound to the identity lift.** If the identity levels have operator norm at most `R`
except on a set `𝓑`, then `‖P₁‖ ≤ R + 256/d²` except on `𝓑`, the off-diagonal MP window failure and
`1/(8d²)` (the repo's logarithmic inverse accuracy, applied to `H = I`). -/
theorem identity_lift_of_levels (κ : ℝ) (hκ : 640 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m N : ℕ) (γ R : ℝ), 1 / 4 ≤ γ → γ ≤ 3 / 4 → 0 ≤ R →
      (m : ℝ) ≤ (d : ℝ) ^ 2 / 2 →
      gaussianSample d m {v | ¬QFBound (offdiagInverseProjection v (1 : Mat d)) (R + 256 / (d : ℝ) ^ 2)} ≤
        gaussianSample d m {v | ¬QFBound (identityLevels v γ (mpLongInverseCap κ d N)) R} +
        (gaussianSample d m {v | ¬QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ))} + ENNReal.ofReal (1 / (8 * (d : ℝ) ^ 2))) := by
  filter_upwards [eventually_compressedInversePolynomialError_failure_le κ hκ] with d hd
  intro m N γ R hγ hγ1 hR hm
  have h1 := hd m N γ 1 (fun _ => (1 : Mat d)) hγ hγ1 (by norm_num) hm
  have hI : QFBound (1 : Mat d) 1 := by
    refine ⟨Matrix.isSymm_one, fun x => ?_⟩
    have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    rw [Matrix.one_mulVec, abs_of_nonneg hx, one_mul]
  have hγlt : γ < 1 := by linarith
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl h1))
  intro v hv
  by_contra hn
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or] at hn
  obtain ⟨hlev, hE⟩ := hn
  have hlev' : QFBound (identityLevels v γ (mpLongInverseCap κ d N)) R := not_not.mp hlev
  have hE' : QFBound (compressedInversePolynomialError v γ (mpLongInverseCap κ d N) (1 : Mat d))
      (128 * (1 + 1) / (d : ℝ) ^ 2) := by
    by_contra h; exact hE ⟨hI, h⟩
  apply hv
  rw [identity_lift_telescope v γ (mpLongInverseCap κ d N) hγlt.ne]
  have h2 := hlev'.sub (hE'.smul (1 - γ))
  refine h2.mono ?_
  have hd2 : (0 : ℝ) ≤ 128 * (1 + 1) / (d : ℝ) ^ 2 := by positivity
  have habs : |1 - γ| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
  have : |1 - γ| * (128 * (1 + 1) / (d : ℝ) ^ 2) ≤ 256 / (d : ℝ) ^ 2 := by
    calc _ ≤ 1 * (128 * (1 + 1) / (d : ℝ) ^ 2) := mul_le_mul_of_nonneg_right habs hd2
      _ = 256 / (d : ℝ) ^ 2 := by ring
  linarith

/-! ## The sharp diagonal bound -/

section open_estimates
open EllipsoidFitting.Graph.RemainingScaffold OriginalEstimatesProof Quantitative
variable {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}

open Asymptotics ProjectedIdentityRotation ProjectedIdentityFeedback

/-- On the off-diagonal MP window the trace-free diagonal of `Π^⊥ I` has length
`O(d^(−1/2+η))` with failure at most `d⁻²/64`. The energy moment costs a single
polylogarithmic trace-order factor after taking the square root. -/
theorem diagonal_length_sharp_rate (h : AdmissibleFamily ε a m γ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬Real.sqrt ((fun i => projPerp v (1 : Mat d) i i - (projPerp v (1 : Mat d)).trace / d) ⬝ᵥ
          (fun i => projPerp v (1 : Mat d) i i - (projPerp v (1 : Mat d)).trace / d)) ≤
          1024 * (d : ℝ) ^ (-(1 / 2) + η)} ≤ ENNReal.ofReal (1/(64*(d : ℝ)^2)) := by
  have hlog : (fun d : ℕ => (Real.log (d : ℝ)) ^ 3) =o[atTop]
      (fun d : ℕ => (d : ℝ) ^ η) := by
    simpa only [Function.comp_def, Real.rpow_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (3 : ℝ) hη).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.calibrated, h.aspect_range, eventually_sharpenedTraceOrder ε,
    eventually_identityDiagonalEnergy_Markov_ratio ε,
    ((sharpenedTraceOrder_isLittleO_log_cube ε).trans hlog).bound zero_lt_one,
    eventually_ge_atTop (1 : ℕ)] with d hcal hγ horder htail hq hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlower := hγ.1
  rw [hcal, aspect] at hlower
  have hm : (d : ℝ)^2 / 8 ≤ m d := by
    linarith only [(le_div_iff₀ (sq_pos_of_pos hd0)).mp hlower]
  let q := sharpenedTraceOrder ε d
  have hq' : (q : ℝ) ≤ (d : ℝ)^η := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg
      (Real.rpow_nonneg hd0.le _), one_mul] using hq
  have hradius : Real.sqrt ((1024 * (q : ℝ))^2 / d) ≤
      1024 * (d : ℝ)^(-(1/2) + η) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow,
      show -(1 / 2 : ℝ) + η = η - 1 / 2 by ring, Real.rpow_sub hd0]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by gcongr) (Real.rpow_nonneg hd0.le _)
  have hprob := identityDiagonalEnergy_failure_on_window_le (by omega : 0 < d) hm q
    horder.2.1 hγ.1 hγ.2
  apply (measure_mono ?_).trans (hprob.trans ?_)
  · intro v hv
    refine ⟨hv.2.1, lt_of_not_ge fun he => hv.2.2 ?_⟩
    have hdiag : traceFreeIdentityDiagonal v =
        fun i => projPerp v (1 : Mat d) i i - (projPerp v (1 : Mat d)).trace / d := by
      funext i
      simp [traceFreeIdentityDiagonal, traceFreeIdentity]
    rw [← hdiag]
    exact (Real.sqrt_le_sqrt he).trans hradius
  · apply (add_le_add le_rfl (ENNReal.ofReal_le_ofReal htail)).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    ring

/-- On the off-diagonal MP window the trace-free diagonal of `Π^⊥ I` has length
`O(d^(−1/2+η))` with failure at most `d⁻²`. The energy moment costs a single
polylogarithmic trace-order factor after taking the square root. -/
theorem diagonal_length_sharp (h : AdmissibleFamily ε a m γ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬Real.sqrt ((fun i => projPerp v (1 : Mat d) i i - (projPerp v (1 : Mat d)).trace / d) ⬝ᵥ
          (fun i => projPerp v (1 : Mat d) i i - (projPerp v (1 : Mat d)).trace / d)) ≤
          C * (d : ℝ) ^ (-(1 / 2) + η)} ≤ smallFailure d := by
  refine ⟨1024, by norm_num, ?_⟩
  filter_upwards [diagonal_length_sharp_rate h hη, eventually_ge_atTop (1 : ℕ)] with d hb hd
  apply hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hd0.le, Real.rpow_ofNat]
  field_simp
  norm_num

end open_estimates

end EllipsoidFitting.Graph.ProjectionGapReduction

end

/-! ## `seed_identity` -/

section

/-! # The inverse lift of the identity at square-root scale

The exact identity for the off-diagonal inverse lift separates the full projected identity and
its trace-free diagonal. The projection and diagonal tail bounds enter at the same scale. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.SeedIdentity
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof RemainingScaffold GramRankOne MPInverse
  CompressedLiftGram ProductVariance ProjectedIdentityRotation ProjectedIdentityFeedback
  Quantitative.polynomialWitness AngularProjection
open private t11_diag_sub_sum from proof.seed.identity_lift

/-- On both Gram windows the projected identity and the Euclidean length of its centered
diagonal control the identity lift. The factor of dimension is the reciprocal normalized trace. -/
theorem identityLift_of_projection {d s : ℕ} (hd : 0 < d) (v : Fin s → Fin d → ℝ)
    {z : ℝ} (hz : 1/4 ≤ z) (hu : z ≤ 3/4) (hs : (d : ℝ)^2/8 ≤ s) (hs' : s ≤ d^2)
    (hT : spectralGate v z) (hG : OffdiagWindowGood z v)
    (hrow : ∀ i, |v i ⬝ᵥ v i - 1| ≤ 1/2)
    {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hY : QFBound (projPerp v 1) R)
    (hdiag : Real.sqrt ((fun i => projPerp v (1 : Mat d) i i - (projPerp v 1).trace / d) ⬝ᵥ
      (fun i => projPerp v (1 : Mat d) i i - (projPerp v 1).trace / d)) ≤ D) :
    QFBound (offdiagInverseProjection v (1 : Mat d)) (226*d*(2*R+19*D)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hM := isUnit_det_of_LoewnerLB
    (ridge_fullGram_loewnerLB_of_traceFree_window hd.ne' v hz hu hT) (by norm_num)
  have hGu := isUnit_det_of_LoewnerLB (offdiagGram_loewnerLB_of_mp_window v hz hu hG) (by norm_num)
  have htr := (trace_projPerp_one_bounds hd v hz hu hs (by exact_mod_cast hs') hT hrow).1
  have htrpos : 0 < (projPerp v (1 : Mat d)).trace := lt_of_lt_of_le (by norm_num) htr
  rw [offdiagInverseProjection_one_eq v hGu hM htrpos.ne']
  let y := fun i => projPerp v (1 : Mat d) i i - (projPerp v 1).trace / d
  have hfree := offdiagInverseProjection_diagonal_qfBound v hz hu hT hG y
    (t11_diag_sub_sum hd (projPerp v 1))
  have hoff : QFBound (offdiagProjection d (projPerp v 1)) (2 * R) := qfBound_seedOffDiag hY
  have hfree' := hfree.mono (mul_le_mul_of_nonneg_left hdiag (by norm_num))
  apply ((hoff.add hfree').smul (-((d : ℝ)/(projPerp v 1).trace))).mono
  rw [abs_neg, abs_of_pos (div_pos hdR htrpos)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ htrpos]
  nlinarith [mul_le_mul_of_nonneg_left htr hdR.le]

/-- The quantitative seed estimate follows from the polynomial path moment, the projected
diagonal energy, and the row-norm tail. -/
theorem seed_identity_lift {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (h : AdmissibleFamily ε a m γ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℕ in atTop,
    gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
      ¬QFBound (offdiagInverseProjection v (1 : Mat d)) (B*(d : ℝ)^(1/2+θ))} ≤
      (1/4 : ENNReal)*smallFailure d := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    refine ⟨by norm_num, by norm_num, Eventually.of_forall (fun _ => rfl), ?_⟩
    filter_upwards [h.calibrated,h.aspect_range] with d hcal hz
    rwa [← hcal]
  have hhalf := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 15/32)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))
  refine ⟨226*(2*12288+19*1024), by norm_num, ?_⟩
  filter_upwards [h.calibrated, h.aspect_range, feedback_dimensions ha, hhalf,
    centeredPath_failure_le ha hθ 3 (by norm_num), path_sub_response_qf,
    ProjectionGapReduction.diagonal_length_sharp_rate h hθ, eventually_rowNorm_gate_failure_le,
    eventually_ge_atTop (64 : ℕ)] with d hcal hz hm hhalf hp herr hdiag hrow hd
  have hdN : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdN
  have hd64 : (64 : ℝ) ≤ d := by exact_mod_cast hd
  let r := (d : ℝ)^(1/2+θ)
  let t := (d : ℝ)^(-(1/2)+θ)
  have hr : 1 ≤ r := Real.one_le_rpow (by linarith) (by linarith)
  have ht : 0 ≤ t := Real.rpow_nonneg hdR.le _
  have hrt : r / d = t := by
    dsimp [r,t]
    rw [show -(1/2 : ℝ)+θ = (1/2+θ)-1 by ring, Real.rpow_sub hdR, Real.rpow_one]
  let G : Set (Fin (m d) → Fin d → ℝ) := {v | ∃ i, (d : ℝ)^(-15/32 : ℝ) < |v i ⬝ᵥ v i - 1|}
  let P : Set (Fin (m d) → Fin d → ℝ) := {v | ¬(spectralGate v (γ d) →
    QFBound (centeredPath v (γ d) (mpLongInverseCap 1280 d 0)) r)}
  let D : Set (Fin (m d) → Fin d → ℝ) := {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
    ¬Real.sqrt ((fun i => projPerp v (1 : Mat d) i i - (projPerp v 1).trace / d) ⬝ᵥ
      (fun i => projPerp v (1 : Mat d) i i - (projPerp v 1).trace / d)) ≤ 1024*t}
  let W : Set (Fin (m d) → Fin d → ℝ) := {v | 4096 < WishartProjection.wishartStatistic v}
  have hsub : {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧ ¬QFBound
      (offdiagInverseProjection v (1 : Mat d)) (226*(2*12288+19*1024)*r)} ⊆ G ∪ P ∪ D ∪ W := by
    rintro v ⟨hg, ho, hbad⟩
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨hG,hP⟩,hD⟩,hW⟩ := hnot
    have hrows : ∀ i, |v i ⬝ᵥ v i - 1| ≤ 1/2 := by
      intro i
      by_contra hlarge
      apply hG
      exact ⟨i, lt_of_le_of_lt (by simpa only [Function.comp_apply, neg_div] using hhalf)
        (not_le.mp hlarge)⟩
    have hgap := herr (m d) (by exact_mod_cast hm.2.1) v (γ d) hz.1 hz.2 hg.1
    have hpath : spectralGate v (γ d) →
        QFBound (centeredPath v (γ d) (mpLongInverseCap 1280 d 0)) r := not_not.mp hP
    have hresp := (hpath hg.1).sub hgap
    rw [sub_sub_cancel] at hresp
    have hy := projectedIdentity_bound hdN.ne' hm.2.2.ne' v (isUnit_det_of_mp_window hz.1 hz.2 hg.1)
      (not_lt.mp hW) (by linarith) hresp
    have hy' : QFBound (projPerp v 1) (12288*t) := by
      apply hy.mono
      rw [← hrt]
      calc _ ≤ 4096/(d : ℝ)*(3*r) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
           _ = _ := by ring
    have hdg := not_not.mp (fun hn => hD ⟨hg,ho,hn⟩)
    have hf := identityLift_of_projection hdN v hz.1 hz.2 hm.1 hm.2.1 hg.1 ho hrows
      (mul_nonneg (by norm_num) ht) (mul_nonneg (by norm_num) ht) hy' hdg
    apply hbad
    convert hf using 1
    rw [← hrt]
    field_simp
  let μ := gaussianSample d (m d)
  have hPμ : μ P ≤ ENNReal.ofReal ((d : ℝ)^(-(3 : ℝ))) := by
    simpa only [P,r,hcal] using hp
  have hGμ : μ G ≤ (1/64 : ENNReal)*smallFailure d := hrow _ hm.2.1
  have hDμ : μ D ≤ ENNReal.ofReal (1/(64*(d : ℝ)^2)) := hdiag
  have hWμ : μ W ≤ ENNReal.ofReal (1/(128*(d : ℝ)^2)) :=
    WishartProjection.wishartStatistic_tail_le hdN hm.1
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl).trans
      ((add_le_add (add_le_add (add_le_add hGμ hPμ) hDμ) hWμ).trans ?_)))
  have h64 : (1/64 : ENNReal) = ENNReal.ofReal (1/64 : ℝ) := by simp
  have h4 : (1/4 : ENNReal) = ENNReal.ofReal (1/4 : ℝ) := by simp
  unfold smallFailure
  rw [h64, h4, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [Real.rpow_neg hdR.le, Real.rpow_ofNat]
  field_simp
  nlinarith

end EllipsoidFitting.Roadmap.SeedIdentity

end

/-! ## `identity_levels` -/

section

open Filter MeasureTheory Matrix
open scoped ENNReal
namespace EllipsoidFitting.Graph.ProjectionGapReduction
open Quantitative OriginalEstimatesProof RemainingScaffold CompressedLiftGram MPInverse HorizontalMPEvolution

/-- On the seed and off-diagonal windows the signed sum of the identity-attached
Marchenko–Pastur levels has operator norm at most `C d^(1/2+η)` at the long inverse cap,
with failure probability at most `d⁻²`. The telescope transfers the sharp inverse-lift
estimate to the polynomial sum with an additive error of at most `256/d²`. -/
theorem identity_levels_sharp {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (identityLevels v (γ d) (mpLongInverseCap 1280 d 0))
          (C * (d : ℝ) ^ (1 / 2 + η))} ≤ smallFailure d := by
  obtain ⟨B, hB, hLift⟩ := Roadmap.SeedIdentity.seed_identity_lift hη h
  refine ⟨B + 256, by linarith, ?_⟩
  filter_upwards [hLift, h.calibrated, h.aspect_range, eventually_offdiagGram_window_failure_le,
    eventually_compressedInversePolynomialError_failure_le 1280 (by norm_num),
    eventually_ge_atTop (1 : ℕ)] with d hl hcal hg hw he hd
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := zero_lt_one.trans_le hd1
  have hratio : 2 * ((m d : ℝ) / (d : ℝ)^2) = γ d := by rw [hcal, aspect]; ring
  have hm : (m d : ℝ) ≤ (d : ℝ)^2 / 2 := by
    have hupper := hg.2
    rw [hcal, aspect] at hupper
    linarith only [(div_le_iff₀ (sq_pos_of_pos hd0)).mp hupper, sq_nonneg (d : ℝ)]
  let L := mpLongInverseCap 1280 d 0
  let r := (d : ℝ) ^ (1 / 2 + η)
  let E := fun v : Fin (m d) → Fin d → ℝ => compressedInversePolynomialError v (γ d) L (1 : Mat d)
  have hI : QFBound (1 : Mat d) 1 := by
    refine ⟨Matrix.isSymm_one, fun x => ?_⟩
    have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    rw [Matrix.one_mulVec, one_mul, abs_of_nonneg hx]
  have herror := he (m d) 0 (γ d) 1 (fun _ => (1 : Mat d)) hg.1 hg.2 zero_le_one hm
  have hprob : gaussianSample d (m d) {v | ¬QFBound (E v) (256 / (d : ℝ)^2)} ≤
      ENNReal.ofReal (1 / (4 * (d : ℝ)^2)) + ENNReal.ofReal (1 / (8 * (d : ℝ)^2)) := by
    refine (measure_mono ?_).trans (herror.trans (add_le_add (hw _ _ hratio hg.1 hg.2) le_rfl))
    intro v hv
    refine ⟨hI, ?_⟩
    change ¬QFBound (E v) (256 / (d : ℝ)^2) at hv
    change ¬QFBound (E v) (128 * (1 + 1) / (d : ℝ)^2)
    rwa [show (128 : ℝ) * (1 + 1) = 256 by norm_num]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add hl hprob).trans ?_))
  · rintro v ⟨hseed, hoff, hbad⟩
    by_cases hq : QFBound (offdiagInverseProjection v (1 : Mat d)) (B * r)
    · right
      intro hE
      have ht : offdiagInverseProjection v (1 : Mat d) = identityLevels v (γ d) L -
          (1 - γ d) • E v := identity_lift_telescope v (γ d) L (by linarith [hg.2])
      have hsum := hq.add (hE.smul (1 - γ d))
      rw [ht, sub_add_cancel] at hsum
      apply hbad (hsum.mono ?_)
      have hr : 1 ≤ r := Real.one_le_rpow hd1 (by linarith)
      have hc : |1 - γ d| ≤ 1 := by rw [abs_of_nonneg (by linarith [hg.2])]; linarith [hg.1]
      have hdiv : (256 : ℝ) / (d : ℝ)^2 ≤ 256 := div_le_self (by norm_num) (one_le_pow₀ hd1)
      have he' := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ 256 / (d : ℝ)^2 by positivity)
      change B * r + _ ≤ (B + 256) * r
      nlinarith only [hdiv, he', hr]
    · exact Or.inl ⟨hseed, hoff, hq⟩
  · have hquarter : (1/4 : ENNReal) = ENNReal.ofReal (1/4 : ℝ) := by simp
    unfold smallFailure
    rw [hquarter, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hd0.le, Real.rpow_ofNat]
    field_simp
    norm_num

end EllipsoidFitting.Graph.ProjectionGapReduction

end
