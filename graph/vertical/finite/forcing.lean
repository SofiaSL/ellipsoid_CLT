import graph.vertical.finite.coefficient_initial
import graph.horizontal.mp_signed_graph_telescope
import graph.offdiag.lift
import graph.horizontal.initial_collision_decomposition
import graph.vertical.tail_variance

/-!
# Forcing

This module collects the following parts, each in its own section:

- `forcing_spectral`
- `forcing_algebra`
- `forcing_decomposition`
- `forcing_metadata`
-/

/-! ## `forcing_spectral` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.VerticalLongFiniteCoefficients
open Quantitative ProperRecursion HorizontalMPEvolution HorizontalStemExpansion
  CompressedLiftGram MPInverse WrapTelescope MPForcedRecurrence

theorem frob_two_add_le {d : ℕ} (A B : Mat d) :
    frobInner (A + B) (A + B) ≤ 2 * (frobInner A A + frobInner B B) := by
  calc
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, 2 * (A i j ^ 2 + B i j ^ 2) := by
      simp only [frobInner_eq_sum, Matrix.add_apply]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      nlinarith [sq_nonneg (A i j - B i j)]
    _ = _ := by simp only [frobInner_eq_sum, mul_add, Finset.sum_add_distrib,
      ← Finset.mul_sum, pow_two]

theorem frob_smul_self {d : ℕ} (c : ℝ) (H : Mat d) :
    frobInner (c • H) (c • H) = c ^ 2 * frobInner H H := by
  simp only [frobInner_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Existing sample-space polynomial bounds transfer to Frobenius energy
with a fixed constant and with the literal zero mode retained. -/
theorem polynomial_response_frob_le {d m : ℕ} (v : Fin m → Fin d → ℝ)
    {γ B : ℝ} (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (p : ℝ[X]) (hB : 0 ≤ B) (hP : ‖aeval (offdiagGram v) p‖ ≤ B)
    (h0 : |p.coeff 0| ≤ B) (H : Mat d) (hH : offdiagProjection d H = H) :
    frobInner (aeval (offdiagLiftConstraint v) p H) (aeval (offdiagLiftConstraint v) p H) ≤
      (1200 * B) ^ 2 * frobInner H H := by
  have hdiv := norm_aeval_divX_le_of_mp_window hγ hγ1 hG p hB hP h0
  have hconstraint := constraintMap_energy_le_frob_of_mp_window v hγ hγ1 hG H hH
  have hlift := offdiagLift_mulVec_frob_le_of_mp_window v hγ hγ1 hG
    (aeval (offdiagGram v) p.divX) (constraintMap v H)
  have hF := frobInner_self_nonneg H
  have hdiv2 : ‖aeval (offdiagGram v) p.divX‖ ^ 2 ≤ (200 * B) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdiv 2
  have hLift : frobInner
      (offdiagLift v ((aeval (offdiagGram v) p.divX) *ᵥ constraintMap v H))
      (offdiagLift v ((aeval (offdiagGram v) p.divX) *ᵥ constraintMap v H)) ≤
      640000 * B ^ 2 * frobInner H H := by
    apply hlift.trans
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hdiv2 (by norm_num : (0 : ℝ) ≤ 4))
      hconstraint (by simpa using dotProduct_star_self_nonneg (constraintMap v H))
      (by positivity : (0 : ℝ) ≤ 4 * (200 * B) ^ 2)
    convert hh using 1
    ring
  have hconst : frobInner (p.coeff 0 • H) (p.coeff 0 • H) ≤ B ^ 2 * frobInner H H := by
    rw [frob_smul_self]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2) hF
  rw [offdiagLiftConstraint_polynomial_split]
  have hsum := frob_two_add_le (p.coeff 0 • H)
    (offdiagLift v ((aeval (offdiagGram v) p.divX) *ᵥ constraintMap v H))
  have hBF := mul_nonneg (sq_nonneg B) hF
  nlinarith only [hsum, hLift, hconst, hBF]

noncomputable def primitiveFrobConstant : ℝ := 1200 * 17440

theorem rawPrimitive_response_frob_le {d m : ℕ} (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (N : ℕ) (H : Mat d) (hH : offdiagProjection d H = H) :
    frobInner (aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ N) H)
      (aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ N) H) ≤
      primitiveFrobConstant ^ 2 * frobInner H H := by
  have hsym := isSymm_of_shifted_qfBound hG
  have hP := norm_rawMPPrimitivePolynomial_le_of_zero_or_window hsym hγ hγ1
    (fun x hx => Or.inr (spectrum_abs_sub_le_of_shifted_qfBound hG hx)) N
  have hzero := rawMPPrimitivePolynomial_uniform_eval_bound hγ hγ1
    (x := 0) (Or.inl rfl) N
  have h0 : |(rawMPPrimitivePolynomial γ N).coeff 0| ≤ 17440 := by
    simpa only [← Polynomial.coeff_zero_eq_eval_zero] using hzero
  exact polynomial_response_frob_le v hγ hγ1 hG _ (by norm_num) hP h0 H hH

end EllipsoidFitting.Graph.VerticalLongFiniteCoefficients

end

/-! ## `forcing_algebra` -/

section

open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.VerticalLongFiniteCoefficients
open Quantitative ProperRecursion HorizontalMPEvolution CompressedLiftGram MPInverse
  WrapTelescope MPForcedRecurrence

theorem frob_scaled_sub_young {d : ℕ} (a : ℝ) (A B : Mat d) :
    a * frobInner (A - B) (A - B) ≤
      a * (a + 1) * frobInner A A + (a + 1) * frobInner B B := by
  calc
    _ ≤ ∑ i : Fin d, ∑ j : Fin d,
        (a * (a + 1) * (A i j) ^ 2 + (a + 1) * (B i j) ^ 2) := by
      simp only [frobInner_eq_sum, Matrix.sub_apply, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      nlinarith [sq_nonneg (a * A i j + B i j)]
    _ = _ := by simp only [frobInner_eq_sum, Finset.mul_sum,
      Finset.sum_add_distrib, pow_two]

theorem forcingPrimitive_frob_le {d : ℕ} (i : Mat d) (E : ℕ → Mat d)
    (n : ℕ) {B : ℝ} (_hB : 0 ≤ B) (hi : frobInner i i ≤ B)
    (hE : ∀ r < n, frobInner (E r) (E r) ≤ B) :
    frobInner (forcingPrimitive i E n) (forcingPrimitive i E n) ≤
      (n + 1 : ℝ) ^ 2 * B := by
  induction n with
  | zero => simpa only [forcingPrimitive_zero, Nat.cast_zero, zero_add, one_pow, one_mul] using hi
  | succ n ih =>
    have hprev := ih (fun r hr => hE r (by omega))
    have hy := frob_scaled_sub_young ((n : ℝ) + 1) (E n) (forcingPrimitive i E n)
    have he := mul_le_mul_of_nonneg_left (hE n (by omega))
      (show (0 : ℝ) ≤ ((n : ℝ) + 1) * (n + 2) by positivity)
    have hp := mul_le_mul_of_nonneg_left hprev
      (show (0 : ℝ) ≤ (n : ℝ) + 2 by positivity)
    rw [forcingPrimitive_succ]
    apply le_of_mul_le_mul_left (a := (n : ℝ) + 1) _ (by positivity)
    push_cast at hprev ⊢
    nlinarith only [hy, he, hp]

theorem forcingPrimitive_offdiag {d : ℕ} (i : Mat d) (E : ℕ → Mat d) (n : ℕ)
    (hi : offdiagProjection d i = i) (hE : ∀ r < n, offdiagProjection d (E r) = E r) :
    offdiagProjection d (forcingPrimitive i E n) = forcingPrimitive i E n := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    rw [forcingPrimitive_succ, map_sub, hE n (by omega), ih (fun r hr => hE r (by omega))]

theorem forcingPrimitive_isSymm {d : ℕ} (i : Mat d) (E : ℕ → Mat d) (n : ℕ)
    (hi : i.IsSymm) (hE : ∀ r < n, (E r).IsSymm) :
    (forcingPrimitive i E n).IsSymm := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    exact (hE n (by omega)).sub (ih (fun r hr => hE r (by omega)))

theorem frob_sum_le_card {d : ℕ} {I : Type*} (s : Finset I) (M : I → Mat d) :
    frobInner (∑ i ∈ s, M i) (∑ i ∈ s, M i) ≤
      (s.card : ℝ) * ∑ i ∈ s, frobInner (M i) (M i) := by
  have hpoint (a b : Fin d) : (∑ i ∈ s, M i a b) ^ 2 ≤
      (s.card : ℝ) * ∑ i ∈ s, (M i a b) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => M i a b) (fun _ => (1 : ℝ))
    simpa only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
      mul_comm] using h
  calc
    _ ≤ ∑ a : Fin d, ∑ b : Fin d, (s.card : ℝ) * ∑ i ∈ s, (M i a b) ^ 2 := by
      simp only [frobInner_eq_sum, Matrix.sum_apply]
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      simpa only [pow_two] using hpoint a b
    _ = (s.card : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ i ∈ s, (M i a b) ^ 2 := by
      simp only [← Finset.mul_sum]
    _ = _ := by
      congr 1
      calc
        _ = ∑ a : Fin d, ∑ i ∈ s, ∑ b : Fin d, (M i a b) ^ 2 := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
        _ = ∑ i ∈ s, ∑ a : Fin d, ∑ b : Fin d, (M i a b) ^ 2 := by rw [Finset.sum_comm]
        _ = _ := by simp only [frobInner_eq_sum, pow_two]

noncomputable def rawPrimitiveConvolution {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (G : ℕ → Mat d) (N : ℕ) : Mat d :=
  ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j •
    aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (N - j)) (G j)

theorem rawPrimitiveConvolution_frob_le {d m : ℕ} (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (G : ℕ → Mat d) (N : ℕ) {B : ℝ}
    (hOff : ∀ j ≤ N, offdiagProjection d (G j) = G j)
    (hBound : ∀ j ≤ N, frobInner (G j) (G j) ≤ B) :
    frobInner (rawPrimitiveConvolution v γ G N) (rawPrimitiveConvolution v γ G N) ≤
      primitiveFrobConstant ^ 2 * (N + 1 : ℝ) ^ 2 * B := by
  let term := fun j => (-1 : ℝ) ^ j •
    aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (N - j)) (G j)
  have he (j : ℕ) (hj : j ∈ Finset.range (N + 1)) :
      frobInner (term j) (term j) ≤ primitiveFrobConstant ^ 2 * B := by
    have hjN : j ≤ N := by have hh := Finset.mem_range.mp hj; omega
    have h := rawPrimitive_response_frob_le v hγ hγ1 hG (N - j) (G j) (hOff j hjN)
    have hsign : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm j 2, pow_mul]
      norm_num
    dsimp [term]
    rw [frob_smul_self, hsign, one_mul]
    exact h.trans (mul_le_mul_of_nonneg_left (hBound j hjN) (sq_nonneg primitiveFrobConstant))
  have hsum := frob_sum_le_card (Finset.range (N + 1)) term
  have hsumBound := Finset.sum_le_sum (s := Finset.range (N + 1)) (fun j hj => he j hj)
  have hcard : ((Finset.range (N + 1)).card : ℝ) = N + 1 := by simp
  have hh := mul_le_mul_of_nonneg_left hsumBound (Nat.cast_nonneg (N + 1))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh
  rw [hcard] at hsum
  change frobInner (rawPrimitiveConvolution v γ G N) (rawPrimitiveConvolution v γ G N) ≤ _ at hsum
  apply hsum.trans
  convert hh using 1 <;> push_cast <;> ring

theorem finite_forcing_response_frob_le {d m : ℕ} (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (i : Mat d) (E : ℕ → Mat d) (N : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hiOff : offdiagProjection d i = i) (hEOff : ∀ r < N, offdiagProjection d (E r) = E r)
    (hi : frobInner i i ≤ B) (hE : ∀ r < N, frobInner (E r) (E r) ≤ B) :
    frobInner (rawPrimitiveConvolution v γ (forcingPrimitive i E) N)
      (rawPrimitiveConvolution v γ (forcingPrimitive i E) N) ≤
      primitiveFrobConstant ^ 2 * (N + 1 : ℝ) ^ 4 * B := by
  have hb (j : ℕ) (hj : j ≤ N) :
      frobInner (forcingPrimitive i E j) (forcingPrimitive i E j) ≤ (N + 1 : ℝ) ^ 2 * B := by
    have hp := forcingPrimitive_frob_le i E j hB hi (fun r hr => hE r (by omega))
    have hdim : (j + 1 : ℝ) ≤ N + 1 := by exact_mod_cast Nat.add_le_add_right hj 1
    exact hp.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hdim 2) hB)
  have hh := rawPrimitiveConvolution_frob_le v hγ hγ1 hG (forcingPrimitive i E) N
    (fun j hj => forcingPrimitive_offdiag i E j hiOff (fun r hr => hEOff r (by omega))) hb
  apply hh.trans_eq
  ring

end EllipsoidFitting.Graph.VerticalLongFiniteCoefficients

end

/-! ## `forcing_decomposition` -/

section

open Matrix MeasureTheory Filter Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.VerticalLongFiniteCoefficients
open Quantitative ProperRecursion HorizontalMPEvolution HorizontalStemExpansion
  HorizontalSpaceSupport HorizontalSourceMoments VerticalRepeatedRowSplit
  OriginalEstimatesProof OriginalEstimatesProof.CorePhysical MiddleMomentTools
  CompressedLiftGram MPInverse WrapTelescope MPForcedRecurrence

noncomputable def finiteCoefficientForcing {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) : ℕ → Mat d
  | 0 => initialFiniteCoefficientSector H v γ
  | r + 1 => laterFiniteCoefficientSector H r v γ

noncomputable def finiteCoefficientPrimitive {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) : ℕ → Mat d :=
  forcingPrimitive (usedRowCorrection v H) (finiteCoefficientForcing H v γ)

noncomputable def finiteCoefficientRawResponse {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (N : ℕ) : Mat d :=
  rawPrimitiveConvolution v γ (finiteCoefficientPrimitive H v γ) N

/-- All non-finite-label collision terms remain literal. In particular the
root-pair remainder and every deeper row/coordinate collision stay here. -/
noncomputable def collisionRemainderForcing {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : ℕ → Mat d
  | 0 => -(∑ τ ∈ H.support, H τ • verticalContractionRemainder τ v)
  | r + 1 => -(∑ τ ∈ H.support, H τ •
      verticalContractionRemainder (FramedShape.stem r τ.wrap) v)

theorem forcingPrimitive_add {d : ℕ} (i j : Mat d) (E F : ℕ → Mat d) (n : ℕ) :
    forcingPrimitive (i + j) (fun r => E r + F r) n =
      forcingPrimitive i E n + forcingPrimitive j F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [forcingPrimitive_succ, ih]
    abel

theorem actual_horizontalMPError_eq_finite_add_remainder {d m : ℕ}
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (n : ℕ) :
    horizontalMPError H v γ n = finiteCoefficientForcing H v γ n +
      collisionRemainderForcing H v n := by
  cases n with
  | zero =>
    change (∑ τ ∈ H.support, H τ • generalInitialMPError τ v γ) =
      initialFiniteCoefficientSector H v γ - _
    exact actual_initialMPError_eq_finite_sub_remainder H hH v γ
  | succ r =>
    change (∑ τ ∈ H.support, H τ • verticalMPError (FramedShape.stem r τ.wrap) v γ) =
      laterFiniteCoefficientSector H r v γ - _
    exact actual_laterMPError_eq_finite_sub_remainder H r v γ

theorem actual_horizontalMPPrimitive_eq_finite_add_remainder {d m : ℕ}
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (n : ℕ) :
    horizontalMPPrimitive H v γ n = finiteCoefficientPrimitive H v γ n +
      forcingPrimitive (-horizontalPositiveInitialCollision H v)
        (collisionRemainderForcing H v) n := by
  have he : horizontalMPError H v γ = fun r => finiteCoefficientForcing H v γ r +
      collisionRemainderForcing H v r := funext (actual_horizontalMPError_eq_finite_add_remainder H hH v γ)
  unfold horizontalMPPrimitive
  rw [horizontalInitialLiftError_eq_usedRow_sub_positive, sub_eq_add_neg, he,
    forcingPrimitive_add]
  rfl

/-- Exact complete raw primitive split before absolute values. This proves
the finite-label response's placement in the actual error, without asserting
any estimate on the displayed remaining collision response. -/
theorem actual_horizontalRawMPError_eq_finite_add_remainder {d m : ℕ}
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (N : ℕ) :
    horizontalRawMPError H v γ N = finiteCoefficientRawResponse H v γ N +
      rawPrimitiveConvolution v γ
        (forcingPrimitive (-horizontalPositiveInitialCollision H v) (collisionRemainderForcing H v)) N := by
  rw [horizontalRawMPError_eq_primitive_polynomial]
  simp only [actual_horizontalMPPrimitive_eq_finite_add_remainder H hH, map_add,
    smul_add, Finset.sum_add_distrib, finiteCoefficientRawResponse, rawPrimitiveConvolution]

theorem offdiagProjection_eq_self_of_diag_zero {d : ℕ} (M : Mat d)
    (hM : ∀ i, M i i = 0) : offdiagProjection d M = M := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [offdiagProjection_apply, SeedAlgebra.seedOffDiag, hM]
  · simp [offdiagProjection_apply, SeedAlgebra.seedOffDiag, hij]

theorem evaluate_diag_zero {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : evaluate v f i i = 0 := by
  simp only [evaluate, Finsupp.linearCombination_apply, Finsupp.sum,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, FramedShape.matrix_diag_eq_zero,
    mul_zero, Finset.sum_const_zero]

theorem weightedHorizontal_diag_zero {d m : ℕ} (H : FramedCombination)
    (w : FramedShape → ℝ) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    weightedHorizontalEvaluation v w H i i = 0 := by
  simp only [weightedHorizontalEvaluation, Finsupp.linearCombination_apply, Finsupp.sum,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, FramedShape.matrix_diag_eq_zero,
    mul_zero, Finset.sum_const_zero]

theorem initialFiniteCoefficientSector_isSymm {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ) (γ : ℝ) :
    (initialFiniteCoefficientSector H v γ).IsSymm :=
  (evaluate_isSymm _ v).add (weightedHorizontalEvaluation_isSymm v _
    (fun ν μ e => previousCoefficient_transposeIso ν μ e d γ) H hH)

theorem finiteCoefficientForcing_isSymm {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ) (γ : ℝ) (r : ℕ) :
    (finiteCoefficientForcing H v γ r).IsSymm := by
  cases r with
  | zero => exact initialFiniteCoefficientSector_isSymm H hH v γ
  | succ r => exact laterFiniteCoefficientSector_isSymm H hH r v γ

theorem usedRowCorrection_offdiag {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : offdiagProjection d (usedRowCorrection v H) = usedRowCorrection v H := by
  apply offdiagProjection_eq_self_of_diag_zero
  intro i
  simp only [usedRowCorrection, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    weightedHorizontal_diag_zero, smul_eq_mul, zero_add, mul_zero]

theorem finiteCoefficientForcing_offdiag {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ) (γ : ℝ) (r : ℕ) :
    offdiagProjection d (finiteCoefficientForcing H v γ r) = finiteCoefficientForcing H v γ r := by
  apply offdiagProjection_eq_self_of_diag_zero
  intro i
  cases r with
  | zero => simp only [finiteCoefficientForcing, initialFiniteCoefficientSector, Matrix.add_apply,
      evaluate_diag_zero, weightedHorizontal_diag_zero, zero_add]
  | succ r =>
    rw [finiteCoefficientForcing, ← laterFiniteCombination_evaluate H hH r v γ]
    exact evaluate_diag_zero _ v i

theorem rawPrimitiveConvolution_isSymm {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (G : ℕ → Mat d) (N : ℕ) (hSym : ∀ j ≤ N, (G j).IsSymm) :
    (rawPrimitiveConvolution v γ G N).IsSymm := by
  apply Matrix.IsSymm.ext
  intro a b
  simp only [rawPrimitiveConvolution, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j ≤ N := by have hh := Finset.mem_range.mp hj; omega
  have ht : (aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (N - j)) (G j)).IsSymm := by
    rw [offdiagLiftConstraint_polynomial_split]
    exact ((hSym j hjN).smul _).add (offdiagLift_isSymm v _)
  rw [ht.apply a b]

theorem finiteCoefficientRawResponse_isSymm {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ) (γ : ℝ) (N : ℕ) :
    (finiteCoefficientRawResponse H v γ N).IsSymm := by
  apply rawPrimitiveConvolution_isSymm
  intro j _
  exact forcingPrimitive_isSymm _ _ j (usedRowCorrection_isSymm v H)
    (fun r _ => finiteCoefficientForcing_isSymm H hH v γ r)

noncomputable def finiteCoefficientComponent {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (N : ℕ) (j : Fin (N + 1)) : Mat d :=
  if j.val = 0 then usedRowCorrection v H else finiteCoefficientForcing H v γ (j.val - 1)

theorem finiteCoefficientRawResponse_frob_le_component_sum
    {d m : ℕ} (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ))) (N : ℕ) :
    frobInner (finiteCoefficientRawResponse H v γ N) (finiteCoefficientRawResponse H v γ N) ≤
      primitiveFrobConstant ^ 2 * (N + 1 : ℝ) ^ 4 *
        ∑ j : Fin (N + 1), frobInner (finiteCoefficientComponent H v γ N j)
          (finiteCoefficientComponent H v γ N j) := by
  let B := ∑ j : Fin (N + 1), frobInner (finiteCoefficientComponent H v γ N j)
    (finiteCoefficientComponent H v γ N j)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => frobInner_self_nonneg _)
  have hi : frobInner (usedRowCorrection v H) (usedRowCorrection v H) ≤ B := by
    have hh := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin (N + 1) => frobInner (finiteCoefficientComponent H v γ N j)
        (finiteCoefficientComponent H v γ N j))
      (fun _ _ => frobInner_self_nonneg _) (Finset.mem_univ (0 : Fin (N + 1)))
    simpa only [B, finiteCoefficientComponent, Fin.val_zero, ite_true] using hh
  have hE (r : ℕ) (hr : r < N) :
      frobInner (finiteCoefficientForcing H v γ r) (finiteCoefficientForcing H v γ r) ≤ B := by
    let j : Fin (N + 1) := ⟨r + 1, by omega⟩
    have hh := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin (N + 1) => frobInner (finiteCoefficientComponent H v γ N j)
        (finiteCoefficientComponent H v γ N j))
      (fun _ _ => frobInner_self_nonneg _) (Finset.mem_univ j)
    simpa only [B, finiteCoefficientComponent, j, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_cancel] using hh
  exact finite_forcing_response_frob_le v hγ hγ1 hG _ _ N hB
    (usedRowCorrection_offdiag H v) (fun r _ => finiteCoefficientForcing_offdiag H hH v γ r) hi hE

end EllipsoidFitting.Graph.VerticalLongFiniteCoefficients

end

/-! ## `forcing_metadata` -/

section

open Matrix MeasureTheory Filter Asymptotics
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.VerticalLongFiniteCoefficients
open Quantitative ProperRecursion HorizontalMPEvolution HorizontalStemExpansion
  HorizontalSpaceSupport HorizontalSourceMoments VerticalRepeatedRowSplit
  OriginalEstimatesProof OriginalEstimatesProof.CorePhysical MiddleMomentTools
  CompressedLiftGram MPInverse WrapTelescope MPForcedRecurrence VerticalCoarseEnvelope

/-- Every numerical condition used by the literal finite-forcing moment
estimate follows uniformly from the original logarithmic budget. -/
theorem eventually_finiteCoefficient_metadata (κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ N Dv : ℕ,
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      0 < d ∧ Dv + 3 * (mpLongInverseCap κ d N + 2) + 1 ≤ d ∧
      (2 * (fixedWordCoreBase (32 * (Dv + mpLongInverseCap κ d N + 2)) : ℝ)) / d ≤ 1 / 2 ∧
      primitiveFrobConstant ^ 32 * (mpLongInverseCap κ d N + 1 : ℝ) ^ 80 *
        (64 * (Dv + 3 * (mpLongInverseCap κ d N + 2) : ℝ)) ^ 32 ≤ (d : ℝ) / 32 := by
  let Cdim : ℝ := 3 * κ + 14
  let Cgeom : ℝ := 2 * (500 * (32 * (κ + 5) + 1)) ^ 300
  let Cnum : ℝ := primitiveFrobConstant ^ 32 * (κ + 3) ^ 80 * (64 * (3 * κ + 13)) ^ 32
  let C : ℝ := Cdim + 4 * Cgeom + 32 * Cnum
  have hCdim : 0 ≤ Cdim := by dsimp [Cdim]; positivity
  have hCgeom : 0 ≤ Cgeom := by dsimp [Cgeom]; positivity
  have hCnum : 0 ≤ Cnum := by dsimp [Cnum]; positivity
  have hCdimC : Cdim ≤ C :=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) hCgeom)).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) hCnum))
  have hCgeomC : 4 * Cgeom ≤ C :=
    (le_add_of_nonneg_left hCdim).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) hCnum))
  have hCnumC : 32 * Cnum ≤ C :=
    le_add_of_nonneg_left (add_nonneg hCdim (mul_nonneg (by norm_num) hCgeom))
  have hs := (((Real.isLittleO_pow_log_id_atTop (n := 300)).const_mul_left C).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hs, hl, eventually_ge_atTop (1 : ℕ)] with d hs hl hd N Dv hbudget
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log (d : ℝ) := by linarith only [hl]
  have hdim : C * Real.log (d : ℝ) ^ 300 ≤ (d : ℝ) :=
    (le_abs_self _).trans (by
      simpa only [Function.comp_def, id_eq, Real.norm_eq_abs, abs_of_nonneg hdR.le] using hs)
  have hcap := mpLongInverseCap_le_log_multiple_of_budget hκ hl hbudget
  have hDv : (Dv : ℝ) ≤ Real.log (d : ℝ) := by
    unfold rawVertexBudget at hbudget
    push_cast at hbudget
    nlinarith only [hbudget, Nat.cast_nonneg N (α := ℝ)]
  have hW : (Dv + 3 * (mpLongInverseCap κ d N + 2) : ℝ) ≤
      (3 * κ + 13) * Real.log (d : ℝ) := by
    nlinarith only [hDv, hcap, hl]
  have hW1 : ((Dv + 3 * (mpLongInverseCap κ d N + 2) + 1 : ℕ) : ℝ) ≤
      Cdim * Real.log (d : ℝ) := by
    push_cast
    dsimp [Cdim]
    nlinarith only [hW, hl]
  have hL300 : Real.log (d : ℝ) ≤ Real.log (d : ℝ) ^ 300 :=
    (by simpa only [pow_one] using pow_le_pow_right₀ hl (by decide : 1 ≤ 300))
  have hdimension : Dv + 3 * (mpLongInverseCap κ d N + 2) + 1 ≤ d := by
    exact_mod_cast hW1.trans ((mul_le_mul_of_nonneg_left hL300 hCdim).trans
      ((mul_le_mul_of_nonneg_right hCdimC
        (pow_nonneg hlog 300)).trans hdim))
  have hR : (32 * (Dv + mpLongInverseCap κ d N + 2) + 1 : ℝ) ≤
      (32 * (κ + 5) + 1) * Real.log (d : ℝ) := by
    nlinarith only [hDv, hcap, hl]
  have hbase : (fixedWordCoreBase (32 * (Dv + mpLongInverseCap κ d N + 2)) : ℝ) ≤
      Cgeom * Real.log (d : ℝ) ^ 300 := by
    unfold fixedWordCoreBase
    push_cast
    calc
      _ ≤ 2 * (500 * ((32 * (κ + 5) + 1) * Real.log (d : ℝ))) ^ 300 := by gcongr
      _ = _ := by
        dsimp [Cgeom]
        rw [show 500 * ((32 * (κ + 5) + 1) * Real.log (d : ℝ)) =
          (500 * (32 * (κ + 5) + 1)) * Real.log (d : ℝ) by ring, mul_pow]
        simp only [mul_assoc]
  have hsmall : (2 * (fixedWordCoreBase (32 * (Dv + mpLongInverseCap κ d N + 2)) : ℝ)) / d ≤ 1 / 2 := by
    apply (div_le_iff₀ hdR).mpr
    have hh : 4 * Cgeom * Real.log (d : ℝ) ^ 300 ≤ (d : ℝ) :=
      (mul_le_mul_of_nonneg_right hCgeomC
        (pow_nonneg hlog 300)).trans hdim
    calc
      _ ≤ 2 * (Cgeom * Real.log (d : ℝ) ^ 300) :=
        mul_le_mul_of_nonneg_left hbase (by norm_num)
      _ = (1 / 2 : ℝ) * (4 * Cgeom * Real.log (d : ℝ) ^ 300) := by
        simp only [← mul_assoc, show (1 / 2 : ℝ) * 4 = 2 by norm_num]
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)
  have hcap1 : (mpLongInverseCap κ d N + 1 : ℝ) ≤ (κ + 3) * Real.log (d : ℝ) := by
    nlinarith only [hcap, hl]
  have hnum : primitiveFrobConstant ^ 32 * (mpLongInverseCap κ d N + 1 : ℝ) ^ 80 *
      (64 * (Dv + 3 * (mpLongInverseCap κ d N + 2) : ℝ)) ^ 32 ≤
      Cnum * Real.log (d : ℝ) ^ 112 := by
    calc
      _ ≤ primitiveFrobConstant ^ 32 * ((κ + 3) * Real.log (d : ℝ)) ^ 80 *
          (64 * ((3 * κ + 13) * Real.log (d : ℝ))) ^ 32 := by gcongr
      _ = _ := by
        dsimp [Cnum]
        rw [show 64 * ((3 * κ + 13) * Real.log (d : ℝ)) =
          (64 * (3 * κ + 13)) * Real.log (d : ℝ) by ring]
        rw [mul_pow, mul_pow, show Real.log (d : ℝ) ^ 112 =
          Real.log (d : ℝ) ^ 80 * Real.log (d : ℝ) ^ 32 from pow_add _ 80 32]
        ring
  have hnumeric : primitiveFrobConstant ^ 32 * (mpLongInverseCap κ d N + 1 : ℝ) ^ 80 *
      (64 * (Dv + 3 * (mpLongInverseCap κ d N + 2) : ℝ)) ^ 32 ≤ (d : ℝ) / 32 := by
    have hlogpow : Real.log (d : ℝ) ^ 112 ≤ Real.log (d : ℝ) ^ 300 :=
      pow_le_pow_right₀ hl (by decide)
    have hh : 32 * Cnum * Real.log (d : ℝ) ^ 300 ≤ (d : ℝ) :=
      (mul_le_mul_of_nonneg_right hCnumC
        (pow_nonneg hlog 300)).trans hdim
    have hh' := mul_le_mul_of_nonneg_left hlogpow hCnum
    apply hnum.trans (hh'.trans _)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hh
  exact ⟨by omega, hdimension, hsmall, hnumeric⟩

end EllipsoidFitting.Graph.VerticalLongFiniteCoefficients

end
