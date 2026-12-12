import graph.horizontal.stem_proper_expansion
import graph.offdiag.graph_terminal_decay
import graph.cyclic_bool_cut_count
import graph.semicircle.bias
import definitions
import graph.coefficient_bounds
import graph.mp.long_cap_label_room
import graph.small_coefficient_word_budget
import graph.horizontal.scaling
import graph.variance.seminorm

/-!
# Tail envelope

This module collects the following parts, each in its own section:

- `source_variance`
- `tail_envelope`
-/

/-! ## `source_variance` -/

section

open Matrix Polynomial MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.MiddleTailSourceVariance
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  HorizontalStemExpansion CompressedLiftGram VerticalMPCollision
  WrapTelescope

theorem abs_trace_le_of_qfBound {d : ℕ} {X : Mat d} {R : ℝ}
    (hX : QFBound X R) : |X.trace| ≤ (d : ℝ) * R := by
  have hdiag (i : Fin d) : |X i i| ≤ R := by
    simpa [Matrix.mulVec_single, dotProduct, Pi.single_apply] using
      hX.2 (Pi.single i 1)
  calc
    _ ≤ ∑ i : Fin d, |X i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, R := Finset.sum_le_sum (fun i _ => hdiag i)
    _ = _ := by simp

theorem semicircleError_two_trace {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    (semicircleError f 2 v).trace = (evaluate v f ^ 2).trace - d := by
  have he : aeval (evaluate v f) (varianceChebyshev 1 2) =
      evaluate v f ^ 2 - 1 := by
    simp [varianceChebyshev, pow_two]
  rw [semicircleError, he, Matrix.trace_sub, Matrix.trace_sub,
    evaluateFramed_trace_eq_zero, sub_zero, Matrix.trace_one, Fintype.card_fin]

/-- The arity-two matrix residual controls the actual normalized Frobenius
energy, because the genuine injective horizontal chain has zero trace. -/
theorem normalized_trace_square_close_of_semicircle_two {d m : ℕ} (hd : 0 < d)
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) {E : ℝ}
    (hE : QFBound (semicircleError f 2 v) E) :
    |(evaluate v f ^ 2).trace / d - 1| ≤ E := by
  have h := abs_trace_le_of_qfBound hE
  rw [semicircleError_two_trace] at h
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  apply (le_of_mul_le_mul_right ?_ hdR)
  calc
    |(evaluate v f ^ 2).trace / d - 1| * d =
        |((evaluate v f ^ 2).trace / d - 1) * d| := by
      rw [abs_mul, abs_of_pos hdR]
    _ =
        |(evaluate v f ^ 2).trace - d| := by
      congr 1
      field_simp
    _ ≤ _ := h.trans_eq (mul_comm _ _)

theorem normalized_trace_square_lower_of_semicircle_two {d m : ℕ} (hd : 0 < d)
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) {E : ℝ}
    (hE : QFBound (semicircleError f 2 v) E) :
    1 - E ≤ (evaluate v f ^ 2).trace / d := by
  have h := (abs_le.mp (normalized_trace_square_close_of_semicircle_two hd f v hE)).1
  linarith

theorem scale_sq_le_trace_square_add {d m : ℕ} (hd : 0 < d)
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) {σ E : ℝ}
    (hσ : σ ≠ 0) (hE : QFBound (semicircleError (σ⁻¹ • f) 2 v) E) :
    σ ^ 2 ≤ (evaluate v f ^ 2).trace / d + σ ^ 2 * E := by
  have h := normalized_trace_square_lower_of_semicircle_two hd (σ⁻¹ • f) v hE
  have he : (evaluate v (σ⁻¹ • f) ^ 2).trace / d =
      σ⁻¹ ^ 2 * ((evaluate v f ^ 2).trace / d) := by
    rw [map_smul, _root_.smul_pow, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [he] at h
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg σ)
  have hs : σ ^ 2 * (σ⁻¹ ^ 2 * ((evaluate v f ^ 2).trace / d)) =
      (evaluate v f ^ 2).trace / d := by field_simp
  rw [hs] at hh
  nlinarith only [hh]

/-- The homogeneous arity-two error costs the original coefficient budget
when the normalizing scale is at least one. -/
theorem coefficientMomentFactor_rescale_le {D : ℕ} (hD : 1 ≤ D)
    {σ A q : ℝ} (hσ : 1 ≤ σ) (hA : σ ≤ A) :
    σ ^ 2 * coefficientMomentFactor (max 1 (A / σ)) q D ≤
      coefficientMomentFactor (max 1 A) q D := by
  have hσpos : 0 < σ := by linarith
  have hAone : 1 ≤ A := hσ.trans hA
  have hratio : 1 ≤ A / σ := (le_div_iff₀ hσpos).mpr (by simpa using hA)
  rw [max_eq_right hratio, max_eq_right hAone]
  have hp : σ ^ 2 ≤ σ ^ (3 * D) := pow_le_pow_right₀ hσ (by omega)
  have hnonneg : 0 ≤ (3 * (A / σ)) ^ (3 * D) := by positivity
  have hm := mul_le_mul_of_nonneg_right hp hnonneg
  have he : σ ^ (3 * D) * (3 * (A / σ)) ^ (3 * D) =
      (3 * A) ^ (3 * D) := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [he] at hm
  unfold coefficientMomentFactor
  nlinarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (q * D))]

theorem sqrt_leadingVariance_le_l1 {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : DerivationTree →₀ ℝ) (hp : ∀ t ∈ f.support, Cactus.Proper t) :
    Real.sqrt (leadingVariance γ f) ≤ finiteCoefficientL1 f := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨finiteCoefficientL1_nonneg f, ?_⟩
  calc
    _ ≤ ∑ t ∈ f.support, γ ^ t.cost * (f t) ^ 2 := leadingVariance_le f hp hγ
    _ ≤ ∑ t ∈ f.support, |f t| ^ 2 := by
      apply Finset.sum_le_sum
      intro t _
      simpa only [one_mul, sq_abs] using mul_le_mul_of_nonneg_right
        (pow_le_one₀ hγ hγ1 : γ ^ t.cost ≤ 1) (sq_nonneg (f t))
    _ ≤ _ := by
      simpa only [finiteCoefficientL1, Finsupp.sum] using
        Finset.sum_sq_le_sq_sum_of_nonneg (s := f.support) (fun t _ => abs_nonneg (f t))

theorem scale_le_radius_of_sq_bound {σ RH E K n : ℝ}
    (hσ : 0 ≤ σ) (hRH : 0 ≤ RH) (hE : 0 ≤ E) (hK : 0 ≤ K) (hn : 0 ≤ n)
    (hbound : σ ^ 2 ≤ 51 * RH ^ 2 + 3 * E ^ 2 + K * n) :
    σ ≤ 8 * RH + 2 * E + K + n + 1 := by
  have hA : 0 ≤ 8 * RH + 2 * E := by positivity
  have hB : 0 ≤ K + n + 1 := by positivity
  have hAB := mul_nonneg hA hB
  have hRE := mul_nonneg hRH hE
  have hKn := mul_nonneg hK hn
  have hR : 0 ≤ 8 * RH + 2 * E + K + n + 1 := by positivity
  apply (sq_le_sq₀ hσ hR).mp
  nlinarith [sq_nonneg K, sq_nonneg n, sq_nonneg RH, sq_nonneg E]

theorem norm_le_of_qfBound {d : ℕ} {X : Mat d} {R : ℝ}
    (hX : QFBound X R) (hR : 0 ≤ R) : ‖X‖ ≤ R := by
  have hs : IsSelfAdjoint X := (Matrix.isHermitian_iff_isSymm.mpr hX.1).isSelfAdjoint
  rw [← cfc_id ℝ X hs]
  exact norm_cfc_le hR (fun x hx => by
    simpa only [id_eq, Real.norm_eq_abs] using
      abs_le.mpr (spectrum_subset_Icc_of_QFBound hX hx))

theorem frob_le_dim_of_qfBound {d : ℕ} {X : Mat d} {R : ℝ}
    (hX : QFBound X R) (hR : 0 ≤ R) : frobInner X X ≤ (d : ℝ) * R ^ 2 := by
  exact (frobInner_self_le_dim_mul_opNorm_sq X).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_qfBound hX hR) 2)
      (Nat.cast_nonneg d))

theorem frob_three_sum_le {d : ℕ} (A B C : Mat d) :
    frobInner (A + B + C) (A + B + C) ≤
      3 * (frobInner A A + frobInner B B + frobInner C C) := by
  calc
    _ ≤ ∑ i : Fin d, ∑ j : Fin d,
        3 * (A i j ^ 2 + B i j ^ 2 + C i j ^ 2) := by
      simp only [frobInner_eq_sum, Matrix.add_apply]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      nlinarith [sq_nonneg (A i j - B i j), sq_nonneg (A i j - C i j),
        sq_nonneg (B i j - C i j)]
    _ = _ := by
      simp only [frobInner_eq_sum, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, pow_two]

theorem trace_square_eq_frob {d : ℕ} {X : Mat d} (hX : X.IsSymm) :
    (X ^ 2).trace = frobInner X X := by
  simp only [frobInner, hX.eq, pow_two]

/-- The true matrix-space lift on a horizontal source has a Frobenius bound;
this does not require an operator-norm bound for the lift on arbitrary inputs. -/
theorem horizontalStem_zero_frob_le {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ) {γ RH E : ℝ}
    (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hroom : ∀ τ ∈ H.support, τ.squares ≤ m)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (hRH : 0 ≤ RH) (hInput : QFBound (evaluateFramed v H) RH)
    (hE : 0 ≤ E) (hError : QFBound (horizontalInitialLiftError H v) E) :
    frobInner (horizontalStem H v 0) (horizontalStem H v 0) ≤
      (d : ℝ) * (51 * RH ^ 2 + 3 * E ^ 2) := by
  have hdiag : offdiagProjection d (evaluateFramed v H) = evaluateFramed v H := by
    have hz (i : Fin d) : evaluateFramed v H i i = 0 := by
      simp only [evaluateFramed, Finsupp.linearCombination_apply, Finsupp.sum,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        FramedShape.matrix_diag_eq_zero, mul_zero, Finset.sum_const_zero]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [offdiagProjection_apply, SeedAlgebra.seedOffDiag, hz]
    · simp [offdiagProjection_apply, SeedAlgebra.seedOffDiag, hij]
  have hInputF := frob_le_dim_of_qfBound hInput hRH
  have hErrorF := frob_le_dim_of_qfBound hError hE
  have hmeasure := constraintMap_energy_le_frob_of_mp_window v hγ hγ1 hG
    (evaluateFramed v H) hdiag
  have hlift := offdiagLift_frob_le_of_mp_window v hγ hγ1 hG
    (constraintMap v (evaluateFramed v H))
  have hLiftF : frobInner (offdiagLiftConstraint v (evaluateFramed v H))
      (offdiagLiftConstraint v (evaluateFramed v H)) ≤
      16 * frobInner (evaluateFramed v H) (evaluateFramed v H) := by
    change frobInner (offdiagLift v (constraintMap v (evaluateFramed v H)))
      (offdiagLift v (constraintMap v (evaluateFramed v H))) ≤ _
    exact hlift.trans (by linarith only [hmeasure])
  rw [horizontalStem_zero H v γ hH hroom hcal]
  have hsum := frob_three_sum_le (offdiagLiftConstraint v (evaluateFramed v H))
    (-γ • evaluateFramed v H) (horizontalInitialLiftError H v)
  have hscale : frobInner (-γ • evaluateFramed v H) (-γ • evaluateFramed v H) =
      γ ^ 2 * frobInner (evaluateFramed v H) (evaluateFramed v H) := by
    simp only [frobInner_eq_sum, Matrix.smul_apply, smul_eq_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hscale] at hsum
  have hγsq : γ ^ 2 ≤ 1 := by nlinarith
  have hFnonneg := frobInner_self_nonneg (evaluateFramed v H)
  have hscaled := mul_le_mul_of_nonneg_right hγsq hFnonneg
  change frobInner (_ - _ + _) (_ - _ + _) ≤ _
  have he : offdiagLiftConstraint v (evaluateFramed v H) - γ • evaluateFramed v H +
      horizontalInitialLiftError H v =
      offdiagLiftConstraint v (evaluateFramed v H) + (-γ • evaluateFramed v H) +
        horizontalInitialLiftError H v := by module
  rw [he]
  nlinarith only [hsum, hLiftF, hInputF, hErrorF, hscaled]

/-- This supplies the useful homogeneous lower bound: after applying the
normalized arity-two residual theorem, multiply its error by σ². -/
theorem horizontalStem_scale_sq_le {d m : ℕ} (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (v : Fin m → Fin d → ℝ) {γ RH E σ δ : ℝ}
    (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hroom : ∀ τ ∈ H.support, τ.squares ≤ m)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (hRH : 0 ≤ RH) (hInput : QFBound (evaluateFramed v H) RH)
    (hE : 0 ≤ E) (hError : QFBound (horizontalInitialLiftError H v) E)
    (hσ : σ ≠ 0)
    (hSC : QFBound (semicircleError (σ⁻¹ • horizontalStemExpansion H 0) 2 v) δ) :
    σ ^ 2 ≤ 51 * RH ^ 2 + 3 * E ^ 2 + σ ^ 2 * δ := by
  have hs := scale_sq_le_trace_square_add hd (horizontalStemExpansion H 0) v hσ hSC
  rw [evaluate_horizontalStemExpansion H hH v 0,
    trace_square_eq_frob (by
      rw [← evaluate_horizontalStemExpansion H hH v 0]
      exact evaluate_isSymm _ v)] at hs
  have hf := horizontalStem_zero_frob_le H hH v hγ hγ1 hcal hroom hG
    hRH hInput hE hError
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hfd : frobInner (horizontalStem H v 0) (horizontalStem H v 0) / d ≤
      51 * RH ^ 2 + 3 * E ^ 2 := (div_le_iff₀ hdR).mpr (by
    simpa only [mul_comm] using hf)
  linarith only [hs, hfd]

end EllipsoidFitting.Graph.MiddleTailSourceVariance

end

/-! ## `tail_envelope` -/

section

open Matrix MeasureTheory Filter Topology
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.MiddleEnvelope
open Quantitative

noncomputable def intermediateParameter (Dv : ℕ) (A R : ℝ) : ℝ :=
  min (Dv : ℝ) (Real.log (max 1 (A / R)))

noncomputable def intermediateExtra (Dv : ℕ) (A R : ℝ) : ℕ :=
  Nat.ceil (1024 * intermediateParameter Dv A R)

noncomputable def intermediateCutoff (N Dv : ℕ) (A R : ℝ) : ℕ :=
  N + intermediateExtra Dv A R

theorem intermediateParameter_nonneg (Dv : ℕ) (A R : ℝ) :
    0 ≤ intermediateParameter Dv A R :=
  le_min (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))

theorem intermediateParameter_le_dimension (Dv : ℕ) (A R : ℝ) :
    intermediateParameter Dv A R ≤ Dv := min_le_left _ _

theorem intermediateParameter_le_log {Dv : ℕ} {A R : ℝ}
    (hA : 0 ≤ A) (hR : 1 ≤ R) :
    intermediateParameter Dv A R ≤ Real.log (max 1 A) := by
  apply (min_le_right _ _).trans
  apply Real.log_le_log (by positivity)
  exact max_le_max le_rfl (div_le_self hA hR)

theorem intermediateExtra_le_dimension (Dv : ℕ) (A R : ℝ) :
    intermediateExtra Dv A R ≤ 1024 * Dv := by
  unfold intermediateExtra
  apply Nat.ceil_le.mpr
  push_cast
  exact mul_le_mul_of_nonneg_left (intermediateParameter_le_dimension _ _ _) (by norm_num)

theorem intermediateExtra_le_parameter_add_one (Dv : ℕ) (A R : ℝ) :
    (intermediateExtra Dv A R : ℝ) ≤ 1024 * intermediateParameter Dv A R + 1 := by
  exact (Nat.ceil_lt_add_one (mul_nonneg (by norm_num)
    (intermediateParameter_nonneg _ _ _))).le

theorem exp_scaled_parameter_le {Dv : ℕ} {A R c : ℝ}
    (hA : 0 ≤ A) (hR : 1 ≤ R) (_hc : 0 ≤ c) :
    Real.exp (c * intermediateParameter Dv A R) ≤
      Real.exp (c^2 / 4) * (max 1 A)^Dv := by
  let t := intermediateParameter Dv A R
  have ht : 0 ≤ t := intermediateParameter_nonneg _ _ _
  have hx : t ≤ Dv := intermediateParameter_le_dimension _ _ _
  have hy : t ≤ Real.log (max 1 A) := intermediateParameter_le_log hA hR
  have hy0 : 0 ≤ Real.log (max 1 A) := Real.log_nonneg (le_max_left _ _)
  have ht2 : t^2 ≤ (Dv : ℝ) * Real.log (max 1 A) := by
    exact (by nlinarith only [sq_nonneg t] : t^2 ≤ t*t).trans
      (mul_le_mul hx hy ht (Nat.cast_nonneg _))
  have hct : c*t ≤ c^2/4+(Dv : ℝ)*Real.log (max 1 A) := by
    nlinarith only [sq_nonneg (t-c/2), ht2]
  calc
    _ ≤ Real.exp (c^2/4+(Dv : ℝ)*Real.log (max 1 A)) := Real.exp_le_exp.mpr hct
    _ = _ := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity : 0 < max 1 A)]

theorem intermediate_power_extra_le (Dv : ℕ) (A R : ℝ) :
    (27 : ℝ)^(3 * intermediateExtra Dv A R) ≤
      Real.exp 81 * Real.exp (82944 * intermediateParameter Dv A R) := by
  have h27 : (27 : ℝ) ≤ Real.exp 27 := by linarith [Real.add_one_le_exp (27 : ℝ)]
  have hn := intermediateExtra_le_parameter_add_one Dv A R
  calc
    _ ≤ (Real.exp 27)^(3 * intermediateExtra Dv A R) :=
      pow_le_pow_left₀ (by norm_num) h27 _
    _ = Real.exp (81 * (intermediateExtra Dv A R : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    _ ≤ Real.exp (81 + 82944 * intermediateParameter Dv A R) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hn]
    _ = _ := Real.exp_add _ _

noncomputable def headEnvelopeConstant : ℝ :=
  65536 * Real.exp (81 + (82944 : ℝ)^2/4)

theorem headEnvelopeConstant_pos : 0 < headEnvelopeConstant := by
  unfold headEnvelopeConstant
  positivity

theorem intermediate_head_envelope {N Dv : ℕ} {A R q : ℝ}
    (hA : 0 ≤ A) (hR : 1 ≤ R) (hq : 1 ≤ q) :
    (64 * (intermediateCutoff N Dv A R + 1 : ℕ) * A) *
        (27 : ℝ)^(Dv + 3 * (intermediateCutoff N Dv A R + 1)) ≤
      headEnvelopeConstant * coefficientMomentFactor (rawCoefficientBudget N A) q
        (rawVertexBudget N Dv) := by
  let L := intermediateCutoff N Dv A R
  let n := intermediateExtra Dv A R
  let V := rawVertexBudget N Dv
  let B := rawCoefficientBudget N A
  have hV : 1 ≤ V := by dsimp [V,rawVertexBudget]; omega
  have hVR : (1 : ℝ) ≤ V := by exact_mod_cast hV
  have hB : 1 ≤ B := by
    dsimp [B,rawCoefficientBudget]
    nlinarith only [mul_nonneg (by positivity : (0 : ℝ) ≤ 144*(N+1)) hA]
  have hAB : max 1 A ≤ B := by
    apply max_le hB
    dsimp [B,rawCoefficientBudget]
    have hN : (1 : ℝ) ≤ N+1 := by nlinarith only [Nat.cast_nonneg (α:=ℝ) N]
    nlinarith only [hA, hN]
  have hL : L + 1 ≤ 1024 * V := by
    have hn := intermediateExtra_le_dimension Dv A R
    dsimp [L,intermediateCutoff,n,V,rawVertexBudget] at *
    omega
  have hLq : (L+1 : ℕ) ≤ 1024*(q*(V : ℝ))^2 := by
    have hL' : ((L+1 : ℕ) : ℝ) ≤ 1024*V := by exact_mod_cast hL
    have hqV : (V : ℝ) ≤ q*V := le_mul_of_one_le_left (Nat.cast_nonneg _) hq
    have hqV0 : 0 ≤ q*(V : ℝ) := by positivity
    nlinarith only [hL',hVR,hqV,hqV0]
  have hexp := exp_scaled_parameter_le (Dv:=Dv) hA hR (by norm_num : (0 : ℝ) ≤ 82944)
  have hpow := intermediate_power_extra_le Dv A R
  have hsmallbase : A*(max 1 A)^Dv ≤ B^(3*V) := by
    calc
      _ ≤ B*B^Dv := mul_le_mul ((le_max_right (1 : ℝ) A).trans hAB)
        (pow_le_pow_left₀ (by positivity) hAB _) (by positivity) (zero_le_one.trans hB)
      _ = B^(Dv+1) := by rw [pow_succ]; ring
      _ ≤ _ := pow_le_pow_right₀ hB (by dsimp only [V,rawVertexBudget]; omega)
  have hbase : (27 : ℝ)^(Dv+3*N+3) ≤ (27 : ℝ)^V :=
    pow_le_pow_right₀ (by norm_num) (by dsimp [V,rawVertexBudget]; omega)
  have hvertex : Dv+3*(L+1) = (Dv+3*N+3)+3*n := by
    dsimp [L,intermediateCutoff,n]
    omega
  change (64*((L+1 : ℕ) : ℝ)*A)*(27 : ℝ)^(Dv+3*(L+1)) ≤ _
  rw [hvertex,pow_add]
  calc
    _ ≤ (64*(1024*(q*(V : ℝ))^2)*A)*
        ((27 : ℝ)^V*(Real.exp 81*(Real.exp ((82944 : ℝ)^2/4)*(max 1 A)^Dv))) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLq (by norm_num)) hA
      · exact mul_le_mul hbase (hpow.trans
          (mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg _))) (by positivity) (by positivity)
      · positivity
      · positivity
    _ = (65536*Real.exp (81+(82944 : ℝ)^2/4))*
        ((27 : ℝ)^V*(A*(max 1 A)^Dv)*(q*(V : ℝ))^2) := by
      rw [Real.exp_add]
      ring
    _ ≤ headEnvelopeConstant*((27 : ℝ)^V*B^(3*V)*(q*(V : ℝ))^2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmallbase (by positivity))
          (sq_nonneg _)) headEnvelopeConstant_pos.le
    _ = _ := by
      change headEnvelopeConstant*((27 : ℝ)^V*B^(3*V)*(q*(V : ℝ))^2) =
        headEnvelopeConstant*((3*B)^(3*V)*(q*(V : ℝ))^2)
      rw [mul_pow (3 : ℝ) B (3*V),
        show (3 : ℝ)^(3*V)=(27 : ℝ)^V by rw [pow_mul]; norm_num]

theorem intermediate_head_envelope_of_le {N Dv M : ℕ} {A R q : ℝ}
    (hM : M ≤ intermediateCutoff N Dv A R)
    (hA : 0 ≤ A) (hR : 1 ≤ R) (hq : 1 ≤ q) :
    (64 * (M+1 : ℕ) * A) * (27 : ℝ)^(Dv+3*(M+1)) ≤
      headEnvelopeConstant * coefficientMomentFactor (rawCoefficientBudget N A) q
        (rawVertexBudget N Dv) := by
  apply le_trans ?_ (intermediate_head_envelope hA hR hq)
  apply mul_le_mul
  · apply mul_le_mul_of_nonneg_right _ hA
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 64)
    exact_mod_cast Nat.add_le_add_right hM 1
  · exact pow_le_pow_right₀ (by norm_num) (by omega)
  · positivity
  · positivity

theorem intermediate_extra_decay (Dv : ℕ) (A R : ℝ) :
    Real.exp (85 * intermediateParameter Dv A R) *
      (7/8 : ℝ)^intermediateExtra Dv A R ≤ 1 := by
  have ht := intermediateParameter_nonneg Dv A R
  have hn : 1024 * intermediateParameter Dv A R ≤
      (intermediateExtra Dv A R : ℝ) := Nat.le_ceil _
  have he : (7/8 : ℝ) ≤ Real.exp (-1/8 : ℝ) := by
    linarith only [Real.add_one_le_exp (-1/8 : ℝ)]
  have hpow : (7/8 : ℝ)^intermediateExtra Dv A R ≤
      Real.exp (-((intermediateExtra Dv A R : ℝ)/8)) := by
    calc
      _ ≤ (Real.exp (-1/8 : ℝ))^intermediateExtra Dv A R :=
        pow_le_pow_left₀ (by norm_num) he _
      _ = _ := by rw [←Real.exp_nat_mul]; congr 1; ring
  calc
    _ ≤ Real.exp (85 * intermediateParameter Dv A R) *
        Real.exp (-((intermediateExtra Dv A R : ℝ)/8)) :=
      mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
    _ = Real.exp (85 * intermediateParameter Dv A R-
        (intermediateExtra Dv A R : ℝ)/8) := by rw [←Real.exp_add]; congr 1
    _ ≤ Real.exp 0 := by apply Real.exp_le_exp.mpr; nlinarith only [hn,ht]
    _ = 1 := Real.exp_zero

theorem intermediate_far_coefficient {Dv : ℕ} {A R S sigma : ℝ}
    (_hA : 0 ≤ A) (hR : 1 ≤ R) (hRS : R ≤ S) (hsigma : sigma ≤ S) :
    min A (Real.exp (85*((Dv : ℝ)+4))*sigma) ≤
      (Real.exp 340*S) * Real.exp (85*intermediateParameter Dv A R) := by
  let y := Real.log (max 1 (A/R))
  have hy : 0 ≤ y := Real.log_nonneg (le_max_left _ _)
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hS0 : 0 ≤ S := (zero_le_one.trans hR).trans hRS
  by_cases hdy : (Dv : ℝ) ≤ y
  · have ht : intermediateParameter Dv A R = Dv := min_eq_left hdy
    rw [ht]
    calc
      _ ≤ Real.exp (85*((Dv : ℝ)+4))*sigma := min_le_right _ _
      _ ≤ Real.exp (85*((Dv : ℝ)+4))*S :=
        mul_le_mul_of_nonneg_left hsigma (Real.exp_nonneg _)
      _ = _ := by rw [show 85*((Dv : ℝ)+4)=340+85*Dv by ring,Real.exp_add]; ring
  · have hyd : y ≤ Dv := (lt_of_not_ge hdy).le
    have ht : intermediateParameter Dv A R = y := min_eq_right hyd
    rw [ht]
    have hAe : A ≤ R*Real.exp y := by
      rw [show Real.exp y=max 1 (A/R) by exact Real.exp_log (by positivity)]
      calc
        _ = R*(A/R) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hR0.le
    have hAe' : A ≤ S*Real.exp (85*y) := hAe.trans
      (mul_le_mul hRS (Real.exp_le_exp.mpr (by nlinarith only [hy]))
        (Real.exp_nonneg _) hS0)
    exact (min_le_left _ _).trans (hAe'.trans
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hS0 (by
          exact (Real.one_le_exp_iff).mpr (by norm_num : (0 : ℝ) ≤ 340)))
        (Real.exp_nonneg _)))

theorem intermediate_far_envelope {N Dv : ℕ} {A R S sigma : ℝ}
    (hA : 0 ≤ A) (hR : 1 ≤ R) (hRS : R ≤ S) (hsigma : sigma ≤ S) :
    min A (Real.exp (85*((Dv : ℝ)+4))*sigma) *
        (7/8 : ℝ)^intermediateCutoff N Dv A R ≤
      Real.exp 340*S*(7/8 : ℝ)^N := by
  have hcoef := intermediate_far_coefficient (Dv:=Dv) hA hR hRS hsigma
  have hS0 : 0 ≤ S := (zero_le_one.trans hR).trans hRS
  unfold intermediateCutoff
  rw [pow_add]
  calc
    _ ≤ ((Real.exp 340*S)*Real.exp (85*intermediateParameter Dv A R))*
        ((7/8 : ℝ)^N*(7/8 : ℝ)^intermediateExtra Dv A R) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = (Real.exp 340*S*(7/8 : ℝ)^N)*
        (Real.exp (85*intermediateParameter Dv A R)*
          (7/8 : ℝ)^intermediateExtra Dv A R) := by ring
    _ ≤ (Real.exp 340*S*(7/8 : ℝ)^N)*1 :=
      mul_le_mul_of_nonneg_left (intermediate_extra_decay _ _ _) (by positivity)
    _ = _ := mul_one _

theorem intermediateCutoff_add_one_le_budget (N Dv : ℕ) (A R : ℝ) :
    intermediateCutoff N Dv A R + 1 ≤ 1024 * rawVertexBudget N Dv := by
  have hn := intermediateExtra_le_dimension Dv A R
  dsimp [intermediateCutoff,rawVertexBudget]
  omega

theorem intermediate_vertex_le_budget (N Dv : ℕ) (A R : ℝ) :
    Dv + 3*(intermediateCutoff N Dv A R + 1) ≤ 3073 * rawVertexBudget N Dv := by
  have hL := intermediateCutoff_add_one_le_budget N Dv A R
  have hDv : Dv ≤ rawVertexBudget N Dv := by unfold rawVertexBudget; omega
  omega

theorem intermediateCutoff_le_longCap {d N Dv : ℕ} {A R κ : ℝ}
    (hκ : 1024 ≤ κ)
    (hbudget : (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ)) :
    intermediateCutoff N Dv A R ≤ MPInverse.mpLongInverseCap κ d N := by
  have hL := intermediateCutoff_add_one_le_budget N Dv A R
  have hLR : (intermediateCutoff N Dv A R : ℝ) ≤ 1024 * rawVertexBudget N Dv := by
    exact_mod_cast (show intermediateCutoff N Dv A R ≤ 1024 * rawVertexBudget N Dv from by omega)
  have hlog : 0 ≤ Real.log (d : ℝ) := (Nat.cast_nonneg _).trans hbudget
  have hle : (intermediateCutoff N Dv A R : ℝ) ≤ κ * Real.log (d : ℝ) :=
    hLR.trans ((mul_le_mul_of_nonneg_left hbudget (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hκ hlog))
  apply le_trans (b:=Nat.ceil (κ*Real.log (d : ℝ)))
  · exact_mod_cast hle.trans (Nat.le_ceil _)
  · exact le_max_right _ _


end EllipsoidFitting.Graph.MiddleEnvelope

open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.NormalizedCoefficients
open Quantitative ProperRecursion NonnegativeMoments VarianceCostCoefficients
  IsomorphismReduction HorizontalStemExpansion

theorem eq_zero_of_leadingVariance_eq_zero {f : DerivationTree →₀ ℝ}
    (hf : Separated f) {γ : ℝ} (hγ : 1/4 ≤ γ)
    (hvar : leadingVariance γ f = 0) : f = 0 := by
  ext t
  by_cases ht : t ∈ f.support
  · have h := coefficient_sq_le_cost_mul_variance hf hγ ht
    rw [hvar,mul_zero] at h
    simpa only [Finsupp.zero_apply] using (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
  · simpa only [Finsupp.zero_apply] using
      (show f t = 0 by simpa only [Finsupp.mem_support_iff,not_not] using ht)

/-- The intrinsic coefficient estimate is homogeneous down to variance zero.
It needs no lower bound on the variance or its square root. -/
theorem l1_le_exp_mul_sqrt_variance {f : DerivationTree →₀ ℝ}
    (hf : Separated f) {γ : ℝ} (hγ : 1/4 ≤ γ) {Dv : ℕ}
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv) :
    finiteCoefficientL1 f ≤ Real.exp (85*((Dv : ℝ)+1))*Real.sqrt (leadingVariance γ f) := by
  have hv : 0 ≤ leadingVariance γ f := leadingVariance_nonneg (by linarith) f
  by_cases hz : leadingVariance γ f = 0
  · rw [eq_zero_of_leadingVariance_eq_zero hf hγ hz]
    simp [leadingVariance]
  · have hvpos : 0 < leadingVariance γ f := lt_of_le_of_ne hv (Ne.symm hz)
    let sigma := Real.sqrt (leadingVariance γ f)
    have hs : 0 < sigma := Real.sqrt_pos.mpr hvpos
    have hsep : Separated (sigma⁻¹ • f) := by
      intro t ht u hu htu
      exact hf t (Finsupp.support_smul ht) u (Finsupp.support_smul hu) htu
    have hnorm : leadingVariance γ (sigma⁻¹ • f) = 1 := leadingVariance_normalize γ f hvpos
    have hsz : ∀ t ∈ (sigma⁻¹ • f).support,
        (Cactus.encode t).toShape.vertexCount ≤ Dv :=
      fun t ht => hsize t (Finsupp.support_smul ht)
    have hl1 := l1_le_exp hsep hγ hnorm hsz
    rw [finiteCoefficientL1_smul,abs_of_pos (inv_pos.mpr hs)] at hl1
    calc
      _ = sigma*(sigma⁻¹*finiteCoefficientL1 f) := by field_simp
      _ ≤ sigma*Real.exp (85*((Dv : ℝ)+1)) :=
        mul_le_mul_of_nonneg_left hl1 hs.le
      _ = _ := mul_comm _ _

theorem collected_horizontalStem_zero_l1_le_exp_sqrt
    (H : FramedCombination) (hH : H ∈ horizontalSpace) {Dv : ℕ}
    (hsize : ∀ τ ∈ H.support,τ.toShape.vertexCount ≤ Dv)
    {γ : ℝ} (hγ : 1/4 ≤ γ) :
    finiteCoefficientL1 (collect (horizontalStemExpansion H 0)) ≤
      Real.exp (85*((Dv : ℝ)+4))*
        Real.sqrt (leadingVariance γ (horizontalStemExpansion H 0)) := by
  have hsz := horizontalStemExpansion_support_vertexCount H hH Dv 0 hsize
  have hbound := l1_le_exp_mul_sqrt_variance
    (collect_reduced (horizontalStemExpansion H 0)) hγ
    (Dv:=Dv+3) (fun t ht => by
      simpa only [zero_add,Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.mul_one] using
        hsz t (collect_support _ ht))
  simpa only [Nat.cast_add,Nat.cast_ofNat,show (3 : ℝ)+1=4 by norm_num,
    add_assoc,collect_variance] using hbound


end EllipsoidFitting.Graph.NormalizedCoefficients

end
