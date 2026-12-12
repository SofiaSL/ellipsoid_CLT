import proof.seed.middle
import proof.seed.middle_moment

/-!
# Optional reduction of the seed graph defect to two remainder estimates

Whenever both Gram matrices are invertible (in particular on the off-diagonal Gram window), the
seed graph-defect matrix `rawSeedLeading T - offDiagPart (seedInverseApproximant T)` splits exactly into four
parts (`seed_graph_defect_decomposition`):

* `offdiagLift ((p_T(G) - G⁻¹) η)`, the inverse-polynomial error of the raw seed polynomial
  `p_T = seedRawInversePolynomial`; it is `O(d^(-2))` at every long cap
  (`eventually_seed_polynomial_error_le`);
* `offdiagInverseProjection (diagonalPart calR)`, the correction between the compressed and the
  full Gram inverse (`offDiagPart_calR_eq`);
* `seedCollisionResponse T`, the raw seed minus its polynomial mode, a polynomial random matrix;
  `seedCollisionResponse_succ_eq` writes it as minus the leaf boundary collision through the raw
  seed polynomial, plus the raw sum of the responses to the leaf's literal collision forcing;
* the off-diagonal part of the long-cap inverse error, bounded pointwise by S2.

`seed_graph_defect_of_remainders` proves the exact seed graph-defect estimate from a bound on the second part
at the N-free radius `C * d^(-1/180)`, which lies below the original seed radius on the whole
budget window (`rpow_neg_one_div_180_le_seedRadius`), and a bound on the third part at the
original seed radius `C * seedRadius ε d N seedMiddleRatio`. The off-diagonal window costs `1/32`
of the small failure; the two bounds may split any `7/32` of it. These are sufficient component estimates for this optional route; the
canonical outstanding input remains `SeedGraphDefectObligation`. No component
estimate is supplied by this module, and separate bounds need not be equivalent
to the combined defect estimate. Nothing here is admitted.
-/

open Matrix Polynomial MeasureTheory Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation
open HorizontalMPEvolution WrapTelescope MPInverse MPForcedRecurrence CompressedLiftGram

variable {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}

/-! ## Objects -/

/-- The raw seed polynomial: the raw multipliers applied to the signed MP orthogonal modes
`(-1)^l P_l`. -/
noncomputable def seedRawInversePolynomial (z : ℝ) (T : ℕ) : ℝ[X] :=
  ∑ l ∈ Finset.range (T + 1), (rawPathCutMultiplier z T l * (-1 : ℝ) ^ l) • mpOrthogonal z l

/-- The raw seed minus the off-diagonal lift of its polynomial mode `p_T(G) η`, where `G` is the
compressed Gram. This is a polynomial random matrix. -/
noncomputable def seedCollisionResponse {d s : ℕ} (v : Fin s → Fin d → ℝ) (z : ℝ) (T : ℕ) :
    Mat d :=
  rawSeedLeading v z T -
    offdiagLift v (aeval (offdiagGram v) (seedRawInversePolynomial z T) *ᵥ eta v)

/-- The literal off-diagonal Gram window, at the `1001/1000` ratio of `SeedWindowGood`. For
`1/4 ≤ z ≤ 3/4` it makes both Gram matrices invertible. -/
def OffdiagWindowGood {d s : ℕ} (z : ℝ) (v : Fin s → Fin d → ℝ) : Prop :=
  QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ))

/-! ## Supporting identities and bounds -/

/-- The N-free radius lies below the original seed radius on the whole budget window. -/
theorem rpow_neg_one_div_180_le_seedRadius {d N : ℕ} (hd : 2 ≤ d)
    (hbudget : (rawVertexBudget N 0 : ℝ) ≤ Real.log (d : ℝ)) :
    (d : ℝ) ^ (-1 / 180 : ℝ) ≤ seedRadius ε d N seedMiddleRatio := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : 0 < (d : ℝ) := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN : 3 * (N : ℝ) ≤ Real.log (d : ℝ) := by
    simp only [rawVertexBudget, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_zero] at hbudget
    linarith
  have hlogr : -(1 / 63 : ℝ) ≤ Real.log (63 / 64 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 64 / 63)
    rw [show (63 / 64 : ℝ) = (64 / 63 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hexp : Real.log (d : ℝ) * (-1 / 180) ≤ Real.log (63 / 64 : ℝ) * (N : ℝ) := by
    have h1 : -(1 / 63 : ℝ) * N ≤ Real.log (63 / 64 : ℝ) * N :=
      mul_le_mul_of_nonneg_right hlogr hN0
    linarith
  have hpow : (d : ℝ) ^ (-1 / 180 : ℝ) ≤ (63 / 64 : ℝ) ^ N := by
    rw [Real.rpow_def_of_pos hdpos, ← Real.rpow_natCast (63 / 64 : ℝ) N,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 63 / 64)]
    exact Real.exp_le_exp.mpr hexp
  have htail : (63 / 64 : ℝ) ^ N ≤ tailEnvelope seedMiddleRatio N := by
    unfold tailEnvelope seedMiddleRatio
    exact le_mul_of_one_le_left (pow_nonneg (by norm_num) N) (by linarith)
  have hnoise : 0 ≤ rawGraphNoise d (sharpenedTraceOrder ε d) N 0 1 :=
    rawGraphNoise_nonneg (by norm_num)
  unfold seedRadius
  linarith

/-- The two off-diagonal operations agree. -/
theorem offDiagPart_eq_offdiagProjection {d : ℕ} (X : Mat d) :
    offDiagPart X = offdiagProjection d X := by
  ext i j
  by_cases h : i = j <;> simp [offDiagPart, diagPart, SeedAlgebra.seedOffDiag, h]

/-- The off-diagonal part of `calR` is the compressed inverse lift of `eta` minus the
compressed inverse projection of the diagonal of `calR`. -/
theorem offDiagPart_calR_eq {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det) :
    offDiagPart (calR v) =
      offdiagLift v ((offdiagGram v)⁻¹ *ᵥ eta v) -
        offdiagInverseProjection v (diagonalPart (calR v)) := by
  have hcal : calR v = liftMap v ((gramMatrix v)⁻¹ *ᵥ eta v) := rfl
  have hoff : offDiagPart (calR v) = offdiagLift v ((gramMatrix v)⁻¹ *ᵥ eta v) := by
    rw [offDiagPart_eq_offdiagProjection, hcal]
    rfl
  have hsplit : offDiagPart (calR v) = calR v - diagonalPart (calR v) := by
    rw [offDiagPart_eq_offdiagProjection, diagonalPart]
    abel
  have hGw : offdiagGram v *ᵥ ((gramMatrix v)⁻¹ *ᵥ eta v) =
      eta v - constraintMap v (diagonalPart (calR v)) := by
    rw [← constraintMap_offdiagLift, ← hoff, hsplit, map_sub, hcal, constraintMap_liftMap,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  have hw : (gramMatrix v)⁻¹ *ᵥ eta v =
      (offdiagGram v)⁻¹ *ᵥ (eta v - constraintMap v (diagonalPart (calR v))) := by
    rw [← hGw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec]
  rw [hoff, hw, Matrix.mulVec_sub, map_sub]
  rfl

/-- The exact four-part decomposition of the seed graph-defect matrix. -/
theorem seed_graph_defect_decomposition {d s : ℕ} (v : Fin s → Fin d → ℝ) (z : ℝ) (T : ℕ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det) :
    rawSeedLeading v z T - offDiagPart (seedInverseApproximant v z T) =
      offdiagLift v
          ((aeval (offdiagGram v) (seedRawInversePolynomial z T) - (offdiagGram v)⁻¹) *ᵥ eta v) +
        offdiagInverseProjection v (diagonalPart (calR v)) + seedCollisionResponse v z T -
        offDiagPart (seedInverseApproximant v z T - calR v) := by
  have hsub : offDiagPart (seedInverseApproximant v z T - calR v) =
      offDiagPart (seedInverseApproximant v z T) - offDiagPart (calR v) := by
    simp only [offDiagPart_eq_offdiagProjection, map_sub]
  rw [hsub, offDiagPart_calR_eq v hG hM, Matrix.sub_mulVec, map_sub, seedCollisionResponse]
  abel

/-- On the seed and off-diagonal windows, the raw seed polynomial inverts the compressed Gram
up to `d^(-2)` after the eta lift, at every long cap. -/
theorem eventually_seed_polynomial_error_le (h : AdmissibleFamily ε a m γ) (κ : ℝ)
    (hκ : 1280 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ (N : ℕ) (v : Fin (m d) → Fin d → ℝ),
      SeedWindowGood (γ d) v → OffdiagWindowGood (γ d) v →
      QFBound (offdiagLift v ((aeval (offdiagGram v)
          (seedRawInversePolynomial (γ d) (mpLongInverseCap κ d N)) - (offdiagGram v)⁻¹) *ᵥ eta v))
        (C * (d : ℝ) ^ (-2 : ℝ)) := by
  refine ⟨80, by norm_num, ?_⟩
  have hlog : ∀ᶠ d : ℕ in atTop, (1 : ℝ) ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_mp_inverse_tail_le_dimension_tenth 640 le_rfl,
    h.calibrated, h.aspect_range, hlog, eventually_ge_atTop (1 : ℕ)]
    with d htail hcal hwindow hlogd hd N v hg hG
  have hG' : QFBound (offdiagGram v - (1 + γ d) • (1 : Mat (m d)))
      (2 * Real.sqrt (γ d) * (1001 / 1000 : ℝ)) := hG
  have hdpos : 0 < d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdR0 : (0 : ℝ) < d := by exact_mod_cast hdpos
  -- the sample count is at most `d^2`
  have hm2 : (m d : ℝ) ≤ (d : ℝ) ^ 2 := by
    have hu := hwindow.2
    rw [hcal, aspect] at hu
    have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ 2)).mp hu
    linarith [sq_nonneg (d : ℝ)]
  have hm4 : (m d : ℝ) ≤ (d : ℝ) ^ 4 :=
    hm2.trans (pow_le_pow_right₀ hdR (by norm_num : (2 : ℕ) ≤ 4))
  -- the long cap is `L + 2` with `640 * log d ≤ L`
  have hlog0 : 0 ≤ Real.log (d : ℝ) := by linarith
  have hTge : κ * Real.log (d : ℝ) ≤ (mpLongInverseCap κ d N : ℝ) := by
    have h1 : κ * Real.log (d : ℝ) ≤ (Nat.ceil (κ * Real.log (d : ℝ)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (κ * Real.log (d : ℝ)) ≤ mpLongInverseCap κ d N := le_max_right _ _
    exact h1.trans (by exact_mod_cast h2)
  have hT1280 : 1280 * Real.log (d : ℝ) ≤ (mpLongInverseCap κ d N : ℝ) :=
    (mul_le_mul_of_nonneg_right hκ hlog0).trans hTge
  have hT2 : 2 ≤ mpLongInverseCap κ d N := by
    have hr : (2 : ℝ) ≤ (mpLongInverseCap κ d N : ℝ) := by linarith
    exact_mod_cast hr
  obtain ⟨L, hL⟩ : ∃ L : ℕ, mpLongInverseCap κ d N = L + 2 := ⟨mpLongInverseCap κ d N - 2, by omega⟩
  have hLlog : 640 * Real.log (d : ℝ) ≤ (L : ℝ) := by
    have hc : (mpLongInverseCap κ d N : ℝ) = (L : ℝ) + 2 := by exact_mod_cast hL
    linarith
  rw [hL]
  -- split the raw seed polynomial into the MP inverse polynomial and two tail modes
  have hz1 : γ d ≠ 1 := (by linarith [hwindow.2] : γ d < 1).ne
  have hpoly : seedRawInversePolynomial (γ d) (L + 2) =
      mpInversePolynomial (γ d) L +
        (firstTailMultiplier (γ d) * (-1 : ℝ) ^ (L + 1)) • mpOrthogonal (γ d) (L + 1) +
        (secondTailMultiplier (γ d) * (-1 : ℝ) ^ (L + 2)) • mpOrthogonal (γ d) (L + 2) := by
    have hcut := rawPathCut_sum (γ d) hz1 L (fun l => (-1 : ℝ) ^ l • mpOrthogonal (γ d) l)
    have hinv : mpInversePolynomial (γ d) L =
        ∑ l ∈ Finset.range (L + 1), (-1 : ℝ) ^ l • mpOrthogonal (γ d) l :=
      Finset.sum_congr rfl fun l _ => (signedOrthogonalMode_eq_polynomial_sign (γ d) l).symm
    calc seedRawInversePolynomial (γ d) (L + 2)
        = ∑ l ∈ Finset.range (L + 3),
            rawPathCutMultiplier (γ d) (L + 2) l • ((-1 : ℝ) ^ l • mpOrthogonal (γ d) l) := by
          unfold seedRawInversePolynomial
          apply Finset.sum_congr rfl
          intro l _
          exact mul_smul _ _ _
      _ = (∑ l ∈ Finset.range (L + 1), (-1 : ℝ) ^ l • mpOrthogonal (γ d) l) +
            ((1 - 2 * γ d) / (1 - γ d) ^ 2) • ((-1 : ℝ) ^ (L + 1) • mpOrthogonal (γ d) (L + 1)) +
            (1 / (1 - γ d) ^ 2) • ((-1 : ℝ) ^ (L + 2) • mpOrthogonal (γ d) (L + 2)) := hcut
      _ = mpInversePolynomial (γ d) L +
            (firstTailMultiplier (γ d) * (-1 : ℝ) ^ (L + 1)) • mpOrthogonal (γ d) (L + 1) +
            (secondTailMultiplier (γ d) * (-1 : ℝ) ^ (L + 2)) • mpOrthogonal (γ d) (L + 2) := by
          rw [hinv]
          simp only [firstTailMultiplier, secondTailMultiplier, smul_smul]
  have haeval : aeval (offdiagGram v) (seedRawInversePolynomial (γ d) (L + 2)) -
        (offdiagGram v)⁻¹ =
      (aeval (offdiagGram v) (mpInversePolynomial (γ d) L) - (offdiagGram v)⁻¹) +
        (firstTailMultiplier (γ d) * (-1 : ℝ) ^ (L + 1)) •
          aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 1)) +
        (secondTailMultiplier (γ d) * (-1 : ℝ) ^ (L + 2)) •
          aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 2)) := by
    rw [hpoly, map_add, map_add, map_smul, map_smul]
    abel
  -- operator-norm bounds on the three pieces
  set η : ℝ := (d : ℝ) ^ (-10 : ℝ) with hη_def
  have hη0 : 0 ≤ η := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have e0 : ‖aeval (offdiagGram v) (mpInversePolynomial (γ d) L) - (offdiagGram v)⁻¹‖ ≤ η :=
    (mpInversePolynomial_matrix_error hwindow.1 hwindow.2 hG' L).2.trans (htail L hLlog)
  have eo (n : ℕ) (hn : 640 * Real.log (d : ℝ) ≤ n) :
      200 * ‖aeval (offdiagGram v) (mpOrthogonal (γ d) n)‖ ≤ η := by
    have ho := MPInsertion.norm_aeval_mpOrthogonal_le_of_mp_window hwindow.1 hwindow.2 hG' n
    have hc : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
    calc 200 * ‖aeval (offdiagGram v) (mpOrthogonal (γ d) n)‖
        ≤ 200 * (((n + 2 : ℕ) : ℝ) * (15 / 16 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (ho.trans (mul_le_mul_of_nonneg_right hc (by positivity)))
            (by norm_num)
      _ = 200 * ((n + 2 : ℕ) : ℝ) * (15 / 16 : ℝ) ^ n := by ring
      _ ≤ η := htail n hn
  have e1 := eo (L + 1) (by push_cast; linarith)
  have e2 := eo (L + 2) (by push_cast; linarith)
  have hmult := tail_multiplier_abs_le (γ d) (by linarith [hwindow.1]) hwindow.2
  have hE : ‖aeval (offdiagGram v) (seedRawInversePolynomial (γ d) (L + 2)) -
      (offdiagGram v)⁻¹‖ ≤ 2 * η := by
    rw [haeval]
    have hn1 : ‖(firstTailMultiplier (γ d) * (-1 : ℝ) ^ (L + 1)) •
          aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 1))‖ =
        |firstTailMultiplier (γ d)| * ‖aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 1))‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    have hn2 : ‖(secondTailMultiplier (γ d) * (-1 : ℝ) ^ (L + 2)) •
          aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 2))‖ =
        |secondTailMultiplier (γ d)| * ‖aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 2))‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    have hk1 : |firstTailMultiplier (γ d)| *
          ‖aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 1))‖ ≤
        32 * ‖aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 1))‖ :=
      mul_le_mul_of_nonneg_right hmult.1 (norm_nonneg _)
    have hk2 : |secondTailMultiplier (γ d)| *
          ‖aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 2))‖ ≤
        32 * ‖aeval (offdiagGram v) (mpOrthogonal (γ d) (L + 2))‖ :=
      mul_le_mul_of_nonneg_right hmult.2 (norm_nonneg _)
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [hn1, hn2]
    linarith
  -- entrywise bound, eta lift, and removal of the diagonal
  set E := aeval (offdiagGram v) (seedRawInversePolynomial (γ d) (L + 2)) -
    (offdiagGram v)⁻¹ with hE_def
  have ht : 0 ≤ 2 * η := mul_nonneg (by norm_num) hη0
  have hb := liftMap_eta_error_qfBound v E ht
    (fun i j => (VerticalInverse.abs_entry_le_l2_opNorm E i j).trans hE)
  have hoff := qfBound_seedOffDiag hb
  rw [offdiagLift_apply]
  apply hoff.mono
  have hS := hg.2
  have hS0 := VerticalInverse.sampleSquaredNormSum_nonneg v
  have hsum : VerticalInverse.sampleSquaredNormSum v + (m d : ℝ) ≤ 5 * (d : ℝ) ^ 4 := by
    linarith
  have hηd : η * (d : ℝ) ^ 8 = (d : ℝ) ^ (-2 : ℝ) := by
    rw [hη_def, ← Real.rpow_natCast (d : ℝ) 8, ← Real.rpow_add hdR0]
    norm_num
  calc 2 * (2 * η * (VerticalInverse.sampleSquaredNormSum v + (m d : ℝ)) *
        VerticalInverse.sampleSquaredNormSum v)
      ≤ 2 * (2 * η * (5 * (d : ℝ) ^ 4) * (4 * (d : ℝ) ^ 4)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsum ht) hS hS0
          (mul_nonneg ht (by positivity))
    _ = 80 * (η * (d : ℝ) ^ 8) := by ring
    _ = 80 * (d : ℝ) ^ (-2 : ℝ) := by rw [hηd]

/-- The off-diagonal window costs one thirty-second of the small failure. -/
theorem eventually_offdiagWindow_failure_le (h : AdmissibleFamily ε a m γ) :
    ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | ¬OffdiagWindowGood (γ d) v} ≤
        (1 / 32 : ENNReal) * smallFailure d := by
  filter_upwards [eventually_offdiagGram_tight_window_failure_le,
    h.calibrated, h.aspect_range, eventually_ge_atTop (1 : ℕ)] with d htight hcal hwindow hd
  have hcal' : 2 * ((m d : ℝ) / (d : ℝ) ^ 2) = γ d := by
    rw [hcal, aspect]
    ring
  have hsub : {v : Fin (m d) → Fin d → ℝ | ¬OffdiagWindowGood (γ d) v} ⊆
      {v | ¬QFBound (offdiagGram v - (1 + γ d) • (1 : Mat (m d)))
        (2 * Real.sqrt (γ d) * (2001 / 2000 : ℝ))} := by
    intro v hv hq
    apply hv
    unfold OffdiagWindowGood
    apply hq.mono
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have hfailure : ENNReal.ofReal (1 / (32 * (d : ℝ) ^ 2)) =
      (1 / 32 : ENNReal) * smallFailure d := by
    have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have h132 : (1 / 32 : ENNReal) = ENNReal.ofReal (1 / 32 : ℝ) := by
      symm
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    unfold smallFailure
    rw [h132, show (-2 : ℝ) = -(2 : ℝ) by norm_num,
      Real.rpow_neg (Nat.cast_nonneg d), Real.rpow_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 32)]
    congr 1
    field_simp [hdR.ne']
  calc gaussianSample d (m d) {v | ¬OffdiagWindowGood (γ d) v}
      ≤ gaussianSample d (m d) {v | ¬QFBound (offdiagGram v - (1 + γ d) • (1 : Mat (m d)))
          (2 * Real.sqrt (γ d) * (2001 / 2000 : ℝ))} := measure_mono hsub
    _ ≤ ENNReal.ofReal (1 / (32 * (d : ℝ) ^ 2)) := htight (m d) (γ d) hcal' hwindow.1 hwindow.2
    _ = (1 / 32 : ENNReal) * smallFailure d := hfailure

/-- At cap `T + 1` the collision response is minus the leaf boundary collision through the raw
seed polynomial, plus the raw sum of the responses to the leaf's literal collision forcing. -/
theorem seedCollisionResponse_succ_eq {d s : ℕ} (hd : d ≠ 0) (v : Fin s → Fin d → ℝ) (z : ℝ)
    (hcal : (s : ℝ) / (d : ℝ) ^ 2 = z / 2) (T : ℕ) (hm : 1 + T ≤ s) :
    seedCollisionResponse v z (T + 1) =
      -aeval (offdiagLiftConstraint v) (seedRawInversePolynomial z (T + 1))
          (SeedAlgebra.leafBoundaryCollision v) +
        ∑ l ∈ Finset.range (T + 2), (rawPathCutMultiplier z (T + 1) l * (-1 : ℝ) ^ l) •
          response z (offdiagLiftConstraint v) (seedMPForcing v z) l := by
  -- the raw seed is the raw sum of the propagated leaf plus the forced responses
  have h1 : rawSeedLeading v z (T + 1) =
      ∑ l ∈ Finset.range (T + 1 + 1), (rawPathCutMultiplier z (T + 1) l * (-1 : ℝ) ^ l) •
        (propagator z (offdiagLiftConstraint v) l (FramedShape.leaf.toShape.matrix v) +
          response z (offdiagLiftConstraint v) (seedMPForcing v z) l) := by
    rw [rawSeedLeading_succ_eq_rawPrimitiveConvolution v z hcal T hm,
      VerticalLongFiniteCoefficients.rawPrimitiveConvolution,
      ← raw_primitive_graph_convolution z (offdiagLiftConstraint v) _ (T + 1)]
    apply Finset.sum_congr rfl
    intro l _
    rw [propagator_add_response_eq_graph_primitive]
  -- the propagated leaf is the raw seed polynomial applied to the leaf
  have h2 : (∑ l ∈ Finset.range (T + 1 + 1),
        (rawPathCutMultiplier z (T + 1) l * (-1 : ℝ) ^ l) •
          propagator z (offdiagLiftConstraint v) l (FramedShape.leaf.toShape.matrix v)) =
      aeval (offdiagLiftConstraint v) (seedRawInversePolynomial z (T + 1))
        (FramedShape.leaf.toShape.matrix v) := by
    simp only [seedRawInversePolynomial, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, propagator_eq_aeval]
  -- the leaf is the off-diagonal lift of `eta` minus the leaf boundary collision
  have h3 : FramedShape.leaf.toShape.matrix v =
      offdiagLift v (eta v) - SeedAlgebra.leafBoundaryCollision v := by
    rw [offdiagLift_apply]
    exact SeedAlgebra.leaf_matrix_eq_offdiag_lift_eta_sub hd v
  have h4 : aeval (offdiagLiftConstraint v) (seedRawInversePolynomial z (T + 1))
        (FramedShape.leaf.toShape.matrix v) =
      offdiagLift v (aeval (offdiagGram v) (seedRawInversePolynomial z (T + 1)) *ᵥ eta v) -
        aeval (offdiagLiftConstraint v) (seedRawInversePolynomial z (T + 1))
          (SeedAlgebra.leafBoundaryCollision v) := by
    rw [h3, map_sub, offdiagLift_matrix_polynomial_intertwine]
  rw [show T + 2 = T + 1 + 1 from rfl, seedCollisionResponse, h1]
  simp only [smul_add, Finset.sum_add_distrib]
  rw [h2, h4]
  abel

/-! ## The reduction -/

/-- Removing the diagonal costs at most a factor two in quadratic-form radius. -/
theorem qfBound_offDiagPart_two_mul {d : ℕ} {X : Mat d} {r : ℝ} (hX : QFBound X r) :
    QFBound (offDiagPart X) (2 * r) := by
  rw [offDiagPart_eq_offdiagProjection]
  exact qfBound_seedOffDiag hX

/-- The window fraction and any remainder fractions summing to at most `7/32` fit the quarter
budget. -/
theorem enn_window_add_remainders_le_quarter {fB fC : ENNReal} (hf : fB + fC ≤ 7 / 32) :
    (1 / 32 : ENNReal) + (fB + fC) ≤ 1 / 4 := by
  refine (add_le_add le_rfl hf).trans_eq ?_
  rw [← ENNReal.add_div, ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- A sufficient component route to the seed graph-defect estimate. The
off-diagonal window costs `1/32` of the small failure. The diagonal correction
and collision response may split any `7/32`, so the three fit the quarter budget.
The collision radius is the original seed radius, and the diagonal correction
uses an N-independent radius that is proved to lie below it. Separate component
estimates may be stronger than the combined defect bound; neither is assumed by
the canonical `RemainingProofInputs` interface. -/
theorem seed_graph_defect_of_remainders (h : AdmissibleFamily ε a m γ) (κ : ℝ)
    (hκ : 1280 ≤ κ) (fB fC : ENNReal) (hf : fB + fC ≤ 7 / 32)
    (hdiag : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (offdiagInverseProjection v (diagonalPart (calR v)))
          (C * (d : ℝ) ^ (-1 / 180 : ℝ))} ≤ fB * smallFailure d)
    (hcoll : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ N : ℕ,
      (rawVertexBudget N 0 : ℝ) ≤ Real.log (d : ℝ) →
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (seedCollisionResponse v (γ d) (mpLongInverseCap κ d N))
          (C * seedRadius ε d N seedMiddleRatio)} ≤ fC * smallFailure d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ N : ℕ,
      (rawVertexBudget N 0 : ℝ) ≤ Real.log (d : ℝ) →
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ ¬QFBound
        (rawSeedLeading v (γ d) (mpLongInverseCap κ d N) -
          offDiagPart (seedInverseApproximant v (γ d) (mpLongInverseCap κ d N)))
        (C * seedRadius ε d N seedMiddleRatio)} ≤
          (1 / 4 : ENNReal) * smallFailure d := by
  obtain ⟨Ci, hCi, hi⟩ := seed_inverse_approximant_error_on_good h κ hκ
  obtain ⟨Cb, hCb, hb⟩ := hdiag
  obtain ⟨Cc, hCc, hc⟩ := hcoll
  obtain ⟨Cp, hCp, hp⟩ := eventually_seed_polynomial_error_le h κ hκ
  let C : ℝ := Cp + Cb + Cc + 2 * Ci
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hi, hb, hc, hp, eventually_offdiagWindow_failure_le h, h.aspect_range,
    eventually_ge_atTop (2 : ℕ)] with d hid hbd hcd hpd hwin hasp hd N hbudget
  let L : ℕ := mpLongInverseCap κ d N
  let R : ℝ := seedRadius ε d N seedMiddleRatio
  let ρ : ℝ := (d : ℝ) ^ (-1 / 180 : ℝ)
  have hρR : ρ ≤ R := rpow_neg_one_div_180_le_seedRadius (ε := ε) hd hbudget
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd2 : (d : ℝ) ^ (-2 : ℝ) ≤ ρ :=
    Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  let W : Set (Fin (m d) → Fin d → ℝ) := {v | ¬OffdiagWindowGood (γ d) v}
  let B : Set (Fin (m d) → Fin d → ℝ) := {v | SeedWindowGood (γ d) v ∧
    OffdiagWindowGood (γ d) v ∧
    ¬QFBound (offdiagInverseProjection v (diagonalPart (calR v))) (Cb * ρ)}
  let K : Set (Fin (m d) → Fin d → ℝ) := {v | SeedWindowGood (γ d) v ∧
    OffdiagWindowGood (γ d) v ∧
    ¬QFBound (seedCollisionResponse v (γ d) L) (Cc * R)}
  have hsub : {v : Fin (m d) → Fin d → ℝ | SeedWindowGood (γ d) v ∧ ¬QFBound
      (rawSeedLeading v (γ d) L - offDiagPart (seedInverseApproximant v (γ d) L))
      (C * R)} ⊆ W ∪ (B ∪ K) := by
    intro v hv
    obtain ⟨hgv, hbad⟩ := hv
    by_cases hov : OffdiagWindowGood (γ d) v
    · by_cases hbv : QFBound (offdiagInverseProjection v (diagonalPart (calR v))) (Cb * ρ)
      · by_cases hcv : QFBound (seedCollisionResponse v (γ d) L) (Cc * R)
        · exfalso
          apply hbad
          have hG : IsUnit (offdiagGram v).det := isUnit_det_of_mp_window hasp.1 hasp.2 hov
          have hM : IsUnit (gramMatrix v).det :=
            (GramRankOne.gramMatrix_inverse_of_offdiag_window v hasp.1 hasp.2 hov).1
          have hpv := hpd N v hgv hov
          have hoff := qfBound_offDiagPart_two_mul (hid N v hgv)
          rw [seed_graph_defect_decomposition v (γ d) L hG hM]
          apply (((hpv.add hbv).add hcv).sub hoff).mono
          have h1 : Cp * (d : ℝ) ^ (-2 : ℝ) ≤ Cp * ρ := mul_le_mul_of_nonneg_left hd2 hCp.le
          have h2 : 2 * (Ci * (d : ℝ) ^ (-2 : ℝ)) ≤ 2 * (Ci * ρ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd2 hCi.le) (by norm_num)
          have h3 : (Cp + Cb + 2 * Ci) * ρ ≤ (Cp + Cb + 2 * Ci) * R :=
            mul_le_mul_of_nonneg_left hρR (by positivity)
          calc
            Cp * (d : ℝ) ^ (-2 : ℝ) + Cb * ρ + Cc * R + 2 * (Ci * (d : ℝ) ^ (-2 : ℝ)) ≤
                Cp * ρ + Cb * ρ + Cc * R + 2 * (Ci * ρ) :=
              add_le_add (add_le_add (add_le_add h1 le_rfl) le_rfl) h2
            _ = (Cp + Cb + 2 * Ci) * ρ + Cc * R := by ring
            _ ≤ (Cp + Cb + 2 * Ci) * R + Cc * R := add_le_add h3 le_rfl
            _ = C * R := by dsimp only [C]; ring
        · exact Or.inr (Or.inr ⟨hgv, hov, hcv⟩)
      · exact Or.inr (Or.inl ⟨hgv, hov, hbv⟩)
    · exact Or.inl hov
  calc
    _ ≤ gaussianSample d (m d) W + (gaussianSample d (m d) B + gaussianSample d (m d) K) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl (measure_union_le _ _)))
    _ ≤ (1 / 32 : ENNReal) * smallFailure d + (fB * smallFailure d + fC * smallFailure d) :=
      add_le_add hwin (add_le_add hbd (hcd N hbudget))
    _ = ((1 / 32 : ENNReal) + (fB + fC)) * smallFailure d := by
      rw [add_mul, add_mul]
    _ ≤ (1 / 4 : ENNReal) * smallFailure d :=
      mul_le_mul_of_nonneg_right (enn_window_add_remainders_le_quarter hf) zero_le

end EllipsoidFitting.Graph.RemainingScaffold
