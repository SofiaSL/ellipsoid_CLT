import proof.beta.insertion_transport
import proof.initial.pair_lambda

/-!
# Weighted insertion

This module collects the following parts, each in its own section:

- `receiver_double_algebra`: The exact double-receiver identity
- `weighted_insertion`: The weighted insertion event for rooted families with first-order base mass. The condition on the base rows controls the depth-zero summand.
-/

/-! ## `receiver_double_algebra` -/

section

/-!
# The exact double-receiver identity

For any matrix sequence, the MP-residual weighted-series identity expresses
`𝓡 𝓡 Y₀` through `Π W_K`, single/double receivers on residuals, and two tails.
Applying the pilot insertion uses `𝓘 Π = 𝓘`; this is the algebraic N3 identity.
No rooted-family, norm, or probability estimate is assumed here.
-/

open Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel WrapTelescope

variable {d m : ℕ}

/-- The terminal term in the weighted MP series. -/
noncomputable def weightedSeriesTail (γ : ℝ) (Y : ℕ → Mat d) (K : ℕ) : Mat d :=
  (-1 : ℝ) ^ K • (((K : ℝ) + 1) • Y (K + 1) + (((K : ℝ) + 2) * γ) • Y K)

/-- MP-start form of the alternating-series telescope, including `F₀`. -/
theorem offdiagLiftConstraint_alternatingSeries_mpResidual (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (Y : ℕ → Mat d) (K : ℕ) :
    offdiagLiftConstraint v (alternatingSeries Y K) =
      Y 0 + ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k • mpResidual v γ Y k +
        seriesTail γ Y K := by
  induction K with
  | zero =>
    simp only [alternatingSeries, mpResidual, seriesTail, zero_add, Finset.sum_range_one,
      pow_zero, one_smul]
    module
  | succ K ih =>
    have hZ : alternatingSeries Y (K + 1) =
        alternatingSeries Y K + (-1 : ℝ) ^ (K + 1) • Y (K + 1) :=
      Finset.sum_range_succ _ _
    rw [hZ, map_add, ih, Finset.sum_range_succ
      (fun k => (-1 : ℝ) ^ k • mpResidual v γ Y k) (K + 1)]
    simp only [mpResidual, mpForcing, map_smul, seriesTail]
    rw [show K + 1 + 1 = K + 2 from rfl]
    module

/-- MP-start form of the weighted-series telescope. -/
theorem offdiagLiftConstraint_weightedSeries_mpResidual (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (Y : ℕ → Mat d) (K : ℕ) :
    offdiagLiftConstraint v (weightedSeries Y K) =
      (1 - γ) • alternatingSeries Y K +
        ∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 1) * (-1 : ℝ) ^ k) • mpResidual v γ Y k +
          weightedSeriesTail γ Y K := by
  induction K with
  | zero =>
    simp only [weightedSeries, alternatingSeries, mpResidual, weightedSeriesTail, zero_add,
      Finset.sum_range_one, pow_zero, Nat.cast_zero, mul_one, one_smul]
    module
  | succ K ih =>
    have hW : weightedSeries Y (K + 1) =
        weightedSeries Y K + ((((K + 1 : ℕ) : ℝ) + 1) * (-1 : ℝ) ^ (K + 1)) • Y (K + 1) :=
      Finset.sum_range_succ _ _
    have hZ : alternatingSeries Y (K + 1) =
        alternatingSeries Y K + (-1 : ℝ) ^ (K + 1) • Y (K + 1) :=
      Finset.sum_range_succ _ _
    rw [hW, map_add, ih, hZ, Finset.sum_range_succ
      (fun k => (((k : ℝ) + 1) * (-1 : ℝ) ^ k) • mpResidual v γ Y k) (K + 1), map_smul]
    simp only [mpResidual, mpForcing, weightedSeriesTail]
    rw [show K + 1 + 1 = K + 2 from rfl]
    push_cast
    module

/-- N3: the double receiver has the weighted static `Π W_K/(1-γ)`.
The identity is valid for every sequence; no family classification is needed. -/
theorem offdiagReceiver_offdiagReceiver_eq_mpResidual (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) {γ : ℝ} (hγ : γ ≠ 1)
    (Y : ℕ → Mat d) (K : ℕ) :
    offdiagReceiver v (offdiagReceiver v (Y 0)) =
      (1 - γ)⁻¹ • (offdiagInverseProjection v (weightedSeries Y K) -
        ∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 1) * (-1 : ℝ) ^ k) •
          offdiagReceiver v (mpResidual v γ Y k) -
        offdiagReceiver v (weightedSeriesTail γ Y K)) -
      ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k •
        offdiagReceiver v (offdiagReceiver v (mpResidual v γ Y k)) -
      offdiagReceiver v (offdiagReceiver v (seriesTail γ Y K)) := by
  have h1γ : (1 - γ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
  have hPZ := congrArg R (offdiagLiftConstraint_alternatingSeries_mpResidual v γ Y K)
  simp only [map_add, map_sum, map_smul] at hPZ
  simp only [hR] at hPZ
  rw [← offdiagInverseProjection_eq_offdiagReceiver v hG] at hPZ
  have hRR := congrArg R hPZ
  simp only [map_add, map_sum, map_smul] at hRR
  simp only [hR] at hRR
  rw [offdiagReceiver_offdiagInverseProjection v hG] at hRR
  have hPW := congrArg R (offdiagLiftConstraint_weightedSeries_mpResidual v γ Y K)
  simp only [map_add, map_sum, map_smul] at hPW
  simp only [hR] at hPW
  rw [← offdiagInverseProjection_eq_offdiagReceiver v hG] at hPW
  have hRZ : offdiagReceiver v (alternatingSeries Y K) =
      (1 - γ)⁻¹ • (offdiagInverseProjection v (weightedSeries Y K) -
        ∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 1) * (-1 : ℝ) ^ k) •
          offdiagReceiver v (mpResidual v γ Y k) -
        offdiagReceiver v (weightedSeriesTail γ Y K)) := by
    calc
      _ = (1 - γ)⁻¹ • ((1 - γ) • offdiagReceiver v (alternatingSeries Y K)) := by
        rw [smul_smul, inv_mul_cancel₀ h1γ, one_smul]
      _ = _ := by
        congr 1
        linear_combination (norm := module) (-1 : ℝ) • hPW
  calc
    _ = offdiagReceiver v (alternatingSeries Y K) -
        ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k •
          offdiagReceiver v (offdiagReceiver v (mpResidual v γ Y k)) -
        offdiagReceiver v (offdiagReceiver v (seriesTail γ Y K)) := by
      linear_combination (norm := module) (-1 : ℝ) • hRR
    _ = _ := by rw [hRZ]

/-- N3 after insertion: `𝓘 Π = 𝓘` removes the inverse projection from the
weighted static. This is the exact algebra needed before its event estimate. -/
theorem traceFreeInsertion_offdiagReceiver_offdiagReceiver_eq_mpResidual
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det) {γ : ℝ} (hγ : γ ≠ 1)
    (Y : ℕ → Mat d) (K : ℕ) :
    traceFreeInsertion v (offdiagReceiver v (offdiagReceiver v (Y 0))) =
      (1 - γ)⁻¹ • (traceFreeInsertion v (weightedSeries Y K) -
        ∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 1) * (-1 : ℝ) ^ k) •
          traceFreeInsertion v (offdiagReceiver v (mpResidual v γ Y k)) -
        traceFreeInsertion v (offdiagReceiver v (weightedSeriesTail γ Y K))) -
      ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k •
        traceFreeInsertion v (offdiagReceiver v (offdiagReceiver v (mpResidual v γ Y k))) -
      traceFreeInsertion v (offdiagReceiver v (offdiagReceiver v (seriesTail γ Y K))) := by
  have h := congrArg (traceFreeInsertionLinearMap v)
    (offdiagReceiver_offdiagReceiver_eq_mpResidual v hG hγ Y K)
  simpa only [map_sub, map_sum, map_smul, traceFreeInsertionLinearMap_apply,
    traceFreeInsertion_offdiagInverseProjection v hG] using h

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `weighted_insertion` -/

section

/-! The weighted insertion event for rooted families with first-order base
mass. The condition on the base rows controls the depth-zero summand. -/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
  OriginalEstimatesProof CompressedLiftGram JacobiKernel

variable {d m : ℕ}

/-- Bound the weighted insertion for any of the first-order rooted families. -/
theorem eventually_rooted_weightedInsertion_failure_le
    (Δ I r : ℕ) (A B M F κ : ℝ) (hM : 0 ≤ M) (_hF : 0 ≤ F) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ)^2 = γ / 2 →
      1 / 4 ≤ γ → γ ≤ 3 / 4 → ∀ K : ℕ, (K : ℝ) ≤ κ * Real.log d →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (U : ∀ i, Traversal (τ i).toShape)
        (W : ∀ i, BranchWeights (U i)) (c f : ι → ℝ) (S : ℝ), 0 < S →
        (∀ i, GeometricWord.Admissible (τ i).toShape) →
        (∀ i (u : Fin (τ i).toShape.squares) (w : Fin (τ i).toShape.circles),
          (∀ t, t ≠ (τ i).toShape.left → t ≠ (τ i).toShape.right → t ≠ w →
            (τ i).toShape.index u t = 0) →
          Odd ((τ i).toShape.index u (τ i).toShape.left) →
          Odd ((τ i).toShape.index u (τ i).toShape.right) →
          6 ≤ ∑ t, (τ i).toShape.index u t) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) →
        (∀ i s w, (τ i).toShape.index s w ≤ I) →
        (∀ i, ((τ i).toShape.vertexCount : ℝ) ≤ A * Real.log d + B) →
        (∀ i, ((W i).factor : ℝ) ≤ F * f i) →
        (∀ i, (U i).roots.card ≤ r) → (∀ i, 0 ≤ f i) →
        (∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i) ≤
          S * (M * (d : ℝ)^(-1 / 2 : ℝ))) →
        gaussianSample d m {v | RemainingScaffold.OffdiagWindowGood γ v ∧
          ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
          ¬frobInner (traceFreeInsertion v (weightedSeries (familyWrap v τ c) K))
            (traceFreeInsertion v (weightedSeries (familyWrap v τ c) K)) ≤
            (9 * (S * (d : ℝ)^(-15 / 32 : ℝ)))^2} ≤
          ENNReal.ofReal (3 * (d : ℝ)^(-5 : ℝ)) := by
  let M' : ℝ := M * (|κ| + 1)^2
  let F' : ℝ := F * ((Nat.factorial (max (Δ + 1) 4) : ℝ)^2)
  filter_upwards [eventually_closure_frob_failure_le (max (Δ + 1) 4) (max I 1) r 2
    (A + 3 * κ) B M' F', eventually_ge_atTop (1 : ℕ)] with d hEvent hd
  intro m γ hcal hγ hγ1 K hK ι _ τ U W c f S hS hAdm hRow hDeg hIdx hSize hFactor hRoots hf hMass
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hLog : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hγ0 : 0 < γ := by linarith only [hγ]
  have hk1 : (K : ℝ) + 1 ≤ (|κ| + 1) * (Real.log d + 1) := by
    have h := mul_le_mul_of_nonneg_right (le_abs_self κ) hLog
    nlinarith [abs_nonneg κ]
  let J := Fin (K + 1) × ι
  let σ (x : J) := (FramedShape.stem x.1.val (τ x.2)).toShape
  let a (x : J) := ((x.1.val : ℝ) + 1) * (-1 : ℝ)^x.1.val * c x.2
  have hWeight (x : J) : shapeWeight d γ (σ x) ≤ shapeWeight d γ (τ x.2).toShape := by
    dsimp only [σ]
    rw [FramedShape.shapeWeight_stem d _ hγ0]
    exact mul_le_of_le_one_left (shapeWeight_nonneg d hγ0.le _)
      (Real.rpow_le_one hγ0.le (by linarith only [hγ1]) (by positivity))
  have hWeighted : ∑ x : J, |a x| * (shapeWeight d γ (σ x) * f x.2) ≤
      S * (M' * (Real.log d + 1)^2 * (d : ℝ)^(-(1 / 2 : ℝ))) := by
    calc
      _ ≤ ∑ x : J, ((K : ℝ) + 1) * (|c x.2| * (shapeWeight d γ (τ x.2).toShape * f x.2)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hx : (x.1.val : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp x.1.isLt
        simp only [a, abs_mul, abs_neg_one_pow, mul_one, abs_of_nonneg
          (show 0 ≤ (x.1.val : ℝ) + 1 by positivity)]
        rw [mul_assoc]
        exact mul_le_mul (by linarith)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hWeight x) (hf x.2))
            (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (mul_nonneg (shapeWeight_nonneg d hγ0.le _) (hf x.2)))
          (by positivity)
      _ = ((K : ℝ) + 1)^2 * ∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i) := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        push_cast
        ring
      _ ≤ ((K : ℝ) + 1)^2 * (S * (M * (d : ℝ)^(-1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hMass (sq_nonneg _)
      _ ≤ ((|κ| + 1) * (Real.log d + 1))^2 * (S * (M * (d : ℝ)^(-1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk1 2) (by positivity)
      _ = _ := by dsimp [M']; ring_nf
  have hMap (v : Fin m → Fin d → ℝ) :
      constraintMap v (weightedSeries (familyWrap v τ c) K) =
        constraintMap v (∑ x : J, a x • (σ x).matrix v) := by
    simp only [J, σ, a, weightedSeries, familyWrap, map_sum, map_smul,
      constraintMap_framedWrap, Fintype.sum_prod_type, Finset.smul_sum, smul_smul]
    rw [Finset.sum_range]
  have hD0 := hEvent m γ hcal hγ hγ1 (ι := J) (κ := PEmpty) σ
    (fun x => stemTraversal (τ x.2) (U x.2) x.1.val)
    (fun x => (W x.2).stem (hDeg x.2) x.1.val) a (fun x => f x.2)
    (fun x : PEmpty => nomatch x) (fun x : PEmpty => nomatch x)
    (fun x : PEmpty => nomatch x) (fun x : PEmpty => nomatch x) (fun x : PEmpty => nomatch x)
    S hS (fun x => FramedShape.admissible_stem _ (hAdm x.2))
    (fun x => FramedShape.boundary_distinct _)
    (by
      rintro ⟨⟨_ | k, hk⟩, i⟩ u w hs hL hR
      · exact hRow i u w hs hL hR
      · exact stem_succ_row_sum_ge_six (τ i) k u w hs hL)
    (fun x : PEmpty => nomatch x) (fun x : PEmpty => nomatch x) (fun x : PEmpty => nomatch x)
    (fun x => FramedShape.activeDegree_stem_le _ _ (hDeg x.2))
    (fun x : PEmpty => nomatch x)
    (fun x => FramedShape.index_stem_le _ _ (hIdx x.2))
    (fun x : PEmpty => nomatch x) ?_ (fun x : PEmpty => nomatch x)
    ?_ (fun x : PEmpty => nomatch x)
    (fun x => (stemTraversal_roots_card_le _ _ _).trans (hRoots x.2))
    (fun x : PEmpty => nomatch x) (fun x => hf x.2) (fun x : PEmpty => nomatch x)
    hWeighted (by simp only [Finset.univ_eq_empty, Finset.sum_empty]; dsimp [M']; positivity)
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← hMap] at hD0
    refine (measure_mono ?_).trans hD0
    rintro v ⟨hMP, hH2, hBad⟩ hGood
    apply hBad
    have h := (frobInner_traceFreeInsertion_le v hγ hγ1 hMP hH2 _).trans
      (mul_le_mul_of_nonneg_left hGood (by norm_num))
    apply h.trans
    nlinarith [sq_nonneg (S * (d : ℝ)^(-15 / 32 : ℝ))]
  · intro x
    change (((σ x).vertexCount : ℝ)) ≤ _
    dsimp only [σ]
    rw [FramedShape.stem_vertexCount]
    push_cast
    have hx : (x.1.val : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp x.1.isLt
    nlinarith only [hSize x.2, hx, hK]
  · intro x
    have hn := (W x.2).factor_stem_le (hDeg x.2) x.1.val
    have hcast : (((W x.2).stem (hDeg x.2) x.1.val).factor : ℝ) ≤
        ((W x.2).factor : ℝ) * (Nat.factorial (max (Δ + 1) 4) : ℝ)^2 := by exact_mod_cast hn
    refine hcast.trans ?_
    dsimp only [F']
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hFactor x.2) (by positivity)

end EllipsoidFitting.Graph.BetaInsertion

end
