import proof.initial.pair_boundary_events
import proof.initial.pair_lambda_coordinates
import proof.rooted.weighted_insertion
import proof.initial.pair_double_remainder_moment
import proof.initial.pair_stem_gate
import proof.rooted.branch
import proof.initial.pair_lambda
import proof.geometric.word_family_kernel
import proof.vertical.long_single_created
import proof.initial.pair_beta
import proof.initial.pair

/-!
# Pair lambda remainder events

This module collects the following parts, each in its own section:

- `pair_exclusion_events`: The literal finite root-pair exclusions in D3. A transpose-invariant source weight is applied to the signed source before the deleted-row moment; membership of the weighted source in the horizontal sp
- `pair_lambda_n3_bound`: N3 after the outer receiver. The weighted insertion static is the only first-order input; native Frobenius bounds suffice for the actual MP residuals and the two endpoint fields.
- `pair_lambda_n3_events`: N3 for the actual signed lambda family, with the native rooted residual, weighted insertion, subsequent forcings and two tails bounded from the source budget.
- `pair_lambda_remainder_events`: The actual old-output lambda remainder has an arbitrarily allocatable original-radius failure bound after the nested RIRR receiver.
-/

/-! ## `pair_exclusion_events` -/

section

/-! The literal finite root-pair exclusions in D3. A transpose-invariant
source weight is applied to the signed source before the deleted-row moment;
membership of the weighted source in the horizontal span is not assumed. -/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel ProperRecursion OriginalEstimatesProof Quantitative
  OriginalEstimatesProof.CorePhysical HorizontalSpaceSupport HorizontalSourceMoments
  VerticalLongFiniteCoefficients VerticalRepeatedRowSplit VerticalCoarseEnvelope
  VerticalRootPairWick.OriginalSourceOpening

variable {d m : ℕ}

noncomputable def initialPairExclusionWeight (d j : ℕ) (τ : FramedShape) : ℝ :=
  1 - rootPairCoefficient (FramedShape.stem j τ) d

theorem initialPairExclusionWeight_transposeIso (d j : ℕ) (ν μ : FramedShape)
    (e : BipartiteShape.Iso ν.toShape.transpose μ.toShape) :
    initialPairExclusionWeight d j ν = initialPairExclusionWeight d j μ := by
  have hc := Fintype.card_congr e.circle
  simp only [Fintype.card_fin] at hc
  change ν.interior + 2 = μ.interior + 2 at hc
  have hi : ν.interior = μ.interior := by omega
  simp only [initialPairExclusionWeight, rootPairCoefficient, FramedShape.stem_interior, hi]

theorem initialFreshStemCoordinates_weighted (H : FramedCombination)
    (w : FramedShape → ℝ) (v : Fin m → Fin d → ℝ) (j : ℕ) :
    initialFreshStemCoordinates (weightedSourceCombination w H) v j =
      ∑ τ ∈ H.support, H τ • (w τ • sourceFreshSampleWeight (FramedShape.stem j τ) v) := by
  change (Finsupp.linearCombination ℝ
    (fun τ => sourceFreshSampleWeight (FramedShape.stem j τ) v))
      (weightedSourceCombination w H) = _
  simp only [weightedSourceCombination, map_sum, Finsupp.linearCombination_single]
  apply Finset.sum_congr rfl
  intro τ _
  rw [smul_smul, mul_comm]

noncomputable def initialPairExclusionCoordinates (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (K : ℕ) : Fin m → ℝ :=
  ∑ j ∈ Finset.range K, (-1 : ℝ)^j • initialFreshStemCoordinates
    (weightedSourceCombination (initialPairExclusionWeight d j) H) v j

theorem offdiagLift_initialPairExclusionCoordinates (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (K : ℕ) :
    offdiagLift v (initialPairExclusionCoordinates H v K) =
      ∑ j ∈ Finset.range K, (-1 : ℝ)^j • initialRootPairExclusionField H v j := by
  simp only [initialPairExclusionCoordinates, initialFreshStemCoordinates_weighted,
    map_sum, map_smul, initialPairExclusionWeight, initialRootPairExclusionField]

noncomputable def initialPairExclusionReceiver (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (K : ℕ) : Mat d :=
  inverseInsertionReceiver v (offdiagReceiver v
    (∑ j ∈ Finset.range K, (-1 : ℝ)^j • initialRootPairExclusionField H v j))

theorem initialPairExclusionCoordinates_abs_le (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (K : ℕ) {R : ℝ}
    (hcoord : ∀ j < K, ∀ r, |initialFreshStemCoordinates
      (weightedSourceCombination (initialPairExclusionWeight d j) H) v j r| ≤ R)
    (r : Fin m) : |initialPairExclusionCoordinates H v K r| ≤ (K : ℝ) * R := by
  calc
    _ ≤ ∑ j ∈ Finset.range K, |(-1 : ℝ)^j * initialFreshStemCoordinates
          (weightedSourceCombination (initialPairExclusionWeight d j) H) v j r| := by
      simpa only [initialPairExclusionCoordinates, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        using Finset.abs_sum_le_sum_abs
          (fun j => (-1 : ℝ)^j * initialFreshStemCoordinates
            (weightedSourceCombination (initialPairExclusionWeight d j) H) v j r) (Finset.range K)
    _ ≤ ∑ _j ∈ Finset.range K, R := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [abs_mul, abs_neg_one_pow, one_mul] using hcoord j (Finset.mem_range.mp hj) r
    _ = _ := by simp

/-- All actual finite-exclusion fresh coefficients, uniformly over the cap. -/
theorem initialPairExclusionCoordinates_max_failure_le
    {Dv K : ℕ} (hd : 0 < d) (H : FramedCombination)
    {A γ : ℝ} (hH : HorizontalBudget H Dv A) (hA : 0 ≤ A)
    (hcal : (m : ℝ) / (d : ℝ)^2 = γ / 2) (hγ1 : γ ≤ 3 / 4)
    (hroom : Dv + 2 * K + 3 ≤ d)
    (hsmall : (2 * (fixedWordCoreBase (128 * (Dv + K + 2)) : ℝ)) / d ≤ 1 / 2) :
    gaussianSample d m {v | ∃ j : Fin K, ∃ r,
      8192 * (((2 * (Dv + 2 * K : ℝ) + 1) / d) * (A * 4^Dv)) *
          (d : ℝ)^(-7 / 16 : ℝ) <
        |initialFreshStemCoordinates
          (weightedSourceCombination (initialPairExclusionWeight d j.val) H) v j.val r|} ≤
      ENNReal.ofReal ((K : ℝ) * (1 / (d : ℝ)^5)) := by
  let W : ℝ := (2 * (Dv + 2 * K : ℝ) + 1) / d
  let R : ℝ := 8192 * (W * (A * 4^Dv)) * (d : ℝ)^(-7 / 16 : ℝ)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let E := fun j : Fin K => {v : Fin m → Fin d → ℝ | ∃ r,
    R < |initialFreshStemCoordinates
      (weightedSourceCombination (initialPairExclusionWeight d j.val) H) v j.val r|}
  have heach (j : Fin K) : gaussianSample d m (E j) ≤ ENNReal.ofReal (1 / (d : ℝ)^5) := by
    let w := initialPairExclusionWeight d j.val
    let G := weightedSourceCombination w H
    have hsub : G.support ⊆ H.support := weightedSourceCombination_support w H
    have hw : ∀ τ ∈ H.support, |w τ| ≤ W := by
      intro τ hτ
      have hh := initialRootPairExclusion_coefficient_abs_le (d := d) (j := j.val)
        (hH.2.1 τ hτ) (by omega : Dv + 2 * j.val + 3 ≤ d)
      apply hh.trans
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      have hj : (j.val : ℝ) ≤ K := by exact_mod_cast j.isLt.le
      linarith
    have hGproper : ∀ τ ∈ G.support, ProperHorizontalShape τ :=
      fun τ hτ => horizontalSpace_support hH.1 τ (hsub hτ)
    have hGsymm : ∀ (n : ℕ) (v : Fin n → Fin d → ℝ), (evaluateFramed v G).IsSymm := by
      intro n v
      rw [show G = weightedSourceCombination w H from rfl, evaluate_weightedSourceCombination]
      exact weightedHorizontalEvaluation_isSymm v w
        (initialPairExclusionWeight_transposeIso d j.val) H hH.1
    have hL : finiteCoefficientL1 G ≤ W * A :=
      (weightedSourceCombination_l1_le w H hw).trans (mul_le_mul_of_nonneg_left hH.2.2 hW)
    have hs : (2 * (fixedWordCoreBase (128 * (Dv + j.val + 2)) : ℝ)) / d ≤ 1 / 2 := by
      apply le_trans _ hsmall
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      exact_mod_cast Nat.mul_le_mul_left 2
        (fixedWordCoreBase_mono (by omega : 128 * (Dv + j.val + 2) ≤ 128 * (Dv + K + 2)))
    have hh := initialFreshStemCoordinates_max_failure_le_of_support hd G hGproper hGsymm
      (fun τ hτ => hH.2.1 τ (hsub hτ)) (mul_nonneg hW hA) hL hγ1 hcal j.val hs
    have hr : 8192 * ((W * A * 4^Dv) * (7 / 8 : ℝ)^j.val) * (d : ℝ)^(-7 / 16 : ℝ) ≤ R := by
      dsimp [R]
      have hp : (7 / 8 : ℝ)^j.val ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc
        _ ≤ 8192 * ((W * A * 4^Dv) * 1) * (d : ℝ)^(-7 / 16 : ℝ) := by gcongr
        _ = _ := by ring
    refine (measure_mono ?_).trans hh
    rintro v ⟨r, hv⟩
    exact ⟨r, hr.trans_lt hv⟩
  have hset : {v : Fin m → Fin d → ℝ | ∃ j : Fin K, ∃ r,
      R < |initialFreshStemCoordinates
        (weightedSourceCombination (initialPairExclusionWeight d j.val) H) v j.val r|} =
      ⋃ j, E j := by ext v; simp [E]
  change gaussianSample d m {v | ∃ j : Fin K, ∃ r,
    R < |initialFreshStemCoordinates
      (weightedSourceCombination (initialPairExclusionWeight d j.val) H) v j.val r|} ≤ _
  rw [hset]
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  apply (Finset.sum_le_sum (fun j _ => heach j)).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]

/-- The entire literal rho8 field, after its full nested receiver, fits the
original source scale. Its cap remains any `K≤21log d`, including zero. -/
theorem eventually_initialPairExclusionReceiver_failure_le (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (Dv K : ℕ) (A : ℝ), HorizontalBudget H Dv A →
      (Dv : ℝ) ≤ Real.log d → (K : ℝ) ≤ 21 * Real.log d →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialPairExclusionReceiver H v K)
          ((A * 4^Dv) * (d : ℝ)^(-3 / 8 : ℝ))} ≤
        ENNReal.ofReal (1 / (b * (d : ℝ)^2)) := by
  filter_upwards [eventually_initialFresh_metadata b hb] with d hmeta
  intro m γ hcal hγ0 hγ1 H Dv K A hH hDv hK
  obtain ⟨hd, -, hroom, hs, -, hbd, hcost⟩ := hmeta Dv K hDv hK
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  let F : ℝ := A * 4^Dv
  let W : ℝ := (2 * (Dv + 2 * K : ℝ) + 1) / d
  let R : ℝ := 8192 * (W * F) * (d : ℝ)^(-7 / 16 : ℝ)
  have hR : 0 ≤ R := by dsimp [R, W, F]; positivity
  have hm : (m : ℝ) ≤ (d : ℝ)^2 := by
    apply (div_le_one (sq_pos_of_pos hdR)).mp
    rw [hcal]
    linarith only [hγ1]
  have hrad : initialFreshTransport * ((d : ℝ) * ((K : ℝ) * R)) ≤
      F * (d : ℝ)^(-3 / 8 : ℝ) := by
    calc
      _ = (initialFreshTransport * 8192 * (K : ℝ) * (2 * (Dv + 2 * K : ℝ) + 1)) *
          F * (d : ℝ)^(-7 / 16 : ℝ) := by dsimp [R, W]; field_simp
      _ ≤ (d : ℝ)^(1 / 16 : ℝ) * F * (d : ℝ)^(-7 / 16 : ℝ) := by
        have hF : 0 ≤ F := by dsimp [F]; positivity
        gcongr
      _ = _ := by
        rw [mul_right_comm, ← Real.rpow_add hdR]
        norm_num [mul_comm]
  have hc := initialPairExclusionCoordinates_max_failure_le hdpos H hH hA hcal hγ1 hroom hs
  have hshare : (K : ℝ) * (1 / (d : ℝ)^5) ≤ 1 / (b * (d : ℝ)^2) :=
    (mul_le_mul_of_nonneg_right (by linarith : (K : ℝ) ≤ K + 1) (by positivity)).trans
      (initialFresh_failure_share hd hb hbd)
  refine (measure_mono ?_).trans (hc.trans (ENNReal.ofReal_le_ofReal hshare))
  rintro v ⟨hG, hH2, hbad⟩
  by_contra hn
  have hz : ∀ r, |initialPairExclusionCoordinates H v K r| ≤ (K : ℝ) * R := by
    intro r
    apply initialPairExclusionCoordinates_abs_le H v K _ r
    intro j hj s
    exact le_of_not_gt (fun hh => hn ⟨⟨j, hj⟩, s, hh⟩)
  have he := coordinate_energy_le_of_abs_le (show 0 ≤ (K : ℝ) * R by positivity) hz hm
  have ht := qfBound_initialFreshCoordinateReceiver v hγ0 hγ1 hG hH2
    (initialPairExclusionCoordinates H v K) (by positivity) he
  rw [offdiagLift_initialPairExclusionCoordinates] at ht
  exact hbad (ht.mono hrad)

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_lambda_n3_bound` -/

section

/-! N3 after the outer receiver. The weighted insertion static is the only
first-order input; native Frobenius bounds suffice for the actual MP residuals
and the two endpoint fields. -/

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel

variable {d m : ℕ}

theorem inverseInsertionReceiver_receiver_eq_mpResidual
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det) {γ : ℝ} (hγ : γ ≠ 1)
    (Y : ℕ → Mat d) (K : ℕ) :
    inverseInsertionReceiver v (offdiagReceiver v (Y 0)) =
      (1 - γ)⁻¹ • (offdiagReceiver v (traceFreeInsertion v (weightedSeries Y K)) -
        ∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 1) * (-1 : ℝ)^k) •
          inverseInsertionReceiver v (mpResidual v γ Y k) -
        inverseInsertionReceiver v (weightedSeriesTail γ Y K)) -
      ∑ k ∈ Finset.range (K + 1), (-1 : ℝ)^k •
        inverseInsertionReceiver v (offdiagReceiver v (mpResidual v γ Y k)) -
      inverseInsertionReceiver v (offdiagReceiver v (seriesTail γ Y K)) := by
  obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
  have h := congrArg R
    (traceFreeInsertion_offdiagReceiver_offdiagReceiver_eq_mpResidual v hG hγ Y K)
  simp only [map_sub, map_sum, map_smul] at h
  simpa only [hR, inverseInsertionReceiver] using h

/-- Native MP-start form of N3. In particular the k=0 residual is not the free
seed forcing, and is supplied separately from the k≥1 MP forcings. -/
theorem qfBound_typeMP_inverseInsertionReceiver
    (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001/1000 : ℝ))) (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2)
    (Y : ℕ → Mat d) (hYo : ∀ k, offdiagProjection d (Y k) = Y k)
    (K : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF0 : frobInner (mpResidual v γ Y 0) (mpResidual v γ Y 0) ≤ ρ^2)
    (hE : ∀ k < K, frobInner (mpForcing v γ Y k) (mpForcing v γ Y k) ≤ ρ^2)
    (hT0 : frobInner (Y K) (Y K) ≤ ρ^2)
    (hT1 : frobInner (Y (K + 1)) (Y (K + 1)) ≤ ρ^2)
    (hI : frobInner (traceFreeInsertion v (weightedSeries Y K))
      (traceFreeInsertion v (weightedSeries Y K)) ≤ (9 * ρ)^2) :
    QFBound (inverseInsertionReceiver v (offdiagReceiver v (Y 0)))
      (66000000000 * ((K : ℝ) + 3)^2 * ρ) := by
  have hunit := MPInverse.isUnit_det_of_mp_window hγ hγ1 hG
  have hγne : γ ≠ 1 := by intro hh; linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hcγ : |γ| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hcinv : |(1 - γ)⁻¹| ≤ 4 := by
    rw [abs_of_pos (inv_pos.mpr (by linarith : (0 : ℝ) < 1 - γ)),
      inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hFo : ∀ k, offdiagProjection d (mpResidual v γ Y k) = mpResidual v γ Y k
    | 0 => by simp only [mpResidual, map_sub, map_smul, offdiagLiftConstraint_offDiag, hYo]
    | k + 1 => mpForcing_offDiag v γ Y hYo k
  have hF : ∀ k < K + 1, frobInner (mpResidual v γ Y k) (mpResidual v γ Y k) ≤ ρ^2 := by
    intro k hk
    cases k with
    | zero => exact hF0
    | succ k => exact hE k (by omega)
  have hX (X : Mat d) (ho : offdiagProjection d X = X) (hf : frobInner X X ≤ ρ^2) :
      QFBound (inverseInsertionReceiver v X) (32000000 * ρ) := by
    convert qfBound_inverseInsertionReceiver v hγ hγ1 hG hH2 ho hρ hf using 1
    ring
  have hD (X : Mat d) (ho : offdiagProjection d X = X) (hf : frobInner X X ≤ ρ^2) :
      QFBound (inverseInsertionReceiver v (offdiagReceiver v X)) (64000000000 * ρ) := by
    convert qfBound_inverseInsertionReceiver_offdiagReceiver v hγ hγ1 hG hH2 ho hρ hf using 1
    ring
  have hstatic : QFBound (offdiagReceiver v (traceFreeInsertion v (weightedSeries Y K)))
      (18000 * ρ) := by
    convert qfBound_offdiagReceiver v hγ hγ1 hG (traceFreeInsertion_offDiag v _)
      (show 0 ≤ 9 * ρ by positivity) hI using 1; ring
  have hXF : QFBound
      (∑ k ∈ Finset.range (K + 1), (((k : ℝ) + 1) * (-1 : ℝ)^k) •
        inverseInsertionReceiver v (mpResidual v γ Y k))
      (((K + 1 : ℕ) : ℝ) * (((K : ℝ) + 1) * (32000000 * ρ))) := by
    apply qfBound_sum_range
    intro k hk
    apply qfBound_smul_of_abs_le (hX _ (hFo k) (hF k hk)) (by positivity)
    rw [abs_mul, abs_neg_one_pow, mul_one, abs_of_nonneg (by positivity)]
    have hkR : (k : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp hk
    linarith
  have hDF : QFBound
      (∑ k ∈ Finset.range (K + 1), (-1 : ℝ)^k •
        inverseInsertionReceiver v (offdiagReceiver v (mpResidual v γ Y k)))
      (((K + 1 : ℕ) : ℝ) * (1 * (64000000000 * ρ))) :=
    qfBound_sum_range fun k hk => qfBound_smul_of_abs_le (hD _ (hFo k) (hF k hk))
      (by positivity) (abs_neg_one_pow k).le
  have hXT : QFBound (inverseInsertionReceiver v (weightedSeriesTail γ Y K))
      (1 * (((K : ℝ) + 1) * (32000000 * ρ) + ((K : ℝ) + 2) * (32000000 * ρ))) := by
    rw [weightedSeriesTail, inverseInsertionReceiver_smul, inverseInsertionReceiver_add,
      inverseInsertionReceiver_smul, inverseInsertionReceiver_smul]
    apply qfBound_smul_of_abs_le _ (by positivity) (abs_neg_one_pow K).le
    apply QFBound.add
    · exact qfBound_smul_of_abs_le (hX _ (hYo _) hT1) (by positivity)
        (by rw [abs_of_nonneg (by positivity)])
    · apply qfBound_smul_of_abs_le (hX _ (hYo _) hT0) (by positivity)
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (K : ℝ) + 2 by positivity)]
      nlinarith only [hcγ, hK0]
  have hDT : QFBound (inverseInsertionReceiver v (offdiagReceiver v (seriesTail γ Y K)))
      (1 * (64000000000 * ρ + 1 * (64000000000 * ρ))) := by
    obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
    rw [← hR (seriesTail γ Y K)]
    rw [seriesTail, map_smul, map_add, map_smul]
    simp only [hR, inverseInsertionReceiver_smul, inverseInsertionReceiver_add]
    exact qfBound_smul_of_abs_le
      ((hD _ (hYo _) hT1).add (qfBound_smul_of_abs_le
        (hD _ (hYo _) hT0) (by positivity) hcγ)) (by positivity) (abs_neg_one_pow K).le
  rw [inverseInsertionReceiver_receiver_eq_mpResidual v hunit hγne Y K]
  apply (((qfBound_smul_of_abs_le ((hstatic.sub hXF).sub hXT)
    (by positivity) hcinv).sub hDF).sub hDT).mono
  calc
    _ = (72000 + 128000000 * ((K : ℝ) + 2)^2 + 64000000000 * ((K : ℝ) + 3)) * ρ := by
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (K : ℝ)]) hρ

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_lambda_n3_events` -/

section

/-! N3 for the actual signed lambda family, with the native rooted residual,
weighted insertion, subsequent forcings and two tails bounded from the source budget. -/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
  HorizontalSpaceSupport ProperRecursion OriginalEstimatesProof CompressedLiftGram JacobiKernel

variable {d m : ℕ}

theorem initialLambdaFrame_boundaryParity {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) :
    EvenRows (initialLambdaFrame τ j).toShape ∧
      BoundaryColumns (initialLambdaFrame τ j).toShape
        (initialLambdaFrame τ j).toShape.left (initialLambdaFrame τ j).toShape.right := by
  obtain ⟨hr, hc⟩ := GeometricWord.ProperHorizontalShape.boundaryParity hτ
  obtain ⟨hrj, hcj⟩ := boundaryParity_stem τ hr hc j
  obtain ⟨hlr, hlc⟩ := lambdaLead_boundaryParity (FramedShape.stem j τ).toShape hrj hcj
  exact ⟨EvenRows.of_iso (initialLambdaFrameIso τ j) hlr,
    BoundaryColumns.of_iso (initialLambdaFrameIso τ j) hlc⟩

theorem initialLambdaFrame_all_pattern_admissible {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j k : ℕ)
    (π : Pattern (FramedShape.stem k (initialLambdaFrame τ j)).toShape)
    (b : Fin 4 → Bool) (hv : TermValid _ π b)
    (hnd : (decorated _ π).shape.left ≠ (decorated _ π).shape.right) :
    GeometricWord.Admissible (termShape (FramedShape.stem k (initialLambdaFrame τ j)).toShape π b) := by
  obtain ⟨hr, hc⟩ := initialLambdaFrame_boundaryParity hτ j
  obtain ⟨hrk, hck⟩ := boundaryParity_stem (initialLambdaFrame τ j) hr hc k
  exact admissible_termShape_of_boundaryParity _ hrk hck π b hv hnd

/-- No bound for F0 is presumed. All other exceptional events are finite and
are controlled before the native rooted-residual estimate is attached. -/
theorem measure_typeMP_inverseInsertionReceiver_failure_le {K : ℕ} {γ ρ a b : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (Y : (Fin m → Fin d → ℝ) → ℕ → Mat d)
    (hoff : ∀ v k, offdiagProjection d (Y v k) = Y v k)
    (hI : gaussianSample d m {v |
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001/1000 : ℝ)) ∧
      ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
      ¬frobInner (traceFreeInsertion v (weightedSeries (Y v) K))
        (traceFreeInsertion v (weightedSeries (Y v) K)) ≤ (9 * ρ)^2} ≤ ENNReal.ofReal a)
    (hE : ∀ k < K, gaussianSample d m {v | ¬frobInner (mpForcing v γ (Y v) k)
      (mpForcing v γ (Y v) k) ≤ ρ^2} ≤ ENNReal.ofReal b)
    (hT0 : gaussianSample d m {v | ¬frobInner (Y v K) (Y v K) ≤ ρ^2} ≤ ENNReal.ofReal b)
    (hT1 : gaussianSample d m {v | ¬frobInner (Y v (K + 1)) (Y v (K + 1)) ≤ ρ^2} ≤
      ENNReal.ofReal b) :
    gaussianSample d m {v |
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001/1000 : ℝ)) ∧
      ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
      ¬QFBound (inverseInsertionReceiver v (offdiagReceiver v (Y v 0)))
        (66000000000 * ((K : ℝ) + 3)^2 * ρ)} ≤
      gaussianSample d m {v | ¬frobInner (mpResidual v γ (Y v) 0)
        (mpResidual v γ (Y v) 0) ≤ ρ^2} + ENNReal.ofReal (((K : ℝ) + 3) * b + a) := by
  let B₀ : Set (Fin m → Fin d → ℝ) := {v | ¬frobInner (mpResidual v γ (Y v) 0)
    (mpResidual v γ (Y v) 0) ≤ ρ^2}
  let E : Set (Fin m → Fin d → ℝ) := {v |
    QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001/1000 : ℝ)) ∧
    ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
    ¬QFBound (inverseInsertionReceiver v (offdiagReceiver v (Y v 0)))
      (66000000000 * ((K : ℝ) + 3)^2 * ρ)}
  have he : gaussianSample d m (E \ B₀) ≤ ENNReal.ofReal (((K : ℝ) + 3) * b + a) := by
    refine measure_le_of_events (gaussianSample d m) (C := ∅)
      (F := fun k => {v | ¬frobInner (mpForcing v γ (Y v) k)
        (mpForcing v γ (Y v) k) ≤ ρ^2}) ha hb ?_ hI (by simp) hE hT0 hT1
    rintro v ⟨⟨hG, hH2, hbad⟩, hF0v⟩ hIv _ hEv hT0v hT1v
    have hi : frobInner (traceFreeInsertion v (weightedSeries (Y v) K))
        (traceFreeInsertion v (weightedSeries (Y v) K)) ≤ (9 * ρ)^2 := by
      by_contra hn
      exact hIv ⟨hG, hH2, hn⟩
    exact hbad (qfBound_typeMP_inverseInsertionReceiver v hγ hγ1 hG hH2 (Y v) (hoff v) K hρ
      (not_not.mp hF0v) (fun k hk => not_not.mp (hEv k hk))
      (not_not.mp hT0v) (not_not.mp hT1v) hi)
  calc
    gaussianSample d m E ≤ gaussianSample d m (B₀ ∪ (E \ B₀)) := measure_mono (by
      intro v hv
      by_cases h : v ∈ B₀
      · exact Or.inl h
      · exact Or.inr ⟨hv, h⟩)
    _ ≤ gaussianSample d m B₀ + gaussianSample d m (E \ B₀) := measure_union_le _ _
    _ ≤ _ := add_le_add_right he _

/-- N3 for the signed positive-depth lambda family, with no family or event
hypotheses beyond the horizontal source budget. -/
theorem eventually_initialLambda_n3_failure_le (κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2 = γ/2 →
      1/4 ≤ γ → γ ≤ 3/4 → ∀ (H : FramedCombination) (Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → (Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀ T K : ℕ, (T : ℝ) ≤ κ * Real.log (d : ℝ) →
      8 * Real.log (d : ℝ) ≤ K → (K : ℝ) ≤ κ * Real.log (d : ℝ) →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001/1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (inverseInsertionReceiver v
          (offdiagReceiver v (initialLambdaFamilySequence H T d v 0)))
          (66000000000 * ((K : ℝ) + 3)^2 *
            ((A * 16^Dv * (Dv + T + 3 : ℝ)^3) * (d : ℝ)^(-15/32 : ℝ)))} ≤
      ENNReal.ofReal (((K : ℝ) + 7) * (d : ℝ)^(-5 : ℝ)) := by
  let F₀ : ℝ := (initialLambdaBranchConstant : ℝ)
  let L : ℝ := (Nat.factorial 11 : ℝ)^7
  let F : ℝ := F₀ * L
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hF : 0 ≤ F := by dsimp [F, F₀]; positivity
  filter_upwards [eventually_familyWrap_mpForcing_frob_failure_le 6 2 15
      (1 + 3*κ) 4 4 F κ hF,
    eventually_familyWrap_frob_failure_le 6 2 15 (1 + 3*κ) 4 4 F κ hF,
    eventually_familyWrap_mpResidual_frob_failure_le 6 2 15 (1 + 3*κ) 4 4 F hF,
    eventually_initialLambda_traceFreeInsertion_failure_le κ, eventually_ge_atTop (1 : ℕ)]
    with d hE hTail hRoot hPilot hd m γ hcal hγ hγ1 H Dv A hH hDv T K hT hK8 hK
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith
  let S : ℝ := A * 16^Dv * (Dv + T + 3 : ℝ)^3
  let ρ : ℝ := S * (d : ℝ)^(-15/32 : ℝ)
  have hρ : 0 ≤ ρ := by dsimp [ρ, S]; positivity
  by_cases hAz : A = 0
  · have hHz : H = 0 := VerticalLongFiniteCoefficients.eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    apply le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro v ⟨_, _, hbad⟩
    apply hbad
    have hRzero : offdiagReceiver v (0 : Mat d) = 0 := by
      obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
      rw [← hR]
      exact R.map_zero
    rw [hHz, initialLambdaFamilySequence_zero_source, hRzero,
      inverseInsertionReceiver_zero, hAz]
    simp only [zero_mul, mul_zero]
    exact QFBound.zero le_rfl
  have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hS : 0 < S := by dsimp [S]; positivity
  let hp : ∀ τ ∈ H.support, ProperHorizontalShape τ := horizontalSpace_support hH.1
  let τ := initialLambdaFamilyFrame H T
  let U := initialLambdaFamilyTraversal H hp T
  let W := initialLambdaFamilyWeights H hp T
  let c := initialLambdaFamilyCoefficient H T d
  let f := initialLambdaFamilyFactor H T
  have hmeta (p : InitialLambdaIndex H T) := initialLambdaFrame_metadata (hp p.2.val p.2.property) p.1.val
  have hdeg (p : InitialLambdaIndex H T) : ∀ x, activeDegree (τ p).toShape x ≤ 6 := (hmeta p).2.1
  have hidx (p : InitialLambdaIndex H T) : ∀ s t, (τ p).toShape.index s t ≤ 2 := (hmeta p).2.2.1
  have hsize (p : InitialLambdaIndex H T) :
      (((τ p).squares + ((τ p).interior + 2) : ℕ) : ℝ) ≤ (1 + 3*κ) * Real.log d + 4 := by
    have hn : (τ p).toShape.vertexCount ≤ Dv + 3*T + 4 := by
      change (initialLambdaFrame p.2.val p.1.val).toShape.vertexCount ≤ _
      rw [(hmeta p).2.2.2]
      have hs := hH.2.1 p.2.val p.2.property
      have hj := p.1.isLt
      omega
    have hs : (((τ p).squares + ((τ p).interior + 2) : ℕ) : ℝ) ≤ (Dv + 3*T + 4 : ℝ) := by
      exact_mod_cast hn
    nlinarith
  have hbase (p : InitialLambdaIndex H T) : ((W p).factor : ℝ) ≤ F₀ * f p := by
    have hn := initialLambdaFrameWeights_factor_le (hp p.2.val p.2.property) p.1.val
    simpa only [F₀, f, initialLambdaFamilyFactor, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (show ((W p).factor : ℝ) ≤
      ((initialLambdaBranchConstant * 12^p.2.val.toShape.vertexCount : ℕ) : ℝ) by exact_mod_cast hn)
  have hfactor (p : InitialLambdaIndex H T) (n : ℕ)
      (hn : n ≤ (W p).factor * (Nat.factorial 11)^7) : (n : ℝ) ≤ F * f p := by
    have hnR : (n : ℝ) ≤ ((W p).factor : ℝ) * L := by dsimp [L]; exact_mod_cast hn
    calc (n : ℝ) ≤ ((W p).factor : ℝ) * L := hnR
      _ ≤ (F₀ * f p) * L := mul_le_mul_of_nonneg_right (hbase p) hL
      _ = F * f p := by dsimp [F]; ring
  have hfacTail : (Nat.factorial 7)^2 ≤ (Nat.factorial 11)^7 :=
    (Nat.pow_le_pow_left (Nat.factorial_le (by decide : 7 ≤ 11)) 2).trans
      (Nat.pow_le_pow_right (Nat.factorial_pos _) (by decide))
  have hWW (p : InitialLambdaIndex H T) (k : ℕ) (j : WrapTerm (τ p) k) :
      (((W p).wrapTerm (hdeg p) k j).factor : ℝ) ≤ F * f p :=
    hfactor p _ ((W p).factor_wrapTerm_le (hdeg p) k j)
  have hWO (p : InitialLambdaIndex H T) (k : ℕ) (b : Bool) :
      (((W p).orientedStem (hdeg p) k b).factor : ℝ) ≤ F * f p :=
    hfactor p _ (((W p).factor_orientedStem_le (hdeg p) k b).trans
      (Nat.mul_le_mul_left _ hfacTail))
  have hroots (p : InitialLambdaIndex H T) : (U p).roots.card ≤ 15 :=
    initialLambdaFrameTraversal_roots_card_le (hp p.2.val p.2.property) p.1.val
  have hf (p : InitialLambdaIndex H T) : 0 ≤ f p := by dsimp [f, initialLambdaFamilyFactor]; positivity
  have hmass : (∑ p, |c p| * (shapeWeight d γ (τ p).toShape * f p)) ≤
      S * (4 * (d : ℝ)^(-1/2 : ℝ)) := by
    simpa only [S, neg_div] using initialLambdaFamily_mass_le H Dv T A hH hA hd0
      (by linarith : 0 < γ) (by linarith : γ ≤ 1)
  have hfacRoot : (Nat.factorial 10)^5 ≤ (Nat.factorial 11)^7 :=
    (Nat.pow_le_pow_left (Nat.factorial_le (by decide : 10 ≤ 11)) 5).trans
      (Nat.pow_le_pow_right (Nat.factorial_pos _) (by decide))
  have hroot := initialLambdaFamily_root_data H T
  have hFzero := hRoot m γ hcal hγ hγ1 τ U
    (fun p j => (W p).rootTerm (hdeg p) j) c f (initialLambdaFamilyRoot H T) S hS
    (fun p => (hmeta p).1) (fun p => (hroot p).1) (fun p => (hroot p).2.1)
    (fun p => (hroot p).2.2.1) (fun p => (hroot p).2.2.2)
    (fun p π b hv hnd => initialLambdaFrame_all_pattern_admissible
      (hp p.2.val p.2.property) p.1.val 0 π b hv hnd)
    hdeg hidx hsize
    (fun p j => hfactor p _ (((W p).factor_rootTerm_le (hdeg p) j).trans
      (Nat.mul_le_mul_left _ hfacRoot))) hroots hf hmass
  have hforcing (k : ℕ) (hk : k < K) := hE m γ hcal hγ hγ1 K hK k hk τ U
    (fun p => (W p).wrapTerm (hdeg p) k) c f S hS (fun p => (hmeta p).1)
    (fun p π b hv hnd => initialLambdaFrame_all_pattern_admissible
      (hp p.2.val p.2.property) p.1.val (k+1) π b hv hnd)
    hdeg hidx hsize (fun p => hWW p k) hroots hf hmass
  have htail0 := hTail m γ hcal hγ hγ1 K hK8 (by linarith) τ U
    (fun p => (W p).orientedStem (hdeg p) K) c f S hS
    (fun p => (hmeta p).1) hdeg hidx hsize (fun p => hWO p K) hroots hf hmass
  have htail1 := hTail m γ hcal hγ hγ1 (K+1) (by push_cast; linarith) (by push_cast; linarith) τ U
    (fun p => (W p).orientedStem (hdeg p) (K+1)) c f S hS
    (fun p => (hmeta p).1) hdeg hidx hsize (fun p => hWO p (K+1)) hroots hf hmass
  have hinsertion : gaussianSample d m {v |
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001/1000 : ℝ)) ∧
      ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
      ¬frobInner (traceFreeInsertion v (weightedSeries (familyWrap v τ c) K))
        (traceFreeInsertion v (weightedSeries (familyWrap v τ c) K)) ≤ (9 * ρ)^2} ≤
      ENNReal.ofReal (3 * (d : ℝ)^(-5 : ℝ)) := by
    simpa only [ρ, S, τ, c, initialLambdaFamilySequence, mul_assoc, neg_div] using
      hPilot m γ hcal hγ hγ1 H Dv A hH hDv T K hT hK
  have hmain := measure_typeMP_inverseInsertionReceiver_failure_le hγ hγ1 hρ
    (show 0 ≤ 3 * (d : ℝ)^(-5 : ℝ) by positivity) (show 0 ≤ (d : ℝ)^(-5 : ℝ) by positivity)
    (fun v => familyWrap v τ c) (fun v => familyWrap_offDiag v τ c)
    hinsertion hforcing htail0 htail1
  refine hmain.trans ((add_le_add_left hFzero _).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (d : ℝ)^(-5 : ℝ)) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_lambda_remainder_events` -/

section

/-! The actual old-output lambda remainder has an arbitrarily allocatable
original-radius failure bound after the nested RIRR receiver. -/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
  HorizontalSpaceSupport ProperRecursion OriginalEstimatesProof Quantitative
  CompressedLiftGram JacobiKernel

variable {d m : ℕ}

noncomputable def initialLambdaRemainderReceiver (H : FramedCombination) (T : ℕ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  inverseInsertionReceiver v (offdiagReceiver v (initialLambdaRemainderField H T v))

theorem initialMixed_positive_receiver_eq_lambda_add_remainder
    (H : FramedCombination) (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ)
    (T : ℕ) (v : Fin m → Fin d → ℝ) :
    inverseInsertionReceiver v (offdiagReceiver v
      (∑ j ∈ Finset.range T, (-1 : ℝ)^(j + 1) • initialMixedStemField H v (j + 1))) =
      inverseInsertionReceiver v (offdiagReceiver v (initialLambdaFamilySequence H T d v 0)) +
        initialLambdaRemainderReceiver H T v := by
  rw [initialMixed_positive_eq_lambda_add_remainder H hH T v]
  obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
  have he := congrArg (inverseInsertionReceiver v)
    (R.map_add (initialLambdaFamilySequence H T d v 0) (initialLambdaRemainderField H T v))
  simpa only [hR, inverseInsertionReceiver_add, initialLambdaRemainderReceiver] using he

theorem eventually_initialLambdaRemainder_frob_failure_le (κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2 = γ/2 →
      1/4 ≤ γ → γ ≤ 3/4 → ∀ (H : FramedCombination) (Dv T : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → (Dv : ℝ) ≤ Real.log d → (T : ℝ) ≤ κ * Real.log d →
      gaussianSample d m {v | ¬frobInner (initialLambdaRemainderField H T v)
        (initialLambdaRemainderField H T v) ≤
          ((A * 16^Dv) * (d : ℝ)^(-15/32 : ℝ))^2} ≤
        ENNReal.ofReal ((d : ℝ)^(-5 : ℝ)) := by
  filter_upwards [eventually_sourcePolynomial_frob_failure_le 7 6 15 3 6
      initialLambdaRemainderMassConstant κ initialLambdaRemainderMassConstant_nonneg,
    eventually_ge_atTop (2 : ℕ)] with d htail hd
  intro m γ hcal hγ0 hγ1 H Dv T A hH hDv hT
  have hd2 : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  have hm : (m : ℝ) = γ/2*(d : ℝ)^2 :=
    (div_eq_iff (pow_ne_zero 2 hd0.ne')).mp hcal
  by_cases hAz : A = 0
  · have hHz : H = 0 := VerticalLongFiniteCoefficients.eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    have he : {v : Fin m → Fin d → ℝ | ¬frobInner (initialLambdaRemainderField H T v)
        (initialLambdaRemainderField H T v) ≤
          ((A * 16^Dv) * (d : ℝ)^(-15/32 : ℝ))^2} = ∅ := by
      ext v
      simp [hHz, hAz, frobInner_eq_sum]
    rw [he, measure_empty]
    exact bot_le
  have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  let hp : ∀ τ ∈ H.support, ProperHorizontalShape τ := horizontalSpace_support hH.1
  have hmeta := initialLambdaRemainderShape_metadata H hp T
  have hmass := initialLambdaRemainder_mass_le H Dv T A hH hA hd2 hm
    (by linarith : 0 < γ) (by linarith : γ ≤ 1)
  have he := htail m γ hcal hγ0 hγ1 (initialLambdaRemainderShape H T)
    (initialLambdaRemainderTraversal H hp T) (initialLambdaRemainderWeights H hp T)
    (initialLambdaRemainderCoefficient H T d m) (A * 16^Dv) Dv T (by positivity) hDv hT
    (fun v => by rw [initialLambdaRemainder_combination]; exact initialLambdaRemainderField_isSymm H hp T v)
    (fun p _ => initialLambdaRemainderShape_admissible H hp T p)
    (fun p => (hmeta p).1) (fun p => (hmeta p).2.1) (fun p => by
      have hs := (hmeta p).2.2
      have hτ := hH.2.1 p.1.2.val p.1.2.property
      omega) (initialLambdaRemainderTraversal_roots_card_le H hp T) hmass
  simpa only [initialLambdaRemainder_combination] using he

/-- RIRR transport costs a fixed constant and leaves the d^-5 failure intact. -/
theorem eventually_initialLambdaRemainderReceiver_failure_le (κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2 = γ/2 →
      1/4 ≤ γ → γ ≤ 3/4 → ∀ (H : FramedCombination) (Dv T : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → (Dv : ℝ) ≤ Real.log d → (T : ℝ) ≤ κ * Real.log d →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialLambdaRemainderReceiver H T v)
          (64000000000 * ((A * 16^Dv) * (d : ℝ)^(-15/32 : ℝ)))} ≤
        ENNReal.ofReal ((d : ℝ)^(-5 : ℝ)) := by
  filter_upwards [eventually_initialLambdaRemainder_frob_failure_le κ] with d he
  intro m γ hcal hγ0 hγ1 H Dv T A hH hDv hT
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  refine (measure_mono ?_).trans (he m γ hcal hγ0 hγ1 H Dv T A hH hDv hT)
  rintro v ⟨hMP, hH2, hbad⟩ hgood
  apply hbad
  convert qfBound_inverseInsertionReceiver_offdiagReceiver v hγ0 hγ1 hMP hH2
    (initialLambdaRemainderField_offDiag H T v)
    (show 0 ≤ (A * 16^Dv) * (d : ℝ)^(-15/32 : ℝ) by positivity) hgood using 1 <;>
    first | rfl | ring

/-- Any fixed failure share is available at the original radius with ratio
1/2. T counts positive mixed depths, so final mixed cap K uses T=K. -/
theorem eventually_initialLambdaRemainderReceiver_original_radius_failure_le
    (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2 = γ/2 →
      1/4 ≤ γ → γ ≤ 3/4 → ∀ (H : FramedCombination) (N Dv q T : ℕ) (A RH : ℝ),
      HorizontalBudget H Dv A → 0 ≤ RH → 1 ≤ q →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log d → (T : ℝ) ≤ 21 * Real.log d →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialLambdaRemainderReceiver H T v)
          (64000000000 * (rawGraphNoise d q N Dv A +
            (1 + RH) * tailEnvelope (1 / 2 : ℝ) N))} ≤
        ENNReal.ofReal (1 / (b * (d : ℝ)^2)) := by
  filter_upwards [eventually_initialLambdaRemainderReceiver_failure_le 21,
    eventually_initialPair_graph_failure_le 1 b (by norm_num) hb,
    eventually_ge_atTop (1 : ℕ)] with d he hfail hd
  intro m γ hcal hγ0 hγ1 H N Dv q T A RH hH hRH hq hbudget hT
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  have hDv : (Dv : ℝ) ≤ Real.log d := by
    unfold rawVertexBudget at hbudget
    push_cast at hbudget
    linarith only [hbudget, Nat.cast_nonneg N (α := ℝ)]
  have hr : 64000000000 * ((A * 16^Dv) * (d : ℝ)^(-15/32 : ℝ)) ≤
      64000000000 * (rawGraphNoise d q N Dv A +
        (1 + RH) * tailEnvelope (1 / 2 : ℝ) N) := by
    simpa only [pow_zero, mul_one] using
      (initialPair_polylog_radius_le (N := N) (q := q) (K := T) (p := 0)
        hd hA (by norm_num : (0 : ℝ) ≤ 64000000000) hRH hq hDv hT (by norm_num))
  have hf : (d : ℝ)^(-5 : ℝ) ≤ 1 / (b * (d : ℝ)^2) := by
    apply le_trans _ (hfail T hT)
    have h5 : 0 ≤ (d : ℝ)^(-5 : ℝ) := by positivity
    have h4 : 0 ≤ (d : ℝ)^(-4 : ℝ) := by positivity
    have hT5 : 0 ≤ (T : ℝ) * (d : ℝ)^(-5 : ℝ) := mul_nonneg (Nat.cast_nonneg _) h5
    nlinarith
  refine (measure_mono ?_).trans
    ((he m γ hcal hγ0 hγ1 H Dv T A hH hDv hT).trans (ENNReal.ofReal_le_ofReal hf))
  rintro v ⟨hMP, hH2, hbad⟩
  exact ⟨hMP, hH2, fun hgood => hbad (hgood.mono hr)⟩

end EllipsoidFitting.Graph.BetaInsertion

end
