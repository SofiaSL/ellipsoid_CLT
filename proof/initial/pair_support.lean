import proof.initial.pair_actual_assembly
import proof.initial.pair_derivative_family
import proof.initial.pair_lambda_remainder_events
import proof.rooted.insertion_receiver
import proof.initial.pair_derivative_bound
import proof.initial.pair_created_receiver_algebra
import proof.initial.pair_resolved_events
import proof.initial.pair_double_remainder_moment
import proof.beta.insertion_beta
import proof.beta.insertion_leading_polynomial
import proof.beta.insertion_lift
import proof.beta.insertion_lift_parity
import proof.beta.insertion_lift_transfer
import proof.beta.insertion_transport
import proof.initial.pair_beta_d0_remainder_family
import proof.initial.pair_beta
import proof.initial.pair
import proof.initial.pair_beta_geometry
import proof.initial.pair_boundary_events
import proof.initial.pair_lambda_coordinates
import proof.initial.pair_lambda
import proof.initial.pair_stem_gate
import proof.initial.pair_rsc_split
import proof.lambda.term_mass
import proof.lambda.leading_split
import proof.lambda.remainder
import proof.rooted.branch
import proof.rooted.weighted_insertion
import proof.shape.extension_transfer

/-!
# Pair support

This module collects the following parts, each in its own section:

- `pair_mixed_bound`: The mixed term includes both the original source derivative at depth zero and the signed positive-depth lambda family.
- `pair_bound`: The two literal Pair fields at the original radius and failure budget.
- `pair_support`: Verified support for the replacement initial-pair proof
-/

/-! ## `pair_mixed_bound` -/

section

/-! The mixed term includes both the original source derivative at depth zero
and the signed positive-depth lambda family. -/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape GeometricWord GeometricWord.BranchWeighted
  HorizontalSpaceSupport ProperRecursion OriginalEstimatesProof Quantitative
  InitialSourceDerivative JacobiKernel CompressedLiftGram VerticalLongNormalOccupied
  VerticalLongFiniteCoefficients MPInsertion.GaussianIBP

variable {d m : ℕ}

private noncomputable def nestedReceiver (v : Fin m → Fin d → ℝ) (X : Mat d) : Mat d :=
  inverseInsertionReceiver v (offdiagReceiver v X)

private theorem nestedReceiver_add (v : Fin m → Fin d → ℝ) (X Y : Mat d) :
    nestedReceiver v (X + Y) = nestedReceiver v X + nestedReceiver v Y := by
  obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
  simp only [nestedReceiver, ← hR, map_add, inverseInsertionReceiver_add]

private theorem nestedReceiver_neg (v : Fin m → Fin d → ℝ) (X : Mat d) :
    nestedReceiver v (-X) = -nestedReceiver v X := by
  obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
  simp only [nestedReceiver, ← hR, map_neg, ← inverseInsertionReceiverLinearMap_apply]

private theorem initialMixedClosureReceiver_eq_components (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ) (K : ℕ) :
    initialMixedClosureReceiver H v K =
      -initialNormalClosureReceiver H v 0 +
        nestedReceiver v (rscLeadSequence H v 0) + nestedReceiver v (rscRestField H v) +
        nestedReceiver v (initialLambdaFamilySequence H K d v 0) +
        initialLambdaRemainderReceiver H K v := by
  have hzero : initialMixedStemField H v 0 =
      -offdiagLift v (signedNormalOccupiedSampleWeight H v) +
        (rscLeadSequence H v 0 + rscRestField H v) := by
    rw [initialMixedStemField_zero_eq, offdiagLift_sourceDerivativeInitialCoordinates,
      sum_repeatedSampleCollision_eq]
    abel
  have hnormal : initialNormalClosureReceiver H v 0 =
      nestedReceiver v (offdiagLift v (signedNormalOccupiedSampleWeight H v)) := by
    simp only [initialNormalClosureReceiver, nestedReceiver, alternatingSeries, zero_add,
      Finset.sum_range_one, pow_zero, one_smul, initialNormalStemField, FramedShape.stem,
      signedNormalWeight_eq_sum, map_sum, map_smul]
  change nestedReceiver v (alternatingSeries (initialMixedStemField H v) K) = _
  unfold alternatingSeries
  rw [Finset.sum_range_succ', pow_zero, one_smul,
    initialMixed_positive_eq_lambda_add_remainder H (horizontalSpace_support hH) K v, hzero, hnormal]
  simp only [nestedReceiver_add, nestedReceiver_neg]
  simp only [initialLambdaRemainderReceiver, nestedReceiver]
  abel

theorem measure_gated_qf_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (gate : Ω → Prop) (X Y : Ω → Mat d) (a b : ℝ) :
    μ {v | gate v ∧ ¬QFBound (X v + Y v) (a + b)} ≤
      μ {v | gate v ∧ ¬QFBound (X v) a} + μ {v | gate v ∧ ¬QFBound (Y v) b} := by
  refine (measure_mono (t := {v | gate v ∧ ¬QFBound (X v) a} ∪
      {v | gate v ∧ ¬QFBound (Y v) b}) ?_).trans (measure_union_le _ _)
  rintro v ⟨hgate, hbad⟩
  by_cases hx : QFBound (X v) a
  · exact Or.inr ⟨hgate, fun hy => hbad (hx.add hy)⟩
  · exact Or.inl ⟨hgate, hx⟩

private theorem eventually_rscLead_nestedReceiver_failure_le :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ)^2 = γ / 2 →
      1 / 4 ≤ γ → γ ≤ 3 / 4 → ∀ K : ℕ, 8 * Real.log d ≤ K →
      (K : ℝ) ≤ 21 * Real.log d → ∀ (H : FramedCombination) (Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 < A → (Dv : ℝ) ≤ Real.log d →
      gaussianSample d m {v | initialX2SampleGate v γ ∧
        ¬QFBound (nestedReceiver v (rscLeadSequence H v 0))
          (66000000000 * ((K : ℝ) + 3)^2 * ((A * 16^Dv) * (d : ℝ)^(-15 / 32 : ℝ)))} ≤
        ENNReal.ofReal (((K : ℝ) + 7) * (d : ℝ)^(-5 : ℝ)) := by
  let F : ℝ := ((12 ^ 5 * Nat.factorial 8 ^ 5 : ℕ) : ℝ)
  filter_upwards [eventually_rooted_insertion_receiver_failure_le 8 6 9 1 3
    (2 * 4 ^ 4 * 720 ^ 2) F 21 (by positivity) (Nat.cast_nonneg _),
    eventually_ge_atTop (1 : ℕ)] with d he hd
  intro m γ hcal hγ0 hγ1 K hK8 hK H Dv A hH hA hDv
  let hp := horizontalSpace_support hH.1
  have hmeta (i : RscLeadIndex H) := rscLeadFrame_metadata H hp i
  have hroot (i : RscLeadIndex H) := rscLeadFrame_root_boundary H i
  have hsize (i : RscLeadIndex H) : ((rscLeadFrame H i).toShape.vertexCount : ℝ) ≤
      1 * Real.log (d : ℝ) + 3 := by
    have hm' : ((rscLeadFrame H i).toShape.vertexCount : ℝ) ≤
        (i.1.val.toShape.vertexCount : ℝ) + 3 := by exact_mod_cast (hmeta i).2.2.2
    have hi : (i.1.val.toShape.vertexCount : ℝ) ≤ Dv := by
      exact_mod_cast hH.2.1 i.1.val i.1.property
    linarith only [hm', hi, hDv]
  have hm' := rscLead_mass_le (m := m) H Dv A hH
    (by exact_mod_cast hd : (1 : ℝ) ≤ d) hcal
    (by linarith only [hγ0] : 0 < γ) (by linarith only [hγ1] : γ ≤ 1)
  have h := he m γ hcal hγ0 hγ1 K hK8 hK (rscLeadFrame H) (rscLeadTraversal H hp)
    (rscLeadWeights H hp) (rscLeadCoefficient H d m)
    (fun i => (12 : ℝ)^i.1.val.toShape.vertexCount) (rscLeadRoot H)
    (A * 16^Dv) (by positivity) (fun i => (hmeta i).1)
    (fun i => (hroot i).1) (fun i => (hroot i).2.1) (fun i => (hroot i).2.2)
    (fun i => Or.inl (by rw [rscLeadFrame_root_row_sum H hp i]; decide))
    (rscLeadFrame_all_pattern_admissible H hp) (rscLeadFrame_noZeroableRow H hp)
    (fun i => (hmeta i).2.1) (fun i => (hmeta i).2.2.1) hsize
    (rscLeadWeights_factor_le H hp) (rscLeadTraversal_roots_card_le H hp)
    (fun _ => by positivity) hm'
  simpa only [initialX2SampleGate, RemainingScaffold.OffdiagWindowGood, nestedReceiver,
    rscLeadSequence, and_assoc] using h

noncomputable def initialMixedRadiusConstant : ℝ :=
  1 + 66000000000 * 220003^2 + 64000000000 + 66000000000 * 220003^5 + 64000000000

/-- The complete mixed closure, in the original radius, with an arbitrary
fixed failure share. The positive-source condition is discharged at assembly. -/
theorem eventually_initialMixedClosure_original_radius_failure_le (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (N Dv q K : ℕ) (A RH : ℝ),
        HorizontalBudget H Dv A → 0 < A → 0 ≤ RH → 1 ≤ q →
        (rawVertexBudget N Dv : ℝ) ≤ Real.log d →
        8 * Real.log d ≤ K → (K : ℝ) ≤ 21 * Real.log d →
        gaussianSample d m {v | initialX2SampleGate v γ ∧
          ¬QFBound (initialMixedClosureReceiver H v K)
            (initialMixedRadiusConstant * (rawGraphNoise d q N Dv A +
              (1 + RH) * tailEnvelope (1 / 2 : ℝ) N))} ≤
          ENNReal.ofReal (1 / (b * (d : ℝ)^2)) := by
  have hb5 : 0 < 5 * b := by positivity
  filter_upwards [eventually_initialNormalClosureReceiver_original_radius_failure_le (5 * b) hb5,
    eventually_rscLead_nestedReceiver_failure_le, eventually_rscRest_frob_failure_le,
    eventually_initialLambda_n3_failure_le 21,
    eventually_initialLambdaRemainderReceiver_original_radius_failure_le (5*b) hb5,
    eventually_initialPair_graph_failure_le 2 (5*b) (by norm_num) hb5,
    eventually_ge_atTop (1 : ℕ)] with d hNormal hRoot hRest hLambda hRemainder hFailure hd
  intro m γ hcal hγ0 hγ1 H N Dv q K A RH hH hA hRH hq hBudget hK8 hK
  have hDv : (Dv : ℝ) ≤ Real.log d := by
    unfold rawVertexBudget at hBudget
    push_cast at hBudget
    linarith only [hBudget, Nat.cast_nonneg N (α := ℝ)]
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK0 : (0 : ℝ) ≤ 21 * Real.log d := by positivity
  let B := rawGraphNoise d q N Dv A + (1 + RH) * tailEnvelope (1 / 2 : ℝ) N
  let p := 1 / (5 * b * (d : ℝ)^2)
  let gate := fun v : Fin m → Fin d → ℝ => initialX2SampleGate v γ
  let bad := fun (X : (Fin m → Fin d → ℝ) → Mat d) (r : ℝ) =>
    gaussianSample d m {v | gate v ∧ ¬QFBound (X v) r}
  let Xn := fun v : Fin m → Fin d → ℝ => -initialNormalClosureReceiver H v 0
  let Xr := fun v : Fin m → Fin d → ℝ => nestedReceiver v (rscLeadSequence H v 0)
  let Xs := fun v : Fin m → Fin d → ℝ => nestedReceiver v (rscRestField H v)
  let Xl := fun v : Fin m → Fin d → ℝ => nestedReceiver v (initialLambdaFamilySequence H K d v 0)
  let Xm := fun v : Fin m → Fin d → ℝ => initialLambdaRemainderReceiver H K v
  let rr := (66000000000 * 220003^2) * B
  let rs := 64000000000 * B
  let rl := (66000000000 * 220003^5) * B
  let rm := 64000000000 * B
  have mono (X : (Fin m → Fin d → ℝ) → Mat d) {a b : ℝ} (h : a ≤ b) :
      bad X b ≤ bad X a := by
    apply measure_mono
    rintro v ⟨hG, hBad⟩
    exact ⟨hG, fun hGood => hBad (hGood.mono h)⟩
  have hSmall : rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N ≤ B :=
    add_le_add_right (initialPair_small_tail_le hRH N) _
  have hn : bad Xn B ≤ ENNReal.ofReal p := by
    refine (measure_mono ?_).trans
      (hNormal m γ hcal hγ0 hγ1 H N Dv q 0 A hH hq hBudget (by simpa using hK0))
    rintro v ⟨⟨hMP, hH2⟩, hBad⟩
    exact ⟨hMP, hH2, fun hGood => hBad ((hGood.mono hSmall).neg)⟩
  have hGraph : ((K : ℝ) + 7) * (d : ℝ)^(-5 : ℝ) ≤ p := by
    refine le_trans ?_ (hFailure K hK)
    have h0 : 0 ≤ (d : ℝ)^(-5 : ℝ) := by positivity
    have h1 : 0 ≤ (d : ℝ)^(-4 : ℝ) := by positivity
    have h2 : 0 ≤ (K : ℝ) * (d : ℝ)^(-5 : ℝ) := by positivity
    linarith only [h0, h1, h2]
  have hr : bad Xr rr ≤ ENNReal.ofReal p := by
    refine (mono Xr ?_).trans ((hRoot m γ hcal hγ0 hγ1 K hK8 hK H Dv A hH hA hDv).trans
      (ENNReal.ofReal_le_ofReal hGraph))
    refine le_trans ?_ (initialPair_polylog_radius_le
      (N := N) (q := q) (K := K) (p := 2) hd hA.le (by norm_num) hRH hq hDv hK (by norm_num))
    have hDv0 : (0 : ℝ) ≤ Dv := Nat.cast_nonneg _
    gcongr
    linarith
  have hs : bad Xs rs ≤ ENNReal.ofReal p := by
    have hScale : 64000000000 * ((A * 16^Dv) * (d : ℝ)^(-15 / 32 : ℝ)) ≤ rs := by
      simpa only [rs, B, pow_zero, mul_one] using
        (initialPair_polylog_radius_le
          (N := N) (q := q) (K := K) (p := 0) hd hA.le
          (by norm_num : (0 : ℝ) ≤ 64000000000) hRH hq hDv hK (by norm_num))
    have hqf := hRest m γ hcal hγ0 hγ1 H Dv A hH hDv
    have hf : (d : ℝ)^(-5 : ℝ) ≤ p := by
      apply le_trans _ hGraph
      exact le_mul_of_one_le_left (by positivity)
        (by linarith only [Nat.cast_nonneg K (α := ℝ)])
    refine (measure_mono ?_).trans (hqf.trans (ENNReal.ofReal_le_ofReal hf))
    rintro v ⟨⟨hMP, hH2⟩, hBad⟩ hGood
    apply hBad
    have hh := qfBound_inverseInsertionReceiver_offdiagReceiver v hγ0 hγ1 hMP hH2
      (rscRestField_offDiag H v) (by positivity) hGood
    apply QFBound.mono _ hScale
    convert hh using 1 <;> first | rfl | ring
  have hl : bad Xl rl ≤ ENNReal.ofReal p := by
    let rLambda := 66000000000 * ((K : ℝ) + 3)^2 *
      ((A * 16^Dv * (Dv + K + 3 : ℝ)^3) * (d : ℝ)^(-15 / 32 : ℝ))
    refine (mono Xl (a := rLambda) (b := rl) ?_).trans ?_
    swap
    · simpa only [bad, Xl, gate, initialX2SampleGate, nestedReceiver, and_assoc, rLambda] using
        (hLambda m γ hcal hγ0 hγ1 H Dv A hH hDv K K hK hK8 hK).trans
          (ENNReal.ofReal_le_ofReal hGraph)
    refine le_trans ?_ (initialPair_polylog_radius_le
      (N := N) (q := q) (K := K) (p := 5) hd hA.le (by norm_num) hRH hq hDv hK (by norm_num))
    dsimp only [rLambda]
    calc
      _ ≤ 66000000000 * (Dv + K + 3 : ℝ)^2 *
          ((A * 16^Dv * (Dv + K + 3 : ℝ)^3) * (d : ℝ)^(-15 / 32 : ℝ)) := by
        have hDv0 : (0 : ℝ) ≤ Dv := Nat.cast_nonneg _
        gcongr
        linarith
      _ = _ := by ring
  have hm' : bad Xm rm ≤ ENNReal.ofReal p := by
    simpa only [bad, Xm, gate, initialX2SampleGate, and_assoc, p, rm, B] using
      hRemainder m γ hcal hγ0 hγ1 H N Dv q K A RH hH hRH hq hBudget hK
  have hSum := measure_gated_qf_add (gaussianSample d m) gate
    (fun v => Xn v + Xr v + Xs v + Xl v) Xm (B + rr + rs + rl) rm
  have hSum' := measure_gated_qf_add (gaussianSample d m) gate
    (fun v => Xn v + Xr v + Xs v) Xl (B + rr + rs) rl
  have hSum'' := measure_gated_qf_add (gaussianSample d m) gate
    (fun v => Xn v + Xr v) Xs (B + rr) rs
  have hSum''' := measure_gated_qf_add (gaussianSample d m) gate Xn Xr B rr
  have hAll := hSum.trans (add_le_add (hSum'.trans
    (add_le_add (hSum''.trans (add_le_add (hSum'''.trans (add_le_add hn hr)) hs)) hl)) hm')
  have hRadius : B + rr + rs + rl + rm = initialMixedRadiusConstant * B := by
    dsimp only [rr, rs, rl, rm, initialMixedRadiusConstant]
    ring
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hP : p + p + p + p + p = 1 / (b * (d : ℝ)^2) := by
    dsimp only [p]
    ring
  simp only [← ENNReal.ofReal_add (by positivity : 0 ≤ p + p + p + p)
      hp0, ← ENNReal.ofReal_add (by positivity : 0 ≤ p + p + p) hp0,
    ← ENNReal.ofReal_add (add_nonneg hp0 hp0) hp0, ← ENNReal.ofReal_add hp0 hp0, hP] at hAll
  simpa only [← initialMixedClosureReceiver_eq_components H hH.1, hRadius,
    Xn, Xr, Xs, Xl, Xm, gate] using hAll

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_bound` -/

section

/-! The two literal Pair fields at the original radius and failure budget. -/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

open ProperRecursion OriginalEstimatesProof Quantitative BetaInsertion CompressedLiftGram
  HorizontalSpaceSupport VerticalLongFiniteCoefficients JacobiKernel

variable {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}

noncomputable def initialTrueInsertionRadiusConstant : ℝ :=
  initialMixedRadiusConstant + 2101 * 220003^5 + initialX2ResolvedRadiusConstant

theorem initialTrueInsertionRadiusConstant_pos : 0 < initialTrueInsertionRadiusConstant := by
  have := initialX2ResolvedRadiusConstant_pos
  unfold initialTrueInsertionRadiusConstant initialMixedRadiusConstant
  positivity

/-- Union the mixed closure, rooted beta receiver and eight remaining
events before removing the auxiliary H2 gate. -/
theorem initialTrueInsertion_estimate (h : AdmissibleFamily ε a m γ) :
    InitialTrueInsertionEstimate ε m γ initialTrueInsertionRadiusConstant (1 / 2) := by
  apply initialTrueInsertionEstimate_of_h2_gated h
  have hlogEvent : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_initialMixedClosure_original_radius_failure_le 32768 (by norm_num),
    eventually_initialBetaReceiver_original_radius_failure_le 32768 (by norm_num),
    eventually_initialX2Resolved_original_radius_failure_le,
    h.calibrated, h.aspect_range, eventually_sharpenedTraceOrder ε, hlogEvent]
    with d hMixed hBeta hResolved hCal hRange hOrder hLog H N Dv A RH hH hA hRH hBudget
  let q := sharpenedTraceOrder ε d
  have hq : 1 ≤ q := hOrder.2.1
  have hDv : (Dv : ℝ) ≤ Real.log d := by
    unfold rawVertexBudget at hBudget
    push_cast at hBudget
    linarith only [hBudget, Nat.cast_nonneg N (α := ℝ)]
  have hCal' : (m d : ℝ) / (d : ℝ)^2 = γ d / 2 := by
    rw [hCal, aspect]
    ring
  let K := initialPairCutoff d
  let T := K - 1
  have hK8 : 8 * Real.log d ≤ K := by
    have := initialPairCutoff_lower d
    dsimp [K]
    linarith
  have hK : (K : ℝ) ≤ 21 * Real.log d := initialPairCutoff_upper hLog
  have hTK : T ≤ K := Nat.sub_le _ _
  have hTK' : T + 1 = K := by
    have h : 1 ≤ K := by
      exact_mod_cast (by linarith only [hK8, hLog] : (1 : ℝ) ≤ K)
    dsimp only [T]
    omega
  let base : ℝ := rawGraphNoise d q N Dv A + (1 + RH) * tailEnvelope (1 / 2 : ℝ) N
  have hBase : 0 ≤ base :=
    add_nonneg (rawGraphNoise_nonneg hA) (mul_nonneg (by linarith) (by unfold tailEnvelope; positivity))
  by_cases hAz : A = 0
  · have hHz : H = 0 := eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    refine le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro v ⟨_, hMP, _, hBad⟩
    apply hBad
    have hG := MPInverse.isUnit_det_of_mp_window hRange.1 hRange.2 hMP
    rw [initialTrueInverseInsertion_eq_inverseInsertionReceiver H v hG, hHz, map_zero,
      inverseInsertionReceiver_zero]
    exact QFBound.zero (mul_nonneg initialTrueInsertionRadiusConstant_pos.le hBase)
  have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  let X := Fin (m d) → Fin d → ℝ
  let p := 1 / (32768 * (d : ℝ)^2)
  let r := 7 / (16384 * (d : ℝ)^2)
  let Bm : Set X := {v | initialX2SampleGate v (γ d) ∧
    ¬QFBound (initialMixedClosureReceiver H v K) (initialMixedRadiusConstant * base)}
  let Bb : Set X := {v | initialX2SampleGate v (γ d) ∧
    ¬QFBound (initialBetaLeadingReceiver H v T) ((2101 * 220003^5) * base)}
  let Br : Set X := {v | initialX2SampleGate v (γ d) ∧
    ¬QFBound (initialX2ResolvedField H v (γ d) T) (initialX2ResolvedRadiusConstant * base)}
  have hm : gaussianSample d (m d) Bm ≤ ENNReal.ofReal p :=
    hMixed (m d) (γ d) hCal' hRange.1 hRange.2 H N Dv q K A RH hH hAp hRH hq hBudget hK8 hK
  have hb : gaussianSample d (m d) Bb ≤ ENNReal.ofReal p := by
    refine (measure_mono ?_).trans
      (hBeta (m d) (γ d) hCal' hRange.1 hRange.2 H N Dv q T K A RH hH hA hRH hq hDv hTK hK8 hK)
    rintro v ⟨⟨hMP, _⟩, hBad⟩
    exact ⟨hMP, hBad⟩
  have hr : gaussianSample d (m d) Br ≤ ENNReal.ofReal r :=
    hResolved (m d) (γ d) hCal' hRange.1 hRange.2 H N Dv q A RH hH hRH hq hBudget
  refine (measure_mono (t := (Bm ∪ Bb) ∪ Br) ?_).trans ?_
  · rintro v ⟨_, hMP, hH2, hBad⟩
    by_contra h
    apply hBad
    have hG := MPInverse.isUnit_det_of_mp_window hRange.1 hRange.2 hMP
    have hm' : QFBound (initialMixedClosureReceiver H v K) (initialMixedRadiusConstant * base) :=
      by_contra fun hBad => h (Or.inl (Or.inl ⟨⟨hMP, hH2⟩, hBad⟩))
    have hb' : QFBound (initialBetaLeadingReceiver H v T) ((2101 * 220003^5) * base) :=
      by_contra fun hBad => h (Or.inl (Or.inr ⟨⟨hMP, hH2⟩, hBad⟩))
    have hr' : QFBound (initialX2ResolvedField H v (γ d) T) (initialX2ResolvedRadiusConstant * base) :=
      by_contra fun hBad => h (Or.inr ⟨⟨hMP, hH2⟩, hBad⟩)
    have hh := qfBound_initialTrueInverseInsertion_of_unresolved_and_resolved H hH.1 v hG
      (by linarith only [hRange.1] : 0 ≤ γ d) (by linarith only [hRange.2] : γ d ≤ 1) T
      (mul_nonneg (by unfold initialMixedRadiusConstant; positivity) hBase)
      (hTK'.symm ▸ hm') hb' hr'
    simpa only [initialTrueInsertionRadiusConstant, add_mul, base, q] using hh
  · refine (measure_union_le _ _).trans
      ((add_le_add ((measure_union_le _ _).trans (add_le_add hm hb)) hr).trans ?_)
    rw [← ENNReal.ofReal_add (by dsimp [p]; positivity) (by dsimp [p]; positivity),
      ← ENNReal.ofReal_add (by dsimp [p]; positivity) (by dsimp [r]; positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [p, r]
    ring_nf
    exact le_rfl

/-- The actual Pair estimate required by Step 01. -/
theorem initialPair_estimate (h : AdmissibleFamily ε a m γ) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ InitialDerivativeInsertionEstimate ε m γ C r := by
  obtain ⟨C, hC, hDeriv⟩ := eventually_initialSourceDerivative_receiver_failure_le h
  refine ⟨C + initialTrueInsertionRadiusConstant, 1 / 2,
    add_pos hC initialTrueInsertionRadiusConstant_pos, by norm_num, by norm_num, ?_⟩
  exact initialDerivativeInsertionEstimate_of_components hDeriv (initialTrueInsertion_estimate h)

end EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

end

/-! ## `pair_support` -/

section

/-!
# Verified support for the replacement initial-pair proof

These modules prove the expansions, geometry, moment and probability estimates
used by Step 01. The axiom audit checks their declarations by module origin,
including private helpers.
-/

end
