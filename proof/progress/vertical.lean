import proof.seed.trace_bound
import proof.seed.identity_lift
import proof.seed.tracefree_lift
import proof.seed.collision_bound
import proof.initial.ridge_joint_ward
import proof.initial.ridge_receiver_moment
import graph.vertical.initial.derivative.divergence
import proof.progress.initial_insertion_defs
import proof.initial.ridge
import graph.vertical.tail_variance
import proof.vertical.long_single_initial_inverse_reduction
import proof.initial.pair_support
import graph.ridge_neumann_inverse
import graph.vertical.inverse.receiver_sample_derivative
import graph.vertical.inverse.receiver
import proof.vertical.long_single_initial_derivative_insertion_adapter
import proof.vertical.long_single_initial_used_source_moment
import proof.vertical.initial_used_column
import proof.assembly
import proof.jacobi_kernel_events
import proof.vertical.long_single_initial
import proof.vertical.long_single_initial_split_mp_norm
import proof.radial.conditional_matrix_moment
import proof.projection_obstruction_probability
import proof.vertical.fresh_split_scalar
import proof.vertical.long_single
import proof.vertical.long_single_initial_split_decay
import proof.vertical.fresh_split
import proof.vertical.long_single_created_family_mass
import proof.radial.conditional_matrix_tail
import proof.radial.matrix_stein_moment_bound
import graph.vertical.fresh.split_coefficient_measurable
import graph.radial.gaussian
import graph.radial.gaussian_concrete_stein
import graph.radial.gaussian_compact_cutoff
import proof.bounded_product_integration
import proof.vertical.long_single_initial_root_moment
import proof.vertical.long_masked_creation_moment
import proof.vertical.long_single_initial_covariance_algebra
import graph.mp.inverse_uniform_second_insertion
import proof.vertical.long_single_initial_angular_source
import proof.vertical.long_single_initial_angular_adapter

/-!
# Vertical

This module collects the following parts, each in its own section:

- `seed`: Seed proof steps
- `initial_insertion`: Ridge-field probability lemmas
- `vertical`: Remaining steps 1–2: vertical comparison
-/

/-! ## `seed` -/

section

/-!
# Seed proof steps

The seed trace bound, spectral window, polynomial inverse error and joint
diagonal cancellation are proved in the imported modules, and so are the three
numbered steps below; step 05 is the graph-norm bound of
`proof/seed_collision_bound.lean`. The trace costs 1/32; steps 03 and 04 each
cost 1/32, step 05 costs 4/32, and the off-diagonal window costs 1/32, giving the
original quarter-failure reserve.
-/

open Matrix MeasureTheory Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress
open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation
  CompressedLiftGram

variable {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}

/-- **Step 05.** Control the whole signed seed collision response at
the literal long cap, retaining the original N budget and both endpoint levels.
The coefficient is chosen before d and N. -/
theorem step_05_seed_collision_response (h : AdmissibleFamily ε a m γ)
    (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ N : ℕ,
      (rawVertexBudget N 0 : ℝ) ≤ Real.log (d : ℝ) →
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (seedCollisionResponse v (γ d) (MPInverse.mpLongInverseCap κ d N))
          (C * seedRadius ε d N seedMiddleRatio)} ≤ (4 / 32 : ENNReal) * smallFailure d :=
  seed_collision_response_of_log_cap κ (by linarith) (4 / 32)
    (seed_collision_response_log_cap h κ hκ)

/-- Steps 03 and 04 consume the already proved trace estimate; this
assembly has no direct admission and does not repeat the trace as a TODO. -/
theorem seed_diagonal_correction_from_steps (h : AdmissibleFamily ε a m γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (offdiagInverseProjection v (diagonalPart (calR v)))
          (C * (d : ℝ) ^ (-1 / 180 : ℝ))} ≤ (3 / 32 : ENNReal) * smallFailure d := by
  have hshare : (1 / 32 + 1 / 32 + 1 / 32 : ENNReal) = 3 / 32 := by
    rw [← ENNReal.add_div, ← ENNReal.add_div]
    norm_num
  simpa only [hshare] using diagonal_correction_of_lift_estimates h (1 / 32) (1 / 32)
    (seed_identity_lift_bound h) (seed_tracefree_lift_bound h)

/-- The three seed leaves imply precisely the original seed graph-defect
obligation. All inverse and window estimates are supplied by proved support. -/
theorem seedGraphDefect_from_steps (h : AdmissibleFamily ε a m γ) :
    SeedGraphDefectObligation ε m γ := by
  intro κ hκ
  exact seed_graph_defect_of_remainders h κ hκ (3 / 32) (4 / 32)
    (by rw [← ENNReal.add_div]; norm_num)
    (seed_diagonal_correction_from_steps h) (step_05_seed_collision_response h κ hκ)

end EllipsoidFitting.Graph.RemainingScaffold.Progress

end

/-! ## `initial_insertion` -/

section

/-!
# Ridge-field probability lemmas

The Gaussian ridge estimates below are retained as independent support.
Step 01 uses the graph proof in `proof.initial_pair_bound`.
-/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open ProperRecursion OriginalEstimatesProof Quantitative CompressedLiftGram
  VerticalLongNormalOccupied MPInsertion.GaussianIBP PhysicalColumnLeverage MPInverse
  RadialCoefficientTransfer

variable {ε : ℝ}

theorem pairRadius_pos {d N Dv : ℕ} {A RH C r : ℝ}
    (hA : 0 ≤ A) (hRH : 0 ≤ RH) (hC : 0 < C) (hr : 0 < r) :
    0 < pairRadius ε d N Dv A RH C r := by
  unfold pairRadius
  apply mul_pos hC
  apply add_pos_of_nonneg_of_pos (rawGraphNoise_nonneg hA)
  apply mul_pos (by linarith only [hRH])
  unfold tailEnvelope
  positivity

/-- Ordinary Markov conversion; all analytic work is in the moment leaf. -/
theorem ridge_failure_le_of_moment {d s N Dv : ℕ} (H : FramedCombination)
    (γ A RH C r : ℝ) (hA : 0 ≤ A) (hRH : 0 ≤ RH) (hC : 0 < C) (hr : 0 < r)
    (hint : Integrable (gatedRidgeMoment H γ RH) (gaussianSample d s))
    (hmom : (∫ v, gatedRidgeMoment H γ RH v ∂gaussianSample d s) ≤
      (pairRadius ε d N Dv A RH C r)^32 / (1024 * (d : ℝ)^2)) :
    gaussianSample d s {v | originalGates H γ RH v ∧
      ¬QFBound (ridgeDerivativeInsertion H v) (pairRadius ε d N Dv A RH C r)} ≤
      ENNReal.ofReal (1/(1024 * (d : ℝ)^2)) := by
  let R := pairRadius ε d N Dv A RH C r
  have hR : 0 < R := pairRadius_pos hA hRH hC hr
  have hnonneg (v : Fin s → Fin d → ℝ) : 0 ≤ gatedRidgeMoment H γ RH v := by
    unfold gatedRidgeMoment
    split <;> positivity
  have hm := (hint.div_const (R^32)).measure_le_integral (s := {v | originalGates H γ RH v ∧ ¬QFBound (ridgeDerivativeInsertion H v) R})
    (Filter.Eventually.of_forall fun v => div_nonneg (hnonneg v) (pow_nonneg hR.le _))
    (fun v (hv : originalGates H γ RH v ∧ ¬QFBound (ridgeDerivativeInsertion H v) R) => by
      have hn : R ≤ ‖ridgeDerivativeInsertion H v‖ := by
        by_contra hh
        exact hv.2 (qfBound_of_symmetric_operatorNorm (ridgeDerivativeInsertion_isSymm H v)
          (le_of_lt (lt_of_not_ge hh)))
      apply (le_div_iff₀ (pow_pos hR _)).mpr
      simpa only [one_mul,gatedRidgeMoment,ite_eq_left hv.1] using
        pow_le_pow_left₀ hR.le hn 32)
  apply hm.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div]
  calc
    _ ≤ (R^32 / (1024 * (d : ℝ)^2)) / R^32 :=
      div_le_div_of_nonneg_right hmom (pow_nonneg hR.le _)
    _ = _ := by field_simp [ne_of_gt hR]

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

end

/-! ## `vertical` -/

section

/-!
# Remaining steps 1–2: vertical comparison

Step02 is proved on the chosen vertical route. The remaining Step01
assembles its five named substeps in progress_initial_insertion. The
positive-spectrum response, finite root-return correction and double-hit
estimate are already proved and are supplied by the assembly below.
Separate bounds suffice; their equivalence to the joined target is not assumed.
-/
open Matrix Polynomial Filter MeasureTheory Topology
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  CompressedLiftGram MPInverse MPInsertion WrapTelescope VerticalLongNormalOccupied
  VerticalLongFiniteCoefficients VerticalLong VerticalLong.SingleHitDefect
variable {ε : ℝ} {a : ℕ} {m : ℕ→ℕ} {γ : ℕ→ℝ}

/-- The actual initial prefix minus the insertion, with both original cutoffs. -/
noncomputable def initialInsertionError {d s : ℕ} (H : FramedCombination)
    (v : Fin s→ Fin d→ℝ) (z : ℝ) (L : ℕ) : Mat d :=
  aeval (offdiagLiftConstraint v) (rawPrimitivePrefixPolynomial z (L+1))
    (sourceDerivativeInitial H v+rootSingleCombinedInitial H v)-
    actualFeatureInsertionLift v z L (evaluateFramed v H)

/-- The exact original step-01 field separates into its inverse limit and
both literal cutoff errors. Both cutoffs have proved probability bounds; the cap-independent
inverse residual is bounded by the initial-pair estimate (`proof.initial_pair_bound`). -/
theorem initialInsertionError_eq_inverse_residual_and_cutoffs {d s : ℕ}
    (H : FramedCombination) (v : Fin s → Fin d → ℝ) (z : ℝ) (L : ℕ) :
    initialInsertionError H v z L = initialInverseResidual H v +
      initialPrefixCutoffError H v z L - insertionCutoffError H v z L :=
  initial_minus_insertion_eq_inverse_residual_and_cutoffs H v z L

open EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion in
/-- STEP 1: match the actual initial prefix to the actual insertion.
Constants are uniform in d,H,N,Dv,A,RH. This spends 2/128 of the failure budget.
Both cutoff probabilities and the full initial-coordinate moment are proved.
The adapter spends 1/256 on each cutoff and leaves 1/128 for the actual inverse
residual. The averaged radial field is proved at 1/256 and the literal used-column
response at 1/512. The remaining 1/512 is the combined source derivative and
true inverse insertion. The graph route bounds them separately and adds their radii.
The original statement, hypotheses, radius and total allowance are unchanged. -/
theorem step_01_initial_insertion (h : AdmissibleFamily ε a m γ)
    (rMax : ℝ := 1) (hRatio : 1/2 < rMax := by norm_num) :
    ∃ κ₀ : ℝ, 1280 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      ∃ C r : ℝ, 0< C ∧ 0< r ∧ r< rMax ∧
        ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
          HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
          (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
          gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
            QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
              (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
            ¬QFBound (initialInsertionError H v (γ d) (mpLongInverseCap κ d N-2))
              (C*(rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A+
                (1+RH)*tailEnvelope r N))} ≤ ENNReal.ofReal (2/(128*(d : ℝ)^2)) := by
  obtain ⟨D, hD, hderiv⟩ := eventually_initialSourceDerivative_receiver_failure_le h
  let C := D + initialTrueInsertionRadiusConstant
  have hC : 0 < C := add_pos hD initialTrueInsertionRadiusConstant_pos
  have hpair : InitialDerivativeInsertionEstimate ε m γ C (1/2) :=
    initialDerivativeInsertionEstimate_of_components hderiv (initialTrueInsertion_estimate h)
  have hmax : max (1/2 : ℝ) (1/16) = 1/2 := by norm_num
  have hhalf : (0 : ℝ) < 1/2 := by norm_num
  have hrad := initialRadialCorrectionEstimate_of_derivativeInsertion h hC hhalf hpair
  rw [hmax] at hrad
  have hinv := initialInverseResidualEstimate_of_initialRadialCorrection h (by positivity) hhalf hrad
  rw [hmax] at hinv
  refine ⟨1280, le_rfl, fun κ hκ => ⟨(C+1+1)+2, 1/2, by positivity, hhalf, hRatio, ?_⟩⟩
  simpa only [hmax, initialInsertionError] using
    initialInsertion_of_initialInverseResidual h hκ (by positivity) hhalf (by norm_num) hinv

/-- Completed identity used to combine steps 1 and 2. -/
theorem principalInitialKernelJoin_eq_initial_add_kernel {d s : ℕ}
    (H : FramedCombination) (v : Fin s→ Fin d→ℝ) (z : ℝ) (L : ℕ) :
    principalInitialKernelJoin H v z L=
      initialInsertionError H v z L+principalKernelResponse H v z (L+2) := by
  unfold principalInitialKernelJoin initialInsertionError
  abel

/-- Assembly of steps 1–2 into the single-hit insertion estimate. -/
theorem singleHitInsertion_from_steps (h : AdmissibleFamily ε a m γ)
    (rMax : ℝ := 1) (hRatio : 1/2 < rMax := by norm_num) :
    SingleHitInsertionObligation ε m γ rMax := by
  obtain ⟨κi,hκi,hi⟩ := step_01_initial_insertion h rMax hRatio
  obtain ⟨κk,hκk,hk⟩ := VerticalLong.SingleHitDefect.principalKernelResponse_bound h rMax hRatio
  refine ⟨max κi κk,hκi.trans (le_max_left _ _),?_⟩
  intro κ hκ
  have hκ1280 : 1280 ≤ κ := hκi.trans ((le_max_left _ _).trans hκ)
  obtain ⟨Ci,ri,hCi,hri,hri1,hi⟩ := hi κ ((le_max_left _ _).trans hκ)
  obtain ⟨Ck,rk,hCk,hrk,hrk1,hk⟩ := hk κ ((le_max_right _ _).trans hκ)
  have hprincipal : PrincipalInsertionEstimate ε m γ κ (Ci+Ck+1)
      (max (max ri rk) (1/16)) := by
    apply principalInsertionEstimate_of_initialKernel h hκ1280 (add_pos hCi hCk)
      (lt_of_lt_of_le hri (le_max_left _ _))
    filter_upwards [hi,hk,h.calibrated,h.aspect_range,
      eventually_longCap_fits_original_source_size κ hκ1280]
      with d hi hk hcal hwindow hcapacity H N Dv A RH hH hA hRH hbudget
    have hcal' : 2*((m d : ℝ)/(d : ℝ)^2)=γ d := by rw [hcal,aspect];ring
    have hT : 2 ≤ mpLongInverseCap κ d N :=
      (hcapacity N Dv hbudget (m d) (γ d) hcal' hwindow.1).1
    have hLT : mpLongInverseCap κ d N-2+2=mpLongInverseCap κ d N := by omega
    let noise := rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A
    let B := noise+(1+RH)*tailEnvelope (max ri rk) N
    let Ri := Ci*(noise+(1+RH)*tailEnvelope ri N)
    let Rk := Ck*(noise+(1+RH)*tailEnvelope rk N)
    let InitialBad : Set (Fin (m d)→ Fin d→ℝ) := {v |
      QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
      ¬QFBound (initialInsertionError H v (γ d) (mpLongInverseCap κ d N-2)) Ri}
    let KernelBad : Set (Fin (m d)→ Fin d→ℝ) := {v |
      QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
      ¬QFBound (principalKernelResponse H v (γ d) (mpLongInverseCap κ d N)) Rk}
    have htail {s : ℝ} (hs : 0 ≤ s) (hle : s ≤ max ri rk) :
        tailEnvelope s N ≤ tailEnvelope (max ri rk) N := by
      unfold tailEnvelope
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hle N) (by positivity)
    have hRi : Ri ≤ Ci*B := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (htail hri.le (le_max_left _ _))
        (by linarith only [hRH] : 0 ≤ 1+RH))) hCi.le
    have hRk : Rk ≤ Ck*B := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (htail hrk.le (le_max_right _ _))
        (by linarith only [hRH] : 0 ≤ 1+RH))) hCk.le
    have hsum : Ri+Rk ≤ (Ci+Ck)*B := by nlinarith only [hRi,hRk]
    have hsub : {v : Fin (m d)→ Fin d→ℝ |
        QFBound (evaluateFramed v H) RH ∧
        QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
          (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
        ¬QFBound (principalInitialKernelJoin H v (γ d) (mpLongInverseCap κ d N-2))
          ((Ci+Ck)*B)} ⊆ InitialBad∪KernelBad := by
      rintro v ⟨hsource,hMP,hbad⟩
      by_cases hinit : QFBound (initialInsertionError H v (γ d) (mpLongInverseCap κ d N-2)) Ri
      · by_cases hker : QFBound (principalKernelResponse H v (γ d) (mpLongInverseCap κ d N)) Rk
        · have he := principalInitialKernelJoin_eq_initial_add_kernel H v (γ d)
            (mpLongInverseCap κ d N-2)
          rw [hLT] at he
          have hh := (hinit.add hker).mono hsum
          rw [←he] at hh
          exact (hbad hh).elim
        · exact Or.inr ⟨hsource,hMP,hker⟩
      · exact Or.inl ⟨hsource,hMP,hinit⟩
    have hi' : gaussianSample d (m d) InitialBad ≤ ENNReal.ofReal (2/(128*(d : ℝ)^2)) :=
      hi H N Dv A RH hH hA hRH hbudget
    have hk' : gaussianSample d (m d) KernelBad ≤ ENNReal.ofReal (2/(128*(d : ℝ)^2)) :=
      hk H N Dv A RH hH hA hRH hbudget
    have hb := (measure_mono (μ:=gaussianSample d (m d)) hsub).trans
      ((measure_union_le InitialBad KernelBad).trans (add_le_add hi' hk'))
    have hc : ENNReal.ofReal (2/(128*(d : ℝ)^2))+ENNReal.ofReal (2/(128*(d : ℝ)^2))=
        ENNReal.ofReal (4/(128*(d : ℝ)^2)) := by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    simpa only [B,hc] using hb
  refine ⟨Ci+Ck+1+1,max (max (max ri rk) (1/16)) (1/16),by positivity,
    lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le hri (le_max_left _ _))
      (le_max_left _ _)) (le_max_left _ _),
    max_lt (max_lt (max_lt hri1 hrk1) (by linarith)) (by linarith),?_⟩
  exact singleHitInsertionEstimate_of_principal h hκ1280 (by positivity)
    (lt_of_lt_of_le (lt_of_lt_of_le hri (le_max_left _ _)) (le_max_left _ _)) hprincipal

end EllipsoidFitting.Graph.RemainingScaffold.Progress

end
