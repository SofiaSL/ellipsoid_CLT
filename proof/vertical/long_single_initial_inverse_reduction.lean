import proof.vertical.long_single_ward
import graph.vertical.geometric_mass_envelope
import proof.vertical.long_single_created
import proof.geometric.word_family_kernel
import proof.vertical.long_single_initial_split_decay
import proof.vertical.long_single_initial_covariance_algebra
import proof.vertical.long_single_initial_root_moment

/-!
# Long single initial inverse reduction

This module collects the following parts, each in its own section:

- `long_single_kernel_budget`
- `long_single_kernel_bound`
- `long_single_principal_reduction`
- `long_single_kernel_reduction`
- `long_single_initial_inverse_reduction`
-/

/-! ## `long_single_kernel_budget` -/

section

open Filter
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof MPInverse VerticalCoarseEnvelope

noncomputable def principalKernelFamilyConstant (κ : ℝ) : ℝ :=
  16808*(10000*max (κ+2) 0+3)^5

theorem principalKernelFamilyConstant_pos (κ : ℝ) : 0 < principalKernelFamilyConstant κ := by
  unfold principalKernelFamilyConstant
  have hh := le_max_right (κ+2) 0
  positivity

/-- All source-size and cap polynomial factors fit inside the unchanged original radius. -/
theorem principalKernel_family_radius_le {κ A : ℝ} {d N Dv q T : ℕ}
    (hd : 1≤ d) (hA : 0≤ A) (hq : 1≤ q) (hDv : Dv≤ T)
    (hcap : (T : ℝ)≤(κ+2)*Real.log d) :
    2101*(T+3 : ℝ)^2*(A*16^Dv*(Dv+T+3 : ℝ)^3)*(d : ℝ)^(-15/32 : ℝ) ≤
      principalKernelFamilyConstant κ*(rawGraphNoise d q N Dv A+tailEnvelope (1/2 : ℝ) N) := by
  have hv : (Dv : ℝ) ≤ T := by exact_mod_cast hDv
  have hW : (Dv+T+3 : ℝ) ≤ 2*(T+3 : ℝ) := by linarith
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ)≤ Dv+T+3) hW 3
  have hb := polylog_sixteen_source_radius_le_original_noise_add_tail
    (N:=N) (Dv:=Dv) (K:=T) (p:=5) hd hA hq hcap (by omega)
  calc
    _ ≤ 2101*(T+3 : ℝ)^2*(A*16^Dv*(2*(T+3 : ℝ))^3)*(d : ℝ)^(-15/32 : ℝ) := by
      gcongr
    _ = 16808*((T+3 : ℝ)^5*(A*16^Dv*(d : ℝ)^(-15/32 : ℝ))) := by ring
    _ ≤ 16808*((10000*max (κ+2) 0+3)^5*
        (rawGraphNoise d q N Dv A+tailEnvelope (1/2 : ℝ) N)) := by gcongr
    _ = _ := by unfold principalKernelFamilyConstant; ring

/-- The single family event fits the remaining 1/128 reserve uniformly at logarithmic caps. -/
theorem eventually_principalKernel_family_failure_le (κ : ℝ) (hκ : 0≤κ) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, (T : ℝ)≤κ*Real.log d →
      (T+3 : ℝ)*(d : ℝ)^(-5 : ℝ)+(d : ℝ)^(-4 : ℝ) ≤
        1/(128*(d : ℝ)^2) := by
  filter_upwards [GeometricWord.eventually_const_le_rpow (128*(κ+4))
      (by norm_num : (0 : ℝ)<2), eventually_ge_atTop (1 : ℕ)] with d hconst hd T hT
  have hd1 : (1 : ℝ)≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ)< d := lt_of_lt_of_le zero_lt_one hd1
  have hlog : Real.log (d : ℝ)≤ d := (Real.log_le_sub_one_of_pos hd0).trans (by linarith)
  have hT3 : (T+3 : ℝ)≤(κ+3)*(d : ℝ) := by
    have ht := mul_le_mul_of_nonneg_left hlog hκ
    nlinarith
  have hmul : (d : ℝ)*(d : ℝ)^(-5 : ℝ)=(d : ℝ)^(-4 : ℝ) := by
    calc
      _ = (d : ℝ)^(1 : ℝ)*(d : ℝ)^(-5 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hd0]; norm_num
  have hconst' : κ+4 ≤ (1/128 : ℝ)*(d : ℝ)^(2 : ℝ) := by linarith
  calc
    _ ≤ ((κ+3)*(d : ℝ))*(d : ℝ)^(-5 : ℝ)+(d : ℝ)^(-4 : ℝ) := by gcongr
    _ = (κ+4)*(d : ℝ)^(-4 : ℝ) := by rw [mul_assoc,hmul]; ring
    _ ≤ ((1/128 : ℝ)*(d : ℝ)^(2 : ℝ))*(d : ℝ)^(-4 : ℝ) := by gcongr
    _ = (1/128 : ℝ)*(d : ℝ)^(-2 : ℝ) := by
      rw [mul_assoc,←Real.rpow_add hd0]
      norm_num
    _ = _ := by
      rw [show (-2 : ℝ)=-(2 : ℝ) from rfl,Real.rpow_neg hd0.le]
      norm_num [Real.rpow_natCast]
      field_simp

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_kernel_bound` -/

section

open Matrix Polynomial Filter MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  CompressedLiftGram MPInverse MPInsertion WrapTelescope MPInsertion.GaussianIBP
  VerticalLongFiniteCoefficients HorizontalSpaceSupport PatternExpansion GeometricWord GeometricWord.BranchWeighted
variable {d m : ℕ}

theorem principalSignedCreatedKernel_zero (v : Fin m→ Fin d→ℝ) (T : ℕ) :
    principalSignedCreatedKernel 0 v T=0 := by
  simp [principalSignedCreatedKernel,finiteSignedActualStemPolynomial,stemSourcePolynomial]

/-- The literal finite signed actual source has a uniform kernel bound at the original cap. -/
theorem eventually_principalSignedCreatedKernel_failure_le (κ : ℝ) (hκ : 1280≤κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      HorizontalBudget H Dv A → 0≤ A → 1≤ q →
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      ∀ m : ℕ, (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4≤γ → γ≤3/4 →
      gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (principalSignedCreatedKernel H v (mpLongInverseCap κ d N))
          (principalKernelFamilyConstant κ*(rawGraphNoise d q N Dv A+tailEnvelope (1/2 : ℝ) N))} ≤
        ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
  let F : ℝ := ((12^7*Nat.factorial 8^5 : ℕ) : ℝ)
  have hF : 0≤ F := Nat.cast_nonneg _
  filter_upwards [eventually_freeFamily_kernel_failure_le_of_base_weights
      8 6 9 (3*κ+7) 3 createdMassConstant F (κ+2) hF,
    eventually_principalKernel_family_failure_le (κ+2) (by linarith),
    tendsto_log_dimension.eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (1 : ℕ)]
    with d hfamily hfail hlog hd H N Dv q A γ hH hA hq hbudget m hcal hγ hγ1
  let T := mpLongInverseCap κ d N
  let S : ℝ := A*16^Dv*(Dv+T+3 : ℝ)^3
  let R : ℝ := principalKernelFamilyConstant κ*(rawGraphNoise d q N Dv A+tailEnvelope (1/2 : ℝ) N)
  have hd1 : (1 : ℝ)≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ)< d := lt_of_lt_of_le zero_lt_one hd1
  have hR0 : 0≤ R := by
    dsimp [R,rawGraphNoise,coefficientMomentFactor,rawCoefficientBudget,tailEnvelope]
    exact mul_nonneg (principalKernelFamilyConstant_pos κ).le (by positivity)
  by_cases hAz : A=0
  · have hHz : H=0 := eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    apply le_trans (measure_mono (t:=∅) ?_) (by simp)
    rintro v ⟨hW,hbad⟩
    exact (hbad (by rw [hHz,principalSignedCreatedKernel_zero]; exact QFBound.zero hR0)).elim
  have hA0 : 0< A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hS : 0< S := by dsimp [S]; positivity
  have hgrammar := horizontalSpace_support hH.1
  have hrow : ∀ τ∈H.support, τ.DegreeFourRows :=
    fun τ hτ => InitialWrapHermite.degreeFourRows_of_horizontalShape (hgrammar τ hτ)
  have hcol : ∀ τ∈H.support, τ.RegularColumns :=
    fun τ hτ => InitialRootedWick.horizontal_source_regularColumns (hgrammar τ hτ)
  have hcap : (T : ℝ)≤(κ+2)*Real.log d :=
    mpLongInverseCap_le_log_multiple_of_budget (by linarith) hlog hbudget
  have hceil : κ*Real.log (d : ℝ)≤(T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast
      (le_max_right N (Nat.ceil (κ*Real.log (d : ℝ)))))
  have h8 : 8*Real.log (d : ℝ)≤(T : ℝ) := by nlinarith
  have hDvlog : (Dv : ℝ)≤ Real.log (d : ℝ) := by
    dsimp [rawVertexBudget] at hbudget
    push_cast at hbudget
    nlinarith [Nat.cast_nonneg N (α:=ℝ)]
  have hDvT : Dv≤ T := by
    exact_mod_cast (show (Dv : ℝ)≤ T by nlinarith)
  have hmeta := signedCreatedFrame_metadata H hgrammar T Dv hH.2.1
  have hsize (p : SignedCreatedIndex H T) :
      (((signedCreatedFrame H T p).squares+((signedCreatedFrame H T p).interior+2) : ℕ) : ℝ) ≤
        (3*κ+7)*Real.log d+3 := by
    have hh : (((signedCreatedFrame H T p).toShape.squares+
        (signedCreatedFrame H T p).toShape.circles : ℕ) : ℝ) ≤ (Dv+3*T+3 : ℕ) :=
      Nat.cast_le.mpr (hmeta p).2.2.2
    push_cast at hh
    change (((signedCreatedFrame H T p).toShape.squares+
      (signedCreatedFrame H T p).toShape.circles : ℕ) : ℝ) ≤ _
    push_cast
    nlinarith
  have hmass := signedCreated_mass_le H Dv T A hH hA hd1
    ((div_eq_iff (ne_of_gt (sq_pos_of_pos hd0))).mp hcal) (by linarith) (by linarith)
  have hfam := hfamily m γ hcal hγ hγ1 T h8 hcap
    (signedCreatedFrame H T) (signedCreatedTraversal H hgrammar T)
    (signedCreatedWeights H hgrammar T) (signedCreatedCoefficient H T d m)
    (signedCreatedFactor H T) S hS (fun p => (hmeta p).1)
    (signedCreatedFrame_free H T (fun τ hτ j => FramedShape.admissible_stem j
      (ProperHorizontalShape.admissible (hgrammar τ hτ))) hcol)
    (fun p π b hv hnd => signedCreatedFrame_all_pattern_admissible H hgrammar T p 0 π b hv hnd)
    (fun p k π b hv hnd => signedCreatedFrame_all_pattern_admissible H hgrammar T p (k+1) π b hv hnd)
    (fun p => (hmeta p).2.1) (fun p => (hmeta p).2.2.1) hsize
    (fun p => signedCreatedWeights_factor_le H hgrammar T p)
    (signedCreatedTraversal_roots_card_le H hgrammar T)
    (fun p => by unfold signedCreatedFactor; positivity)
    (by simpa only [S,neg_div] using hmass)
  have hid (v : Fin m→ Fin d→ℝ) :
      principalSignedCreatedKernel H v T =
        familyWrap v (signedCreatedFrame H T) (signedCreatedCoefficient H T d m) 0-
          offdiagInverseProjection v
            (familyWrap v (signedCreatedFrame H T) (signedCreatedCoefficient H T d m) 0) := by
    rw [familyWrap_signedCreated_eq_actual H T hrow hcol]
    rfl
  have hradius : 2101*(T+3 : ℝ)^2*(S*(d : ℝ)^(-15/32 : ℝ))≤ R := by
    simpa only [S,R,mul_assoc] using principalKernel_family_radius_le hd hA hq hDvT hcap
  apply (measure_mono (μ:=gaussianSample d m) ?_).trans
    (hfam.trans (ENNReal.ofReal_le_ofReal (hfail T hcap)))
  rintro v ⟨hW,hbad⟩
  refine ⟨hW,fun hv => hbad ?_⟩
  rw [hid]
  exact hv.mono hradius

/-- Step 02, with its original quantifiers, event gates, radius and failure budget. -/
theorem principalKernelResponse_bound {ε : ℝ} {a : ℕ} {m : ℕ→ℕ} {γ : ℕ→ℝ}
    (h : AdmissibleFamily ε a m γ) (rMax : ℝ := 1) (hRatio : 1/2 < rMax := by norm_num) :
    ∃ κ₀ : ℝ, 1280 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      ∃ C r : ℝ, 0< C ∧ 0< r ∧ r< rMax ∧
        ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
          HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
          (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
          gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
            QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
              (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
            ¬QFBound (principalKernelResponse H v (γ d) (mpLongInverseCap κ d N))
              (C*(rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A+
                (1+RH)*tailEnvelope r N))} ≤ ENNReal.ofReal (2/(128*(d : ℝ)^2)) := by
  apply principalKernel_exists_of_signedCreatedKernel h rMax (by linarith)
  refine ⟨1280,le_rfl,?_⟩
  intro κ hκ
  refine ⟨principalKernelFamilyConstant κ,1/2,principalKernelFamilyConstant_pos κ,
    by norm_num,hRatio,?_⟩
  filter_upwards [eventually_principalSignedCreatedKernel_failure_le κ hκ,
    h.calibrated,h.aspect_range,eventually_sharpenedTraceOrder ε]
    with d hmain hcal hwindow horder H N Dv A RH hH hA hRH hbudget
  have hratio : (m d : ℝ)/(d : ℝ)^2=γ d/2 := by rw [hcal,aspect]; ring
  have hq : 1 ≤ sharpenedTraceOrder ε d := by have hh := horder.2.1; omega
  apply (measure_mono (μ:=gaussianSample d (m d)) ?_).trans
    (hmain H N Dv (sharpenedTraceOrder ε d) A (γ d) hH hA hq hbudget
      (m d) hratio hwindow.1 hwindow.2)
  rintro v ⟨hinput,hW,hbad⟩
  refine ⟨hW,fun hv => hbad (hv.mono ?_)⟩
  apply mul_le_mul_of_nonneg_left _ (principalKernelFamilyConstant_pos κ).le
  apply add_le_add le_rfl
  exact le_mul_of_one_le_left (by unfold tailEnvelope; positivity) (by linarith only [hRH])

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_principal_reduction` -/

section

open Matrix Polynomial Filter MeasureTheory Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  CompressedLiftGram MPInverse MPInsertion VerticalInverse GramRankOne
  HorizontalSpaceSupport SourceSchurBudget VerticalRawEvaluation
  VerticalLongFiniteCoefficients VerticalRootPairGramWick.FreeInterval
  VerticalLongNormalOccupied MPInsertion.GaussianIBP InitialRootedWick WrapTelescope

/-- The principal part of the original joined field, retaining its common
initial derivative prefix, actual signed stem response, and actual insertion. -/
noncomputable def principalInsertionJoin {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : Mat d :=
  aeval (offdiagLiftConstraint v) (rawPrimitivePrefixPolynomial γ (L+1))
    (sourceDerivativeInitial H v+rootSingleCombinedInitial H v)+
    principalCreatedResponse H v γ (L+2)-
    actualFeatureInsertionLift v γ L (evaluateFramed v H)

/-- Optional sufficient principal estimate. The proved centered finite
defect uses the other 1/128 of the original joined 6/128 reserve. The central
scaffold still asks for the joined estimate and does not require this split. -/
def PrincipalInsertionEstimate (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ) (κ C r : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
    HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
    (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
    gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v - (1+γ d) • (1 : Mat (m d)))
        (2 * Real.sqrt (γ d) * (1001/1000 : ℝ)) ∧
      ¬ QFBound (principalInsertionJoin H v (γ d) (mpLongInverseCap κ d N-2))
        (C * (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A +
          (1+RH) * tailEnvelope r N))} ≤ ENNReal.ofReal (5 / (128 * (d : ℝ)^2))

/-- A principal comparison now suffices: the complete finite correction is
bounded internally, at the unchanged original source and spectral gates. -/
theorem singleHitInsertionEstimate_of_principal
    {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) {κ Cs rs : ℝ} (hκ : 1280 ≤ κ)
    (hCs : 0 < Cs) (hrs : 0 < rs)
    (hprincipal : PrincipalInsertionEstimate ε m γ κ Cs rs) :
    SingleHitInsertionEstimate ε m γ κ (Cs+1) (max rs (1/16)) := by
  filter_upwards [hprincipal,
    centeredFiniteDefectResponse_failure_of_admissible h κ (by linarith only [hκ]),
    h.calibrated, h.aspect_range, eventually_longCap_fits_original_source_size κ hκ,
    eventually_ge_atTop (1 : ℕ)]
    with d hprincipal hdefect hcal hwindow hcapacity hd H N Dv A RH hH hA hRH hbudget
  have hcal' : 2 * ((m d : ℝ)/(d : ℝ)^2) = γ d := by
    rw [hcal, aspect]
    ring
  have hT : 2 ≤ mpLongInverseCap κ d N :=
    (hcapacity N Dv hbudget (m d) (γ d) hcal' hwindow.1).1
  have hLT : mpLongInverseCap κ d N-2+2 = mpLongInverseCap κ d N := by omega
  let noise := rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A
  let B := noise + (1+RH) * tailEnvelope (max rs (1/16)) N
  let Rs := Cs * (noise + (1+RH) * tailEnvelope rs N)
  let Rd := noise + (1+RH) * tailEnvelope (1/16) N
  let PrincipalBad : Set (Fin (m d) → Fin d → ℝ) := {v |
    QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v - (1+γ d) • (1 : Mat (m d)))
      (2 * Real.sqrt (γ d) * (1001/1000 : ℝ)) ∧
    ¬ QFBound (principalInsertionJoin H v (γ d) (mpLongInverseCap κ d N-2)) Rs}
  let DefectBad : Set (Fin (m d) → Fin d → ℝ) := {v |
    QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v - (1+γ d) • (1 : Mat (m d)))
      (2 * Real.sqrt (γ d) * (1001/1000 : ℝ)) ∧
    ¬ QFBound (centeredFiniteDefectResponse H v (γ d) (mpLongInverseCap κ d N)) Rd}
  have htail_mono {r : ℝ} (hr : 0 ≤ r) (hrr : r ≤ max rs (1/16)) :
      tailEnvelope r N ≤ tailEnvelope (max rs (1/16)) N := by
    unfold tailEnvelope
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrr N) (by positivity)
  have hRs : Rs ≤ Cs * B := mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (htail_mono hrs.le (le_max_left _ _)) (by linarith only [hRH] : 0 ≤ 1+RH))) hCs.le
  have hRd : Rd ≤ B := add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (htail_mono (by norm_num) (le_max_right _ _)) (by linarith only [hRH] : 0 ≤ 1+RH))
  have hradius : Rs+Rd ≤ (Cs+1)*B := by
    calc
      _ ≤ Cs*B+B := add_le_add hRs hRd
      _ = _ := by ring
  have hsub : {v : Fin (m d) → Fin d → ℝ |
      QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v - (1+γ d) • (1 : Mat (m d)))
        (2 * Real.sqrt (γ d) * (1001/1000 : ℝ)) ∧
      ¬ QFBound (singleInsertionJoin H v (γ d) (mpLongInverseCap κ d N-2))
        ((Cs+1)*B)} ⊆ PrincipalBad ∪ DefectBad := by
    rintro v ⟨hinput, hMP, hbad⟩
    by_cases hs : QFBound
        (principalInsertionJoin H v (γ d) (mpLongInverseCap κ d N-2)) Rs
    · by_cases hd : QFBound
          (centeredFiniteDefectResponse H v (γ d) (mpLongInverseCap κ d N)) Rd
      · have he := singleInsertionJoin_eq_principal_created_join_add_centered_defect H
          (fun τ hτ => InitialWrapHermite.degreeFourRows_of_horizontalShape (horizontalSpace_support hH.1 τ hτ))
          (fun τ hτ => horizontal_source_regularColumns (horizontalSpace_support hH.1 τ hτ))
          v (γ d) (mpLongInverseCap κ d N-2)
        change singleInsertionJoin H v (γ d) (mpLongInverseCap κ d N-2)=
          principalInsertionJoin H v (γ d) (mpLongInverseCap κ d N-2)+
          centeredFiniteDefectResponse H v (γ d) (mpLongInverseCap κ d N-2+2) at he
        rw [hLT] at he
        have hgood := hs.add hd
        rw [← he] at hgood
        exact (hbad (hgood.mono hradius)).elim
      · exact Or.inr ⟨hinput, hMP, hd⟩
    · exact Or.inl ⟨hinput, hMP, hs⟩
  have hs : gaussianSample d (m d) PrincipalBad ≤ ENNReal.ofReal (5/(128*(d : ℝ)^2)) :=
    hprincipal H N Dv A RH hH hA hRH hbudget
  have hd' : gaussianSample d (m d) DefectBad ≤ ENNReal.ofReal (1/(128*(d : ℝ)^2)) :=
    hdefect H N Dv A RH hH hA hRH hbudget
  have hbound := (measure_mono (μ := gaussianSample d (m d)) hsub).trans
    ((measure_union_le PrincipalBad DefectBad).trans (add_le_add hs hd'))
  have hcost : ENNReal.ofReal (5/(128*(d : ℝ)^2)) +
      ENNReal.ofReal (1/(128*(d : ℝ)^2)) = ENNReal.ofReal (6/(128*(d : ℝ)^2)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    field_simp [hd0]
    ring
  simpa only [B, hcost] using hbound

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_kernel_reduction` -/

section

open Matrix Polynomial Filter MeasureTheory Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  CompressedLiftGram MPInverse MPInsertion WrapTelescope
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients MPInsertion.GaussianIBP

/-- The remaining literal comparison after the positive-spectrum part of
the actual principal response has been bounded. The initial prefix and
feature insertion retain their original arguments and cutoffs. -/
noncomputable def principalInitialKernelJoin {d m : ℕ} (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ) (L : ℕ) : Mat d :=
  aeval (offdiagLiftConstraint v) (rawPrimitivePrefixPolynomial γ (L+1))
    (sourceDerivativeInitial H v+rootSingleCombinedInitial H v)+
    principalKernelResponse H v γ (L+2)-
    actualFeatureInsertionLift v γ L (evaluateFramed v H)

/-- The removed term is exactly the actual positive-spectrum response. -/
theorem principalInsertionJoin_eq_initialKernel_add_image {d m : ℕ}
    (H : FramedCombination) (v : Fin m→ Fin d→ℝ)
    (hG : IsUnit (offdiagGram v).det) (γ : ℝ) (L : ℕ) :
    principalInsertionJoin H v γ L=principalInitialKernelJoin H v γ L+
      principalImageResponse H v γ (L+2) := by
  rw [principalInsertionJoin,principalInitialKernelJoin,
    principalCreatedResponse_eq_kernel_add_image H v hG γ (L+2)]
  abel

/-- The remaining join separates into one literal sample-coordinate
comparison in the constraint image and the actual principal kernel term. -/
theorem principalInitialKernelJoin_eq_lift_add_kernel {d m : ℕ}
    (H : FramedCombination) (v : Fin m→ Fin d→ℝ) (γ : ℝ) (L : ℕ) :
    principalInitialKernelJoin H v γ L=
      offdiagLift v (((aeval (offdiagGram v) (rawPrimitivePrefixPolynomial γ (L+1)))*ᵥ
        (sourceDerivativeInitialCoordinates H v+rootSingleCombinedInitialCoordinates H v))-
        (matrixInsertion (offdiagGram v) (mpInversePolynomial γ L)
          (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ))*ᵥ
            constraintMap v (evaluateFramed v H))+
      principalKernelResponse H v γ (L+2) := by
  rw [principalInitialKernelJoin,initialJointPrefix_eq_offdiagLift,
    actualFeatureInsertionLift,map_sub]
  abel

/-- The remaining comparison can equivalently be stated using the one
finite signed actual stem sum and its exact terminal correction. -/
theorem principalInitialKernelJoin_eq_collapsed_signed_stem {d m : ℕ}
    (H : FramedCombination) (v : Fin m→ Fin d→ℝ) (γ : ℝ) (hγ : γ≠1) (L : ℕ) :
    principalInitialKernelJoin H v γ L=
      aeval (offdiagLiftConstraint v) (rawPrimitivePrefixPolynomial γ (L+1))
        (sourceDerivativeInitial H v+rootSingleCombinedInitial H v)+
      ((1/(1-γ)) • (((LinearMap.id : Mat d→ₗ[ℝ] Mat d)-constraintImage v)
        (MPInsertion.GaussianIBP.evalPolyMatrix (fun rc=>v rc.1 rc.2)
          (jointCreatedOperator (-finiteSignedActualStemPolynomial H (L+2)))))+
      (γ/(1-γ)^2) • ((-1 : ℝ)^(L+2) •
        (principalCreatedSource H v (L+2)-constraintImage v (principalCreatedSource H v (L+2)))))-
      actualFeatureInsertionLift v γ L (evaluateFramed v H) := by
  rw [principalInitialKernelJoin,principalKernelResponse_eq_collapsed_signed_stem H v γ hγ]

/-- The proved image bound spends 1/128. An original-gated 4/128 bound on
the remaining initial/kernel/insertion join therefore yields the existing
5/128 principal estimate, without introducing a new central obligation. -/
theorem principalInsertionEstimate_of_initialKernel
    {ε : ℝ} {a : ℕ} {m : ℕ→ℕ} {γ : ℕ→ℝ}
    (h : AdmissibleFamily ε a m γ) {κ C r : ℝ} (hκ : 1280 ≤ κ)
    (hC : 0< C) (hr : 0< r)
    (hinitial : ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
        QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
          (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
        ¬QFBound (principalInitialKernelJoin H v (γ d) (mpLongInverseCap κ d N-2))
          (C*(rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A+
            (1+RH)*tailEnvelope r N))} ≤ ENNReal.ofReal (4/(128*(d : ℝ)^2))) :
    PrincipalInsertionEstimate ε m γ κ (C+1) (max r (1/16)) := by
  filter_upwards [hinitial,eventually_principalImageResponse_failure_le κ hκ,
    h.calibrated,h.aspect_range,eventually_longCap_fits_original_source_size κ hκ,
    eventually_sharpenedTraceOrder ε,eventually_ge_atTop (1 : ℕ)]
    with d hinitial himage hcal hwindow hcapacity horder hd H N Dv A RH hH hA hRH hbudget
  have hcal' : 2*((m d : ℝ)/(d : ℝ)^2)=γ d := by
    rw [hcal,aspect]
    ring
  have hratio : (m d : ℝ)/(d : ℝ)^2=γ d/2 := by linarith only [hcal']
  have hq : 1 ≤ sharpenedTraceOrder ε d := by have hh := horder.2.1;omega
  have hT : 2 ≤ mpLongInverseCap κ d N :=
    (hcapacity N Dv hbudget (m d) (γ d) hcal' hwindow.1).1
  have hLT : mpLongInverseCap κ d N-2+2=mpLongInverseCap κ d N := by omega
  let noise := rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A
  let B := noise+(1+RH)*tailEnvelope (max r (1/16)) N
  let Ri := C*(noise+(1+RH)*tailEnvelope r N)
  let Rp := noise+tailEnvelope (1/16) N
  let InitialBad : Set (Fin (m d)→ Fin d→ℝ) := {v |
    QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
      (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
    ¬QFBound (principalInitialKernelJoin H v (γ d) (mpLongInverseCap κ d N-2)) Ri}
  let ImageBad : Set (Fin (m d)→ Fin d→ℝ) := {v |
    QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
      (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
    ¬QFBound (principalImageResponse H v (γ d) (mpLongInverseCap κ d N)) Rp}
  have htail_mono {s : ℝ} (hs : 0  ≤  s) (hsr : s  ≤  max r (1/16)) :
      tailEnvelope s N ≤ tailEnvelope (max r (1/16)) N := by
    unfold tailEnvelope
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsr N) (by positivity)
  have hRi : Ri ≤ C*B := mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (htail_mono hr.le (le_max_left _ _)) (by linarith only [hRH] : 0 ≤ 1+RH))) hC.le
  have hRp : Rp ≤ B := by
    apply add_le_add le_rfl
    apply (htail_mono (by norm_num) (le_max_right _ _)).trans
    exact le_mul_of_one_le_left (by unfold tailEnvelope;positivity) (by linarith only [hRH])
  have hradius : Ri+Rp ≤ (C+1)*B := by
    calc
      _  ≤  C*B+B := add_le_add hRi hRp
      _ = _ := by ring
  have hsub : {v : Fin (m d)→ Fin d→ℝ |
      QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
      ¬QFBound (principalInsertionJoin H v (γ d) (mpLongInverseCap κ d N-2))
        ((C+1)*B)} ⊆ InitialBad ∪ ImageBad := by
    rintro v ⟨hinput,hMP,hbad⟩
    by_cases hi : QFBound
        (principalInitialKernelJoin H v (γ d) (mpLongInverseCap κ d N-2)) Ri
    · by_cases hp : QFBound
          (principalImageResponse H v (γ d) (mpLongInverseCap κ d N)) Rp
      · have he := principalInsertionJoin_eq_initialKernel_add_image H v
          (isUnit_det_of_mp_window hwindow.1 hwindow.2 hMP) (γ d) (mpLongInverseCap κ d N-2)
        rw [hLT] at he
        have hgood := hi.add hp
        rw [←he] at hgood
        exact (hbad (hgood.mono hradius)).elim
      · exact Or.inr ⟨hMP,hp⟩
    · exact Or.inl ⟨hinput,hMP,hi⟩
  have hi : gaussianSample d (m d) InitialBad ≤ ENNReal.ofReal (4/(128*(d : ℝ)^2)) :=
    hinitial H N Dv A RH hH hA hRH hbudget
  have hp : gaussianSample d (m d) ImageBad ≤ ENNReal.ofReal (1/(128*(d : ℝ)^2)) :=
    himage H N Dv (sharpenedTraceOrder ε d) A (γ d) hH hA hq hbudget
      (m d) hratio hwindow.1 hwindow.2
  have hbound := (measure_mono (μ:=gaussianSample d (m d)) hsub).trans
    ((measure_union_le InitialBad ImageBad).trans (add_le_add hi hp))
  have hcost : ENNReal.ofReal (4/(128*(d : ℝ)^2))+
      ENNReal.ofReal (1/(128*(d : ℝ)^2))=ENNReal.ofReal (5/(128*(d : ℝ)^2)) := by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  simpa only [B,hcost] using hbound

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_initial_inverse_reduction` -/

section

open Matrix Polynomial Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof HorizontalMPEvolution CompressedLiftGram
  MPInverse MPInsertion WrapTelescope VerticalInverse GramRankOne
variable {d m : ℕ}

/-- The common finite prefix is an inverse plus the three literal adjacent
inverse errors. No zero-mode identity is asserted for the physical receiver. -/
theorem rawPrimitivePrefix_sub_inverse_eq_adjacent_errors (G : Mat m)
    (γ : ℝ) (hγ : γ ≠ 1) (L : ℕ) (hL : 1 ≤ L) :
    aeval G (rawPrimitivePrefixPolynomial γ (L+1))-G⁻¹=
      (1/(1-γ)^2) • ((aeval G (mpInversePolynomial γ (L+1))-G⁻¹)-
        (2*γ) • (aeval G (mpInversePolynomial γ L)-G⁻¹)+
        γ^2 • (aeval G (mpInversePolynomial γ (L-1))-G⁻¹)) := by
  have hp := sum_rawMPPrimitivePolynomial_range_eq_adjacent_inverse γ hγ (L+2) (by omega)
  have h1 : L+2-1=L+1 := by omega
  have h2 : L+2-2=L := by omega
  have h3 : L+2-3=L-1 := by omega
  have he : rawPrimitivePrefixPolynomial γ (L+1)=
      (1/(1-γ)^2) • (mpInversePolynomial γ (L+1)-
        (2*γ) • mpInversePolynomial γ L+γ^2 • mpInversePolynomial γ (L-1)) := by
    simpa only [rawPrimitivePrefixPolynomial,h1,h2,h3] using hp
  have hc : (1/(1-γ)^2)*(1-2*γ+γ^2)=1 := by
    have hn : 1-γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
    field_simp
    <;> ring
  rw [he]
  simp only [map_smul,map_add,map_sub]
  have hsplit : (1/(1-γ)^2) • ((aeval G (mpInversePolynomial γ (L+1))-G⁻¹)-
      (2*γ) • (aeval G (mpInversePolynomial γ L)-G⁻¹)+
      γ^2 • (aeval G (mpInversePolynomial γ (L-1))-G⁻¹))=
      (1/(1-γ)^2) • (aeval G (mpInversePolynomial γ (L+1))-
        (2*γ) • aeval G (mpInversePolynomial γ L)+
        γ^2 • aeval G (mpInversePolynomial γ (L-1)))-
      ((1/(1-γ)^2)*(1-2*γ+γ^2)) • G⁻¹ := by module
  rw [hsplit,hc,one_smul]

/-- The literal prefix has the same cubic geometric error allowance as the
noncommuting insertion. Only the original sample MP window is used. -/
theorem norm_rawPrimitivePrefix_sub_inverse_le_of_mp_window {G : Mat m} {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (L : ℕ) (hL : 1 ≤ L) :
    ‖aeval G (rawPrimitivePrefixPolynomial γ (L+1))-G⁻¹‖ ≤
      50000*(L+2 : ℝ)^3*(15/16 : ℝ)^L := by
  let B : ℝ := 400*(L+3 : ℝ)*(15/16 : ℝ)^L
  have hB : 0 ≤ B := by positivity
  have herr (j : ℕ) (hj : L-1 ≤ j) (hj' : j ≤ L+1) :
      ‖aeval G (mpInversePolynomial γ j)-G⁻¹‖ ≤ B := by
    have hpow : (15/16 : ℝ)^j ≤ (15/16 : ℝ)^(L-1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    have hfactor : (15/16 : ℝ)^(L-1) ≤ 2*(15/16 : ℝ)^L := by
      have hp : (15/16 : ℝ)^L=(15/16 : ℝ)^(L-1)*(15/16) := by
        rw [←pow_succ, Nat.sub_add_cancel hL]
      rw [hp]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 15/16) (L-1)]
    have hjR : (j+2 : ℝ) ≤ L+3 := by exact_mod_cast (by omega : j+2 ≤ L+3)
    have h := (mpInversePolynomial_matrix_error hγ hγ1 hG j).2
    push_cast at h
    apply h.trans
    calc
      _ ≤ 200*(L+3 : ℝ)*(2*(15/16 : ℝ)^L) := by gcongr; exact hpow.trans hfactor
      _ = B := by dsimp only [B];ring
  have h0 := herr L (by omega) (by omega)
  have h1 := herr (L+1) (by omega) (by omega)
  have hm := herr (L-1) (by omega) (by omega)
  have hc : ‖1/(1-γ)^2‖ ≤ (16 : ℝ) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0<1-γ))).mpr
    nlinarith [sq_nonneg (γ-3/4)]
  have htwo : ‖2*γ‖ ≤ (2 : ℝ) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)];linarith
  have hsq : ‖γ^2‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];nlinarith
  rw [rawPrimitivePrefix_sub_inverse_eq_adjacent_errors G γ (by linarith) L hL,norm_smul]
  have hi : ‖(aeval G (mpInversePolynomial γ (L+1))-G⁻¹)-
      (2*γ) • (aeval G (mpInversePolynomial γ L)-G⁻¹)+
      γ^2 • (aeval G (mpInversePolynomial γ (L-1))-G⁻¹)‖ ≤ 4*B := by
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) le_rfl).trans
    simp only [norm_smul]
    have ht := mul_le_mul htwo h0 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    have hs := mul_le_mul hsq hm (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  apply (mul_le_mul hc hi (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 16)).trans
  dsimp only [B]
  have hcubic : 25600*(L+3 : ℝ) ≤ 50000*(L+2 : ℝ)^3 := by
    have hLn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith [sq_nonneg (L : ℝ), pow_nonneg hLn 3]
  calc
    _ = (25600*(L+3 : ℝ))*(15/16 : ℝ)^L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcubic (by positivity)

/-- At the original cap minus two, the initial-prefix matrix error is
dimension-small uniformly in the baseline cutoff. -/
theorem eventually_rawPrimitivePrefix_sub_inverse_le (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m N : ℕ) (G : Mat m) (γ : ℝ),
      1/4 ≤ γ → γ ≤ 3/4 →
      QFBound (G-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖aeval G (rawPrimitivePrefixPolynomial γ (mpLongInverseCap κ d N-2+1))-G⁻¹‖ ≤
        (d : ℝ)^(-10 : ℝ) := by
  filter_upwards [eventually_mpInsertion_cubic_tail_sub_two_le κ hκ,
    Quantitative.tendsto_log_dimension.eventually_ge_atTop (1 : ℝ)]
    with d htail hlog m N G γ hγ hγ1 hG
  have hTceil : κ*Real.log (d : ℝ) ≤ (mpLongInverseCap κ d N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right N (Nat.ceil (κ*Real.log (d : ℝ)))))
  have hTreal : (3 : ℝ) ≤ mpLongInverseCap κ d N := by nlinarith only [hTceil,hlog,hκ]
  have hT : 3 ≤ mpLongInverseCap κ d N := by exact_mod_cast hTreal
  apply (norm_rawPrimitivePrefix_sub_inverse_le_of_mp_window hγ hγ1 hG _ (by omega)).trans
  simpa only [Nat.cast_add,Nat.cast_ofNat] using htail N

/-- The actual two initial coordinate vectors, retaining the signed source. -/
noncomputable def initialJointCoordinates (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  sourceDerivativeInitialCoordinates H v+rootSingleCombinedInitialCoordinates H v

/-- The sole cap-independent cancellation left after replacing the two
finite spectral polynomials by their true-inverse limits. -/
noncomputable def initialInverseResidual (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  offdiagLift v ((offdiagGram v)⁻¹*ᵥ(initialJointCoordinates H v+
    (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)*ᵥ
      ((offdiagGram v)⁻¹*ᵥconstraintMap v (evaluateFramed v H))))

noncomputable def initialPrefixCutoffError (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : Mat d :=
  offdiagLift v ((aeval (offdiagGram v) (rawPrimitivePrefixPolynomial γ (L+1))-
    (offdiagGram v)⁻¹)*ᵥinitialJointCoordinates H v)

noncomputable def insertionCutoffError (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : Mat d :=
  offdiagLift v (actualFeatureInsertionRemainder v γ L*ᵥ
    constraintMap v (evaluateFramed v H))

/-- Exact reduction of the actual original finite fields. Both cutoffs
remain literal; only the displayed inverse residual needs cancellation. -/
theorem initial_minus_insertion_eq_inverse_residual_and_cutoffs
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    aeval (offdiagLiftConstraint v) (rawPrimitivePrefixPolynomial γ (L+1))
      (sourceDerivativeInitial H v+rootSingleCombinedInitial H v)-
      actualFeatureInsertionLift v γ L (evaluateFramed v H)=
        initialInverseResidual H v+initialPrefixCutoffError H v γ L-
          insertionCutoffError H v γ L := by
  rw [initialJointPrefix_eq_offdiagLift]
  simp only [initialInverseResidual,initialPrefixCutoffError,insertionCutoffError,
    actualFeatureInsertionLift,actualFeatureInsertionRemainder,initialJointCoordinates,
    Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mul_assoc,map_add,map_sub]
  abel

/-- Prefix truncation is small in physical Frobenius energy with the
actual initial-coordinate energy left explicit. -/
theorem eventually_initialPrefixCutoffError_frob_le (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m N : ℕ) (H : FramedCombination)
      (v : Fin m → Fin d → ℝ) (γ : ℝ),
      1/4 ≤ γ → γ ≤ 3/4 →
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      let E := initialPrefixCutoffError H v γ (mpLongInverseCap κ d N-2)
      frobInner E E ≤ 4*((d : ℝ)^(-10 : ℝ))^2*
        (initialJointCoordinates H v ⬝ᵥinitialJointCoordinates H v) := by
  filter_upwards [eventually_rawPrimitivePrefix_sub_inverse_le κ hκ]
    with d herr m N H v γ hγ hγ1 hG
  dsimp only [initialPrefixCutoffError]
  apply (offdiagLift_mulVec_frob_le_of_mp_window v hγ hγ1 hG _ _).trans
  apply mul_le_mul_of_nonneg_right _ (by simpa using
    (dotProduct_star_self_nonneg (initialJointCoordinates H v)))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (herr m N _ γ hγ hγ1 hG) 2) (by norm_num)

/-- The true inverse-sandwich insertion cutoff error is negligible on the
original source gate. This is uniform in every source and baseline cutoff. -/
theorem eventually_insertionCutoffError_qfBound (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m N : ℕ) (H : FramedCombination)
      (v : Fin m → Fin d → ℝ) (γ R : ℝ),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4 ≤ γ → γ ≤ 3/4 →
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖H2Covariance.h2Gram v‖ ≤ 2 → 0 ≤ R → QFBound (evaluateFramed v H) R →
      QFBound (insertionCutoffError H v γ (mpLongInverseCap κ d N-2))
        (8*R/(d : ℝ)^6) := by
  filter_upwards [eventually_actualFeatureInsertionRemainder_sub_two_le_inv_dimension_tenth κ hκ,
    eventually_ge_atTop (2 : ℕ)] with d herr hd m N H v γ R hcal hγ hγ1 hG hH2 hR hH
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have hm : m ≤ d^2 := by
    have hr : (m : ℝ)/(d : ℝ)^2 ≤ 1 := by linarith only [hcal,hγ1]
    have hh := (div_le_iff₀ (sq_pos_of_ne_zero hd0)).mp hr
    have hmr : (m : ℝ) ≤ (d : ℝ)^2 := by simpa only [one_mul] using hh
    exact_mod_cast hmr
  let E := actualFeatureInsertionRemainder v γ (mpLongInverseCap κ d N-2)
  let η : ℝ := 1/(d : ℝ)^10
  have hη : 0 ≤ η := by positivity
  have hE : ‖E‖ ≤ η := herr m N γ v hγ hγ1 hG
    (show ‖(centeredSquareCoordinates v)ᵀ*centeredSquareCoordinates v‖ ≤ 2 from hH2)
  have hb := lifted_matrix_error_qfBound v hH hR hη E
    (fun i j => (abs_entry_le_l2_opNorm E i j).trans hE)
  have ho := qfBound_seedOffDiag hb
  have he := sampleSquaredNormSum_le_two_dimension_sq_of_h2 hd hm v hH2
  have hs := pow_le_pow_left₀ (sampleSquaredNormSum_nonneg v) he 2
  unfold insertionCutoffError
  rw [offdiagLift_apply]
  apply ho.mono
  calc
    _ ≤ 2*(η*R*(2*(d : ℝ)^2)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (mul_nonneg hη hR))
        (by norm_num : (0 : ℝ) ≤ 2)
    _ = 8*R/(d : ℝ)^6 := by
      dsimp only [η]
      field_simp [hd0]
      <;> ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
