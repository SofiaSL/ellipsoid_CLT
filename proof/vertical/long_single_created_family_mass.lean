import proof.radial.conditional_matrix_tail
import proof.radial.matrix_stein_moment_bound
import graph.vertical.fresh.split_coefficient_measurable
import proof.vertical.long_double_decomposition
import proof.vertical.long_masked_creation_moment
import proof.common
import proof.vertical.long_single_defect_response
import graph.vertical.tail_variance
import proof.vertical.long_single_normal
import proof.vertical.long_single_image_probability
import proof.framed_family

/-!
# Long single created family mass

This module collects the following parts, each in its own section:

- `fresh_split_radial_tail`
- `long`: Joined single-hit estimate for the active vertical strategy
- `long_double_hit`
- `long_single_created_family`
- `long_single_created_family_mass`
-/

/-! ## `fresh_split_radial_tail` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open RadialRowDecoupling RadialGaussianStein ProperRecursion
variable {d m : ℕ}

theorem rebuildFrozenSample_eq_activeUnitSample (b : Fin m → Bool)
    (v : Fin m → Fin d → ℝ) :
    rebuildFrozenSample b (frozenRadialData b v)=activeUnitSample v b := by
  rw [rebuildFrozenSample_frozenRadialData]
  funext i
  simp only [activeUnitSample,unitDir,sqRadius_eq_dot]

noncomputable def frozenSplitCoefficient (H : FramedCombination) (b : Fin m → Bool)
    (z : (Fin m → Fin d → ℝ) × (Fin m → ℝ)) (r : Fin m) : Mat d :=
  splitFreshInverseRootCoefficient H (rebuildFrozenSample b z) b r

/-- Literal same-sample coefficients factor through the variables independent
of all active radii, including at zero sample rows and singular Gram matrices. -/
theorem splitFreshInverseRootCoefficient_eq_frozen (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (r : Fin m) :
    splitFreshInverseRootCoefficient H v b r=
      frozenSplitCoefficient H b (frozenRadialData b v) r := by
  rw [frozenSplitCoefficient,rebuildFrozenSample_eq_activeUnitSample]
  exact splitFreshInverseRootCoefficient_eq_activeUnitSample H v b r

theorem measurable_frozenSplitCoefficient (H : FramedCombination)
    (b : Fin m → Bool) (r : Fin m) :
    Measurable (fun z : (Fin m → Fin d → ℝ) × (Fin m → ℝ)=>frozenSplitCoefficient H b z r) :=
  (measurable_splitFreshInverseRootCoefficient H b r).comp (measurable_rebuildFrozenSample b)

/-- A radial tail estimate for the actual signed binary-split inverse-root
coefficients, on their own variance gate. Independence is proved through the
literal coefficient factorization; it is not an extra hypothesis. -/
theorem exists_actualSplit_radial_tail_bound :
    ∃K : ℝ, 0< K ∧ ∀(d m : ℕ), 0< d → ∀(H : FramedCombination) (b : Fin m → Bool),
      ∀ν : ℝ, 0≤ν → ∀(q : ℕ), 0< q → ∀r : ℝ, 0< r → ∀qAnnulus : ℕ,
      gaussianSample d m {v |
        QFBound (∑i,(splitFreshInverseRootCoefficient H v b i)^2) ν ∧
        ¬QFBound (∑i,(sqRadius (v i)-1) • splitFreshInverseRootCoefficient H v b i) r} ≤
        ENNReal.ofReal ((d : ℝ)*(((2*q : ℕ) : ℝ)*(K/(d : ℝ))*ν)^q/r^(2*q)) +
        ENNReal.ofReal ((m : ℝ)*((8*qAnnulus : ℕ) : ℝ)^(2*qAnnulus)/(d : ℝ)^qAnnulus) := by
  obtain ⟨K,hK,hbound⟩ := exists_frozen_coefficient_radial_tail_bound
  refine ⟨K,hK,?_⟩
  intro d m hd H b ν hν q hq r hr qAnnulus
  have hh := hbound d m d hd b (frozenSplitCoefficient H b)
    (measurable_frozenSplitCoefficient H b)
    (fun z i=>splitFreshInverseRootCoefficient_isSymm H _ b i)
    (fun z i hi=>splitFreshInverseRootCoefficient_eq_zero_of_passive H _ b i hi)
    ν hν q hq r hr qAnnulus
  simpa only [←splitFreshInverseRootCoefficient_eq_frozen] using hh

/-- Any separately proved variance failure estimate can be added on the
original event. The event itself need not be independent of active radii. -/
theorem exists_actualSplit_radial_tail_bound_on_event :
    ∃K : ℝ, 0< K ∧ ∀(d m : ℕ), 0< d → ∀(H : FramedCombination) (b : Fin m → Bool),
      ∀ν : ℝ, 0≤ν → ∀(q : ℕ), 0< q → ∀r : ℝ, 0< r → ∀qAnnulus : ℕ,
      ∀(E : Set (Fin m → Fin d → ℝ)) (δ : ℝ≥0∞),
      gaussianSample d m {v | v∈E ∧
        ¬QFBound (∑i,(splitFreshInverseRootCoefficient H v b i)^2) ν} ≤ δ →
      gaussianSample d m {v | v∈E ∧
        ¬QFBound (∑i,(sqRadius (v i)-1) • splitFreshInverseRootCoefficient H v b i) r} ≤
        δ + (ENNReal.ofReal ((d : ℝ)*(((2*q : ℕ) : ℝ)*(K/(d : ℝ))*ν)^q/r^(2*q)) +
        ENNReal.ofReal ((m : ℝ)*((8*qAnnulus : ℕ) : ℝ)^(2*qAnnulus)/(d : ℝ)^qAnnulus)) := by
  obtain ⟨K,hK,hbound⟩ := exists_actualSplit_radial_tail_bound
  refine ⟨K,hK,?_⟩
  intro d m hd H b ν hν q hq r hr qAnnulus E δ hfail
  have hsub : {v | v∈E ∧
      ¬QFBound (∑i,(sqRadius (v i)-1) • splitFreshInverseRootCoefficient H v b i) r} ⊆
      {v | v∈E ∧ ¬QFBound (∑i,(splitFreshInverseRootCoefficient H v b i)^2) ν} ∪
      {v | QFBound (∑i,(splitFreshInverseRootCoefficient H v b i)^2) ν ∧
        ¬QFBound (∑i,(sqRadius (v i)-1) • splitFreshInverseRootCoefficient H v b i) r} := by
    intro v hv
    by_cases hV : QFBound (∑i,(splitFreshInverseRootCoefficient H v b i)^2) ν
    · exact Or.inr ⟨hV,hv.2⟩
    · exact Or.inl ⟨hv.1,hV⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add hfail (hbound d m hd H b ν hν q hq r hr qAnnulus)))

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `long` -/

section

/-!
# Joined single-hit estimate for the active vertical strategy

The double-hit estimate is proved in `vertical_long_double_hit`. The only
unprovided vertical input is `SingleHitInsertionObligation`, retaining the
common initial prefix, both single-hit branches and the actual insertion
as one field. The split estimate below is a proved probability adapter.
The direct full-fresh estimate remains a fallback if it preserves needed
cancellation. Neither decomposition imposes additional proof obligations.
-/

open Matrix Polynomial Filter MeasureTheory Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  CompressedLiftGram MPInverse MPInsertion VerticalInverse GramRankOne
  HorizontalSpaceSupport SourceSchurBudget VerticalRawEvaluation
  VerticalLongFiniteCoefficients VerticalRootPairGramWick.FreeInterval
  VerticalLongNormalOccupied

/-- The literal double-hit response minus its finite boundary counterterm,
at the true forcing cutoff T. Proved for admissible families by
`DoubleHit.doubleHitObligation_of_admissible` in the separate leaf module. -/
def DoubleHitEstimate (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ) (κ C r : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
    HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
    (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
    gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v - (1+γ d) • (1 : Mat (m d)))
        (2 * Real.sqrt (γ d) * (1001/1000 : ℝ)) ∧
      ¬ QFBound (doubleCounterterm H v (γ d) (mpLongInverseCap κ d N))
        (C * (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A +
          (1+RH) * tailEnvelope r N))} ≤ ENNReal.ofReal (1 / (128 * (d : ℝ)^2))

/-- Unproved analytic leaf: the common initial prefix and both single-hit
responses compared jointly with the actual insertion, at L=T-2. -/
def SingleHitInsertionEstimate (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ) (κ C r : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
    HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
    (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
    gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v - (1+γ d) • (1 : Mat (m d)))
        (2 * Real.sqrt (γ d) * (1001/1000 : ℝ)) ∧
      ¬ QFBound (singleInsertionJoin H v (γ d) (mpLongInverseCap κ d N-2))
        (C * (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A +
          (1+RH) * tailEnvelope r N))} ≤ ENNReal.ofReal (6 / (128 * (d : ℝ)^2))

/-- Uniform choice of constants for the double-hit leaf. -/
def DoubleHitObligation (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ) (rMax : ℝ := 1) : Prop :=
  ∃ κ₀ : ℝ, 1280 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < rMax ∧ DoubleHitEstimate ε m γ κ C r

/-- Uniform choice of constants for the initial/single-hit/insertion leaf. -/
def SingleHitInsertionObligation (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ) (rMax : ℝ := 1) : Prop :=
  ∃ κ₀ : ℝ, 1280 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < rMax ∧ SingleHitInsertionEstimate ε m γ κ C r

/-- The exact split and union bound combine the two analytic inputs with
radius constant Cs+Cd, ratio max rs rd, and failure budget (6+1)/128. -/
theorem fullFreshCoreEstimate_of_split
    {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) {κ Cs rs Cd rd : ℝ} (hκ : 1280 ≤ κ)
    (hCs : 0 < Cs) (hrs : 0 < rs) (hCd : 0 < Cd) (hrd : 0 < rd)
    (hsingle : SingleHitInsertionEstimate ε m γ κ Cs rs)
    (hdouble : DoubleHitEstimate ε m γ κ Cd rd) :
    FullFreshCoreEstimate ε m γ κ (Cs+Cd) (max rs rd) := by
  filter_upwards [hsingle, hdouble, h.calibrated, h.aspect_range,
    eventually_longCap_fits_original_source_size κ hκ, eventually_ge_atTop (1 : ℕ)]
    with d hsingle hdouble hcal hwindow hcapacity hd H N Dv A RH hH hA hRH hbudget
  have hcal' : 2 * ((m d : ℝ)/(d : ℝ)^2) = γ d := by
    rw [hcal, aspect]
    ring
  have hT : 2 ≤ mpLongInverseCap κ d N :=
    (hcapacity N Dv hbudget (m d) (γ d) hcal' hwindow.1).1
  have hLT : mpLongInverseCap κ d N-2+2 = mpLongInverseCap κ d N := by omega
  let noise := rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A
  let B := noise + (1+RH) * tailEnvelope (max rs rd) N
  let Rs := Cs * (noise + (1+RH) * tailEnvelope rs N)
  let Rd := Cd * (noise + (1+RH) * tailEnvelope rd N)
  let SingleBad : Set (Fin (m d) → Fin d → ℝ) := {v |
    QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v - (1+γ d) • (1 : Mat (m d)))
      (2 * Real.sqrt (γ d) * (1001/1000 : ℝ)) ∧
    ¬ QFBound (singleInsertionJoin H v (γ d) (mpLongInverseCap κ d N-2)) Rs}
  let DoubleBad : Set (Fin (m d) → Fin d → ℝ) := {v |
    QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v - (1+γ d) • (1 : Mat (m d)))
      (2 * Real.sqrt (γ d) * (1001/1000 : ℝ)) ∧
    ¬ QFBound (doubleCounterterm H v (γ d) (mpLongInverseCap κ d N)) Rd}
  have htail_mono {r : ℝ} (hr : 0 ≤ r) (hrr : r ≤ max rs rd) :
      tailEnvelope r N ≤ tailEnvelope (max rs rd) N := by
    unfold tailEnvelope
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrr N) (by positivity)
  have hRs : Rs ≤ Cs * B := mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (htail_mono hrs.le (le_max_left _ _)) (by linarith only [hRH] : 0 ≤ 1+RH))) hCs.le
  have hRd : Rd ≤ Cd * B := mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (htail_mono hrd.le (le_max_right _ _)) (by linarith only [hRH] : 0 ≤ 1+RH))) hCd.le
  have hradius : Rs+Rd ≤ (Cs+Cd)*B := by
    calc
      _ ≤ Cs*B+Cd*B := add_le_add hRs hRd
      _ = _ := by ring
  have hsub : {v : Fin (m d) → Fin d → ℝ |
      QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v - (1+γ d) • (1 : Mat (m d)))
        (2 * Real.sqrt (γ d) * (1001/1000 : ℝ)) ∧
      ¬ QFBound (fullFreshCore H v (γ d) (mpLongInverseCap κ d N-2))
        ((Cs+Cd)*B)} ⊆ SingleBad ∪ DoubleBad := by
    rintro v ⟨hinput, hMP, hbad⟩
    by_cases hs : QFBound
        (singleInsertionJoin H v (γ d) (mpLongInverseCap κ d N-2)) Rs
    · by_cases hd : QFBound
          (doubleCounterterm H v (γ d) (mpLongInverseCap κ d N)) Rd
      · have he := fullFreshCore_eq_singleInsertionJoin_sub_doubleCounterterm
          H v (γ d) (mpLongInverseCap κ d N-2)
        rw [hLT] at he
        have hgood := hs.sub hd
        rw [← he] at hgood
        exact (hbad (hgood.mono hradius)).elim
      · exact Or.inr ⟨hinput, hMP, hd⟩
    · exact Or.inl ⟨hinput, hMP, hs⟩
  have hs : gaussianSample d (m d) SingleBad ≤ ENNReal.ofReal (6/(128*(d : ℝ)^2)) :=
    hsingle H N Dv A RH hH hA hRH hbudget
  have hd' : gaussianSample d (m d) DoubleBad ≤ ENNReal.ofReal (1/(128*(d : ℝ)^2)) :=
    hdouble H N Dv A RH hH hA hRH hbudget
  have hbound := (measure_mono (μ := gaussianSample d (m d)) hsub).trans
    ((measure_union_le SingleBad DoubleBad).trans (add_le_add hs hd'))
  have hcost : ENNReal.ofReal (6/(128*(d : ℝ)^2)) +
      ENNReal.ofReal (1/(128*(d : ℝ)^2)) = ENNReal.ofReal (7/(128*(d : ℝ)^2)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    field_simp [hd0]
    ring
  simpa only [B, hcost] using hbound

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong

end

/-! ## `long_double_hit` -/

section

open Matrix MeasureTheory Filter Asymptotics
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  VerticalLongFiniteCoefficients VerticalCoarseEnvelope CompressedLiftGram MPForcedRecurrence
  FreshBoundaryCovariance MPInverse
variable {d m : ℕ}

theorem doubleCounterterm_zero (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    doubleCounterterm 0 v γ T=0 := by
  have hi : centeredInitial (0 : FramedCombination) v=0 := by
    simp only [centeredInitial,boundaryInitialOf,Finsupp.support_zero,
      Finset.sum_empty,neg_zero]
  have he : centeredForcing (0 : FramedCombination) v=fun _ => 0 := by
    funext r
    cases r <;> simp only [centeredForcing,boundaryForcingOf,Finsupp.support_zero,
      Finset.sum_empty,neg_zero]
  have hp (r : ℕ) : forcingPrimitive (centeredInitial (0 : FramedCombination) v)
      (centeredForcing (0 : FramedCombination) v) r=0 := by
    rw [hi,he]
    induction r with
    | zero => rfl
    | succ r ih => simp only [forcingPrimitive_succ,ih,sub_zero]
  simp only [doubleCounterterm_eq_centered_response,rawPrimitiveConvolution,hp,
    map_zero,smul_zero,Finset.sum_const_zero]

/-- The actual double-hit field at the true forcing cutoff has its
1/128 failure reserve at the original noise-plus-tail radius. -/
theorem eventually_doubleCounterterm_failure_le (κ : ℝ) (hκ : 0≤κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      H∈horizontalSpace → (∀τ∈H.support,τ.toShape.vertexCount≤ Dv) →
      0≤ A → finiteCoefficientL1 H≤ A → 1≤ q →
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      ∀m : ℕ,(m : ℝ)/(d : ℝ)^2=γ/2 → 1/4≤γ → γ≤3/4 →
      gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (doubleCounterterm H v γ (mpLongInverseCap κ d N))
          (rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N)}≤
        ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
  filter_upwards [eventually_doubleHit_polynomial_metadata κ ((2 : ℝ)^148) 15 hκ (by positivity),
    eventually_finiteCoefficient_metadata κ hκ]
    with d hmeta hfinite H N Dv q A γ hH hsize hA hL1 hq hbudget m hcal hγ hγ1
  obtain ⟨hd,hsmall,hnumeric⟩ := hmeta N Dv hbudget
  have hdim := (hfinite N Dv hbudget).2.1
  let T := mpLongInverseCap κ d N
  let R := A*4^Dv*(d : ℝ)^(-3/8 : ℝ)
  have hRsmall : R≤ rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N := by
    apply le_trans _ (coarse_radius_le_original_noise_add_tail hA hq)
    dsimp [R]
    gcongr
    norm_num
  by_cases hAz : A=0
  · have hHz : H=0 := eq_zero_of_finiteCoefficientL1_le_zero H (by simpa only [hAz] using hL1)
    have he : {v : Fin m → Fin d → ℝ |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (doubleCounterterm H v γ T)
          (rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N)}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      apply hv.2
      rw [hHz,doubleCounterterm_zero]
      apply QFBound.zero
      dsimp [rawGraphNoise,coefficientMomentFactor,rawCoefficientBudget,tailEnvelope]
      positivity
    rw [show mpLongInverseCap κ d N=T from rfl,he,measure_empty]
    exact bot_le
  have hApos : 0< A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  have hm : (m : ℝ)≤(d : ℝ)^2 := by
    have hc := (div_eq_iff (ne_of_gt (pow_pos hdR 2))).mp hcal
    have hg : γ/2≤1 := by linarith only [hγ1]
    exact hc.le.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hg (sq_nonneg (d : ℝ)))
  have hMean := integral_centeredMomentSum_source_le hd hm H hH hsize hA hL1
    (by linarith only [hγ] : 0≤γ) hγ1 hcal hsmall hdim
  have hcoarse := doubleCounterterm_coarse_failure_le_of_moments hd H hApos hγ hγ1 hMean hnumeric
  apply (measure_mono _).trans hcoarse
  intro v hv
  exact ⟨hv.1,fun hh => hv.2 (hh.mono hRsmall)⟩

/-- The double-hit analytic obligation is proved for the original
admissible family, with C=1 and geometric ratio1/16. -/
theorem doubleHitObligation_of_admissible
    {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) (rMax : ℝ := 1) (hRatio : 1/16 < rMax := by norm_num) :
    DoubleHitObligation ε m γ rMax := by
  refine ⟨1280,le_rfl,?_⟩
  intro κ hκ
  refine ⟨1,1/16,by norm_num,by norm_num,hRatio,?_⟩
  filter_upwards [eventually_doubleCounterterm_failure_le κ (by linarith only [hκ]),
    h.calibrated,h.aspect_range,eventually_sharpenedTraceOrder ε]
    with d hbound hcal hwindow horder H N Dv A RH hH hA hRH hbudget
  have hcal' : (m d : ℝ)/(d : ℝ)^2=γ d/2 := by
    rw [hcal,aspect]
    ring
  have hq : 1 ≤ sharpenedTraceOrder ε d := by have hh := horder.2.1; omega
  have hh := hbound H N Dv (sharpenedTraceOrder ε d) A (γ d) hH.1 hH.2.1 hA hH.2.2 hq
    hbudget (m d) hcal' hwindow.1 hwindow.2
  apply (measure_mono _).trans hh
  rintro v ⟨_hsource,hMP,hbad⟩
  refine ⟨hMP,fun hgood => hbad (hgood.mono ?_)⟩
  simp only [one_mul]
  have ht : 0≤ tailEnvelope (1/16 : ℝ) N := by unfold tailEnvelope; positivity
  have hmul := mul_nonneg hRH ht
  nlinarith only [hmul]

/-- The proved double-hit obligation is supplied internally. Only the
joined single-hit comparison remains an input, with constants chosen before
all source/dimension budgets. -/
theorem fullFreshCoreObligation_of_singleHitInsertion
    {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) {rMax : ℝ} (hsingle : SingleHitInsertionObligation ε m γ rMax)
    (hRatio : 1/16 < rMax := by norm_num) :
    ∃ κ₀ : ℝ, 1280 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < rMax ∧ FullFreshCoreEstimate ε m γ κ C r := by
  obtain ⟨κd, hκd, hd⟩ := doubleHitObligation_of_admissible h rMax hRatio
  obtain ⟨κs, hκs, hs⟩ := hsingle
  refine ⟨max κs κd, hκs.trans (le_max_left _ _), ?_⟩
  intro κ hκ
  have hκs' : κs ≤ κ := (le_max_left _ _).trans hκ
  have hκd' : κd ≤ κ := (le_max_right _ _).trans hκ
  obtain ⟨Cs, rs, hCs, hrs, hrs1, hs⟩ := hs κ hκs'
  obtain ⟨Cd, rd, hCd, hrd, hrd1, hd⟩ := hd κ hκd'
  refine ⟨Cs+Cd, max rs rd, add_pos hCs hCd,
    lt_of_lt_of_le hrs (le_max_left _ _), max_lt hrs1 hrd1, ?_⟩
  exact fullFreshCoreEstimate_of_split h (hκs.trans hκs') hCs hrs hCd hrd hs hd

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

end

/-! ## `long_single_created_family` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph
namespace PatternExpansion
open BipartiteShape WrapTelescope ProperRecursion
variable {d m : ℕ}

theorem sum_coord_mem {n : ℕ} (i : Fin d)
    (F : Fin d → (Fin n ↪ Fin d) → ℝ) :
    (∑ c : Fin n ↪ Fin d, if i ∈ Set.range c then F i c else 0) =
      ∑ x : Fin n, ∑ c : Fin n ↪ Fin d, if c x = i then F (c x) c else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  by_cases hi : i ∈ Set.range c
  · obtain ⟨x₀, hx₀⟩ := hi
    rw [ite_eq_left ⟨x₀, hx₀⟩]
    have : ∀ x, (if c x = i then F (c x) c else 0) =
        if x = x₀ then F i c else 0 := by
      intro x
      by_cases hx : x = x₀
      · subst x; simp [hx₀]
      · have hc : c x ≠ i := fun h => hx (c.injective (h.trans hx₀.symm))
        simp [hx, hc]
    simp_rw [this]
    simp
  · rw [ite_eq_right hi]
    symm
    exact Finset.sum_eq_zero (fun x _ => ite_eq_right (fun h => hi ⟨x, h⟩))

theorem sum_circle_occupied {n : ℕ} (i j : Fin d) (L R : Fin n) (x : Fin d → ℝ)
    (W : (Fin n ↪ Fin d) → ℝ) :
    (∑ c : Fin n ↪ Fin d, if i ∈ Set.range c then
      x i * x j * x (c L) * x (c R) * W c else 0) =
      T3 i j L R x W + T4 i j L R x W := by
  rw [sum_coord_mem i (fun i' c => x i' * x j * x (c L) * x (c R) * W c)]
  have he : ∀ z : Fin n, (∑ c : Fin n ↪ Fin d, if c z = i then
      x (c z) * x j * x (c L) * x (c R) * W c else 0) =
      (∑ C : Fin (n + 1) ↪ Fin d, if C 0 = j then
        (if (Fin.Embedding.tail C) z = i then
          x ((Fin.Embedding.tail C) z) * x (C 0) * x ((Fin.Embedding.tail C) L) *
            x ((Fin.Embedding.tail C) R) * W (Fin.Embedding.tail C) else 0) else 0) +
      ∑ y : Fin n, ∑ c : Fin n ↪ Fin d, if c y = j then
        (if c z = i then x (c z) * x (c y) * x (c L) * x (c R) * W c else 0) else 0 :=
    fun z => sum_coord_split j (fun j' c => if c z = i then
      x (c z) * x j' * x (c L) * x (c R) * W c else 0)
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  congr 1
  · unfold T3
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun C _ => ?_))
    change (if C 0 = j then (if C z.succ = i then
      x (C z.succ) * x (C 0) * x (C L.succ) * x (C R.succ) * W (Fin.Embedding.tail C) else 0) else 0) = _
    split_ifs <;> simp_all
  · unfold T4
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun y _ =>
      Finset.sum_congr rfl (fun c _ => ?_)))
    split_ifs <;> simp_all

open RemainingScaffold.VerticalLong

theorem freshSingleACollision_eq_patterns (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    freshSingleACollision τ v = SeedAlgebra.seedOffDiag
      ((∑ x : Fin τ.toShape.circles, patternMatrix τ.toShape (none, some x, none) v) +
       ∑ x : Fin τ.toShape.circles, ∑ y : Fin τ.toShape.circles,
         patternMatrix τ.toShape (none, some x, some y) v) := by
  ext i j
  by_cases hij : i = j
  · simp [freshSingleACollision, SeedAlgebra.seedOffDiag, hij]
  · simp only [freshSingleACollision, SeedAlgebra.seedOffDiag, ite_eq_right hij,
      Matrix.add_apply, Matrix.sum_apply]
    rw [patternMatrix_nsn, patternMatrix_nss, ← Finset.sum_add_distrib]
    simp_rw [← sum_circle_occupied]
    trans ∑ r : Fin m, ∑ s : Fin τ.squares ↪ Fin m, if r ∉ Set.range s then
      ∑ c : Fin τ.toShape.circles ↪ Fin d, if i ∈ Set.range c then
        v r i * v r j * v r (c τ.toShape.left) * v r (c τ.toShape.right) *
          τ.toShape.labelingWeight v s c else 0 else 0
    swap
    · exact (sum_cons_eq (fun (r : Fin m) (s : Fin τ.squares ↪ Fin m) =>
        ∑ c : Fin τ.toShape.circles ↪ Fin d, if i ∈ Set.range c then
          v r i * v r j * v r (c τ.toShape.left) * v r (c τ.toShape.right) *
            τ.toShape.labelingWeight v s c else 0)).symm
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
    by_cases hr : r ∉ Set.range s
    · rw [ite_eq_left hr]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases hi : i ∈ Set.range c
      · erw [ite_eq_left ⟨hr, hi⟩, ite_eq_left hi]
        rfl
      · erw [ite_eq_right (fun h => hi h.2), ite_eq_right hi]
    · simp only [hr, false_and, ite_false, Finset.sum_const_zero]

/-- The Hermite expansion of one pattern, retaining its off-diagonal projection. -/
theorem patternMatrix_eq_terms (σ : BipartiteShape) (π : Pattern σ)
    (v : Fin m → Fin d → ℝ) :
    SeedAlgebra.seedOffDiag (patternMatrix σ π v) =
      ∑ b : Fin 4 → Bool, termCoeff σ d m π b • (termShape σ π b).matrix v := by
  by_cases h : (decorated σ π).shape.left = (decorated σ π).shape.right
  · rw [patternMatrix, seedOffDiag_dmatrix_of_left_eq _ _ _ h]
    symm
    refine Finset.sum_eq_zero (fun b _ => ?_)
    simp [termCoeff, h]
  · rw [patternMatrix, seedOffDiag_dmatrix_of_left_ne _ _ _ h, dmatrix_eq_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [matrix_eq_prune (σ := (decorated σ π).shape.setRow (decorated σ π).sq
      (linIndex 4 ((decorated σ π).shape.index (decorated σ π).sq) (decorated σ π).dec b)) v,
      smul_smul]
    simp only [termCoeff, ite_eq_right h]
    rfl

abbrev SingleCreatedIndex (τ : FramedShape) :=
  Fin τ.toShape.circles × Option (Fin τ.toShape.circles) × (Fin 4 → Bool)

noncomputable def singleCreatedLeading (τ : FramedShape) : Finset (SingleCreatedIndex τ) :=
  { (τ.toShape.left, some τ.toShape.right, ![true, true, false, false]),
    (τ.toShape.right, some τ.toShape.left, ![true, true, false, false]) }

noncomputable def singleCreatedTerms (τ : FramedShape) : Finset (SingleCreatedIndex τ) :=
  Finset.univ \ singleCreatedLeading τ

noncomputable def singleCreatedTerm (τ : FramedShape) (p : SingleCreatedIndex τ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  termCoeff τ.toShape d m (none, some p.1, p.2.1) p.2.2 •
    (termShape τ.toShape (none, some p.1, p.2.1) p.2.2).matrix v

theorem freshSingleACollision_eq_terms (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    freshSingleACollision τ v = ∑ p : SingleCreatedIndex τ, singleCreatedTerm τ p v := by
  rw [freshSingleACollision_eq_patterns]
  have hmap : ∀ {ι : Type} [Fintype ι] (X : ι → Mat d),
      SeedAlgebra.seedOffDiag (∑ i, X i) = ∑ i, SeedAlgebra.seedOffDiag (X i) := by
    intro ι _ X
    ext i j
    simp only [SeedAlgebra.seedOffDiag, Matrix.sum_apply]
    split_ifs <;> simp
  have hadd : ∀ X Y : Mat d, SeedAlgebra.seedOffDiag (X + Y) =
      SeedAlgebra.seedOffDiag X + SeedAlgebra.seedOffDiag Y := by
    intro X Y
    ext i j
    simp only [SeedAlgebra.seedOffDiag, Matrix.add_apply]
    split_ifs <;> simp
  rw [hadd, hmap, hmap]
  simp_rw [hmap, patternMatrix_eq_terms]
  simp only [SingleCreatedIndex, Fintype.sum_prod_type, Fintype.sum_option, singleCreatedTerm]
  rw [Finset.sum_add_distrib]

open MPInsertion.GaussianIBP

theorem sum_singleCreatedLeading (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    ∑ p ∈ singleCreatedLeading τ, singleCreatedTerm τ p v =
      boundaryPairLeadingMatrix τ v := by
  have hLR := FramedShape.boundary_distinct τ
  have hne : (τ.toShape.left, some τ.toShape.right, ![true, true, false, false]) ∉
      ({ (τ.toShape.right, some τ.toShape.left, ![true, true, false, false]) } :
        Finset (SingleCreatedIndex τ)) := by
    rw [Finset.mem_singleton]
    intro h
    exact hLR (congrArg Prod.fst h)
  rw [singleCreatedLeading, Finset.sum_insert hne, Finset.sum_singleton]
  change termCoeff τ.toShape d m (none, some τ.toShape.left, some τ.toShape.right)
      ![true, true, false, false] • _ +
    termCoeff τ.toShape d m (none, some τ.toShape.right, some τ.toShape.left)
      ![true, true, false, false] • _ = _
  rw [termCoeff_smul_boundaryPair _ hLR, termCoeff_smul_boundaryPair_swap _ hLR]
  exact (smul_add _ _ _).symm

open RemainingScaffold.VerticalLong.SingleHitDefect SingleHitMoments

theorem singleCreatedPolynomial_source_eq_terms (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2)
      (singleCreatedPolynomial (τ.toShape.matrixPolynomial d m)) =
        ∑ p ∈ singleCreatedTerms τ, singleCreatedTerm τ p v := by
  have he : evalPolyMatrix (fun rc => v rc.1 rc.2)
      (singleCreatedPolynomial (τ.toShape.matrixPolynomial d m)) =
        freshSingleACollision τ v - boundaryPairLeadingMatrix τ v := by
    ext i j
    exact singleCreatedPolynomial_source_eval τ hrow hcol v i j
  rw [he, freshSingleACollision_eq_terms,
    ← Finset.sum_sdiff (Finset.subset_univ (singleCreatedLeading τ)), sum_singleCreatedLeading]
  change _ = ∑ p ∈ Finset.univ \ singleCreatedLeading τ, _
  abel

/-- Both orientations of the actual created operator use the same canceled family. -/
theorem jointCreatedOperator_source_eq_terms (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2)
      (jointCreatedOperator (τ.toShape.matrixPolynomial d m)) =
        ∑ p ∈ singleCreatedTerms τ, (singleCreatedTerm τ p v + (singleCreatedTerm τ p v)ᵀ) := by
  have hsingle := singleCreatedPolynomial_source_eq_terms τ hrow hcol v
  have hjoint : evalPolyMatrix (fun rc => v rc.1 rc.2)
      (jointCreatedOperator (τ.toShape.matrixPolynomial d m)) =
      evalPolyMatrix (fun rc => v rc.1 rc.2) (singleCreatedPolynomial (τ.toShape.matrixPolynomial d m)) +
        (evalPolyMatrix (fun rc => v rc.1 rc.2) (singleCreatedPolynomial (τ.toShape.matrixPolynomial d m)))ᵀ := by
    ext i j
    change MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (oneCreatedFull i j (τ.toShape.matrixPolynomial d m) + oneCreatedFull j i (τ.toShape.matrixPolynomial d m)) = _
    rw [map_add, ← singleCreatedPolynomial_eq_full, ← singleCreatedPolynomial_eq_full]
    rfl
  rw [hjoint, hsingle, Finset.sum_add_distrib, Matrix.transpose_sum]

/-- The literal stem source, including its sign, is expanded with no leading boundary terms. -/
theorem principalCreatedSource_eq_terms (H : FramedCombination)
    (hrow : ∀ τ ∈ H.support, τ.DegreeFourRows)
    (hcol : ∀ τ ∈ H.support, τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    principalCreatedSource H v j =
      -(∑ τ ∈ H.support, H τ • ∑ p ∈ singleCreatedTerms (FramedShape.stem j τ),
        (singleCreatedTerm (FramedShape.stem j τ) p v +
          (singleCreatedTerm (FramedShape.stem j τ) p v)ᵀ)) := by
  simp only [principalCreatedSource, stemSourcePolynomial, map_neg, map_sum, map_smul]
  congr 1
  refine Finset.sum_congr rfl (fun τ hτ => ?_)
  rw [jointCreatedOperator_source_eq_terms _ (FramedShape.stem_degreeFourRows j (hrow τ hτ))
    (FramedShape.stem_regularColumns j (hcol τ hτ))]

/-- Canonical framed representative of a created term. -/
noncomputable def singleCreatedFramed (τ : FramedShape) (p : SingleCreatedIndex τ) : FramedShape :=
  (termShape τ.toShape (none, some p.1, p.2.1) p.2.2).toFramed

/-- Symmetrization introduces just the explicit factor two in the family coefficient. -/
theorem singleCreatedTerm_add_transpose (τ : FramedShape) (p : SingleCreatedIndex τ)
    (v : Fin m → Fin d → ℝ) :
    singleCreatedTerm τ p v + (singleCreatedTerm τ p v)ᵀ =
      (2 * termCoeff τ.toShape d m (none, some p.1, p.2.1) p.2.2) •
        framedWrap v (singleCreatedFramed τ p) 0 := by
  by_cases hc : termCoeff τ.toShape d m (none, some p.1, p.2.1) p.2.2 = 0
  · unfold singleCreatedTerm
    rw [hc, zero_smul, Matrix.transpose_zero, add_zero, mul_zero, zero_smul]
  · obtain ⟨_, hnd⟩ := termValid_and_left_ne_right_of_termCoeff_ne_zero
      τ.toShape (none, some p.1, p.2.1) p.2.2 hc
    have hiso := ((termShape τ.toShape (none, some p.1, p.2.1) p.2.2).toFramedIso
      (termShape_left_ne_right τ.toShape (none, some p.1, p.2.1) p.2.2 hnd)).matrix_eq v
    simp only [singleCreatedTerm, singleCreatedFramed, framedWrap, hiso, Matrix.transpose_smul]
    module

/-- A direct finite framed-family representation of the actual principal source. -/
theorem principalCreatedSource_eq_framedFamily (H : FramedCombination)
    (hrow : ∀ τ ∈ H.support, τ.DegreeFourRows)
    (hcol : ∀ τ ∈ H.support, τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    principalCreatedSource H v j =
      ∑ τ ∈ H.support, ∑ p ∈ singleCreatedTerms (FramedShape.stem j τ),
        (-2 * H τ * termCoeff (FramedShape.stem j τ).toShape d m (none, some p.1, p.2.1) p.2.2) •
          framedWrap v (singleCreatedFramed (FramedShape.stem j τ) p) 0 := by
  rw [principalCreatedSource_eq_terms H hrow hcol]
  simp_rw [singleCreatedTerm_add_transpose, Finset.smul_sum, smul_smul,
    ← Finset.sum_neg_distrib, ← neg_smul]
  apply Finset.sum_congr rfl
  intro τ hτ
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  ring

/-- The created family has quadratic cardinality in the number of source circles. -/
theorem singleCreatedTerms_card_le (τ : FramedShape) :
    (singleCreatedTerms τ).card ≤ 16 * τ.toShape.circles * (τ.toShape.circles + 1) := by
  calc
    _ ≤ Fintype.card (SingleCreatedIndex τ) := Finset.card_le_univ _
    _ = _ := by
      change Fintype.card (Fin τ.toShape.circles × Option (Fin τ.toShape.circles) × (Fin 4 → Bool)) = _
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_option, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
      norm_num
      ring

end PatternExpansion
end EllipsoidFitting.Graph

end

/-! ## `long_single_created_family_mass` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.PatternExpansion
open BipartiteShape GeometricWord
variable {d m : ℕ}

/-- Removing the literal zero-creation terms leaves only nonleading fresh-row patterns. -/
theorem singleCreated_not_leading (τ : FramedShape) (hσ : GeometricWord.Admissible τ.toShape)
    (p : SingleCreatedIndex τ) (hp : p ∈ singleCreatedTerms τ)
    (hv : TermValid τ.toShape (none, some p.1, p.2.1) p.2.2) :
    ¬ IsLeading τ.toShape (none, some p.1, p.2.1) p.2.2 := by
  rcases p with ⟨x, _ | y, b⟩
  · rintro (h | ⟨_, _, h, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _, _⟩)
    · cases h
    · exact h rfl
    · exact h rfl
    · exact h rfl
  · have hp' : (x, some y, b) ∉ singleCreatedLeading τ :=
      (Finset.mem_sdiff.mp hp).2
    intro hlead
    have hrs : removedSquares τ.toShape (none, some x, some y) b = 1 := by
      rcases hlead with h | ⟨_, _, _, h⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _, _⟩
      · cases h
      · exact h
      · exact (h rfl).elim
      · exact (h rfl).elim
    have hrow := (removedSquares_eq_one_iff τ.toShape hσ _ b).mp hrs
    obtain ⟨hxy, hb⟩ := (termRow_eq_zero_iff_boundaryPair τ x y b hv).mp hrow
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · subst b
      exact hp' (Finset.mem_insert_self _ _)
    · subst b
      exact hp' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Every retained created term gains at least a half-power of dimension. -/
theorem singleCreated_effTwice_le (τ : FramedShape) (hσ : GeometricWord.Admissible τ.toShape)
    (p : SingleCreatedIndex τ) (hp : p ∈ singleCreatedTerms τ)
    (hv : TermValid τ.toShape (none, some p.1, p.2.1) p.2.2) :
    effTwice τ.toShape (none, some p.1, p.2.1) p.2.2 ≤ twiceExponent τ.toShape - 1 :=
  effTwice_le_of_not_leading τ.toShape hσ _ _ hv (singleCreated_not_leading τ hσ p hp hv)

/-- Explicit source-uniform mass estimate for each retained created graph. -/
theorem singleCreated_termMass_le (τ : FramedShape) (hσ : GeometricWord.Admissible τ.toShape)
    (hbal : twiceExponent τ.toShape = 0) {I : ℕ}
    (hI : ∀ u w, τ.toShape.index u w ≤ I) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (p : SingleCreatedIndex τ) (hp : p ∈ singleCreatedTerms τ) :
    |termCoeff τ.toShape d m (none, some p.1, p.2.1) p.2.2| *
      shapeWeight d γ (termShape τ.toShape (none, some p.1, p.2.1) p.2.2) ≤
        ((I + 2 : ℕ) : ℝ)^4 * (((I + 4).factorial : ℕ) : ℝ)^2 *
          Real.sqrt (hermiteFactorialWeight τ.toShape) *
            γ ^ (((τ.toShape.squares : ℝ) - 1) / 2) * (d : ℝ) ^ (-(1/2 : ℝ)) := by
  apply (termMass_le τ.toShape hI hd hm hγ0 hγ1 _ _ (-1) ?_).trans_eq
  · norm_num
  · intro hv _
    simpa [hbal] using singleCreated_effTwice_le τ hσ p hp hv

/-- The same mass after canonical boundary renumbering, including symmetrization's factor two. -/
theorem singleCreated_framedMass_le (τ : FramedShape) (hσ : GeometricWord.Admissible τ.toShape)
    (hbal : twiceExponent τ.toShape = 0) {I : ℕ}
    (hI : ∀ u w, τ.toShape.index u w ≤ I) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (p : SingleCreatedIndex τ) (hp : p ∈ singleCreatedTerms τ) :
    |2 * termCoeff τ.toShape d m (none, some p.1, p.2.1) p.2.2| *
      shapeWeight d γ (singleCreatedFramed τ p).toShape ≤
        2 * (((I + 2 : ℕ) : ℝ)^4 * (((I + 4).factorial : ℕ) : ℝ)^2 *
          Real.sqrt (hermiteFactorialWeight τ.toShape) *
            γ ^ (((τ.toShape.squares : ℝ) - 1) / 2) * (d : ℝ) ^ (-(1/2 : ℝ))) := by
  by_cases hc : termCoeff τ.toShape d m (none, some p.1, p.2.1) p.2.2 = 0
  · rw [hc, mul_zero, abs_zero, zero_mul]
    positivity
  · obtain ⟨_, hnd⟩ := termValid_and_left_ne_right_of_termCoeff_ne_zero
      τ.toShape (none, some p.1, p.2.1) p.2.2 hc
    have hiso := ((termShape τ.toShape (none, some p.1, p.2.1) p.2.2).toFramedIso
      (termShape_left_ne_right τ.toShape (none, some p.1, p.2.1) p.2.2 hnd)).shapeWeight_eq d γ
    change |2 * _| * shapeWeight d γ (termShape τ.toShape (none, some p.1, p.2.1) p.2.2).toFramed.toShape ≤ _
    rw [hiso, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (singleCreated_termMass_le τ hσ hbal hI hd hm hγ0 hγ1 p hp) (by norm_num)

/-- Summing the entire canceled family incurs a quadratic, explicit source-size cost. -/
theorem singleCreated_totalFramedMass_le (τ : FramedShape) (hσ : GeometricWord.Admissible τ.toShape)
    (hbal : twiceExponent τ.toShape = 0) {I : ℕ}
    (hI : ∀ u w, τ.toShape.index u w ≤ I) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑ p ∈ singleCreatedTerms τ,
      |2 * termCoeff τ.toShape d m (none, some p.1, p.2.1) p.2.2| *
        shapeWeight d γ (singleCreatedFramed τ p).toShape) ≤
      32 * (τ.toShape.circles : ℝ) * (τ.toShape.circles + 1) *
        (((I + 2 : ℕ) : ℝ)^4 * (((I + 4).factorial : ℕ) : ℝ)^2 *
          Real.sqrt (hermiteFactorialWeight τ.toShape) *
            γ ^ (((τ.toShape.squares : ℝ) - 1) / 2) * (d : ℝ) ^ (-(1/2 : ℝ))) := by
  let K := ((I + 2 : ℕ) : ℝ)^4 * (((I + 4).factorial : ℕ) : ℝ)^2 *
    Real.sqrt (hermiteFactorialWeight τ.toShape) *
      γ ^ (((τ.toShape.squares : ℝ) - 1) / 2) * (d : ℝ) ^ (-(1/2 : ℝ))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  calc
    _ ≤ ∑ p ∈ singleCreatedTerms τ, 2 * K :=
      Finset.sum_le_sum (fun p hp => singleCreated_framedMass_le τ hσ hbal hI hd hm hγ0 hγ1 p hp)
    _ = ((singleCreatedTerms τ).card : ℝ) * (2 * K) := by simp
    _ ≤ (16 * (τ.toShape.circles : ℝ) * (τ.toShape.circles + 1)) * (2 * K) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast singleCreatedTerms_card_le τ
    _ = _ := by dsimp [K]; ring

end EllipsoidFitting.Graph.PatternExpansion

end
