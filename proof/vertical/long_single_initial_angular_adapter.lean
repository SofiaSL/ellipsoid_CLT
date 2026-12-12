import graph.vertical.initial.derivative.terminal
import graph.vertical.used.boundary_source_transport
import proof.vertical.long_single_initial_inverse_reduction
import proof.vertical.long_single_initial_root_moment
import graph.vertical.inverse.receiver
import graph.vertical.tail_variance
import proof.vertical.long_single_ward

/-!
# Long single initial angular adapter

This module collects the following parts, each in its own section:

- `long_single_initial_coordinate_probability`
- `long_single_initial_coordinate_moment`
- `long_single_initial_insertion_cutoff`
- `long_single_initial_inverse_casimir`
- `long_single_initial_prefix_probability`
- `long_single_initial_inverse_adapter`
- `long_single_initial_angular_adapter`
-/

/-! ## `long_single_initial_coordinate_probability` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialPrefixCoordinateMoment
open ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied MPInverse
  CompressedLiftGram UsedBoundaryMoments
variable {d m : ℕ}

theorem coordinateEnergy_integrable_of_isPolyFn
    (c : (Fin m → Fin d → ℝ) → Fin m → ℝ)
    (hc : ∀r, IsPolyFn (fun v => c v r)) (q : ℕ) :
    Integrable (fun v => (c v ⬝ᵥ c v)^q) (gaussianSample d m) := by
  have he : IsPolyFn (fun v : Fin m → Fin d → ℝ => c v ⬝ᵥ c v) := by
    unfold dotProduct
    exact IsPolyFn.sum Finset.univ (fun r _ => (hc r).mul (hc r))
  exact (he.pow q).integrable

/-- Combining the two actual coordinate fields costs a factor two in the
moment radius. No independence or termwise source expansion is used. -/
theorem integral_coordinateEnergy_add_sixteen_le
    (c z : (Fin m → Fin d → ℝ) → Fin m → ℝ) (M R : ℝ)
    (hc : Integrable (fun v => (c v ⬝ᵥ c v)^16) (gaussianSample d m))
    (hz : Integrable (fun v => (z v ⬝ᵥ z v)^16) (gaussianSample d m))
    (hMc : (∫v : Fin m → Fin d → ℝ, (c v ⬝ᵥ c v)^16 ∂gaussianSample d m) ≤ M*R^32)
    (hMz : (∫v : Fin m → Fin d → ℝ, (z v ⬝ᵥ z v)^16 ∂gaussianSample d m) ≤ M*R^32) :
    (∫v : Fin m → Fin d → ℝ, ((c v+z v) ⬝ᵥ (c v+z v))^16 ∂gaussianSample d m) ≤
      M*(2*R)^32 := by
  let w : Bool → (Fin m → Fin d → ℝ) → Fin m → ℝ := fun i => if i then c else z
  have hI (i : Bool) (_hi : i∈(Finset.univ : Finset Bool)) :
      Integrable (fun v : Fin m → Fin d → ℝ => (∑r : Fin m,(w i v r)^2)^16)
        (gaussianSample d m) := by
    cases i
    · simpa [w,dotProduct,pow_two] using hz
    · simpa [w,dotProduct,pow_two] using hc
  have hMom (i : Bool) (_hi : i∈(Finset.univ : Finset Bool)) :
      (∫v : Fin m → Fin d → ℝ, (∑r : Fin m,(w i v r)^2)^16 ∂gaussianSample d m) ≤ M*R^32 := by
    cases i
    · simpa [w,dotProduct,pow_two] using hMz
    · simpa [w,dotProduct,pow_two] using hMc
  have hh := integral_hilbert_sum_sixteen_le (gaussianSample d m)
    (Finset.univ : Finset Bool) w M R hI hMom
  simpa [w,dotProduct,pow_two,add_comm] using hh

/-- A coarse original-coordinate energy gate. It applies to the complete
signed initial vector, with any positive allocation of the failure budget. -/
theorem coordinateEnergy_failure_le
    (hd : 0< d) (c : (Fin m → Fin d → ℝ) → Fin m → ℝ)
    (hi : Integrable (fun v => (c v ⬝ᵥ c v)^16) (gaussianSample d m))
    {C F b : ℝ} (hF : 0< F) (hb : 0< b)
    (hMoment : (∫v : Fin m → Fin d → ℝ, (c v ⬝ᵥ c v)^16 ∂gaussianSample d m) ≤
      (d : ℝ)^49*(C*F)^32)
    (hnumeric : b*C^32 ≤ (d : ℝ)^77) :
    gaussianSample d m {v | F^2*(d : ℝ)^8 < c v ⬝ᵥ c v} ≤
      ENNReal.ofReal (1/(b*(d : ℝ)^2)) := by
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  let R : ℝ := F^2*(d : ℝ)^8
  have hR : 0< R := by dsimp [R]; positivity
  have hInt := hi.div_const (R^16)
  have hsub (v : Fin m → Fin d → ℝ) (hv : R< c v ⬝ᵥ c v) :
      1 ≤ (c v ⬝ᵥ c v)^16/R^16 := by
    apply (le_div_iff₀ (pow_pos hR _)).mpr
    simpa only [one_mul] using pow_le_pow_left₀ hR.le hv.le 16
  have hm := hInt.measure_le_integral (s := {v | R< c v ⬝ᵥ c v})
    (Filter.Eventually.of_forall (fun _ => div_nonneg (by positivity) (pow_nonneg hR.le 16))) hsub
  apply hm.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div]
  apply (div_le_div_of_nonneg_right hMoment (pow_nonneg hR.le 16)).trans
  have he : (d : ℝ)^49*(C*F)^32/R^16=C^32/(d : ℝ)^79 := by
    dsimp [R]
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul]
    field_simp [hF.ne',hdR.ne']
    ring
  rw [he]
  apply (div_le_div_iff₀ (pow_pos hdR _) (mul_pos hb (sq_pos_of_pos hdR))).mpr
  have hh := mul_le_mul_of_nonneg_right hnumeric (sq_nonneg (d : ℝ))
  convert hh using 1 <;> ring

/-- The existing finite-prefix contraction turns a moment of the actual
joint initial coordinates into a cutoff bound, retaining the literal cap
minus two and the original MP event. -/
theorem eventually_initialPrefixCutoffError_failure_le_of_coordinate_moment
    (κ : ℝ) (hκ : 1280≤κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m N : ℕ) (H : FramedCombination) (γ C F b : ℝ),
      1/4≤γ → γ≤3/4 → 0< F → 0< b →
      Integrable (fun v : Fin m → Fin d → ℝ =>
        (initialJointCoordinates H v ⬝ᵥ initialJointCoordinates H v)^16) (gaussianSample d m) →
      (∫v : Fin m → Fin d → ℝ,
        (initialJointCoordinates H v ⬝ᵥ initialJointCoordinates H v)^16 ∂gaussianSample d m) ≤
          (d : ℝ)^49*(C*F)^32 →
      b*C^32 ≤ (d : ℝ)^77 →
      gaussianSample d m {v |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (initialPrefixCutoffError H v γ (mpLongInverseCap κ d N-2))
          (F*(d : ℝ)^(-3/8 : ℝ))} ≤ ENNReal.ofReal (1/(b*(d : ℝ)^2)) := by
  filter_upwards [eventually_initialPrefixCutoffError_frob_le κ hκ,
    eventually_ge_atTop (4 : ℕ)] with d hcut hd4 m N H γ C F b hγ hγ1 hF hb hi hMoment hnumeric
  have hd : 0< d := by omega
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  have hs := coordinateEnergy_failure_le (d:=d) (m:=m) hd (initialJointCoordinates H)
    hi hF hb hMoment hnumeric
  apply (measure_mono (μ:=gaussianSample d m) ?_).trans hs
  intro v hv
  by_contra hnot
  have hgood : initialJointCoordinates H v ⬝ᵥ initialJointCoordinates H v ≤
      F^2*(d : ℝ)^8 := le_of_not_gt hnot
  have he := hcut m N H v γ hγ hγ1 hv.1
  change frobInner (initialPrefixCutoffError H v γ (mpLongInverseCap κ d N-2))
    (initialPrefixCutoffError H v γ (mpLongInverseCap κ d N-2)) ≤ _ at he
  have hcoarse := he.trans (terminal_energy_le_coarse_radius (by exact_mod_cast hd4) hgood)
  have hsym : (initialPrefixCutoffError H v γ (mpLongInverseCap κ d N-2)).IsSymm :=
    offdiagLift_isSymm v _
  exact hv.2 (QFBound_of_frobInner_self_le hsym
    (mul_nonneg hF.le (Real.rpow_nonneg hdR.le _)) hcoarse)

end EllipsoidFitting.Graph.RemainingScaffold.InitialPrefixCoordinateMoment

end

/-! ## `long_single_initial_coordinate_moment` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  GaussianPolynomialEnergy CompressedLiftGram
  RemainingScaffold.InitialPrefixCoordinateMoment
variable {d m Dv T : ℕ}

@[simp] theorem initialJointCoordinates_zero (v : Fin m → Fin d → ℝ) :
    initialJointCoordinates 0 v=0 := by
  simp only [initialJointCoordinates,sourceDerivativeInitialCoordinates,
    rootSingleCombinedInitialCoordinates,Finsupp.support_zero,Finset.sum_empty,neg_zero,add_zero]

@[simp] theorem initialPrefixCutoffError_zero (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    initialPrefixCutoffError 0 v γ L=0 := by
  simp only [initialPrefixCutoffError,initialJointCoordinates_zero,Matrix.mulVec_zero,map_zero]

theorem initialJointCoordinates_isPolyFn (H : FramedCombination)
    (hH : H∈horizontalSpace) (r : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => initialJointCoordinates H v r) :=
  (sourceDerivativeInitialCoordinates_isPolyFn H hH r).add
    (rootSingleCombinedInitialCoordinates_isPolyFn H r)

theorem initialJointCoordinates_energy_integrable (H : FramedCombination)
    (hH : H∈horizontalSpace) (q : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ =>
      (initialJointCoordinates H v ⬝ᵥ initialJointCoordinates H v)^q) (gaussianSample d m) :=
  coordinateEnergy_integrable_of_isPolyFn (initialJointCoordinates H)
    (initialJointCoordinates_isPolyFn H hH) q

/-- A full moment of the actual signed initial vector, combining the original
derivative coordinates and the literal root coordinates before any inverse
is applied. The logarithmic cutoff does not enter the source-degree cost. -/
theorem integral_initialJointCoordinates_sixteen_le
    (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2) :
    (∫v : Fin m → Fin d → ℝ,
      (initialJointCoordinates H v ⬝ᵥ initialJointCoordinates H v)^16 ∂gaussianSample d m) ≤
      (d : ℝ)^49*(8192*(Dv+2 : ℝ)^2*(A*4^Dv))^32 := by
  have hder := integral_sourceDerivativeInitialCoordinates_sixteen_le
    (d:=d) (m:=m) (Dv:=Dv) (T:=T) hd hm H hH hsize hA hL1 hγ hγ1 hcal hsmall
  have hroot := integral_rootSingleCombinedInitialCoordinates_sixteen_le
    (d:=d) (m:=m) (Dv:=Dv) (T:=T) hd hm H hH hsize hA hL1 hγ hγ1 hcal hsmall
  let R : ℝ := 4096*(Dv+2 : ℝ)^2*(A*4^Dv)
  have hder' : (∫v : Fin m → Fin d → ℝ,
      (sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v)^16
        ∂gaussianSample d m) ≤ (d : ℝ)^49*R^32 := by
    apply hder.trans
    dsimp only [R]
    gcongr
    linarith only
  have hs := integral_coordinateEnergy_add_sixteen_le
    (sourceDerivativeInitialCoordinates H) (rootSingleCombinedInitialCoordinates H)
    ((d : ℝ)^49) R
    (sourceDerivativeInitialCoordinates_energy_integrable H hH 16)
    (rootSingleCombinedInitialCoordinates_energy_integrable H 16) hder' hroot
  have hR : 2*R=8192*(Dv+2 : ℝ)^2*(A*4^Dv) := by dsimp only [R];ring
  simpa only [initialJointCoordinates,hR] using hs

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `long_single_initial_insertion_cutoff` -/

section

open Matrix MeasureTheory Filter Topology
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.H2Covariance
open OriginalEstimatesProof

/-- The proved inverse-cube eighth-moment tail pays any fixed positive
inverse-square failure share by enlarging only the eventual dimension. -/
theorem eventually_h2Gram_norm_failure_le_fraction (b : ℕ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 0 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | 2 < ‖h2Gram v‖} ≤
        ENNReal.ofReal (1/((b : ℝ)*(d : ℝ)^2)) := by
  filter_upwards [eventually_ge_atTop (max 1 (b*h2EighthWickConstant))]
    with d hd m γ hcal hγ0 hγ1
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hmR : (m : ℝ) ≤ (d : ℝ)^2 := by
    have hr : (m : ℝ)/(d : ℝ)^2 ≤ 1 := by linarith
    simpa only [one_mul] using (div_le_iff₀ (sq_pos_of_pos hdR)).mp hr
  have hm : m ≤ d^2 := by exact_mod_cast hmR
  have hc : (b : ℝ)*h2EighthWickConstant ≤ d := by
    exact_mod_cast (show b*h2EighthWickConstant ≤ d by omega)
  calc
    _ ≤ gaussianSample d m {v | 1 < ‖centeredH2Gram v‖} := by
      apply measure_mono
      intro v hv
      by_contra hn
      exact (not_lt_of_ge (h2Gram_norm_le_two_of_centered hdpos hcal hγ0 hγ1 v
        (le_of_not_gt hn))) hv
    _ ≤ ENNReal.ofReal ((h2EighthWickConstant : ℝ)/(d : ℝ)^3) :=
      centeredH2Gram_norm_failure_le hdpos hm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_div_iff₀ (pow_pos hdR 3) (mul_pos hbR (sq_pos_of_pos hdR))).mpr
      have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg (d : ℝ))
      nlinarith only [hh]

end EllipsoidFitting.Graph.H2Covariance

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof Quantitative HorizontalMPEvolution
  CompressedLiftGram MPInverse MPInsertion WrapTelescope

/-- Even the coarse N <= log d consequence of the original budget funds
the actual insertion cutoff radius, including N=0. -/
theorem insertion_cutoff_radius_le_tail {d N Dv : ℕ} (hd : 3 ≤ d)
    (hbudget : (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ))
    {R : ℝ} (hR : 0 ≤ R) :
    8*R/(d : ℝ)^6 ≤ (1+R)*tailEnvelope (1/16) N := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hN : (N : ℝ) ≤ Real.log (d : ℝ) := by
    unfold rawVertexBudget at hbudget
    push_cast at hbudget
    linarith only [hbudget,Nat.cast_nonneg Dv (α:=ℝ),Nat.cast_nonneg N (α:=ℝ)]
  have hlog16 : Real.log (16 : ℝ) ≤ 4 := by
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have he : Real.log (16 : ℝ)=4*Real.log 2 := by
      rw [show (16 : ℝ)=2^4 by norm_num,Real.log_pow]
      norm_num
    rw [he]
    linarith
  have hpow : (16 : ℝ)^N ≤ (d : ℝ)^4 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    have hh := mul_le_mul_of_nonneg_left hlog16 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    norm_num only [Nat.cast_ofNat]
    nlinarith only [hh,hN]
  have hinv : 1/(d : ℝ)^4 ≤ (1/16 : ℝ)^N := by
    rw [one_div,one_div,inv_pow]
    exact inv_le_inv₀ (by positivity) (by positivity) |>.mpr hpow
  have hsmall : 8/(d : ℝ)^6 ≤ 1/(d : ℝ)^4 := by
    apply (div_le_div_iff₀ (pow_pos hdR 6) (pow_pos hdR 4)).mpr
    have hh : (8 : ℝ) ≤ (d : ℝ)^2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hh (pow_nonneg hdR.le 4)
    nlinarith only [hm]
  have htail : (1/16 : ℝ)^N ≤ tailEnvelope (1/16) N := by
    unfold tailEnvelope
    exact le_mul_of_one_le_left (by positivity)
      (by have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
  calc
    _ = R*(8/(d : ℝ)^6) := by ring
    _ ≤ R*tailEnvelope (1/16) N :=
      mul_le_mul_of_nonneg_left (hsmall.trans (hinv.trans htail)) hR
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by unfold tailEnvelope;positivity)

/-- A closed quantitative error term of step 01: the actual insertion
truncation has the original radius and only the original source/MP gates.
The H₂ window is supplied internally, at any fixed chosen failure share. -/
theorem eventually_insertionCutoffError_failure_le
    {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) (κ : ℝ) (hκ : 1280 ≤ κ)
    (b : ℕ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
        QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
          (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
        ¬QFBound (insertionCutoffError H v (γ d) (mpLongInverseCap κ d N-2))
          (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A+
            (1+RH)*tailEnvelope (1/16) N)} ≤
          ENNReal.ofReal (1/((b : ℝ)*(d : ℝ)^2)) := by
  filter_upwards [eventually_insertionCutoffError_qfBound κ hκ,
    H2Covariance.eventually_h2Gram_norm_failure_le_fraction b hb,
    h.calibrated,h.aspect_range,eventually_ge_atTop (3 : ℕ)]
    with d herr hH2 hcal hwindow hd H N Dv A RH hH hA hRH hbudget
  have hcal' : 2*((m d : ℝ)/(d : ℝ)^2)=γ d := by rw [hcal,aspect];ring
  have hnoise : 0 ≤ rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A := by
    unfold rawGraphNoise
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (coefficientMomentFactor_nonneg (by unfold rawCoefficientBudget;positivity) _)
  apply (measure_mono ?_).trans (hH2 (m d) (γ d) hcal' (by linarith [hwindow.1]) hwindow.2)
  rintro v ⟨hsource,hMP,hbad⟩
  by_contra hcov
  have hg := herr (m d) N H v (γ d) RH hcal' hwindow.1 hwindow.2 hMP
    (le_of_not_gt hcov) hRH hsource
  exact hbad (hg.mono ((insertion_cutoff_radius_le_tail hd hbudget hRH).trans
    (le_add_of_nonneg_left hnoise)))

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `long_single_initial_inverse_casimir` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
variable {d m : ℕ}

noncomputable def angularGramSecondDirection (v : Fin m → Fin d → ℝ)
    (a b : Fin d) : Mat m :=
  evalPolyMatrix (fun rc => v rc.1 rc.2)
    (angularPolyMatrix a b (angularPolyMatrix a b (offdiagGramPolynomial d m)))

noncomputable def inverseAngularKernelHessian (v : Fin m → Fin d → ℝ)
    (a b : Fin d) : Mat m :=
  (2 : ℝ) • ((offdiagGram v)⁻¹*angularGramDirection v a b*(offdiagGram v)⁻¹*
    angularGramDirection v a b*(offdiagGram v)⁻¹)

noncomputable def inverseAngularSecondResponse (v : Fin m → Fin d → ℝ)
    (a b : Fin d) : Mat m :=
  inverseAngularKernelHessian v a b-
    (offdiagGram v)⁻¹*angularGramSecondDirection v a b*(offdiagGram v)⁻¹

/-- These are actual inverse second derivatives for the matrix path with
the two literal angular Gram jets, rather than a substituted polynomial. -/
theorem inverseAngularSecondResponse_is_second_derivative
    (v : Fin m → Fin d → ℝ) (hu : IsUnit (offdiagGram v).det) (a b : Fin d) :
    HasDerivAt (fun t => deriv (fun s =>
      (quadraticMatrixCurve (offdiagGram v) (angularGramDirection v a b)
        (angularGramSecondDirection v a b) s)⁻¹) t)
      (inverseAngularSecondResponse v a b) 0 :=
  hasDerivAt_deriv_inverse_quadratic _ _ _ hu

theorem sum_angularGramSecondDirection (hd : d≠0) (v : Fin m → Fin d → ℝ) :
    (∑a : Fin d,∑b : Fin d,angularGramSecondDirection v a b)=
      (8*(d : ℝ)) • (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)-
        (16 : ℝ) • offdiagGram v := by
  apply Matrix.ext
  intro r s
  simp only [Matrix.sum_apply,angularGramSecondDirection,evalPolyMatrix_apply,
    angularPolyMatrix_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  exact angularCasimir_offdiagGram hd v r s

/-- Exact inverse Casimir. The two ordered first-direction factors survive
in the kernel Hessian; the second Gram direction isolates the actual middle
feature insertion. -/
theorem inverseAngularCasimir (hd : d≠0) (v : Fin m → Fin d → ℝ)
    (hu : IsUnit (offdiagGram v).det) :
    (8*(d : ℝ)) • ((offdiagGram v)⁻¹*
      (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)*(offdiagGram v)⁻¹)=
      (16 : ℝ) • (offdiagGram v)⁻¹+
        (∑a : Fin d,∑b : Fin d,inverseAngularKernelHessian v a b)-
        (∑a : Fin d,∑b : Fin d,inverseAngularSecondResponse v a b) := by
  have hs : (∑a : Fin d,∑b : Fin d,(offdiagGram v)⁻¹*
      angularGramSecondDirection v a b*(offdiagGram v)⁻¹)=
      (8*(d : ℝ)) • ((offdiagGram v)⁻¹*
        (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)*(offdiagGram v)⁻¹)-
        (16 : ℝ) • (offdiagGram v)⁻¹ := by
    calc
      _=(offdiagGram v)⁻¹*(∑a : Fin d,∑b : Fin d,angularGramSecondDirection v a b)*
          (offdiagGram v)⁻¹ := by simp only [Matrix.mul_sum,Matrix.sum_mul]
      _=_ := by
        rw [sum_angularGramSecondDirection hd v]
        simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,
          Matrix.nonsing_inv_mul _ hu,one_mul]
  simp only [inverseAngularSecondResponse,Finset.sum_sub_distrib]
  rw [hs]
  module

/-- The exact Casimir acts on the actual signed source and actual joint
initial coordinates. This keeps the inverse receiver, its kernel Hessian,
and its complete second response explicit; it asserts no gated IBP. -/
theorem initialInverseResidual_angular_identity (hd : d≠0)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (hu : IsUnit (offdiagGram v).det) :
    (8*(d : ℝ)) • initialInverseResidual H v=
      (8*(d : ℝ)) • offdiagLift v ((offdiagGram v)⁻¹*ᵥinitialJointCoordinates H v)+
      (16 : ℝ) • offdiagLift v ((offdiagGram v)⁻¹*ᵥconstraintMap v (evaluateFramed v H))+
      offdiagLift v ((∑a : Fin d,∑b : Fin d,inverseAngularKernelHessian v a b)*ᵥ
        constraintMap v (evaluateFramed v H))-
      offdiagLift v ((∑a : Fin d,∑b : Fin d,inverseAngularSecondResponse v a b)*ᵥ
        constraintMap v (evaluateFramed v H)) := by
  have hs := congrArg (fun M : Mat m => offdiagLift v (M*ᵥconstraintMap v (evaluateFramed v H)))
    (inverseAngularCasimir hd v hu)
  simp only [Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.sub_mulVec,
    map_smul,map_add,map_sub] at hs
  unfold initialInverseResidual
  rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,map_add,smul_add,hs]
  abel

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `long_single_initial_prefix_probability` -/

section

open Matrix Polynomial MeasureTheory Filter
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  CompressedLiftGram MPInverse Quantitative VerticalCoarseEnvelope
  RemainingScaffold.InitialPrefixCoordinateMoment VerticalLongFiniteCoefficients

/-- The actual full initial prefix has a closed truncation probability
bound at the original radius and literal cap minus two. The source and
root coordinate moments are supplied internally, without a source-value gate. -/
theorem eventually_initialPrefixCutoffError_failure_le
    (κ : ℝ) (hκ : 1280≤κ) (b : ℕ) (hb : 0< b) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      HorizontalBudget H Dv A → 0≤ A → 1≤ q →
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      ∀m : ℕ, (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4≤γ → γ≤3/4 →
      gaussianSample d m {v |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (initialPrefixCutoffError H v γ (mpLongInverseCap κ d N-2))
          (rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N)} ≤
        ENNReal.ofReal (1/((b : ℝ)*(d : ℝ)^2)) := by
  filter_upwards [eventually_initialPrefix_source_metadata 8192 2 b (by norm_num),
    eventually_initialPrefixCutoffError_failure_le_of_coordinate_moment κ hκ]
    with d hmeta hcut H N Dv q A γ hH hA hq hbudget m hcal hγ hγ1
  obtain ⟨hd4,_hdim,hsmall,hnum⟩ := hmeta N Dv hbudget
  have hd : 0< d := by omega
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  let F : ℝ := A*4^Dv
  have hRad : F*(d : ℝ)^(-3/8 : ℝ) ≤
      rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N := by
    apply le_trans _ (coarse_radius_le_original_noise_add_tail hA hq)
    dsimp only [F]
    gcongr
    norm_num
  by_cases hAz : A=0
  · have hHz : H=0 := eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    have hRnonneg : 0≤ rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N :=
      (show 0≤ F*(d : ℝ)^(-3/8 : ℝ) by dsimp only [F]; positivity).trans hRad
    have he : {v : Fin m → Fin d → ℝ |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (initialPrefixCutoffError H v γ (mpLongInverseCap κ d N-2))
          (rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N)}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      apply hv.2
      rw [hHz,initialPrefixCutoffError_zero]
      exact QFBound.zero hRnonneg
    rw [he,measure_empty]
    exact bot_le
  have hF : 0< F := by
    dsimp only [F]
    exact mul_pos (lt_of_le_of_ne hA (Ne.symm hAz)) (by positivity)
  have hm : (m : ℝ)≤(d : ℝ)^2 := by
    have hr : (m : ℝ)/(d : ℝ)^2≤1 := by linarith only [hcal,hγ1]
    simpa only [one_mul] using (div_le_iff₀ (sq_pos_of_pos hdR)).mp hr
  have hMoment := integral_initialJointCoordinates_sixteen_le
    (d:=d) (m:=m) (Dv:=Dv) (T:=mpLongInverseCap 0 d N) hd hm H hH.1 hH.2.1 hA hH.2.2
    (by linarith only [hγ] : 0≤γ) hγ1 hcal hsmall
  have hs := hcut m N H γ (8192*(Dv+2 : ℝ)^2) F b hγ hγ1 hF
    (by exact_mod_cast hb) (initialJointCoordinates_energy_integrable H hH.1 16) hMoment hnum
  apply (measure_mono (μ:=gaussianSample d m) ?_).trans hs
  rintro v ⟨hMP,hbad⟩
  exact ⟨hMP,fun hg => hbad (hg.mono hRad)⟩

/-- The completed prefix error in the original step-01 event. Any fixed
positive inverse-square failure share can be chosen for the assembly. -/
theorem initialPrefixCutoffError_failure_of_admissible
    {ε : ℝ} {a : ℕ} {m : ℕ→ℕ} {γ : ℕ→ℝ}
    (h : AdmissibleFamily ε a m γ) (κ : ℝ) (hκ : 1280≤κ) (b : ℕ) (hb : 0< b) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
      HorizontalBudget H Dv A → 0≤ A → 0≤ RH →
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
        QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
          (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
        ¬QFBound (initialPrefixCutoffError H v (γ d) (mpLongInverseCap κ d N-2))
          (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A+
            (1+RH)*tailEnvelope (1/16) N)} ≤
        ENNReal.ofReal (1/((b : ℝ)*(d : ℝ)^2)) := by
  filter_upwards [eventually_initialPrefixCutoffError_failure_le κ hκ b hb,
    h.calibrated,h.aspect_range,eventually_sharpenedTraceOrder ε]
    with d hbound hcal hwindow horder H N Dv A RH hH hA hRH hbudget
  have hcal' : (m d : ℝ)/(d : ℝ)^2=γ d/2 := by rw [hcal,aspect];ring
  have hq : 1 ≤ sharpenedTraceOrder ε d := by have hh := horder.2.1;omega
  have hh := hbound H N Dv (sharpenedTraceOrder ε d) A (γ d) hH hA hq hbudget
    (m d) hcal' hwindow.1 hwindow.2
  apply (measure_mono (μ:=gaussianSample d (m d)) ?_).trans hh
  rintro v ⟨_hsource,hMP,hbad⟩
  refine ⟨hMP,fun hg => hbad (hg.mono ?_)⟩
  have htail : 0≤ tailEnvelope (1/16 : ℝ) N := by unfold tailEnvelope;positivity
  nlinarith only [hRH,htail]

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `long_single_initial_inverse_adapter` -/

section

open Matrix Polynomial MeasureTheory Filter
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion
open ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
  CompressedLiftGram MPInverse MPInsertion WrapTelescope
variable {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}

/-- The only remaining analytic estimate for step 01. The actual inverse
residual has no finite cutoff, and all source and MP gates remain original. -/
def InitialInverseResidualEstimate (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ) (C r : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
    HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
    (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
    gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
      ¬QFBound (initialInverseResidual H v)
        (C*(rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A+
          (1+RH)*tailEnvelope r N))} ≤ ENNReal.ofReal (1/(128*(d : ℝ)^2))

/-- Both literal cutoff errors are supplied by proved estimates. The
remaining inverse residual spends 1/128 and the cutoffs spend 1/256 each. -/
theorem initialInsertion_of_initialInverseResidual
    (h : AdmissibleFamily ε a m γ) {κ C r : ℝ}
    (hκ : 1280 ≤ κ) (hC : 0< C) (hr : 0< r) (_hr1 : r<1)
    (hInverse : InitialInverseResidualEstimate ε m γ C r) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
        QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
          (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
        ¬QFBound
          (aeval (offdiagLiftConstraint v)
            (rawPrimitivePrefixPolynomial (γ d) (mpLongInverseCap κ d N-2+1))
            (sourceDerivativeInitial H v+rootSingleCombinedInitial H v)-
            actualFeatureInsertionLift v (γ d) (mpLongInverseCap κ d N-2) (evaluateFramed v H))
          ((C+2)*(rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A+
            (1+RH)*tailEnvelope (max r (1/16)) N))} ≤ ENNReal.ofReal (2/(128*(d : ℝ)^2)) := by
  filter_upwards [hInverse,initialPrefixCutoffError_failure_of_admissible h κ hκ 256 (by decide),
    eventually_insertionCutoffError_failure_le h κ hκ 256 (by decide)]
    with d hi hp hj H N Dv A RH hH hA hRH hbudget
  let noise := rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A
  let B := noise+(1+RH)*tailEnvelope (max r (1/16)) N
  let Ri := C*(noise+(1+RH)*tailEnvelope r N)
  let Rc := noise+(1+RH)*tailEnvelope (1/16) N
  let InverseBad : Set (Fin (m d) → Fin d → ℝ) := {v |
    QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
      (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
    ¬QFBound (initialInverseResidual H v) Ri}
  let PrefixBad : Set (Fin (m d) → Fin d → ℝ) := {v |
    QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
      (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
    ¬QFBound (initialPrefixCutoffError H v (γ d) (mpLongInverseCap κ d N-2)) Rc}
  let InsertionBad : Set (Fin (m d) → Fin d → ℝ) := {v |
    QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
      (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
    ¬QFBound (insertionCutoffError H v (γ d) (mpLongInverseCap κ d N-2)) Rc}
  have htail {s : ℝ} (hs : 0 ≤ s) (hle : s ≤ max r (1/16)) :
      tailEnvelope s N ≤ tailEnvelope (max r (1/16)) N := by
    unfold tailEnvelope
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hle N) (by positivity)
  have hRi : Ri ≤ C*B := mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (htail hr.le (le_max_left _ _))
      (by linarith only [hRH] : 0 ≤ 1+RH))) hC.le
  have hRc : Rc ≤ B := add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (htail (by norm_num : (0 : ℝ) ≤ 1/16) (le_max_right _ _))
    (by linarith only [hRH] : 0 ≤ 1+RH))
  have hsum : Ri+Rc+Rc ≤ (C+2)*B := by nlinarith only [hRi,hRc]
  have hsub : {v : Fin (m d) → Fin d → ℝ |
      QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
      ¬QFBound
        (aeval (offdiagLiftConstraint v)
          (rawPrimitivePrefixPolynomial (γ d) (mpLongInverseCap κ d N-2+1))
          (sourceDerivativeInitial H v+rootSingleCombinedInitial H v)-
          actualFeatureInsertionLift v (γ d) (mpLongInverseCap κ d N-2) (evaluateFramed v H))
        ((C+2)*B)} ⊆ (InverseBad∪PrefixBad)∪InsertionBad := by
    rintro v ⟨hsource,hMP,hbad⟩
    by_cases hInv : QFBound (initialInverseResidual H v) Ri
    · by_cases hPre : QFBound (initialPrefixCutoffError H v (γ d) (mpLongInverseCap κ d N-2)) Rc
      · by_cases hIns : QFBound (insertionCutoffError H v (γ d) (mpLongInverseCap κ d N-2)) Rc
        · have hh := ((hInv.add hPre).sub hIns).mono hsum
          rw [←initial_minus_insertion_eq_inverse_residual_and_cutoffs H v (γ d)
            (mpLongInverseCap κ d N-2)] at hh
          exact (hbad hh).elim
        · exact Or.inr ⟨hsource,hMP,hIns⟩
      · exact Or.inl (Or.inr ⟨hsource,hMP,hPre⟩)
    · exact Or.inl (Or.inl ⟨hsource,hMP,hInv⟩)
  have hi' : gaussianSample d (m d) InverseBad ≤ ENNReal.ofReal (1/(128*(d : ℝ)^2)) :=
    hi H N Dv A RH hH hA hRH hbudget
  have hp' : gaussianSample d (m d) PrefixBad ≤ ENNReal.ofReal (1/(256*(d : ℝ)^2)) :=
    hp H N Dv A RH hH hA hRH hbudget
  have hj' : gaussianSample d (m d) InsertionBad ≤ ENNReal.ofReal (1/(256*(d : ℝ)^2)) :=
    hj H N Dv A RH hH hA hRH hbudget
  have hu := (measure_mono (μ:=gaussianSample d (m d)) hsub).trans
    ((measure_union_le (InverseBad∪PrefixBad) InsertionBad).trans
      (add_le_add ((measure_union_le InverseBad PrefixBad).trans (add_le_add hi' hp')) hj'))
  have htotal : (ENNReal.ofReal (1/(128*(d : ℝ)^2))+ENNReal.ofReal (1/(256*(d : ℝ)^2)))+
      ENNReal.ofReal (1/(256*(d : ℝ)^2)) = ENNReal.ofReal (2/(128*(d : ℝ)^2)) := by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),
      ←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  simpa only [B,noise,htotal] using hu

/-- Uniform cutoff constants for the original step-01 conclusion follow
from the single cap-independent inverse estimate. -/
theorem initialInsertion_exists_of_initialInverseResidual
    (h : AdmissibleFamily ε a m γ)
    (hInverse : ∃ C r : ℝ, 0< C ∧ 0< r ∧ r<1 ∧ InitialInverseResidualEstimate ε m γ C r) :
    ∃ κ₀ : ℝ, 1280 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      ∃ C r : ℝ, 0< C ∧ 0< r ∧ r<1 ∧
        ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
          HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
          (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
          gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
            QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
              (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
            ¬QFBound
              (aeval (offdiagLiftConstraint v)
                (rawPrimitivePrefixPolynomial (γ d) (mpLongInverseCap κ d N-2+1))
                (sourceDerivativeInitial H v+rootSingleCombinedInitial H v)-
                actualFeatureInsertionLift v (γ d) (mpLongInverseCap κ d N-2) (evaluateFramed v H))
              (C*(rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A+
                (1+RH)*tailEnvelope r N))} ≤ ENNReal.ofReal (2/(128*(d : ℝ)^2)) := by
  obtain ⟨C,r,hC,hr,hr1,hi⟩ := hInverse
  refine ⟨1280,le_rfl,?_⟩
  intro κ hκ
  refine ⟨C+2,max r (1/16),by positivity,lt_of_lt_of_le hr (le_max_left _ _),
    max_lt hr1 (by norm_num),?_⟩
  exact initialInsertion_of_initialInverseResidual h hκ hC hr hr1 hi

end EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

end

/-! ## `long_single_initial_angular_adapter` -/

section

open Matrix Polynomial MeasureTheory Filter
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion
open ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied Quantitative
  MPInsertion.GaussianIBP CompressedLiftGram MPInverse
  VerticalLong.SingleHitDefect
variable {d m : ℕ}

/-- The three actual inverse-receiver terms still requiring cancellation.
The separately bounded scalar inverse-source contact is excluded exactly. -/
noncomputable def angularCancellationResidual (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  offdiagLift v ((offdiagGram v)⁻¹*ᵥinitialJointCoordinates H v)+
    (8*(d : ℝ))⁻¹ • offdiagLift v
      (((∑a : Fin d,∑b : Fin d,inverseAngularKernelHessian v a b)-
        (∑a : Fin d,∑b : Fin d,inverseAngularSecondResponse v a b))*ᵥ
        constraintMap v (evaluateFramed v H))

theorem initialInverseResidual_eq_scaled_source_add_angularCancellation
    (hd : d≠0) (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (hu : IsUnit (offdiagGram v).det) :
    initialInverseResidual H v=scaledInverseSource H v+angularCancellationResidual H v := by
  have hh := congrArg (fun M : Mat d => (8*(d : ℝ))⁻¹ • M)
    (initialInverseResidual_angular_identity hd H v hu)
  have hdR : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd
  have hi : (8*(d : ℝ))⁻¹*(8*(d : ℝ))=1 := inv_mul_cancel₀ (by positivity)
  have hs : (8*(d : ℝ))⁻¹*16=2/(d : ℝ) := by field_simp;ring
  simp only [smul_add,smul_sub,smul_smul,hi,hs,one_smul] at hh
  unfold scaledInverseSource angularCancellationResidual
  rw [constraintImage_apply,Matrix.sub_mulVec,map_sub,smul_sub,hh]
  abel

/-- Only the displayed actual three-term cancellation remains. Original
source, MP, and vertex-budget gates and the signed source are retained. -/
def InitialAngularCancellationEstimate (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ)
    (C r : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
    HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
    (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
    gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
      ¬QFBound (angularCancellationResidual H v)
        (C*(rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A+
          (1+RH)*tailEnvelope r N))} ≤ ENNReal.ofReal (1/(256*(d : ℝ)^2))

variable {ε : ℝ} {a : ℕ} {sampleSize : ℕ → ℕ} {γ : ℕ → ℝ}

/-- The proved inverse-source contact pays half of the original inverse
failure budget. The other half is the actual angular cancellation field. -/
theorem initialInverseResidualEstimate_of_initialAngularCancellation
    (h : AdmissibleFamily ε a sampleSize γ) {C r : ℝ} (hC : 0< C) (hr : 0< r)
    (hCancel : InitialAngularCancellationEstimate ε sampleSize γ C r) :
    InitialInverseResidualEstimate ε sampleSize γ (C+8) (max r (1/16)) := by
  unfold InitialInverseResidualEstimate
  filter_upwards [hCancel,eventually_scaledInverseSource_failure_le 256 (by decide),
    h.calibrated,h.aspect_range,eventually_sharpenedTraceOrder ε]
    with d hc hs hcal hwindow horder H N Dv A RH hH hA hRH hbudget
  have hcal' : (sampleSize d : ℝ)/(d : ℝ)^2=γ d/2 := by rw [hcal,aspect];ring
  have hq : 1 ≤ sharpenedTraceOrder ε d := horder.2.1
  have hsourceBound := hs H N Dv (sharpenedTraceOrder ε d) A (γ d) hH hA hq hbudget
    (sampleSize d) hcal' hwindow.1 hwindow.2
  let noise := rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A
  let B := noise+(1+RH)*tailEnvelope (max r (1/16)) N
  let Rc := C*(noise+(1+RH)*tailEnvelope r N)
  let Rs := 8*(noise+tailEnvelope (1/16) N)
  let CancelBad : Set (Fin (sampleSize d) → Fin d → ℝ) := {v |
    QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v-(1+γ d) • (1 : Mat (sampleSize d)))
      (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
    ¬QFBound (angularCancellationResidual H v) Rc}
  let SourceBad : Set (Fin (sampleSize d) → Fin d → ℝ) := {v |
    QFBound (offdiagGram v-(1+γ d) • (1 : Mat (sampleSize d)))
      (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
    ¬QFBound (scaledInverseSource H v) Rs}
  have htail {s : ℝ} (hs0 : 0 ≤ s) (hle : s ≤ max r (1/16)) :
      tailEnvelope s N ≤ tailEnvelope (max r (1/16)) N := by
    unfold tailEnvelope
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hle N) (by positivity)
  have hRc : Rc ≤ C*B := mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (htail hr.le (le_max_left _ _))
      (by linarith only [hRH] : 0 ≤ 1+RH))) hC.le
  have htail0 : 0 ≤ tailEnvelope (max r (1/16)) N := by
    unfold tailEnvelope
    exact mul_nonneg (by positivity) (pow_nonneg (hr.le.trans (le_max_left _ _)) _)
  have htailRH : tailEnvelope (1/16 : ℝ) N ≤ (1+RH)*tailEnvelope (max r (1/16)) N := by
    apply (htail (by norm_num) (le_max_right _ _)).trans
    exact le_mul_of_one_le_left htail0 (by linarith only [hRH])
  have hRs : Rs ≤ 8*B := mul_le_mul_of_nonneg_left (add_le_add le_rfl htailRH) (by norm_num)
  have hsum : Rs+Rc ≤ (C+8)*B := by nlinarith only [hRs,hRc]
  have hsub : {v : Fin (sampleSize d) → Fin d → ℝ |
      QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v-(1+γ d) • (1 : Mat (sampleSize d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
      ¬QFBound (initialInverseResidual H v) ((C+8)*B)} ⊆ CancelBad∪SourceBad := by
    rintro v ⟨hsource,hMP,hbad⟩
    by_cases hCan : QFBound (angularCancellationResidual H v) Rc
    · by_cases hSrc : QFBound (scaledInverseSource H v) Rs
      · have hsplit := initialInverseResidual_eq_scaled_source_add_angularCancellation
          (Nat.ne_of_gt horder.1) H v (isUnit_det_of_mp_window hwindow.1 hwindow.2 hMP)
        have hh := (hSrc.add hCan).mono hsum
        rw [←hsplit] at hh
        exact (hbad hh).elim
      · exact Or.inr ⟨hMP,hSrc⟩
    · exact Or.inl ⟨hsource,hMP,hCan⟩
  have hc' : gaussianSample d (sampleSize d) CancelBad ≤ ENNReal.ofReal (1/(256*(d : ℝ)^2)) :=
    hc H N Dv A RH hH hA hRH hbudget
  have hs' : gaussianSample d (sampleSize d) SourceBad ≤ ENNReal.ofReal (1/(256*(d : ℝ)^2)) :=
    hsourceBound
  have hu := (measure_mono (μ:=gaussianSample d (sampleSize d)) hsub).trans
    ((measure_union_le CancelBad SourceBad).trans (add_le_add hc' hs'))
  have htotal : ENNReal.ofReal (1/(256*(d : ℝ)^2))+ENNReal.ofReal (1/(256*(d : ℝ)^2))=
      ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  simpa only [B,noise,htotal] using hu

theorem initialInverseResidual_exists_of_initialAngularCancellation
    (h : AdmissibleFamily ε a sampleSize γ)
    (hCancel : ∃ C r : ℝ, 0< C ∧ 0< r ∧ r<1 ∧
      InitialAngularCancellationEstimate ε sampleSize γ C r) :
    ∃ C r : ℝ, 0< C ∧ 0< r ∧ r<1 ∧ InitialInverseResidualEstimate ε sampleSize γ C r := by
  obtain ⟨C,r,hC,hr,hr1,hc⟩ := hCancel
  refine ⟨C+8,max r (1/16),by positivity,lt_of_lt_of_le hr (le_max_left _ _),
    max_lt hr1 (by norm_num),?_⟩
  exact initialInverseResidualEstimate_of_initialAngularCancellation h hC hr hc

end EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

end
