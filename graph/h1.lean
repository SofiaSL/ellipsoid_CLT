import graph.h2.centered_generated_label_equiv
import graph.vertical.original_source_ibp
import graph.polynomial.matrix_norm_moments

/-!
# H1

This module collects the following parts, each in its own section:

- `covariance_wick`
- `covariance_moment`
- `covariance_probability`
-/

/-! ## `covariance_wick` -/

section

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.H1Covariance
open InitialWrapHermite H2Covariance Wick

abbrev H1RawPairing (k : ℕ) := Wick.Pairing (id : H2TraceFactor k → H2TraceFactor k)

abbrev CenteredH1TracePairing {k d m : ℕ} (l : H2TraceRawLabels k d m) :=
  {P : H1RawPairing k // PreservesPartition (h2TraceCoordinate l) P ∧
    isolatedCopies (fun a : H2TraceFactor k => a.1) P = ∅}

abbrev CenteredH1TraceWickConfiguration (k d m : ℕ) :=
  Σl : H2TraceLabels k d m, CenteredH1TracePairing l.val

noncomputable instance h1RawPairingFintype (k : ℕ) : Fintype (H1RawPairing k) :=
  Fintype.ofFinite _
noncomputable instance centeredH1TracePairingFintype {k d m : ℕ}
    (l : H2TraceRawLabels k d m) : Fintype (CenteredH1TracePairing l) :=
  Fintype.ofFinite _

/-- Duplicate each genuine Gaussian slot, keeping its copy bit. -/
def duplicatePairing {k : ℕ} (P : H1RawPairing k) : H2RawPairing k :=
  ⟨Equiv.prodCongr P.val (Equiv.refl _),
    (fun a => Prod.ext (P.property.1 a.1) rfl), fun a => P.property.2 a.1⟩

theorem duplicatePairing_injective {k : ℕ} :
    Function.Injective (duplicatePairing (k := k)) := by
  intro P Q h
  apply Wick.Pairing.ext
  intro a
  exact congrArg (fun R : H2RawPairing k => (R.val (a, 0)).1) h

def duplicateCenteredPairing {k d m : ℕ} {l : H2TraceRawLabels k d m}
    (P : CenteredH1TracePairing l) : CenteredH2TracePairing l := by
  refine ⟨duplicatePairing P.val, (fun a => P.property.1 a.1), ?_⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨a, ha, hne⟩ := crossing_of_no_isolated
    (fun a : H2TraceFactor k => a.1) P.val P.property.2 b
  exact hne ((Finset.mem_filter.mp hb).2 (a, 0) ha)

theorem duplicateCenteredPairing_injective {k d m : ℕ} (l : H2TraceRawLabels k d m) :
    Function.Injective (duplicateCenteredPairing (l := l)) := by
  intro P Q h
  apply Subtype.ext
  exact duplicatePairing_injective (congrArg Subtype.val h)

theorem centeredH1Pairing_card_le {k d m : ℕ} (l : H2TraceRawLabels k d m) :
    Nat.card (CenteredH1TracePairing l) ≤ Nat.card (CenteredH2TracePairing l) :=
  Nat.card_le_card_of_injective _ (duplicateCenteredPairing_injective l)

theorem centeredH1Configuration_card_le (k d m : ℕ) :
    Nat.card (CenteredH1TraceWickConfiguration k d m) ≤
      Nat.card (CenteredH2TraceWickConfiguration k d m) := by
  simp only [CenteredH1TraceWickConfiguration, CenteredH2TraceWickConfiguration,
    Nat.card_sigma]
  exact Finset.sum_le_sum (fun l _ => centeredH1Pairing_card_le l.val)

theorem h1Slot_fiberCount {k : ℕ} (x : H2TraceFactor k) :
    fiberCount (id : H2TraceFactor k → H2TraceFactor k) x = 1 := by
  simp [fiberCount]

theorem h1HermiteCopy_eq {k d m : ℕ} (l : H2TraceRawLabels k d m)
    (b : Fin k) (v : Fin m → Fin d → ℝ) :
    hermiteCopyProduct (id : H2TraceFactor k → H2TraceFactor k) (h2TraceCoordinate l)
      (fun x : H2TraceFactor k => x.1) b v = v (l.2 b) (l.1 b).1 * v (l.2 b) (l.1 b).2 := by
  simp only [hermiteCopyProduct, h1Slot_fiberCount, H2TraceFactor, Fintype.prod_prod_type]
  have hp (x : Fin k) :
      (∏y : Fin 2, if x = b then
        (sampleHermite d 1).eval (v (h2TraceCoordinate l (x,y)).1 (h2TraceCoordinate l (x,y)).2)
        else 1) =
      if x = b then ∏y : Fin 2,
        (sampleHermite d 1).eval (v (h2TraceCoordinate l (x,y)).1 (h2TraceCoordinate l (x,y)).2)
        else 1 := by
    by_cases hx : x = b <;> simp [hx]
  simp_rw [hp]
  rw [Finset.prod_ite_eq']
  simp only [Finset.mem_univ, ite_true, Fin.prod_univ_two, h2TraceCoordinate,
    Fin.val_zero, Fin.val_one, show ¬(1 : ℕ) = 0 from by omega, ite_false,
    sampleHermite_one, Polynomial.eval_X]

theorem integral_coordinate_product {d m : ℕ} (r : Fin m) (a b : Fin d) :
    (∫v : Fin m → Fin d → ℝ, v r a * v r b ∂gaussianSample d m) =
      if a = b then (d : ℝ)⁻¹ else 0 := by
  have h := MPInsertion.GaussianIBP.integral_sample_coordinate_mul_eval
    (r,a) (MvPolynomial.X (r,b))
  simpa [MvPolynomial.pderiv_X, Pi.single_apply, eq_comm] using h

noncomputable def centeredH1Entry {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (r : Fin m) (a b : Fin d) : ℝ :=
  v r a * v r b - if a = b then (d : ℝ)⁻¹ else 0

theorem centeredH1Entry_isPolyFn {d m : ℕ} (r : Fin m) (a b : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredH1Entry v r a b) := by
  simpa only [centeredH1Entry, sub_eq_add_neg] using
    ((IsPolyFn.coord r a).mul (IsPolyFn.coord r b)).add
      (IsPolyFn.const (-(if a = b then (d : ℝ)⁻¹ else 0)))

noncomputable def centeredH1TraceMonomial {k d m : ℕ}
    (v : Fin m → Fin d → ℝ) (l : H2TraceRawLabels k d m) : ℝ :=
  ∏b, centeredH1Entry v (l.2 b) (l.1 b).1 (l.1 b).2

theorem centeredH1TraceMonomial_isPolyFn {k d m : ℕ} (l : H2TraceRawLabels k d m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredH1TraceMonomial v l) :=
  IsPolyFn.prod Finset.univ (fun b _ => centeredH1Entry_isPolyFn (l.2 b) (l.1 b).1 (l.1 b).2)

theorem integral_centeredH1TraceMonomial {k d m : ℕ} (l : H2TraceRawLabels k d m) :
    (∫v : Fin m → Fin d → ℝ, centeredH1TraceMonomial v l ∂gaussianSample d m) =
      (Nat.card (CenteredH1TracePairing l) : ℝ) * (d : ℝ)⁻¹^k := by
  have h := integral_centered_hermiteCopyProduct_eq_surviving
    (id : H2TraceFactor k → H2TraceFactor k) (h2TraceCoordinate l)
    (fun x : H2TraceFactor k => x.1)
  simp_rw [h1HermiteCopy_eq, integral_coordinate_product] at h
  have hexp : Fintype.card (H2TraceFactor k) / 2 = k := by simp [H2TraceFactor]
  simp only [id_eq, hexp] at h
  change (∫v : Fin m → Fin d → ℝ, centeredH1TraceMonomial v l ∂gaussianSample d m) = _ at h
  rw [h, ←Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

end EllipsoidFitting.Graph.H1Covariance

end

/-! ## `covariance_moment` -/

section

open MeasureTheory ProbabilityTheory Matrix Polynomial Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.H1Covariance
open InitialWrapHermite OriginalEstimatesProof H2Covariance Wick

noncomputable def centeredH1Gram {d m : ℕ} (v : Fin m → Fin d → ℝ) : Mat d :=
  fun a b => ∑r, centeredH1Entry v r a b

noncomputable def centeredSampleCovariance {d m : ℕ} (v : Fin m → Fin d → ℝ) : Mat d :=
  (d : ℝ)⁻¹ • centeredH1Gram v

theorem centeredSampleCovariance_eq {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    centeredSampleCovariance v =
      (d : ℝ)⁻¹ • (∑r, Matrix.vecMulVec (v r) (v r)) - ((m : ℝ)/(d : ℝ)^2) • (1 : Mat d) := by
  ext a b
  simp only [centeredSampleCovariance, centeredH1Gram, centeredH1Entry, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Finset.sum_sub_distrib]
  by_cases hab : a = b
  · simp only [hab, ite_true, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.card_fin]
    rw [mul_sub]
    congr 1
    simp only [div_eq_mul_inv ]
    ring
  · simp [hab]

theorem centeredH1Gram_isPolyFn {d m : ℕ} (a b : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredH1Gram v a b) :=
  IsPolyFn.sum Finset.univ (fun r _ => centeredH1Entry_isPolyFn r a b)

theorem centeredSampleCovariance_isPolyFn {d m : ℕ} (a b : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredSampleCovariance v a b) :=
  (centeredH1Gram_isPolyFn a b).smul _

theorem centeredH1Gram_isSymm {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    (centeredH1Gram v).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, centeredH1Gram, centeredH1Entry]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_comm]
  congr 1
  exact if_congr eq_comm rfl rfl

theorem centeredSampleCovariance_isSymm {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    (centeredSampleCovariance v).IsSymm :=
  (centeredH1Gram_isSymm v).smul _

theorem product_centeredH1Gram_entries {k d m : ℕ} (v : Fin m → Fin d → ℝ)
    (e : TraceEndpoints k d) :
    (∏b, centeredH1Gram v (e b).1 (e b).2) =
      ∑s : Fin k → Fin m, centeredH1TraceMonomial v (e,s) := by
  simp only [centeredH1Gram, centeredH1TraceMonomial]
  exact Fintype.prod_sum _

theorem integral_centeredH1Gram_trace_pow_pos {k d m : ℕ} (hk : 0 < k) :
    (∫v : Fin m → Fin d → ℝ, (centeredH1Gram v^k).trace ∂gaussianSample d m) =
      (Nat.card (CenteredH1TraceWickConfiguration k d m) : ℝ) * (d : ℝ)⁻¹^k := by
  have htrace (v : Fin m → Fin d → ℝ) :
      (centeredH1Gram v^k).trace = ∑e : TraceEndpoints k d,
        if CyclicTraceEndpoints e then ∏b, centeredH1Gram v (e b).1 (e b).2 else 0 := by
    simpa only [List.ofFn_const, List.prod_replicate] using
      matrixProduct_trace_eq_cyclic_entries (fun _ : Fin k => centeredH1Gram v) hk
  have hentry (e : TraceEndpoints k d) :
      (∫v : Fin m → Fin d → ℝ,
        (if CyclicTraceEndpoints e then ∏b, centeredH1Gram v (e b).1 (e b).2 else 0)
          ∂gaussianSample d m) =
      ∑s : Fin k → Fin m, if CyclicTraceEndpoints e then
        (Nat.card (CenteredH1TracePairing (e,s)) : ℝ) * (d : ℝ)⁻¹^k else 0 := by
    by_cases he : CyclicTraceEndpoints e
    · simp only [ite_eq_left he]
      simp_rw [product_centeredH1Gram_entries]
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl (fun s _ => integral_centeredH1TraceMonomial (e,s))
      · intro s _
        exact (centeredH1TraceMonomial_isPolyFn (e,s)).integrable
    · simp only [ite_eq_right he, Finset.sum_const_zero, integral_zero]
  simp_rw [htrace]
  rw [integral_finsetSum]
  · simp_rw [hentry]
    have hs := (Fintype.sum_prod_type (fun l : H2TraceRawLabels k d m =>
      if CyclicTraceEndpoints l.1 then
        (Nat.card (CenteredH1TracePairing l) : ℝ) * (d : ℝ)⁻¹^k else 0)).symm
    rw [hs]
    change (∑l : H2TraceRawLabels k d m, if CyclicTraceEndpoints l.1 then
      (Nat.card (CenteredH1TracePairing l) : ℝ) * (d : ℝ)⁻¹^k else 0) = _
    rw [←Finset.sum_filter]
    rw [Finset.sum_subtype _ (p := fun l : H2TraceRawLabels k d m => CyclicTraceEndpoints l.1)
      (F := inferInstance) (by simp)]
    rw [←Finset.sum_mul]
    simp only [CenteredH1TraceWickConfiguration, Nat.card_sigma, Nat.cast_sum]
  · intro e _
    by_cases he : CyclicTraceEndpoints e
    · simp only [ite_eq_left he]
      exact (IsPolyFn.prod Finset.univ (fun b _ => centeredH1Gram_isPolyFn (e b).1 (e b).2)).integrable
    · simpa only [ite_eq_right he] using (IsPolyFn.const (d := d) (m := m) 0).integrable

theorem integral_centeredSampleCovariance_trace_pow_pos {k d m : ℕ} (hk : 0 < k) :
    (∫v : Fin m → Fin d → ℝ, (centeredSampleCovariance v^k).trace ∂gaussianSample d m) =
      (Nat.card (CenteredH1TraceWickConfiguration k d m) : ℝ) * (d : ℝ)⁻¹^(2*k) := by
  simp_rw [centeredSampleCovariance, _root_.smul_pow, Matrix.trace_smul, smul_eq_mul]
  rw [integral_const_mul, integral_centeredH1Gram_trace_pow_pos hk]
  rw [two_mul, pow_add]
  ring

noncomputable def covarianceMomentConstant : ℕ := Nat.card (CenteredH2RawPairing 64)

theorem centeredH1Configuration_sixtyfour_card_le {d m : ℕ} (hd : 1 ≤ d) (hm : m ≤ d^2) :
    Nat.card (CenteredH1TraceWickConfiguration 64 d m) ≤ covarianceMomentConstant*d^97 := by
  apply (centeredH1Configuration_card_le 64 d m).trans
  rw [h2CenteredConfiguration_card]
  calc
    _ ≤ ∑_P : CenteredH2RawPairing 64, d^97 := by
      apply Finset.sum_le_sum
      intro P _
      have hrow := centered_h2RowCount_le_half P.val P.property
      have hvertex := h2_generated_incidence_vertex_bound P.val (by norm_num : 0 < 64)
      have hexp : 2*h2RowCount P.val+h2CircleCount P.val ≤ 97 := by omega
      calc
        _ ≤ (d^2)^h2RowCount P.val*d^h2CircleCount P.val :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _)
        _ = d^(2*h2RowCount P.val+h2CircleCount P.val) := by rw [←pow_mul, ←pow_add]
        _ ≤ d^97 := Nat.pow_le_pow_right hd hexp
    _ = covarianceMomentConstant*d^97 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, covarianceMomentConstant,
        Nat.card_eq_fintype_card, Nat.cast_id]

theorem integral_centeredSampleCovariance_trace_sixtyfour_le {d m : ℕ}
    (hd : 0 < d) (hm : m ≤ d^2) :
    (∫v : Fin m → Fin d → ℝ, (centeredSampleCovariance v^64).trace ∂gaussianSample d m) ≤
      (covarianceMomentConstant : ℝ)/(d : ℝ)^31 := by
  rw [integral_centeredSampleCovariance_trace_pow_pos (by norm_num : 0 < 64)]
  have hc : (Nat.card (CenteredH1TraceWickConfiguration 64 d m) : ℝ) ≤
      (covarianceMomentConstant : ℝ)*(d : ℝ)^97 := by
    exact_mod_cast centeredH1Configuration_sixtyfour_card_le (by omega : 1 ≤ d) hm
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  calc
    _ ≤ ((covarianceMomentConstant : ℝ)*(d : ℝ)^97)*(d : ℝ)⁻¹^(2*64) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [inv_pow]; field_simp [hd0]

theorem integral_centeredSampleCovariance_norm_sixtyfour_le {d m : ℕ}
    (hd : 0 < d) (hm : m ≤ d^2) :
    (∫v : Fin m → Fin d → ℝ, ‖centeredSampleCovariance v‖^64 ∂gaussianSample d m) ≤
      (covarianceMomentConstant : ℝ)/(d : ℝ)^31 := by
  have hn := integrable_polynomial_matrix_norm_pow
    (fun v : Fin m → Fin d → ℝ => centeredSampleCovariance v) centeredSampleCovariance_isPolyFn 64
  have ht : Integrable (fun v : Fin m → Fin d → ℝ => (centeredSampleCovariance v^64).trace)
      (gaussianSample d m) := (IsPolyFn.trace_pow centeredSampleCovariance_isPolyFn 64).integrable
  apply (integral_mono hn ht (fun v => ?_)).trans
    (integral_centeredSampleCovariance_trace_sixtyfour_le hd hm)
  have h := norm_even_le_symmetric_trace (q := 32) (centeredSampleCovariance_isSymm v) (by norm_num)
  rwa [show 2 * 32 = 64 by norm_num] at h

end EllipsoidFitting.Graph.H1Covariance

end

/-! ## `covariance_probability` -/

section

open MeasureTheory ProbabilityTheory Matrix Polynomial Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.H1Covariance
open OriginalEstimatesProof

/-- The centered ordinary sample covariance has a genuinely decaying
operator norm. This is an unconditional same-sample event. -/
theorem centeredSampleCovariance_norm_failure_le {d m : ℕ}
    (hd : 0 < d) (hm : m ≤ d^2) :
    gaussianSample d m {v | (d : ℝ)^(-7/16 : ℝ) < ‖centeredSampleCovariance v‖} ≤
      ENNReal.ofReal ((covarianceMomentConstant : ℝ)/(d : ℝ)^3) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let R : ℝ := (d : ℝ)^(-7/16 : ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos hdR _
  have hi := (integrable_polynomial_matrix_norm_pow
    (fun v : Fin m → Fin d → ℝ => centeredSampleCovariance v)
      centeredSampleCovariance_isPolyFn 64).div_const (R^64)
  have hmark := hi.measure_le_integral (s := {v | R < ‖centeredSampleCovariance v‖})
    (Filter.Eventually.of_forall (fun _ => by positivity))
    (fun v (hv : R < ‖centeredSampleCovariance v‖) => by
      show (1 : ℝ) ≤ ‖centeredSampleCovariance v‖ ^ 64 / R ^ 64
      have h : R ^ 64 ≤ ‖centeredSampleCovariance v‖ ^ 64 :=
        pow_le_pow_left₀ hR.le (le_of_lt hv) 64
      rw [le_div_iff₀ (pow_pos hR _), one_mul]
      exact h)
  apply hmark.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div]
  apply (div_le_div_of_nonneg_right
    (integral_centeredSampleCovariance_norm_sixtyfour_le hd hm) (pow_nonneg hR.le 64)).trans
  have hpow : R^64 = ((d : ℝ)^28)⁻¹ := by
    dsimp only [R]
    rw [←Real.rpow_natCast, ←Real.rpow_mul hdR.le]
    norm_num only [Nat.cast_ofNat, neg_div, neg_mul, div_mul_eq_mul_div]
    norm_num
  rw [hpow]
  apply le_of_eq
  field_simp [hdR.ne']


/-- Any fixed inverse-square failure share is paid by the inverse-cube
tail of the actual centered covariance. Only m ≤ d² is required. -/
theorem eventually_centeredSampleCovariance_norm_failure_le_fraction
    (b : ℕ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀m : ℕ, m ≤ d^2 →
      gaussianSample d m {v | (d : ℝ)^(-7/16 : ℝ) < ‖centeredSampleCovariance v‖} ≤
        ENNReal.ofReal (1/((b : ℝ)*(d : ℝ)^2)) := by
  filter_upwards [eventually_ge_atTop (max 1 (b*covarianceMomentConstant))]
    with d hd m hm
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hc : (b : ℝ)*covarianceMomentConstant ≤ d := by
    exact_mod_cast (show b*covarianceMomentConstant ≤ d by omega)
  apply (centeredSampleCovariance_norm_failure_le hdpos hm).trans
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_iff₀ (pow_pos hdR 3) (mul_pos hbR (sq_pos_of_pos hdR))).mpr
  have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg (d : ℝ))
  nlinarith only [hh]

end EllipsoidFitting.Graph.H1Covariance

end
