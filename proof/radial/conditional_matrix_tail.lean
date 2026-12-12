import random_matrix.trace_method
import proof.radial.matrix_stein_moment_bound
import graph.radial.gaussian_concrete_stein
import graph.radial.gaussian
import proof.jacobi_kernel_events

/-!
# Conditional matrix tail

This module collects the following parts, each in its own section:

- `matrix_trace_tail`
- `gaussian_matrix_moment`
- `gaussian_raw_matrix_tail`
- `conditional_matrix_tail`
-/

/-! ## `matrix_trace_tail` -/

section

open MeasureTheory Matrix
open scoped ENNReal

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment

/-- An even trace moment gives an outer-measure bound for the failure of the
quadratic-form bound. No measurability of the failure event is required. -/
theorem measure_not_qfBound_le_of_trace_moment
    {Ω : Type*} [MeasurableSpace Ω] {n q : ℕ}
    (μ : Measure Ω) (Y : Ω → Mat n) (hY : ∀ ω, (Y ω).IsSymm)
    (hq : 0 < q) {r M : ℝ} (hr : 0 < r)
    (hint : Integrable (fun ω => (Y ω ^ (2 * q)).trace) μ)
    (hmom : ∫ ω, (Y ω ^ (2 * q)).trace ∂μ ≤ M) :
    μ {ω | ¬ QFBound (Y ω) r} ≤ ENNReal.ofReal (M / r ^ (2 * q)) := by
  have hi := hint.div_const (r ^ (2 * q))
  have hmeasure := hi.measure_le_integral (s := {ω | ¬ QFBound (Y ω) r})
    (Filter.Eventually.of_forall fun ω =>
      div_nonneg (trace_pow_two_mul_nonneg (hY ω) q) (pow_nonneg hr.le _))
    (fun ω (hbad : ¬ QFBound (Y ω) r) => by
      apply (le_div_iff₀ (pow_pos hr _)).mpr
      simpa only [one_mul] using
        (pow_lt_trace_of_not_QFBound (hY ω) hr.le hq hbad).le)
  apply hmeasure.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div]
  exact div_le_div_of_nonneg_right hmom (pow_nonneg hr.le _)

end EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment

end

/-! ## `gaussian_matrix_moment` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
open RadialGaussianStein

/-- A matrix series with fixed coefficients and the genuine, bounded Gaussian
radial Stein coefficient. The matrix size need not equal the row dimension. -/
noncomputable def concreteRadialMatrixSeries {d m n : ℕ} (A : Fin m → Mat n)
    (x : Fin m → Fin d → ℝ) : Mat n :=
  matrixSeries A (fun i=>concreteRadialZeta d (x i))

theorem concreteRadialMatrixSeries_isSymm {d m n : ℕ}
    (A : Fin m → Mat n) (hA : ∀i,(A i).IsSymm) (x : Fin m → Fin d → ℝ) :
    (concreteRadialMatrixSeries A x).IsSymm := matrixSeries_isSymm A hA _

theorem concreteRadialMatrixSeries_eq_centered {d m n : ℕ}
    (A : Fin m → Mat n) (x : Fin m → Fin d → ℝ)
    (hx : ∀i,sqRadius (x i) ∈ Set.Icc (1/2 : ℝ) 2) :
    concreteRadialMatrixSeries A x=∑i,(sqRadius (x i)-1) • A i := by
  unfold concreteRadialMatrixSeries matrixSeries
  apply Finset.sum_congr rfl
  intro i _
  change concreteRadialZeta d (x i) • A i = _
  rw [concreteRadialZeta_eq_centered d (hx i)]

theorem integrable_concreteRadialMatrixSeries_trace {d m n : ℕ}
    (hd : 0< d) (A : Fin m → Mat n) (q : ℕ) :
    Integrable (fun x : Fin m → Fin d → ℝ=>(concreteRadialMatrixSeries A x^q).trace)
      (gaussianSample d m) := by
  obtain ⟨B,K,hB,hK,hbound⟩ := exists_concreteRadialStein_uniform_bounds
  exact integrable_bounded_scalar_comp (concreteRadialZeta_measurable d)
    (fun x=>(hbound d (by omega) x).1)
    (F:=fun u=>((matrixSeries A u)^q).trace) (by fun_prop) _

/-- Actual Gaussian matrix moments with a single dimension-independent constant.
The matrices A are fixed; independence from the sampled rows is built into this
statement, not inferred from any rowwise invariance property. -/
theorem exists_concreteRadialMatrixSeries_moment_bound :
    ∃K : ℝ, 0< K ∧ ∀(d m n : ℕ), 0< d → ∀(A : Fin m → Mat n),
      (∀i,(A i).IsSymm) → ∀ν : ℝ, 0≤ν → QFBound (∑i,(A i)^2) ν → ∀q : ℕ,
      (∫x : Fin m → Fin d → ℝ,(concreteRadialMatrixSeries A x^(2*q)).trace
        ∂gaussianSample d m) ≤
      (n : ℝ)*(((2*q : ℕ) : ℝ)*(K/(d : ℝ))*ν)^q := by
  obtain ⟨B,K,hB,hK,hbound⟩ := exists_concreteRadialStein_uniform_bounds
  refine ⟨K,hK,?_⟩
  intro d m n hd A hA ν hν hVariance q
  let s : BoundedSteinPair (gaussianPoint d) := {
    value := concreteRadialZeta d
    weight := concreteRadialEta d
    measurable_value := concreteRadialZeta_measurable d
    measurable_weight := concreteRadialEta_measurable d
    bound := B
    value_bound := fun x=>(hbound d (by omega) x).1
    variance := K/(d : ℝ)
    variance_nonneg := by positivity
    weight_bound := fun x=>(hbound d (by omega) x).2
    identity := integral_concreteRadialStein d hd }
  exact integral_trace_even_le s A hA hν hVariance q

/-- Tail estimate for the actual bounded radial series, uniform over all fixed
coefficient matrices and all moment orders. -/
theorem exists_concreteRadialMatrixSeries_tail_bound :
    ∃K : ℝ, 0< K ∧ ∀(d m n : ℕ), 0< d → ∀(A : Fin m → Mat n),
      (∀i,(A i).IsSymm) → ∀ν : ℝ, 0≤ν → QFBound (∑i,(A i)^2) ν →
      ∀(q : ℕ), 0< q → ∀r : ℝ, 0< r →
      gaussianSample d m {x | ¬ QFBound (concreteRadialMatrixSeries A x) r} ≤
        ENNReal.ofReal ((n : ℝ)*(((2*q : ℕ) : ℝ)*(K/(d : ℝ))*ν)^q/r^(2*q)) := by
  obtain ⟨K,hK,hbound⟩ := exists_concreteRadialMatrixSeries_moment_bound
  refine ⟨K,hK,?_⟩
  intro d m n hd A hA ν hν hVariance q hq r hr
  exact measure_not_qfBound_le_of_trace_moment (gaussianSample d m)
    (concreteRadialMatrixSeries A) (concreteRadialMatrixSeries_isSymm A hA)
    hq hr (integrable_concreteRadialMatrixSeries_trace hd A (2*q))
    (hbound d m n hd A hA ν hν hVariance q)

end EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment

end

/-! ## `gaussian_raw_matrix_tail` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators ENNReal

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
open RadialGaussianStein

/-- The actual centered Gaussian squared radii satisfy a matrix tail estimate
for fixed coefficient matrices. On the central annulus the bounded Stein
series agrees exactly with this raw series; the remaining failure is paid
explicitly using the row-norm moments. -/
theorem exists_rawRadialMatrixSeries_tail_bound :
    ∃K : ℝ, 0< K ∧ ∀(d m n : ℕ), 0< d → ∀(A : Fin m → Mat n),
      (∀i,(A i).IsSymm) → ∀ν : ℝ, 0≤ν → QFBound (∑i,(A i)^2) ν →
      ∀(q : ℕ), 0< q → ∀r : ℝ, 0< r → ∀qAnnulus : ℕ,
      gaussianSample d m {v | ¬QFBound (∑i,(sqRadius (v i)-1) • A i) r} ≤
        ENNReal.ofReal ((n : ℝ)*(((2*q : ℕ) : ℝ)*(K/(d : ℝ))*ν)^q/r^(2*q)) +
        ENNReal.ofReal ((m : ℝ)*((8*qAnnulus : ℕ) : ℝ)^(2*qAnnulus)/(d : ℝ)^qAnnulus) := by
  obtain ⟨K,hK,hbounded⟩ := exists_concreteRadialMatrixSeries_tail_bound
  refine ⟨K,hK,?_⟩
  intro d m n hd A hA ν hν hVariance q hq r hr qAnnulus
  have hsub : {v : Fin m → Fin d → ℝ | ¬QFBound (∑i,(sqRadius (v i)-1) • A i) r} ⊆
      {v | ¬QFBound (concreteRadialMatrixSeries A v) r} ∪
      {v | ∃i,sqRadius (v i) ∉ Set.Icc (1/2 : ℝ) 2} := by
    intro v hv
    by_cases hann : ∃i,sqRadius (v i) ∉ Set.Icc (1/2 : ℝ) 2
    · exact Or.inr hann
    · left
      intro hbound
      have hgood : ∀i,sqRadius (v i) ∈ Set.Icc (1/2 : ℝ) 2 := by
        simpa only [not_exists, not_not] using hann
      apply hv
      rw [←concreteRadialMatrixSeries_eq_centered A v hgood]
      exact hbound
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (hbounded d m n hd A hA ν hν hVariance q hq r hr)
      (gaussianSample_annulus_failure_le hd qAnnulus)))

end EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment

end

/-! ## `conditional_matrix_tail` -/

section

open Matrix MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open RadialGaussianStein EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
variable {d m n : ℕ}

theorem sum_activeSqNorms_eq_raw (b : Fin m → Bool) (A : Fin m → Mat n)
    (hzero : ∀i,b i=false → A i=0) (v : Fin m → Fin d → ℝ) :
    (∑i,(activeSqNorms b v i-1) • A i)=∑i,(sqRadius (v i)-1) • A i := by
  apply Finset.sum_congr rfl
  intro i _
  cases hi : b i
  · simp only [activeSqNorms,hi,Bool.false_eq_true,ite_false,hzero i hi,smul_zero]
  · simp only [activeSqNorms,hi,ite_true,sqNorms,sqRadius_eq_dot]

/-- A variance-gated radial tail estimate for a measurable coefficient family
that is independent of the active radii. The gate is part of the frozen data;
no sample event is inserted into the Gaussian integration-by-parts identity. -/
theorem exists_independent_coefficient_radial_tail_bound :
    ∃K : ℝ, 0< K ∧ ∀(d m n : ℕ), 0< d → ∀(b : Fin m → Bool),
      ∀(α : Type*) [MeasurableSpace α] (X : (Fin m → Fin d → ℝ) → α),
      Measurable X → IndepFun X (activeSqNorms b) (gaussianSample d m) →
      ∀(A : α → Fin m → Mat n), (∀i,Measurable (fun z=>A z i)) →
      (∀z i,(A z i).IsSymm) → (∀z i,b i=false → A z i=0) →
      ∀ν : ℝ, 0≤ν → ∀(q : ℕ), 0< q → ∀r : ℝ, 0< r → ∀qAnnulus : ℕ,
      gaussianSample d m {v | QFBound (∑i,(A (X v) i)^2) ν ∧
        ¬QFBound (∑i,(sqRadius (v i)-1) • A (X v) i) r} ≤
        ENNReal.ofReal ((n : ℝ)*(((2*q : ℕ) : ℝ)*(K/(d : ℝ))*ν)^q/r^(2*q)) +
        ENNReal.ofReal ((m : ℝ)*((8*qAnnulus : ℕ) : ℝ)^(2*qAnnulus)/(d : ℝ)^qAnnulus) := by
  obtain ⟨K,hK,hfixed⟩ := exists_rawRadialMatrixSeries_tail_bound
  refine ⟨K,hK,?_⟩
  intro d m n hd b α instα X hX hXY A hA hsymm hzero ν hν q hq r hr qAnnulus
  let G : Set α := {z | QFBound (∑i,(A z i)^2) ν}
  let S : Set (α × (Fin m → ℝ)) := {p | ¬QFBound (∑i,(p.2 i-1) • A p.1 i) r}
  have hG : MeasurableSet G := by
    apply measurableSet_qfBound
    apply Finset.measurable_sum
    intro i _
    apply measurable_pi_iff.mpr
    intro a
    apply measurable_pi_iff.mpr
    intro c
    simp only [pow_two,Matrix.mul_apply]
    apply Finset.measurable_sum
    intro j _
    exact ((hA i).eval_matrix (i:=a) (j:=j)).mul ((hA i).eval_matrix (i:=j) (j:=c))
  have hS : MeasurableSet S := by
    apply measurableSet_not_qfBound
    apply Finset.measurable_sum
    intro i _
    exact (((measurable_pi_apply i).comp measurable_snd).sub measurable_const).smul
      ((hA i).comp measurable_fst)
  have hsection : ∀z∈G,gaussianSample d m {v | (z,activeSqNorms b v) ∈ S} ≤
      ENNReal.ofReal ((n : ℝ)*(((2*q : ℕ) : ℝ)*(K/(d : ℝ))*ν)^q/r^(2*q)) +
        ENNReal.ofReal ((m : ℝ)*((8*qAnnulus : ℕ) : ℝ)^(2*qAnnulus)/(d : ℝ)^qAnnulus) := by
    intro z hz
    simpa only [S,Set.mem_ofPred_eq,sum_activeSqNorms_eq_raw b (A z) (hzero z)] using
      hfixed d m n hd (A z) (hsymm z) ν hν hz q hq r hr qAnnulus
  have ht := measure_le_of_indepFun_section hX (measurable_activeSqNorms b) hXY hG hS hsection
  simpa only [G,S,Set.mem_ofPred_eq,sum_activeSqNorms_eq_raw b (A _) (hzero _)] using ht

/-- The previous estimate specialized to the proved active/passive Gaussian
independence. Coefficients may depend arbitrarily and measurably on all row
directions and all passive squared norms. -/
theorem exists_frozen_coefficient_radial_tail_bound :
    ∃K : ℝ, 0< K ∧ ∀(d m n : ℕ), 0< d → ∀(b : Fin m → Bool),
      ∀(A : ((Fin m → Fin d → ℝ) × (Fin m → ℝ)) → Fin m → Mat n),
      (∀i,Measurable (fun z=>A z i)) → (∀z i,(A z i).IsSymm) →
      (∀z i,b i=false → A z i=0) →
      ∀ν : ℝ, 0≤ν → ∀(q : ℕ), 0< q → ∀r : ℝ, 0< r → ∀qAnnulus : ℕ,
      gaussianSample d m {v | QFBound (∑i,(A (frozenRadialData b v) i)^2) ν ∧
        ¬QFBound (∑i,(sqRadius (v i)-1) • A (frozenRadialData b v) i) r} ≤
        ENNReal.ofReal ((n : ℝ)*(((2*q : ℕ) : ℝ)*(K/(d : ℝ))*ν)^q/r^(2*q)) +
        ENNReal.ofReal ((m : ℝ)*((8*qAnnulus : ℕ) : ℝ)^(2*qAnnulus)/(d : ℝ)^qAnnulus) := by
  obtain ⟨K,hK,hbound⟩ := exists_independent_coefficient_radial_tail_bound
  refine ⟨K,hK,?_⟩
  intro d m n hd b A hA hsymm hzero ν hν q hq r hr qAnnulus
  exact hbound d m n hd b _ (frozenRadialData b)
    (measurable_frozenRadialData b) (indepFun_frozenRadialData_activeSqNorms hd b)
    A hA hsymm hzero ν hν q hq r hr qAnnulus

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end
