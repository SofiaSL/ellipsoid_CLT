import proof.projection_obstruction_probability
import proof.vertical.long_single_created_family_mass
import graph.backtrack_leading_covariance

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open RadialGaussianStein EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
  OriginalEstimatesProof RadialRowDecoupling
variable {d m n : ℕ}


/-- Bounded radial coordinates give every fixed-coefficient norm moment. -/
theorem integrable_concreteRadialMatrixSeries_norm_pow (hd : 0< d)
    (A : Fin m → Mat n) (p : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ=>‖concreteRadialMatrixSeries A v‖^p)
      (gaussianSample d m) := by
  obtain ⟨B,K,hB,hK,hbound⟩ := exists_concreteRadialStein_uniform_bounds
  exact integrable_bounded_scalar_comp (concreteRadialZeta_measurable d)
    (fun x=>(hbound d (by omega) x).1)
    (F:=fun u=>‖matrixSeries A u‖^p) (by fun_prop) _

/-- The proved trace estimate also bounds the Euclidean operator norm moment. -/
theorem exists_concreteRadialMatrixSeries_norm_moment_bound :
    ∃K : ℝ, 0< K ∧ ∀(d m n : ℕ), 0< d → ∀(A : Fin m → Mat n),
      (∀i,(A i).IsSymm) → ∀ν : ℝ, 0≤ν → QFBound (∑i,(A i)^2) ν →
      ∀q : ℕ, 0< q →
      (∫v : Fin m → Fin d → ℝ,‖concreteRadialMatrixSeries A v‖^(2*q)
        ∂gaussianSample d m) ≤
      (n : ℝ)*(((2*q : ℕ) : ℝ)*(K/(d : ℝ))*ν)^q := by
  obtain ⟨K,hK,hbound⟩ := exists_concreteRadialMatrixSeries_moment_bound
  refine ⟨K,hK,?_⟩
  intro d m n hd A hA ν hν hVariance q hq
  exact (integral_mono (integrable_concreteRadialMatrixSeries_norm_pow hd A (2*q))
    (integrable_concreteRadialMatrixSeries_trace hd A (2*q))
    (fun v=>norm_even_le_symmetric_trace (concreteRadialMatrixSeries_isSymm A hA v) hq)).trans
    (hbound d m n hd A hA ν hν hVariance q)

noncomputable def radialSeriesFromSqNorms (d : ℕ) (A : Fin m → Mat n)
    (u : Fin m → ℝ) : Mat n :=
  ∑i,radialSteinCoefficient d (u i) • A i

theorem radialSeriesFromSqNorms_active (b : Fin m → Bool) (A : Fin m → Mat n)
    (hzero : ∀i,b i=false → A i=0) (v : Fin m → Fin d → ℝ) :
    radialSeriesFromSqNorms d A (activeSqNorms b v)=concreteRadialMatrixSeries A v := by
  unfold radialSeriesFromSqNorms concreteRadialMatrixSeries matrixSeries
  apply Finset.sum_congr rfl
  intro i _
  cases hi : b i
  · simp only [activeSqNorms,hi,Bool.false_eq_true,ite_false,hzero i hi,smul_zero]
  · simp only [activeSqNorms,hi,ite_true,concreteRadialZeta,sqNorms,sqRadius_eq_dot]

/-- The good part retains the complete signed coefficient field and is set
zero exactly when its own variance gate fails. -/
noncomputable def varianceGatedRadialSeries {α : Type*}
    (A : α → Fin m → Mat n) (X : (Fin m → Fin d → ℝ) → α) (ν : ℝ)
    (v : Fin m → Fin d → ℝ) : Mat n :=
  if QFBound (∑i,(A (X v) i)^2) ν then concreteRadialMatrixSeries (A (X v)) v else 0

/-- An averaging-compatible moment bound for an independent measurable
coefficient family on its own variance gate. Both integrability and the
moment bound are proved; no external sample event is used in Stein IBP. -/
theorem exists_independent_coefficient_radial_norm_moment_bound :
    ∃K : ℝ, 0< K ∧ ∀(d m n : ℕ), 0< d → ∀(b : Fin m → Bool),
      ∀(α : Type*) [MeasurableSpace α] (X : (Fin m → Fin d → ℝ) → α),
      Measurable X → IndepFun X (activeSqNorms b) (gaussianSample d m) →
      ∀(A : α → Fin m → Mat n), (∀i,Measurable (fun z=>A z i)) →
      (∀z i,(A z i).IsSymm) → (∀z i,b i=false → A z i=0) →
      ∀ν : ℝ, 0≤ν → ∀q : ℕ, 0< q →
      Integrable (fun v=>‖varianceGatedRadialSeries A X ν v‖^(2*q)) (gaussianSample d m) ∧
      (∫v,‖varianceGatedRadialSeries A X ν v‖^(2*q) ∂gaussianSample d m) ≤
        (n : ℝ)*(((2*q : ℕ) : ℝ)*(K/(d : ℝ))*ν)^q := by
  obtain ⟨K,hK,hfixed⟩ := exists_concreteRadialMatrixSeries_norm_moment_bound
  refine ⟨K,hK,?_⟩
  intro d m n hd b α instα X hX hXY A hA hsymm hzero ν hν q hq
  let G : Set α := {z | QFBound (∑i,(A z i)^2) ν}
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
  let f : α × (Fin m → ℝ) → ℝ := fun z=>
    ‖if z.1∈G then radialSeriesFromSqNorms d (A z.1) z.2 else 0‖^(2*q)
  have hSeries : Measurable (fun z : α × (Fin m → ℝ)=>radialSeriesFromSqNorms d (A z.1) z.2) := by
    apply Finset.measurable_sum
    intro i _
    exact ((radialSteinCoefficient_contDiff d).continuous.measurable.comp
      ((measurable_pi_apply i).comp measurable_snd)).smul ((hA i).comp measurable_fst)
  have hf : Measurable f := by
    exact (hSeries.ite (hG.preimage measurable_fst) measurable_const).norm.pow_const (2*q)
  have hnon : ∀z,0≤ f z := fun z=>pow_nonneg (norm_nonneg _) _
  have hC : 0≤(n : ℝ)*(((2*q : ℕ) : ℝ)*(K/(d : ℝ))*ν)^q := by positivity
  have hsecI (z : α) : Integrable (fun v=>f (z,activeSqNorms b v)) (gaussianSample d m) := by
    by_cases hz : z∈G
    · simpa only [f,hz,ite_true,radialSeriesFromSqNorms_active b (A z) (hzero z)] using
        integrable_concreteRadialMatrixSeries_norm_pow hd (A z) (2*q)
    · simp only [f,hz,ite_false,norm_zero,zero_pow (by omega : 2*q≠0)]
      exact integrable_const (0 : ℝ)
  have hsec (z : α) : (∫v,f (z,activeSqNorms b v) ∂gaussianSample d m)≤
      (n : ℝ)*(((2*q : ℕ) : ℝ)*(K/(d : ℝ))*ν)^q := by
    by_cases hz : z∈G
    · simpa only [f,hz,ite_true,radialSeriesFromSqNorms_active b (A z) (hzero z)] using
        hfixed d m n hd (A z) (hsymm z) ν hν hz q hq
    · simpa only [f,hz,ite_false,norm_zero,zero_pow (by omega : 2*q≠0),integral_zero] using hC
  have ht := integrable_integral_le_of_indepFun_section hX (measurable_activeSqNorms b) hXY
    f hf hnon hsecI hsec
  simpa only [f,G,Set.mem_ofPred_eq,radialSeriesFromSqNorms_active b (A _) (hzero _),
    varianceGatedRadialSeries] using ht

/-- Directions and passive radii may enter arbitrarily through a measurable
coefficient family. Their joint independence from active radii is proved. -/
theorem exists_frozen_coefficient_radial_norm_moment_bound :
    ∃K : ℝ, 0< K ∧ ∀(d m n : ℕ), 0< d → ∀(b : Fin m → Bool),
      ∀(A : ((Fin m → Fin d → ℝ) × (Fin m → ℝ)) → Fin m → Mat n),
      (∀i,Measurable (fun z=>A z i)) → (∀z i,(A z i).IsSymm) →
      (∀z i,b i=false → A z i=0) → ∀ν : ℝ, 0≤ν → ∀q : ℕ, 0< q →
      Integrable (fun v=>‖varianceGatedRadialSeries A (frozenRadialData b) ν v‖^(2*q))
        (gaussianSample d m) ∧
      (∫v,‖varianceGatedRadialSeries A (frozenRadialData b) ν v‖^(2*q)
        ∂gaussianSample d m) ≤ (n : ℝ)*(((2*q : ℕ) : ℝ)*(K/(d : ℝ))*ν)^q := by
  obtain ⟨K,hK,hbound⟩ := exists_independent_coefficient_radial_norm_moment_bound
  refine ⟨K,hK,?_⟩
  intro d m n hd b A hA hsymm hzero ν hν q hq
  exact hbound d m n hd b _ (frozenRadialData b) (measurable_frozenRadialData b)
    (indepFun_frozenRadialData_activeSqNorms hd b) A hA hsymm hzero ν hν q hq

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
