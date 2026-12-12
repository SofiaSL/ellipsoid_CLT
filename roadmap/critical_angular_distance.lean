import roadmap.critical_angular_feature_concentration
import proof.polynomial.angular

open Filter Topology MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators InnerProductSpace Classical ENNReal

namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph RemainingScaffold CompressedLiftGram

/-- The squared fresh-row distance has a subgaussian tail about its true
spherical mean, uniformly in the number of rows and the nonsingular base
sample. -/
theorem rowDistanceToSampleSq_concentration_of_sixteen_le {d : ℕ} (h16 : 16 ≤ d) :
    ∀ (n : ℕ) (w : Fin n → Fin d → ℝ),
      IsUnit (gramMatrix (unitRows w)).det → ∀ t : ℝ, 0 ≤ t →
      (gaussianPoint d).real {x | t ≤ |rowDistanceToSampleSq w x -
          ∫ g, rowDistanceToSampleSq w g ∂gaussianPoint d|} ≤
        4 * Real.exp (-(d:ℝ)*t^2/(2592*Real.pi^2)) := by
  intro n w hw t ht
  let S := (fullFeatureSpan (unitRows w))ᗮ
  have e (x : Fin d → ℝ) : ‖S.starProjection (fullRowFeature (unitDir x))‖^2 = rowDistanceToSampleSq w x := by
    rw [rowDistanceToSampleSq_eq_geometric w x hw, ← Submodule.starProjection_orthogonal_val]
  have h := angular_projected_feature_tail_of_sixteen_le h16 S ht
  dsimp only at h
  simpa only [e] using h

/-- The uniform concentration estimate along the dimension sequence. -/
theorem rowDistanceToSampleSq_concentration :
    ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) (w : Fin n → Fin d → ℝ),
      IsUnit (gramMatrix (unitRows w)).det → ∀ t : ℝ, 0 ≤ t →
      (gaussianPoint d).real {x | t ≤ |rowDistanceToSampleSq w x -
          ∫ g, rowDistanceToSampleSq w g ∂gaussianPoint d|} ≤
        4 * Real.exp (-(d:ℝ)*t^2/(2592*Real.pi^2)) :=
  (eventually_ge_atTop 16).mono fun _ hd => rowDistanceToSampleSq_concentration_of_sixteen_le hd

/-- A fresh normalized feature stays a bounded distance from any frozen
span of at most one third of `d²` independent normalized features. This
includes both calibrated sample counts for all sufficiently large `d`. -/
theorem rowDistanceToSampleSq_lower_tail {d : ℕ} (h16 : 16 ≤ d) :
    ∀ (n : ℕ) (w : Fin n → Fin d → ℝ),
      3*n ≤ d^2 → IsUnit (gramMatrix (unitRows w)).det →
      (gaussianPoint d).real {g | rowDistanceToSampleSq w g ≤ 1/6} ≤
        4 * Real.exp (-(d:ℝ)/(93312*Real.pi^2)) := by
  have htail := rowDistanceToSampleSq_concentration_of_sixteen_le h16
  have hd : 0 < d := by omega
  intro n w hn hw
  let μ := ∫ g, rowDistanceToSampleSq w g ∂gaussianPoint d
  have hlow : 1-(2*(n:ℝ)+d)/((d:ℝ)*(d+2)) ≤ μ := by
    simpa only [μ, rowDistanceToSampleSq, if_pos hw] using
      (integral_projPerp_unitDir_energy_bounds hd (unitRows w) hw).1
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hn' : 3*(n:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hn
  have hμ : 1/3 ≤ μ := by
    apply le_trans _ hlow
    have : (2*(n:ℝ)+d)/((d:ℝ)*(d+2)) ≤ 2/3 := (div_le_iff₀ (by positivity)).mpr
      (by nlinarith only [hn',hd'])
    linarith
  have he : {g | rowDistanceToSampleSq w g ≤ 1/6} ⊆
      {g | 1/6 ≤ |rowDistanceToSampleSq w g-μ|} := by
    intro g hg
    change rowDistanceToSampleSq w g ≤ 1/6 at hg
    change 1/6 ≤ |rowDistanceToSampleSq w g-μ|
    rw [abs_of_nonpos (by linarith)]
    linarith
  apply (measureReal_mono he).trans
  apply (htail n w hw (1/6) (by norm_num)).trans_eq
  congr 2
  ring

/-- On the original sample, all rows remain separated from the span of the
other quadratic features on the same event. The cost of simultaneity is
linear in the number of sampled rows. -/
theorem simultaneous_rowDistanceToSampleSq_lower_tail {d : ℕ} (h16 : 16 ≤ d) :
    ∀ n : ℕ, 3*n ≤ d^2 →
      (gaussianSample d (n+1)).real {v | ∃ i : Fin (n+1),
          rowDistanceToSampleSq (i.removeNth v) (v i) ≤ 1/6} ≤
        (n+1:ℕ) * (4 * Real.exp (-(d:ℝ)/(93312*Real.pi^2))) := by
  have htail := rowDistanceToSampleSq_lower_tail h16
  intro n hn
  let E := {p : (Fin n → Fin d → ℝ) × (Fin d → ℝ) | rowDistanceToSampleSq p.1 p.2 ≤ 1/6}
  have hE : MeasurableSet E := measurableSet_le measurable_rowDistanceToSampleSq measurable_const
  have hcap : n ≤ d*(d+1)/2 := (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr (by nlinarith)
  apply deleted_row_union_probability_le (gaussianPoint d) E hE (by positivity)
  filter_upwards [ae_unitRows_gram_isUnit hcap] with w hw
  exact htail n w hn hw

end EllipsoidFitting.Roadmap.VerticalPolynomial

namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph RemainingScaffold CompressedLiftGram

/-- Replacing the frozen spherical mean by its deterministic upper endpoint
enlarges the distance error by at most one over the shifted dimension. -/
theorem rowDistanceToSampleSq_deterministic_center_tail {d n : ℕ} (h16 : 16 ≤ d)
    (w : Fin n → Fin d → ℝ) (hw : IsUnit (gramMatrix (unitRows w)).det)
    {t : ℝ} (ht : 0 ≤ t) :
    let a := 1-2*(n:ℝ)/((d:ℝ)*(d+2))
    (gaussianPoint d).real {g | t+1/((d:ℝ)+2) ≤ |rowDistanceToSampleSq w g-a|} ≤
      4*Real.exp (-(d:ℝ)*t^2/(2592*Real.pi^2)) := by
  intro a
  let μ := ∫ g, rowDistanceToSampleSq w g ∂gaussianPoint d
  have hd : 0 < d := by omega
  have hd' : (0:ℝ)< d := by exact_mod_cast hd
  have hmean := integral_projPerp_unitDir_energy_bounds hd (unitRows w) hw
  have hlow : 1-(2*(n:ℝ)+d)/((d:ℝ)*(d+2)) ≤ μ := by
    simpa only [μ,rowDistanceToSampleSq,if_pos hw] using hmean.1
  have hu : μ ≤ a := by
    simpa only [a,μ,rowDistanceToSampleSq,if_pos hw] using hmean.2
  have hdelta : |μ-a| ≤ 1/((d:ℝ)+2) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    have he : a - 1/((d:ℝ)+2) = 1-(2*(n:ℝ)+d)/((d:ℝ)*(d+2)) := by
      dsimp only [a]
      field_simp [hd'.ne', (show 0 < (d:ℝ)+2 by linarith).ne'] <;> ring
    linarith
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (rowDistanceToSampleSq_concentration_of_sixteen_le h16 n w hw t ht)
  intro g hg
  change t+1/((d:ℝ)+2) ≤ |rowDistanceToSampleSq w g-a| at hg
  change t ≤ |rowDistanceToSampleSq w g-μ|
  linarith only [hg,hdelta,abs_sub_le (rowDistanceToSampleSq w g) μ a]

/-- Simultaneous concentration around a single dimension-and-rank center.
The fresh-row law is only needed on the full-measure nonsingular bases. -/
theorem simultaneous_rowDistanceToSampleSq_deterministic_center_tail {d n : ℕ} (h16 : 16 ≤ d)
    (hn : n ≤ d*(d+1)/2) {t : ℝ} (ht : 0 ≤ t) :
    let a := 1-2*(n:ℝ)/((d:ℝ)*(d+2))
    (gaussianSample d (n+1)).real {v | ∃ i : Fin (n+1), t+1/((d:ℝ)+2) ≤
      |rowDistanceToSampleSq (i.removeNth v) (v i)-a|} ≤
      (n+1:ℕ)*(4*Real.exp (-(d:ℝ)*t^2/(2592*Real.pi^2))) := by
  intro a
  let E := {p : (Fin n → Fin d → ℝ) × (Fin d → ℝ) |
    t+1/((d:ℝ)+2) ≤ |rowDistanceToSampleSq p.1 p.2-a|}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_rowDistanceToSampleSq.sub_const a))
  apply deleted_row_union_probability_le (gaussianPoint d) E hE (by positivity)
  filter_upwards [ae_unitRows_gram_isUnit hn] with w hw
  exact rowDistanceToSampleSq_deterministic_center_tail h16 w hw ht


end EllipsoidFitting.Roadmap.VerticalPolynomial
