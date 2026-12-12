import roadmap.critical_window_construction
import roadmap.critical_schur_direct_schedule

open Matrix MeasureTheory Filter Topology
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion RemainingScaffold.FreshQuadraticGate
  Quantitative.polynomialWitness OriginalEstimatesProof

private theorem calibrated_deleted_dimensions {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ n, m d=n+1 →
      (d:ℝ)^2/8≤(n:ℝ) ∧ n≤ d*(d+1)/2 ∧ n+1≤ d^2 := by
  let P := witness hε hu
  have hwindow := ((quadraticDegree.slack_tendsto (degree_tendsto hu)).const_mul P.width).eventually_le_const
    (by norm_num : P.width*0 < (1/4:ℝ))
  have hg : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact P.endpointPrimalAdmissible
    · exact P.endpointDualAdmissible
  filter_upwards [P.parameters,hwindow,hg.aspect_range,feedback_dimensions hg,eventually_ge_atTop (16:ℕ)]
    with d hcal hsmall hγ hdim hd n hn
  have hdR : (16:ℝ)≤ d := by exact_mod_cast hd
  have hpow : (16:ℝ)^2≤(d:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hdR _
  have hlim : (d:ℝ)^2/8+1≤(m d:ℝ) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hlo := hcal.2.2.1
      change (1-P.width*inverseDegreeCube (degree ε) d)*(d:ℝ)^2/4 ≤ (P.sampleMinus d:ℝ) at hlo
      have hcoef : (3/4:ℝ)≤1-P.width*inverseDegreeCube (degree ε) d := by linarith only [hsmall]
      nlinarith only [hlo,mul_le_mul_of_nonneg_right hcoef (sq_nonneg (d:ℝ)),hpow]
    · have hlo := hcal.2.2.2.2.2.1.1
      change 1/2 < 2*(P.samplePlus d:ℝ)/(d:ℝ)^2 at hlo
      have hp : 0<(d:ℝ)^2 := by positivity
      have H := (lt_div_iff₀ hp).mp hlo
      linarith only [H,hpow]
  have hn' : ((m d):ℝ)=(n:ℝ)+1 := by exact_mod_cast hn
  have hcap := (div_le_iff₀ (by positivity : 0<(d:ℝ)^2)).mp hγ.2
  refine ⟨by linarith,?_,hn ▸ hdim.2.1⟩
  apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
  exact_mod_cast (show (n:ℝ)*2≤(d:ℝ)*((d:ℝ)+1) by nlinarith only [hcap,hn',hdR,sq_nonneg (d:ℝ)])

theorem calibrated_direct_schur_l1 {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, ∀ n, m d=n+1 →
      let H := source ε c S d
      let Δ (i : Fin (n+1)) (w : Fin (n+1) → Fin d → ℝ) :=
        evaluateFramed w H-evaluateFramed (deleteRow i w) H
      let T (w : Fin (n+1)→ Fin d→ℝ) := ∑i, |(w i ⬝ᵥ (projPerp (deleteRow i w) (1:Mat d) *ᵥ w i))*(w i ⬝ᵥ (Δ i w *ᵥ w i))|
      Integrable T (gaussianSample d (n+1)) ∧ (∫w,T w ∂gaussianSample d (n+1)) ≤ 50000000 := by
  intro S
  filter_upwards [calibrated_deleted_source_energy hε hu hs fam,calibrated_deleted_dimensions hε hu fam,
    eventually_ge_atTop (16:ℕ)] with d hM hc hd n hn
  intro H Δ T
  obtain ⟨hlo,hcap,hsize⟩ := hc n hn
  exact directDeletedSchur_l1 hd hlo hcap hsize (retainedWith ε c S d) (degree ε d) (hM n hn)

/-- Every prescribed positive polynomial radius eventually controls the complete
direct Schur sum on either of the original calibrated sample schedules. -/
theorem calibrated_direct_schur_good {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4) (hη : 0<η)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) =>
      directSchurScore (source ε c S d) (m d) v≤(d:ℝ)^η) := by
  intro S
  have hg : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  apply direct_schur_score_good hη m (degree ε) (retainedWith ε c S) _
    (calibrated_deleted_source_energy hε hu hs fam)
  filter_upwards [calibrated_deleted_dimensions hε hu fam,feedback_dimensions hg,eventually_ge_atTop (16:ℕ)] with d h hd hd16
  exact ⟨hd16,hd.2.2,h⟩

end EllipsoidFitting.Roadmap.VerticalPolynomial
