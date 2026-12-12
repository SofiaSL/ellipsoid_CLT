import roadmap.ellipsoid_clt_goe_kernel
import roadmap.ellipsoid_clt_goe_blocks

/-!
# Mean absolute convergence of polynomial trace pairings

The finite trace expansion takes the mixed monomial limits to the two-polynomial
pairing. Orthogonality then identifies the limit for the positive-part truncation.
-/

noncomputable section
open Filter MeasureTheory Polynomial
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.GOE.Pair
open Quantitative Graph.OriginalEstimatesProof TighterWindow GaussianPath

private lemma pair_trace_expand {d : ℕ} (A B : Mat d) (p q : ℝ[X]) :
    (aeval A p * aeval B q).trace / (d:ℝ) =
    ∑ k ∈ Finset.range (p.natDegree+1), ∑ l ∈ Finset.range (q.natDegree+1),
      (p.coeff k * q.coeff l) * ((A^k * B^l).trace / (d:ℝ)) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.sum_mul_sum]
  simp only [Matrix.trace_sum, Finset.sum_div, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma l1_finsetSum {Ω : ℕ → Type} [∀ d, MeasurableSpace (Ω d)]
    (μ : (d : ℕ) → Measure (Ω d)) [∀ d, IsProbabilityMeasure (μ d)]
    {ι : Type} (s : Finset ι) (X : ι → (d : ℕ) → Ω d → ℝ) (y : ι → ℝ)
    (hi : ∀ i d, Integrable (X i d) (μ d))
    (hl : ∀ i, Tendsto (fun d => ∫ x, |X i d x - y i| ∂μ d) atTop (𝓝 0)) :
    Tendsto (fun d => ∫ x, |(∑ i ∈ s, X i d x) - ∑ i ∈ s, y i| ∂μ d) atTop (𝓝 0) := by
  have hsum := tendsto_finsetSum (a := fun _ => (0:ℝ)) s (fun i _ => hl i)
  rw [Finset.sum_const_zero] at hsum
  refine squeeze_zero (fun d => integral_nonneg fun x => abs_nonneg _) ?_ hsum
  intro d
  have hi' (i : ι) : Integrable (fun x => |X i d x - y i|) (μ d) :=
    ((hi i d).sub (integrable_const _)).abs
  rw [← integral_finsetSum s (fun i _ => hi' i)]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (integrable_finsetSum s fun i _ => hi' i) (.of_forall fun x => ?_)
  dsimp only
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

private abbrev pairMoment (t : ℝ) (k l d : ℕ) (z : MatE d × MatE d) :=
  (normalized z.1 ^ k * normalized (pos t z) ^ l).trace / (d:ℝ)

private lemma poly_pair_integrable (t : ℝ) (p q : ℝ[X]) (d : ℕ)
    (hi : ∀ k l, Integrable (pairMoment t k l d) (pairLaw (MatE d))) :
    Integrable (fun z => (aeval (normalized z.1) p *
      aeval (normalized (pos t z)) q).trace / (d:ℝ)) (pairLaw (MatE d)) := by
  simp_rw [pair_trace_expand]
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (hi k l).const_mul _

private lemma poly_pair_limit (t : ℝ) (p q : ℝ[X]) (R : ℕ → ℕ → ℝ)
    (hi : ∀ k l d, Integrable (pairMoment t k l d) (pairLaw (MatE d)))
    (hl : ∀ k l, Tendsto (fun d => ∫ z, |pairMoment t k l d z - R k l| ∂pairLaw (MatE d))
      atTop (𝓝 0)) :
    Tendsto (fun d => ∫ z, |(aeval (normalized z.1) p *
      aeval (normalized (pos t z)) q).trace / (d:ℝ) -
      ∑ k ∈ Finset.range (p.natDegree+1), ∑ l ∈ Finset.range (q.natDegree+1),
        (p.coeff k * q.coeff l) * R k l| ∂pairLaw (MatE d)) atTop (𝓝 0) := by
  let μ (d : ℕ) := pairLaw (MatE d)
  let X (k l d : ℕ) (z : MatE d × MatE d) := p.coeff k * q.coeff l * pairMoment t k l d z
  let y (k l : ℕ) := p.coeff k * q.coeff l * R k l
  let S := Finset.range (q.natDegree+1)
  have hX (k l d : ℕ) : Integrable (X k l d) (μ d) := (hi k l d).const_mul _
  have hlim (k l : ℕ) : Tendsto (fun d => ∫ z, |X k l d z - y k l| ∂μ d) atTop (𝓝 0) := by
    simp only [X, y, ← mul_sub, abs_mul, integral_const_mul]
    simpa only [mul_zero, abs_mul, μ] using (hl k l).const_mul |p.coeff k * q.coeff l|
  simp_rw [pair_trace_expand]
  exact l1_finsetSum μ (Finset.range (p.natDegree+1))
    (fun k d z => ∑ l ∈ S, X k l d z) (fun k => ∑ l ∈ S, y k l)
    (fun k d => integrable_finsetSum _ fun l _ => hX k l d)
    (fun k => l1_finsetSum μ S (X k) (y k) (hX k) (hlim k))

theorem posPoly_integrable (t : ℝ) (N d : ℕ) :
    Integrable (fun z => (aeval (normalized z.1) (posPoly N) *
      aeval (normalized (pos t z)) (posPoly N)).trace / (d:ℝ)) (pairLaw (MatE d)) :=
  poly_pair_integrable t _ _ d (fun k l => monomial_integrable t k l d)

/-- Mean absolute convergence for a fixed truncation of the positive part. -/
theorem posPoly_limit (t : ℝ) (N : ℕ) :
    Tendsto (fun d => ∫ z, |(aeval (normalized z.1) (posPoly N) *
      aeval (normalized (pos t z)) (posPoly N)).trace / (d:ℝ) -
      ∑ j ∈ Finset.range N, posCoeff j ^ 2 * Real.cos t ^ j| ∂pairLaw (MatE d)) atTop (𝓝 0) := by
  have hlim := poly_pair_limit t (posPoly N) (posPoly N) (mixed (Real.cos t))
    (monomial_integrable t) (monomial_limit t)
  let L := (posPoly N).natDegree + 1
  have hp : (posPoly N).natDegree < N + L := by unfold L; omega
  have hdiag := mixed_kernel (mixed_zero (Real.cos t)) (mixed_succ _) (posPoly N) (posPoly N) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    hp hp
  rw [Finset.sum_range_add] at hdiag
  have hzero (j : ℕ) : chebCoeff (fun x => (posPoly N).eval x) (N+j) = 0 := by
    rw [chebCoeff_posPoly, ite_eq_right (by omega)]
  simp only [hzero, zero_mul, Finset.sum_const_zero, add_zero] at hdiag
  have he : (∑ j ∈ Finset.range N, chebCoeff (fun x => (posPoly N).eval x) j *
      chebCoeff (fun x => (posPoly N).eval x) j * Real.cos t ^ j) =
      ∑ j ∈ Finset.range N, posCoeff j ^ 2 * Real.cos t ^ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [chebCoeff_posPoly, ite_eq_left (Finset.mem_range.mp hj), sq]
  simp only [hdiag.trans he] at hlim
  exact hlim

end EllipsoidFitting.CriticalCLT.GOE.Pair
