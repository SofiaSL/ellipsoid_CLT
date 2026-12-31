import Ellipsoid.CLT.covariance_fluctuation

/-! # Two independent probes for a mixed covariance

A second independent probe turns the squared conditional covariance of a
proxy with an old energy into a single integral against the product of
the centered energies. Centering removes any constant in the conditional
product of the proxies. Cauchy–Schwarz then bounds the mixed term using
only the concentration of that product and the variance of the energy.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace EllipsoidFitting.CriticalCLT.CovarianceCut

open private fiber_lp covariance_centered from Ellipsoid.CLT.covariance_cut

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {H : A × B → ℝ} {Y : B → ℝ}

/-! ## The two products -/

/-- Product of proxies at independent probes, averaged over their common row. -/
def replica (μ : Measure A) (H : A × B → ℝ) (z : B × B) :=
  ∫ a, H (a,z.1) * H (a,z.2) ∂μ

private lemma replica_product_lp (hh : MemLp H 4 (μ.prod ν)) :
    MemLp (fun p : (B × B) × A => H (p.2,p.1.1) * H (p.2,p.1.2)) 2
      ((ν.prod ν).prod μ) := by
  have h (U : B × B → B) (hu : MeasurePreserving U (ν.prod ν) ν) :
      MemLp (fun p : (B × B) × A => H (p.2,U p.1)) 4 ((ν.prod ν).prod μ) :=
    hh.comp_measurePreserving (((MeasurePreserving.id μ).prod hu).comp
      Measure.measurePreserving_swap)
  have : ENNReal.HolderTriple 4 4 2 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  exact (h _ measurePreserving_fst).fun_mul (h _ measurePreserving_snd)

lemma replica_lp (hh : MemLp H 4 (μ.prod ν)) :
    MemLp (replica μ H) 2 (ν.prod ν) :=
  average_lp (replica_product_lp hh)

private def centeredPair (ν : Measure B) (Y : B → ℝ) (z : B × B) :=
  (Y z.1 - ∫ b, Y b ∂ν) * (Y z.2 - ∫ b, Y b ∂ν)

private lemma centeredPair_lp (hy : MemLp Y 2 ν) :
    MemLp (centeredPair ν Y) 2 (ν.prod ν) := by
  let Z := fun b => Y b - ∫ x, Y x ∂ν
  have hz : MemLp Z 2 ν := hy.sub (memLp_const _)
  have hm : AEStronglyMeasurable (centeredPair ν Y) (ν.prod ν) :=
    (hz.comp_fst ν).aestronglyMeasurable.mul (hz.comp_snd ν).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  simp only [centeredPair, mul_pow]
  exact hz.integrable_sq.mul_prod hz.integrable_sq

private lemma centeredPair_zero (hy : MemLp Y 2 ν) :
    (∫ z, centeredPair ν Y z ∂ν.prod ν) = 0 := by
  let Z := fun b => Y b - ∫ x, Y x ∂ν
  have hz : (∫ b, Z b ∂ν) = 0 := by
    simp only [Z, integral_sub (hy.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  exact (integral_prod_mul Z Z).trans (by rw [hz, zero_mul])

private lemma centeredPair_variance (hy : MemLp Y 2 ν) :
    Var[centeredPair ν Y; ν.prod ν] = Var[Y; ν] ^ 2 := by
  rw [variance_eq_sub (centeredPair_lp hy), centeredPair_zero hy, zero_pow (by decide),
    sub_zero, variance_eq_integral hy.aemeasurable, sq (∫ b, _ ∂ν)]
  simp only [Pi.pow_apply, centeredPair, mul_pow]
  exact integral_prod_mul (fun b => (Y b - ∫ x, Y x ∂ν)^2) (fun b => (Y b - ∫ x, Y x ∂ν)^2)

/-! ## Conditional square as a covariance of two products -/

private lemma pairing_replica_eq (hh : MemLp H 4 (μ.prod ν)) (hy : MemLp Y 2 ν) :
    (∫ a, pairing ν H Y a ^ 2 ∂μ) =
      covariance (replica μ H) (centeredPair ν Y) (ν.prod ν) := by
  let F (p : (B × B) × A) :=
    H (p.2,p.1.1) * H (p.2,p.1.2) * centeredPair ν Y p.1
  have hi : Integrable F ((ν.prod ν).prod μ) :=
    (replica_product_lp hh).integrable_mul ((centeredPair_lp hy).comp_fst μ)
  calc
    _ = ∫ p, F p ∂(ν.prod ν).prod μ := by
      rw [integral_prod_symm F hi]
      refine integral_congr_ae ?_
      filter_upwards [fiber_lp (hh.mono_exponent (show (2:ENNReal) ≤ 4 by norm_num))] with a ha
      let f := fun b => H (a,b) * (Y b - ∫ x, Y x ∂ν)
      rw [pairing, covariance_centered ha hy rfl, sq, ← integral_prod_mul f f]
      refine integral_congr_ae (.of_forall fun z => ?_)
      exact mul_mul_mul_comm _ _ _ _
    _ = _ := by
      rw [integral_prod F hi, covariance_eq_sub (replica_lp hh) (centeredPair_lp hy),
        centeredPair_zero hy, mul_zero, sub_zero]
      simp only [F, integral_mul_const, Pi.mul_apply, replica]


/-- At a fixed row take two independent probes. In the squared pairing the
centered probe product has mean zero, so any constant k can be removed
from the row average. Its L² norm is the energy variance.
Paper: Companion Proposition 8.3, fluctuations of the conditional covariance. -/
theorem pairing_second_replica (hh : MemLp H 4 (μ.prod ν)) (hy : MemLp Y 2 ν) (k : ℝ) :
    (∫ a, pairing ν H Y a ^ 2 ∂μ) ≤
      Real.sqrt (∫ z, (replica μ H z - k)^2 ∂ν.prod ν) * Var[Y; ν] := by
  have hr := replica_lp hh
  have hs : MemLp (fun z => replica μ H z - k) 2 (ν.prod ν) := hr.sub (memLp_const k)
  have h := covariance_sq hs (centeredPair_lp hy)
  rw [covariance_sub_const_left (hr.integrable one_le_two), centeredPair_variance hy] at h
  have hu : Var[fun z => replica μ H z - k; ν.prod ν] ≤
      ∫ z, (replica μ H z - k)^2 ∂ν.prod ν := variance_le_expectation_sq hs.aestronglyMeasurable
  have hv := Real.sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _)))
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _),
    Real.sqrt_sq (variance_nonneg _ _)] at hv
  rw [pairing_replica_eq hh hy]
  exact (le_abs_self _).trans hv

/-- Direct one-loss contribution using only the fourth moment, the proxy
approximation, the old variance bound and the replica error.
Paper: Companion Proposition 8.3, fluctuations of the conditional covariance. -/
theorem cost_le_replica (F : A × B → ℝ) (hh : MemLp H 4 (μ.prod ν))
    (hy : MemLp Y 2 ν) {v : ℝ} (hv : Var[Y; ν] ≤ v) (k : ℝ) :
    cost μ ν F H Y v ≤ (∫ p, F p ^ 4 ∂μ.prod ν) +
      2 * v * ((∫ p, (F p - H p)^2 ∂μ.prod ν) +
        Real.sqrt (∫ z, (replica μ H z - k)^2 ∂ν.prod ν)) := by
  have h := (pairing_second_replica hh hy k).trans
    (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _))
  unfold cost
  linarith only [h]

end EllipsoidFitting.CriticalCLT.CovarianceCut
