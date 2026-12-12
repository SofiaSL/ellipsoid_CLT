import graph.offdiag.gram.ordered.gap_mp_series
import graph.offdiag.gram.bare.cycle_intrinsic_blocks
import graph.mp.series_coefficient_support
import graph.finite.mp.even_cyclic_detector_bound

/-!
# Cycle detector

This module collects the following parts, each in its own section:

- `gap_arrays`: Exact finite products of independent chronological gap records
- `cycle_series`: Exact finite-scale series of the independent decorated bare family
- `cycle_detector`: Whole signed detector of the independent decorated-cycle family
-/

/-! ## `gap_arrays` -/

section

/-! # Exact finite products of independent chronological gap records

The family records every local word, original Fin2 orientation and ordered
unit list. Arrays are finite at each total decoration length, and their
actual weight sums are exactly coefficients of powers of the gap series.
The independent bare orientation family then supplies its exact factor.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 def GramIndependentGapArray : ℕ → ℕ → Type
  | 0,0 => Unit
  | 0,_n+1 => Empty
  | r+1,n => Σ q : Fin (n+1),GramIndependentGapDecoration q.val × GramIndependentGapArray r (n-q.val)

 noncomputable def gramIndependentGapArrayFintype :
    (r n : ℕ) → Fintype (GramIndependentGapArray r n)
  | 0,0 => inferInstanceAs (Fintype Unit)
  | 0,n+1 => inferInstanceAs (Fintype Empty)
  | r+1,n => by
    letI (q : Fin (n+1)) : Fintype (GramIndependentGapArray r (n-q.val)) :=
      gramIndependentGapArrayFintype r (n-q.val)
    exact inferInstanceAs (Fintype (Σ q : Fin (n+1),
      GramIndependentGapDecoration q.val × GramIndependentGapArray r (n-q.val)))

 attribute [instance] gramIndependentGapArrayFintype

 noncomputable def gramIndependentGapArrayWeight (d m : ℕ) :
    (r n : ℕ) → GramIndependentGapArray r n → ℝ
  | 0,_,_ => 1
  | r+1,n,C => gramIndependentGapDecorationWeight C.1.val d m C.2.1 *
      gramIndependentGapArrayWeight d m r (n-C.1.val) C.2.2

 noncomputable def gramIndependentGapArrayCoefficient (r n d m : ℕ) : ℝ :=
  ∑ C : GramIndependentGapArray r n,gramIndependentGapArrayWeight d m r n C

 theorem gramIndependentGapArrayCoefficient_zero (n d m : ℕ) :
    gramIndependentGapArrayCoefficient 0 n d m = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    change (∑ _C : Unit,(1 : ℝ)) = 1
    simp
  | succ n =>
    change (∑ C : Empty,gramIndependentGapArrayWeight d m 0 (n+1) C) = 0
    exact Finset.sum_eq_zero (fun C _ => Empty.elim C)

 theorem gramIndependentGapArrayCoefficient_succ (r n d m : ℕ) :
    gramIndependentGapArrayCoefficient (r+1) n d m =
      ∑ q : Fin (n+1),gramIndependentGapDecorationCoefficient q.val d m *
        gramIndependentGapArrayCoefficient r (n-q.val) d m := by
  change (∑ C : (Σ q : Fin (n+1),
      GramIndependentGapDecoration q.val × GramIndependentGapArray r (n-q.val)),
      gramIndependentGapDecorationWeight C.1.val d m C.2.1 *
        gramIndependentGapArrayWeight d m r (n-C.1.val) C.2.2) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul]
  rfl

 theorem gramIndependentGapArrayCoefficient_eq_coeff_pow (r n d m : ℕ) :
    gramIndependentGapArrayCoefficient r n d m =
      PowerSeries.coeff n ((gramIndependentGapWeightSeries d m)^r) := by
  induction r generalizing n with
  | zero =>
    rw [gramIndependentGapArrayCoefficient_zero,pow_zero,PowerSeries.coeff_one]
  | succ r ih =>
    rw [gramIndependentGapArrayCoefficient_succ,pow_succ',PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Fin.sum_univ_eq_sum_range
        (fun q : ℕ => gramIndependentGapDecorationCoefficient q d m *
          gramIndependentGapArrayCoefficient r (n-q) d m)]
    apply Finset.sum_congr rfl
    intro q _
    rw [ih]
    simp only [gramIndependentGapWeightSeries,PowerSeries.coeff_mk]

 abbrev GramIndependentDecoratedCycle (ell n : ℕ) :=
  (Fin ell → Equiv.Perm (Fin 2)) × GramIndependentGapArray (2*ell) n

 noncomputable def gramIndependentDecoratedCycleWeight (ell n d m : ℕ)
    (C : GramIndependentDecoratedCycle ell n) : ℝ :=
  gramGeneratedColorWeight (gramBareCycleRawPairing ell C.1) d m *
    gramIndependentGapArrayWeight d m (2*ell) n C.2

 theorem gramIndependentDecoratedCycleWeight_sum (ell n d m : ℕ) (hell : 0 < ell)
    (hd : 0 < d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ) :
    (∑ C : GramIndependentDecoratedCycle ell n,gramIndependentDecoratedCycleWeight ell n d m C) =
      (gramFiniteFeatureScale d*γ)^ell *
        PowerSeries.coeff n ((gramIndependentGapWeightSeries d m)^(2*ell)) := by
  unfold gramIndependentDecoratedCycleWeight
  rw [Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul,gramBareCycleGeneratedColorWeight_sum_orientations ell hell d m hd hcal]
  rw [←gramIndependentGapArrayCoefficient_eq_coeff_pow]
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cycle_series` -/

section

/-! # Exact finite-scale series of the independent decorated bare family

The orientation sum and all chronological gap records are kept together.
Their whole formal series has precisely the finite-a MP core scaling;
no absolute value of individual power coefficients is taken.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

 noncomputable def gramIndependentCycleWeightSeries (ell d m : ℕ) : PowerSeries ℝ :=
  PowerSeries.C (∑ π : Fin ell → Equiv.Perm (Fin 2),
    gramGeneratedColorWeight (gramBareCycleRawPairing ell π) d m) *
      (PowerSeries.X*gramIndependentGapWeightSeries d m)^(2*ell)

 theorem gramIndependentCycleWeightSeries_coeff_add (ell n d m : ℕ) (hell : 0 < ell)
    (hd : 0 < d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ) :
    PowerSeries.coeff (n+2*ell) (gramIndependentCycleWeightSeries ell d m) =
      ∑ C : GramIndependentDecoratedCycle ell n,gramIndependentDecoratedCycleWeight ell n d m C := by
  rw [gramIndependentCycleWeightSeries,PowerSeries.coeff_C_mul,mul_pow,
    PowerSeries.coeff_X_pow_mul,gramBareCycleGeneratedColorWeight_sum_orientations ell hell d m hd hcal]
  exact (gramIndependentDecoratedCycleWeight_sum ell n d m hell hd hcal).symm

 theorem gramIndependentCycleWeightSeries_eq_finite_rescale (ell : ℕ) (hell : 0 < ell)
    {d m : ℕ} (hd : 1 < d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ) :
    gramIndependentCycleWeightSeries ell d m =
      PowerSeries.C ((γ/gramFiniteFeatureScale d)^ell) *
        PowerSeries.rescale (gramFiniteFeatureScale d)
          ((mpCoreTreeSeries (FiniteNoncrossing.ncMPMoment (γ/gramFiniteFeatureScale d)))^(2*ell)) := by
  let a := gramFiniteFeatureScale d
  have ha : a ≠ 0 := by
    have hp : 0 < a := by
      dsimp only [a]
      rw [gramFiniteFeatureScale_eq_pair_scale hd]
      have hdR : (1 : ℝ) < d := by exact_mod_cast hd
      positivity
    exact hp.ne'
  have hν : gramFiniteFeatureAspect d m = γ/a := by
    dsimp only [gramFiniteFeatureAspect,a]
    rw [hcal]
  have hg := gramIndependentGapWeightSeries_eq_finite_MP_tail hd hm
  rw [hν] at hg
  rw [gramIndependentCycleWeightSeries,
    gramBareCycleGeneratedColorWeight_sum_orientations ell hell d m (by omega) hcal,hg]
  change PowerSeries.C ((a*γ)^ell) *
      (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries (FiniteNoncrossing.ncMPMoment (γ/a))))^(2*ell) = _
  have he : (a*γ)^ell = (γ/a)^ell*a^(2*ell) := by
    rw [pow_mul,←mul_pow]
    congr 1
    field_simp [ha]
  have hr : PowerSeries.rescale a
      ((mpCoreTreeSeries (FiniteNoncrossing.ncMPMoment (γ/a)))^(2*ell)) =
      PowerSeries.C (a^(2*ell)) *
        (PowerSeries.X*PowerSeries.rescale a
          (mpRecurrenceTailSeries (FiniteNoncrossing.ncMPMoment (γ/a))))^(2*ell) := by
    rw [map_pow,mpCoreTreeSeries,map_mul,PowerSeries.rescale_X]
    rw [show PowerSeries.C a*PowerSeries.X*
        PowerSeries.rescale a (mpRecurrenceTailSeries (FiniteNoncrossing.ncMPMoment (γ/a))) =
        PowerSeries.C a*(PowerSeries.X*
          PowerSeries.rescale a (mpRecurrenceTailSeries (FiniteNoncrossing.ncMPMoment (γ/a)))) by ring,
      mul_pow,map_pow]
  change PowerSeries.C ((a*γ)^ell) *
      (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries (FiniteNoncrossing.ncMPMoment (γ/a))))^(2*ell) =
      PowerSeries.C ((γ/a)^ell) * PowerSeries.rescale a
        ((mpCoreTreeSeries (FiniteNoncrossing.ncMPMoment (γ/a)))^(2*ell))
  rw [hr,he,map_mul]
  ring


 theorem gramIndependentCycleWeightSeries_coeff_finite_MP (ell k : ℕ) (hell : 0 < ell)
    {d m : ℕ} (hd : 1 < d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ) :
    PowerSeries.coeff k (gramIndependentCycleWeightSeries ell d m) =
      (gramFiniteFeatureScale d)^k * (γ/gramFiniteFeatureScale d)^ell *
        PowerSeries.coeff k ((mpCoreTreeSeries
          (FiniteNoncrossing.ncMPMoment (γ/gramFiniteFeatureScale d)))^(2*ell)) := by
  rw [gramIndependentCycleWeightSeries_eq_finite_rescale ell hell hd hm hcal,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_rescale]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cycle_detector` -/

section

/-! # Whole signed detector of the independent decorated-cycle family

The complete local orientation/word/list families are summed before
applying the detector. Exact finite-a normalization and the original
k/(2ell) root factor give a polynomial loss at the sharp variance scale.
The global original-family bijection remains a separate geometric proof.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

 noncomputable def gramIndependentCycleRootFunctional (ell d m : ℕ) (p : ℝ[X]) : ℝ :=
  (((2*ell : ℕ) : ℝ)⁻¹) * ∑ k∈Finset.range (p.natDegree+1),
    (k : ℝ)*p.coeff k*PowerSeries.coeff k (gramIndependentCycleWeightSeries ell d m)

 theorem gramIndependentCycleRootFunctional_eq_finite_MP (ell d m : ℕ) (hell : 0 < ell)
    (hd : 1 < d) (hm : 0 < m) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ)
    (p : ℝ[X]) :
    gramIndependentCycleRootFunctional ell d m p = (((2*ell : ℕ) : ℝ)⁻¹) *
      finiteMPEvenCyclicRootFunctional (gramFiniteFeatureScale d) γ
        (FiniteNoncrossing.ncMPMoment (γ/gramFiniteFeatureScale d)) p ell := by
  unfold gramIndependentCycleRootFunctional finiteMPEvenCyclicRootFunctional
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [gramIndependentCycleWeightSeries_coeff_finite_MP ell k hell hd hm hcal]

 theorem gramIndependentCycleRootFunctional_detector_sum_abs_le (n d m : ℕ)
    (hd : 1 < d) (hm : 0 < m) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ)
    (hγ : 0 < γ) (hγa : γ ≤ gramFiniteFeatureScale d) :
    |∑ r∈Finset.range (n+1), if r = 0 then 0 else
      gramIndependentCycleRootFunctional (r+1) d m
        ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2)| ≤
      8*((n+1 : ℕ) : ℝ)^2*((4*n+4 : ℕ) : ℝ)^4*
        (gramFiniteFeatureScale d*γ)^(n+1) := by
  let a := gramFiniteFeatureScale d
  let w : ℕ → ℝ := fun r => if r = 0 then 0 else (((2*(r+1) : ℕ) : ℝ)⁻¹)
  have ha : 0 < a := by
    dsimp only [a]
    rw [gramFiniteFeatureScale_eq_pair_scale hd]
    have hdR : (1 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hw (r : ℕ) (_hr : r∈Finset.range (n+1)) : |w r| ≤ 1 := by
    dsimp only [w]
    by_cases hr : r = 0
    · simp only [ite_eq_left hr,abs_zero,zero_le_one]
    · rw [ite_eq_right hr,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have hden : (1 : ℝ) ≤ ((2*(r+1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*(r+1))
      simpa only [inv_one] using inv_anti₀ zero_lt_one hden
  have he : (∑ r∈Finset.range (n+1), if r = 0 then 0 else
      gramIndependentCycleRootFunctional (r+1) d m ((finiteMPOrthogonal a γ (n+1))^2)) =
    ∑ r∈Finset.range (n+1),w r*finiteMPEvenCyclicRootFunctional a γ
      (FiniteNoncrossing.ncMPMoment (γ/a)) ((finiteMPOrthogonal a γ (n+1))^2) (r+1) := by
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r = 0
    · simp only [w,ite_eq_left hr,zero_mul]
    · simp only [w,ite_eq_right hr]
      exact gramIndependentCycleRootFunctional_eq_finite_MP (r+1) d m (by omega) hd hm hcal _
  change |∑ r∈Finset.range (n+1),if r = 0 then 0 else
    gramIndependentCycleRootFunctional (r+1) d m ((finiteMPOrthogonal a γ (n+1))^2)| ≤ _
  rw [he]
  exact finiteMPEvenCyclicRootFunctional_weighted_detector_sum_abs_le ha hγ hγa
    (FiniteNoncrossing.ncMPMoment_isMPRecurrence (γ/a)) n w hw

end EllipsoidFitting.Graph.CompressedLiftGram

end
