import graph.mp.whole_strip_detector_bound
import graph.finite.mp.logarithmic_ratio
import Mathlib.Algebra.Polynomial.Eval.Degree
import graph.mp.even_cyclic_detector_sum_bound

/-!
# Even cyclic detector bound

This module collects the following parts, each in its own section:

- `whole_strip_detector_bound`: Exact finite-feature scale in the whole strip detector
- `even_cyclic_detector_bound`: Exact finite-a normalization of the whole cyclic detector bound
-/

/-! ## `whole_strip_detector_bound` -/

section

/-! # Exact finite-feature scale in the whole strip detector

The complete variable-length kernel is rescaled before its signed
polynomial functional is bounded. The retained decay is (a*gamma)^N;
there is no coefficientwise replacement of the finite aspect.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

theorem mpOrthogonal_isMonicOfDegree (γ : ℝ) (n : ℕ) :
    IsMonicOfDegree (mpOrthogonal γ n) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa only [mpOrthogonal_one] using isMonicOfDegree_X_sub_one (1+γ)
  | more n ih0 ih1 =>
    rw [mpOrthogonal_add_two]
    have hprod : IsMonicOfDegree ((X-C (1+γ))*mpOrthogonal γ (n+1)) (n+2) := by
      convert (isMonicOfDegree_X_sub_one (1+γ)).mul ih1 using 1
      omega
    apply hprod.sub
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [ih0.natDegree_eq];omega)

theorem mpSeriesRootFunctional_C_mul {c : ℝ} (hc : c≠0)
    (p : ℝ[X]) (S : PowerSeries ℝ) :
    mpSeriesRootFunctional (C c*p) S=c*mpSeriesRootFunctional p S := by
  simp only [mpSeriesRootFunctional,natDegree_C_mul hc,coeff_C_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem mpSeriesRootFunctional_rescale {a : ℝ} (ha : a≠0)
    (p : ℝ[X]) (S : PowerSeries ℝ) :
    mpSeriesRootFunctional p (PowerSeries.rescale a S)=
      mpSeriesRootFunctional (p.comp (C a*X)) S := by
  simp only [mpSeriesRootFunctional,natDegree_comp,natDegree_C_mul_X a ha,
    Nat.mul_one,comp_C_mul_X_coeff,PowerSeries.coeff_rescale]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem mpSeriesRootFunctional_finite_detector_rescale {a : ℝ} (ha : a≠0)
    (γ : ℝ) (n : ℕ) (S : PowerSeries ℝ) :
    mpSeriesRootFunctional ((finiteMPOrthogonal a γ n)^2) (PowerSeries.rescale a S)=
      a^(2*n)*mpSeriesRootFunctional ((mpOrthogonal (γ/a) n)^2) S := by
  have hp : ((finiteMPOrthogonal a γ n)^2).comp (C a*X)=
      C (a^(2*n))*(mpOrthogonal (γ/a) n)^2 := by
    rw [Polynomial.pow_comp,finiteMPOrthogonal_comp_scale ha,mul_pow,←Polynomial.C_pow,
      ←pow_mul,show n*2=2*n by omega]
  rw [mpSeriesRootFunctional_rescale ha,hp,mpSeriesRootFunctional_C_mul (pow_ne_zero _ ha)]

/-- The finite coordinate scale is kept through the entire clean/dirty
resolvent product, including the exact detector degree. -/
theorem finiteMPWholeStripResolvent_detector_abs_le {a γ : ℝ} {M : ℕ → ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hγa : γ < a)
    (hM : IsMPMomentRecurrence (γ/a) M) (n c b s t : ℕ) :
    |mpSeriesRootFunctional ((finiteMPOrthogonal a γ (n+1))^2)
        (PowerSeries.rescale a (mpWholeStripResolventSeries (γ/a) M c b s t))| ≤
      (8*((n+1 : ℕ) : ℝ)*((4*n+4 : ℕ) : ℝ)^4*(a*γ)^(n+1))*
        ((Real.sqrt (γ/a))⁻¹^(c+b)*(1+Real.sqrt (γ/a))^t*
          ((1-Real.sqrt (γ/a))⁻¹)^b*((2*n+3 : ℕ) : ℝ)^s) := by
  have hν : 0 < γ/a := div_pos hγ ha
  have hν1 : γ/a < 1 := (div_lt_one ha).mpr hγa
  have hdeg : ((mpOrthogonal (γ/a) (n+1))^2).natDegree ≤ 2*n+2 := by
    rw [natDegree_pow,(mpOrthogonal_isMonicOfDegree (γ/a) (n+1)).natDegree_eq]
    omega
  have hbase:=mpWholeStripResolventSeries_detector_abs_le hν hν1 hM n c b s t (2*n+2) hdeg
  have hpow : a^(2*(n+1))*(γ/a)^(n+1)=(a*γ)^(n+1) := by
    rw [pow_mul,←mul_pow]
    congr 1
    field_simp [ha.ne']
  rw [mpSeriesRootFunctional_finite_detector_rescale ha.ne',abs_mul,
    abs_of_nonneg (pow_nonneg ha.le _)]
  calc
    _≤ a^(2*(n+1))*((8*((n+1 : ℕ) : ℝ)*((2*n+2+2*n+2 : ℕ) : ℝ)^4*(γ/a)^(n+1))*
        ((Real.sqrt (γ/a))⁻¹^(c+b)*(1+Real.sqrt (γ/a))^t*
          ((1-Real.sqrt (γ/a))⁻¹)^b*((2*n+2+1 : ℕ) : ℝ)^s)) :=
      mul_le_mul_of_nonneg_left hbase (pow_nonneg ha.le _)
    _=(8*((n+1 : ℕ) : ℝ)*((4*n+4 : ℕ) : ℝ)^4*
        (a^(2*(n+1))*(γ/a)^(n+1)))*
        ((Real.sqrt (γ/a))⁻¹^(c+b)*(1+Real.sqrt (γ/a))^t*
          ((1-Real.sqrt (γ/a))⁻¹)^b*((2*n+3 : ℕ) : ℝ)^s) := by
      rw [show 2*n+2+2*n+2=4*n+4 by omega,show 2*n+2+1=2*n+3 by omega]
      ring
    _=_ := by rw [hpow]

/-- On the actual compact aspect window, the whole signed functional
has polynomial degree loss per fixed suppressed-skeleton cell. -/
theorem finiteMPWholeStripResolvent_detector_window_abs_le {a γ : ℝ} {M : ℕ → ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hνlo : 1/4 ≤ γ/a) (hνhi : γ/a ≤ 7/8)
    (hM : IsMPMomentRecurrence (γ/a) M) (n c b s t : ℕ) :
    |mpSeriesRootFunctional ((finiteMPOrthogonal a γ (n+1))^2)
        (PowerSeries.rescale a (mpWholeStripResolventSeries (γ/a) M c b s t))| ≤
      (8*((n+1 : ℕ) : ℝ)*((4*n+4 : ℕ) : ℝ)^4*(a*γ)^(n+1))*
        (32*((2*n+3 : ℕ) : ℝ))^(c+b+s+t) := by
  let u:=Real.sqrt (γ/a)
  have hν1 : γ/a < 1 := by linarith
  have hγa : γ < a := (div_lt_one ha).mp hν1
  have hu : 0 < u := Real.sqrt_pos.2 (div_pos hγ ha)
  have hul : (1/2 : ℝ) ≤ u := Real.le_sqrt_of_sq_le (by nlinarith [hνlo])
  have huh : u ≤ (15/16 : ℝ) := (Real.sqrt_le_iff).mpr ⟨by norm_num,by nlinarith [hνhi]⟩
  have hui : u⁻¹ ≤ (2 : ℝ) := by
    calc
      u⁻¹ ≤ ((1/2 : ℝ))⁻¹ := inv_anti₀ (by norm_num) hul
      _=2 := by norm_num
  have hdu : 0 < 1-u := by linarith
  have hdi : (1-u)⁻¹ ≤ (16 : ℝ) := by
    calc
      (1-u)⁻¹ ≤ ((1/16 : ℝ))⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _=16 := by norm_num
  have hib : u⁻¹*(1-u)⁻¹ ≤ (32 : ℝ) := by
    have h:=mul_le_mul hui hdi (inv_nonneg.mpr hdu.le) (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at h
    exact h
  have hfixed : u⁻¹^(c+b)*(1+u)^t*((1-u)⁻¹)^b ≤ (32 : ℝ)^(c+b+t) := by
    calc
      _=u⁻¹^c*(u⁻¹*(1-u)⁻¹)^b*(1+u)^t := by rw [pow_add,mul_pow];ring
      _≤(32 : ℝ)^c*32^b*32^t := by
        have hc:=pow_le_pow_left₀ (inv_nonneg.mpr hu.le) (hui.trans (by norm_num : (2 : ℝ) ≤ 32)) c
        have hb:=pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hu.le) (inv_nonneg.mpr hdu.le)) hib b
        have ht:=pow_le_pow_left₀ (by positivity : 0 ≤ 1+u) (by linarith : 1+u ≤ 32) t
        have hcb:=mul_le_mul hc hb (by positivity) (by positivity)
        exact mul_le_mul hcb ht (by positivity) (by positivity)
      _=_ := by rw [pow_add,pow_add]
  have hn : (1 : ℝ) ≤ ((2*n+3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*n+3)
  have hpoly : (32 : ℝ)^(c+b+t)*((2*n+3 : ℕ) : ℝ)^s ≤
      (32*((2*n+3 : ℕ) : ℝ))^(c+b+s+t) := by
    rw [mul_pow]
    exact mul_le_mul
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 32) (by omega : c+b+t ≤ c+b+s+t))
      (pow_le_pow_right₀ hn (by omega : s ≤ c+b+s+t))
      (pow_nonneg (by positivity) s) (pow_nonneg (by norm_num) _)
  have hbase:=finiteMPWholeStripResolvent_detector_abs_le ha hγ hγa hM n c b s t
  exact hbase.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hfixed (pow_nonneg (by positivity) s)).trans hpoly)
      (by positivity))

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `even_cyclic_detector_bound` -/

section

/-! # Exact finite-a normalization of the whole cyclic detector bound

The literal coefficient a^k in an original numerical word cancels against
the detector's composition scale. The bound retains (a*gamma)^n exactly;
no exponential loss from replacing the finite parameter by one is used.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

theorem mpEvenCyclicRootFunctional_C_mul {c : ℝ} (hc : c≠0)
    (γ : ℝ) (M : ℕ → ℝ) (p : ℝ[X]) (ell : ℕ) :
    mpEvenCyclicRootFunctional γ M (C c*p) ell=
      c*mpEvenCyclicRootFunctional γ M p ell := by
  simp only [mpEvenCyclicRootFunctional,natDegree_C_mul hc,coeff_C_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

noncomputable def finiteMPEvenCyclicRootFunctional (a γ : ℝ) (M : ℕ → ℝ)
    (p : ℝ[X]) (ell : ℕ) : ℝ :=
  ∑ k∈Finset.range (p.natDegree+1),(k : ℝ)*p.coeff k*
    (a^k*(γ/a)^ell*PowerSeries.coeff k ((mpCoreTreeSeries M)^(2*ell)))

theorem finiteMPEvenCyclicRootFunctional_eq_comp {a : ℝ} (ha : a≠0)
    (γ : ℝ) (M : ℕ → ℝ) (p : ℝ[X]) (ell : ℕ) :
    finiteMPEvenCyclicRootFunctional a γ M p ell=
      mpEvenCyclicRootFunctional (γ/a) M (p.comp (C a*X)) ell := by
  simp only [finiteMPEvenCyclicRootFunctional,mpEvenCyclicRootFunctional,
    natDegree_comp,natDegree_C_mul_X a ha,Nat.mul_one,comp_C_mul_X_coeff]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem finiteMPEvenCyclicRootFunctional_detector_eq {a : ℝ} (ha : a≠0)
    (γ : ℝ) (M : ℕ → ℝ) (n ell : ℕ) :
    finiteMPEvenCyclicRootFunctional a γ M ((finiteMPOrthogonal a γ n)^2) ell=
      a^(2*n)*mpEvenCyclicRootFunctional (γ/a) M ((mpOrthogonal (γ/a) n)^2) ell := by
  have hp : ((finiteMPOrthogonal a γ n)^2).comp (C a*X)=
      C (a^(2*n))*(mpOrthogonal (γ/a) n)^2 := by
    rw [Polynomial.pow_comp,finiteMPOrthogonal_comp_scale ha,mul_pow,←Polynomial.C_pow,
      ←pow_mul,show n*2=2*n by omega]
  rw [finiteMPEvenCyclicRootFunctional_eq_comp ha,hp,
    mpEvenCyclicRootFunctional_C_mul (pow_ne_zero _ ha)]

theorem finiteMPEvenCyclicRootFunctional_weighted_detector_sum_abs_le
    {a γ : ℝ} {M : ℕ → ℝ} (ha : 0< a) (hγ : 0<γ) (hγa : γ≤ a)
    (hM : IsMPMomentRecurrence (γ/a) M) (n : ℕ) (w : ℕ → ℝ)
    (hw : ∀ r∈Finset.range (n+1),|w r|≤1) :
    |∑ r∈Finset.range (n+1),w r*
        finiteMPEvenCyclicRootFunctional a γ M ((finiteMPOrthogonal a γ (n+1))^2) (r+1)| ≤
      8*((n+1 : ℕ) : ℝ)^2*((4*n+4 : ℕ) : ℝ)^4*(a*γ)^(n+1) := by
  have hν : 0<γ/a := div_pos hγ ha
  have hν1 : γ/a≤1 := (div_le_one ha).mpr hγa
  have hs := mpEvenCyclicRootFunctional_weighted_detector_sum_abs_le hν hν1 hM n w hw
  have he : (∑ r∈Finset.range (n+1),w r*
      finiteMPEvenCyclicRootFunctional a γ M ((finiteMPOrthogonal a γ (n+1))^2) (r+1))=
      a^(2*(n+1))*(∑ r∈Finset.range (n+1),w r*
        mpEvenCyclicRootFunctional (γ/a) M ((mpOrthogonal (γ/a) (n+1))^2) (r+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [finiteMPEvenCyclicRootFunctional_detector_eq ha.ne']
    ring
  have hpow : a^(2*(n+1))*(γ/a)^(n+1)=(a*γ)^(n+1) := by
    rw [pow_mul,←mul_pow]
    congr 1
    field_simp [ha.ne']
  rw [he,abs_mul,abs_of_nonneg (pow_nonneg ha.le _)]
  calc
    _≤ a^(2*(n+1))*(8*((n+1 : ℕ) : ℝ)^2*((4*n+4 : ℕ) : ℝ)^4*(γ/a)^(n+1)) :=
      mul_le_mul_of_nonneg_left hs (pow_nonneg ha.le _)
    _=(8*((n+1 : ℕ) : ℝ)^2*((4*n+4 : ℕ) : ℝ)^4)*(a^(2*(n+1))*(γ/a)^(n+1)) := by ring
    _=_ := by rw [hpow]

end EllipsoidFitting.Graph.MPInverse

end
