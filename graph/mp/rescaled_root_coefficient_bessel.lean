import graph.offdiag.schur.tensor_bessel_norm
import graph.mp.rescaled_tail_coefficient_bessel
import graph.mp.series_coefficient_support

/-!
# Rescaled root coefficient bessel

This module collects the following parts, each in its own section:

- `inverse_uniform_square_bound`: A cap-independent envelope for the literal inverse polynomial, followed by its genuine signed finite-feature independent-gap Bessel bound. The polynomial keeps the original aspect parameter throughout
- `rescaled_root_coefficient_bessel`: The protected-endpoint ordinary response has ROOT prefactor T, not TAIL prefactor G. Its exact finite-feature rescaling retains the original polynomial/aspect and the genuine clean-pair weight a*gamma
-/

/-! ## `inverse_uniform_square_bound` -/

section

/-! A cap-independent envelope for the literal inverse polynomial,
followed by its genuine signed finite-feature independent-gap Bessel
bound. The polynomial keeps the original aspect parameter throughout. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse
open MPForcedRecurrence

 theorem mpInversePolynomial_uniform_eval_bound {γ x : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hx : |x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)) (L : ℕ) :
    |(mpInversePolynomial γ L).eval x|≤54500:=by
  have hd:=finite_damped_kernel_le (by norm_num : (0 : ℝ)≤15/16)
    (by norm_num : (15/16 : ℝ)<1) ({L} : Finset ℕ)
  have hg:=finite_geometric_mass_le (by norm_num : (0 : ℝ)≤15/16)
    (by norm_num : (15/16 : ℝ)<1) ({L} : Finset ℕ)
  norm_num at hd hg
  have hmass : ((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L≤272:=by
    push_cast
    nlinarith only [hd,hg]
  have hlo:=mp_window_lower_bound hγ hγ1 hx
  have hxpos : 0< x:=by linarith
  have hi : |x⁻¹|≤100:=by
    rw [abs_of_pos (inv_pos.mpr hxpos)]
    have hh : (1 : ℝ)/x≤100:=(div_le_iff₀ hxpos).mpr (by linarith)
    simpa only [one_div] using hh
  have he:=mpInversePolynomial_uniform_eval_error hγ hγ1 hx L
  calc
    _=|((mpInversePolynomial γ L).eval x-x⁻¹)+x⁻¹|:=by congr 1;ring
    _≤|(mpInversePolynomial γ L).eval x-x⁻¹|+|x⁻¹|:=abs_add_le _ _
    _≤200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L+100:=add_le_add he hi
    _≤54500:=by nlinarith only [hmass]

end EllipsoidFitting.Graph.MPInverse
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

 theorem gramIndependentGapWeightSeries_inverse_polynomial_bessel {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (L : ℕ) (S : Finset ℕ) :
    (∑j∈S,(gramFiniteFeatureScale d*γ)^j*(mpSeriesCoefficientFunctional
      (mpInversePolynomial γ L)
      (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^j))^2)≤
        4*54500^2:=by
  apply gramIndependentGapWeightSeries_window_bessel hd hm hcal hγ hγ1
  intro x hx
  exact mpInversePolynomial_uniform_eval_bound hγ hγ1 hx L

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `rescaled_root_coefficient_bessel` -/

section

/-! The protected-endpoint ordinary response has ROOT prefactor T, not
TAIL prefactor G. Its exact finite-feature rescaling retains the original
polynomial/aspect and the genuine clean-pair weight a*gamma. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

 theorem mpSeriesCoefficientFunctional_rescaled_root_mode (p : ℝ[X]) (M : ℕ → ℝ)
    {a : ℝ} (ha : a≠0) (k : ℕ) :
    a^k*mpSeriesCoefficientFunctional p
      (PowerSeries.rescale a (mpRecurrenceSeries M)*
        (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries M))^k)=
      mpSeriesCoefficientFunctional (p.comp (C a*X))
        (mpRecurrenceSeries M*(mpCoreTreeSeries M)^k):=by
  have he : PowerSeries.rescale a (mpRecurrenceSeries M*(mpCoreTreeSeries M)^k)=
      PowerSeries.C (a^k)*(PowerSeries.rescale a (mpRecurrenceSeries M)*
        (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries M))^k):=by
    simp only [map_mul,map_pow,mpCoreTreeSeries,PowerSeries.rescale_X,mul_pow]
    rw [←map_pow]
    ring
  rw [←mpSeriesCoefficientFunctional_C_mul,←he,mpSeriesCoefficientFunctional_rescale p _ ha]

 theorem mpSeriesCoefficientFunctional_rescaled_root_monic {a γ : ℝ} {M : ℕ → ℝ}
    (ha : a≠0) (hM : IsMPMomentRecurrence (γ/a) M) (p : ℝ[X]) (k : ℕ) :
    γ^k*mpSeriesCoefficientFunctional p
      (PowerSeries.rescale a (mpRecurrenceSeries M)*
        (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries M))^k)=
      mpMomentFunctional (γ/a) ((p.comp (C a*X))*mpMonicOrthogonal (γ/a) k):=by
  have hw : γ=(γ/a)*a:=by field_simp [ha]
  calc
    _=(γ/a)^k*(a^k*mpSeriesCoefficientFunctional p
        (PowerSeries.rescale a (mpRecurrenceSeries M)*
          (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries M))^k)):=by
      rw [←mul_assoc,←mul_pow,←hw]
    _=_:=by
      rw [mpSeriesCoefficientFunctional_rescaled_root_mode p M ha k]
      exact mpSeriesCoefficientFunctional_core_monic hM _ k

 theorem mpSeriesCoefficientFunctional_rescaled_root_bessel {a γ : ℝ} {M : ℕ → ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hM : IsMPMomentRecurrence (γ/a) M)
    (p : ℝ[X]) (S : Finset ℕ) :
    (∑k∈S,(a*γ)^k*(mpSeriesCoefficientFunctional p
      (PowerSeries.rescale a (mpRecurrenceSeries M)*
        (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries M))^k))^2)≤
      mpMomentFunctional (γ/a) ((p.comp (C a*X))^2):=by
  have hterm (k : ℕ) :
      (a*γ)^k*(mpSeriesCoefficientFunctional p
        (PowerSeries.rescale a (mpRecurrenceSeries M)*
          (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries M))^k))^2=
      (γ/a)^k*(mpSeriesCoefficientFunctional (p.comp (C a*X))
        (mpRecurrenceSeries M*(mpCoreTreeSeries M)^k))^2:=by
    rw [←mpSeriesCoefficientFunctional_rescaled_root_mode p M ha.ne' k]
    have hw : a*γ=(γ/a)*a^2:=by field_simp [ha.ne']
    rw [hw,mul_pow,mul_pow]
    ring
  simp_rw [hterm]
  exact mpSeriesCoefficientFunctional_core_bessel (div_pos hγ ha) hM _ S

 theorem mpSeriesCoefficientFunctional_rescaled_root_window_bessel {a γ B : ℝ}
    {M : ℕ → ℝ} (ha : 0 < a) (ha1 : a≤1) (hdef : 1-a≤1/2000)
    (hγ : 1/4≤γ) (hν1 : γ/a≤1) (hM : IsMPMomentRecurrence (γ/a) M)
    (hB0 : 0≤ B) (p : ℝ[X]) (S : Finset ℕ)
    (hB : ∀x : ℝ,|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|p.eval x|≤ B) :
    (∑k∈S,(a*γ)^k*(mpSeriesCoefficientFunctional p
      (PowerSeries.rescale a (mpRecurrenceSeries M)*
        (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries M))^k))^2)≤ B^2:=
  (mpSeriesCoefficientFunctional_rescaled_root_bessel ha (by linarith) hM p S).trans
    (mpMomentFunctional_rescaled_square_le ha ha1 hdef hγ hν1 hB0 p hB)

end EllipsoidFitting.Graph.MPInverse

namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteNoncrossing

 theorem gramLocalTreeWeightSeries_root_monic {d m : ℕ}
    (hd : 1 < d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (p : ℝ[X]) (k : ℕ) :
    γ^k*mpSeriesCoefficientFunctional p
      (gramLocalTreeWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^k)=
      mpMomentFunctional (gramFiniteFeatureAspect d m)
        ((p.comp (C (gramFiniteFeatureScale d)*X))*
          mpMonicOrthogonal (gramFiniteFeatureAspect d m) k):=by
  have hdR : (1 : ℝ) < d:=by exact_mod_cast hd
  have ha : 0 < gramFiniteFeatureScale d:=by
    rw [gramFiniteFeatureScale_eq_pair_scale hd]
    positivity
  have hν : gramFiniteFeatureAspect d m=γ/gramFiniteFeatureScale d:=by
    dsimp only [gramFiniteFeatureAspect]
    rw [hcal]
  rw [gramLocalTreeWeightSeries_eq_rescale hd hm,
    gramIndependentGapWeightSeries_eq_finite_MP_tail hd hm,hν]
  exact mpSeriesCoefficientFunctional_rescaled_root_monic ha.ne'
    (ncMPMoment_isMPRecurrence _) p k

 theorem gramLocalTreeWeightSeries_root_window_bessel {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ B : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hB0 : 0≤ B) (p : ℝ[X]) (S : Finset ℕ)
    (hB : ∀x : ℝ,|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|p.eval x|≤ B) :
    (∑k∈S,(gramFiniteFeatureScale d*γ)^k*(mpSeriesCoefficientFunctional p
      (gramLocalTreeWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^k))^2)≤
        B^2:=by
  have hd1 : 1 < d:=by omega
  have he:=gramFiniteFeatureScale_eq_one_sub_inv hd1
  rcases finite_mp_scale_parameters hd hγ hγ1 with ⟨ha,ha1,hdef,hν0,hν1⟩
  rw [←he] at ha ha1 hdef hν0 hν1
  have hν : gramFiniteFeatureAspect d m=γ/gramFiniteFeatureScale d:=by
    dsimp only [gramFiniteFeatureAspect]
    rw [hcal]
  simp_rw [gramLocalTreeWeightSeries_eq_rescale hd1 hm,
    gramIndependentGapWeightSeries_eq_finite_MP_tail hd1 hm,hν]
  exact mpSeriesCoefficientFunctional_rescaled_root_window_bessel ha ha1 hdef hγ
    (hν1.trans (by norm_num)) (ncMPMoment_isMPRecurrence _) hB0 p S hB

 theorem gramLocalTreeWeightSeries_root_inverse_bessel {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (N : ℕ) (S : Finset ℕ) :
    (∑k∈S,(gramFiniteFeatureScale d*γ)^k*(mpSeriesCoefficientFunctional
      (mpInversePolynomial γ N)
      (gramLocalTreeWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^k))^2)≤
        54500^2:=by
  apply gramLocalTreeWeightSeries_root_window_bessel hd hm hcal hγ hγ1 (by norm_num)
  intro x hx
  exact mpInversePolynomial_uniform_eval_bound hγ hγ1 hx N

 theorem gramLocalTreeWeightSeries_root_inverse_mode_sq_le {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (N k : ℕ) :
    (gramFiniteFeatureScale d*γ)^k*(mpSeriesCoefficientFunctional
      (mpInversePolynomial γ N)
      (gramLocalTreeWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^k))^2≤
        54500^2:=by
  simpa only [Finset.sum_singleton] using
    gramLocalTreeWeightSeries_root_inverse_bessel hd hm hcal hγ hγ1 N {k}

end EllipsoidFitting.Graph.CompressedLiftGram

end
