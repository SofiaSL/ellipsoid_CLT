import graph.mp.divided_difference_square
import graph.horizontal.mp_signed_graph_telescope
import graph.finite.mp.logarithmic_ratio
import graph.mp.tail
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Rescaled tail coefficient bessel

This module collects the following parts, each in its own section:

- `finite_rescaled_square_bound`: Cap-independent square moments for the actual finite-feature MP law. The source polynomial keeps its original aspect parameter; its argument is rescaled, and the MP aspect becomes γ/a exactly.
- `tail_rescaled_square_bound`: The finite-feature independent-gap square moment keeps the exact MP tail weight X. Both the original polynomial and its original aspect remain unchanged before the literal argument rescaling.
- `rescaled_tail_coefficient_bessel`: The rescaled independent-gap response has the exact clean-pair weight aγ. The ordinary polynomial coefficient functional retains all its signs and the polynomial keeps its original aspect.
-/

/-! ## `finite_rescaled_square_bound` -/

section

/-! Cap-independent square moments for the actual finite-feature MP
law. The source polynomial keeps its original aspect parameter; its
argument is rescaled, and the MP aspect becomes γ/a exactly. -/
open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

 theorem scaled_mp_scalar_window {a γ x : ℝ} (ha : 0< a) (ha1 : a≤1)
    (hdef : 1-a≤1/2000) (hγ : 1/4≤γ)
    (hx : |x-(1+γ/a)|≤2*Real.sqrt (γ/a)) :
    |a*x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ):=by
  have hγ0 : 0≤γ:=by linarith
  have hν : 0≤γ/a:=div_nonneg hγ0 ha.le
  have he : (a*Real.sqrt (γ/a))^2=a*γ:=by
    rw [mul_pow,Real.sq_sqrt hν]
    field_simp [ne_of_gt ha]
  have hs : a*Real.sqrt (γ/a)≤ Real.sqrt γ:=by
    apply (sq_le_sq₀ (mul_nonneg ha.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [he,Real.sq_sqrt hγ0]
    exact mul_le_of_le_one_left hγ0 ha1
  have hhalf : (1/2 : ℝ)≤ Real.sqrt γ:=by
    nlinarith [Real.sq_sqrt hγ0,Real.sqrt_nonneg γ]
  have hid : a*x-(1+γ)=a*(x-(1+γ/a))+(a-1):=by
    field_simp [ne_of_gt ha]
    ring
  calc
    _≤ a*|x-(1+γ/a)|+(1-a):=by
      rw [hid]
      simpa only [abs_mul,abs_of_pos ha,abs_of_nonpos (show a-1≤0 by linarith),neg_sub]
        using abs_add_le (a*(x-(1+γ/a))) (a-1)
    _≤ a*(2*Real.sqrt (γ/a))+(1-a):=add_le_add (mul_le_mul_of_nonneg_left hx ha.le) (le_rfl)
    _≤2*Real.sqrt γ*(1001/1000 : ℝ):=by nlinarith only [hs,hhalf,hdef]

 theorem mpMomentFunctional_le_of_finite_jacobi_bound {γ B : ℝ}
    (hγ : 0≤γ) (p : ℝ[X])
    (hB : ∀N : ℕ,QFBound (aeval (mpFiniteJacobi N γ) p) B) :
    mpMomentFunctional γ p≤ B:=by
  let c:=(mpMonicBasis γ).repr p
  let N:=c.support.sup id
  have hN : ∀n∈((mpMonicBasis γ).repr p).support,n≤ N:=by
    intro n hn
    exact Finset.le_sup (f:=id) hn
  have hh:=(hB N).2 (mpFiniteUnit N 0)
  rw [mpFiniteJacobi_root_moment N hγ p hN,
    mpFiniteUnit_dotProduct N 0 0 (by omega),ite_eq_left rfl,mul_one] at hh
  exact (le_abs_self _).trans hh

 theorem mpMomentFunctional_rescaled_square_le {a γ B : ℝ}
    (ha : 0< a) (ha1 : a≤1) (hdef : 1-a≤1/2000)
    (hγ : 1/4≤γ) (hν1 : γ/a≤1) (_hB0 : 0≤ B)
    (p : ℝ[X])
    (hB : ∀x : ℝ,|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|p.eval x|≤ B) :
    mpMomentFunctional (γ/a) ((p.comp (C a*X))^2)≤ B^2:=by
  have hν : 0≤γ/a:=div_nonneg (by linarith) ha.le
  apply mpMomentFunctional_square_le_of_finite_jacobi_bound hν
  intro N
  have hself : IsSelfAdjoint (mpFiniteJacobi N (γ/a)):=
    (Matrix.isHermitian_iff_isSymm.mpr (mpFiniteJacobi_isSymm N (γ/a))).isSelfAdjoint
  rw [←cfc_polynomial _ _ hself]
  apply QFBound_cfc (mpFiniteJacobi_isSymm N (γ/a))
  intro x hx
  have hband:=spectrum_abs_sub_le_of_shifted_qfBound (mpFiniteJacobi_window N hν hν1) hx
  have hp:=hB (a*x) (scaled_mp_scalar_window ha ha1 hdef hγ hband)
  have hp2 : |p.eval (a*x)|^2≤ B^2:=pow_le_pow_left₀ (abs_nonneg _) hp 2
  simpa only [eval_pow,eval_comp,eval_mul,eval_C,eval_X,abs_pow] using hp2

 theorem rawMPPrimitivePolynomial_finite_feature_square_le {a γ : ℝ}
    (ha : 0< a) (ha1 : a≤1) (hdef : 1-a≤1/2000)
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4) (hν1 : γ/a≤1) (L : ℕ) :
    mpMomentFunctional (γ/a)
      (((HorizontalMPEvolution.rawMPPrimitivePolynomial γ L).comp (C a*X))^2)≤17440^2:=by
  apply mpMomentFunctional_rescaled_square_le ha ha1 hdef hγ hν1 (by norm_num)
  intro x hx
  exact HorizontalMPEvolution.rawMPPrimitivePolynomial_uniform_eval_bound hγ hγ1 (Or.inr hx) L

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `tail_rescaled_square_bound` -/

section

/-! The finite-feature independent-gap square moment keeps the exact
MP tail weight X. Both the original polynomial and its original aspect
remain unchanged before the literal argument rescaling. -/
open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

 theorem mpTailMomentFunctional_rescaled_square_le {a γ B : ℝ}
    (ha : 0< a) (ha1 : a≤1) (hdef : 1-a≤1/2000)
    (hγ : 1/4≤γ) (hν1 : γ/a≤1) (p : ℝ[X])
    (hB : ∀x : ℝ,|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|p.eval x|≤ B) :
    mpTailMomentFunctional (γ/a) ((p.comp (C a*X))^2)≤4*B^2:=by
  have hν : 0≤γ/a:=div_nonneg (by linarith) ha.le
  change mpMomentFunctional (γ/a) (X*(p.comp (C a*X))^2)≤4*B^2
  apply mpMomentFunctional_le_of_finite_jacobi_bound hν
  intro N
  have hself : IsSelfAdjoint (mpFiniteJacobi N (γ/a)):=
    (Matrix.isHermitian_iff_isSymm.mpr (mpFiniteJacobi_isSymm N (γ/a))).isSelfAdjoint
  rw [←cfc_polynomial _ _ hself]
  apply QFBound_cfc (mpFiniteJacobi_isSymm N (γ/a))
  intro x hx
  have hband:=spectrum_abs_sub_le_of_shifted_qfBound (mpFiniteJacobi_window N hν hν1) hx
  have hr1 : Real.sqrt (γ/a)≤1:=by nlinarith [Real.sq_sqrt hν,Real.sqrt_nonneg (γ/a)]
  have hx4 : |x|≤4:=abs_le.mpr ⟨by linarith [(abs_le.mp hband).1],by linarith [(abs_le.mp hband).2]⟩
  have hp:=hB (a*x) (scaled_mp_scalar_window ha ha1 hdef hγ hband)
  have hp2 : |p.eval (a*x)|^2≤ B^2:=pow_le_pow_left₀ (abs_nonneg _) hp 2
  have hh:=mul_le_mul hx4 hp2 (sq_nonneg _) (by norm_num : (0 : ℝ)≤4)
  simpa only [eval_mul,eval_X,eval_pow,eval_comp,eval_C,abs_mul,abs_pow] using hh

 theorem rawMPPrimitivePolynomial_finite_feature_tail_square_le {a γ : ℝ}
    (ha : 0< a) (ha1 : a≤1) (hdef : 1-a≤1/2000)
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4) (hν1 : γ/a≤1) (L : ℕ) :
    mpTailMomentFunctional (γ/a)
      (((HorizontalMPEvolution.rawMPPrimitivePolynomial γ L).comp (C a*X))^2)≤4*17440^2:=by
  apply mpTailMomentFunctional_rescaled_square_le ha ha1 hdef hγ hν1
  intro x hx
  exact HorizontalMPEvolution.rawMPPrimitivePolynomial_uniform_eval_bound hγ hγ1 (Or.inr hx) L

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `rescaled_tail_coefficient_bessel` -/

section

/-! The rescaled independent-gap response has the exact clean-pair
weight aγ. The ordinary polynomial coefficient functional retains all
its signs and the polynomial keeps its original aspect. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

 theorem mpSeriesCoefficientFunctional_rescale (p : ℝ[X]) (S : PowerSeries ℝ)
    {a : ℝ} (ha : a≠0) :
    mpSeriesCoefficientFunctional p (PowerSeries.rescale a S)=
      mpSeriesCoefficientFunctional (p.comp (C a*X)) S:=by
  simp only [mpSeriesCoefficientFunctional,natDegree_comp,natDegree_C_mul_X a ha,
    Nat.mul_one,comp_C_mul_X_coeff,PowerSeries.coeff_rescale]
  apply Finset.sum_congr rfl
  intro k _
  ring

 theorem mpSeriesCoefficientFunctional_rescaled_tail_mode (p : ℝ[X]) (M : ℕ → ℝ)
    {a : ℝ} (ha : a≠0) (j : ℕ) :
    a^j*mpSeriesCoefficientFunctional p
      (PowerSeries.rescale a (mpRecurrenceTailSeries M)*
        (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries M))^j)=
      mpSeriesCoefficientFunctional (p.comp (C a*X))
        (mpRecurrenceTailSeries M*(mpCoreTreeSeries M)^j):=by
  have he : PowerSeries.rescale a (mpRecurrenceTailSeries M*(mpCoreTreeSeries M)^j)=
      PowerSeries.C (a^j)*(PowerSeries.rescale a (mpRecurrenceTailSeries M)*
        (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries M))^j):=by
    simp only [map_mul,map_pow,mpCoreTreeSeries,PowerSeries.rescale_X,mul_pow]
    rw [←map_pow]
    ring
  rw [←mpSeriesCoefficientFunctional_C_mul,←he,mpSeriesCoefficientFunctional_rescale p _ ha]

 theorem mpSeriesCoefficientFunctional_rescaled_tail_bessel {a γ : ℝ} {M : ℕ → ℝ}
    (ha : 0< a) (hγ : 0<γ) (hM : IsMPMomentRecurrence (γ/a) M)
    (p : ℝ[X]) (S : Finset ℕ) :
    (∑j∈S,(a*γ)^j*(mpSeriesCoefficientFunctional p
      (PowerSeries.rescale a (mpRecurrenceTailSeries M)*
        (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries M))^j))^2)≤
      mpTailMomentFunctional (γ/a) ((p.comp (C a*X))^2):=by
  have hterm (j : ℕ) :
      (a*γ)^j*(mpSeriesCoefficientFunctional p
        (PowerSeries.rescale a (mpRecurrenceTailSeries M)*
          (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries M))^j))^2=
      (γ/a)^j*(mpSeriesCoefficientFunctional (p.comp (C a*X))
        (mpRecurrenceTailSeries M*(mpCoreTreeSeries M)^j))^2:=by
    rw [←mpSeriesCoefficientFunctional_rescaled_tail_mode p M ha.ne' j]
    have hw : a*γ=(γ/a)*a^2:=by field_simp [ha.ne']
    rw [hw,mul_pow,mul_pow]
    ring
  simp_rw [hterm]
  exact mpSeriesCoefficientFunctional_tail_bessel (div_pos hγ ha) hM _ S

 theorem mpSeriesCoefficientFunctional_rescaled_tail_window_bessel {a γ B : ℝ}
    {M : ℕ → ℝ} (ha : 0< a) (ha1 : a≤1) (hdef : 1-a≤1/2000)
    (hγ : 1/4≤γ) (hν1 : γ/a≤1) (hM : IsMPMomentRecurrence (γ/a) M)
    (p : ℝ[X]) (S : Finset ℕ)
    (hB : ∀x : ℝ,|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|p.eval x|≤ B) :
    (∑j∈S,(a*γ)^j*(mpSeriesCoefficientFunctional p
      (PowerSeries.rescale a (mpRecurrenceTailSeries M)*
        (PowerSeries.X*PowerSeries.rescale a (mpRecurrenceTailSeries M))^j))^2)≤4*B^2:=
  (mpSeriesCoefficientFunctional_rescaled_tail_bessel ha (by linarith) hM p S).trans
    (mpTailMomentFunctional_rescaled_square_le ha ha1 hdef hγ hν1 p hB)

end EllipsoidFitting.Graph.MPInverse

end
