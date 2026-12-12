import graph.mp.graph_gamma_window_envelope
import graph.mp.rescaled_tail_coefficient_bessel
import graph.mp.inverse
import graph.offdiag.schur.tensor_bessel_norm
import graph.offdiag.gram.finite.leading

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse
open Quantitative

/-- The original finite Jacobi root gives an absolute, rather than only
one-sided, functional comparison. This is an exact proved representation. -/
private theorem leadingCenter_functional_abs_le_of_jacobi {ν B : ℝ}
    (hν : 0  ≤  ν) (p : ℝ[X])
    (hB : ∀ J : ℕ,QFBound (aeval (mpFiniteJacobi J ν) p) B) :
    |mpMomentFunctional ν p|  ≤  B := by
  let c := (mpMonicBasis ν).repr p
  let J := c.support.sup id
  have hJ : ∀ n ∈ ((mpMonicBasis ν).repr p).support,n  ≤  J := by
    intro n hn
    exact Finset.le_sup (f:=id) hn
  have hh := (hB J).2 (mpFiniteUnit J 0)
  rw [mpFiniteJacobi_root_moment J hν p hJ,
    mpFiniteUnit_dotProduct J 0 0 (by omega),ite_eq_left rfl,mul_one] at hh
  exact hh

private theorem leadingCenter_scale_aspect_bounds {a γ : ℝ}
    (ha : 0 < a) (_ha1 : a  ≤  1) (hdef : 1-a  ≤  1/2000)
    (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) :
    0 < γ/a ∧ γ/a  ≤  49/64 ∧ Real.sqrt (γ/a)  ≤  7/8 ∧ a⁻¹  ≤  2 := by
  have hν0 : 0 < γ/a := div_pos (by linarith) ha
  have hν1 : γ/a  ≤  49/64 := by
    apply (div_le_iff₀ ha).mpr
    nlinarith only [hdef,hγ1]
  have hs : Real.sqrt (γ/a)  ≤  7/8 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · nlinarith only [hν1]
  have hi : (1 : ℝ)/a  ≤  2 := (div_le_iff₀ ha).mpr (by linarith only [hdef])
  exact ⟨hν0,hν1,hs,by simpa only [one_div] using hi⟩

private theorem leadingCenter_support_lower {ν x : ℝ} (hν : 0  ≤  ν)
    (hs : Real.sqrt ν  ≤  7/8)
    (hx : |x-(1+ν)|  ≤  2*Real.sqrt ν) : (1/64 : ℝ)  ≤  x := by
  have hgap : (1/8 : ℝ)^2  ≤  (1-Real.sqrt ν)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hl := (abs_le.mp hx).1
  have hsq := Real.sq_sqrt hν
  nlinarith only [hgap,hl,hsq]

/-- The actual p_(nu,L) error on its OWN exact MP support, where nu may
exceed3/4. The generic R=1 residual theorem is used directly. -/
private theorem leadingCenter_inverse_exact_support_error {ν x : ℝ}
    (hν : 0 < ν) (hν1 : ν  ≤  49/64)
    (hx : |x-(1+ν)|  ≤  2*Real.sqrt ν) (L : ℕ) :
    |(mpInversePolynomial ν L).eval x-x⁻¹|  ≤ 
      128*((L+2 : ℕ) : ℝ)*(7/8 : ℝ)^L := by
  have hs : Real.sqrt ν  ≤  7/8 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · nlinarith only [hν1]
  have hxl := leadingCenter_support_lower hν.le hs hx
  have hx0 : 0 < x := by linarith only [hxl]
  have hc : chebRatio (1 : ℝ)=1 := by norm_num [chebRatio]
  have he := mpInversePolynomial_eval_error_bound (R:=1) hν (le_refl 1)
    (by simpa only [mul_one] using hx) hx0.ne' L
  simp only [hc,mul_one] at he
  have hcoeff : ((L+2 : ℕ) : ℝ)*Real.sqrt ν+ν*((L+1 : ℕ) : ℝ)  ≤ 
      2*((L+2 : ℕ) : ℝ) := by
    have hA := mul_le_mul_of_nonneg_left (show Real.sqrt ν  ≤  1 by linarith only [hs])
      (Nat.cast_nonneg (L+2) : (0 : ℝ)  ≤  (L+2 : ℕ))
    have hB := mul_le_mul_of_nonneg_left (show ν  ≤  1 by linarith only [hν1])
      (Nat.cast_nonneg (L+1) : (0 : ℝ)  ≤  (L+1 : ℕ))
    push_cast at hA hB ⊢
    nlinarith only [hA,hB]
  have hnum :
      (((L+2 : ℕ) : ℝ)*Real.sqrt ν+ν*((L+1 : ℕ) : ℝ))*(Real.sqrt ν)^L  ≤ 
        (2*((L+2 : ℕ) : ℝ))*(7/8 : ℝ)^L :=
    mul_le_mul hcoeff (pow_le_pow_left₀ (Real.sqrt_nonneg ν) hs L)
      (pow_nonneg (Real.sqrt_nonneg ν) L) (by positivity)
  have hi : |x|⁻¹  ≤  (64 : ℝ) := by
    rw [abs_of_pos hx0]
    have hh : (1 : ℝ)/x  ≤  64 := (div_le_iff₀ hx0).mpr (by linarith only [hxl])
    simpa only [one_div] using hh
  calc
    _  ≤  _ := he
    _  ≤  ((2*((L+2 : ℕ) : ℝ))*(7/8 : ℝ)^L)/|x| :=
      div_le_div_of_nonneg_right hnum (abs_nonneg x)
    _ = ((2*((L+2 : ℕ) : ℝ))*(7/8 : ℝ)^L)*|x|⁻¹ := by rw [div_eq_mul_inv]
    _  ≤  ((2*((L+2 : ℕ) : ℝ))*(7/8 : ℝ)^L)*64 :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

/-- The genuine finite-feature rescaled inverse is compared to1/(a*x).
This is not a claim about its behavior on an enlarged gamma-support. -/
private theorem leadingCenter_rescaled_point_error {a γ x : ℝ}
    (ha : 0 < a) (ha1 : a  ≤  1) (hdef : 1-a  ≤  1/2000)
    (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hx : |x-(1+γ/a)|  ≤  2*Real.sqrt (γ/a)) (L : ℕ) :
    |a⁻¹*(mpInversePolynomial (γ/a) L).eval x-(a*x)⁻¹|  ≤ 
      256*((L+2 : ℕ) : ℝ)*(7/8 : ℝ)^L := by
  obtain ⟨hν0,hν1,_,hi⟩ := leadingCenter_scale_aspect_bounds ha ha1 hdef hγ hγ1
  have he := leadingCenter_inverse_exact_support_error hν0 hν1 hx L
  have hid : a⁻¹*(mpInversePolynomial (γ/a) L).eval x-(a*x)⁻¹=
      a⁻¹*((mpInversePolynomial (γ/a) L).eval x-x⁻¹) := by rw [mul_inv];ring
  rw [hid,abs_mul,abs_of_pos (inv_pos.mpr ha)]
  calc
    _  ≤  2*(128*((L+2 : ℕ) : ℝ)*(7/8 : ℝ)^L) :=
      mul_le_mul hi he (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- Pointwise comparison of the LITERAL unscaled p_(gamma,L) with the
true rescaled p_(gamma/a,L), on the actual finite Jacobi support only. -/
theorem mpInversePolynomial_comp_scale_sub_rescaled_eval_abs_le {a γ x : ℝ}
    (ha : 0 < a) (ha1 : a  ≤  1) (hdef : 1-a  ≤  1/2000)
    (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hx : |x-(1+γ/a)|  ≤  2*Real.sqrt (γ/a)) (L : ℕ) :
    |(mpInversePolynomial γ L).eval (a*x)-a⁻¹*(mpInversePolynomial (γ/a) L).eval x|  ≤ 
      1024*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L := by
  have hscale := scaled_mp_scalar_window ha ha1 hdef hγ hx
  have hleft := mpInversePolynomial_uniform_eval_error hγ hγ1 hscale L
  have hright := leadingCenter_rescaled_point_error ha ha1 hdef hγ hγ1 hx L
  have hpow : (7/8 : ℝ)^L  ≤  (15/16 : ℝ)^L :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) L
  have hright' : 256*((L+2 : ℕ) : ℝ)*(7/8 : ℝ)^L  ≤ 
      256*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  calc
    _ = |((mpInversePolynomial γ L).eval (a*x)-(a*x)⁻¹)-
        (a⁻¹*(mpInversePolynomial (γ/a) L).eval x-(a*x)⁻¹)| := by congr 1;ring
    _  ≤  |(mpInversePolynomial γ L).eval (a*x)-(a*x)⁻¹|+
        |a⁻¹*(mpInversePolynomial (γ/a) L).eval x-(a*x)⁻¹| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le
        ((mpInversePolynomial γ L).eval (a*x)-(a*x)⁻¹)
        (-(a⁻¹*(mpInversePolynomial (γ/a) L).eval x-(a*x)⁻¹))
    _  ≤  200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L+
        256*((L+2 : ℕ) : ℝ)*(7/8 : ℝ)^L := add_le_add hleft hright
    _  ≤  200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L+
        256*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L := add_le_add le_rfl hright'
    _ = 456*(((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L) := by ring
    _  ≤  1024*(((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L) :=
      mul_le_mul_of_nonneg_right (by norm_num : (456 : ℝ)  ≤  1024) (by positivity)
    _ = _ := by ring

/-- Complete signed functional comparison. The actual finite Jacobi
spectrum supplies the support; there is no limiting-measure oracle. -/
theorem mpMomentFunctional_inverse_comp_scale_comparison {a γ : ℝ}
    (ha : 0 < a) (ha1 : a  ≤  1) (hdef : 1-a  ≤  1/2000)
    (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (L : ℕ) :
    |mpMomentFunctional (γ/a) ((mpInversePolynomial γ L).comp (C a*X))-
      a⁻¹*mpMomentFunctional (γ/a) (mpInversePolynomial (γ/a) L)|  ≤ 
      1024*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L := by
  obtain ⟨hν0,hν1,_,_⟩ := leadingCenter_scale_aspect_bounds ha ha1 hdef hγ hγ1
  rw [←mpMomentFunctional_C_mul,←map_sub]
  apply leadingCenter_functional_abs_le_of_jacobi hν0.le
  intro J
  have hself : IsSelfAdjoint (mpFiniteJacobi J (γ/a)) :=
    (Matrix.isHermitian_iff_isSymm.mpr (mpFiniteJacobi_isSymm J (γ/a))).isSelfAdjoint
  rw [←cfc_polynomial _ _ hself]
  apply QFBound_cfc (mpFiniteJacobi_isSymm J (γ/a))
  intro x hx
  have hband := spectrum_abs_sub_le_of_shifted_qfBound
    (mpFiniteJacobi_window J hν0.le (hν1.trans (by norm_num))) hx
  simpa only [eval_sub,eval_comp,eval_mul,eval_C,eval_X] using
    mpInversePolynomial_comp_scale_sub_rescaled_eval_abs_le ha ha1 hdef hγ hγ1 hband L

end EllipsoidFitting.Graph.MPInverse

namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteNoncrossing

/-- Both functionals use the SAME actual local-tree series and exact
finite coordinate scale. The polynomials, not their coefficients' norms,
are compared before taking the functional's absolute value. -/
theorem gramLocalTreeWeightSeries_unscaled_rescaled_inverse_comparison {d m : ℕ}
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (L : ℕ) :
    |mpSeriesCoefficientFunctional (mpInversePolynomial γ L) (gramLocalTreeWeightSeries d m)-
      mpSeriesCoefficientFunctional (mpRescaledInversePolynomial (gramFiniteFeatureScale d) γ L)
        (gramLocalTreeWeightSeries d m)|  ≤ 
      1024*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L := by
  have he := gramFiniteFeatureScale_eq_one_sub_inv (by omega : 1 < d)
  obtain ⟨ha,ha1,hdef,hν0,hν1⟩ := finite_mp_scale_parameters hd hγ hγ1
  rw [←he] at ha ha1 hdef hν0 hν1
  have hν : gramFiniteFeatureAspect d m=γ/gramFiniteFeatureScale d := by
    dsimp only [gramFiniteFeatureAspect]
    rw [hcal]
  have hfunctional (p : ℝ[X]) :
      mpSeriesCoefficientFunctional p (gramLocalTreeWeightSeries d m)=
        mpMomentFunctional (γ/gramFiniteFeatureScale d)
          (p.comp (C (gramFiniteFeatureScale d)*X)) := by
    rw [gramLocalTreeWeightSeries_eq_rescale (by omega) hm,hν]
    exact mpSeriesCoefficientFunctional_rescaled_ordinary ha.ne'
      (ncMPMoment_isMPRecurrence _) p
  rw [hfunctional (mpInversePolynomial γ L),
    hfunctional (mpRescaledInversePolynomial (gramFiniteFeatureScale d) γ L),
    mpRescaledInversePolynomial_comp_scale ha.ne',mpMomentFunctional_C_mul]
  exact mpMomentFunctional_inverse_comp_scale_comparison ha ha1 hdef hγ hγ1 L

/-- Genuine UNSCALED leading inverse-center bias. The original inverse
polynomial is unchanged, and no positive-defect mean is estimated. -/
theorem gramLocalTreeWeightSeries_unscaled_inverse_center_bound {d m : ℕ}
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (L : ℕ) :
    |γ*mpSeriesCoefficientFunctional (mpInversePolynomial γ L)
        (gramLocalTreeWeightSeries d m)-γ/(1-γ)|  ≤ 
      1024*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L+
        6*(6/7 : ℝ)^(L+1)+32*(d : ℝ)⁻¹ := by
  let A := mpSeriesCoefficientFunctional (mpInversePolynomial γ L) (gramLocalTreeWeightSeries d m)
  let B := mpSeriesCoefficientFunctional (mpRescaledInversePolynomial (gramFiniteFeatureScale d) γ L)
    (gramLocalTreeWeightSeries d m)
  have hcomp := gramLocalTreeWeightSeries_unscaled_rescaled_inverse_comparison
    hd hm hcal hγ hγ1 L
  have hcenter := gramLocalTreeWeightSeries_rescaled_inverse_center_bound
    (by omega : 8  ≤  d) hm hcal (by linarith) hγ1 L
  have hγ0 : 0  ≤  γ := by linarith only [hγ]
  have hscaled : |γ*(A-B)|  ≤  1024*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L := by
    rw [abs_mul,abs_of_nonneg hγ0]
    have h := mul_le_mul (show γ  ≤  1 by linarith only [hγ1]) hcomp
      (abs_nonneg (A-B)) (by norm_num : (0 : ℝ)  ≤  1)
    simpa only [one_mul] using h
  calc
    _ = |γ*(A-B)+(γ*B-γ/(1-γ))| := by dsimp only [A,B];congr 1;ring
    _  ≤  |γ*(A-B)|+|γ*B-γ/(1-γ)| := abs_add_le _ _
    _  ≤  (1024*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L)+
        (6*(6/7 : ℝ)^(L+1)+32*(d : ℝ)⁻¹) := add_le_add hscaled hcenter
    _ = _ := by ring

/-- The actual finite leading trace moment with its original2*d^-2
normalizer. This is only its leading component, not the full random mean. -/
theorem gramFiniteLeadingPolynomialMoment_unscaled_inverse_center_bound {d m : ℕ}
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (L : ℕ) :
    |2*(d : ℝ)⁻¹^2*gramFiniteLeadingPolynomialMoment d m (mpInversePolynomial γ L)-
        γ/(1-γ)|  ≤ 
      1024*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L+
        6*(6/7 : ℝ)^(L+1)+32*(d : ℝ)⁻¹ := by
  have ha := (gramFiniteFeatureScale_lower (by omega : 8  ≤  d)).1
  have ha0 : 0 < gramFiniteFeatureScale d := by linarith only [ha]
  have hν : gramFiniteFeatureAspect d m=γ/gramFiniteFeatureScale d := by
    dsimp only [gramFiniteFeatureAspect]
    rw [hcal]
  have hfunc :
      mpSeriesCoefficientFunctional (mpInversePolynomial γ L) (gramLocalTreeWeightSeries d m)=
        mpMomentFunctional (γ/gramFiniteFeatureScale d)
          ((mpInversePolynomial γ L).comp (C (gramFiniteFeatureScale d)*X)) := by
    rw [gramLocalTreeWeightSeries_eq_rescale (by omega) hm,hν]
    exact mpSeriesCoefficientFunctional_rescaled_ordinary ha0.ne'
      (ncMPMoment_isMPRecurrence _) (mpInversePolynomial γ L)
  have hmcal : 2*(d : ℝ)⁻¹^2*(m : ℝ)=γ := by
    rw [←hcal]
    simp only [div_eq_mul_inv,inv_pow]
    ring
  have hlead : 2*(d : ℝ)⁻¹^2*
      gramFiniteLeadingPolynomialMoment d m (mpInversePolynomial γ L)=
        γ*mpSeriesCoefficientFunctional (mpInversePolynomial γ L) (gramLocalTreeWeightSeries d m) := by
    rw [gramFiniteLeadingPolynomialMoment_eq_functional (by omega),hν,hfunc]
    calc
      _ = (2*(d : ℝ)⁻¹^2*(m : ℝ))*
          mpMomentFunctional (γ/gramFiniteFeatureScale d)
            ((mpInversePolynomial γ L).comp (C (gramFiniteFeatureScale d)*X)) := by ring
      _ = _ := by rw [hmcal]
  rw [hlead]
  exact gramLocalTreeWeightSeries_unscaled_inverse_center_bound hd hm hcal hγ hγ1 L

end EllipsoidFitting.Graph.CompressedLiftGram
