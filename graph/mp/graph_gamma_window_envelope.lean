import graph.mp.divided_difference_mixed_nodes
import graph.mp.rescaled_tail_coefficient_bessel
import graph.offdiag.gram.ordered.gap_mp_series
import Mathlib.Algebra.Ring.GeomSum
import graph.horizontal.mp_single_source_collision_decomposition
import graph.mp.graph
import graph.mp.weighted_binomial_bound
import graph.very_long_seed_tail

/-!
# Graph gamma window envelope

This module collects the following parts, each in its own section:

- `finite_feature_inverse_center`: Exact scalar centering of a rescaled ORDINARY MP inverse polynomial. This is the local-tree MP moment functional, distinct from the shifted independent-gap tail. No leading-family identification for t
- `graph_gamma_window_envelope`: The actual MP graph-window envelope retains sqrt(gamma) in every power. A finite graph tail therefore has geometric response-index decay, uniformly in its upper cutoff and both original endpoint multi
-/

/-! ## `finite_feature_inverse_center` -/

section

/-! Exact scalar centering of a rescaled ORDINARY MP inverse polynomial.
This is the local-tree MP moment functional, distinct from the shifted
independent-gap tail. No leading-family identification for the actual
Schur kernel or moment concentration is assumed or asserted. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

theorem mpMomentFunctional_inversePolynomial (γ : ℝ) (L : ℕ) :
    mpMomentFunctional γ (mpInversePolynomial γ L)=∑k∈Finset.range (L+1),γ^k:=by
  rw [mpInversePolynomial,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hc : (-1 : ℝ[X])^k=C ((-1 : ℝ)^k):=by simp
  rw [hc,mpMomentFunctional_C_mul,mpMomentFunctional_propagator,←mul_pow]
  congr 1
  ring

noncomputable def mpRescaledInversePolynomial (a γ : ℝ) (L : ℕ) : ℝ[X]:=
  C a⁻¹*(mpInversePolynomial (γ/a) L).comp (C a⁻¹*X)

theorem mpRescaledInversePolynomial_comp_scale {a : ℝ} (ha : a≠0) (γ : ℝ) (L : ℕ) :
    (mpRescaledInversePolynomial a γ L).comp (C a*X)=
      C a⁻¹*mpInversePolynomial (γ/a) L:=by
  have hl : (C a⁻¹*X).comp (C a*X)=X:=by
    rw [mul_comp,C_comp,X_comp,←mul_assoc,←map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  rw [mpRescaledInversePolynomial,mul_comp,C_comp,comp_assoc,hl,comp_X]

theorem mpSeriesCoefficientFunctional_rescaled_ordinary {a γ : ℝ} {M : ℕ→ℝ}
    (ha : a≠0) (hM : IsMPMomentRecurrence (γ/a) M) (p : ℝ[X]) :
    mpSeriesCoefficientFunctional p (PowerSeries.rescale a (mpRecurrenceSeries M))=
      mpMomentFunctional (γ/a) (p.comp (C a*X)):=by
  rw [mpSeriesCoefficientFunctional_rescale p _ ha]
  simpa only [pow_zero,one_mul,mpMonicOrthogonal_zero,mul_one] using
    mpSeriesCoefficientFunctional_core_monic hM (p.comp (C a*X)) 0

theorem mpRescaledInversePolynomial_ordinary_center {a γ : ℝ} {M : ℕ→ℝ}
    (ha : a≠0) (hM : IsMPMomentRecurrence (γ/a) M) (L : ℕ) :
    mpSeriesCoefficientFunctional (mpRescaledInversePolynomial a γ L)
      (PowerSeries.rescale a (mpRecurrenceSeries M))=
        a⁻¹*(∑k∈Finset.range (L+1),(γ/a)^k):=by
  rw [mpSeriesCoefficientFunctional_rescaled_ordinary ha hM,
    mpRescaledInversePolynomial_comp_scale ha,mpMomentFunctional_C_mul,
    mpMomentFunctional_inversePolynomial]

theorem mpRescaledInversePolynomial_ordinary_center_error {a γ : ℝ} {M : ℕ→ℝ}
    (ha : 0< a) (hγa : γ< a) (hM : IsMPMomentRecurrence (γ/a) M) (L : ℕ) :
    mpSeriesCoefficientFunctional (mpRescaledInversePolynomial a γ L)
      (PowerSeries.rescale a (mpRecurrenceSeries M))-(a-γ)⁻¹=
        -(γ/a)^(L+1)/(a-γ):=by
  rw [mpRescaledInversePolynomial_ordinary_center ha.ne' hM]
  have hν : γ/a<1:=(div_lt_one ha).mpr hγa
  have h1 : 1-γ/a≠0:=(sub_pos.mpr hν).ne'
  have hS : (∑k∈Finset.range (L+1),(γ/a)^k)=(1-(γ/a)^(L+1))/(1-γ/a):=
    (eq_div_iff h1).mpr (geom_sum_mul_neg (γ/a) (L+1))
  have hs : 1-γ/a=(a-γ)/a:=by field_simp [ha.ne']
  rw [hS,hs]
  generalize (γ/a)^(L+1)=z
  field_simp [ha.ne',(sub_pos.mpr hγa).ne']
  ring

/-- A finite coordinate scale changes the ordinary inverse center by
only the actual scalar1-a. No polynomial coefficient norm is used. -/
theorem inverse_center_shift_le {a γ : ℝ} (ha : 7/8≤ a) (ha1 : a≤1)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) :
    0≤γ/(a-γ)-γ/(1-γ) ∧ γ/(a-γ)-γ/(1-γ)≤32*(1-a):=by
  have haγ : 0< a-γ:=by linarith
  have h1γ : 0<1-γ:=by linarith
  have hd : 0<(a-γ)*(1-γ):=mul_pos haγ h1γ
  have hd1 : (1/32 : ℝ)≤(a-γ)*(1-γ):=by
    have h:=mul_le_mul (show (1/8 : ℝ)≤ a-γ by linarith)
      (show (1/4 : ℝ)≤1-γ by linarith) (by norm_num : (0 : ℝ)≤1/4) haγ.le
    norm_num at h ⊢
    exact h
  have he : γ/(a-γ)-γ/(1-γ)=γ*(1-a)/((a-γ)*(1-γ)):=by
    field_simp [haγ.ne',h1γ.ne']
    ring
  rw [he]
  refine ⟨div_nonneg (mul_nonneg hγ (by linarith)) hd.le,?_⟩
  apply (div_le_iff₀ hd).mpr
  have hmul:=mul_le_mul_of_nonneg_left hd1 (show 0≤1-a by linarith)
  have hnum : γ*(1-a)≤1-a:=by
    have h:=mul_le_mul_of_nonneg_right (show γ≤1 by linarith) (show 0≤1-a by linarith)
    simpa only [one_mul] using h
  nlinarith only [hmul,hnum]

theorem gramFiniteFeatureScale_lower {d : ℕ} (hd : 8≤ d) :
    (7/8 : ℝ)≤ CompressedLiftGram.gramFiniteFeatureScale d ∧
      CompressedLiftGram.gramFiniteFeatureScale d≤1:=by
  have hdR : (8 : ℝ)≤ d:=by exact_mod_cast hd
  have hi : (d : ℝ)⁻¹≤1/8:=by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<8) hdR
  have hp : 0≤(d : ℝ)⁻¹:=inv_nonneg.mpr (Nat.cast_nonneg d)
  unfold CompressedLiftGram.gramFiniteFeatureScale
  constructor <;> linarith

theorem finiteFeature_inverse_center_shift {d : ℕ} {γ : ℝ}
    (hd : 8≤ d) (hγ : 0≤γ) (hγ1 : γ≤3/4) :
    |γ/(CompressedLiftGram.gramFiniteFeatureScale d-γ)-γ/(1-γ)|≤32*(d : ℝ)⁻¹:=by
  have ha:=gramFiniteFeatureScale_lower hd
  have h:=inverse_center_shift_le ha.1 ha.2 hγ hγ1
  rw [abs_of_nonneg h.1]
  have he : 1-CompressedLiftGram.gramFiniteFeatureScale d=(d : ℝ)⁻¹:=by
    unfold CompressedLiftGram.gramFiniteFeatureScale
    ring
  simpa only [he] using h.2

theorem finiteFeature_rescaled_inverse_center_bound {d : ℕ} {γ : ℝ} {M : ℕ→ℝ}
    (hd : 8≤ d) (hγ : 0≤γ) (hγ1 : γ≤3/4)
    (hM : IsMPMomentRecurrence (γ/CompressedLiftGram.gramFiniteFeatureScale d) M) (L : ℕ) :
    |γ*mpSeriesCoefficientFunctional
      (mpRescaledInversePolynomial (CompressedLiftGram.gramFiniteFeatureScale d) γ L)
      (PowerSeries.rescale (CompressedLiftGram.gramFiniteFeatureScale d) (mpRecurrenceSeries M))-
      γ/(1-γ)|≤6*(6/7 : ℝ)^(L+1)+32*(d : ℝ)⁻¹:=by
  let a:=CompressedLiftGram.gramFiniteFeatureScale d
  have ha:=gramFiniteFeatureScale_lower hd
  have ha0 : 0< a:=by change 0< CompressedLiftGram.gramFiniteFeatureScale d;linarith [ha.1]
  have hγa : γ< a:=by change γ< CompressedLiftGram.gramFiniteFeatureScale d;linarith [ha.1]
  have haγ : 0< a-γ:=sub_pos.mpr hγa
  have hν0 : 0≤γ/a:=div_nonneg hγ ha0.le
  have hν : γ/a≤6/7:=by
    apply (div_le_iff₀ ha0).mpr
    change γ≤(6/7 : ℝ)*CompressedLiftGram.gramFiniteFeatureScale d
    linarith [ha.1]
  have hfac : γ/(a-γ)≤6:=by
    apply (div_le_iff₀ haγ).mpr
    change γ≤6*(CompressedLiftGram.gramFiniteFeatureScale d-γ)
    linarith [ha.1]
  have herr : |γ*(mpSeriesCoefficientFunctional (mpRescaledInversePolynomial a γ L)
      (PowerSeries.rescale a (mpRecurrenceSeries M))-(a-γ)⁻¹)|≤6*(6/7 : ℝ)^(L+1):=by
    rw [mpRescaledInversePolynomial_ordinary_center_error ha0 hγa hM,
      abs_mul,abs_div,abs_neg,abs_pow,abs_of_nonneg hγ,abs_of_nonneg hν0,abs_of_pos haγ]
    have hp : (γ/a)^(L+1)≤(6/7 : ℝ)^(L+1):=pow_le_pow_left₀ hν0 hν _
    calc
      γ*((γ/a)^(L+1)/(a-γ))=(γ/(a-γ))*(γ/a)^(L+1):=by ring
      _≤6*(6/7 : ℝ)^(L+1):=
        mul_le_mul hfac hp (pow_nonneg hν0 _) (by norm_num)
  have hshift:=finiteFeature_inverse_center_shift hd hγ hγ1
  calc
    _≤|γ*(mpSeriesCoefficientFunctional (mpRescaledInversePolynomial a γ L)
        (PowerSeries.rescale a (mpRecurrenceSeries M))-(a-γ)⁻¹)|+
        |γ/(a-γ)-γ/(1-γ)|:=by
      have h:=abs_add_le
        (γ*(mpSeriesCoefficientFunctional (mpRescaledInversePolynomial a γ L)
          (PowerSeries.rescale a (mpRecurrenceSeries M))-(a-γ)⁻¹))
        (γ/(a-γ)-γ/(1-γ))
      have he :
          γ*(mpSeriesCoefficientFunctional (mpRescaledInversePolynomial a γ L)
            (PowerSeries.rescale a (mpRecurrenceSeries M))-(a-γ)⁻¹)+
            (γ/(a-γ)-γ/(1-γ))=
          γ*mpSeriesCoefficientFunctional (mpRescaledInversePolynomial a γ L)
            (PowerSeries.rescale a (mpRecurrenceSeries M))-γ/(1-γ):=by
        simp only [div_eq_mul_inv]
        ring
      rw [he] at h
      exact h
    _≤6*(6/7 : ℝ)^(L+1)+32*(d : ℝ)⁻¹:=add_le_add herr hshift
end EllipsoidFitting.Graph.MPInverse

namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteNoncrossing

/-- This center belongs to the genuine finite local-tree series. It does
not identify that series with the independent-gap tail or with any
uncounted Schur endpoint family. -/
theorem gramLocalTreeWeightSeries_rescaled_inverse_center_bound {d m : ℕ}
    (hd : 8 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 0≤γ) (hγ1 : γ≤3/4) (L : ℕ) :
    |γ*mpSeriesCoefficientFunctional
      (mpRescaledInversePolynomial (gramFiniteFeatureScale d) γ L)
      (gramLocalTreeWeightSeries d m)-γ/(1-γ)|≤
        6*(6/7 : ℝ)^(L+1)+32*(d : ℝ)⁻¹:=by
  have hν : gramFiniteFeatureAspect d m=γ/gramFiniteFeatureScale d:=by
    dsimp only [gramFiniteFeatureAspect]
    rw [hcal]
  rw [gramLocalTreeWeightSeries_eq_rescale (by omega) hm,hν]
  exact finiteFeature_rescaled_inverse_center_bound hd hγ hγ1 (ncMPMoment_isMPRecurrence _) L
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `graph_gamma_window_envelope` -/

section

/-! The actual MP graph-window envelope retains sqrt(gamma) in every
power. A finite graph tail therefore has geometric response-index decay,
uniformly in its upper cutoff and both original endpoint multipliers. -/
open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInverse
open Quantitative MPForcedRecurrence

theorem mpGraphPolynomial_gamma_window_eval_bound {γ x : ℝ}
    (hγ : 1/4≤γ) (_hγ1 : γ≤3/4)
    (hx : |x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)) (n : ℕ) :
    |(mpGraphPolynomial γ n).eval x|≤3*((n+1 : ℕ) : ℝ)*
      (Real.sqrt γ*chebRatio (1001/1000 : ℝ))^n := by
  let ρ:=Real.sqrt γ*chebRatio (1001/1000 : ℝ)
  have hγ0 : 0≤γ:=by linarith
  have hs0:=Real.sqrt_nonneg γ
  have hs2:=Real.sq_sqrt hγ0
  have hs : (1/2 : ℝ)≤ Real.sqrt γ:=by nlinarith
  have hc:=one_le_chebRatio (by norm_num : (1 : ℝ)≤1001/1000)
  have hρ : (1/2 : ℝ)≤ρ := hs.trans (by
    have hm:=mul_le_mul_of_nonneg_left hc hs0
    simpa only [mul_one] using hm)
  have hρ0 : 0≤ρ:=by linarith
  cases n with
  | zero => norm_num [mpGraphPolynomial_zero]
  | succ n =>
    have h1:=mpOrthogonal_eval_bound (by linarith : 0<γ) (by norm_num : (1 : ℝ)≤1001/1000) hx (n+1)
    have h0:=mpOrthogonal_eval_bound (by linarith : 0<γ) (by norm_num : (1 : ℝ)≤1001/1000) hx n
    have hcoeff : ((n+2 : ℕ) : ℝ)*ρ+((n+1 : ℕ) : ℝ)≤3*((n+2 : ℕ) : ℝ)*ρ := by
      have hm:=mul_le_mul_of_nonneg_left hρ (by positivity : (0 : ℝ)≤((n+2 : ℕ) : ℝ))
      have hn:=Nat.cast_nonneg (α:=ℝ) n
      push_cast at hm ⊢
      nlinarith
    calc
      _≤|(mpOrthogonal γ (n+1)).eval x|+|(mpOrthogonal γ n).eval x| := by
        rw [mpGraphPolynomial_succ,eval_add]
        exact abs_add_le _ _
      _≤((n+2 : ℕ) : ℝ)*ρ^(n+1)+((n+1 : ℕ) : ℝ)*ρ^n := add_le_add h1 h0
      _=(((n+2 : ℕ) : ℝ)*ρ+((n+1 : ℕ) : ℝ))*ρ^n := by rw [pow_succ];ring
      _≤(3*((n+2 : ℕ) : ℝ)*ρ)*ρ^n :=
        mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hρ0 n)
      _=3*((n+2 : ℕ) : ℝ)*ρ^(n+1) := by rw [pow_succ];ring

theorem finite_damped_tail_le {ρ : ℝ} (hρ0 : 0≤ρ) (hρ1 : ρ≤15/16)
    (s : Finset ℕ) (q : ℕ) (hq : ∀k∈s,q≤ k) :
    (∑k∈s,(k+1 : ℝ)*ρ^k)≤256*(q+1 : ℝ)*ρ^q := by
  have hinj : Set.InjOn (fun k : ℕ=>k-q) s := by
    intro a ha b hb hab
    change a-q=b-q at hab
    have hqa:=hq a ha
    have hqb:=hq b hb
    omega
  have hmass : (∑t∈s.image (fun k=>k-q),(t+1 : ℝ)*ρ^t)≤256 := by
    calc
      _≤∑t∈s.image (fun k=>k-q),(t+1 : ℝ)*(15/16 : ℝ)^t :=
        Finset.sum_le_sum (fun t _=>mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hρ0 hρ1 t) (by positivity))
      _≤256 := by
        have hh:=finite_damped_kernel_le (by norm_num : (0 : ℝ)≤15/16)
          (by norm_num : (15/16 : ℝ)<1) (s.image (fun k=>k-q))
        norm_num at hh
        exact hh
  rw [Finset.sum_image hinj] at hmass
  have hterm (k : ℕ) (hk : k∈s) : (k+1 : ℝ)*ρ^k≤
      ((q+1 : ℝ)*ρ^q)*((((k-q : ℕ) : ℝ)+1)*ρ^(k-q)) := by
    have hqk:=hq k hk
    have he : (k : ℝ)=(q : ℝ)+((k-q : ℕ) : ℝ) := by
      exact_mod_cast (show k=q+(k-q) by omega)
    have hc : (k+1 : ℝ)≤(q+1 : ℝ)*(((k-q : ℕ) : ℝ)+1) := by
      have hh:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (Nat.cast_nonneg (α:=ℝ) (k-q))
      nlinarith
    have hp : ρ^k=ρ^q*ρ^(k-q) := by
      rw [←pow_add]
      congr 1
      omega
    rw [hp]
    calc
      _≤((q+1 : ℝ)*(((k-q : ℕ) : ℝ)+1))*(ρ^q*ρ^(k-q)) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg (pow_nonneg hρ0 q) (pow_nonneg hρ0 (k-q)))
      _=_:=by ring
  calc
    _≤∑k∈s,((q+1 : ℝ)*ρ^q)*((((k-q : ℕ) : ℝ)+1)*ρ^(k-q)) := Finset.sum_le_sum hterm
    _=((q+1 : ℝ)*ρ^q)*(∑k∈s,(((k-q : ℕ) : ℝ)+1)*ρ^(k-q)) := (Finset.mul_sum _ _ _).symm
    _≤((q+1 : ℝ)*ρ^q)*256 :=
      mul_le_mul_of_nonneg_left hmass (mul_nonneg (by positivity) (pow_nonneg hρ0 q))
    _=256*(q+1 : ℝ)*ρ^q := by ring

end EllipsoidFitting.Graph.MPInverse
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open MPInverse MPForcedRecurrence VerticalRawEvaluation VeryLongSeedTail Quantitative

theorem rawMPPrimitiveTail_window_eval_bound {γ x : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hx : |x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)) (L q : ℕ) :
    |(rawMPPrimitiveTail γ L q).eval x|≤24576*(q+1 : ℝ)*
      (Real.sqrt γ*chebRatio (1001/1000 : ℝ))^q := by
  let ρ:=Real.sqrt γ*chebRatio (1001/1000 : ℝ)
  obtain ⟨hρ0,hρ1⟩:=mp_window_geometric_ratio hγ1
  have ht (k : ℕ) :
      |(rawPathCutMultiplier γ L k*(-1 : ℝ)^k)*(mpGraphPolynomial γ k).eval x|≤
        96*(k+1 : ℝ)*ρ^k := by
    calc
      _=|rawPathCutMultiplier γ L k| * |(mpGraphPolynomial γ k).eval x| := by
        simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
      _≤32*(3*(k+1 : ℝ)*ρ^k) := mul_le_mul
        (rawPathCutMultiplier_abs_le (by linarith) hγ1 L k)
        (by simpa only [Nat.cast_add,Nat.cast_one] using
          mpGraphPolynomial_gamma_window_eval_bound hγ hγ1 hx k) (abs_nonneg _) (by norm_num)
      _=_:=by ring
  unfold rawMPPrimitiveTail
  simp only [eval_finsetSum,eval_smul,smul_eq_mul]
  calc
    _≤∑k∈(Finset.range (L+1)).filter (fun k=>q≤ k),
      |(rawPathCutMultiplier γ L k*(-1 : ℝ)^k)*(mpGraphPolynomial γ k).eval x| :=
        Finset.abs_sum_le_sum_abs _ _
    _≤∑k∈(Finset.range (L+1)).filter (fun k=>q≤ k),96*(k+1 : ℝ)*ρ^k :=
      Finset.sum_le_sum (fun k _=>ht k)
    _=96*(∑k∈(Finset.range (L+1)).filter (fun k=>q≤ k),(k+1 : ℝ)*ρ^k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _≤96*(256*(q+1 : ℝ)*ρ^q) := mul_le_mul_of_nonneg_left
      (finite_damped_tail_le hρ0 hρ1 _ q (fun k hk=>(Finset.mem_filter.mp hk).2)) (by norm_num)
    _=_:=by ring

/-- The aspect remains inside the geometric power; replacing this by a
coarse aspect-free rate would destroy the hatted coefficient estimate. -/
theorem rawMPPrimitiveTail_gamma_window_eval_bound {γ x : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hx : |x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)) (L q : ℕ) :
    |(rawMPPrimitiveTail γ L q).eval x|≤24576*(q+1 : ℝ)*
      (Real.sqrt γ*(17/16 : ℝ))^q := by
  have hr0:0≤ Real.sqrt γ*chebRatio (1001/1000 : ℝ):=(mp_window_geometric_ratio hγ1).1
  have hr : Real.sqrt γ*chebRatio (1001/1000 : ℝ)≤ Real.sqrt γ*(17/16 : ℝ) :=
    mul_le_mul_of_nonneg_left mp_window_chebRatio_le (Real.sqrt_nonneg γ)
  exact (rawMPPrimitiveTail_window_eval_bound hγ hγ1 hx L q).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr q) (by positivity))

end EllipsoidFitting.Graph.HorizontalMPEvolution

end
