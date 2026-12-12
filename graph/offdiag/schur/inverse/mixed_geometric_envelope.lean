import graph.offdiag.schur.root.inverse
import graph.mp.even_cyclic_detector_sum_bound
import graph.offdiag.schur.inverse.mixed_core_bound
import graph.finite.paired

/-!
# Mixed geometric envelope

This module collects the following parts, each in its own section:

- `filtered_derivative_tail`: INERT73. The derivative is taken AFTER filtering the actual inverse basis expansion. Finite triangular supports are retained through the exact polynomial identity and only their nonnegative majorant i
- `mixed_geometric_envelope`: INERT73. Filter at the MINIMUM degree of the whole actual mixed kernel, before absolute value. The variable clean exponent keeps tau^q; only the fixed dirty exponent costs its inverse boundary factor.
-/

/-! ## `filtered_derivative_tail` -/

section

/-! INERT73. The derivative is taken AFTER filtering the actual inverse
basis expansion. Finite triangular supports are retained through the exact
polynomial identity and only their nonnegative majorant is enlarged. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse
open Quantitative MPForcedRecurrence

/-- Exact derivative of the original filtered inverse, including every
alternating sign; the constant original basis term contributes zero. -/
theorem mpInverseResponseTail_derivative_triangle (γ : ℝ) (N q : ℕ) :
    (mpInverseResponseTail γ N q).derivative=
      ∑n∈(Finset.range N).filter (fun n=>q ≤ n+1),C ((-1 : ℝ)^(n+1))*
        (∑i∈Finset.range (n+1),mpOrthogonal γ i*mpOrthogonal γ (n-i)) := by
  have hs : mpInverseResponseTail γ N q=
      (∑n∈Finset.range N,if q ≤ n+1 then
        (-1 : ℝ[X])^(n+1)*mpOrthogonal γ (n+1) else 0)+
        (if q ≤ 0 then 1 else 0) := by
    unfold mpInverseResponseTail
    rw [Finset.sum_filter,Finset.sum_range_succ']
    simp only [pow_zero,mpOrthogonal_zero,one_mul]
  have hzero : (if q ≤ 0 then (1 : ℝ[X]) else 0).derivative=0 := by
    split_ifs <;> simp
  rw [hs,Polynomial.derivative_add,hzero,add_zero,Polynomial.derivative_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : q ≤ n+1
  · rw [ite_eq_left hn,ite_eq_left hn,
      show (-1 : ℝ[X])^(n+1)=C ((-1 : ℝ)^(n+1)) by simp,
      Polynomial.derivative_C_mul,mpOrthogonal_derivative_convolution]
  · rw [ite_eq_right hn,ite_eq_right hn,Polynomial.derivative_zero]

/-- The selected pairs really satisfy i+j>=q-1, with no degree oracle. -/
theorem mpInverseResponseTail_derivative_antidiagonal (γ : ℝ) (N q : ℕ) :
    (mpInverseResponseTail γ N q).derivative=
      ∑n∈(Finset.range N).filter (fun n=>q ≤ n+1),
        ∑a∈Finset.HasAntidiagonal.antidiagonal n,
          C ((-1 : ℝ)^(n+1))*(mpOrthogonal γ a.1*mpOrthogonal γ a.2) := by
  rw [mpInverseResponseTail_derivative_triangle]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.mul_sum,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem filteredDerivative_triangle_le_rectangle (N q : ℕ) (f : ℕ×ℕ→ℝ)
    (hf : ∀a,0 ≤ f a) :
    (∑n∈(Finset.range N).filter (fun n=>q ≤ n+1),
      ∑a∈Finset.HasAntidiagonal.antidiagonal n,f a) ≤ 
      ∑a∈(Finset.range (N+1))×ˢ(Finset.range (N+1)),f a := by
  have hd : Set.PairwiseDisjoint
      (↑((Finset.range N).filter (fun n=>q ≤ n+1)) : Set ℕ)
      (fun n : ℕ=>Finset.HasAntidiagonal.antidiagonal n) := by
    intro n hn m hm hne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact hne ((Finset.HasAntidiagonal.mem_antidiagonal.mp ha).symm.trans
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hb))
  rw [←Finset.sum_biUnion hd]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨n,hn,ha⟩:=Finset.mem_biUnion.mp ha
    have hnN:=Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hsum:=Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  · intro a _ _
    exact hf a

/-- The exact derivative tail has uniform geometric decay. Both cutoff
and response order are arbitrary, including N=0 and q=0. -/
theorem mpInverseResponseTail_derivative_window_decay {γ x : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hx : |x-(1+γ)| ≤ 2*Real.sqrt γ*(1001/1000 : ℝ)) (N q : ℕ) :
    |(mpInverseResponseTail γ N q).derivative.eval x| ≤ 
      2*(31 : ℝ)^4*(31/32 : ℝ)^q := by
  have hρ:=mp_window_geometric_ratio hγ1
  have hP (n : ℕ) : |(mpOrthogonal γ n).eval x| ≤ 
      (n+1 : ℝ)*(15/16 : ℝ)^n := by
    have hh : |(mpOrthogonal γ n).eval x| ≤ 
        (n+1 : ℝ)*(Real.sqrt γ*chebRatio (1001/1000 : ℝ))^n := by
      simpa only [Nat.cast_add,Nat.cast_one] using
        mpOrthogonal_eval_bound (by linarith : 0<γ)
          (by norm_num : (1 : ℝ) ≤ 1001/1000) hx n
    exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.1 hρ.2 n)
      (by positivity : (0 : ℝ) ≤ n+1))
  have hmass : (∑i∈Finset.range (N+1),(i+1 : ℝ)*(30/31 : ℝ)^i) ≤ 961 := by
    have h:=finite_damped_kernel_le (by norm_num : (0 : ℝ) ≤ 30/31)
      (by norm_num : (30/31 : ℝ) < 1) (Finset.range (N+1))
    norm_num at h
    exact h
  have hmass0 : (0 : ℝ) ≤ ∑i∈Finset.range (N+1),(i+1 : ℝ)*(30/31 : ℝ)^i := by
    apply Finset.sum_nonneg
    intro i _
    positivity
  have ht (n : ℕ) (hn : n∈(Finset.range N).filter (fun n=>q ≤ n+1))
      (a : ℕ×ℕ) (ha : a∈Finset.HasAntidiagonal.antidiagonal n) :
      ((a.1+1 : ℝ)*(15/16 : ℝ)^a.1)*((a.2+1 : ℝ)*(15/16 : ℝ)^a.2) ≤ 
      (31/32 : ℝ)^(q-1)*
        (((a.1+1 : ℝ)*(30/31 : ℝ)^a.1)*((a.2+1 : ℝ)*(30/31 : ℝ)^a.2)) := by
    have hnq:= (Finset.mem_filter.mp hn).2
    have hsum:=Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    have hlow : q-1 ≤ n:=by omega
    have hpow : (31/32 : ℝ)^n ≤ (31/32 : ℝ)^(q-1) := by
      have he : n=(q-1)+(n-(q-1)):=by omega
      rw [he,pow_add]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))
    have hfactor : ((a.1+1 : ℝ)*(15/16 : ℝ)^a.1)*((a.2+1 : ℝ)*(15/16 : ℝ)^a.2)=
        (31/32 : ℝ)^n*
          (((a.1+1 : ℝ)*(30/31 : ℝ)^a.1)*((a.2+1 : ℝ)*(30/31 : ℝ)^a.2)) := by
      rw [show (15/16 : ℝ)=(30/31)*(31/32) by norm_num,mul_pow,mul_pow]
      rw [←hsum,pow_add]
      ring
    rw [hfactor]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hbase : |(mpInverseResponseTail γ N q).derivative.eval x| ≤ 
      (31 : ℝ)^4*(31/32 : ℝ)^(q-1) := by
    rw [mpInverseResponseTail_derivative_antidiagonal]
    simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C]
    calc
      _ ≤ ∑n∈(Finset.range N).filter (fun n=>q ≤ n+1),
          ∑a∈Finset.HasAntidiagonal.antidiagonal n,
            |(mpOrthogonal γ a.1).eval x| *|(mpOrthogonal γ a.2).eval x| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro n _
        calc
          _ ≤ ∑a∈Finset.HasAntidiagonal.antidiagonal n,
            |(-1 : ℝ)^(n+1)*((mpOrthogonal γ a.1).eval x*(mpOrthogonal γ a.2).eval x)| :=
              Finset.abs_sum_le_sum_abs _ _
          _=_:=by
            apply Finset.sum_congr rfl
            intro a _
            simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      _ ≤ ∑n∈(Finset.range N).filter (fun n=>q ≤ n+1),
          ∑a∈Finset.HasAntidiagonal.antidiagonal n,
            (31/32 : ℝ)^(q-1)*
              (((a.1+1 : ℝ)*(30/31 : ℝ)^a.1)*((a.2+1 : ℝ)*(30/31 : ℝ)^a.2)) := by
        apply Finset.sum_le_sum
        intro n hn
        apply Finset.sum_le_sum
        intro a ha
        exact (mul_le_mul (hP a.1) (hP a.2) (abs_nonneg _) (by positivity)).trans (ht n hn a ha)
      _=(31/32 : ℝ)^(q-1)*
          (∑n∈(Finset.range N).filter (fun n=>q ≤ n+1),
            ∑a∈Finset.HasAntidiagonal.antidiagonal n,
              ((a.1+1 : ℝ)*(30/31 : ℝ)^a.1)*((a.2+1 : ℝ)*(30/31 : ℝ)^a.2)) := by
        simp_rw [Finset.mul_sum]
      _ ≤ (31/32 : ℝ)^(q-1)*
          (∑a∈(Finset.range (N+1))×ˢ(Finset.range (N+1)),
            ((a.1+1 : ℝ)*(30/31 : ℝ)^a.1)*((a.2+1 : ℝ)*(30/31 : ℝ)^a.2)) :=
        mul_le_mul_of_nonneg_left
          (filteredDerivative_triangle_le_rectangle N q _ (fun a=>by positivity)) (by positivity)
      _=(31/32 : ℝ)^(q-1)*
          ((∑i∈Finset.range (N+1),(i+1 : ℝ)*(30/31 : ℝ)^i)*
            (∑i∈Finset.range (N+1),(i+1 : ℝ)*(30/31 : ℝ)^i)) := by
        congr 1
        rw [Finset.sum_product,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      _ ≤ (31/32 : ℝ)^(q-1)*(961*961) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hmass hmass hmass0 (by norm_num)) (by positivity)
      _=_:=by norm_num;ring
  apply hbase.trans
  cases q with
  | zero => norm_num
  | succ q =>
    simp only [Nat.add_sub_cancel]
    rw [pow_succ (31/32 : ℝ) q]
    have hh : (0 : ℝ) ≤ (31/32 : ℝ)^q:=by positivity
    nlinarith

private theorem filteredTail_rooted_functional_pad (p : ℝ[X]) (F : PowerSeries ℝ)
    (N : ℕ) (hp : p.natDegree ≤ N) :
    mpSeriesRootFunctional p F=
      ∑n∈Finset.range (N+1),(n : ℝ)*p.coeff n*PowerSeries.coeff n F := by
  unfold mpSeriesRootFunctional
  apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hp 1))
  intro n _ hn
  have hd : p.natDegree < n := by
    have hh : ¬n < p.natDegree+1:=by simpa only [Finset.mem_range] using hn
    omega
  rw [coeff_eq_zero_of_natDegree_lt hd,mul_zero,zero_mul]

/-- Literal minimum-degree annihilation survives both the cyclic k
multiplier and the true finite-feature argument scaling. -/
theorem mpInverseResponseTail_rescaled_rooted_response (γ : ℝ) (N q : ℕ)
    {a : ℝ} (ha : a≠0) (F : PowerSeries ℝ) :
    mpSeriesRootFunctional ((mpInversePolynomial γ N).comp (C a*X)) (PowerSeries.X^q*F)=
      mpSeriesRootFunctional ((mpInverseResponseTail γ N q).comp (C a*X)) (PowerSeries.X^q*F) := by
  have hd (p : ℝ[X]) : (p.comp (C a*X)).natDegree=p.natDegree := by
    rw [natDegree_comp,natDegree_C_mul_X a ha,Nat.mul_one]
  rw [filteredTail_rooted_functional_pad _ _ N (by rw [hd];exact mpInversePolynomial_natDegree_le γ N),
    filteredTail_rooted_functional_pad _ _ N (by rw [hd];exact mpInverseResponseTail_natDegree_le γ N q)]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hqn : q ≤ n
  · rw [comp_C_mul_X_coeff,comp_C_mul_X_coeff,mpInverseResponseTail_coeff_eq γ N q n hqn]
  · rw [PowerSeries.coeff_X_pow_mul',ite_eq_right hqn,mul_zero,mul_zero]

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `mixed_geometric_envelope` -/

section

/-! INERT73. Filter at the MINIMUM degree of the whole actual mixed
kernel, before absolute value. The variable clean exponent keeps tau^q;
only the fixed dirty exponent costs its inverse boundary factor. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

/-- Genuine derivative square bound for the literal filtered inverse,
with the original aspect and actual finite-feature argument scale. -/
theorem mpInverseResponseTail_scaled_derivative_square_le
    {a γ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hdef : 1-a ≤ 1/2000)
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (hν1 : γ/a ≤ 1) (N q : ℕ) :
    mpMomentFunctional (γ/a)
      (((mpInverseResponseTail γ N q).comp (C a*X)).derivative^2) ≤ 
      (2*(31 : ℝ)^4*(31/32 : ℝ)^q)^2 := by
  let B : ℝ:=2*31^4*(31/32)^q
  have hb:=mpMomentFunctional_rescaled_square_le ha ha1 hdef hγ hν1
    (by positivity : 0 ≤ B) (mpInverseResponseTail γ N q).derivative
    (fun x hx=>mpInverseResponseTail_derivative_window_decay hγ hγ1 hx N q)
  have he : (((mpInverseResponseTail γ N q).comp (C a*X)).derivative)^2=
      C (a^2)*(((mpInverseResponseTail γ N q).derivative.comp (C a*X))^2) := by
    rw [Polynomial.derivative_comp,Polynomial.derivative_C_mul_X]
    simp only [map_pow]
    ring
  rw [he,mpMomentFunctional_C_mul]
  calc
    _ ≤ a^2*B^2:=mul_le_mul_of_nonneg_left hb (sq_nonneg a)
    _ ≤ 1*B^2:=mul_le_mul_of_nonneg_right (pow_le_one₀ ha.le ha1) (sq_nonneg B)
    _=B^2:=one_mul _

end EllipsoidFitting.Graph.MPInverse

namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteNoncrossing FiniteUniformAverage

/-- Every clean edge retains its geometric decay. This scalar estimate
is for the actual mixed ordinary kernel with q=c+b, including q=0; it
asserts no resource bound on that actual degree. -/
theorem gramActualMixedCore_inverse_geometric_abs_le
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (N q c b : ℕ) (hcb : c+b=q) :
    |(Real.sqrt (gramFiniteFeatureScale d*γ))^q*
      mpSeriesRootFunctional (mpInversePolynomial γ N)
        (PowerSeries.X^q*(gramIndependentGapWeightSeries d m)^c*
          (gramLocalTreeWeightSeries d m)^b)| ≤ 
      (4*(31 : ℝ)^4)*(31/32 : ℝ)^q*8^b := by
  let a:=gramFiniteFeatureScale d
  let ν:=γ/a
  let s:=Real.sqrt ν
  let B : ℝ:=2*31^4*(31/32)^q
  have hd1 : 1 < d:=by omega
  have he:=gramFiniteFeatureScale_eq_one_sub_inv hd1
  rcases finite_mp_scale_parameters hd hγ hγ1 with ⟨ha,ha1,hdef,hν0,hν1⟩
  rw [←he] at ha ha1 hdef hν0 hν1
  have ha0 : 0 < a:=ha
  have hν : 0<ν:=div_pos (by linarith) ha0
  have hνsmall : ν ≤ 49/64 := by
    apply (div_le_iff₀ ha0).mpr
    change γ ≤ (49/64 : ℝ)*gramFiniteFeatureScale d
    linarith [hγ1,hdef]
  have hs : 0 < s:=Real.sqrt_pos.mpr hν
  have hs7 : s ≤ 7/8:=by apply Real.sqrt_le_iff.mpr;constructor <;> nlinarith [hνsmall]
  have hs2 : s^2=ν:=Real.sq_sqrt hν.le
  have hdirty : (1-s)⁻¹ ≤ 8 := by
    have hh:=one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/8)
      (show (1/8 : ℝ) ≤ 1-s by linarith [hs7])
    norm_num at hh
    simpa only [one_div] using hh
  have hcalν : gramFiniteFeatureAspect d m=ν := by
    dsimp only [gramFiniteFeatureAspect,ν,a]
    rw [hcal]
  have hT : gramLocalTreeWeightSeries d m=PowerSeries.rescale a (mpRecurrenceSeries (ncMPMoment ν)) := by
    simpa only [hcalν] using gramLocalTreeWeightSeries_eq_rescale hd1 hm
  have hG : gramIndependentGapWeightSeries d m=PowerSeries.rescale a (mpRecurrenceTailSeries (ncMPMoment ν)) := by
    simpa only [hcalν] using gramIndependentGapWeightSeries_eq_finite_MP_tail hd1 hm
  have hder:=mpInverseResponseTail_scaled_derivative_square_le ha0 ha1 hdef hγ hγ1
    (hνsmall.trans (by norm_num)) N q
  have hbound:=mpSeriesRootFunctional_mixed_derivative_square_abs_le hν
    (hνsmall.trans_lt (by norm_num)) (ncMPMoment_isMPRecurrence ν)
    (by positivity : 0 ≤ B)
    ((mpInverseResponseTail γ N q).comp (C a*X)) hder c b
  rw [hcb] at hbound
  have hprefix:=mpInverseResponseTail_rescaled_rooted_response γ N q ha0.ne'
    ((mpRecurrenceTailSeries (ncMPMoment ν))^c*(mpRecurrenceSeries (ncMPMoment ν))^b)
  have hprefix' : mpSeriesRootFunctional ((mpInversePolynomial γ N).comp (C a*X))
      (PowerSeries.X^q*(mpRecurrenceTailSeries (ncMPMoment ν))^c*
        (mpRecurrenceSeries (ncMPMoment ν))^b)=
      mpSeriesRootFunctional ((mpInverseResponseTail γ N q).comp (C a*X))
        (PowerSeries.X^q*(mpRecurrenceTailSeries (ncMPMoment ν))^c*
          (mpRecurrenceSeries (ncMPMoment ν))^b) := by
    simpa only [mul_assoc] using hprefix
  rw [←hprefix'] at hbound
  have hscale:=mpSeriesRootFunctional_rescaled_mixed (mpInversePolynomial γ N)
    (ncMPMoment ν) ha0.ne' c b
  rw [←hT,←hG,hcb] at hscale
  let F:=mpSeriesRootFunctional (mpInversePolynomial γ N)
    (PowerSeries.X^q*(gramIndependentGapWeightSeries d m)^c*(gramLocalTreeWeightSeries d m)^b)
  have hscaled : a^q*|F| ≤ (2*B)*(s⁻¹)^q*((1-s)⁻¹)^b := by
    rw [←hscale] at hbound
    simpa only [abs_mul,abs_of_pos (pow_pos ha0 q)] using hbound
  have hcancel : s^q*(s⁻¹)^q=1:=by rw [←mul_pow,mul_inv_cancel₀ hs.ne',one_pow]
  have hnorm : (a*s)^q*|F| ≤ (2*B)*((1-s)⁻¹)^b := by
    calc
      _=s^q*(a^q*|F|):=by rw [mul_pow];ring
      _ ≤ s^q*((2*B)*(s⁻¹)^q*((1-s)⁻¹)^b):=
        mul_le_mul_of_nonneg_left hscaled (pow_nonneg hs.le _)
      _=(2*B)*((1-s)⁻¹)^b*(s^q*(s⁻¹)^q):=by ring
      _=_:=by rw [hcancel,mul_one]
  have hphys : (a*s)^2=a*γ := by
    rw [mul_pow,hs2]
    dsimp only [ν]
    field_simp [ha0.ne']
  have hW : 0 ≤ a*γ:=mul_nonneg ha0.le (by linarith)
  have hroot : Real.sqrt (a*γ)=a*s := by
    have hz:=Real.sqrt_nonneg (a*γ)
    have hh:=Real.sq_sqrt hW
    have hp : 0 ≤ a*s:=mul_nonneg ha0.le hs.le
    nlinarith
  change |(Real.sqrt (a*γ))^q*F| ≤ _
  rw [hroot,abs_mul,abs_of_nonneg (pow_nonneg (mul_nonneg ha0.le hs.le) _)]
  apply hnorm.trans
  have hdirt:=pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hs7])) hdirty b
  have hBB : 2*B=4*(31 : ℝ)^4*(31/32 : ℝ)^q:=by dsimp only [B];ring
  rw [hBB]
  exact mul_le_mul_of_nonneg_left hdirt (by positivity)

/-- The genuinely empty fixed mixed core contributes zero. A decorated
bare cycle is not this kernel and requires its own positive ell chart. -/
theorem gramActualMixedCore_inverse_zero_degree (γ : ℝ) (N d m : ℕ) :
    mpSeriesRootFunctional (mpInversePolynomial γ N)
      (PowerSeries.X^0*(gramIndependentGapWeightSeries d m)^0*
        (gramLocalTreeWeightSeries d m)^0)=0 := by
  simp only [pow_zero,mul_one]
  unfold mpSeriesRootFunctional
  apply Finset.sum_eq_zero
  intro k _
  cases k <;> simp [PowerSeries.coeff_one]

/-- The positive bare-cycle scalar kernel has minimum degree2*ell,
not degree0. Its actual variance weight exactly compensates that mode.
The separate cyclic-family normalization/rotation count is not asserted. -/
theorem gramActualBareCycle_inverse_root_abs_le
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (N ell : ℕ) (_hell : 0 < ell) :
    |(gramFiniteFeatureScale d*γ)^ell*
      mpSeriesRootFunctional (mpInversePolynomial γ N)
        ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(2*ell))| ≤ 
      (4*(31 : ℝ)^4)*(31/32 : ℝ)^(2*ell) := by
  rcases finite_mp_scale_parameters hd hγ hγ1 with ⟨ha,_,_,_,_⟩
  rw [←gramFiniteFeatureScale_eq_one_sub_inv (by omega : 1 < d)] at ha
  have hW : 0 ≤ gramFiniteFeatureScale d*γ:=mul_nonneg ha.le (by linarith)
  have hweight : (Real.sqrt (gramFiniteFeatureScale d*γ))^(2*ell)=
      (gramFiniteFeatureScale d*γ)^ell := by rw [pow_mul,Real.sq_sqrt hW]
  have h:=gramActualMixedCore_inverse_geometric_abs_le hd hm hcal hγ hγ1
    N (2*ell) (2*ell) 0 (by omega)
  simpa only [hweight,pow_zero,mul_one,←mul_pow] using h

private theorem mixedGeometric_sum_le_fintype_transport {α : Type*}
    (FI GI : Fintype α) (f : α → ℝ) (C : ℝ)
    (h : @Finset.sum α ℝ _ (@Finset.univ α FI) f ≤ C) :
    @Finset.sum α ℝ _ (@Finset.univ α GI) f ≤ C := by
  cases Subsingleton.elim FI GI
  exact h

/-- A full finite clean-length box costs17 per strip, independent of
its cutoff. It is a scalar response-family estimate, not an actual native
codec theorem; any full dirty-strip family must be re-summed signed FIRST. -/
theorem gramActualMixedCore_inverse_clean_box_abs_le
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (N q c b n L : ℕ) (hcb : c+b=q) :
    |(Real.sqrt (gramFiniteFeatureScale d*γ))^q*
      (∑r : Fin n→ Fin (L+1),
        (gramFiniteFeatureScale d*γ)^(∑i : Fin n,(r i).val)*
          mpSeriesRootFunctional (mpInversePolynomial γ N)
            (PowerSeries.X^(q+2*(∑i : Fin n,(r i).val))*
              (gramIndependentGapWeightSeries d m)^(c+2*(∑i : Fin n,(r i).val))*
                (gramLocalTreeWeightSeries d m)^b))| ≤ 
      (4*(31 : ℝ)^4)*(31/32 : ℝ)^q*8^b*17^n := by
  let W:=gramFiniteFeatureScale d*γ
  let s:=Real.sqrt W
  rcases finite_mp_scale_parameters hd hγ hγ1 with ⟨ha,_,_,_,_⟩
  rw [←gramFiniteFeatureScale_eq_one_sub_inv (by omega : 1 < d)] at ha
  have hW : 0 ≤ W:=mul_nonneg ha.le (by linarith)
  have hs : 0 ≤ s:=Real.sqrt_nonneg W
  have hs2 : s^2=W:=Real.sq_sqrt hW
  have hterm (r : Fin n→ Fin (L+1)) :
      |s^q*(W^(∑i : Fin n,(r i).val)*
        mpSeriesRootFunctional (mpInversePolynomial γ N)
          (PowerSeries.X^(q+2*(∑i : Fin n,(r i).val))*
            (gramIndependentGapWeightSeries d m)^(c+2*(∑i : Fin n,(r i).val))*
              (gramLocalTreeWeightSeries d m)^b))| ≤ 
      ((4*(31 : ℝ)^4)*(31/32 : ℝ)^q*8^b)*
        (((31/32 : ℝ)^2)^(∑i : Fin n,(r i).val)) := by
    have hbnd:=gramActualMixedCore_inverse_geometric_abs_le hd hm hcal hγ hγ1 N
      (q+2*(∑i : Fin n,(r i).val)) (c+2*(∑i : Fin n,(r i).val)) b (by omega)
    have hweight : s^q*W^(∑i : Fin n,(r i).val)=s^(q+2*(∑i : Fin n,(r i).val)) := by
      rw [←hs2,←pow_mul,←pow_add]
    rw [←mul_assoc,hweight]
    exact hbnd.trans_eq (by rw [pow_add,pow_mul];ring)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑r : Fin n→ Fin (L+1),|s^q*(W^(∑i : Fin n,(r i).val)*
      mpSeriesRootFunctional (mpInversePolynomial γ N)
        (PowerSeries.X^(q+2*(∑i : Fin n,(r i).val))*
          (gramIndependentGapWeightSeries d m)^(c+2*(∑i : Fin n,(r i).val))*
            (gramLocalTreeWeightSeries d m)^b))|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑r : Fin n→ Fin (L+1),
      ((4*(31 : ℝ)^4)*(31/32 : ℝ)^q*8^b)*
        (((31/32 : ℝ)^2)^(∑i : Fin n,(r i).val)):=Finset.sum_le_sum (fun r _=>hterm r)
    _=((4*(31 : ℝ)^4)*(31/32 : ℝ)^q*8^b)*
      (∑r : Fin n→ Fin (L+1),((31/32 : ℝ)^2)^(∑i : Fin n,(r i).val)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ ((4*(31 : ℝ)^4)*(31/32 : ℝ)^q*8^b)*17^n := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hbox:=independent_geometric_box_le (E:=Fin n) (31/32 : ℝ) (by norm_num) L
      have hh : (1-(31/32 : ℝ)^2)⁻¹ ≤ 17:=by norm_num
      have hp : ((1-(31/32 : ℝ)^2)⁻¹)^n ≤ (17 : ℝ)^n :=
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (1-(31/32 : ℝ)^2)⁻¹) hh n
      exact mixedGeometric_sum_le_fintype_transport _ _ _ _
        (hbox.trans (by simpa only [Fintype.card_fin] using hp))
    _=_:=rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end
