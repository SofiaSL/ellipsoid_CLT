import graph.mp.cyclic_root_series_bound
import graph.mp.inverse
import graph.mp.weighted_binomial_bound
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import graph.mp.rescaled_root_coefficient_bessel
import graph.mp.graph_gamma_window_envelope
import graph.offdiag.gram.finite.window_remainder
import graph.offdiag.schur.root.h2_angular_receiver

/-!
# Inverse

This module collects the following parts, each in its own section:

- `inverse_derivative_window`: Literal finite inverse differentiation, followed by a nonnegative triangle-to-box majorant. The signs are retained through the exact polynomial identity. Neither estimate depends on the inverse cutoff
- `inverse_geometric_decay`: INERT71. Literal protected ROOT inverse-response decay. Every coefficient below the response order is annihilated before taking an absolute value. The true finite-feature clean weight is retained.
- `inverse_terminal_contraction`: The actual protected-root inverse response, with both original cutoffs arbitrary. Its own finite terminal size pays all prefactors; no degree-dependent tensor multiplicity or coefficient oracle occurs
-/

/-! ## `inverse_derivative_window` -/

section

/-! Literal finite inverse differentiation, followed by a nonnegative
triangle-to-box majorant. The signs are retained through the exact
polynomial identity. Neither estimate depends on the inverse cutoff. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse
open Quantitative MPForcedRecurrence

/-- Differentiate the actual inverse expansion, with every original
alternating sign and the exact two-mode derivative convolution. -/
theorem mpInversePolynomial_derivative_triangle (γ : ℝ) (N : ℕ) :
    (mpInversePolynomial γ N).derivative=
      ∑n∈Finset.range N,C ((-1 : ℝ)^(n+1))*
        (∑i∈Finset.range (n+1),mpOrthogonal γ i*mpOrthogonal γ (n-i)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [mpInversePolynomial_succ,Polynomial.derivative_add,ih,Finset.sum_range_succ]
    congr 1
    rw [show (-1 : ℝ[X])^(N+1)=C ((-1 : ℝ)^(N+1)) by simp,
      Polynomial.derivative_C_mul,mpOrthogonal_derivative_convolution]

/-- The finite triangular pair family is still an exact polynomial
identity, before any absolute value or extension to a rectangle. -/
theorem mpInversePolynomial_derivative_antidiagonal (γ : ℝ) (N : ℕ) :
    (mpInversePolynomial γ N).derivative=
      ∑n∈Finset.range N,∑a∈Finset.HasAntidiagonal.antidiagonal n,
        C ((-1 : ℝ)^(n+1))*(mpOrthogonal γ a.1*mpOrthogonal γ a.2) := by
  rw [mpInversePolynomial_derivative_triangle]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.mul_sum,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem inverseDerivative_triangle_le_rectangle (N : ℕ) (f : ℕ×ℕ→ℝ)
    (hf : ∀a,0 ≤ f a) :
    (∑n∈Finset.range N,∑a∈Finset.HasAntidiagonal.antidiagonal n,f a) ≤ 
      ∑a∈(Finset.range (N+1))×ˢ(Finset.range (N+1)),f a := by
  have hd : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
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
    have hnN:=Finset.mem_range.mp hn
    have hsum:=Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  · intro a _ _
    exact hf a

/-- Uniform in N on the genuine enlarged original-aspect window. This
is a bound on the derivative of the actual signed inverse polynomial,
not a bound on its monomial coefficient absolute sum. -/
theorem mpInversePolynomial_uniform_derivative_eval_bound {γ x : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hx : |x-(1+γ)| ≤ 2*Real.sqrt γ*(1001/1000 : ℝ)) (N : ℕ) :
    |(mpInversePolynomial γ N).derivative.eval x| ≤ 65536 := by
  have hγ0 : 0<γ:=by linarith
  have hρ:=mp_window_geometric_ratio hγ1
  have hP (n : ℕ) : |(mpOrthogonal γ n).eval x| ≤ 
      (n+1 : ℝ)*(15/16 : ℝ)^n := by
    have ho : |(mpOrthogonal γ n).eval x| ≤ 
        (n+1 : ℝ)*(Real.sqrt γ*chebRatio (1001/1000 : ℝ))^n := by
      simpa only [Nat.cast_add,Nat.cast_one] using
        mpOrthogonal_eval_bound hγ0 (by norm_num : (1 : ℝ) ≤ 1001/1000) hx n
    exact ho.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.1 hρ.2 n)
      (by positivity : (0 : ℝ) ≤ n+1))
  have hsum : (∑i∈Finset.range (N+1),(i+1 : ℝ)*(15/16 : ℝ)^i) ≤ 256 := by
    have hs:=finite_damped_kernel_le (by norm_num : (0 : ℝ) ≤ 15/16)
      (by norm_num : (15/16 : ℝ) < 1) (Finset.range (N+1))
    norm_num at hs
    exact hs
  have hsum0 : (0 : ℝ) ≤ ∑i∈Finset.range (N+1),(i+1 : ℝ)*(15/16 : ℝ)^i := by
    apply Finset.sum_nonneg
    intro i _
    positivity
  rw [mpInversePolynomial_derivative_antidiagonal]
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C]
  calc
    _ ≤ ∑n∈Finset.range N,∑a∈Finset.HasAntidiagonal.antidiagonal n,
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
    _ ≤ ∑n∈Finset.range N,∑a∈Finset.HasAntidiagonal.antidiagonal n,
        ((a.1+1 : ℝ)*(15/16 : ℝ)^a.1)*((a.2+1 : ℝ)*(15/16 : ℝ)^a.2) := by
      apply Finset.sum_le_sum
      intro n _
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul (hP a.1) (hP a.2) (abs_nonneg _) (by positivity)
    _ ≤ ∑a∈(Finset.range (N+1))×ˢ(Finset.range (N+1)),
        ((a.1+1 : ℝ)*(15/16 : ℝ)^a.1)*((a.2+1 : ℝ)*(15/16 : ℝ)^a.2) :=
      inverseDerivative_triangle_le_rectangle N _ (fun a=>by positivity)
    _=(∑i∈Finset.range (N+1),(i+1 : ℝ)*(15/16 : ℝ)^i)*
        (∑i∈Finset.range (N+1),(i+1 : ℝ)*(15/16 : ℝ)^i) := by
      rw [Finset.sum_product,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ ≤ 256*256:=mul_le_mul hsum hsum hsum0 (by norm_num)
    _=65536:=by norm_num

/-- The actual cyclic root factor X is also uniformly bounded on the
same window. No deterministic replacement of the random Gram trace occurs. -/
theorem mpInversePolynomial_uniform_X_derivative_eval_bound {γ x : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hx : |x-(1+γ)| ≤ 2*Real.sqrt γ*(1001/1000 : ℝ)) (N : ℕ) :
    |(X*(mpInversePolynomial γ N).derivative).eval x| ≤ 262144 := by
  have hγ0 : 0 ≤ γ:=by linarith
  have hs:=sqrt_aspect_le_seven_eighths hγ1
  have hcenter : 0 ≤ 1+γ:=by linarith
  have hx0 : |x| ≤ |x-(1+γ)|+|1+γ| := by
    simpa only [sub_add_cancel] using abs_add_le (x-(1+γ)) (1+γ)
  rw [abs_of_nonneg hcenter] at hx0
  have hm:=mul_le_mul_of_nonneg_right hs
    (by norm_num : (0 : ℝ) ≤ 2*(1001/1000))
  have hx4 : |x| ≤ 4:=by nlinarith [hx0,hx,hm]
  rw [Polynomial.eval_mul,Polynomial.eval_X,abs_mul]
  exact (mul_le_mul hx4 (mpInversePolynomial_uniform_derivative_eval_bound hγ hγ1 hx N)
    (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)).trans (by norm_num)

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `inverse_geometric_decay` -/

section

/-! INERT71. Literal protected ROOT inverse-response decay. Every
coefficient below the response order is annihilated before taking an
absolute value. The true finite-feature clean weight is retained. -/
open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInverse
open Quantitative MPForcedRecurrence

noncomputable def mpInverseResponseTail (γ : ℝ) (N q : ℕ) : ℝ[X] :=
  ∑k∈(Finset.range (N+1)).filter (fun k=>q≤ k),
    (-1 : ℝ[X])^k*mpOrthogonal γ k

private theorem inverseTerm_natDegree_le (γ : ℝ) (k : ℕ) :
    ((-1 : ℝ[X])^k*mpOrthogonal γ k).natDegree≤ k := by
  have hc : (-1 : ℝ[X])^k=C ((-1 : ℝ)^k) := by simp
  rw [hc,C_mul']
  exact (natDegree_smul_le _ _).trans (mpOrthogonal_natDegree_le γ k)

theorem mpInversePolynomial_natDegree_le (γ : ℝ) (N : ℕ) :
    (mpInversePolynomial γ N).natDegree≤ N := by
  unfold mpInversePolynomial
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (inverseTerm_natDegree_le γ k).trans (by
    have hh:=Finset.mem_range.mp hk
    omega)

theorem mpInverseResponseTail_natDegree_le (γ : ℝ) (N q : ℕ) :
    (mpInverseResponseTail γ N q).natDegree≤ N := by
  unfold mpInverseResponseTail
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (inverseTerm_natDegree_le γ k).trans (by
    have hh:=Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    omega)

theorem mpInverseResponseTail_coeff_eq (γ : ℝ) (N q n : ℕ) (hq : q≤ n) :
    (mpInverseResponseTail γ N q).coeff n=(mpInversePolynomial γ N).coeff n := by
  unfold mpInverseResponseTail mpInversePolynomial
  simp only [finsetSum_coeff]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : q≤ k
  · rw [ite_eq_left hk]
  · have hz : ((-1 : ℝ[X])^k*mpOrthogonal γ k).coeff n=0 :=
      coeff_eq_zero_of_natDegree_lt
        ((inverseTerm_natDegree_le γ k).trans_lt (by omega))
    simp only [ite_eq_right hk,hz]

private theorem inverseFunctional_eq_sum_of_degree_le
    (p : ℝ[X]) (F : PowerSeries ℝ) (N : ℕ) (hp : p.natDegree≤ N) :
    mpSeriesCoefficientFunctional p F=
      ∑n∈Finset.range (N+1),p.coeff n*PowerSeries.coeff n F := by
  unfold mpSeriesCoefficientFunctional
  apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hp 1))
  intro n _ hn
  have hd : p.natDegree< n := by
    have hh : ¬n< p.natDegree+1:=by simpa only [Finset.mem_range] using hn
    omega
  rw [coeff_eq_zero_of_natDegree_lt hd,zero_mul]

/-- The two independent true series T and G are arbitrary: the prefix
vanishes because the literal protected response contains X^q. -/
theorem mpInverseResponseTail_root_response (γ : ℝ) (N q : ℕ)
    (T G : PowerSeries ℝ) :
    mpSeriesCoefficientFunctional (mpInversePolynomial γ N)
      (T*(PowerSeries.X*G)^q)=
    mpSeriesCoefficientFunctional (mpInverseResponseTail γ N q)
      (T*(PowerSeries.X*G)^q) := by
  rw [inverseFunctional_eq_sum_of_degree_le _ _ N (mpInversePolynomial_natDegree_le γ N),
    inverseFunctional_eq_sum_of_degree_le _ _ N
      (mpInverseResponseTail_natDegree_le γ N q)]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : q≤ n
  · rw [mpInverseResponseTail_coeff_eq γ N q n hn]
  · have he : T*(PowerSeries.X*G)^q=PowerSeries.X^q*(T*G^q) := by
      rw [mul_pow]
      ring
    have hz : PowerSeries.coeff n (T*(PowerSeries.X*G)^q)=0 := by
      rw [he,PowerSeries.coeff_X_pow_mul',ite_eq_right hn]
    rw [hz,mul_zero,mul_zero]

private theorem finite_inverse_tail_decay (s : Finset ℕ) (q : ℕ)
    (hq : ∀k∈s,q≤ k) :
    (∑k∈s,(k+1 : ℝ)*(15/16 : ℝ)^k)≤961*(31/32 : ℝ)^q := by
  have hmass : (∑k∈s,(k+1 : ℝ)*(30/31 : ℝ)^k)≤961 := by
    have hh:=finite_damped_kernel_le (by norm_num : (0 : ℝ)≤30/31)
      (by norm_num : (30/31 : ℝ)<1) s
    norm_num at hh
    exact hh
  have hterm (k : ℕ) (hk : k∈s) :
      (k+1 : ℝ)*(15/16 : ℝ)^k≤
        (31/32 : ℝ)^q*((k+1 : ℝ)*(30/31 : ℝ)^k) := by
    have hqk:=hq k hk
    have ht : (31/32 : ℝ)^k≤(31/32 : ℝ)^q := by
      have he : k=q+(k-q) := by omega
      calc
        _=(31/32 : ℝ)^q*(31/32 : ℝ)^(k-q) := by rw [←pow_add,←he]
        _≤(31/32 : ℝ)^q*1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
        _=_:=mul_one _
    calc
      _=((k+1 : ℝ)*(30/31 : ℝ)^k)*(31/32 : ℝ)^k := by
        rw [mul_assoc,←mul_pow]
        norm_num
      _≤((k+1 : ℝ)*(30/31 : ℝ)^k)*(31/32 : ℝ)^q :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _=_:=by ring
  calc
    _≤∑k∈s,(31/32 : ℝ)^q*((k+1 : ℝ)*(30/31 : ℝ)^k) :=
      Finset.sum_le_sum hterm
    _=(31/32 : ℝ)^q*(∑k∈s,(k+1 : ℝ)*(30/31 : ℝ)^k) :=
      (Finset.mul_sum _ _ _).symm
    _≤(31/32 : ℝ)^q*961 :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _=_:=by ring

theorem mpInverseResponseTail_window_decay {γ x : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hx : |x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)) (N q : ℕ) :
    |(mpInverseResponseTail γ N q).eval x|≤961*(31/32 : ℝ)^q := by
  obtain ⟨hρ0,hρ1⟩:=mp_window_geometric_ratio hγ1
  have ht (k : ℕ) :
      |((-1 : ℝ[X])^k*mpOrthogonal γ k).eval x|≤
        (k+1 : ℝ)*(15/16 : ℝ)^k := by
    rw [eval_mul,eval_pow,eval_neg,eval_one,abs_mul,abs_pow,abs_neg,
      abs_one,one_pow,one_mul]
    have ho : |(mpOrthogonal γ k).eval x|≤
        (k+1 : ℝ)*(Real.sqrt γ*chebRatio (1001/1000 : ℝ))^k := by
      simpa only [Nat.cast_add,Nat.cast_one] using
        mpOrthogonal_eval_bound (by linarith : 0 < γ)
          (by norm_num : (1 : ℝ)≤1001/1000) hx k
    exact ho.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ1 k)
      (by positivity : (0 : ℝ)≤ k+1))
  unfold mpInverseResponseTail
  simp only [eval_finsetSum]
  calc
    _≤∑k∈(Finset.range (N+1)).filter (fun k=>q≤ k),
      |((-1 : ℝ[X])^k*mpOrthogonal γ k).eval x| :=
        Finset.abs_sum_le_sum_abs _ _
    _≤∑k∈(Finset.range (N+1)).filter (fun k=>q≤ k),
      (k+1 : ℝ)*(15/16 : ℝ)^k := Finset.sum_le_sum (fun k _=>ht k)
    _≤961*(31/32 : ℝ)^q := finite_inverse_tail_decay _ q
      (fun k hk=>(Finset.mem_filter.mp hk).2)

end EllipsoidFitting.Graph.MPInverse

namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

/-- This is the ROOT T*(XG)^q response of the original finite inverse,
with the physical clean weight a*gamma and no cutoff loss. -/
theorem gramLocalTreeWeightSeries_root_inverse_geometric_sq {d m : ℕ}
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (N q : ℕ) :
    (gramFiniteFeatureScale d*γ)^q*(mpSeriesCoefficientFunctional
      (mpInversePolynomial γ N)
      (gramLocalTreeWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^q))^2≤
      (961*(31/32 : ℝ)^q)^2 := by
  have hh:=gramLocalTreeWeightSeries_root_window_bessel hd hm hcal hγ hγ1
    (B:=961*(31/32 : ℝ)^q) (by positivity)
    (mpInverseResponseTail γ N q) {q}
    (fun x hx=>mpInverseResponseTail_window_decay hγ hγ1 hx N q)
  simp only [Finset.sum_singleton] at hh
  rw [←mpInverseResponseTail_root_response γ N q] at hh
  exact hh

theorem gramLocalTreeWeightSeries_root_inverse_geometric_abs {d m : ℕ}
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (N q : ℕ) :
    |(Real.sqrt (gramFiniteFeatureScale d*γ))^q*(mpSeriesCoefficientFunctional
      (mpInversePolynomial γ N)
      (gramLocalTreeWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^q))|≤
      961*(31/32 : ℝ)^q := by
  have hh:=gramLocalTreeWeightSeries_root_inverse_geometric_sq hd hm hcal hγ hγ1 N q
  rcases finite_mp_scale_parameters hd hγ hγ1 with ⟨ha,_,_,_,_⟩
  rw [←gramFiniteFeatureScale_eq_one_sub_inv (by omega : 1< d)] at ha
  have hW : 0≤ gramFiniteFeatureScale d*γ := mul_nonneg ha.le (by linarith)
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    _=(gramFiniteFeatureScale d*γ)^q*(mpSeriesCoefficientFunctional
        (mpInversePolynomial γ N)
        (gramLocalTreeWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^q))^2 := by
      rw [mul_pow,←pow_mul,Nat.mul_comm q 2,pow_mul,Real.sq_sqrt hW]
    _≤_:=hh

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `inverse_terminal_contraction` -/

section

/-! The actual protected-root inverse response, with both original
cutoffs arbitrary. Its own finite terminal size pays all prefactors;
no degree-dependent tensor multiplicity or coefficient oracle occurs. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteUniformAverage

theorem gramLocalTreeWeightSeries_root_inverse_geometric_contraction
    {d m : ℕ} (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E→ V) (base : V→ℕ) (L N : ℕ) :
    |(Real.sqrt (gramFiniteFeatureScale d*γ))^(∑v : V,base v)*
      (∑x : E→ Fin (L+1),(gramFiniteFeatureScale d*γ)^(∑a : E,(x a).val)*
        ∏v : V,mpSeriesCoefficientFunctional (mpInversePolynomial γ N)
          (gramLocalTreeWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^
            (incidentMode src tgt base v (fun a=>(x a).val))))| ≤
      (961 : ℝ)^Fintype.card V*17^Fintype.card E :=by
  have hW : 0≤ gramFiniteFeatureScale d*γ :=mul_nonneg
    (gramFiniteFeatureScale_pos (by omega : 1< d)).le (by linarith)
  exact root_geometric_contraction_thirty_one_thirty_two src tgt base
    (gramFiniteFeatureScale d*γ) hW
    (fun _ k=>mpSeriesCoefficientFunctional (mpInversePolynomial γ N)
      (gramLocalTreeWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^k))
    (fun _ k=>gramLocalTreeWeightSeries_root_inverse_geometric_abs hd hm hcal hγ hγ1 N k) L

theorem gramLocalTreeWeightSeries_root_inverse_terminal_size_bound
    {d m : ℕ} (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E→ V) (base : V→ℕ) (L N B : ℕ)
    (hbase : (∑v : V,base v)≤ B) (hV : Fintype.card V≤ B) (hE : Fintype.card E≤ B) :
    |∑x : E→ Fin (L+1),(gramFiniteFeatureScale d*γ)^(∑a : E,(x a).val)*
      ∏v : V,mpSeriesCoefficientFunctional (mpInversePolynomial γ N)
        (gramLocalTreeWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^
          (incidentMode src tgt base v (fun a=>(x a).val)))|≤(2 : ℝ)^(17*B) :=by
  rcases finite_mp_scale_parameters hd hγ hγ1 with ⟨ha,ha1,hdef,hν0,hν1⟩
  have he :=gramFiniteFeatureScale_eq_one_sub_inv (by omega : 1< d)
  rw [←he] at ha ha1 hdef hν0 hν1
  have hhalf : 1/2≤ gramFiniteFeatureScale d :=by linarith
  have hmul :=mul_le_mul hhalf hγ (by norm_num : (0 : ℝ)≤1/4) ha.le
  have hWlo : 1/8≤ gramFiniteFeatureScale d*γ :=by nlinarith only [hmul]
  exact root_geometric_contraction_unweighted_terminal_bound src tgt base
    (gramFiniteFeatureScale d*γ) hWlo
    (fun _ k=>mpSeriesCoefficientFunctional (mpInversePolynomial γ N)
      (gramLocalTreeWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^k))
    (fun _ k=>gramLocalTreeWeightSeries_root_inverse_geometric_abs hd hm hcal hγ hγ1 N k)
    L B hbase hV hE

end EllipsoidFitting.Graph.CompressedLiftGram

end
