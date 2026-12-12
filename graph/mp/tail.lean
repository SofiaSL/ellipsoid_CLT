import graph.mp.orthogonal_window_criterion
import graph.finite.mp.even_cyclic_detector_bound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import graph.mp.series_coefficient_support

/-!
# Tail

This module collects the following parts, each in its own section:

- `tail_orthogonality`: The independent gap uses the MP tail, whose positive functional is X times the MP functional. Its orthogonal polynomials are the genuine constant-diagonal propagators, rather than the exceptional-root
- `tail_bessel`: Exact Parseval and Bessel identities for the actual independent-gap MP tail. No absolute value is taken before the polynomial is summed.
- `tail_coefficient_bessel`: Ordinary signed coefficient responses of the true independent-gap MP tail satisfy exact Favard/Bessel bounds. The exceptional MP root and the constant-diagonal tail are related explicitly, never ident
-/

/-! ## `tail_orthogonality` -/

section

/-! The independent gap uses the MP tail, whose positive functional is
X times the MP functional. Its orthogonal polynomials are the genuine
constant-diagonal propagators, rather than the exceptional-root monics. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

noncomputable def mpTailMomentFunctional (γ : ℝ) : ℝ[X] →ₗ[ℝ] ℝ:=
  (mpMomentFunctional γ).comp (LinearMap.mulLeft ℝ X)

@[simp] theorem mpTailMomentFunctional_apply (γ : ℝ) (p : ℝ[X]) :
    mpTailMomentFunctional γ p=mpMomentFunctional γ (X*p):=rfl

 theorem X_mul_mpOrthogonal (γ : ℝ) (n : ℕ) :
    X*mpOrthogonal γ n=mpMonicOrthogonal γ (n+1)+mpMonicOrthogonal γ n:=by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [mpOrthogonal_one,mpMonicOrthogonal_add_two γ 0]
    simp only [Nat.zero_add,mpMonicOrthogonal_one,mpMonicOrthogonal_zero,mul_one,map_add,map_one]
    ring
  | more n ih0 ih1 =>
    calc
      _=(X-C (1+γ))*(X*mpOrthogonal γ (n+1))-C γ*(X*mpOrthogonal γ n):=by
        rw [mpOrthogonal_add_two];ring
      _=(X-C (1+γ))*(mpMonicOrthogonal γ (n+2)+mpMonicOrthogonal γ (n+1))-
          C γ*(mpMonicOrthogonal γ (n+1)+mpMonicOrthogonal γ n):=by rw [ih1,ih0]
      _=mpMonicOrthogonal γ ((n+2)+1)+mpMonicOrthogonal γ (n+2):=by
        rw [show n+2+1=(n+1)+2 by omega,mpMonicOrthogonal_add_two γ (n+1),
          mpMonicOrthogonal_add_two γ n]
        ring

@[simp] theorem mpTailMomentFunctional_propagator (γ : ℝ) (n : ℕ) :
    mpTailMomentFunctional γ (mpOrthogonal γ n)=if n=0 then 1 else 0:=by
  rw [mpTailMomentFunctional_apply,X_mul_mpOrthogonal,map_add,
    mpMomentFunctional_basis,mpMomentFunctional_basis]
  cases n <;> simp

 theorem mpTailMomentFunctional_C_mul (γ a : ℝ) (p : ℝ[X]) :
    mpTailMomentFunctional γ (C a*p)=a*mpTailMomentFunctional γ p:=by
  rw [←smul_eq_C_mul,map_smul,smul_eq_mul]

noncomputable def mpTailBasisProductMoment (γ : ℝ) (n m : ℕ) : ℝ:=
  mpTailMomentFunctional γ (mpOrthogonal γ n*mpOrthogonal γ m)

 theorem mpTailBasisProductMoment_comm (γ : ℝ) (n m : ℕ) :
    mpTailBasisProductMoment γ n m=mpTailBasisProductMoment γ m n:=by
  simp only [mpTailBasisProductMoment,mul_comm]

@[simp] theorem mpTailBasisProductMoment_zero (γ : ℝ) (m : ℕ) :
    mpTailBasisProductMoment γ 0 m=if m=0 then 1 else 0:=by
  simp only [mpTailBasisProductMoment,mpOrthogonal_zero,one_mul,mpTailMomentFunctional_propagator]

 theorem mpTailBasisProductMoment_one_succ (γ : ℝ) (m : ℕ) :
    mpTailBasisProductMoment γ 1 (m+1)=if m=0 then γ else 0:=by
  have hid : mpOrthogonal γ 1*mpOrthogonal γ (m+1)=
      mpOrthogonal γ (m+2)+C γ*mpOrthogonal γ m:=by
    rw [mpOrthogonal_one,mpOrthogonal_add_two];ring
  rw [mpTailBasisProductMoment,hid,map_add,mpTailMomentFunctional_C_mul,
    mpTailMomentFunctional_propagator,mpTailMomentFunctional_propagator]
  by_cases hm : m=0 <;> simp [hm]

 theorem mpTailBasisProductMoment_rec (γ : ℝ) (n m : ℕ) :
    mpTailBasisProductMoment γ (n+2) (m+1)=
      mpTailBasisProductMoment γ (n+1) (m+2)+γ*mpTailBasisProductMoment γ (n+1) m-
        γ*mpTailBasisProductMoment γ n (m+1):=by
  have hid : mpOrthogonal γ (n+2)*mpOrthogonal γ (m+1)=
      mpOrthogonal γ (n+1)*mpOrthogonal γ (m+2)+
        C γ*(mpOrthogonal γ (n+1)*mpOrthogonal γ m)-
        C γ*(mpOrthogonal γ n*mpOrthogonal γ (m+1)):=by
    rw [mpOrthogonal_add_two γ n,mpOrthogonal_add_two γ m];ring
  simp only [mpTailBasisProductMoment,hid,map_sub,map_add,mpTailMomentFunctional_C_mul]

 theorem mpTailMomentFunctional_propagator_product (γ : ℝ) (n m : ℕ) :
    mpTailMomentFunctional γ (mpOrthogonal γ n*mpOrthogonal γ m)=
      if n=m then γ^n else 0:=by
  change mpTailBasisProductMoment γ n m=_
  induction n using Nat.twoStepInduction generalizing m with
  | zero => simp only [mpTailBasisProductMoment_zero,pow_zero];split_ifs <;> simp_all
  | one =>
    cases m with
    | zero => rw [mpTailBasisProductMoment_comm,mpTailBasisProductMoment_zero];simp
    | succ m => rw [mpTailBasisProductMoment_one_succ];split_ifs <;> simp_all
  | more n ih0 ih1 =>
    cases m with
    | zero => rw [mpTailBasisProductMoment_comm,mpTailBasisProductMoment_zero];simp
    | succ m =>
      rw [mpTailBasisProductMoment_rec,ih1,ih1,ih0]
      split_ifs <;> (try omega) <;> simp_all [pow_succ] <;> ring

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `tail_bessel` -/

section

/-! Exact Parseval and Bessel identities for the actual independent-gap
MP tail. No absolute value is taken before the polynomial is summed. -/
open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInverse

noncomputable def mpTailSequence (γ : ℝ) : Polynomial.Sequence ℝ where
  elems' := mpOrthogonal γ
  degree_eq' n := by
    have h:=mpOrthogonal_isMonicOfDegree γ n
    rw [Polynomial.degree_eq_natDegree h.monic.ne_zero,h.natDegree_eq]

noncomputable def mpTailBasis (γ : ℝ) : Module.Basis ℕ ℝ ℝ[X]:=
  (mpTailSequence γ).basis (fun n=>by
    change IsUnit (mpOrthogonal γ n).leadingCoeff
    rw [(mpOrthogonal_isMonicOfDegree γ n).leadingCoeff_eq]
    exact isUnit_one)

@[simp] theorem mpTailBasis_apply (γ : ℝ) (n : ℕ) :
    mpTailBasis γ n=mpOrthogonal γ n:=by
  exact Polynomial.Sequence.basis_eq_self _ _ _

 theorem mpTailBasis_expansion (γ : ℝ) (p : ℝ[X]) :
    (∑i ∈ ((mpTailBasis γ).repr p).support,
      C ((mpTailBasis γ).repr p i)*mpOrthogonal γ i)=p:=by
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_C_mul,mpTailBasis_apply]
    using (mpTailBasis γ).linearCombination_repr p

 theorem mpTailMomentFunctional_propagator_coefficient (γ : ℝ) (p : ℝ[X]) (n : ℕ) :
    mpTailMomentFunctional γ (p*mpOrthogonal γ n)=
      ((mpTailBasis γ).repr p n)*γ^n:=by
  let c:=(mpTailBasis γ).repr p
  have hp:=mpTailBasis_expansion γ p
  calc
    _=mpTailMomentFunctional γ ((∑i ∈ c.support,C (c i)*mpOrthogonal γ i)*mpOrthogonal γ n):=
      congrArg (fun q : ℝ[X]=>mpTailMomentFunctional γ (q*mpOrthogonal γ n)) hp.symm
    _=∑i ∈ c.support,c i*(if i=n then γ^i else 0):=by
      simp only [Finset.sum_mul,map_sum,mul_assoc,mpTailMomentFunctional_C_mul,mpTailMomentFunctional_propagator_product]
    _=c n*γ^n:=by
      rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hin
        simp [hin]
      · intro hn
        have hc : c n=0:=Finsupp.notMem_support_iff.mp hn
        rw [hc,zero_mul]
    _=_:=rfl

 theorem mpTailMomentFunctional_square_parseval (γ : ℝ) (p : ℝ[X]) :
    mpTailMomentFunctional γ (p^2)=
      ∑i ∈ ((mpTailBasis γ).repr p).support,
        (((mpTailBasis γ).repr p i)^2)*γ^i:=by
  let c:=(mpTailBasis γ).repr p
  have hp:=mpTailBasis_expansion γ p
  calc
    _=mpTailMomentFunctional γ ((∑i ∈ c.support,C (c i)*mpOrthogonal γ i)*p):=by
      rw [pow_two]
      exact congrArg (fun q : ℝ[X]=>mpTailMomentFunctional γ (q*p)) hp.symm
    _=∑i ∈ c.support,c i*mpTailMomentFunctional γ (mpOrthogonal γ i*p):=by
      simp only [Finset.sum_mul,map_sum,mul_assoc,mpTailMomentFunctional_C_mul]
    _=∑i ∈ c.support,(c i)^2*γ^i:=by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm (mpOrthogonal γ i),mpTailMomentFunctional_propagator_coefficient]
      change c i*(c i*γ^i)=c i^2*γ^i
      ring
    _=_:=rfl

 theorem mpTailMomentFunctional_square_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (p : ℝ[X]) :
    0 ≤ mpTailMomentFunctional γ (p^2):=by
  rw [mpTailMomentFunctional_square_parseval]
  exact Finset.sum_nonneg (fun i _=>mul_nonneg (sq_nonneg _) (pow_nonneg hγ i))

 theorem mpTailMomentFunctional_propagator_bessel {γ : ℝ} (hγ : 0 < γ) (p : ℝ[X]) (S : Finset ℕ) :
    (∑i ∈ S,(mpTailMomentFunctional γ (p*mpOrthogonal γ i))^2/γ^i) ≤
      mpTailMomentFunctional γ (p^2):=by
  let c:=(mpTailBasis γ).repr p
  have hterm (i : ℕ) : (mpTailMomentFunctional γ (p*mpOrthogonal γ i))^2/γ^i=
      (c i)^2*γ^i:=by
    rw [mpTailMomentFunctional_propagator_coefficient,mul_pow]
    change (c i)^2*(γ^i)^2/γ^i=(c i)^2*γ^i
    field_simp [(pow_pos hγ i).ne']
  simp_rw [hterm]
  rw [mpTailMomentFunctional_square_parseval]
  change (∑i ∈ S,(c i)^2*γ^i) ≤∑i ∈ c.support,(c i)^2*γ^i
  calc
    _≤∑i ∈ S ∪ c.support,(c i)^2*γ^i:=by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro i _ _
      exact mul_nonneg (sq_nonneg _) (pow_nonneg hγ.le i)
    _=∑i ∈ c.support,(c i)^2*γ^i:=by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi,zero_pow (by norm_num : (2 : ℕ)≠0),zero_mul]

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `tail_coefficient_bessel` -/

section

/-! Ordinary signed coefficient responses of the true independent-gap
MP tail satisfy exact Favard/Bessel bounds. The exceptional MP root and
the constant-diagonal tail are related explicitly, never identified. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

 theorem mpSeriesCoefficientFunctional_add (p : ℝ[X]) (A B : PowerSeries ℝ) :
    mpSeriesCoefficientFunctional p (A+B)=
      mpSeriesCoefficientFunctional p A+mpSeriesCoefficientFunctional p B:=by
  unfold mpSeriesCoefficientFunctional
  simp only [map_add,mul_add,Finset.sum_add_distrib]

 theorem mpSeriesCoefficientFunctional_tail_propagator {γ : ℝ} {M : ℕ → ℝ}
    (hM : IsMPMomentRecurrence γ M) (p : ℝ[X]) (j : ℕ) :
    γ^j*mpSeriesCoefficientFunctional p (mpRecurrenceTailSeries M*(mpCoreTreeSeries M)^j)=
      mpTailMomentFunctional γ (p*mpOrthogonal γ j):=by
  have he : PowerSeries.C (γ^j)*(mpRecurrenceTailSeries M*(mpCoreTreeSeries M)^j)=
      mpJacobiSeries γ M j+mpJacobiSeries γ M (j+1):=by
    calc
      _=PowerSeries.C (γ^j)*(mpRecurrenceSeries M*
          (1+PowerSeries.C γ*mpCoreTreeSeries M)*(mpCoreTreeSeries M)^j):=by
        rw [mpRecurrenceTailSeries_eq_root_mul_core hM]
      _=_:=by
        simp only [mpJacobiSeries,mpCoreTreeSeries,mul_pow,pow_succ,map_mul]
        ring
  rw [←mpSeriesCoefficientFunctional_C_mul,he,mpSeriesCoefficientFunctional_add,
    mpSeriesCoefficientFunctional_jacobi hM,mpSeriesCoefficientFunctional_jacobi hM]
  change _=mpMomentFunctional γ (X*(p*mpOrthogonal γ j))
  rw [show X*(p*mpOrthogonal γ j)=p*(X*mpOrthogonal γ j) by ring,
    X_mul_mpOrthogonal,mul_add,map_add]
  ring

 theorem mpSeriesCoefficientFunctional_tail_bessel {γ : ℝ} {M : ℕ → ℝ}
    (hγ : 0<γ) (hM : IsMPMomentRecurrence γ M) (p : ℝ[X]) (S : Finset ℕ) :
    (∑j∈S,γ^j*(mpSeriesCoefficientFunctional p
      (mpRecurrenceTailSeries M*(mpCoreTreeSeries M)^j))^2)≤
        mpTailMomentFunctional γ (p^2):=by
  have hterm (j : ℕ) :
      γ^j*(mpSeriesCoefficientFunctional p (mpRecurrenceTailSeries M*(mpCoreTreeSeries M)^j))^2=
        (mpTailMomentFunctional γ (p*mpOrthogonal γ j))^2/γ^j:=by
    rw [←mpSeriesCoefficientFunctional_tail_propagator hM p j,mul_pow]
    field_simp [(pow_pos hγ j).ne']
  simp_rw [hterm]
  exact mpTailMomentFunctional_propagator_bessel hγ p S

 theorem mpSeriesCoefficientFunctional_tail_mode_sq_le {γ : ℝ} {M : ℕ → ℝ}
    (hγ : 0<γ) (hM : IsMPMomentRecurrence γ M) (p : ℝ[X]) (j : ℕ) :
    γ^j*(mpSeriesCoefficientFunctional p
      (mpRecurrenceTailSeries M*(mpCoreTreeSeries M)^j))^2≤
        mpTailMomentFunctional γ (p^2):=by
  simpa only [Finset.sum_singleton] using mpSeriesCoefficientFunctional_tail_bessel hγ hM p {j}

end EllipsoidFitting.Graph.MPInverse

end
