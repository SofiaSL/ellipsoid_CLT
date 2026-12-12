import graph.vertical.row.number

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GaussianPolynomialEnergy
open MPInsertion.GaussianIBP
variable {d m : ℕ}

/-- Summing over a marked row pays at most total chaos order divided by
the local order of the mark. This remains uniform in the number of rows.
No independence among the marked polynomials is assumed. -/
theorem marked_row_sum_second {k n : ℝ} (hk : 0< k) (hn : 0< n) (P : Fin m→ SamplePoly d m)
    (hlocal : ∀r,rowNumberOperator r (P r)=k • P r)
    (hglobal : numberOperator (∑r,P r)=n • (∑r,P r)) :
    k*expectation d m ((∑r,P r)^2) ≤ n*∑r,expectation d m ((P r)^2) := by
  let T := ∑r,P r
  let X (r : Fin m) (a : Fin d) := MvPolynomial.pderiv (r,a) (P r)
  let Y (r : Fin m) (a : Fin d) := MvPolynomial.pderiv (r,a) T
  let v := (d:ℝ)⁻¹
  let S := ∑r,expectation d m ((P r)^2)
  let E := expectation d m (T^2)
  have hxx : v*∑r,∑a,expectation d m ((X r a)^2)=k*S := by
    dsimp only [v,S]
    rw [Finset.mul_sum]
    simp only [X,row_gradient_energy _ _ k (hlocal _),←Finset.mul_sum]
  have hyy : v*∑r,∑a,expectation d m ((Y r a)^2)=n*E := by
    simpa only [Fintype.sum_prod_type] using gradient_energy_of_number_eigenvector T n hglobal
  have hxy (r) : v*∑a,expectation d m (Y r a*X r a)=k*expectation d m (T*P r) := by
    have hh := expectation_mul_rowNumber r T (P r)
    rw [hlocal r,mul_smul_comm,map_smul,smul_eq_mul] at hh
    exact hh.symm
  have hxy' : v*∑r,∑a,expectation d m (Y r a*X r a)=k*E := by
    rw [Finset.mul_sum];simp_rw [hxy]
    rw [←Finset.mul_sum,←map_sum,←Finset.mul_sum]
    simp only [E,T,sq]
  have he (r a) : (n • X r a-k • Y r a)^2=
      (n^2) • (X r a)^2-(2*n*k) • (Y r a*X r a)+(k^2) • (Y r a)^2 := by
    simp only [MvPolynomial.smul_eq_C_mul,map_pow,map_mul,map_ofNat];ring
  have hs : 0≤ v*∑r,∑a,expectation d m ((n • X r a-k • Y r a)^2) :=
    mul_nonneg (by dsimp only [v];positivity) (Finset.sum_nonneg fun r _ =>
      Finset.sum_nonneg fun a _ => expectation_square_nonneg _)
  simp only [he,map_add,map_sub,map_smul,smul_eq_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum] at hs
  change k*E ≤ n*S
  have hn' := mul_pos hn hk
  apply (mul_le_mul_iff_right₀ hn').mp
  have hx := congrArg (fun z=>n^2*z) hxx
  have hy := congrArg (fun z=>k^2*z) hyy
  have hz := congrArg (fun z=>(2*n*k)*z) hxy'
  nlinarith only [hs,hx,hy,hz]

end EllipsoidFitting.Graph.GaussianPolynomialEnergy
