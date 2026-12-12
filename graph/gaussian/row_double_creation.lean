import graph.vertical.row.number

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy
variable {d m : ℕ}

/-- Double creation raises the Hermite degree in the tested row by exactly two. -/
theorem doubleCreationRow_selected_degree (r : Fin m) (K : PolyMat (Fin m × Fin d) d) (k : ℝ)
    (hK : ∀a b,rowNumberOperator r (K a b)=k • K a b) :
    rowNumberOperator r (doubleCreationRow r K)=(k+2) • doubleCreationRow r K := by
  have h (a b : Fin d) : rowNumberOperator r (gaussianCreation (r,a) (gaussianCreation (r,b) (K a b))) =
      (k+2) • gaussianCreation (r,a) (gaussianCreation (r,b) (K a b)) := by
    rw [show k+2=k+1+1 by ring]
    exact rowNumber_creation_eigenvector r a _ _ (rowNumber_creation_eigenvector r b _ _ (hK a b))
  simp only [doubleCreationRow,LinearMap.coe_mk,AddHom.coe_mk,rowNumberOperator_sum,h,Finset.smul_sum]

/-- The exact dimension and local degree factor for double creation of a matrix-valued
Gaussian polynomial. Exterior degrees play no part in the bound. -/
theorem doubleCreationRow_local_second (r : Fin m) (K : PolyMat (Fin m × Fin d) d) {k : ℝ} (hk : 0≤ k)
    (hK : ∀a b,rowNumberOperator r (K a b)=k • K a b) :
    expectation d m ((doubleCreationRow r K)^2) ≤
      ((k+2)*(k+1)) * ((d:ℝ)⁻¹)^2 * ∑a : Fin d,∑b : Fin d,expectation d m ((K a b)^2) := by
  let T := doubleCreationRow r K
  let D (a b : Fin d) := MvPolynomial.pderiv (r,b) (MvPolynomial.pderiv (r,a) T)
  let S := ∑a : Fin d,∑b : Fin d,expectation d m ((K a b)^2)
  let C := ∑a : Fin d,∑b : Fin d,expectation d m (K a b*D a b)
  let J := ∑a : Fin d,∑b : Fin d,expectation d m ((D a b)^2)
  let L := (k+2)*(k+1)
  have hp : 0< L := by dsimp only [L];positivity
  have hess : ((d:ℝ)⁻¹)^2*J=L*expectation d m (T^2) := by
    simpa only [show k+2-1=k+1 by ring] using
      row_hessian_energy r T (k+2) (doubleCreationRow_selected_degree r K k hK)
  have hadj : expectation d m (T^2)=((d:ℝ)⁻¹)^2*C := by
    simpa only [pow_two] using expectation_doubleCreationRow_mul r K T
  have hpos : 0≤ L^2*S-(2*L)*C+J := by
    have he (a b : Fin d) : (L • K a b-D a b)^2 =
        (L^2) • (K a b)^2-(2*L) • (K a b*D a b)+(D a b)^2 := by
      simp only [MvPolynomial.smul_eq_C_mul,map_ofNat,map_mul,map_pow];ring
    have h := Finset.sum_nonneg (s:=Finset.univ) (fun a _ => Finset.sum_nonneg (s:=Finset.univ)
      (fun b _=>expectation_square_nonneg (L • K a b-D a b)))
    simp only [he,map_add,map_sub,map_smul,smul_eq_mul,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,←Finset.mul_sum] at h
    exact h
  change expectation d m (T^2) ≤ L*((d:ℝ)⁻¹)^2*S
  apply (mul_le_mul_iff_right₀ hp).mp
  have hx := mul_nonneg (sq_nonneg ((d:ℝ)⁻¹)) hpos
  have hy := congrArg (fun z=> L*z) hadj
  nlinarith only [hx,hy,hess]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP
