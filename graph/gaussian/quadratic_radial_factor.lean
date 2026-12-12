import graph.gaussian.chaos_fourth_moment
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GaussianPolynomialEnergy
open GaussianMehler MvPolynomial
variable {d : ℕ}

/-- Squared radius in the joint-polynomial representation of a single physical row. -/
private noncomputable def oneRadius : SamplePoly d 1 := ∑i : Fin 1 × Fin d, (X i)^2

private theorem radius_homogeneous :
    (oneRadius (d:=d)).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 2

private theorem radius_homogeneous_moment (hd : 0< d) {k : ℕ} (P : SamplePoly d 1) (hP : P.IsHomogeneous k) :
    (d:ℝ)*expectation d 1 (oneRadius*P)=((d:ℝ)+(k:ℝ))*expectation d 1 P := by
  have h (i : Fin 1 × Fin d) : (d:ℝ)*expectation d 1 ((X i)^2*P)=
      expectation d 1 P+expectation d 1 (X i*pderiv i P) := by
    have h := expectation_X_mul i (X i*P)
    rw [pderiv_mul,pderiv_X_self,one_mul,map_add] at h
    rw [sq,mul_assoc]
    have hd' : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp [hd'] at h
    linarith only [h]
  have he := congrArg (expectation d 1) hP.sum_X_mul_pderiv
  simp only [map_sum,←nsmul_eq_mul,map_nsmul] at he
  simp only [nsmul_eq_mul] at he
  simp only [oneRadius,Finset.sum_mul,map_sum,Finset.mul_sum,h,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,one_mul,nsmul_eq_mul,he]
  ring

/-- Exact radial factor for a quadratic measurement squared, with no dimensional
or matrix-operator loss beyond the chi-square radial fluctuation. -/
theorem quadratic_radial_factor (hd : 0< d) (A : Mat d) :
    (d:ℝ)^2*(∫x : Fin d→ℝ, ((x ⬝ᵥ x-1)*(x ⬝ᵥ (A *ᵥ x)))^2 ∂gaussianPoint d) =
      (2*(d:ℝ)+24)*(∫x : Fin d→ℝ, (x ⬝ᵥ (A *ᵥ x))^2 ∂gaussianPoint d) := by
  let Q : SamplePoly d 1 := ∑i : Fin d,∑j : Fin d,C (A i j)*(X (0,i)*X (0,j))
  let P := Q^2
  let R := oneRadius (d:=d)
  have hQ : Q.IsHomogeneous 2 := IsHomogeneous.sum _ _ _ (fun i _ =>
    IsHomogeneous.sum _ _ _ (fun j _ => ((isHomogeneous_X ℝ _).mul (isHomogeneous_X ℝ _)).C_mul _))
  have hP : P.IsHomogeneous 4 := hQ.pow 2
  have h1 := radius_homogeneous_moment hd P hP
  have h2 := radius_homogeneous_moment hd (R*P) (radius_homogeneous.mul hP)
  have hR (x : Fin 1→ Fin d→ℝ) : eval (fun q => x q.1 q.2) R=x 0 ⬝ᵥ x 0 := by
    simp only [R,oneRadius,map_sum,map_mul,map_pow,eval_X,Fintype.sum_prod_type,Fin.sum_univ_one,dotProduct,pow_two]
  have hX (x : Fin 1→ Fin d→ℝ) : eval (fun q => x q.1 q.2) Q = x 0 ⬝ᵥ (A *ᵥ x 0) := by
    simp only [Q,map_sum,map_mul,eval_C,eval_X,dotProduct,Matrix.mulVec,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hquad : expectation d 1 P=∫x : Fin d→ℝ,(x ⬝ᵥ (A *ᵥ x))^2 ∂gaussianPoint d := by
    simp only [P, expectation, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_pow,hX]
    exact (measurePreserving_funUnique (gaussianPoint d) (Fin 1)).integral_comp' (fun x : Fin d→ℝ => (x ⬝ᵥ (A *ᵥ x))^2)
  have htw : expectation d 1 ((R-1)^2*P)=∫x : Fin d→ℝ,((x ⬝ᵥ x-1)*(x ⬝ᵥ (A *ᵥ x)))^2 ∂gaussianPoint d := by
    simp only [P, expectation, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_mul,map_pow,map_sub,map_one,hR,hX,mul_pow]
    exact (measurePreserving_funUnique (gaussianPoint d) (Fin 1)).integral_comp' (fun x : Fin d→ℝ => (x ⬝ᵥ x-1)^2*(x ⬝ᵥ (A *ᵥ x))^2)
  have he : (R-1)^2*P=R*(R*P)-(R*P+R*P)+P := by ring
  rw [←htw,←hquad,he,map_add,map_sub,map_add]
  change (d:ℝ)*expectation d 1 (R*P)=_ at h1
  change (d:ℝ)*expectation d 1 (R*(R*P))=_ at h2
  norm_num at h1 h2
  linear_combination (d:ℝ)*h2+(6-(d:ℝ))*h1

end EllipsoidFitting.Graph.GaussianPolynomialEnergy
