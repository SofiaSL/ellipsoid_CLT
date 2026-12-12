import graph.gaussian.quadratic_radial_factor

open Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.GaussianPolynomialEnergy
open MvPolynomial GaussianMehler MPInsertion.GaussianIBP
open private oneRadius radius_homogeneous_moment from graph.gaussian.quadratic_radial_factor

/-- Exact off-diagonal conditional drift of a radial correction times its tested
rank-one matrix. The measured matrix may have arbitrary trace and antisymmetric part. -/
theorem radial_rank_one_mean {d : ℕ} (hd : 0< d) (A : Mat d) (i j : Fin d) (hij : i≠j) :
    (∫x : Fin d→ℝ, (x ⬝ᵥ x-1)*(x i*x j)*(x ⬝ᵥ (A *ᵥ x)) ∂gaussianPoint d) =
      4*((A i j+A j i)/(d:ℝ)^3) := by
  let x (k : Fin d) : SamplePoly d 1 := X (0,k)
  let q : SamplePoly d 1 := ∑a : Fin d,∑b : Fin d,C (A a b)*(x a*x b)
  let P := x i*x j*q
  have hQ : q.IsHomogeneous 2 := IsHomogeneous.sum _ _ _ (fun a _ =>
    IsHomogeneous.sum _ _ _ (fun b _ => ((isHomogeneous_X ℝ _).mul (isHomogeneous_X ℝ _)).C_mul _))
  have hP : P.IsHomogeneous 4 := ((isHomogeneous_X ℝ _).mul (isHomogeneous_X ℝ _)).mul hQ
  have hder (k : Fin d) : pderiv (0,k) q =
      (∑b : Fin d,C (A k b)*x b)+(∑a : Fin d,C (A a k)*x a) := by
    simp only [q,x,map_sum,pderiv_mul,pderiv_C,zero_mul,zero_add,pderiv_X,Pi.single_apply,
      Prod.mk.injEq,true_and,ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero,mul_add,
      Finset.sum_add_distrib,Finset.sum_ite_irrel,Finset.sum_const_zero,
      Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hD : pderiv (0,j) (pderiv (0,i) q)=C (A i j+A j i) := by
    rw [hder]
    simp [x,pderiv_mul,pderiv_X,Pi.single_apply]
  have hji : ((0,j):Fin 1×Fin d)≠(0,i) := fun h=>hij (Prod.mk.inj h).2.symm
  have hi := expectation_X_mul (0,i) (x j*q)
  rw [pderiv_mul,show pderiv (0,i) (x j)=0 from pderiv_X_of_ne hji,zero_mul,zero_add] at hi
  change expectation d 1 (x i*(x j*q))=((d:ℝ)⁻¹)*expectation d 1 (x j*pderiv (0,i) q) at hi
  rw [show expectation d 1 (x j*pderiv (0,i) q)=_ from expectation_X_mul (0,j) (pderiv (0,i) q),
    hD,expectation_C] at hi
  have h0 : expectation d 1 P=((d:ℝ)⁻¹)^2*(A i j+A j i) := by
    change expectation d 1 (x i*x j*q)=_
    rw [mul_assoc,hi];ring
  have hr := radius_homogeneous_moment hd P hP
  norm_num at hr
  have hR (v : Fin 1→ Fin d→ℝ) : eval (fun z=>v z.1 z.2) oneRadius=v 0 ⬝ᵥ v 0 := by
    simp only [oneRadius,map_sum,map_mul,eval_X,Fintype.sum_prod_type,Fin.sum_univ_one,dotProduct,pow_two]
  have hq (v : Fin 1→ Fin d→ℝ) : eval (fun z=>v z.1 z.2) q=v 0 ⬝ᵥ (A *ᵥ v 0) := by
    simp only [q,x,map_sum,map_mul,eval_C,eval_X,dotProduct,Matrix.mulVec,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by ring
  have he : expectation d 1 ((oneRadius-1)*P)=
      ∫v : Fin d→ℝ,(v ⬝ᵥ v-1)*(v i*v j)*(v ⬝ᵥ (A *ᵥ v)) ∂gaussianPoint d := by
    simp only [P, expectation, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [x,map_mul,map_sub,map_one,eval_X,hR,hq,←mul_assoc]
    exact (measurePreserving_funUnique (gaussianPoint d) (Fin 1)).integral_comp'
      (fun v : Fin d→ℝ=>(v ⬝ᵥ v-1)*v i*v j*(v ⬝ᵥ (A *ᵥ v)))
  rw [←he,sub_mul,one_mul,map_sub,h0]
  rw [h0] at hr
  have hd' : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  apply (mul_left_cancel₀ hd')
  rw [mul_sub,hr]
  field_simp
  ring

end EllipsoidFitting.Graph.GaussianPolynomialEnergy
