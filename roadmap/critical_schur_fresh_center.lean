import proof.vertical.initial_used_column
import graph.vertical.fresh.coordinate

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph GaussianPolynomialEnergy GaussianMehler MPInsertion.GaussianIBP
  RemainingScaffold.InitialUsedColumn

/-- The zero, two and four creation orders in the actual fresh row.
The zero-order term retains both orientations of an arbitrary zero-diagonal
source. Each of the other terms is centered conditionally on its exterior. -/
theorem fresh_row_exact_center {m d : ℕ} (r : Fin m) (i j : Fin d) (hij : i≠j)
    (A : PolyMat (Fin m × Fin d) d) (hdiag : ∀k, A k k=0)
    (hf : ∀a k l,MvPolynomial.pderiv (r,a) (A k l)=0) :
    let x (k : Fin d) := (MvPolynomial.X (r,k) : SamplePoly d m)
    let v : SamplePoly d m := MvPolynomial.C ((d:ℝ)⁻¹)
    let t (a b : Fin d) (P : SamplePoly d m) := creationOperator d (r,a) (creationOperator d (r,b) P)
    x i*x j*(∑k : Fin d,∑l : Fin d,x k*x l*A k l)-v^2*(A i j+A j i) =
      (∑k : Fin d,∑l : Fin d,t i j (t k l (A k l)))+
      v*((∑k : Fin d,t j k (A i k))+(∑k : Fin d,t j k (A k i))+
        (∑k : Fin d,t i k (A j k))+(∑k : Fin d,t i k (A k j))) := by
  intro x v t
  have hw (k l : Fin d) : t i j (t k l (A k l))=
      fourthWickExpression v x i j k l*A k l := by
    change creationOperator d _ (creationOperator d _ (creationOperator d _ (creationOperator d _ _)))=_
    rw [fourth_creation_mul_of_fresh d _ _ _ _ _ (hf i k l) (hf j k l) (hf k k l) (hf l k l)]
    rw [fourthWickPolynomial_injective d (fun k : Fin d=>(r,k)) (fun _ _ h=>Prod.mk.inj h |>.2)]
  have htwo (a : Fin d) (M : Fin d→ SamplePoly d m)
      (hz : ∀u k,MvPolynomial.pderiv (r,u) (M k)=0) :
      (∑k : Fin d,t a k (M k))=x a*(∑k : Fin d,x k*M k)-v*M a := by
    simp only [t,two_creation_mul_fresh r _ _ _ (hz _ _) (hz _ _),coordinateDelta,
      Prod.mk.injEq,true_and,sub_mul,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,x,v,Finset.mul_sum,mul_assoc]
  have ht : A.trace=0 := by simp only [Matrix.trace,Matrix.diag,hdiag,Finset.sum_const_zero]
  simp_rw [hw]
  rw [fourthWickExpression_contract v x A i j hij,ht,mul_zero,add_zero,
    htwo j (A i) (fun a k=>hf a i k),htwo j (fun k=>A k i) (fun a k=>hf a k i),
    htwo i (A j) (fun a k=>hf a j k),htwo i (fun k=>A k j) (fun a k=>hf a k j)]
  ring

end EllipsoidFitting.Roadmap.VerticalPolynomial
