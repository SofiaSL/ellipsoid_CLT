import roadmap.critical_mixed_leaf_covariance
import graph.vertical.tail_variance

open Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph ProperRecursion Quantitative
  RemainingScaffold.FreshQuadraticGate Cactus ChainEnergy
open private integral_pair_sum delta_poly from roadmap.critical_mixed_leaf_covariance

/-- The cost-weighted ordered mass controls the loss from one actual row deletion,
uniformly for an arbitrary signed family of proper derivation trees. -/
theorem tree_deletion_first_cost {d n : ℕ} (hd : 0< d) (r : Fin (n+1)) {γ : ℝ}
    (hg : 0≤γ) (hcal : ((n+1:ℕ):ℝ)/(d:ℝ)^2≤γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) :
    let D (v : Fin (n+1)→ Fin d→ℝ) := evaluate v f-evaluate (deleteRow r v) f
    ((n+1:ℕ):ℝ)*(∫v, frobInner (D v) (D v) ∂gaussianSample d (n+1)) ≤
      d*∑t∈f.support, (t.cost:ℝ)*(γ^t.cost*(f t)^2) := by
  intro D
  let X := fun (t : DerivationTree) (v : Fin (n+1)→ Fin d→ℝ) =>
    (encode t).toShape.matrix v-(encode t).toShape.matrix (deleteRow r v)
  let M := ((n+1:ℕ):ℝ)
  let C (t u : DerivationTree) := covarianceKernel (encode t).toShape (encode u).toShape d (n+1)
  let J (t u : DerivationTree) := M*∫v, frobInner (X t v) (X u v) ∂gaussianSample d (n+1)
  have hj (t u) : J t u=((d:ℝ)*(t.cost:ℝ))*C t u := by
    have he := deleted_shape_cross (d:=d) r (encode t).toShape (encode u).toShape
      (encode_index_le_two t) (encode_index_le_two u) (encode_square_not_isolated t)
      (encode_circle_not_isolated t) (encode_square_not_isolated u) (encode_circle_not_isolated u)
    simp only [FramedShape.toShape_squares,encode_squares] at he
    change M*(∫v,frobInner (X t v) (X u v) ∂gaussianSample d (n+1))=_ at he
    change M*(∫v,frobInner (X t v) (X u v) ∂gaussianSample d (n+1))=_
    rw [he]
    dsimp only [C,covarianceKernel]
    field_simp [Nat.cast_ne_zero.mpr hd.ne']
  have hnon (t u) : 0≤ J t u := by
    rw [hj]
    apply mul_nonneg (by positivity)
    exact covarianceKernel_nonneg _ _ (encode_index_le_two t) (encode_index_le_two u)
      (encode_square_not_isolated t) (encode_circle_not_isolated t)
      (encode_square_not_isolated u) (encode_circle_not_isolated u) _ _
  have hsym (t u) : J t u=J u t := by
    simp only [J,frobInner_comm (X t _) (X u _)]
  have hrow (t) : ∑u∈f.support,J t u≤((d:ℝ)*(t.cost:ℝ))*γ^t.cost := by
    simp only [hj,←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact covarianceKernel_encode_row_le f.support id t d (n+1) hd hg hcal (proper_finset_iso_row_bound t _ hf)
  have hX (t) (i j : Fin d) : IsPolyFn fun v => X t v i j :=
    delta_poly r (BipartiteShape.matrix_isPolyFn _ i j) (BipartiteShape.matrix_isPolyFn _ i j)
  have hD (v) : D v=∑t∈f.support,f t • X t v := by
    ext i j
    simp only [D,Matrix.sub_apply,evaluate_entry,X,Matrix.sum_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
      mul_sub,Finset.sum_sub_distrib]
  simp_rw [hD]
  rw [integral_pair_sum _ _ _ _ _ _ hX hX]
  calc
    _ = ∑t∈f.support, ∑u∈f.support, f t*f u*J t u := by
      simp only [J,M,Finset.mul_sum,mul_left_comm,mul_assoc]
    _ ≤ ∑t∈f.support,(f t)^2*∑u∈f.support,J t u :=
      sum_mul_kernel_le _ _ J (fun t _ u _=>hnon t u) (fun t _ u _=>hsym t u)
    _ ≤ ∑t∈f.support,(f t)^2*(((d:ℝ)*(t.cost:ℝ))*γ^t.cost) :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hrow t) (sq_nonneg _)
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

end EllipsoidFitting.Roadmap.VerticalPolynomial
