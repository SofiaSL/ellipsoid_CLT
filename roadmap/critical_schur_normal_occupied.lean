import graph.vertical.used.boundary
import graph.vertical.normal.occupied
import roadmap.critical_row_physical

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion GaussianPolynomialEnergy GaussianGraphEnergy
  MPInsertion.GaussianIBP VerticalLongNormalOccupied RemainingScaffold.FreshQuadraticGate FreshBoundaryUsedRows
open private sum_avoid_row from roadmap.critical_row_physical
open private occupied_shape_entry from graph.vertical.used.boundary

private theorem evaluated_occupied_shape {d n : ℕ} (τ : FramedShape) (r : Fin (n+1))
    (v : Fin (n+1)→ Fin d→ℝ) (a b : Fin d) :
    MvPolynomial.eval (fun q => v q.1 q.2) (occupiedSourceMatrixPolynomial τ r a b) =
      τ.toShape.matrix v a b - τ.toShape.matrix (deleteRow r v) a b := by
  let F (s : Fin τ.squares ↪ Fin (n+1)) := ∑ c : Fin (τ.interior+2) ↪ Fin d,
    if c τ.toShape.left=a ∧ c τ.toShape.right=b then τ.toShape.labelingWeight v s c else 0
  have hdel : τ.toShape.matrix (deleteRow r v) a b =
      ∑s∈Finset.univ.filter (fun s : Fin τ.squares ↪ Fin (n+1) => r∉Set.range s), F s := sum_avoid_row r F
  change evalPolyMatrix (fun q => v q.1 q.2) (occupiedSourceMatrixPolynomial τ r) a b = _
  rw [occupied_shape_entry,hdel,Finset.sum_filter]
  change (∑s : Fin τ.squares ↪ Fin (n+1),if r∈Set.range s then F s else 0) = (∑s,F s)-∑s : Fin τ.squares ↪ Fin (n+1),if r∉Set.range s then F s else 0
  rw [←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by by_cases hs : r∈Set.range s <;> simp [hs]

/-- For an arbitrary signed four-Hermite source, its actual normal-occupied weight
is controlled by the deletion of that row, at the sharp d⁻² squared-norm scale. -/
theorem normal_occupied_weight_deletion_second {d n : ℕ} (r : Fin (n+1)) (H : FramedCombination)
    (hH : ∀τ∈H.support, τ.DegreeFourRows) :
    let Δ (v : Fin (n+1)→ Fin d→ℝ) := evaluateFramed v H-evaluateFramed (deleteRow r v) H
    (∫v, (signedNormalOccupiedSampleWeight H v r)^2 ∂gaussianSample d (n+1)) ≤
      30*((d:ℝ)⁻¹)^2*(∫v, frobInner (Δ v) (Δ v) ∂gaussianSample d (n+1)) := by
  intro Δ
  let K : PolyMat (Fin (n+1) × Fin d) d := ∑τ∈H.support,H τ • occupiedSourceMatrixPolynomial τ r
  have hN : rowNumberPolyMatrix r K = (4:ℝ) • K := by
    simp only [K,map_sum,map_smul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro τ hτ
    rw [rowNumber_occupiedSourceMatrix τ (hH τ hτ),smul_comm]
  have heig (a b : Fin d) : rowNumberOperator r (K a b)=(4:ℝ) • K a b := congrArg (fun M : PolyMat _ d => M a b) hN
  have hC : doubleCreationRow r K=signedNormalOccupiedPolynomial H r := by
    simp only [K,map_sum,map_smul,doubleCreationRow_occupied,signedNormalOccupiedPolynomial]
  have hEv (v : Fin (n+1)→ Fin d→ℝ) (a b : Fin d) : MvPolynomial.eval (fun q=>v q.1 q.2) (K a b) = Δ v a b := by
    change _ = evaluateFramed v H a b - evaluateFramed (deleteRow r v) H a b
    simp only [K,Matrix.sum_apply,Matrix.smul_apply,map_sum,MvPolynomial.smul_eval,evaluated_occupied_shape,
      evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      mul_sub,Finset.sum_sub_distrib]
  let Z := ∑a,∑b,(K a b)^2
  have hZ : expectation d (n+1) Z = ∫v,frobInner (Δ v) (Δ v) ∂gaussianSample d (n+1) := by
    change (∫v, MvPolynomial.eval (fun q=>v q.1 q.2) Z ∂gaussianSample d (n+1)) = _
    apply integral_congr_ae
    exact .of_forall fun v => by simp only [Z,map_sum,pow_two,map_mul,hEv,frobInner_eq_sum]
  have hW : expectation d (n+1) ((signedNormalOccupiedPolynomial H r)^2) =
      ∫v,(signedNormalOccupiedSampleWeight H v r)^2 ∂gaussianSample d (n+1) := by
    change (∫v, MvPolynomial.eval (fun q=>v q.1 q.2) ((signedNormalOccupiedPolynomial H r)^2) ∂gaussianSample d (n+1)) = _
    simp only [map_pow,signedNormalOccupiedPolynomial,map_sum,MvPolynomial.smul_eval,signedNormalOccupiedSampleWeight,
      normalOccupiedSampleWeight,smul_eq_mul]
  rw [←hZ,←hW,←hC]
  simpa only [Z,map_sum] using doubleCreationRow_second_moment_le r K heig

/-- The numerical bound for the full initial signed normal-occupied row vector. -/
theorem normal_occupied_vector_second {d n : ℕ} (hd : 0< d) (H : FramedCombination)
    (hH : ∀τ∈H.support, τ.DegreeFourRows)
    (hcost : ∀r : Fin (n+1), let Δ (v : Fin (n+1)→ Fin d→ℝ) := evaluateFramed v H-evaluateFramed (deleteRow r v) H
      (∫v,frobInner (Δ v) (Δ v) ∂gaussianSample d (n+1)) ≤ 4800000000*d/((n+1:ℕ):ℝ)) :
    (∫v, signedNormalOccupiedSampleWeight H v ⬝ᵥ signedNormalOccupiedSampleWeight H v ∂gaussianSample d (n+1)) ≤ 144000000000/(d:ℝ) := by
  let w (r : Fin (n+1)) (v : Fin (n+1)→ Fin d→ℝ) := signedNormalOccupiedSampleWeight H v r
  have hi (r : Fin (n+1)) : Integrable (fun v => (w r v)^2) (gaussianSample d (n+1)) := by
    have hp : IsPolyFn (w r) := ⟨signedNormalOccupiedPolynomial H r, fun v => by
      simp only [w,signedNormalOccupiedPolynomial,signedNormalOccupiedSampleWeight,normalOccupiedSampleWeight,map_sum,
        MvPolynomial.smul_eval,smul_eq_mul]⟩
    exact (hp.pow 2).integrable
  change (∫v, ∑r,w r v*w r v ∂gaussianSample d (n+1)) ≤ _
  simp only [←sq]
  rw [integral_finsetSum _ (fun r _ => hi r)]
  have z := Finset.sum_le_sum (s:=Finset.univ) fun r _ =>
    (normal_occupied_weight_deletion_second r H hH).trans (mul_le_mul_of_nonneg_left (hcost r) (by positivity : 0≤30*((d:ℝ)⁻¹)^2))
  apply z.trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hdp : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  have hn : ((n+1:ℕ):ℝ)≠0 := by positivity
  exact le_of_eq (by field_simp;ring)

end EllipsoidFitting.Roadmap.VerticalPolynomial
