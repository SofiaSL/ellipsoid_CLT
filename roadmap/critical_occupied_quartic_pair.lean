import roadmap.critical_leaf_occupied_rows
import roadmap.critical_leaf_mixed_moment
import proof.bounded_product_integration

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ChainEnergy
open EllipsoidFitting.Graph Quantitative ProperRecursion
open RemainingScaffold.FreshQuadraticGate RemainingScaffold.ProductVariance
open private matrix_on_row_poly from roadmap.critical_leaf_occupied_rows
variable {d n : ℕ}

private theorem integrate_row (r : Fin (n+1)) (F : (Fin (n+1) → Fin d → ℝ) → ℝ)
    (hF : Integrable F (gaussianSample d (n+1))) :
    (∫ v, F v ∂gaussianSample d (n+1)) =
      ∫ w, ∫ x, F (r.insertNth x w) ∂gaussianPoint d ∂gaussianSample d n := by
  have mp := insertNth_measurePreserving (μ:=gaussianPoint d) r
  change MeasurePreserving _ ((gaussianPoint d).prod (gaussianSample d n)) (gaussianSample d (n+1)) at mp
  have hi := integral_map (μ:=(gaussianPoint d).prod (gaussianSample d n)) mp.measurable.aemeasurable
    (mp.map_eq.symm ▸ hF.aestronglyMeasurable)
  rw [mp.map_eq] at hi
  exact hi.trans (integral_prod_symm _ (mp.integrable_comp_of_integrable hF))

/-- After inserting the marked row, the one-row matrix and the source
increment are both quartic in the same Gaussian point. Integrating the
conditional estimate gives the bound under the original product law. -/
theorem quartic_pair_row_second (τ : FramedShape) (hτ : τ.RegularColumns)
    (ht : ∀ a b, τ.toShape.index a b ≤ 2) (hrow : ∀ a, ∑ b, τ.toShape.index a b = 4)
    (r : Fin (n+1)) (f : DerivationTree →₀ ℝ) (K : ℕ) :
    let L := fun x : Fin d → ℝ => τ.toShape.matrix (fun _ : Fin 1 => x)
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let Δ := fun v : Fin (n+1) → Fin d → ℝ => evaluateFramed v H - evaluateFramed (deleteRow r v) H
    (∫ v, (frobInner (L (v r)) (Δ v))^2 ∂gaussianSample d (n+1)) ≤
      ((9:ℝ)^4 * ∫ x, frobInner (L x) (L x) ∂gaussianPoint d) *
        ∫ v, frobInner (Δ v) (Δ v) ∂gaussianSample d (n+1) := by
  intro L H Δ
  let U := fun v => (frobInner (L (v r)) (Δ v))^2
  let Z := fun v => frobInner (Δ v) (Δ v)
  let B := (9:ℝ)^4 * ∫ x, frobInner (L x) (L x) ∂gaussianPoint d
  have dp (i j : Fin d) : IsPolyFn fun v => Δ v i j := by
    have e (v : Fin (n+1) → Fin d → ℝ) : Δ v i j = fourierEval v (deletedEntryFourier r f K i j) :=
      (deletedEntryFourier_eval r f K v i j).symm
    simp only [e]
    exact fourierEval_isPolyFn _
  have pu : IsPolyFn U := by
    simp only [U,frobInner_eq_sum]
    exact (IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ =>
      (matrix_on_row_poly τ.toShape r i j).mul (dp i j)).pow 2
  have pz : IsPolyFn Z := by
    simp only [Z,frobInner_eq_sum]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => (dp i j).mul (dp i j)
  have pint (V : (Fin (n+1) → Fin d → ℝ) → ℝ) (pv : IsPolyFn V) :
      Integrable (fun w => ∫ x, V (r.insertNth x w) ∂gaussianPoint d) (gaussianSample d n) := by
    have mp := insertNth_measurePreserving (μ:=gaussianPoint d) r
    change MeasurePreserving _ ((gaussianPoint d).prod (gaussianSample d n)) (gaussianSample d (n+1)) at mp
    exact (mp.integrable_comp_of_integrable pv.integrable).integral_prod_right
  change (∫ v, U v ∂gaussianSample d (n+1)) ≤ B * ∫ v, Z v ∂gaussianSample d (n+1)
  rw [integrate_row r U pu.integrable,integrate_row r Z pz.integrable,←integral_const_mul]
  apply integral_mono (pint U pu) ((pint Z pz).const_mul B)
  intro w
  let X := fun x : Fin d → ℝ => evaluateFramed (r.insertNth x w) H - evaluateFramed w H
  have hz (x : Fin d → ℝ) : Δ (r.insertNth x w)=X x := by
    have he : deleteRow r (r.insertNth x w)=w := funext fun i =>
      Fin.insertNth_apply_succAbove (α:=fun _ => Fin d → ℝ) r x w i
    simp only [Δ,X,he]
  simp only [U,Z,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Fin.insertNth_apply_same,hz]
  exact single_row_deleted_pair_sq τ hτ ht hrow r w f K

/-- In the full occupied-row part, the only multiplicity is the maximum
number of rows of a retained word. The remaining sum is the ordinary
second moment of deleting each row of the original signed source. -/
theorem occupied_quartic_pair_second (τ : FramedShape) (hτ : τ.RegularColumns)
    (ht : ∀ a b, τ.toShape.index a b ≤ 2) (hrow : ∀ a, ∑ b, τ.toShape.index a b = 4)
    (f : DerivationTree →₀ ℝ) (K S : ℕ) (hs : ∀ t∈f.support, t.cost≤ S) :
    let L := fun x : Fin d → ℝ => τ.toShape.matrix (fun _ : Fin 1 => x)
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let Δ := fun (r : Fin (n+1)) (v : Fin (n+1) → Fin d → ℝ) =>
      evaluateFramed v H - evaluateFramed (deleteRow r v) H
    (∫ v, (∑ r, frobInner (L (v r)) (Δ r v))^2 ∂gaussianSample d (n+1)) ≤
      (((12*K+2)*S:ℕ):ℝ) * (((9:ℝ)^4 * ∫ x, frobInner (L x) (L x) ∂gaussianPoint d) *
        (∑ r, ∫ v, frobInner (Δ r v) (Δ r v) ∂gaussianSample d (n+1))) := by
  intro L H Δ
  apply (occupied_row_pair_second τ hτ ht f K S hs).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => quartic_pair_row_second τ hτ ht hrow r f K

end EllipsoidFitting.Roadmap.ChainEnergy
