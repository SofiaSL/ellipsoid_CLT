import roadmap.critical_occupied_quartic_pair
import roadmap.critical_mixed_leaf_covariance

/-! # Occupied Gaussian rows in the leaf contribution to the mixed trace -/

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.MixedLeaf
open EllipsoidFitting.Graph Quantitative ProperRecursion ChainEnergy OriginalEstimatesProof
open RemainingScaffold.FreshQuadraticGate RemainingScaffold.ProductVariance
open private entry_sq_le t_leaf from roadmap.critical_mixed_leaf_covariance
variable {d n : ℕ}

private theorem leaf_norm_second (hd : 0< d) :
    (∫ x, frobInner (leafRow x) (leafRow x) ∂gaussianPoint d) ≤ leafConstant/(d:ℝ) := by
  let τ := FramedShape.leaf.toShape
  have hm (v : Fin 1 → Fin d → ℝ) : leafRow (v 0) = τ.matrix v := by
    change τ.matrix (fun _ : Fin 1 => v 0) = τ.matrix v
    exact congrArg τ.matrix (funext fun a => congrArg v (Subsingleton.elim _ _))
  rw [←(measurePreserving_funUnique (gaussianPoint d) (Fin 1)).integral_comp']
  change (∫ v : Fin 1 → Fin d → ℝ, frobInner (leafRow (v 0)) (leafRow (v 0)) ∂gaussianSample d 1) ≤ _
  simp_rw [hm,frobInner_eq_sum,←pow_two]
  rw [integral_finsetSum _ (fun i _ => (IsPolyFn.sum _ fun j _ => (τ.matrix_isPolyFn i j).pow 2).integrable)]
  simp_rw [integral_finsetSum _ (fun j _ => ((τ.matrix_isPolyFn _ j).pow 2).integrable)]
  apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => entry_sq_le hd i j).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply le_of_eq
  field_simp [Nat.cast_ne_zero.mpr hd.ne']
  <;> ring

/-- For each marked row the two factors use the same Gaussian point. The
second moment loses only the dimension-free fourth-chaos constant and the
leaf's true mass, which is of order `1/d`. -/
theorem leaf_one_occupied_second (hd : 0< d) (r : Fin (n+1)) (f : DerivationTree →₀ ℝ) (K : ℕ) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let Δ := fun v : Fin (n+1) → Fin d → ℝ => evaluateFramed v H - evaluateFramed (deleteRow r v) H
    (∫ v, (frobInner (leafRow (v r)) (Δ v))^2 ∂gaussianSample d (n+1)) ≤
      ((9:ℝ)^4*(leafConstant/(d:ℝ))) * ∫ v, frobInner (Δ v) (Δ v) ∂gaussianSample d (n+1) := by
  intro H Δ
  have ei := Cactus.encode_index_le_two (DerivationTree.node 0 [])
  have er := Cactus.encode_row_sum (DerivationTree.node 0 [])
  rw [t_leaf] at ei er
  apply (quartic_pair_row_second FramedShape.leaf FramedShape.leaf_regularColumns ei er r f K).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (leaf_norm_second hd) (by norm_num))
    (integral_nonneg fun v => frobInner_self_nonneg (Δ v))

/-- The complete occupied part of the signed leaf trace has ordinary
second moment at most a constant times the largest word row count and the
retained second cost moment, on the original calibrated Gaussian sample. -/
theorem occupied_leaf_score_second (hd : 0< d) {γ : ℝ} (hg : 0≤γ)
    (hcal : ((n+1:ℕ):ℝ)/(d:ℝ)^2=γ/2) (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1=0)
    (hV : leadingVariance γ (retained c L D S) ≤ 1) :
    let f := retained c L D S
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let U := fun (r : Fin (n+1)) (v : Fin (n+1) → Fin d → ℝ) =>
      frobInner (leafRow (v r)) (evaluateFramed v H - evaluateFramed (deleteRow r v) H)
    (∫ v, (∑ r, U r v)^2 ∂gaussianSample d (n+1)) ≤
      (((12*K+2)*S:ℕ):ℝ) * ((9:ℝ)^4 * leafConstant * 16 * FiniteForcing.costMoment γ f) := by
  intro f H U
  have et := Cactus.encode_index_le_two (DerivationTree.node 0 [])
  rw [t_leaf] at et
  apply (occupied_row_pair_second (m:=n) FramedShape.leaf FramedShape.leaf_regularColumns et
    f K S (retained_support_cost c L D S)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let B := (9:ℝ)^4*(leafConstant/(d:ℝ))
  have hb : 0 ≤ B := mul_nonneg (by norm_num) (div_nonneg leafConstant_nonneg (Nat.cast_nonneg _))
  let Z (r : Fin (n+1)) (v : Fin (n+1) → Fin d → ℝ) :=
    let X := evaluateFramed v H - evaluateFramed (deleteRow r v) H
    frobInner X X
  have bound (r : Fin (n+1)) : (∫ v, (U r v)^2 ∂gaussianSample d (n+1)) ≤
      B*(16*d*FiniteForcing.costMoment γ f / (n+1:ℕ)) := by
    apply (leaf_one_occupied_second hd r f K).trans
    apply mul_le_mul_of_nonneg_left _ hb
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact deleted_source_energy hd r hg hcal c L D S K hc hV
  apply (Finset.sum_le_sum fun r _ => bound r).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,B]
  apply le_of_eq
  field_simp [Nat.cast_ne_zero.mpr hd.ne']
  <;> ring

end EllipsoidFitting.Roadmap.MixedLeaf
