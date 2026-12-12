import graph.gaussian.hermite_tensor
import roadmap.critical_row_physical
import graph.gaussian.chaos_fourth_moment

/-! # Conditional moments of the change on deleting a Gaussian row

Every term containing the refreshed row has Hermite degree four in that
row. This remains true after summation over all retained trees, all
activation modes, and any finite set of deleted-sample test matrices.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ChainEnergy
open EllipsoidFitting.Graph Quantitative ProperRecursion BipartiteShape OriginalEstimatesProof
  RemainingScaffold.FreshQuadraticGate GaussianMehler GaussianPolynomialEnergy

variable {d m : ℕ}

/-- After fixing all the other rows, the alignment with the exact source
increment is a polynomial in the fourth homogeneous Gaussian chaos. -/
theorem row_alignment_quartic (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (A : Mat d) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    ∃ W : SamplePoly d 1, W ∈ chaosSubmodule d 4 ∧ ∀ x : Fin 1 → Fin d → ℝ,
      MvPolynomial.eval (fun y => x y.1 y.2) W =
        frobInner A (evaluateFramed (r.insertNth (x 0) v) H - evaluateFramed v H) := by
  intro H
  let C := alignmentCoefficients r v f K A
  let n (F : FourierIndex d 1) (p : Fin 1 × Fin d) := (F p.1 p.2).val
  let W := ∑ F ∈ C.support, C F • hermiteTensorPolynomial d (n F)
  refine ⟨W,Submodule.sum_mem _ (fun F hF => Submodule.smul_mem _ _ ?_),?_⟩
  · have hdeg : ∑ p, n F p = 4 := by
      rw [Fintype.sum_prod_type,Fin.sum_univ_one]
      exact row_alignment_coefficients_degree r v f K A F hF
    rw [←hdeg]
    exact hermiteTensor_mem_chaosSubmodule _ _
  · intro x
    rw [alignment_eval r v f K A]
    simp only [fourierEval_apply,W,C,map_sum,MvPolynomial.smul_eval,hermiteTensorPolynomial_eval,
      Fintype.prod_prod_type,n,coordinateHermite]

/-- The exact conditional squared norm of a finite family of alignments. -/
noncomputable def rowAlignmentMass (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) {I : Type} [Fintype I] (A : I → Mat d) : ℝ :=
  ∑ t, ∑ G ∈ (alignmentCoefficients r v f K (A t)).support,
    (alignmentCoefficients r v f K (A t) G)^2 * fourierWeight G

private theorem aligned_fresh_poly (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (A : Mat d) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    IsPolyFn (fun x : Fin 1 → Fin d → ℝ => frobInner A
      (evaluateFramed (r.insertNth (x 0) v) H - evaluateFramed v H)) := by
  obtain ⟨W,_,he⟩ := row_alignment_quartic r v f K A
  exact ⟨W, fun x => (he x).symm⟩

/-- Parseval after summing an arbitrary finite family of frozen receivers. -/
theorem row_alignment_family_parseval (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) {I : Type} [Fintype I] (A : I → Mat d) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    (∫ x, ∑ t, (frobInner (A t)
      (evaluateFramed (r.insertNth x v) H - evaluateFramed v H))^2 ∂gaussianPoint d) =
      rowAlignmentMass r v f K A := by
  intro H
  have hi (t : I) : Integrable (fun x : Fin d → ℝ => (frobInner (A t)
      (evaluateFramed (r.insertNth x v) H - evaluateFramed v H))^2) (gaussianPoint d) :=
    (measurePreserving_funUnique (gaussianPoint d) (Fin 1)).symm.integrable_comp_of_integrable
      ((aligned_fresh_poly r v f K (A t)).pow 2).integrable
  rw [integral_finsetSum _ (fun t _ => hi t)]
  exact Finset.sum_congr rfl fun t _ => row_alignment_parseval r v f K (A t)

/-- The fourth moment of the native row change against any finite list of
frozen receivers is at most 9⁴ times the squared conditional second moment. -/
theorem row_alignment_fourth (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) {I : Type} [Fintype I] (A : I → Mat d) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let Z := fun x : Fin d → ℝ => ∑ t, (frobInner (A t)
      (evaluateFramed (r.insertNth x v) H - evaluateFramed v H))^2
    (∫ x, (Z x)^2 ∂gaussianPoint d) ≤ (9:ℝ)^4 * (rowAlignmentMass r v f K A)^2 := by
  intro H Z
  choose W hw he using fun t => row_alignment_quartic r v f K (A t)
  have h := fourth_hilbert_le_nine_pow 4 W hw
  change (∫ x : Fin 1 → Fin d → ℝ,
    MvPolynomial.eval (fun y => x y.1 y.2) ((∑ t, W t^2)^2) ∂gaussianSample d 1) ≤
    (9:ℝ)^4 * (∫ x : Fin 1 → Fin d → ℝ,
      MvPolynomial.eval (fun y => x y.1 y.2) (∑ t, W t^2) ∂gaussianSample d 1)^2 at h
  simp only [map_pow,map_sum,he] at h
  change (∫ x : Fin 1 → Fin d → ℝ, (Z (x 0))^2 ∂gaussianSample d 1) ≤
    (9:ℝ)^4 * (∫ x : Fin 1 → Fin d → ℝ, Z (x 0) ∂gaussianSample d 1)^2 at h
  have htransport (g : (Fin d → ℝ) → ℝ) :
      (∫ x : Fin 1 → Fin d → ℝ, g (x 0) ∂gaussianSample d 1) = ∫ x, g x ∂gaussianPoint d :=
    (measurePreserving_funUnique (gaussianPoint d) (Fin 1)).integral_comp' g
  rw [htransport (fun x => Z x ^ 2),htransport Z] at h
  have hp := row_alignment_family_parseval r v f K A
  change (∫ x, Z x ∂gaussianPoint d) = _ at hp
  rwa [hp] at h

/-- The conditional clipped fourth moment is controlled by the squared
conditional second moment, with one constant for every activation and cutoff. -/
theorem row_alignment_clipped_fourth (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) {I : Type} [Fintype I] (A : I → Mat d)
    (C : ℝ) (hC : 0 ≤ C) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let Z := fun x : Fin d → ℝ => ∑ t, (frobInner (A t)
      (evaluateFramed (r.insertNth x v) H - evaluateFramed v H))^2
    (∫ x, (min (Z x) C)^2 ∂gaussianPoint d) ≤
      min (C^2) ((9:ℝ)^4 * (rowAlignmentMass r v f K A)^2) := by
  intro H Z
  have hZ : ∀ x, 0 ≤ Z x := fun x => Finset.sum_nonneg fun t _ => sq_nonneg _
  have hp : IsPolyFn (fun x : Fin 1 → Fin d → ℝ => Z (x 0)) :=
    IsPolyFn.sum _ fun t _ => (aligned_fresh_poly r v f K (A t)).pow 2
  have hi : Integrable (fun x => (Z x)^2) (gaussianPoint d) :=
    (measurePreserving_funUnique (gaussianPoint d) (Fin 1)).symm.integrable_comp_of_integrable
      (hp.pow 2).integrable
  have hz (x : Fin d → ℝ) : 0 ≤ min (Z x) C := le_min (hZ x) hC
  apply le_min
  · exact (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const (C^2))
      (.of_forall fun x => pow_le_pow_left₀ (hz x) (min_le_right ..) 2)).trans_eq (by simp)
  · apply (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi
      (.of_forall fun x => pow_le_pow_left₀ (hz x) (min_le_left ..) 2)).trans
    exact row_alignment_fourth r v f K A

/-- A fixed coordinate receiver extracts one matrix entry. -/
private theorem frob_coordinate (i j : Fin d) (X : Mat d) :
    frobInner (Matrix.single i j (1:ℝ)) X = X i j := by
  rw [frobInner_eq_sum, Finset.sum_eq_single i]
  · simp [Matrix.single_apply]
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [Matrix.single_apply,Ne.symm ha]
  · simp

private theorem coordinate_squares (X : Mat d) :
    (∑ b : Fin d × Fin d, (frobInner (Matrix.single b.1 b.2 (1:ℝ)) X)^2) = frobInner X X := by
  simp only [frob_coordinate]
  simp only [frobInner_eq_sum,Fintype.sum_prod_type,sq]

/-- Conditional bound for the actual deleted matrix, with the coefficient
sum evaluated on the remaining rows only. -/
theorem deleted_matrix_clipped_fourth (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let Δ := fun x : Fin d → ℝ => evaluateFramed (r.insertNth x v) H - evaluateFramed v H
    (∫ x, (min (frobInner (Δ x) (Δ x)) C)^2 ∂gaussianPoint d) ≤
      min (C^2) ((9:ℝ)^4 * (rowAlignmentMass r v f K
        (fun b : Fin d × Fin d => Matrix.single b.1 b.2 1))^2) := by
  intro H Δ
  simpa only [coordinate_squares] using row_alignment_clipped_fourth r v f K
    (fun b : Fin d × Fin d => Matrix.single b.1 b.2 (1:ℝ)) C hC

end EllipsoidFitting.Roadmap.ChainEnergy
