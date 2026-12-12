import roadmap.critical_row_quartic
import roadmap.critical_boundary_columns

/-! # Mixed moments of a one-row graph and a horizontal row increment -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ChainEnergy
open EllipsoidFitting.Graph Quantitative ProperRecursion GaussianMehler GaussianPolynomialEnergy
open private mean_sq_square_le squared_mean_nonneg from graph.gaussian.chaos_fourth_moment
open private frob_coordinate coordinate_squares from roadmap.critical_row_quartic
variable {d m : ℕ}

/-- Gaussian second moment of the inner product of two fields on the same sample. -/
theorem homogeneous_inner_sq {I : Type} [Fintype I] (n : ℕ) (P Q : I → SamplePoly d m)
    (hp : ∀ i, P i ∈ chaosSubmodule d n) (hq : ∀ i, Q i ∈ chaosSubmodule d n) :
    expectation d m ((∑ i, P i * Q i)^2) ≤
      (9:ℝ)^n * expectation d m (∑ i, (P i)^2) * expectation d m (∑ i, (Q i)^2) := by
  have hcs : expectation d m ((∑ i, P i * Q i)^2) ≤
      expectation d m ((∑ i, (P i)^2) * ∑ j, (Q j)^2) := by
    apply integral_mono_of_nonneg
    · exact .of_forall fun v => by simp only [map_pow]; exact sq_nonneg _
    · let V := (∑ i, (P i)^2) * ∑ j, (Q j)^2
      exact (show IsPolyFn (fun v : Fin m → Fin d → ℝ => MvPolynomial.eval (fun x => v x.1 x.2) V)
        from ⟨V,fun _ => rfl⟩).integrable
    · apply Filter.Eventually.of_forall
      intro v
      simp only [map_pow,map_sum,map_mul]
      exact Finset.sum_mul_sq_le_sq_mul_sq ..
  apply hcs.trans
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,map_sum]
  calc
    _ ≤ ∑ i, ∑ j, ((3:ℝ)^n * expectation d m ((P i)^2)) *
        ((3:ℝ)^n * expectation d m ((Q j)^2)) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact (mean_sq_square_le (P i) (Q j)).trans (mul_le_mul
        (sqrt_fourth_le_three_pow n _ (hp i)) (sqrt_fourth_le_three_pow n _ (hq j))
        (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (squared_mean_nonneg _)))
    _ = _ := by
      rw [show (9:ℝ)^n = (3^n)^2 by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num]
      simp only [←Finset.mul_sum,←Finset.sum_mul]
      ring

/-- Each entry of a regular degree-four framed graph evaluated on a single
point is in the fourth homogeneous chaos of that point. -/
theorem single_row_entry_quartic (τ : FramedShape) (hτ : τ.RegularColumns)
    (ht : ∀ a b, τ.toShape.index a b ≤ 2) (hrow : ∀ a, ∑ b, τ.toShape.index a b = 4)
    (i j : Fin d) :
    ∃ P : SamplePoly d 1, P ∈ chaosSubmodule d 4 ∧ ∀ x : Fin 1 → Fin d → ℝ,
      MvPolynomial.eval (fun y => x y.1 y.2) P = τ.toShape.matrix x i j := by
  let C := τ.toShape.matrixFourier (m:=1) ht i j
  let n (F : FourierIndex d 1) (p : Fin 1 × Fin d) := (F p.1 p.2).val
  let W := ∑ F ∈ C.support, C F • hermiteTensorPolynomial d (n F)
  refine ⟨W,Submodule.sum_mem _ (fun F hF => Submodule.smul_mem _ _ ?_),?_⟩
  · have hi : (F 0 i).val=1 := by
      simpa only [Fin.sum_univ_one] using (matrixFourier_unit_columns τ hτ ht i j i F
        (Finsupp.mem_support_iff.mp hF)).2 (Or.inl rfl)
    have hdeg : ∑ p, n F p = 4 := by
      rw [Fintype.sum_prod_type,Fin.sum_univ_one]
      exact RowMoments.matrixFourier_active_row_degree _ _ hrow i j 0 F
        (Finsupp.mem_support_iff.mp hF) ⟨i,fun hz => by simp [hz] at hi⟩
    rw [←hdeg]
    exact hermiteTensor_mem_chaosSubmodule _ _
  · intro x
    rw [←BipartiteShape.fourierEval_matrixFourier τ.toShape ht]
    simp only [fourierEval_apply,W,C,map_sum,MvPolynomial.smul_eval,hermiteTensorPolynomial_eval,
      Fintype.prod_prod_type,n,coordinateHermite]

/-- Conditional second moment of the literal Frobenius product. The graph
and the increment are evaluated on the same fresh Gaussian row. -/
theorem single_row_deleted_pair_sq (τ : FramedShape) (hτ : τ.RegularColumns)
    (ht : ∀ a b, τ.toShape.index a b ≤ 2) (hrow : ∀ a, ∑ b, τ.toShape.index a b = 4)
    (r : Fin (m+1)) (w : Fin m → Fin d → ℝ) (f : DerivationTree →₀ ℝ) (K : ℕ) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let L := fun x : Fin d → ℝ => τ.toShape.matrix (fun _ : Fin 1 => x)
    let Δ := fun x : Fin d → ℝ => evaluateFramed (r.insertNth x w) H - evaluateFramed w H
    (∫ x, (frobInner (L x) (Δ x))^2 ∂gaussianPoint d) ≤ (9:ℝ)^4 *
      (∫ x, frobInner (L x) (L x) ∂gaussianPoint d) *
      (∫ x, frobInner (Δ x) (Δ x) ∂gaussianPoint d) := by
  intro H L Δ
  choose P hP eP using fun b : Fin d × Fin d => single_row_entry_quartic τ hτ ht hrow b.1 b.2
  choose Q hQ eQ using fun b : Fin d × Fin d =>
    row_alignment_quartic r w f K (Matrix.single b.1 b.2 (1:ℝ))
  have hL (x : Fin 1 → Fin d → ℝ) : (fun _ : Fin 1 => x 0) = x :=
    funext fun i => congrArg x (Subsingleton.elim _ _)
  have p (x : Fin 1 → Fin d → ℝ) (b : Fin d × Fin d) :
      MvPolynomial.eval (fun y => x y.1 y.2) (P b) = L (x 0) b.1 b.2 := by
    dsimp only [L]
    rw [hL,eP]
  have q (x : Fin 1 → Fin d → ℝ) (b : Fin d × Fin d) :
      MvPolynomial.eval (fun y => x y.1 y.2) (Q b) = Δ (x 0) b.1 b.2 := by
    rw [eQ,frob_coordinate]
  have h := homogeneous_inner_sq 4 P Q hP hQ
  change (∫ x : Fin 1 → Fin d → ℝ, MvPolynomial.eval (fun y => x y.1 y.2)
    ((∑ b, P b * Q b)^2) ∂gaussianSample d 1) ≤
    (9:ℝ)^4 * (∫ x : Fin 1 → Fin d → ℝ, MvPolynomial.eval (fun y => x y.1 y.2)
      (∑ b, P b ^ 2) ∂gaussianSample d 1) *
      (∫ x : Fin 1 → Fin d → ℝ, MvPolynomial.eval (fun y => x y.1 y.2)
      (∑ b, Q b ^ 2) ∂gaussianSample d 1) at h
  simp only [map_sum,map_mul,p,q,Fintype.sum_prod_type,
    pow_two,←frobInner_eq_sum] at h
  have transport (g : (Fin d → ℝ) → ℝ) :
      (∫ x : Fin 1 → Fin d → ℝ, g (x 0) ∂gaussianSample d 1) = ∫ x, g x ∂gaussianPoint d :=
    (measurePreserving_funUnique (gaussianPoint d) (Fin 1)).integral_comp' g
  simpa only [←pow_two,transport (fun x => (frobInner (L x) (Δ x))^2),
    transport (fun x => frobInner (L x) (L x)),transport (fun x => frobInner (Δ x) (Δ x))] using h

end EllipsoidFitting.Roadmap.ChainEnergy
