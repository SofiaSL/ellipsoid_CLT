import graph.offdiag.schur.source.polynomial_moment
import graph.offdiag.schur.cyclic.polynomial_moment
import graph.offdiag.schur.random.centered_norm_moment
import graph.vertical.offdiag.actual_witness

/-! # Actual polynomial centered action on an original source

Every action uses the same polynomial p in K_p and in p(Goff)h_tau.
The shared coordinate b is kept between the last kernel endpoint and the
source response. The -beta projector branch remains in every product.
Path sample labels can coincide arbitrarily, including across copies.
-/

open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite ProperRecursion

namespace PolynomialSourceJointAction
variable {d m : ℕ}

/-- The actual finite polynomial map, linear only in its original matrix
source. No inverse or surrogate source occurs in this definition. -/
noncomputable def actionMap (v : Fin m  →  Fin d  →  ℝ)
    (p : Polynomial ℝ) (β : ℝ) : Mat d →ₗ[ℝ] (Fin d → ℝ) :=
  Matrix.mulVecLin
      (traceFreeDiagonalSchurPolynomialKernel v p-β • diagonalCoordinateProjector d) ∘ₗ
    Matrix.mulVecLin ((traceFreeDiagonalCoordinates v)ᵀ) ∘ₗ
      Matrix.mulVecLin (aeval (offdiagGram v) p) ∘ₗ constraintMap v

/-- z_p for the SAME original oriented source tau. -/
noncomputable def sourceAction (v : Fin m  →  Fin d  →  ℝ)
    (p : Polynomial ℝ) (β : ℝ) (τ : FramedShape) : Fin d  →  ℝ :=
  actionMap v p β (τ.toShape.matrix v)

theorem sourceAction_eq_actual_vector (v : Fin m  →  Fin d  →  ℝ)
    (p : Polynomial ℝ) (β : ℝ) (τ : FramedShape) :
    sourceAction v p β τ=
      (traceFreeDiagonalSchurPolynomialKernel v p-β • diagonalCoordinateProjector d) *ᵥ
        ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ
          (aeval (offdiagGram v) p *ᵥ constraintMap v (τ.toShape.matrix v))) := rfl

/-- Literal matrix/sample-coordinate expansion. In the first term the
SAME b labels both C(j,b) and C(k,b); no independent endpoint is inserted. -/
theorem sourceAction_coordinate (v : Fin m  →  Fin d  →  ℝ)
    (p : Polynomial ℝ) (β : ℝ) (τ : FramedShape) (a : Fin d) :
    sourceAction v p β τ a=
      ∑b : Fin d,
        ((∑j : Fin m,∑i : Fin m,
          traceFreeDiagonalCoordinate v i a*
            aeval (offdiagGram v) p i j*traceFreeDiagonalCoordinate v j b)-
          β*diagonalCoordinateProjector d a b)*
        (∑k : Fin m,traceFreeDiagonalCoordinate v k b*
          (∑r : Fin m,aeval (offdiagGram v) p k r*
            constraintMap v (τ.toShape.matrix v) r)) := by
  simp only [sourceAction_eq_actual_vector,Matrix.mulVec,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,traceFreeDiagonalSchurPolynomialKernel,
    Matrix.mul_apply,Matrix.transpose_apply,traceFreeDiagonalCoordinates,
    dotProduct,Finset.sum_mul]

/-- A source response at the shared coordinate is exactly the strict
original-source polynomial response, rather than a new source graph. -/
theorem sourceAction_eq_shared_source_contraction (v : Fin m  →  Fin d  →  ℝ)
    (p : Polynomial ℝ) (β : ℝ) (τ : FramedShape) (a : Fin d) :
    sourceAction v p β τ a=
      ∑b : Fin d,(traceFreeDiagonalSchurPolynomialKernel v p a b-
        β*diagonalCoordinateProjector d a b)*
          diagonalSchurSourcePolynomial v p (some b) τ := by
  rfl

abbrev KernelPathIndex (d m : ℕ) (p : Polynomial ℝ) :=
  Σn : Fin (p.natDegree+1),
    (Fin (n.val+1)  →  Fin m) × (Fin n.val  →  Fin d × Fin d)

/-- none is the actual -beta projector; some is one original kernel path. -/
abbrev KernelIndex (d m : ℕ) (p : Polynomial ℝ) := Option (KernelPathIndex d m p)

abbrev SourceIndex (d m : ℕ) (τ : FramedShape) (p : Polynomial ℝ) :=
  Σn : Fin (p.natDegree+1),
    (Fin (n.val+1)  →  Fin m) × (Fin n.val  →  Fin d × Fin d) ×
      (Fin τ.squares ↪ Fin m) × (Fin (τ.interior+2) ↪ Fin d)

/-- The first coordinate is the shared b. Its two uses are literal. -/
abbrev ActionIndex (d m : ℕ) (τ : FramedShape) (p : Polynomial ℝ) :=
  Fin d × KernelIndex d m p × SourceIndex d m τ p

noncomputable local instance actionIndexFintype
    (d m : ℕ) (τ : FramedShape) (p : Polynomial ℝ) :
    Fintype (ActionIndex d m τ p) := by
  classical
  exact inferInstanceAs
    (Fintype (Fin d × (KernelIndex d m p × SourceIndex d m τ p)))

private theorem sum_mul_sum_pair {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → ℝ) (g : Y → ℝ) :
    (∑ x, f x) * (∑ y, g y) = ∑ z : X × Y, f z.1 * g z.2 := by
  rw [Fintype.sum_prod_type]
  exact Fintype.sum_mul_sum f g

private theorem dotProduct_pow (u : Fin d → ℝ) (q : ℕ) :
    (u ⬝ᵥ u)^q = ∑ a : Fin q → Fin d, ∏ i, u (a i) * u (a i) := by
  exact Fintype.sum_pow (fun a : Fin d => u a * u a) q

noncomputable def kernelAtom (v : Fin m  →  Fin d  →  ℝ)
    (p : Polynomial ℝ) (β : ℝ) (a b : Fin d) : KernelIndex d m p  →  ℝ
  | none => -β*diagonalCoordinateProjector d a b
  | some x => p.coeff x.1.val*
      (if ∀e,(x.2.2 e).1  ≠  (x.2.2 e).2 then
        diagonalSchurPathTerm v x.2.1 x.2.2 (some a) (some b) else 0)

noncomputable def sourceAtom (v : Fin m  →  Fin d  →  ℝ)
    (p : Polynomial ℝ) (τ : FramedShape) (b : Fin d)
    (x : SourceIndex d m τ p) : ℝ :=
  p.coeff x.1.val*
    (if ∀e,(x.2.2.1 e).1  ≠  (x.2.2.1 e).2 then
      diagonalSchurSourcePathTerm τ v x.2.2.2.1 x.2.2.2.2 x.2.1 x.2.2.1
        (some b) else 0)

noncomputable def actionAtom (v : Fin m  →  Fin d  →  ℝ)
    (p : Polynomial ℝ) (β : ℝ) (τ : FramedShape) (a : Fin d)
    (x : ActionIndex d m τ p) : ℝ :=
  kernelAtom v p β a x.1 x.2.1 * sourceAtom v p τ x.1 x.2.2

/-- Exact finite signed kernel expansion, including the true constant
polynomial term and its zero-length sample walk. -/
theorem sum_kernelAtom (v : Fin m  →  Fin d  →  ℝ)
    (p : Polynomial ℝ) (β : ℝ) (a b : Fin d) :
    (∑x : KernelIndex d m p,kernelAtom v p β a b x)=
      traceFreeDiagonalSchurPolynomialKernel v p a b-
        β*diagonalCoordinateProjector d a b := by
  rw [Fintype.sum_option]
  have hK : traceFreeDiagonalSchurPolynomialKernel v p a b=
      ∑x : KernelPathIndex d m p,p.coeff x.1.val*
        (if ∀e,(x.2.2 e).1  ≠  (x.2.2 e).2 then
          diagonalSchurPathTerm v x.2.1 x.2.2 (some a) (some b) else 0) := by
    rw [traceFreeDiagonalSchurPolynomialKernel_eq_sum_powerBlocks]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      schurCyclicPowerBlock,diagonalSchurPowerChannel_traceFree,
      diagonalSchurPowerChannel_eq_paths,KernelPathIndex,Fintype.sum_sigma,
      Fintype.sum_prod_type,Finset.mul_sum]
  simpa only [kernelAtom,sub_eq_add_neg,neg_mul,add_comm] using
    congrArg (fun t : ℝ=>t-β*diagonalCoordinateProjector d a b) hK.symm

/-- All original source embeddings and all proper free Gram pairs remain
inside the source term. No source-sample disjointness is imposed. -/
theorem sum_sourceAtom (v : Fin m  →  Fin d  →  ℝ)
    (p : Polynomial ℝ) (τ : FramedShape) (b : Fin d) :
    (∑x : SourceIndex d m τ p,sourceAtom v p τ b x)=
      diagonalSchurSourcePolynomial v p (some b) τ := by
  rw [diagonalSchurSourcePolynomial_eq_sum_powers]
  simp only [SourceIndex,sourceAtom,Fintype.sum_sigma,Fintype.sum_prod_type,
    diagonalSchurSourcePower_eq_paths,Finset.mul_sum]

/-- This is a single complete finite sum with the shared b label intact.
There are no absolute values or expectations on either factor. -/
theorem sourceAction_eq_sum_actionAtoms (v : Fin m  →  Fin d  →  ℝ)
    (p : Polynomial ℝ) (β : ℝ) (τ : FramedShape) (a : Fin d) :
    sourceAction v p β τ a=
      ∑x : ActionIndex d m τ p,actionAtom v p β τ a x := by
  rw [sourceAction_eq_shared_source_contraction]
  simp only [ActionIndex,actionAtom,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [←sum_kernelAtom v p β a b,←sum_sourceAtom v p τ b]
  exact Fintype.sum_mul_sum _ _

section Mixed
variable {I : Type} [Fintype I]

/-- Full mixed action products: polynomial coefficients, centered
projectors, actual source labels and sample coincidences stay coupled. -/
theorem mixed_product_eq_actionAtoms (v : Fin m  →  Fin d  →  ℝ)
    (p : I  →  Polynomial ℝ) (β : I  →  ℝ) (τ : I  →  FramedShape) (a : I  →  Fin d) :
    (∏i,sourceAction v (p i) (β i) (τ i) (a i))=
      ∑x : (∀i,ActionIndex d m (τ i) (p i)),
        ∏i,actionAtom v (p i) (β i) (τ i) (a i) (x i) := by
  simp_rw [sourceAction_eq_sum_actionAtoms]
  exact Fintype.prod_sum _

private theorem source_path_poly (hd : d  ≠  0) (τ : FramedShape) (n : ℕ)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (A : Fin (n+1)  →  Fin m) (D : Fin n  →  Fin d × Fin d) (b : Fin d) :
    IsPolyFn (fun v : Fin m  →  Fin d  →  ℝ=>
      diagonalSchurSourcePathTerm τ v S C A D (some b)) := by
  have h := diagonalSchurSourcePathProduct_isPolyFn (I := Fin 1) hd
    (fun _=>τ) (fun _=>n) (fun _=>S) (fun _=>C) (fun _=>A) (fun _=>D)
    (fun _=>some b)
  simpa only [Fin.prod_univ_one] using h

theorem actionAtom_isPolyFn (hd : d  ≠  0) (p : Polynomial ℝ) (β : ℝ)
    (τ : FramedShape) (a : Fin d) (x : ActionIndex d m τ p) :
    IsPolyFn (fun v : Fin m  →  Fin d  →  ℝ=>actionAtom v p β τ a x) := by
  rcases x with ⟨b,k,s⟩
  have hK : IsPolyFn (fun v : Fin m  →  Fin d  →  ℝ=>kernelAtom v p β a b k) := by
    cases k with
    | none => exact IsPolyFn.const _
    | some k =>
      by_cases hD : ∀e,(k.2.2 e).1  ≠  (k.2.2 e).2
      · simpa only [kernelAtom,ite_eq_left hD] using
          (diagonalSchurPathTerm_isPolyFn hd k.2.1 k.2.2 (some a) (some b)).smul
            (p.coeff k.1.val)
      · simp only [kernelAtom,ite_eq_right hD,mul_zero]
        exact IsPolyFn.const _
  have hS : IsPolyFn (fun v : Fin m  →  Fin d  →  ℝ=>sourceAtom v p τ b s) := by
    by_cases hD : ∀e,(s.2.2.1 e).1  ≠  (s.2.2.1 e).2
    · simpa only [sourceAtom,ite_eq_left hD] using
        (source_path_poly hd τ s.1.val s.2.2.2.1 s.2.2.2.2
          s.2.1 s.2.2.1 b).smul (p.coeff s.1.val)
    · simp only [sourceAtom,ite_eq_right hD,mul_zero]
      exact IsPolyFn.const _
  exact hK.mul hS

/-- One expectation of the full product. This does NOT factor it into
kernel and source expectations, even when all sources are equal. -/
theorem integral_mixed_product_eq_joint_actionAtoms (hd : d  ≠  0)
    (p : I  →  Polynomial ℝ) (β : I  →  ℝ) (τ : I  →  FramedShape) (a : I  →  Fin d) :
    (∫v : Fin m  →  Fin d  →  ℝ,
      (∏i,sourceAction v (p i) (β i) (τ i) (a i)) ∂gaussianSample d m)=
      ∑x : (∀i,ActionIndex d m (τ i) (p i)),
        ∫v : Fin m  →  Fin d  →  ℝ,
          (∏i,actionAtom v (p i) (β i) (τ i) (a i) (x i)) ∂gaussianSample d m := by
  simp_rw [mixed_product_eq_actionAtoms]
  rw [integral_finsetSum]
  intro x _
  exact (IsPolyFn.prod Finset.univ (fun i _=>
    actionAtom_isPolyFn hd (p i) (β i) (τ i) (a i) (x i))).integrable

end Mixed

/-- Full even energy expansion. Each pair of atoms has the SAME output
a(i), but independent complete kernel/source paths; their numerical
samples still live in the SAME v. The case q=0 is retained literally. -/
theorem energy_power_eq_joint_actionAtoms (v : Fin m  →  Fin d  →  ℝ)
    (p : Polynomial ℝ) (β : ℝ) (τ : FramedShape) (q : ℕ) :
    ((sourceAction v p β τ) ⬝ᵥ (sourceAction v p β τ))^q=
      ∑a : Fin q  →  Fin d,
        ∑x : Fin q  →  (ActionIndex d m τ p × ActionIndex d m τ p),
          ∏i,actionAtom v p β τ (a i) (x i).1*
            actionAtom v p β τ (a i) (x i).2 := by
  have hpow : ((sourceAction v p β τ) ⬝ᵥ (sourceAction v p β τ))^q=
      ∑a : Fin q  →  Fin d,∏i,
        sourceAction v p β τ (a i)*sourceAction v p β τ (a i) := by
    exact dotProduct_pow _ q
  rw [hpow]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _=∏i : Fin q,∑x : ActionIndex d m τ p × ActionIndex d m τ p,
        actionAtom v p β τ (a i) x.1*actionAtom v p β τ (a i) x.2 := by
      apply Finset.prod_congr rfl
      intro i _
      simp_rw [sourceAction_eq_sum_actionAtoms]
      exact sum_mul_sum_pair _ _
    _=_ := Fintype.prod_sum _

/-- The corresponding genuine even joint moment contains one Gaussian
integral per complete atom product; no factorization or norm event enters. -/
theorem integral_energy_power_eq_joint_actionAtoms (hd : d  ≠  0)
    (p : Polynomial ℝ) (β : ℝ) (τ : FramedShape) (q : ℕ) :
    (∫v : Fin m  →  Fin d  →  ℝ,
      ((sourceAction v p β τ) ⬝ᵥ (sourceAction v p β τ))^q ∂gaussianSample d m)=
      ∑a : Fin q  →  Fin d,
        ∑x : Fin q  →  (ActionIndex d m τ p × ActionIndex d m τ p),
          ∫v : Fin m  →  Fin d  →  ℝ,
            (∏i,actionAtom v p β τ (a i) (x i).1*
              actionAtom v p β τ (a i) (x i).2) ∂gaussianSample d m := by
  simp_rw [energy_power_eq_joint_actionAtoms]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a _
    rw [integral_finsetSum]
    intro x _
    exact (IsPolyFn.prod Finset.univ (fun i _=>
      (actionAtom_isPolyFn hd p β τ (a i) (x i).1).mul
        (actionAtom_isPolyFn hd p β τ (a i) (x i).2))).integrable
  · intro a _
    apply integrable_finsetSum
    intro x _
    exact (IsPolyFn.prod Finset.univ (fun i _=>
      (actionAtom_isPolyFn hd p β τ (a i) (x i).1).mul
        (actionAtom_isPolyFn hd p β τ (a i) (x i).2))).integrable

/-- Original FramedCombination coefficients, with their signs, are
transported exactly by the concrete polynomial linear map. -/
theorem action_evaluateFramed_eq_original_sources (v : Fin m  →  Fin d  →  ℝ)
    (p : Polynomial ℝ) (β : ℝ) (H : FramedCombination) :
    actionMap v p β (evaluateFramed v H)=
      ∑τ : H.support,H τ.val • sourceAction v p β τ.val := by
  have hH : evaluateFramed v H=
      ∑τ : H.support,H τ.val • τ.val.toShape.matrix v := by
    simp only [evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum]
    exact (Finset.sum_coe_sort H.support
      (fun τ=>H τ • τ.toShape.matrix v)).symm
  rw [hH,map_sum]
  simp only [map_smul,sourceAction]

/-- Every original source coefficient is paid exactly once per copy.
All remaining signs stay INSIDE the full action-atom product. -/
theorem mixed_combination_product_eq_original_joint_atoms
    {I : Type} [Fintype I] (v : Fin m  →  Fin d  →  ℝ)
    (p : I  →  Polynomial ℝ) (β : I  →  ℝ) (H : I  →  FramedCombination)
    (a : I  →  Fin d) :
    (∏i,actionMap v (p i) (β i) (evaluateFramed v (H i)) (a i))=
      ∑τ : (∀i,(H i).support),(∏i,H i (τ i).val)*
        (∑x : (∀i,ActionIndex d m (τ i).val (p i)),
          ∏i,actionAtom v (p i) (β i) (τ i).val (a i) (x i)) := by
  have hpoint (i : I) :
      actionMap v (p i) (β i) (evaluateFramed v (H i)) (a i)=
        ∑τ : (H i).support,H i τ.val*sourceAction v (p i) (β i) τ.val (a i) := by
    rw [action_evaluateFramed_eq_original_sources]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [hpoint]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.prod_mul_distrib,mixed_product_eq_actionAtoms]

/-- The actual original-combination mixed moment, still one expectation
of each complete signed source/kernel product. This is an exact identity,
not a quantitative source or kernel moment hypothesis. -/
theorem integral_mixed_combination_eq_original_joint_atoms
    {I : Type} [Fintype I] (hd : d  ≠  0)
    (p : I  →  Polynomial ℝ) (β : I  →  ℝ) (H : I  →  FramedCombination)
    (a : I  →  Fin d) :
    (∫v : Fin m  →  Fin d  →  ℝ,
      (∏i,actionMap v (p i) (β i) (evaluateFramed v (H i)) (a i))
        ∂gaussianSample d m)=
      ∑τ : (∀i,(H i).support),(∏i,H i (τ i).val)*
        (∑x : (∀i,ActionIndex d m (τ i).val (p i)),
          ∫v : Fin m  →  Fin d  →  ℝ,
            (∏i,actionAtom v (p i) (β i) (τ i).val (a i) (x i))
              ∂gaussianSample d m) := by
  simp_rw [mixed_combination_product_eq_original_joint_atoms]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    apply Finset.sum_congr rfl
    intro τ _
    congr 1
    rw [integral_finsetSum]
    intro x _
    exact (IsPolyFn.prod Finset.univ (fun i _=>
      actionAtom_isPolyFn hd (p i) (β i) (τ i).val (a i) (x i))).integrable
  · intro τ _
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro x _
    exact (IsPolyFn.prod Finset.univ (fun i _=>
      actionAtom_isPolyFn hd (p i) (β i) (τ i).val (a i) (x i))).integrable

/-- Even energy of the ACTUAL original source combination. The indexing
Fin q times Fin 2 makes the common output coordinate of each squared
factor explicit; every original coefficient occurs exactly once per leg. -/
theorem combination_energy_power_eq_original_joint_atoms
    (v : Fin m  →  Fin d  →  ℝ) (p : Polynomial ℝ) (β : ℝ)
    (H : FramedCombination) (q : ℕ) :
    ((actionMap v p β (evaluateFramed v H)) ⬝ᵥ
      (actionMap v p β (evaluateFramed v H)))^q=
      ∑a : Fin q  →  Fin d,
        ∑τ : (Fin q × Fin 2  →  H.support),(∏i,H (τ i).val)*
          (∑x : (∀i : Fin q × Fin 2,ActionIndex d m (τ i).val p),
            ∏i : Fin q × Fin 2,actionAtom v p β (τ i).val (a i.1) (x i)) := by
  let u := actionMap v p β (evaluateFramed v H)
  have hpow : (u ⬝ᵥ u)^q=
      ∑a : Fin q  →  Fin d,∏i : Fin q,u (a i)*u (a i) := by
    exact dotProduct_pow _ q
  change (u ⬝ᵥ u)^q=_
  rw [hpow]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _=∏i : Fin q × Fin 2,u (a i.1) := by
      simp only [Fintype.prod_prod_type,Fin.prod_univ_two]
    _=_ := by
      have hpoint (i : Fin q × Fin 2) :
          u (a i.1)=∑τ : H.support,
            H τ.val*sourceAction v p β τ.val (a i.1) := by
        dsimp only [u]
        rw [action_evaluateFramed_eq_original_sources]
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      simp_rw [hpoint]
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro τ _
      rw [Finset.prod_mul_distrib]
      congr 1
      simp_rw [sourceAction_eq_sum_actionAtoms]
      exact Fintype.prod_sum _

end PolynomialSourceJointAction
end EllipsoidFitting.Graph.CompressedLiftGram
