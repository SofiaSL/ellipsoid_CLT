import graph.tuple_chain_boundary_links
import graph.overlap.rough_count

/-!
# Varying chain moment domination

This module collects the following parts, each in its own section:

- `chain_moment_domination`: Gaussian trace domination for injective horizontal chains
- `varying_chain_moment_domination`: Releasing cross-child injectivity for varying chain lengths
-/

/-! ## `chain_moment_domination` -/

section

/-!
# Gaussian trace domination for injective horizontal chains

An injective labeling of a horizontal chain restricts injectively to labelings
of all its original factors.  The corresponding labeled matrix atom is the
literal product of the original atoms.  Every Gaussian trace expectation of
an ordered family of those atoms is nonnegative.  Consequently summing only
the injective-chain labelings is bounded by summing all original labels.

This comparison uses original Hermite products; it does not replace a chain
by an encoded proper tree, and it introduces no coefficient-norm estimate.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.HorizontalChainMoments

open BipartiteShape FramedShape HorizontalChainGeometry OriginalEstimatesProof

abbrev GraphLabels (τ : BipartiteShape) (d m : ℕ) :=
  (Fin τ.squares ↪ Fin m) × (Fin τ.circles ↪ Fin d)

noncomputable def graphAtom {d m : ℕ} (τ : BipartiteShape)
    (L : GraphLabels τ d m) (v : Fin m → Fin d → ℝ) : Mat d :=
  τ.labelingWeight v L.1 L.2 • Matrix.single (L.2 τ.left) (L.2 τ.right) 1

theorem graphAtom_entry_isPolyFn {d m : ℕ} (τ : BipartiteShape)
    (L : GraphLabels τ d m) (i j : Fin d) :
    IsPolyFn (fun v => graphAtom τ L v i j) := by
  exact (τ.labelingWeight_isPolyFn L.1 L.2).mul (IsPolyFn.const _)

theorem matrixProduct_entry_isPolyFn {d m k : ℕ}
    (A : Fin k → (Fin m → Fin d → ℝ) → Mat d)
    (hA : ∀ a i j, IsPolyFn (fun v => A a v i j)) (i j : Fin d) :
    IsPolyFn (fun v => (List.ofFn (fun a => A a v)).prod i j) := by
  induction k generalizing i j with
  | zero => exact IsPolyFn.const _
  | succ k ih =>
      simp only [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
      exact IsPolyFn.sum _ (fun b _ => (hA 0 i b).mul
        (ih (fun a => A a.succ) (fun a => hA a.succ) b j))

theorem matrixProduct_trace_isPolyFn {d m k : ℕ}
    (A : Fin k → (Fin m → Fin d → ℝ) → Mat d)
    (hA : ∀ a i j, IsPolyFn (fun v => A a v i j)) :
    IsPolyFn (fun v => (List.ofFn (fun a => A a v)).prod.trace) := by
  exact IsPolyFn.sum _ (fun i _ => matrixProduct_entry_isPolyFn A hA i i)

theorem integral_prod_labelingWeight_nonneg {I : Type*} [Fintype I]
    {d m : ℕ} (τ : I → BipartiteShape) (L : ∀ i, GraphLabels (τ i) d m) :
    0 ≤ ∫ v : Fin m → Fin d → ℝ,
      ∏ i, (τ i).labelingWeight v (L i).1 (L i).2 ∂gaussianSample d m := by
  classical
  let E := Σ i : I, Fin (τ i).squares × Fin (τ i).circles
  let label : E → Fin m × Fin d := fun a =>
    ((L a.1).1 a.2.1, (L a.1).2 a.2.2)
  let degree : E → ℕ := fun a => (τ a.1).index a.2.1 a.2.2
  have hfac := TraceWords.integral_labeled_product label
    (fun a x => (sampleHermite d (degree a)).eval x)
  have hmoment (z : Fin m × Fin d) :
      0 ≤ ∫ x : ℝ, ∏ a : E,
        if label a = z then (sampleHermite d (degree a)).eval x else 1
        ∂gaussianReal 0 (d : ℝ≥0)⁻¹ := by
    have h := Wick.integral_hermite_product_nonneg d
      (fun a : E => if label a = z then degree a else 0)
    simpa only [apply_ite, sampleHermite_zero, eval_one] using h
  have hnonneg := Finset.prod_nonneg (s := Finset.univ) (fun z _ => hmoment z)
  rw [← hfac] at hnonneg
  simpa only [E, label, degree, BipartiteShape.labelingWeight,
    Fintype.prod_sigma, Fintype.prod_prod_type] using hnonneg

theorem listProduct_entry_nonneg {d : ℕ} (A : List (Mat d))
    (hA : ∀ M ∈ A, ∀ i j, 0 ≤ M i j) : ∀ i j, 0 ≤ A.prod i j := by
  induction A with
  | nil =>
      intro i j
      by_cases hij : i = j <;> simp [hij]
  | cons M A ih =>
      intro i j
      rw [List.prod_cons, Matrix.mul_apply]
      exact Finset.sum_nonneg (fun a _ => mul_nonneg
        (hA M (by simp) i a) (ih (fun N hN => hA N (by simp [hN])) a j))

theorem matrixUnit_entry_nonneg {d : ℕ} (a b i j : Fin d) :
    0 ≤ (Matrix.single a b (1 : ℝ)) i j := by
  simp only [Matrix.single, Matrix.of_apply]
  positivity

theorem integral_nested_graphAtom_trace_nonneg {d m k j : ℕ}
    (τ : Fin k → Fin j → BipartiteShape)
    (L : ∀ a b, GraphLabels (τ a b) d m) :
    0 ≤ ∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun a => (List.ofFn (fun b => graphAtom (τ a b) (L a b) v)).prod)).prod.trace
      ∂gaussianSample d m := by
  classical
  let U (a : Fin k) (b : Fin j) : Mat d :=
    Matrix.single ((L a b).2 (τ a b).left) ((L a b).2 (τ a b).right) 1
  let P : Mat d := (List.ofFn (fun a => (List.ofFn (U a)).prod)).prod
  have hP : 0 ≤ P.trace := by
    apply Finset.sum_nonneg
    intro i _
    apply listProduct_entry_nonneg
    intro M hM x y
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hM
    apply listProduct_entry_nonneg
    intro N hN x' y'
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hN
    exact matrixUnit_entry_nonneg _ _ _ _
  have hprod (v : Fin m → Fin d → ℝ) :
      (List.ofFn (fun a => (List.ofFn (fun b => graphAtom (τ a b) (L a b) v)).prod)).prod.trace =
        (∏ a, ∏ b, (τ a b).labelingWeight v (L a b).1 (L a b).2) * P.trace := by
    simp only [graphAtom, matrixProduct_smul, Matrix.trace_smul]
    rfl
  simp_rw [hprod]
  rw [integral_mul_const]
  apply mul_nonneg _ hP
  simpa only [Fintype.prod_prod_type] using
    integral_prod_labelingWeight_nonneg (fun a : Fin k × Fin j => τ a.1 a.2)
      (fun a => L a.1 a.2)

def restrictChainLabels {d m n : ℕ} (τ : Fin (n+1) → FramedShape)
    (L : GraphLabels (chain (List.ofFn τ)).toShape d m) :
    ∀ i, GraphLabels (τ i).toShape d m := fun i =>
  ((actualEmbedding (n+1) τ i).square.trans L.1,
    (actualEmbedding (n+1) τ i).circle.trans L.2)

theorem restrictChainLabels_injective {d m n : ℕ} (τ : Fin (n+1) → FramedShape) :
    Function.Injective (restrictChainLabels (d := d) (m := m) τ) := by
  intro L K hLK
  apply Prod.ext
  · apply Function.Embedding.ext
    intro a
    obtain ⟨i,b,rfl⟩ := actual_square_cover (n+1) τ a
    exact congrArg (fun z : ∀ i, GraphLabels (τ i).toShape d m => (z i).1 b) hLK
  · apply Function.Embedding.ext
    intro a
    obtain ⟨i,b,rfl⟩ := actual_circle_cover (n+1) τ (by omega) a
    exact congrArg (fun z : ∀ i, GraphLabels (τ i).toShape d m => (z i).2 b) hLK

theorem graphAtom_chain_eq {d m n : ℕ} (τ : Fin (n+1) → FramedShape)
    (L : GraphLabels (chain (List.ofFn τ)).toShape d m)
    (v : Fin m → Fin d → ℝ) :
    graphAtom (chain (List.ofFn τ)).toShape L v =
      (List.ofFn (fun i => graphAtom (τ i).toShape (restrictChainLabels τ L i) v)).prod := by
  classical
  have hboundary : ∀ i : Fin n,
      (restrictChainLabels τ L i.castSucc).2 (τ i.castSucc).toShape.right =
        (restrictChainLabels τ L i.succ).2 (τ i.succ).toShape.left := by
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ n => exact HorizontalJoin.chainCircleLabels_consecutive n τ L.2
  have hleft : (restrictChainLabels τ L 0).2 (τ 0).toShape.left =
      L.2 (chain (List.ofFn τ)).toShape.left :=
    congrArg L.2 (actual_zero_left n τ)
  have hright : (restrictChainLabels τ L (Fin.last n)).2
      (τ (Fin.last n)).toShape.right = L.2 (chain (List.ofFn τ)).toShape.right :=
    congrArg L.2 (actual_last_right n τ)
  simp only [graphAtom]
  rw [matrixProduct_smul, matrixUnits_product, ite_eq_left hboundary, hleft, hright]
  rw [labelingWeight_actualChain]
  rfl

theorem finite_sum_le_of_injective {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (hf : Function.Injective f) (w : B → ℝ)
    (hw : ∀ b, 0 ≤ w b) : (∑ a, w (f a)) ≤ ∑ b, w b := by
  classical
  rw [← Finset.sum_image hf.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun b _ _ => hw b)

/-- The literal chain labels are a subset of the independent factor labels.
The inequality holds for an arbitrary ordered product of positive-length
chains, including different shapes in every position. -/
theorem integral_chainProduct_trace_le {d m k n : ℕ}
    (τ : Fin k → Fin (n+1) → FramedShape) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun a => (chain (List.ofFn (τ a))).toShape.matrix v)).prod.trace
        ∂gaussianSample d m) ≤
    ∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun a => (List.ofFn (fun b => (τ a b).toShape.matrix v)).prod)).prod.trace
        ∂gaussianSample d m := by
  classical
  let A := ∀ a : Fin k, GraphLabels (chain (List.ofFn (τ a))).toShape d m
  let B := ∀ a : Fin k, ∀ b : Fin (n+1), GraphLabels (τ a b).toShape d m
  let restrict : A → B := fun L a => restrictChainLabels (τ a) (L a)
  have hinj : Function.Injective restrict := by
    intro L K h
    funext a
    exact restrictChainLabels_injective (τ a) (congrFun h a)
  let value : B → ℝ := fun L => ∫ v : Fin m → Fin d → ℝ,
    (List.ofFn (fun a => (List.ofFn (fun b => graphAtom (τ a b).toShape (L a b) v)).prod)).prod.trace
      ∂gaussianSample d m
  have hvalue (L : B) : 0 ≤ value L := integral_nested_graphAtom_trace_nonneg
    (fun a b => (τ a b).toShape) L
  have hleft :
      (∫ v : Fin m → Fin d → ℝ,
        (List.ofFn (fun a => (chain (List.ofFn (τ a))).toShape.matrix v)).prod.trace
          ∂gaussianSample d m) = ∑ L : A, value (restrict L) := by
    have hexp (v : Fin m → Fin d → ℝ) :
        (List.ofFn (fun a => (chain (List.ofFn (τ a))).toShape.matrix v)).prod =
          ∑ L : A, (List.ofFn (fun a =>
            graphAtom (chain (List.ofFn (τ a))).toShape (L a) v)).prod := by
      simp_rw [graph_matrix_eq_sum_units]
      exact matrixProduct_sum
        (fun a : Fin k => GraphLabels (chain (List.ofFn (τ a))).toShape d m)
        (fun a L => graphAtom (chain (List.ofFn (τ a))).toShape L v)
    simp_rw [hexp, Matrix.trace_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro L _
      change (∫ v : Fin m → Fin d → ℝ,
        (List.ofFn (fun a => graphAtom (chain (List.ofFn (τ a))).toShape (L a) v)).prod.trace
          ∂gaussianSample d m) = value (restrict L)
      dsimp [value, restrict]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun v => by
        simp_rw [graphAtom_chain_eq])
    · intro L _
      exact (matrixProduct_trace_isPolyFn
        (fun a v => graphAtom (chain (List.ofFn (τ a))).toShape (L a) v)
        (fun a => graphAtom_entry_isPolyFn _ _)).integrable
  have hright :
      (∫ v : Fin m → Fin d → ℝ,
        (List.ofFn (fun a => (List.ofFn (fun b => (τ a b).toShape.matrix v)).prod)).prod.trace
          ∂gaussianSample d m) = ∑ L : B, value L := by
    have hinner (v : Fin m → Fin d → ℝ) (a : Fin k) :
        (List.ofFn (fun b => (τ a b).toShape.matrix v)).prod =
          ∑ L : ∀ b, GraphLabels (τ a b).toShape d m,
            (List.ofFn (fun b => graphAtom (τ a b).toShape (L b) v)).prod := by
      simp_rw [graph_matrix_eq_sum_units]
      exact matrixProduct_sum _ _
    have hexp (v : Fin m → Fin d → ℝ) :
        (List.ofFn (fun a => (List.ofFn (fun b => (τ a b).toShape.matrix v)).prod)).prod =
          ∑ L : B, (List.ofFn (fun a =>
            (List.ofFn (fun b => graphAtom (τ a b).toShape (L a b) v)).prod)).prod := by
      simp_rw [hinner]
      exact matrixProduct_sum
        (fun a : Fin k => ∀ b : Fin (n+1), GraphLabels (τ a b).toShape d m)
        (fun a L => (List.ofFn (fun b => graphAtom (τ a b).toShape (L b) v)).prod)
    simp_rw [hexp, Matrix.trace_sum]
    rw [integral_finsetSum]
    intro L _
    exact (matrixProduct_trace_isPolyFn
      (fun a v => (List.ofFn (fun b => graphAtom (τ a b).toShape (L a b) v)).prod)
      (fun a i j => matrixProduct_entry_isPolyFn
        (fun b v => graphAtom (τ a b).toShape (L a b) v)
        (fun b => graphAtom_entry_isPolyFn _ _) i j)).integrable
  rw [hleft, hright]
  exact finite_sum_le_of_injective restrict hinj value hvalue

end EllipsoidFitting.Graph.HorizontalChainMoments

end

/-! ## `varying_chain_moment_domination` -/

section

/-! # Releasing cross-child injectivity for varying chain lengths

Each factor keeps its literal source labels before the injection into the
independent child-label pool. Gaussian Hermite product moments are nonnegative,
so no absolute coefficient pool is paid when the child counts vary.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical NNReal ENNReal
namespace EllipsoidFitting.Graph.HorizontalChainMoments
open BipartiteShape FramedShape HorizontalChainGeometry OriginalEstimatesProof

theorem integral_varying_nested_graphAtom_trace_nonneg {d m k : ℕ} (j : Fin k → ℕ)
    (τ : ∀ a, Fin (j a) → BipartiteShape)
    (L : ∀ a b, GraphLabels (τ a b) d m) :
    0 ≤ ∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun a => (List.ofFn (fun b => graphAtom (τ a b) (L a b) v)).prod)).prod.trace
      ∂gaussianSample d m := by
  classical
  let U (a : Fin k) (b : Fin (j a)) : Mat d :=
    Matrix.single ((L a b).2 (τ a b).left) ((L a b).2 (τ a b).right) 1
  let P : Mat d := (List.ofFn (fun a => (List.ofFn (U a)).prod)).prod
  have hP : 0 ≤ P.trace := by
    apply Finset.sum_nonneg
    intro i _
    apply listProduct_entry_nonneg
    intro M hM x y
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hM
    apply listProduct_entry_nonneg
    intro N hN x' y'
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hN
    exact matrixUnit_entry_nonneg _ _ _ _
  have hprod (v : Fin m → Fin d → ℝ) :
      (List.ofFn (fun a => (List.ofFn (fun b => graphAtom (τ a b) (L a b) v)).prod)).prod.trace =
        (∏ a, ∏ b, (τ a b).labelingWeight v (L a b).1 (L a b).2) * P.trace := by
    simp only [graphAtom, matrixProduct_smul, Matrix.trace_smul]
    rfl
  simp_rw [hprod]
  rw [integral_mul_const]
  apply mul_nonneg _ hP
  simpa only [Fintype.prod_sigma] using
    integral_prod_labelingWeight_nonneg (fun a : Σ a : Fin k, Fin (j a) => τ a.1 a.2)
      (fun a => L a.1 a.2)

/-- The literal chain labels are a subset of the independent factor labels.
The inequality holds for an arbitrary ordered product of positive-length
chains, including different shapes in every position. -/
theorem integral_varying_chainProduct_trace_le {d m k : ℕ} (n : Fin k → ℕ)
    (τ : ∀ a, Fin (n a+1) → FramedShape) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun a => (chain (List.ofFn (τ a))).toShape.matrix v)).prod.trace
        ∂gaussianSample d m) ≤
    ∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun a => (List.ofFn (fun b => (τ a b).toShape.matrix v)).prod)).prod.trace
        ∂gaussianSample d m := by
  classical
  let A := ∀ a : Fin k, GraphLabels (chain (List.ofFn (τ a))).toShape d m
  let B := ∀ a : Fin k, ∀ b : Fin (n a+1), GraphLabels (τ a b).toShape d m
  let restrict : A → B := fun L a => restrictChainLabels (τ a) (L a)
  have hinj : Function.Injective restrict := by
    intro L K h
    funext a
    exact restrictChainLabels_injective (τ a) (congrFun h a)
  let value : B → ℝ := fun L => ∫ v : Fin m → Fin d → ℝ,
    (List.ofFn (fun a => (List.ofFn (fun b => graphAtom (τ a b).toShape (L a b) v)).prod)).prod.trace
      ∂gaussianSample d m
  have hvalue (L : B) : 0 ≤ value L := integral_varying_nested_graphAtom_trace_nonneg (fun a => n a+1)
    (fun a b => (τ a b).toShape) L
  have hleft :
      (∫ v : Fin m → Fin d → ℝ,
        (List.ofFn (fun a => (chain (List.ofFn (τ a))).toShape.matrix v)).prod.trace
          ∂gaussianSample d m) = ∑ L : A, value (restrict L) := by
    have hexp (v : Fin m → Fin d → ℝ) :
        (List.ofFn (fun a => (chain (List.ofFn (τ a))).toShape.matrix v)).prod =
          ∑ L : A, (List.ofFn (fun a =>
            graphAtom (chain (List.ofFn (τ a))).toShape (L a) v)).prod := by
      simp_rw [graph_matrix_eq_sum_units]
      exact matrixProduct_sum
        (fun a : Fin k => GraphLabels (chain (List.ofFn (τ a))).toShape d m)
        (fun a L => graphAtom (chain (List.ofFn (τ a))).toShape L v)
    simp_rw [hexp, Matrix.trace_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro L _
      change (∫ v : Fin m → Fin d → ℝ,
        (List.ofFn (fun a => graphAtom (chain (List.ofFn (τ a))).toShape (L a) v)).prod.trace
          ∂gaussianSample d m) = value (restrict L)
      dsimp [value, restrict]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun v => by
        simp_rw [graphAtom_chain_eq])
    · intro L _
      exact (matrixProduct_trace_isPolyFn
        (fun a v => graphAtom (chain (List.ofFn (τ a))).toShape (L a) v)
        (fun a => graphAtom_entry_isPolyFn _ _)).integrable
  have hright :
      (∫ v : Fin m → Fin d → ℝ,
        (List.ofFn (fun a => (List.ofFn (fun b => (τ a b).toShape.matrix v)).prod)).prod.trace
          ∂gaussianSample d m) = ∑ L : B, value L := by
    have hinner (v : Fin m → Fin d → ℝ) (a : Fin k) :
        (List.ofFn (fun b => (τ a b).toShape.matrix v)).prod =
          ∑ L : ∀ b, GraphLabels (τ a b).toShape d m,
            (List.ofFn (fun b => graphAtom (τ a b).toShape (L b) v)).prod := by
      simp_rw [graph_matrix_eq_sum_units]
      exact matrixProduct_sum _ _
    have hexp (v : Fin m → Fin d → ℝ) :
        (List.ofFn (fun a => (List.ofFn (fun b => (τ a b).toShape.matrix v)).prod)).prod =
          ∑ L : B, (List.ofFn (fun a =>
            (List.ofFn (fun b => graphAtom (τ a b).toShape (L a b) v)).prod)).prod := by
      simp_rw [hinner]
      exact matrixProduct_sum
        (fun a : Fin k => ∀ b : Fin (n a+1), GraphLabels (τ a b).toShape d m)
        (fun a L => (List.ofFn (fun b => graphAtom (τ a b).toShape (L b) v)).prod)
    simp_rw [hexp, Matrix.trace_sum]
    rw [integral_finsetSum]
    intro L _
    exact (matrixProduct_trace_isPolyFn
      (fun a v => (List.ofFn (fun b => graphAtom (τ a b).toShape (L a b) v)).prod)
      (fun a i j => matrixProduct_entry_isPolyFn
        (fun b v => graphAtom (τ a b).toShape (L a b) v)
        (fun b => graphAtom_entry_isPolyFn _ _) i j)).integrable
  rw [hleft, hright]
  exact finite_sum_le_of_injective restrict hinj value hvalue

end EllipsoidFitting.Graph.HorizontalChainMoments

end
