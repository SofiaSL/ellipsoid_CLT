import graph.small_coefficient_word_budget
import graph.horizontal.stem_proper_expansion
import graph.variance.seminorm
import graph.vertical.gaussian.chaos_closure
import random_matrix.gaussian
import graph.hermite_geometry

/-!
# Chaos membership

This module collects the following parts, each in its own section:

- `degree_slices`
- `chaos_membership`
-/

/-! ## `degree_slices` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HomogeneousSourceSlices
open Quantitative ProperRecursion Cactus IsomorphismReduction HorizontalStemExpansion HorizontalSpaceSupport

/-- Total cost is constant on the actual boundary-preserving graph class. -/
theorem cost_eq_of_iso {t u : DerivationTree}
    (e : BipartiteShape.Iso (encode t).toShape (encode u).toShape) : t.cost=u.cost := by
  simpa only [Fintype.card_fin,FramedShape.toShape_squares,encode_squares] using
    Fintype.card_congr e.square

theorem leadingCovariance_eq_zero_of_cost_ne (γ : ℝ) {t u : DerivationTree}
    (h : t.cost≠u.cost) : Cactus.leadingCovariance γ t u=0 := by
  have hz : Fintype.card (BipartiteShape.Iso (encode t).toShape (encode u).toShape)=0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun e=>h (cost_eq_of_iso e)⟩
  simp only [Cactus.leadingCovariance,hz,Nat.cast_zero,zero_mul]

noncomputable def graphClassCost : Cactus.GraphClass→ℕ :=
  Quotient.lift DerivationTree.cost (fun _ _ h=>cost_eq_of_iso (Classical.choice h))

@[simp] theorem graphClassCost_graphClass (t : DerivationTree) :
    graphClassCost (Cactus.graphClass t)=t.cost := rfl

private theorem mapDomain_filter_comap {A B : Type*} (e : A→ B) (p : B→ Prop)
    [DecidablePred p] (f : A→₀ ℝ) :
    Finsupp.mapDomain e (f.filter (fun a=>p (e a)))=(Finsupp.mapDomain e f).filter p := by
  induction f using Finsupp.induction_linear with
  | zero =>simp only [Finsupp.filter_zero,Finsupp.mapDomain_zero]
  | add f g hf hg =>simp only [Finsupp.filter_add,Finsupp.mapDomain_add,hf,hg]
  | single a c =>
    by_cases h : p (e a)
    · simp [h]
    · simp [h]

private theorem mapDomain_filter_of_support {A B : Type*} (e : A→ B)
    (p : A→ Prop) (q : B→ Prop) [DecidablePred p] [DecidablePred q] (f : A→₀ ℝ)
    (hp : ∀a∈f.support,p a↔q (e a)) :
    Finsupp.mapDomain e (f.filter p)=(Finsupp.mapDomain e f).filter q := by
  have hf : f.filter p=f.filter (fun a=>q (e a)) := by
    ext a
    by_cases ha : a∈f.support
    · simp only [Finsupp.filter_apply,hp a ha]
    · simp only [Finsupp.filter_apply,Finsupp.notMem_support_iff.mp ha,ite_self]
  rw [hf]
  exact mapDomain_filter_comap e q f

/-- Actual tree-degree slice, retaining signed coefficients inside each
complete isomorphism class before any absolute value. -/
noncomputable def treeCostSlice (f : DerivationTree→₀ ℝ) (n : ℕ) :=
  by classical exact f.filter (fun t=>t.cost=n)

@[simp] theorem treeCostSlice_apply (f : DerivationTree→₀ ℝ) (n : ℕ) (t : DerivationTree) :
    treeCostSlice f n t=if t.cost=n then f t else 0 := by
  by_cases h : t.cost=n <;> simp [treeCostSlice,h]

@[simp] theorem treeCostSlice_support (f : DerivationTree→₀ ℝ) (n : ℕ) :
    (treeCostSlice f n).support=f.support.filter (fun t=>t.cost=n) := by
  ext t
  simp only [treeCostSlice,Finsupp.support_filter,Finset.mem_filter]

theorem treeCostSlice_support_subset (f : DerivationTree→₀ ℝ) (n : ℕ) :
    (treeCostSlice f n).support⊆f.support := Finset.filter_subset _ _

theorem finiteCoefficientL1_filter_le {A : Type*} (f : A→₀ ℝ) (p : A→ Prop)
    [DecidablePred p] :
    finiteCoefficientL1 (f.filter p)≤ finiteCoefficientL1 f := by
  unfold finiteCoefficientL1
  rw [Finsupp.sum_filter_index,Finsupp.support_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun a ha hna=>abs_nonneg (f a))

theorem treeCostSlice_l1_le (f : DerivationTree→₀ ℝ) (n : ℕ) :
    finiteCoefficientL1 (treeCostSlice f n)≤ finiteCoefficientL1 f :=
  finiteCoefficientL1_filter_le f (fun t=>t.cost=n)

theorem treeCostSlice_classes (f : DerivationTree→₀ ℝ) (n : ℕ) :
    Finsupp.mapDomain Cactus.graphClass (treeCostSlice f n)=
      (Finsupp.mapDomain Cactus.graphClass f).filter (fun C=>graphClassCost C=n) :=
  by
    have h := mapDomain_filter_comap Cactus.graphClass (fun C=>graphClassCost C=n) f
    simp only [graphClassCost_graphClass] at h
    exact h

/-- Unequal-degree sectors are orthogonal even for signed, uncollected
coefficients. The complete within-degree graph-class cancellation is kept. -/
theorem leadingVariance_treeCostSlice_le (f : DerivationTree→₀ ℝ) (n : ℕ)
    {γ : ℝ} (hγ : 0≤γ) : leadingVariance γ (treeCostSlice f n)≤ leadingVariance γ f := by
  rw [leadingVariance_eq_classSum,leadingVariance_eq_classSum,treeCostSlice_classes,
    Finsupp.sum_filter_index,Finsupp.support_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun C hC hn=>mul_nonneg (Cactus.classWeight_nonneg hγ C) (sq_nonneg _))

theorem sqrt_variance_treeCostSlice_le (f : DerivationTree→₀ ℝ) (n : ℕ)
    {γ : ℝ} (hγ : 0≤γ) :
    Real.sqrt (leadingVariance γ (treeCostSlice f n))≤ Real.sqrt (leadingVariance γ f) :=
  Real.sqrt_le_sqrt (leadingVariance_treeCostSlice_le f n hγ)

theorem sum_treeCostSlice (f : DerivationTree→₀ ℝ) (S : ℕ)
    (hS : ∀t∈f.support,t.cost≤ S) :
    (∑n∈Finset.range (S+1),treeCostSlice f n)=f := by
  ext t
  change (Finsupp.applyAddHom t) (∑n∈Finset.range (S+1),treeCostSlice f n)=f t
  rw [map_sum]
  change (∑n∈Finset.range (S+1),treeCostSlice f n t)=f t
  simp_rw [treeCostSlice_apply]
  by_cases ht : t∈f.support
  · have h:=hS t ht
    simp [Finset.mem_range,h,eq_comm]
  · simp only [Finsupp.notMem_support_iff.mp ht,ite_self,Finset.sum_const_zero]

theorem sum_treeCostSlice_l1 (f : DerivationTree→₀ ℝ) (S : ℕ)
    (hS : ∀t∈f.support,t.cost≤ S) :
    (∑n∈Finset.range (S+1),finiteCoefficientL1 (treeCostSlice f n))=finiteCoefficientL1 f := by
  have he (n : ℕ) : finiteCoefficientL1 (treeCostSlice f n)=
      ∑t∈f.support,if t.cost=n then |f t| else 0 := by
    simp only [finiteCoefficientL1,treeCostSlice,Finsupp.sum_filter_index,Finsupp.support_filter,
      Finset.sum_filter]
  simp_rw [he]
  rw [Finset.sum_comm]
  change (∑t∈f.support,∑n∈Finset.range (S+1),if t.cost=n then |f t| else 0)=
    ∑t∈f.support,|f t|
  apply Finset.sum_congr rfl
  intro t ht
  have h:=hS t ht
  simp [Finset.mem_range,h,eq_comm]

/-- The actual original source slice is indexed by its square count.
For a proper horizontal source that is one quarter of its Fourier degree. -/
noncomputable def framedSquareSlice (H : FramedCombination) (n : ℕ) : FramedCombination :=
  by classical exact H.filter (fun τ=>τ.squares=n)

theorem framedSquareSlice_l1_le (H : FramedCombination) (n : ℕ) :
    finiteCoefficientL1 (framedSquareSlice H n)≤ finiteCoefficientL1 H :=
  finiteCoefficientL1_filter_le H (fun τ=>τ.squares=n)

theorem horizontalStemTree_cost_of_proper (k : ℕ) {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) : (horizontalStemTree k τ).cost=τ.squares+k+1 := by
  calc
    _=(Cactus.encode (horizontalStemTree k τ)).squares:=(Cactus.encode_squares _).symm
    _=k+τ.wrap.squares:=by rw [horizontalStemTree_encode k hτ,FramedShape.stem_squares]
    _=_:=by change k+(τ.squares+1)=τ.squares+k+1;omega

/-- The actual source-degree filter commutes with its literal stem
pushforward, including every original coefficient and every signed collision. -/
theorem horizontalStemExpansion_squareSlice (H : FramedCombination)
    (hH : ∀τ∈H.support,ProperHorizontalShape τ) (n k : ℕ) :
    horizontalStemExpansion (framedSquareSlice H n) k=
      treeCostSlice (horizontalStemExpansion H k) (n+k+1) := by
  unfold horizontalStemExpansion framedSquareSlice treeCostSlice
  apply mapDomain_filter_of_support (horizontalStemTree k) (fun τ=>τ.squares=n)
    (fun t=>t.cost=n+k+1) H
  intro τ hτ
  rw [horizontalStemTree_cost_of_proper k (hH τ hτ)]
  omega

theorem leadingVariance_framedSquareSlice_le (H : FramedCombination)
    (hH : ∀τ∈H.support,ProperHorizontalShape τ) (n k : ℕ) {γ : ℝ} (hγ : 0≤γ) :
    leadingVariance γ (horizontalStemExpansion (framedSquareSlice H n) k)≤
      leadingVariance γ (horizontalStemExpansion H k) := by
  rw [horizontalStemExpansion_squareSlice H hH]
  exact leadingVariance_treeCostSlice_le _ _ hγ

theorem sqrt_variance_framedSquareSlice_le (H : FramedCombination)
    (hH : ∀τ∈H.support,ProperHorizontalShape τ) (n k : ℕ) {γ : ℝ} (hγ : 0≤γ) :
    Real.sqrt (leadingVariance γ (horizontalStemExpansion (framedSquareSlice H n) k))≤
      Real.sqrt (leadingVariance γ (horizontalStemExpansion H k)) :=
  Real.sqrt_le_sqrt (leadingVariance_framedSquareSlice_le H hH n k hγ)

end EllipsoidFitting.Graph.HomogeneousSourceSlices

end

/-! ## `chaos_membership` -/

section

open Polynomial Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.GaussianGraphChaos
open GaussianMehler Quantitative

/-- The original graph degrees, extended by zero at every unused actual
sample-coordinate label. Injectivity preserves each occupied degree. -/
noncomputable def extendDegree {I σ : Type*} (label : I ↪ σ) (n : I → ℕ) : σ → ℕ :=
  Function.extend label n (fun _ => 0)

@[simp] theorem extendDegree_apply {I σ : Type*} (label : I ↪ σ) (n : I → ℕ) (i : I) :
    extendDegree label n (label i) = n i := label.injective.extend_apply n (fun _ => 0) i

theorem extendDegree_of_notMem_range {I σ : Type*} (label : I ↪ σ) (n : I → ℕ)
    (i : σ) (hi : i ∉ Set.range label) : extendDegree label n i = 0 :=
  Function.extend_apply' n (fun _ => 0) i hi

theorem extendDegree_sum {I σ : Type*} [Fintype I] [Fintype σ]
    (label : I ↪ σ) (n : I → ℕ) :
    (∑ i : σ, extendDegree label n i) = ∑ i : I, n i := by
  have hz (i : σ) (_hi : i ∈ (Finset.univ : Finset σ))
      (hnot : i ∉ (Finset.univ : Finset I).map label) : extendDegree label n i = 0 := by
    apply extendDegree_of_notMem_range
    rintro ⟨a, ha⟩
    exact hnot (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, ha⟩)
  calc
    _ = ∑ i ∈ (Finset.univ : Finset I).map label, extendDegree label n i :=
      (Finset.sum_subset (Finset.subset_univ _) hz).symm
    _ = _ := by rw [Finset.sum_map]; simp only [extendDegree_apply]

/-- The tensor on all actual coordinates is exactly the original
injectively labeled Hermite product; unused coordinates contribute 1. -/
theorem hermiteTensorPolynomial_extendDegree {I σ : Type*} [Fintype I] [Fintype σ]
    (d : ℕ) (label : I ↪ σ) (n : I → ℕ) :
    hermiteTensorPolynomial d (extendDegree label n) =
      ∏ i : I, aeval (MvPolynomial.X (label i) : MvPolynomial σ ℝ) (sampleHermite d (n i)) := by
  have hz (i : σ) (_hi : i ∈ (Finset.univ : Finset σ))
      (hnot : i ∉ (Finset.univ : Finset I).map label) :
      aeval (MvPolynomial.X i : MvPolynomial σ ℝ)
        (sampleHermite d (extendDegree label n i)) = 1 := by
    have hi : i ∉ Set.range label := by
      rintro ⟨a, ha⟩
      exact hnot (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, ha⟩)
    rw [extendDegree_of_notMem_range label n i hi, sampleHermite_zero, map_one]
  unfold hermiteTensorPolynomial
  calc
    _ = ∏ i ∈ (Finset.univ : Finset I).map label,
        aeval (MvPolynomial.X i : MvPolynomial σ ℝ)
          (sampleHermite d (extendDegree label n i)) :=
      (Finset.prod_subset (Finset.subset_univ _) hz).symm
    _ = _ := by rw [Finset.prod_map]; simp only [extendDegree_apply]

theorem injective_hermite_product_mem_chaosSubmodule
    {I σ : Type*} [Fintype I] [Fintype σ]
    (d : ℕ) (label : I ↪ σ) (n : I → ℕ) :
    (∏ i : I, aeval (MvPolynomial.X (label i) : MvPolynomial σ ℝ) (sampleHermite d (n i))) ∈
      chaosSubmodule d (∑ i : I, n i) := by
  rw [← hermiteTensorPolynomial_extendDegree d label n]
  simpa only [extendDegree_sum] using hermiteTensor_mem_chaosSubmodule d (extendDegree label n)

/-- Literal natural Fourier degree of the original graph, with no
regularity or proper-source assumption. -/
noncomputable def graphChaosDegree (τ : BipartiteShape) : ℕ :=
  ∑ a : Fin τ.squares, ∑ b : Fin τ.circles, τ.index a b

theorem labelingPolynomial_mem_chaosSubmodule (τ : BipartiteShape) {d m : ℕ}
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    (∏ a : Fin τ.squares, ∏ b : Fin τ.circles,
      aeval (MvPolynomial.X (s a, c b) : MvPolynomial (Fin m × Fin d) ℝ)
        (sampleHermite d (τ.index a b))) ∈ chaosSubmodule d (graphChaosDegree τ) := by
  let label : (Fin τ.squares × Fin τ.circles) ↪ (Fin m × Fin d) :=
    ⟨fun x => (s x.1, c x.2), fun x y h =>
      Prod.ext (s.injective (congrArg Prod.fst h)) (c.injective (congrArg Prod.snd h))⟩
  have hlabel (a : Fin τ.squares) (b : Fin τ.circles) : label (a, b) = (s a, c b) := rfl
  have h := injective_hermite_product_mem_chaosSubmodule d label (fun x => τ.index x.1 x.2)
  simpa only [Fintype.prod_prod_type, Fintype.sum_prod_type, graphChaosDegree, hlabel] using h

/-- Every actual graph matrix entry belongs to its exact finite Gaussian
chaos. All original injective row/coordinate labels are retained. -/
theorem matrixPolynomial_mem_chaosSubmodule (τ : BipartiteShape) (d m : ℕ) (i j : Fin d) :
    τ.matrixPolynomial d m i j ∈ chaosSubmodule d (graphChaosDegree τ) := by
  unfold BipartiteShape.matrixPolynomial
  apply Submodule.sum_mem
  intro s _
  apply Submodule.sum_mem
  intro c _
  split_ifs
  · exact labelingPolynomial_mem_chaosSubmodule τ s c
  · exact Submodule.zero_mem _

theorem framed_regular_graphChaosDegree (τ : FramedShape) (hτ : τ.RegularColumns) :
    graphChaosDegree τ.toShape = 2 * τ.interior + 2 := FramedShape.fourierDegree_eq hτ

theorem framed_regular_graphChaosDegree_le_two_vertexCount
    (τ : FramedShape) (hτ : τ.RegularColumns) :
    graphChaosDegree τ.toShape ≤ 2 * τ.toShape.vertexCount := by
  rw [framed_regular_graphChaosDegree τ hτ]
  change 2 * τ.interior + 2 ≤ 2 * (τ.squares + (τ.interior + 2))
  omega

theorem encoded_graphChaosDegree (t : DerivationTree) :
    graphChaosDegree (Cactus.encode t).toShape = 4 * t.cost := Cactus.encode_fourierDegree_eq t

end EllipsoidFitting.Graph.GaussianGraphChaos

end
