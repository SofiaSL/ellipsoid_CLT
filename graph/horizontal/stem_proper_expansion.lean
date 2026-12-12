import graph.horizontal.mp_signed_graph_telescope
import graph.horizontal.space_support
import graph.labeling_isomorphism

/-! # Exact proper expansion of an actual horizontal stem

Each actual horizontal source is an ordered chain with at least two proper
children. Wrapping that chain and adding n backbone gadgets is precisely the
proper node with label n and the same children. Pushing the original finite
coefficients forward contracts L1, even when distinct source descriptions
have the same image. No multiplicity or tuple-count factor is inserted.
-/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalStemExpansion
open Quantitative ProperRecursion HorizontalSpaceSupport HorizontalMPEvolution
  VerticalRepeatedRowSplit IsomorphismReduction

private theorem exists_proper_children {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    ∃ ts : List DerivationTree,2≤ ts.length ∧ (∀ t∈ts,Cactus.Proper t) ∧
      τ=FramedShape.chain (ts.map Cactus.encode) := by
  obtain ⟨j,hj,ts,hp,he⟩ := hτ
  refine ⟨List.ofFn ts,?_,?_,?_⟩
  · simpa only [List.length_ofFn] using hj
  · intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact hp i
  · simpa only [List.map_ofFn,Function.comp_def] using he

/-- The chosen tree changes only the root backbone label. The fallback is
used outside the actual horizontal grammar and never contributes to a
horizontal-space source expansion. -/
noncomputable def horizontalStemTree (n : ℕ) (τ : FramedShape) : DerivationTree :=
  if hτ : ProperHorizontalShape τ then
    .node n (Classical.choose (exists_proper_children hτ)) else .node n []

theorem horizontalStemTree_proper (n : ℕ) (τ : FramedShape) :
    Cactus.Proper (horizontalStemTree n τ) := by
  by_cases hτ : ProperHorizontalShape τ
  · rw [horizontalStemTree,dite_eq_left hτ]
    exact Cactus.Proper.branch n _ (Classical.choose_spec (exists_proper_children hτ)).1
      (Classical.choose_spec (exists_proper_children hτ)).2.1
  · rw [horizontalStemTree,dite_eq_right hτ]
    exact Cactus.Proper.leaf n

/-- This is literal equality of framed shapes, rather than an assumed
isomorphism or a matrix-only replacement. A source has at least two children,
so the new node is a proper branching node at every backbone label n. -/
theorem horizontalStemTree_encode (n : ℕ) {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) :
    Cactus.encode (horizontalStemTree n τ)=FramedShape.stem n τ.wrap := by
  let ts := Classical.choose (exists_proper_children hτ)
  have hs : 2≤ ts.length ∧ (∀ t∈ts,Cactus.Proper t) ∧
      τ=FramedShape.chain (ts.map Cactus.encode) :=
    Classical.choose_spec (exists_proper_children hτ)
  have hne : ts.map Cactus.encode≠[] := by
    intro h
    have hh := congrArg List.length h
    simp only [List.length_map,List.length_nil] at hh
    omega
  have ht : FramedShape.terminal (ts.map Cactus.encode)=
      (FramedShape.chain (ts.map Cactus.encode)).wrap := by
    cases he : ts.map Cactus.encode with
    | nil => exact (hne he).elim
    | cons t ts => rfl
  rw [horizontalStemTree,dite_eq_left hτ,Cactus.encode]
  change FramedShape.stem n (FramedShape.terminal (ts.map Cactus.encode))=
    FramedShape.stem n τ.wrap
  rw [ht,←hs.2.2]

/-- The exact coefficient pushforward of the original source. Coincident
images are added by mapDomain, retaining the original signed coefficients. -/
noncomputable def horizontalStemExpansion (H : FramedCombination) (n : ℕ) :
    DerivationTree →₀ ℝ := Finsupp.mapDomain (horizontalStemTree n) H

theorem horizontalStemExpansion_apply (H : FramedCombination) (n : ℕ)
    (t : DerivationTree) :
    horizontalStemExpansion H n t=
      ∑ τ∈H.support,if horizontalStemTree n τ=t then H τ else 0 := by
  simp [horizontalStemExpansion,Finsupp.mapDomain,Finsupp.sum,Finsupp.single_apply,eq_comm]

/-- There is no multiplicity loss: the original coefficient L1 is retained. -/
theorem horizontalStemExpansion_l1_le (H : FramedCombination) (n : ℕ) :
    finiteCoefficientL1 (horizontalStemExpansion H n)≤ finiteCoefficientL1 H :=
  finiteCoefficientL1_mapDomain_le (horizontalStemTree n) H

theorem horizontalStemExpansion_support_proper (H : FramedCombination) (n : ℕ) :
    ∀ t∈(horizontalStemExpansion H n).support,Cactus.Proper t := by
  intro t ht
  obtain ⟨τ,_hτ,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  exact horizontalStemTree_proper n τ

/-- Exact evaluation at every dimension and sample count, with no finite
label correction hidden in the coefficient vector. -/
theorem evaluate_horizontalStemExpansion_of_support {d m : ℕ} (H : FramedCombination)
    (hgrammar : ∀ τ∈H.support,ProperHorizontalShape τ) (v : Fin m → Fin d → ℝ) (n : ℕ) :
    evaluate v (horizontalStemExpansion H n)=horizontalStem H v n := by
  unfold horizontalStemExpansion evaluate
  rw [Finsupp.linearCombination_mapDomain]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,horizontalStem,Function.comp_def]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [horizontalStemTree_encode n (hgrammar τ hτ)]
  rfl

/-- Horizontal-space membership supplies the literal source grammar. -/
theorem evaluate_horizontalStemExpansion {d m : ℕ} (H : FramedCombination)
    (hH : H∈horizontalSpace) (v : Fin m → Fin d → ℝ) (n : ℕ) :
    evaluate v (horizontalStemExpansion H n)=horizontalStem H v n :=
  evaluate_horizontalStemExpansion_of_support H (horizontalSpace_support hH) v n

private theorem wrap_vertices (τ : FramedShape) :
    τ.wrap.toShape.vertexCount=τ.toShape.vertexCount+3 := by
  simp only [BipartiteShape.vertexCount,FramedShape.toShape_squares,
    FramedShape.toShape_circles,FramedShape.wrap]
  omega

private theorem stem_vertices (n : ℕ) (τ : FramedShape) :
    (FramedShape.stem n τ).toShape.vertexCount=τ.toShape.vertexCount+3*n := by
  induction n with
  | zero => simp only [FramedShape.stem,Nat.mul_zero,Nat.add_zero]
  | succ n ih => rw [FramedShape.stem,wrap_vertices,ih];omega

/-- Exact vertex count before replacing the source size by an upper bound. -/
theorem horizontalStemTree_vertexCount (n : ℕ) {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) :
    (Cactus.encode (horizontalStemTree n τ)).toShape.vertexCount=
      τ.toShape.vertexCount+3*(n+1) := by
  rw [horizontalStemTree_encode n hτ,stem_vertices,wrap_vertices]
  omega

/-- The exact stem adds three vertices for its initial wrap and each of its
n additional backbone gadgets, at the actual source cutoff. -/
theorem horizontalStemExpansion_support_vertexCount_of_support (H : FramedCombination)
    (hgrammar : ∀ τ∈H.support,ProperHorizontalShape τ) (Dv n : ℕ)
    (hsize : ∀ τ∈H.support,τ.toShape.vertexCount≤ Dv) :
    ∀ t∈(horizontalStemExpansion H n).support,
      (Cactus.encode t).toShape.vertexCount≤ Dv+3*(n+1) := by
  intro t ht
  obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  rw [horizontalStemTree_vertexCount n (hgrammar τ hτ)]
  exact Nat.add_le_add_right (hsize τ hτ) _

/-- The actual horizontal-space source has the same explicit cap. -/
theorem horizontalStemExpansion_support_vertexCount (H : FramedCombination)
    (hH : H∈horizontalSpace) (Dv n : ℕ)
    (hsize : ∀ τ∈H.support,τ.toShape.vertexCount≤ Dv) :
    ∀ t∈(horizontalStemExpansion H n).support,
      (Cactus.encode t).toShape.vertexCount≤ Dv+3*(n+1) :=
  horizontalStemExpansion_support_vertexCount_of_support H (horizontalSpace_support hH) Dv n hsize

/-- Supportwise grammar is enough, including after arbitrary literal source
coefficient reweighting. Weighted horizontal-space membership is unnecessary. -/
theorem exists_horizontalStem_proper_expansion_of_support (H : FramedCombination)
    (hgrammar : ∀ τ∈H.support,ProperHorizontalShape τ) (Dv n : ℕ)
    (hsize : ∀ τ∈H.support,τ.toShape.vertexCount≤ Dv) :
    ∃ f : DerivationTree →₀ ℝ,finiteCoefficientL1 f≤ finiteCoefficientL1 H ∧
      (∀ t∈f.support,Cactus.Proper t) ∧
      (∀ t∈f.support,(Cactus.encode t).toShape.vertexCount≤ Dv+3*(n+1)) ∧
      ∀ (d m : ℕ) (v : Fin m → Fin d → ℝ),evaluate v f=horizontalStem H v n := by
  refine ⟨horizontalStemExpansion H n,horizontalStemExpansion_l1_le H n,
    horizontalStemExpansion_support_proper H n,
    horizontalStemExpansion_support_vertexCount_of_support H hgrammar Dv n hsize,?_⟩
  intro d m v
  exact evaluate_horizontalStemExpansion_of_support H hgrammar v n

/-- A directly usable proper graph expansion for all finite-label source
corrections. The coefficient bound is unchanged; the vertex cap is explicit. -/
theorem exists_horizontalStem_proper_expansion (H : FramedCombination)
    (hH : H∈horizontalSpace) (Dv n : ℕ)
    (hsize : ∀ τ∈H.support,τ.toShape.vertexCount≤ Dv) :
    ∃ f : DerivationTree →₀ ℝ,finiteCoefficientL1 f≤ finiteCoefficientL1 H ∧
      (∀ t∈f.support,Cactus.Proper t) ∧
      (∀ t∈f.support,(Cactus.encode t).toShape.vertexCount≤ Dv+3*(n+1)) ∧
      ∀ (d m : ℕ) (v : Fin m → Fin d → ℝ),evaluate v f=horizontalStem H v n := by
  refine ⟨horizontalStemExpansion H n,horizontalStemExpansion_l1_le H n,
    horizontalStemExpansion_support_proper H n,
    horizontalStemExpansion_support_vertexCount H hH Dv n hsize,?_⟩
  intro d m v
  exact evaluate_horizontalStemExpansion H hH v n

end EllipsoidFitting.Graph.HorizontalStemExpansion
