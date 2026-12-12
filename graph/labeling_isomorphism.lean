import graph.variance.classes
import graph.coefficient_bounds
import graph.horizontal.scaling
import graph.iso_gluing
import graph.hermite_geometry
import graph.cactus

/-!
# Labeling isomorphism

This module collects the following parts, each in its own section:

- `iso_reduction`: Collection of an expansion by concrete graph isomorphism
- `labeling_isomorphism`: Matching Fourier labelings and genuine graph isomorphisms
-/

/-! ## `iso_reduction` -/

section

/-!
# Collection of an expansion by concrete graph isomorphism

The representative of a class is chosen in the original support whenever the
class occurs there. Signed coefficients are then added at that representative.
Besides preserving the matrix and leading variance, this collection preserves
every evaluated horizontal chain, including the zero-arity chain.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.IsomorphismReduction

open Quantitative ProperRecursion

noncomputable def supportRepresentative (f : DerivationTree →₀ ℝ)
    (C : Cactus.GraphClass) : DerivationTree :=
  if h : ∃ t ∈ f.support, Cactus.graphClass t = C then Classical.choose h else C.out

theorem representative_class (f : DerivationTree →₀ ℝ) (C : Cactus.GraphClass) :
    Cactus.graphClass (supportRepresentative f C) = C := by
  classical
  unfold supportRepresentative
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · exact Quotient.out_eq C

theorem representative_mem (f : DerivationTree →₀ ℝ) {t : DerivationTree}
    (ht : t ∈ f.support) :
    supportRepresentative f (Cactus.graphClass t) ∈ f.support := by
  classical
  have h : ∃ u ∈ f.support, Cactus.graphClass u = Cactus.graphClass t := ⟨t, ht, rfl⟩
  simp only [supportRepresentative, dite_eq_left h]
  exact (Classical.choose_spec h).1

noncomputable def collect (f : DerivationTree →₀ ℝ) : DerivationTree →₀ ℝ :=
  Finsupp.mapDomain (fun t => supportRepresentative f (Cactus.graphClass t)) f

theorem collect_support (f : DerivationTree →₀ ℝ) : (collect f).support ⊆ f.support := by
  classical
  intro t ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  exact representative_mem f hu

theorem finiteCoefficientL1_mapDomain_le {α β : Type*} (r : α → β) (f : α →₀ ℝ) :
    finiteCoefficientL1 (Finsupp.mapDomain r f) ≤ finiteCoefficientL1 f := by
  classical
  unfold Finsupp.mapDomain
  exact (finiteCoefficientL1_sum_le f.support (fun t => Finsupp.single (r t) (f t))).trans_eq
    (by
      change (∑ t ∈ f.support, finiteCoefficientL1 (Finsupp.single (r t) (f t))) =
        ∑ t ∈ f.support, |f t|
      simp only [finiteCoefficientL1_single])

theorem collect_reduced (f : DerivationTree →₀ ℝ) :
    ∀ t ∈ (collect f).support, ∀ u ∈ (collect f).support,
      Nonempty (BipartiteShape.Iso (Cactus.encode t).toShape
        (Cactus.encode u).toShape) → t = u := by
  classical
  intro t ht u hu htu
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
  have hclass := (Cactus.graphClass_eq_iff _ _).mpr htu
  have hclass' : Cactus.graphClass a = Cactus.graphClass b := by
    simpa only [representative_class] using hclass
  exact congrArg (supportRepresentative f) hclass'

theorem leadingVariance_eq_classSum (z : ℝ) (f : DerivationTree →₀ ℝ) :
    leadingVariance z f = (Finsupp.mapDomain Cactus.graphClass f).sum
      (fun C a => Cactus.classWeight z C * a ^ 2) := by
  classical
  rw [leadingVariance_eq_sum_class_squares,
    Finsupp.sum_of_support_subset _ Finsupp.mapDomain_support _ (by simp)]
  apply Finset.sum_congr rfl
  intro C hC
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hC
  rw [Finsupp.mapDomain_apply_eq_sum]

theorem collect_classes (f : DerivationTree →₀ ℝ) :
    Finsupp.mapDomain Cactus.graphClass (collect f) =
      Finsupp.mapDomain Cactus.graphClass f := by
  classical
  unfold collect
  rw [← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_congr (fun t _ => representative_class f _)

theorem collect_variance (z : ℝ) (f : DerivationTree →₀ ℝ) :
    leadingVariance z (collect f) = leadingVariance z f := by
  simp only [leadingVariance_eq_classSum, collect_classes]

theorem collect_evaluate (f : DerivationTree →₀ ℝ) (d m : ℕ)
    (v : Fin m → Fin d → ℝ) : evaluate v (collect f) = evaluate v f := by
  classical
  unfold collect evaluate
  rw [Finsupp.linearCombination_mapDomain]
  apply congrArg (fun K : DerivationTree → Mat d => Finsupp.linearCombination ℝ K f)
  funext t
  exact (Classical.choice ((Cactus.graphClass_eq_iff _ _).mp
    (representative_class f (Cactus.graphClass t)))).matrix_eq v

section WordSum

variable {α β M : Type*} [AddCommMonoid M] [Module ℝ M]

/-- Iterated finite multilinear sum, with a list-valued kernel. -/
noncomputable def wordSum (f : α →₀ ℝ) (K : List α → M) : ℕ → M
  | 0 => K []
  | n + 1 => f.sum (fun a c => c • wordSum f (fun ts => K (a :: ts)) n)

theorem wordSum_mapDomain (r : α → β) (f : α →₀ ℝ) (K : List β → M) (n : ℕ) :
    wordSum (Finsupp.mapDomain r f) K n =
      wordSum f (fun ts => K (ts.map r)) n := by
  classical
  induction n generalizing K with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum, ih]
    exact Finsupp.sum_mapDomain_index
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem wordSum_eq_tuple (f : α →₀ ℝ) (K : List α → M) (n : ℕ) :
    wordSum f K n = ∑ children : Fin n → f.support,
      (∏ i, f (children i).val) • K (List.ofFn (fun i => (children i).val)) := by
  classical
  induction n generalizing K with
  | zero => simp [wordSum]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => f.support))]
    simp only [Fintype.sum_prod_type, Fin.consEquiv_apply]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, mul_smul]
    simp only [wordSum, ih, Finsupp.sum, Finset.smul_sum]
    exact (Finset.sum_attach _ _).symm

end WordSum

theorem chain_map_iso (f : DerivationTree →₀ ℝ) (ts : List DerivationTree) :
    Nonempty (BipartiteShape.Iso
      (FramedShape.chain (ts.map (fun t =>
        Cactus.encode (supportRepresentative f (Cactus.graphClass t))))).toShape
      (FramedShape.chain (ts.map Cactus.encode)).toShape) := by
  induction ts with
  | nil => exact ⟨BipartiteShape.Iso.refl _⟩
  | cons t ts ih =>
    have ht := (Cactus.graphClass_eq_iff _ _).mp
      (representative_class f (Cactus.graphClass t))
    cases ts with
    | nil => exact ht
    | cons u us => exact ⟨FramedShape.joinCongrIso (Classical.choice ht) (Classical.choice ih)⟩

theorem evaluateFramed_chain_eq_wordSum (f : DerivationTree →₀ ℝ) (d m : ℕ)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    evaluateFramed v (properHorizontalChain f j) =
      wordSum f (fun ts => (FramedShape.chain (ts.map Cactus.encode)).toShape.matrix v) j := by
  classical
  rw [wordSum_eq_tuple]
  simp only [properHorizontalChain, map_sum, evaluateFramed,
    Finsupp.linearCombination_single, List.map_ofFn, Function.comp_def]

theorem collect_horizontal (f : DerivationTree →₀ ℝ) (d m : ℕ)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    evaluateFramed v (properHorizontalChain (collect f) j) =
      evaluateFramed v (properHorizontalChain f j) := by
  simp only [evaluateFramed_chain_eq_wordSum]
  rw [collect, wordSum_mapDomain]
  apply congrArg (fun K : List DerivationTree → Mat d => wordSum f K j)
  funext ts
  simp only [List.map_map, Function.comp_def]
  exact (Classical.choice (chain_map_iso f ts)).matrix_eq v

theorem exists_reduced_expansion (f : DerivationTree →₀ ℝ) :
    ∃ g : DerivationTree →₀ ℝ,
      g.support ⊆ f.support ∧ finiteCoefficientL1 g ≤ finiteCoefficientL1 f ∧
      (∀ t ∈ g.support, ∀ u ∈ g.support,
        Nonempty (BipartiteShape.Iso (Cactus.encode t).toShape
          (Cactus.encode u).toShape) → t = u) ∧
      (∀ z : ℝ, leadingVariance z g = leadingVariance z f) ∧
      (∀ d m : ℕ, ∀ v : Fin m → Fin d → ℝ, evaluate v g = evaluate v f) ∧
      (∀ d m : ℕ, ∀ v : Fin m → Fin d → ℝ, ∀ j : ℕ,
        evaluateFramed v (properHorizontalChain g j) =
          evaluateFramed v (properHorizontalChain f j)) := by
  exact ⟨collect f, collect_support f, finiteCoefficientL1_mapDomain_le _ f,
    collect_reduced f, fun z => collect_variance z f, collect_evaluate f,
    collect_horizontal f⟩

end EllipsoidFitting.Graph.IsomorphismReduction

end

/-! ## `labeling_isomorphism` -/

section

/-!
# Matching Fourier labelings and genuine graph isomorphisms

For graphs without isolated vertices, the support of a placed Fourier array
recovers the images of both vertex labelings. Equal arrays therefore induce a
unique incidence-preserving pair of vertex equivalences. Equal ordered boundary
labels make this a genuine boundary-preserving graph isomorphism. For a fixed
source labeling, matching target labelings are in bijection with graph
isomorphisms, giving their exact automorphism count.
-/

open MeasureTheory
open scoped Classical

namespace EllipsoidFitting.Graph.BipartiteShape

namespace Iso

/-- Isomorphisms between two fixed isomorphic graphs form a torsor for the
actual boundary-preserving automorphisms of either graph. -/
def equivAut {τ σ : BipartiteShape} (e : Iso τ σ) : Iso τ σ ≃ Iso τ τ where
  toFun f := f.trans e.symm
  invFun a := a.trans e
  left_inv f := by
    apply ext
    · ext a
      simp [trans, symm]
    · ext c
      simp [trans, symm]
  right_inv a := by
    apply ext
    · ext s
      simp [trans, symm]
    · ext c
      simp [trans, symm]

theorem card_aut_pos (τ : BipartiteShape) : 0 < Fintype.card (Iso τ τ) :=
  Fintype.card_pos_iff.mpr ⟨refl τ⟩

end Iso

private noncomputable def embeddingEquivOfRangeEq {α β γ : Type*}
    (s : α ↪ γ) (t : β ↪ γ) (h : Set.range s = Set.range t) : α ≃ β :=
  (Equiv.ofInjective s s.injective).trans
    ((Set.equivOfEq h).trans (Equiv.ofInjective t t.injective).symm)

private theorem embeddingEquivOfRangeEq_label {α β γ : Type*}
    (s : α ↪ γ) (t : β ↪ γ) (h : Set.range s = Set.range t) (a : α) :
    t (embeddingEquivOfRangeEq s t h a) = s a := by
  exact Equiv.apply_ofInjective_symm t.injective _

private theorem embeddingRelabel_eq {α β γ : Type*} (e : α ≃ β)
    (s : α ↪ γ) (t : β ↪ γ) (h : ∀ a, t (e a) = s a) :
    e.symm.toEmbedding.trans s = t := by
  ext b
  simpa using (h (e.symm b)).symm

private theorem embeddingRange_eq_of_equiv {α β γ : Type*} (e : α ≃ β)
    (s : α ↪ γ) (t : β ↪ γ) (h : ∀ a, t (e a) = s a) :
    Set.range s = Set.range t := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨e a, h a⟩
  · rintro ⟨b, rfl⟩
    exact ⟨e.symm b, by simpa using (h (e.symm b)).symm⟩

/-- Every nonisolated square vertex is visible in the placed Fourier support. -/
theorem squareRange_subset_of_placedIndex_eq (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) {d m : ℕ}
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (h : τ.placedIndex hτ s c = σ.placedIndex hσ s' c') :
    Set.range s ⊆ Set.range s' := by
  rintro i ⟨u, rfl⟩
  by_contra hi
  obtain ⟨w, hw⟩ := hsτ u
  have he := congrFun (congrFun h (s u)) (c w)
  rw [placedIndex_apply, σ.placedIndex_eq_zero_of_not_mem_squareRange hσ s' c' hi] at he
  exact hw (congrArg Fin.val he)

/-- Every nonisolated circle vertex is visible in the placed Fourier support. -/
theorem circleRange_subset_of_placedIndex_eq (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0) {d m : ℕ}
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (h : τ.placedIndex hτ s c = σ.placedIndex hσ s' c') :
    Set.range c ⊆ Set.range c' := by
  rintro a ⟨w, rfl⟩
  by_contra ha
  obtain ⟨u, hu⟩ := hcτ w
  have he := congrFun (congrFun h (s u)) (c w)
  rw [placedIndex_apply, σ.placedIndex_eq_zero_of_not_mem_circleRange hσ s' c' (s u) ha] at he
  exact hu (congrArg Fin.val he)

/-- Matching placed arrays recover both complete vertex-labeling images. -/
theorem ranges_eq_of_placedIndex_eq (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (h : τ.placedIndex hτ s c = σ.placedIndex hσ s' c') :
    Set.range s = Set.range s' ∧ Set.range c = Set.range c' := by
  exact ⟨Set.Subset.antisymm
    (τ.squareRange_subset_of_placedIndex_eq σ hτ hσ hsτ s c s' c' h)
    (σ.squareRange_subset_of_placedIndex_eq τ hσ hτ hsσ s' c' s c h.symm),
    Set.Subset.antisymm
      (τ.circleRange_subset_of_placedIndex_eq σ hτ hσ hcτ s c s' c' h)
      (σ.circleRange_subset_of_placedIndex_eq τ hσ hτ hcσ s' c' s c h.symm)⟩

/-- The genuine graph isomorphism induced by matching arrays and boundary labels. -/
noncomputable def isoOfPlacedIndexEq (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (h : τ.placedIndex hτ s c = σ.placedIndex hσ s' c')
    (hl : c τ.left = c' σ.left) (hr : c τ.right = c' σ.right) : Iso τ σ := by
  have hR := τ.ranges_eq_of_placedIndex_eq σ hτ hσ hsτ hcτ hsσ hcσ s c s' c' h
  let es := embeddingEquivOfRangeEq s s' hR.1
  let ec := embeddingEquivOfRangeEq c c' hR.2
  have hsl (u) : s' (es u) = s u := embeddingEquivOfRangeEq_label s s' hR.1 u
  have hcl (w) : c' (ec w) = c w := embeddingEquivOfRangeEq_label c c' hR.2 w
  exact {
    square := es
    circle := ec
    left := c'.injective ((hcl τ.left).trans hl)
    right := c'.injective ((hcl τ.right).trans hr)
    edge := fun u w => by
      have he := congrFun (congrFun h (s u)) (c w)
      rw [placedIndex_apply, ← hsl u, ← hcl w, placedIndex_apply] at he
      exact (congrArg Fin.val he).symm }

theorem isoOfPlacedIndexEq_square_label (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (h : τ.placedIndex hτ s c = σ.placedIndex hσ s' c')
    (hl : c τ.left = c' σ.left) (hr : c τ.right = c' σ.right) (u : Fin τ.squares) :
    s' ((τ.isoOfPlacedIndexEq σ hτ hσ hsτ hcτ hsσ hcσ s c s' c' h hl hr).square u) = s u := by
  exact embeddingEquivOfRangeEq_label _ _ _ _

theorem isoOfPlacedIndexEq_circle_label (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (h : τ.placedIndex hτ s c = σ.placedIndex hσ s' c')
    (hl : c τ.left = c' σ.left) (hr : c τ.right = c' σ.right) (w : Fin τ.circles) :
    c' ((τ.isoOfPlacedIndexEq σ hτ hσ hsτ hcτ hsσ hcσ s c s' c' h hl hr).circle w) = c w := by
  exact embeddingEquivOfRangeEq_label _ _ _ _

/-- Conversely, a compatible graph isomorphism gives identical placed arrays. -/
theorem placedIndex_eq_of_iso (τ σ : BipartiteShape) (e : Iso τ σ)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (hs : ∀ u, s' (e.square u) = s u) (hc : ∀ w, c' (e.circle w) = c w) :
    τ.placedIndex hτ s c = σ.placedIndex hσ s' c' := by
  have hRs := embeddingRange_eq_of_equiv e.square s s' hs
  have hRc := embeddingRange_eq_of_equiv e.circle c c' hc
  funext i a
  by_cases hi : i ∈ Set.range s
  · by_cases ha : a ∈ Set.range c
    · obtain ⟨u, rfl⟩ := hi
      obtain ⟨w, rfl⟩ := ha
      rw [placedIndex_apply, ← hs u, ← hc w, placedIndex_apply]
      exact Fin.ext (e.edge u w).symm
    · rw [τ.placedIndex_eq_zero_of_not_mem_circleRange hτ s c i ha,
        σ.placedIndex_eq_zero_of_not_mem_circleRange hσ s' c' i (by rwa [← hRc])]
  · rw [τ.placedIndex_eq_zero_of_not_mem_squareRange hτ s c hi a,
      σ.placedIndex_eq_zero_of_not_mem_squareRange hσ s' c' (by rwa [← hRs]) a]

/-- Target labelings with exactly the source array and ordered boundary labels. -/
def MatchingLabelings (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :=
  {p : (Fin σ.squares ↪ Fin m) × (Fin σ.circles ↪ Fin d) //
    τ.placedIndex hτ s c = σ.placedIndex hσ p.1 p.2 ∧
      c τ.left = p.2 σ.left ∧ c τ.right = p.2 σ.right}

noncomputable instance instFintypeMatchingLabelings (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    Fintype (τ.MatchingLabelings σ hτ hσ s c) := by
  unfold MatchingLabelings
  infer_instance

/-- Transport a fixed source labeling across a graph isomorphism. -/
noncomputable def matchingLabelingOfIso (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (e : Iso τ σ) : τ.MatchingLabelings σ hτ hσ s c := by
  refine ⟨(e.square.symm.toEmbedding.trans s, e.circle.symm.toEmbedding.trans c), ?_, ?_, ?_⟩
  · apply τ.placedIndex_eq_of_iso σ e hτ hσ s c
    · intro u
      simp
    · intro w
      simp
  · change c τ.left = c (e.circle.symm σ.left)
    rw [← e.left, Equiv.symm_apply_apply]
  · change c τ.right = c (e.circle.symm σ.right)
    rw [← e.right, Equiv.symm_apply_apply]

theorem matchingLabelingOfIso_injective (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    Function.Injective (τ.matchingLabelingOfIso σ hτ hσ s c) := by
  intro e f h
  have hs : e.square.symm = f.square.symm := by
    apply Equiv.ext
    intro u
    apply s.injective
    exact congrArg (fun p : τ.MatchingLabelings σ hτ hσ s c => p.val.1 u) h
  have hc : e.circle.symm = f.circle.symm := by
    apply Equiv.ext
    intro w
    apply c.injective
    exact congrArg (fun p : τ.MatchingLabelings σ hτ hσ s c => p.val.2 w) h
  apply Iso.ext
  · simpa only [Equiv.symm_symm] using congrArg Equiv.symm hs
  · simpa only [Equiv.symm_symm] using congrArg Equiv.symm hc

theorem matchingLabelingOfIso_surjective (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    Function.Surjective (τ.matchingLabelingOfIso σ hτ hσ s c) := by
  intro p
  let e := τ.isoOfPlacedIndexEq σ hτ hσ hsτ hcτ hsσ hcσ s c p.val.1 p.val.2
    p.property.1 p.property.2.1 p.property.2.2
  refine ⟨e, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change e.square.symm.toEmbedding.trans s = p.val.1
    apply embeddingRelabel_eq
    exact τ.isoOfPlacedIndexEq_square_label σ hτ hσ hsτ hcτ hsσ hcσ s c p.val.1 p.val.2
      p.property.1 p.property.2.1 p.property.2.2
  · change e.circle.symm.toEmbedding.trans c = p.val.2
    apply embeddingRelabel_eq
    exact τ.isoOfPlacedIndexEq_circle_label σ hτ hσ hsτ hcτ hsσ hcσ s c p.val.1 p.val.2
      p.property.1 p.property.2.1 p.property.2.2

/-- For a fixed source labeling, every matching target labeling comes from
exactly one genuine graph isomorphism. -/
noncomputable def isoEquivMatchingLabelings (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    Iso τ σ ≃ τ.MatchingLabelings σ hτ hσ s c :=
  Equiv.ofBijective (τ.matchingLabelingOfIso σ hτ hσ s c)
    ⟨τ.matchingLabelingOfIso_injective σ hτ hσ s c,
      τ.matchingLabelingOfIso_surjective σ hτ hσ hsτ hcτ hsσ hcσ s c⟩

/-- Exact matching-labeling count, with no ambient-dimension assumption. -/
theorem card_matchingLabelings (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    Fintype.card (τ.MatchingLabelings σ hτ hσ s c) = Fintype.card (Iso τ σ) :=
  (Fintype.card_congr (τ.isoEquivMatchingLabelings σ hτ hσ hsτ hcτ hsσ hcσ s c)).symm

/-- Within an isomorphism class, this count is the actual automorphism group size. -/
theorem card_matchingLabelings_eq_card_aut (τ σ : BipartiteShape) (e : Iso τ σ)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    Fintype.card (τ.MatchingLabelings σ hτ hσ s c) = Fintype.card (Iso τ τ) := by
  rw [τ.card_matchingLabelings σ hτ hσ hsτ hcτ hsσ hcσ s c, e.card_eq_self]

/-- The exact Hermite norm is an invariant of the genuine graph isomorphism class. -/
theorem Iso.hermiteNorm_eq {τ σ : BipartiteShape} (e : Iso τ σ) (d : ℕ) :
    τ.hermiteNorm d = σ.hermiteNorm d := by
  unfold hermiteNorm
  apply Fintype.prod_equiv e.square
  intro u
  apply Fintype.prod_equiv e.circle
  intro w
  rw [e.edge]

/-- Nonisomorphic graphs with the same labeled boundaries are orthogonal under
the actual Gaussian sample measure. -/
theorem integral_labelingWeight_mul_eq_zero_of_not_isomorphic (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (s' : Fin σ.squares ↪ Fin m) (c' : Fin σ.circles ↪ Fin d)
    (hl : c τ.left = c' σ.left) (hr : c τ.right = c' σ.right)
    (hne : ¬ Nonempty (Iso τ σ)) :
    (∫ v, τ.labelingWeight v s c * σ.labelingWeight v s' c' ∂gaussianSample d m) = 0 := by
  apply τ.integral_labelingWeight_mul_eq_zero σ hτ hσ s c s' c'
  intro h
  exact hne ⟨τ.isoOfPlacedIndexEq σ hτ hσ hsτ hcτ hsσ hcσ s c s' c' h hl hr⟩

end EllipsoidFitting.Graph.BipartiteShape

end
