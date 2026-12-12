import graph.block.peak_existence
import graph.partial_matching_contraction
import graph.cycle_ownership
import graph.cut.partition

/-!
# Component partition

This module collects the following parts, each in its own section:

- `star_matching`: Actual Fourier-star matching at a twice-appearing square class
- `component_map`: Actual single-partner maps of regular overlap components
- `component_partition`: Actual partition recognition in a regular overlap component
-/

/-! ## `star_matching` -/

section

/-!
# Actual Fourier-star matching at a twice-appearing square class

A square class occurring in exactly two blocks isolates each of its Gaussian
coordinate products to those blocks, regardless of the appearance count of
the circle class. Hermite orthogonality therefore matches every actual index,
including zero indices. Gaussian support excludes an unmatched positive
incidence. The resulting row-slot equivalence preserves the actual quotient
circle class and Fourier-slot ordinal. No adjacency or F/R hypothesis is used.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Every matched coordinate concentrated in two distinct blocks has equal
actual Hermite indices. Either endpoint's two-block exclusivity suffices for
the concentration hypothesis; the indices themselves may be zero. -/
theorem twoBlock_coordinate_index_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i ≠ j)
    (b : Fin (τ i).squares) (c : Fin (τ i).circles)
    (b' : Fin (τ j).squares) (c' : Fin (τ j).circles)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (hc : Quotient.mk p.circle ⟨j, c'⟩ = Quotient.mk p.circle ⟨i, c⟩)
    (honly : ∀ t a e,
      Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      Quotient.mk p.circle ⟨t, e⟩ = Quotient.mk p.circle ⟨i, c⟩ → t = i ∨ t = j) :
    (τ i).index b c = (τ j).index b' c' := by
  classical
  have hprod (x : ℝ) :
      (∏ t, ∏ a : Fin (τ t).squares, ∏ e : Fin (τ t).circles,
        if Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ ∧
          Quotient.mk p.circle ⟨t, e⟩ = Quotient.mk p.circle ⟨i, c⟩
        then (sampleHermite d ((τ t).index a e)).eval x else 1) =
      (sampleHermite d ((τ i).index b c)).eval x *
        (sampleHermite d ((τ j).index b' c')).eval x := by
    rw [Finset.prod_eq_mul_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hij]
    · rw [coordinateBlockProduct_eq d p i b c _ _ rfl rfl,
        coordinateBlockProduct_eq d p j b' c' _ _ hs hc]
    · intro t _ hti
      apply Finset.prod_eq_one
      intro a _
      apply Finset.prod_eq_one
      intro e _
      split_ifs with he
      · exact False.elim ((honly t a e he.1 he.2).elim hti.1 hti.2)
      · rfl
  by_contra hne
  have hz : overlapCoordinateMoment d p (Quotient.mk p.square ⟨i, b⟩)
      (Quotient.mk p.circle ⟨i, c⟩) = 0 := by
    unfold overlapCoordinateMoment
    simp_rw [hprod]
    have hfin : (⟨(τ i).index b c, by have := hindex i b c; omega⟩ : Fin 3) ≠
        ⟨(τ j).index b' c', by have := hindex j b' c'; omega⟩ := by
      intro heq
      exact hne (congrArg Fin.val heq)
    simpa only [hfin, ite_false] using sampleHermite_orthogonal d
      (⟨(τ i).index b c, by have := hindex i b c; omega⟩ : Fin 3)
      (⟨(τ j).index b' c', by have := hindex j b' c'; omega⟩ : Fin 3)
  exact overlapCoordinateMoment_ne_zero p h _ _ hz

/-- An actual appearance-pair equality supplies exclusivity without assuming
a partner map. -/
theorem square_class_exclusive_of_appearance_pair {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j : Fin k) (b : Fin (τ i).squares)
    (hpair : appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) = {i, j})
    (t : Fin k) (a : Fin (τ t).squares)
    (ha : Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩) :
    t = i ∨ t = j := by
  have ht : t ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨⟨t, a⟩, rfl, ha⟩
  simpa only [hpair, Finset.mem_insert, Finset.mem_singleton] using ht

/-- The second block in a prescribed actual appearance pair contains one
uniquely determined corresponding square. -/
theorem square_partner_exists_of_appearance_pair {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j : Fin k) (b : Fin (τ i).squares)
    (hpair : appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) = {i, j}) :
    ∃! b' : Fin (τ j).squares,
      Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩ := by
  have hj : j ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) := by
    rw [hpair]
    simp
  obtain ⟨⟨t, a⟩, ht, ha⟩ := (mem_appearanceBlocks_iff _ _ _ _).mp hj
  change t = j at ht
  subst t
  refine ⟨a, ha, ?_⟩
  intro b' hb'
  exact p.square_injective j b' a (Quotient.exact (hb'.trans ha.symm))

/-- Positive incidence has an actual partner circle at the unique partner
square, with identical index. No assumption is imposed on how many blocks
contain that circle class. -/
theorem twoBlock_square_incidence_partner {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i ≠ j)
    (b : Fin (τ i).squares) (b' : Fin (τ j).squares)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (honly : ∀ t a, Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      t = i ∨ t = j)
    (c : Fin (τ i).circles) (hpos : 0 < (τ i).index b c) :
    ∃ c' : Fin (τ j).circles,
      Quotient.mk p.circle ⟨j, c'⟩ = Quotient.mk p.circle ⟨i, c⟩ ∧
        (τ i).index b c = (τ j).index b' c' := by
  obtain ⟨t, hti, a, e, _, has, hec⟩ := active_coordinate_repeats d p hindex h i b c hpos
  have htj : t = j := (honly t a has).resolve_left hti
  subst t
  have hab : a = b' := p.square_injective j a b' (Quotient.exact (has.trans hs.symm))
  subst a
  refine ⟨e, hec, ?_⟩
  exact twoBlock_coordinate_index_eq d p hindex h i j hij b c b' e hs hec
    (fun t a _ hat _ => honly t a hat)

/-- A circle class absent from the partner block has zero actual incidence
at the regular square. This includes the missing-factor case of orthogonality. -/
theorem twoBlock_square_missing_circle_zero {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i ≠ j)
    (b : Fin (τ i).squares) (b' : Fin (τ j).squares)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (honly : ∀ t a, Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      t = i ∨ t = j)
    (c : Fin (τ i).circles)
    (hmiss : ∀ c' : Fin (τ j).circles,
      Quotient.mk p.circle ⟨j, c'⟩ ≠ Quotient.mk p.circle ⟨i, c⟩) :
    (τ i).index b c = 0 := by
  by_contra hne
  obtain ⟨c', hc, _⟩ := twoBlock_square_incidence_partner d p hindex h i j hij b b'
    hs honly c (Nat.pos_of_ne_zero hne)
  exact hmiss c' hc

private theorem rowSlot_ext {τ : BipartiteShape} {b : Fin τ.squares}
    (a c : τ.RowSlot b) (hc : a.1 = c.1) (hv : a.2.val = c.2.val) : a = c := by
  rcases a with ⟨a, u⟩
  rcases c with ⟨c, v⟩
  change a = c at hc
  subst c
  have huv : u = v := Fin.ext hv
  exact congrArg (fun z => (⟨a, z⟩ : τ.RowSlot b)) huv

/-- An actual row-slot equivalence, keeping both the quotient circle class
and the actual index and slot ordinal. -/
structure RowSlotMatching {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (b : Fin (τ i).squares)
    (j : Fin k) (b' : Fin (τ j).squares) where
  slot : (τ i).RowSlot b ≃ (τ j).RowSlot b'
  circle : ∀ a, Quotient.mk p.circle ⟨j, (slot a).1⟩ = Quotient.mk p.circle ⟨i, a.1⟩
  index : ∀ a, (τ j).index b' (slot a).1 = (τ i).index b a.1
  ordinal : ∀ a, (slot a).2.val = a.2.val

/-- Gaussian support and a twice-appearing square class give a concrete
bijection of its Fourier row slots. No graph orientation is chosen here. -/
noncomputable def rowSlotMatching_of_square_exclusive {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i ≠ j)
    (b : Fin (τ i).squares) (b' : Fin (τ j).squares)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (honly : ∀ t a, Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      t = i ∨ t = j) : RowSlotMatching p i b j b' := by
  let Rel : (τ i).RowSlot b → (τ j).RowSlot b' → Prop := fun a c =>
    Quotient.mk p.circle ⟨j, c.1⟩ = Quotient.mk p.circle ⟨i, a.1⟩ ∧ c.2.val = a.2.val
  have hex (a : (τ i).RowSlot b) : ∃ c, Rel a c := by
    have hpos : 0 < (τ i).index b a.1 := by have hh := a.2.isLt; omega
    obtain ⟨c, hc, hidx⟩ := twoBlock_square_incidence_partner d p hindex h i j hij b b'
      hs honly a.1 hpos
    refine ⟨⟨c, ⟨a.2.val, ?_⟩⟩, hc, rfl⟩
    rw [← hidx]
    exact a.2.isLt
  let F : (τ i).RowSlot b → (τ j).RowSlot b' := fun a => (hex a).choose
  have hF (a : (τ i).RowSlot b) : Rel a (F a) := (hex a).choose_spec
  have hFi : Function.Injective F := by
    intro a c hac
    have hcircle : a.1 = c.1 := p.circle_injective i a.1 c.1
      (Quotient.exact ((hF a).1.symm.trans
        ((congrArg (fun x : (τ j).RowSlot b' => Quotient.mk p.circle ⟨j, x.1⟩) hac).trans
          (hF c).1)))
    have hord : a.2.val = c.2.val := (hF a).2.symm.trans
      ((congrArg (fun x : (τ j).RowSlot b' => x.2.val) hac).trans (hF c).2)
    exact rowSlot_ext a c hcircle hord
  have hFs : Function.Surjective F := by
    intro c
    have hpos : 0 < (τ j).index b' c.1 := by have hh := c.2.isLt; omega
    have hreverse : ∀ t a, Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨j, b'⟩ →
        t = j ∨ t = i := by
      intro t a ha
      exact (honly t a (ha.trans hs)).symm
    obtain ⟨a, ha, hidx⟩ := twoBlock_square_incidence_partner d p hindex h j i hij.symm b' b
      hs.symm hreverse c.1 hpos
    let a' : (τ i).RowSlot b := ⟨a, ⟨c.2.val, by rw [← hidx]; exact c.2.isLt⟩⟩
    refine ⟨a', ?_⟩
    have hcircle : (F a').1 = c.1 := p.circle_injective j _ _
      (Quotient.exact ((hF a').1.trans ha))
    have hord : (F a').2.val = c.2.val := (hF a').2
    exact rowSlot_ext (F a') c hcircle hord
  refine ⟨Equiv.ofBijective F ⟨hFi, hFs⟩, ?_, ?_, ?_⟩
  · intro a
    exact (hF a).1
  · intro a
    exact (twoBlock_coordinate_index_eq d p hindex h i j hij b a.1 b' (F a).1 hs
      (hF a).1 (fun t c _ htc _ => honly t c htc)).symm
  · intro a
    exact (hF a).2

/-- The concrete appearance-pair form used by the regular-fragment decoder. -/
noncomputable def rowSlotMatching_of_square_appearance_pair
    {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i ≠ j)
    (b : Fin (τ i).squares) (b' : Fin (τ j).squares)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (hpair : appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) = {i, j}) :
    RowSlotMatching p i b j b' :=
  rowSlotMatching_of_square_exclusive d p hindex h i j hij b b' hs
    (square_class_exclusive_of_appearance_pair p i j b hpair)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `component_map` -/

section

/-!
# Actual single-partner maps of regular overlap components

Remove precisely the actual exceptional vertex classes of a block. Gaussian
support propagates one appearance pair along each retained path. Quotient
labels then define injective square and circle maps into its unique partner
block, and Hermite orthogonality preserves every positive index. This
constructs the fragment map rather than assuming one.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open BipartiteShape

/-- The actual exceptional vertices in one block. -/
noncomputable def regularDeleted {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Finset (τ i).Vertex :=
  Finset.univ.filter (fun x => match x with
    | .inl a => Quotient.mk p.square ⟨i, a⟩ ∈ exceptionalSquares p
    | .inr c => Quotient.mk p.circle ⟨i, c⟩ ∈ exceptionalCircles p)

theorem square_not_mem_regularDeleted {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (a : Fin (τ i).squares) :
    (.inl a : (τ i).Vertex) ∉ regularDeleted p i ↔
      Quotient.mk p.square ⟨i, a⟩ ∉ exceptionalSquares p := by
  classical
  simp only [regularDeleted, Finset.mem_filter, Finset.mem_univ, true_and]

theorem circle_not_mem_regularDeleted {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (c : Fin (τ i).circles) :
    (.inr c : (τ i).Vertex) ∉ regularDeleted p i ↔
      Quotient.mk p.circle ⟨i, c⟩ ∉ exceptionalCircles p := by
  classical
  simp only [regularDeleted, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The actual appearance set of either type of vertex. -/
noncomputable def vertexAppearanceBlocks {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : (τ i).Vertex → Finset (Fin k)
  | .inl a => appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, a⟩)
  | .inr c => appearanceBlocks p.circle Sigma.fst (Quotient.mk p.circle ⟨i, c⟩)

/-- Adjacent retained vertices have the same two-block appearance set. -/
theorem regular_step_appearance_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i : Fin k)
    (x y : TraceCut.Retained (regularDeleted p i))
    (hxy : (τ i).Adjacent x.val y.val) :
    vertexAppearanceBlocks p i x.val = vertexAppearanceBlocks p i y.val := by
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  cases x with
  | inl a =>
    cases y with
    | inl b => exact hxy.elim
    | inr c =>
      exact active_coordinate_nonexceptional_appearanceBlocks_eq d p hindex h i a c
        (Nat.pos_of_ne_zero hxy) ((square_not_mem_regularDeleted p i a).mp hx)
        ((circle_not_mem_regularDeleted p i c).mp hy)
  | inr c =>
    cases y with
    | inl a =>
      exact (active_coordinate_nonexceptional_appearanceBlocks_eq d p hindex h i a c
        (Nat.pos_of_ne_zero hxy) ((square_not_mem_regularDeleted p i a).mp hy)
        ((circle_not_mem_regularDeleted p i c).mp hx)).symm
    | inr c' => exact hxy.elim

/-- Appearance-pair propagation along an actual retained path. -/
theorem regular_path_appearance_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i : Fin k)
    {x y : TraceCut.Retained (regularDeleted p i)}
    (hxy : Relation.ReflTransGen (TraceCut.retainedStep (τ i).Adjacent (regularDeleted p i)) x y) :
    vertexAppearanceBlocks p i x.val = vertexAppearanceBlocks p i y.val := by
  induction hxy with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (regular_step_appearance_eq d p hindex h i _ _ hstep)

/-- Membership in the retained component of a specified actual root. -/
def InRegularComponent {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (root : TraceCut.Retained (regularDeleted p i))
    (x : (τ i).Vertex) : Prop :=
  ∃ hx : x ∉ regularDeleted p i,
    Relation.ReflTransGen (TraceCut.retainedStep (τ i).Adjacent (regularDeleted p i)) root ⟨x, hx⟩

/-- Delete the other components as well, to expose a typed partial map on
this single component. Physical cut charges still use `regularDeleted`. -/
noncomputable def componentDeleted {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (root : TraceCut.Retained (regularDeleted p i)) :
    Finset (τ i).Vertex :=
  Finset.univ.filter (fun x => ¬InRegularComponent p i root x)

theorem not_mem_componentDeleted_iff {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (root : TraceCut.Retained (regularDeleted p i))
    (x : (τ i).Vertex) :
    x ∉ componentDeleted p i root ↔ InRegularComponent p i root x := by
  classical
  simp only [componentDeleted, Finset.mem_filter, Finset.mem_univ, true_and, not_not]

theorem root_not_mem_componentDeleted {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (root : TraceCut.Retained (regularDeleted p i)) :
    root.val ∉ componentDeleted p i root :=
  (not_mem_componentDeleted_iff p i root root.val).mpr ⟨root.property, .refl⟩

theorem component_appearance_pair {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k)
    (root : TraceCut.Retained (regularDeleted p i))
    (hpair : vertexAppearanceBlocks p i root.val = {i, j})
    (x : (τ i).Vertex) (hx : x ∉ componentDeleted p i root) :
    vertexAppearanceBlocks p i x = {i, j} := by
  obtain ⟨hx', hpath⟩ := (not_mem_componentDeleted_iff p i root x).mp hx
  exact (regular_path_appearance_eq d p hindex h i hpath).symm.trans hpair

/-- The actual fragment map, together with its quotient-label certificates. -/
structure RegularComponentMatching {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k)
    (root : TraceCut.Retained (regularDeleted p i)) (j : Fin k) where
  map : CutPositiveMap (τ i) (τ j) (componentDeleted p i root)
  partner_ne : i ≠ j
  appearance_pair : vertexAppearanceBlocks p i root.val = {i, j}
  square_class : ∀ a, Quotient.mk p.square ⟨j, map.square a⟩ = Quotient.mk p.square ⟨i, a.val⟩
  circle_class : ∀ c, Quotient.mk p.circle ⟨j, map.circle c⟩ = Quotient.mk p.circle ⟨i, c.val⟩

/-- Quotient labels and actual two-block orthogonality construct the component
map into its single partner. No vertex map is assumed in the hypotheses. -/
noncomputable def regularComponentMatching_of_pair {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i ≠ j)
    (root : TraceCut.Retained (regularDeleted p i))
    (hpair : vertexAppearanceBlocks p i root.val = {i, j}) :
    RegularComponentMatching p i root j := by
  classical
  let A := {a : Fin (τ i).squares // (.inl a : (τ i).Vertex) ∉ componentDeleted p i root}
  let C := {c : Fin (τ i).circles // (.inr c : (τ i).Vertex) ∉ componentDeleted p i root}
  have hexA (a : A) : ∃ b : Fin (τ j).squares,
      Quotient.mk p.square ⟨j, b⟩ = Quotient.mk p.square ⟨i, a.val⟩ := by
    have hp := component_appearance_pair d p hindex h i j root hpair (.inl a.val) a.property
    have hj : j ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, a.val⟩) := by
      change j ∈ vertexAppearanceBlocks p i (.inl a.val)
      rw [hp]
      simp
    obtain ⟨⟨t, b⟩, ht, hb⟩ := (mem_appearanceBlocks_iff _ _ _ _).mp hj
    change t = j at ht
    subst t
    exact ⟨b, hb⟩
  have hexC (c : C) : ∃ b : Fin (τ j).circles,
      Quotient.mk p.circle ⟨j, b⟩ = Quotient.mk p.circle ⟨i, c.val⟩ := by
    have hp := component_appearance_pair d p hindex h i j root hpair (.inr c.val) c.property
    have hj : j ∈ appearanceBlocks p.circle Sigma.fst (Quotient.mk p.circle ⟨i, c.val⟩) := by
      change j ∈ vertexAppearanceBlocks p i (.inr c.val)
      rw [hp]
      simp
    obtain ⟨⟨t, b⟩, ht, hb⟩ := (mem_appearanceBlocks_iff _ _ _ _).mp hj
    change t = j at ht
    subst t
    exact ⟨b, hb⟩
  let fA : A → Fin (τ j).squares := fun a => (hexA a).choose
  let fC : C → Fin (τ j).circles := fun c => (hexC c).choose
  have hfA (a : A) : Quotient.mk p.square ⟨j, fA a⟩ = Quotient.mk p.square ⟨i, a.val⟩ :=
    (hexA a).choose_spec
  have hfC (c : C) : Quotient.mk p.circle ⟨j, fC c⟩ = Quotient.mk p.circle ⟨i, c.val⟩ :=
    (hexC c).choose_spec
  have hinjA : Function.Injective fA := by
    intro a b hab
    apply Subtype.ext
    exact p.square_injective i a.val b.val (Quotient.exact
      ((hfA a).symm.trans ((congrArg (fun x => Quotient.mk p.square ⟨j, x⟩) hab).trans (hfA b))))
  have hinjC : Function.Injective fC := by
    intro a b hab
    apply Subtype.ext
    exact p.circle_injective i a.val b.val (Quotient.exact
      ((hfC a).symm.trans ((congrArg (fun x => Quotient.mk p.circle ⟨j, x⟩) hab).trans (hfC b))))
  refine ⟨⟨⟨fA, hinjA⟩, ⟨fC, hinjC⟩, ?_⟩, hij, hpair, hfA, hfC⟩
  intro a c hpos
  have hpa := component_appearance_pair d p hindex h i j root hpair (.inl a.val) a.property
  have heq := twoBlock_coordinate_index_eq d p hindex h i j hij a.val c.val (fA a) (fC c)
    (hfA a) (hfC c) (fun t b _ hs _ =>
      square_class_exclusive_of_appearance_pair p i j a.val hpa t b hs)
  exact fun hz => hpos (heq.trans hz)

private theorem appearance_pair_of_regular_square {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (hnonisolated : ∀ t b, ∃ c, (τ t).index b c ≠ 0)
    (h : overlapMoment d p ≠ 0) (i : Fin k) (a : Fin (τ i).squares)
    (ha : Quotient.mk p.square ⟨i, a⟩ ∉ exceptionalSquares p) :
    ∃ j, i ≠ j ∧ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, a⟩) = {i, j} := by
  classical
  obtain ⟨j, hji, b, hb⟩ := square_occurrence_repeats d p hindex hnonisolated h i a
  have hi : i ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, a⟩) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨⟨i, a⟩, rfl, rfl⟩
  have hj : j ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, a⟩) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨⟨j, b⟩, rfl, (Quotient.sound hb).symm⟩
  have hsub : ({i, j} : Finset (Fin k)) ⊆
      appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, a⟩) := by
    intro t ht
    rcases Finset.mem_insert.mp ht with ht | ht
    · exact ht.symm ▸ hi
    · exact (Finset.mem_singleton.mp ht).symm ▸ hj
  have hcard : (appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, a⟩)).card ≤ 2 := by
    have hnot : ¬3 ≤ (appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, a⟩)).card := by
      intro hh
      apply ha
      simpa only [exceptionalSquares, exceptionalClasses, Finset.mem_filter,
        Finset.mem_univ, true_and] using hh
    omega
  refine ⟨j, hji.symm, ?_⟩
  exact (Finset.eq_of_subset_of_card_le hsub (by simp only [Finset.card_pair hji.symm]; exact hcard)).symm

/-- The support-only version, for any finite shape family with nonisolated
squares and degree at most two. Encoded families supply these hypotheses. -/
theorem regular_component_matching_exists {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (hnonisolated : ∀ t b, ∃ c, (τ t).index b c ≠ 0)
    (h : overlapMoment d p ≠ 0) (i : Fin k) (a : Fin (τ i).squares)
    (ha : Quotient.mk p.square ⟨i, a⟩ ∉ exceptionalSquares p) :
    ∃ j, i ≠ j ∧ Nonempty (RegularComponentMatching p i
      ⟨.inl a, (square_not_mem_regularDeleted p i a).mpr ha⟩ j) := by
  obtain ⟨j, hij, hpair⟩ := appearance_pair_of_regular_square d p hindex hnonisolated h i a ha
  exact ⟨j, hij, ⟨regularComponentMatching_of_pair d p hindex h i j hij _ hpair⟩⟩

/-- Every actual regular component rooted at a square has a constructed
single-partner fragment map. All support hypotheses are supplied by the
encoded cactus and the nonzero overlap moment. -/
theorem encoded_regular_component_matching_exists {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k)
    (a : Fin (Cactus.encode (ts i)).toShape.squares)
    (ha : Quotient.mk p.square ⟨i, a⟩ ∉ exceptionalSquares p) :
    ∃ j, i ≠ j ∧ Nonempty (RegularComponentMatching p i
      ⟨.inl a, (square_not_mem_regularDeleted p i a).mpr ha⟩ j) := by
  exact regular_component_matching_exists d p
    (fun t => Cactus.encode_index_le_two (ts t))
    (fun t => Cactus.encode_square_not_isolated (ts t)) h i a ha

/-- The constructed component map has the actual full row-slot matching at
every source square in the component, including cut boundary incidences. -/
noncomputable def RegularComponentMatching.rowMatching {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k)
    (root : TraceCut.Retained (regularDeleted p i))
    (e : RegularComponentMatching p i root j)
    (a : {a : Fin (τ i).squares // (.inl a : (τ i).Vertex) ∉ componentDeleted p i root}) :
    RowSlotMatching p i a.val j (e.map.square a) :=
  rowSlotMatching_of_square_appearance_pair d p hindex h i j e.partner_ne a.val (e.map.square a)
    (e.square_class a)
    (component_appearance_pair d p hindex h i j root e.appearance_pair (.inl a.val) a.property)

/-- Its retained endpoints agree with the actual component circle map by
within-block injectivity, so no independent circle matching choice remains. -/
theorem RegularComponentMatching.rowMatching_circle {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k)
    (root : TraceCut.Retained (regularDeleted p i))
    (e : RegularComponentMatching p i root j)
    (a : {a : Fin (τ i).squares // (.inl a : (τ i).Vertex) ∉ componentDeleted p i root})
    (s : (τ i).RowSlot a.val)
    (hs : (.inr s.1 : (τ i).Vertex) ∉ componentDeleted p i root) :
    ((RegularComponentMatching.rowMatching d p hindex h i j root e a).slot s).1 =
      e.map.circle ⟨s.1, hs⟩ := by
  apply p.circle_injective j
  exact Quotient.exact (((RegularComponentMatching.rowMatching d p hindex h i j root e a).circle s).trans
    (e.circle_class ⟨s.1, hs⟩).symm)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `component_partition` -/

section

/-!
# Actual partition recognition in a regular overlap component

The physically uncut owner route stays in the retained component of its
square. Thus the constructed single-partner component map transports it,
even when other retained components have different partner blocks. The
canonical full row-slot matcher consequently preserves the actual unordered
pair partition. No component map or partition-recognition assumption is
needed in the final existence theorem.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BipartiteShape.CutPositiveMap

variable {τ σ : BipartiteShape} {D : Finset τ.Vertex}

/-- Transport a specified path whose vertices all belong to the map's
retained domain. Positive-edge preservation is sufficient. -/
theorem reachAvoid_map_of_domain (e : CutPositiveMap τ σ D)
    (a : {a : Fin τ.squares // (.inl a : τ.Vertex) ∉ D})
    (R : τ.Vertex → τ.Vertex → Prop)
    (hstep : ∀ x y, R x y → τ.AvoidStep (.inl a.val) x y)
    (x : τ.Vertex) (hdomain : ∀ y, Relation.ReflTransGen R x y → y ∉ D)
    {y : τ.Vertex} (h : Relation.ReflTransGen R x y) :
    σ.ReachAvoid (.inl (e.square a)) (e.vertex ⟨x, hdomain x .refl⟩)
      (e.vertex ⟨y, hdomain y h⟩) := by
  have hroot (z : {v : τ.Vertex // v ∉ D}) (hne : z.val ≠ .inl a.val) :
      e.vertex z ≠ .inl (e.square a) := by
    intro heq
    have heq' : e.vertex z = e.vertex ⟨.inl a.val, a.property⟩ := heq
    exact hne (congrArg Subtype.val (e.vertex_injective heq'))
  induction h with
  | refl => exact .refl
  | @tail z w hprev hzw ih =>
    have hz := hdomain z hprev
    have hw := hdomain w (hprev.tail hzw)
    have havoid := hstep z w hzw
    exact ih.tail ⟨hroot ⟨z, hz⟩ havoid.1, hroot ⟨w, hw⟩ havoid.2.1,
      e.adjacent_map ⟨z, hz⟩ ⟨w, hw⟩ havoid.2.2⟩

end EllipsoidFitting.Graph.BipartiteShape.CutPositiveMap

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open BipartiteShape

theorem InRegularComponent.tail {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} {i : Fin k}
    {root : TraceCut.Retained (regularDeleted p i)} {x y : (τ i).Vertex}
    (hx : InRegularComponent p i root x) (hy : y ∉ regularDeleted p i)
    (hxy : (τ i).Adjacent x y) : InRegularComponent p i root y := by
  obtain ⟨hx', hpath⟩ := hx
  exact ⟨hy, hpath.tail hxy⟩

/-- Every prefix of the actual uncut own route lies in the retained component
of its source square, using its initial incidence to that square. -/
theorem owned_route_in_regular_component {k : ℕ} (ts : Fin k → SquareTree)
    (p : TraceOverlapPattern (fun i => (ts i).encode.toShape)) (i : Fin k)
    (root : TraceCut.Retained (regularDeleted p i))
    (a : {a : Fin (ts i).encode.toShape.squares //
      (.inl a : (ts i).encode.toShape.Vertex) ∉ componentDeleted p i root})
    (hclean : a.val ∉ (ts i).cutOwnerRoots ((ts i).cutSlots (regularDeleted p i)))
    (s : (ts i).encode.toShape.RowSlot a.val) (hs : (ts i).rowSlotOwner a.val s = some a.val)
    {y : (ts i).encode.toShape.Vertex}
    (hroute : ((ts i).ownedShape a.val).ReachAvoid (.inl a.val) (.inr s.1) y) :
    InRegularComponent p i root y := by
  have ha := (not_mem_componentDeleted_iff p i root (.inl a.val)).mp a.property
  have hsc : (.inr s.1 : (ts i).encode.toShape.Vertex) ∉ regularDeleted p i :=
    (SquareTree.own_slot_retained (ts i) (regularDeleted p i) a.val hclean a.val s hs).2
  have hadj : (ts i).encode.toShape.Adjacent (.inl a.val) (.inr s.1) := by
    have hh := s.2.isLt
    change (ts i).encode.toShape.index a.val s.1 ≠ 0
    omega
  have hstart := ha.tail hsc hadj
  induction hroute with
  | refl => exact hstart
  | tail _ hstep ih =>
    exact ih.tail
      (SquareTree.owned_adjacent_retained (ts i) (regularDeleted p i) a.val hclean hstep.2.2).2
      (SquareTree.owned_adjacent_original (ts i) a.val hstep.2.2)

/-- The actual canonical row-slot matching constructed from quotient labels
preserves the unordered two-plus-two partition at every physically uncut
owner root of its regular component. -/
theorem RegularComponentMatching.rowMatching_partition_preserved {k : ℕ}
    (ts : Fin k → SquareTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (ts i).encode.toShape))
    (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k)
    (root : TraceCut.Retained (regularDeleted p i))
    (e : RegularComponentMatching p i root j)
    (a : {a : Fin (ts i).encode.toShape.squares //
      (.inl a : (ts i).encode.toShape.Vertex) ∉ componentDeleted p i root})
    (hclean : a.val ∉ (ts i).cutOwnerRoots ((ts i).cutSlots (regularDeleted p i))) :
    let f := (RegularComponentMatching.rowMatching d p hindex h i j root e a).slot
    ∀ s q,
      ((ts j).encode.toShape.ExteriorVertex (e.map.square a) (.inr (f s).1) ↔
        (ts j).encode.toShape.ExteriorVertex (e.map.square a) (.inr (f q).1)) ↔
      ((ts i).encode.toShape.ExteriorVertex a.val (.inr s.1) ↔
        (ts i).encode.toShape.ExteriorVertex a.val (.inr q.1)) := by
  classical
  let f := (RegularComponentMatching.rowMatching d p hindex h i j root e a).slot
  have hconstant (s q : (ts i).encode.toShape.RowSlot a.val)
      (hs : ¬(ts i).encode.toShape.ExteriorVertex a.val (.inr s.1))
      (hq : ¬(ts i).encode.toShape.ExteriorVertex a.val (.inr q.1)) :
      (ts j).encode.toShape.ExteriorVertex (e.map.square a) (.inr (f s).1) ↔
        (ts j).encode.toShape.ExteriorVertex (e.map.square a) (.inr (f q).1) := by
    have hso := ((ts i).rowSlotOwner_eq_self_iff a.val s).mpr hs
    have hqo := ((ts i).rowSlotOwner_eq_self_iff a.val q).mpr hq
    let R := ((ts i).ownedShape a.val).AvoidStep (.inl a.val)
    have hdomain (y : (ts i).encode.toShape.Vertex) (hy : Relation.ReflTransGen R (.inr s.1) y) :
        y ∉ componentDeleted p i root :=
      (not_mem_componentDeleted_iff p i root y).mpr
        (owned_route_in_regular_component ts p i root a hclean s hso hy)
    have hroute := (ts i).own_slots_reachAvoid_ownedShape a.val s q hso hqo
    have hmap := e.map.reachAvoid_map_of_domain a R
      (fun _ _ hstep => ⟨hstep.1, hstep.2.1,
        SquareTree.owned_adjacent_original (ts i) a.val hstep.2.2⟩)
      (.inr s.1) hdomain hroute
    have hsc := hdomain (.inr s.1) .refl
    have hqc := hdomain (.inr q.1) hroute
    have hfs : (f s).1 = e.map.circle ⟨s.1, hsc⟩ :=
      RegularComponentMatching.rowMatching_circle d p hindex h i j root e a s hsc
    have hfq : (f q).1 = e.map.circle ⟨q.1, hqc⟩ :=
      RegularComponentMatching.rowMatching_circle d p hindex h i j root e a q hqc
    rw [hfs, hfq]
    exact ⟨fun hx => hx.append hmap, fun hy => hy.append hmap.symm⟩
  have hp := preserves_pairs_of_one_side_constant f
    (fun s => ¬(ts i).encode.toShape.ExteriorVertex a.val (.inr s.1))
    (fun z => (ts j).encode.toShape.ExteriorVertex (e.map.square a) (.inr z.1))
    (by convert (SquareTree.encode_rowSlot_partition (ts i) a.val).2 using 1; congr!)
    (by convert (SquareTree.encode_rowSlot_partition (ts j) (e.map.square a)).1 using 1)
    (by convert (SquareTree.encode_rowSlot_partition (ts j) (e.map.square a)).2 using 1) hconstant
  change ∀ s q : (ts i).encode.toShape.RowSlot a.val,
    ((ts j).encode.toShape.ExteriorVertex (e.map.square a) (.inr (f s).1) ↔
      (ts j).encode.toShape.ExteriorVertex (e.map.square a) (.inr (f q).1)) ↔
    ((ts i).encode.toShape.ExteriorVertex a.val (.inr s.1) ↔
      (ts i).encode.toShape.ExteriorVertex a.val (.inr q.1))
  intro s q
  simpa only [not_iff_not] using hp s q

private theorem squareTree_index_le_two (t : SquareTree) (b : Fin t.encode.toShape.squares)
    (c : Fin t.encode.toShape.circles) : t.encode.toShape.index b c ≤ 2 := by
  have h := Cactus.encode_index_le_two t.compress
  rw [SquareTree.encode_compress] at h
  exact h b c

private theorem squareTree_square_not_isolated (t : SquareTree)
    (b : Fin t.encode.toShape.squares) : ∃ c, t.encode.toShape.index b c ≠ 0 := by
  have h := Cactus.encode_square_not_isolated t.compress
  rw [SquareTree.encode_compress] at h
  exact h b

/-- Complete local existence statement: every regular square of a nonzero
encoded overlap has its actual component partner and full slot matcher, and
an untouched owner forces unordered pair preservation. The conclusion makes
no assumed component map or recognition hypothesis. -/
theorem squareTree_uncut_component_partition_exists {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (p : TraceOverlapPattern (fun i => (ts i).encode.toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k)
    (a : Fin (ts i).encode.toShape.squares)
    (ha : Quotient.mk p.square ⟨i, a⟩ ∉ exceptionalSquares p) :
    ∃ j, i ≠ j ∧ ∃ e : RegularComponentMatching p i
      ⟨.inl a, (square_not_mem_regularDeleted p i a).mpr ha⟩ j,
      let root : TraceCut.Retained (regularDeleted p i) :=
        ⟨.inl a, (square_not_mem_regularDeleted p i a).mpr ha⟩
      let a' : {b : Fin (ts i).encode.toShape.squares //
          (.inl b : (ts i).encode.toShape.Vertex) ∉ componentDeleted p i root} :=
        ⟨a, root_not_mem_componentDeleted p i root⟩
      let f := (RegularComponentMatching.rowMatching d p
        (fun t => squareTree_index_le_two (ts t)) h i j root e a').slot
      a ∉ (ts i).cutOwnerRoots ((ts i).cutSlots (regularDeleted p i)) →
        ∀ s q,
          ((ts j).encode.toShape.ExteriorVertex (e.map.square a') (.inr (f s).1) ↔
            (ts j).encode.toShape.ExteriorVertex (e.map.square a') (.inr (f q).1)) ↔
          ((ts i).encode.toShape.ExteriorVertex a (.inr s.1) ↔
            (ts i).encode.toShape.ExteriorVertex a (.inr q.1)) := by
  obtain ⟨j, hij, ⟨e⟩⟩ := regular_component_matching_exists d p
    (fun t => squareTree_index_le_two (ts t))
    (fun t => squareTree_square_not_isolated (ts t)) h i a ha
  refine ⟨j, hij, e, ?_⟩
  dsimp only
  intro hclean
  exact RegularComponentMatching.rowMatching_partition_preserved ts d p
    (fun t => squareTree_index_le_two (ts t)) h i j _ e
    ⟨a, root_not_mem_componentDeleted p i _⟩ hclean

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
