import graph.labeling_isomorphism
import random_matrix.gaussian

/-!
# Overlap

This module collects the following parts, each in its own section:

- `words`: Exact trace-word expansion of a finite graph combination
- `overlap`: Exact overlap partition of graph trace moments
-/

/-! ## `words` -/

section

/-!
# Exact trace-word expansion of a finite graph combination

These identities keep the signed coefficient product of each ordered graph
word. They precede the further regrouping of vertex labelings by their overlap
partitions and do not use any asymptotic counting bound.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.IsomorphismReduction

variable {α M N : Type*} [AddCommMonoid M] [Module ℝ M]
  [AddCommMonoid N] [Module ℝ N]

theorem wordSum_linearMap (f : α →₀ ℝ) (K : List α → M)
    (L : M →ₗ[ℝ] N) (n : ℕ) :
    L (wordSum f K n) = wordSum f (fun ts => L (K ts)) n := by
  classical
  induction n generalizing K with
  | zero => rfl
  | succ n ih => simp only [wordSum, Finsupp.sum, map_sum, map_smul, ih]

theorem wordSum_matrixProduct {α : Type*} (f : α →₀ ℝ) {d : ℕ}
    (A : α → Mat d) (n : ℕ) :
    wordSum f (fun ts => (ts.map A).prod) n =
      (Finsupp.linearCombination ℝ A f) ^ n := by
  classical
  induction n with
  | zero => simp [wordSum]
  | succ n ih =>
    have hinner (a : α) :
        wordSum f (fun ts => A a * (ts.map A).prod) n =
          A a * wordSum f (fun ts => (ts.map A).prod) n := by
      exact (wordSum_linearMap f _ (LinearMap.mulLeft ℝ (A a)) n).symm
    simp only [wordSum, List.map_cons, List.prod_cons, hinner, ih, pow_succ',
      Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, smul_mul_assoc]

end IsomorphismReduction

namespace TraceWords

open Quantitative ProperRecursion IsomorphismReduction

/-- A finite product can be regrouped by the coordinate at which each factor
is evaluated. This is the algebraic part of Gaussian overlap factorization. -/
theorem prod_eq_prod_coordinateFibers {ι Q : Type*} [Fintype ι] [Fintype Q] [DecidableEq Q]
    (label : ι → Q) (F : ι → ℝ → ℝ) (x : Q → ℝ) :
    (∏ i, F i (x (label i))) =
      ∏ q, ∏ i, if label i = q then F i (x q) else 1 := by
  classical
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  exact (Fintype.prod_ite_eq (label i) (fun q => F i (x q))).symm

/-- Exact Gaussian factorization for any collection of coordinate factors,
including arbitrarily many factors evaluated at one coordinate. -/
theorem integral_labeled_product {ι : Type*} [Fintype ι] {d m : ℕ}
    (label : ι → Fin m × Fin d) (F : ι → ℝ → ℝ) :
    (∫ v : Fin m → Fin d → ℝ, ∏ i, F i (v (label i).1 (label i).2)
      ∂gaussianSample d m) =
      ∏ q : Fin m × Fin d, ∫ x : ℝ,
        ∏ i, if label i = q then F i x else 1
        ∂gaussianReal 0 (d : ℝ≥0)⁻¹ := by
  classical
  rw [← gaussianSample_eq_map_curry, integral_map_equiv]
  simp only [MeasurableEquiv.curry_apply]
  simp_rw [prod_eq_prod_coordinateFibers label F]
  simpa using integral_fintype_prod_eq_prod
    (μ := fun _ : Fin m × Fin d => gaussianReal 0 (d : ℝ≥0)⁻¹)
    (fun q (x : ℝ) => ∏ i, if label i = q then F i x else 1)

/-- Distinct sample coordinates are independent even when only a finite
embedded subset of all coordinates is used. -/
theorem integral_injective_product {Q : Type*} [Fintype Q] {d m : ℕ}
    (label : Q ↪ Fin m × Fin d) (F : Q → ℝ → ℝ) :
    (∫ v : Fin m → Fin d → ℝ, ∏ q, F q (v (label q).1 (label q).2)
      ∂gaussianSample d m) =
      ∏ q, ∫ x : ℝ, F q x ∂gaussianReal 0 (d : ℝ≥0)⁻¹ := by
  classical
  rw [integral_labeled_product]
  let H (b : Fin m × Fin d) : ℝ :=
    ∫ x : ℝ, ∏ q, if label q = b then F q x else 1
      ∂gaussianReal 0 (d : ℝ≥0)⁻¹
  have hout (b : Fin m × Fin d)
      (hb : b ∉ Finset.univ.image label) : H b = 1 := by
    have hne (q : Q) : label q ≠ b := by
      intro h
      exact hb (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, h⟩)
    simp [H, hne]
  have hin (q : Q) : H (label q) =
      ∫ x : ℝ, F q x ∂gaussianReal 0 (d : ℝ≥0)⁻¹ := by
    simp only [H, label.injective.eq_iff]
    simp only [Fintype.prod_ite_eq']
  change (∏ b, H b) = _
  calc
    _ = ∏ b ∈ Finset.univ.image label, H b :=
      (Finset.prod_subset (Finset.subset_univ _) (fun b _ hb => hout b hb)).symm
    _ = ∏ q, H (label q) := Finset.prod_image label.injective.injOn
    _ = _ := Finset.prod_congr rfl (fun q _ => hin q)

/-- The exact moment of a labeled product depends only on its coordinate
partition. This is the Gaussian factor in each overlap-pattern weight. -/
theorem integral_partitioned_product {ι Q : Type*} [Fintype ι] [Fintype Q] [DecidableEq Q]
    {d m : ℕ} (classOf : ι → Q) (label : Q ↪ Fin m × Fin d)
    (F : ι → ℝ → ℝ) :
    (∫ v : Fin m → Fin d → ℝ,
      ∏ i, F i (v (label (classOf i)).1 (label (classOf i)).2)
      ∂gaussianSample d m) =
      ∏ q, ∫ x : ℝ, ∏ i, if classOf i = q then F i x else 1
        ∂gaussianReal 0 (d : ℝ≥0)⁻¹ := by
  classical
  have hprod (v : Fin m → Fin d → ℝ) :
      (∏ i, F i (v (label (classOf i)).1 (label (classOf i)).2)) =
        ∏ q, ∏ i, if classOf i = q then F i (v (label q).1 (label q).2) else 1 :=
    prod_eq_prod_coordinateFibers classOf F (fun q => v (label q).1 (label q).2)
  simp_rw [hprod]
  exact integral_injective_product label (fun q x =>
    ∏ i, if classOf i = q then F i x else 1)

/-- The ordered product of the concrete matrices in one supported graph word. -/
noncomputable def matrixWord {d m k : ℕ} (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (ts : Fin k → f.support) : Mat d :=
  (List.ofFn (fun i => (Cactus.encode (ts i).val).toShape.matrix v)).prod

theorem evaluate_pow_eq_wordSum {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (k : ℕ) :
    evaluate v f ^ k = ∑ ts : Fin k → f.support,
      (∏ i, f (ts i).val) • matrixWord v f ts := by
  classical
  unfold evaluate
  rw [← wordSum_matrixProduct, wordSum_eq_tuple]
  simp only [matrixWord, List.map_ofFn, Function.comp_def]

theorem evaluate_trace_pow_eq_words {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (k : ℕ) :
    (evaluate v f ^ k).trace = ∑ ts : Fin k → f.support,
      (∏ i, f (ts i).val) * (matrixWord v f ts).trace := by
  classical
  rw [evaluate_pow_eq_wordSum, Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul]

theorem matrixWord_entry_isPolyFn {d m k : ℕ} (f : DerivationTree →₀ ℝ)
    (ts : Fin k → f.support) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => matrixWord v f ts i j) := by
  classical
  have hprod (ls : List DerivationTree) : ∀ i j : Fin d,
      IsPolyFn (fun v : Fin m → Fin d → ℝ =>
        (ls.map (fun t => (Cactus.encode t).toShape.matrix v)).prod i j) := by
    induction ls with
    | nil => intro i j; exact IsPolyFn.const _
    | cons t ls ih =>
      intro i j
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      exact IsPolyFn.sum _ (fun a _ =>
        ((Cactus.encode t).toShape.matrix_isPolyFn i a).mul (ih a j))
  simpa only [matrixWord, List.map_ofFn, Function.comp_def] using
    hprod (List.ofFn (fun i => (ts i).val)) i j

theorem matrixWord_trace_isPolyFn {d m k : ℕ} (f : DerivationTree →₀ ℝ)
    (ts : Fin k → f.support) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => (matrixWord v f ts).trace) := by
  simp only [Matrix.trace, Matrix.diag]
  exact IsPolyFn.sum _ (fun i _ => matrixWord_entry_isPolyFn f ts i i)

/-- The Gaussian trace moment is the exact signed sum of its ordered graph-word
moments. No restriction on the trace order or coefficients is needed. -/
theorem integral_evaluate_trace_pow_eq_words {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (k : ℕ) :
    (∫ v, (evaluate v f ^ k).trace ∂gaussianSample d m) =
      ∑ ts : Fin k → f.support, (∏ i, f (ts i).val) *
        ∫ v, (matrixWord v f ts).trace ∂gaussianSample d m := by
  classical
  simp_rw [evaluate_trace_pow_eq_words]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro ts _
    exact ((matrixWord_trace_isPolyFn f ts).smul _).integrable

end TraceWords
end EllipsoidFitting.Graph

end

/-! ## `overlap` -/

section

/-!
# Exact overlap partition of graph trace moments

Vertex labelings are grouped by equality of their square and circle occurrences.
Injective quotient labels contribute descending factorials. Independence of Gaussian
coordinates factors each overlap weight into scalar Hermite product moments.
The trace exponent must be positive: the zeroth trace moment is `Tr I = d`.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

abbrev SquareOccurrence {k : ℕ} (τ : Fin k → BipartiteShape) := Σ i, Fin (τ i).squares
abbrev CircleOccurrence {k : ℕ} (τ : Fin k → BipartiteShape) := Σ i, Fin (τ i).circles

def nextIndex {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Partitions of vertex occurrences, not assumptions about a random matrix. Labelings are
injective within each factor; adjacent factors share the trace boundary. -/
structure TraceOverlapPattern {k : ℕ} (τ : Fin k → BipartiteShape) where
  square : Setoid (SquareOccurrence τ)
  circle : Setoid (CircleOccurrence τ)
  square_injective : ∀ i s t, square.r ⟨i, s⟩ ⟨i, t⟩ → s = t
  circle_injective : ∀ i s t, circle.r ⟨i, s⟩ ⟨i, t⟩ → s = t
  trace_boundary : ∀ i, circle.r ⟨i, (τ i).right⟩ ⟨nextIndex i, (τ (nextIndex i)).left⟩

private instance finiteSetoid (α : Type*) [Finite α] : Finite (Setoid α) := by
  apply Finite.of_injective (fun s : Setoid α => s.r)
  intro s t hst
  cases s
  cases t
  cases hst
  rfl

private instance finiteOverlap {k : ℕ} (τ : Fin k → BipartiteShape) :
    Finite (TraceOverlapPattern τ) := by
  apply Finite.of_injective (fun p : TraceOverlapPattern τ => (p.square, p.circle))
  intro p r hpr
  cases p
  cases r
  cases hpr
  rfl

noncomputable instance {k : ℕ} (τ : Fin k → BipartiteShape) :
    Fintype (TraceOverlapPattern τ) := Fintype.ofFinite _

/-- Descending factorials count distinct class labels. Each coordinate-edge class contributes
one scalar product moment, computable by `hermite_product_wick_expansion`. -/
noncomputable def overlapWeight {k : ℕ} {τ : Fin k → BipartiteShape}
    (d m : ℕ) (p : TraceOverlapPattern τ) : ℝ := by
  letI : Fintype (Quotient p.square) := Fintype.ofFinite _
  letI : Fintype (Quotient p.circle) := Fintype.ofFinite _
  exact (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
    (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) *
    ∏ s : Quotient p.square, ∏ c : Quotient p.circle,
      ∫ x : ℝ, ∏ i, ∏ b : Fin (τ i).squares, ∏ e : Fin (τ i).circles,
        if Quotient.mk p.square ⟨i, b⟩ = s ∧ Quotient.mk p.circle ⟨i, e⟩ = c
        then (sampleHermite d ((τ i).index b e)).eval x else 1
        ∂gaussianReal 0 (d : ℝ≥0)⁻¹

noncomputable def traceOverlapSum (d m : ℕ) (f : DerivationTree →₀ ℝ) (k : ℕ) : ℝ :=
  ∑ ts : Fin k → f.support, (∏ i, f (ts i).val) *
    ∑ p : TraceOverlapPattern (fun i => (Cactus.encode (ts i).val).toShape),
      overlapWeight d m p

structure TraceOccurrenceLabeling {k : ℕ} (τ : Fin k → BipartiteShape) (d m : ℕ) where
  square : SquareOccurrence τ → Fin m
  circle : CircleOccurrence τ → Fin d
  square_injective : ∀ i, Function.Injective (fun s => square ⟨i, s⟩)
  circle_injective : ∀ i, Function.Injective (fun s => circle ⟨i, s⟩)
  trace_boundary : ∀ i, circle ⟨i, (τ i).right⟩ =
    circle ⟨nextIndex i, (τ (nextIndex i)).left⟩

theorem TraceOccurrenceLabeling.ext {k : ℕ} {τ : Fin k → BipartiteShape} {d m : ℕ}
    {l r : TraceOccurrenceLabeling τ d m}
    (hs : l.square = r.square) (hc : l.circle = r.circle) : l = r := by
  cases l
  cases r
  cases hs
  cases hc
  rfl

theorem traceOverlapPattern_ext {k : ℕ} {τ : Fin k → BipartiteShape}
    {p q : TraceOverlapPattern τ} (hs : p.square = q.square) (hc : p.circle = q.circle) :
    p = q := by
  cases p
  cases q
  cases hs
  cases hc
  rfl

def TraceOccurrenceLabeling.pattern {k : ℕ} {τ : Fin k → BipartiteShape} {d m : ℕ}
    (l : TraceOccurrenceLabeling τ d m) : TraceOverlapPattern τ where
  square := Setoid.ker l.square
  circle := Setoid.ker l.circle
  square_injective i _ _ h := l.square_injective i h
  circle_injective i _ _ h := l.circle_injective i h
  trace_boundary := l.trace_boundary

def TraceOverlapPattern.ofClassLabels {k : ℕ} {τ : Fin k → BipartiteShape} {d m : ℕ}
    (p : TraceOverlapPattern τ)
    (s : Quotient p.square ↪ Fin m) (c : Quotient p.circle ↪ Fin d) :
    TraceOccurrenceLabeling τ d m where
  square a := s (Quotient.mk p.square a)
  circle a := c (Quotient.mk p.circle a)
  square_injective i _ _ h := p.square_injective i _ _ (Quotient.exact (s.injective h))
  circle_injective i _ _ h := p.circle_injective i _ _ (Quotient.exact (c.injective h))
  trace_boundary i := congrArg c (Quotient.sound (p.trace_boundary i))

theorem TraceOverlapPattern.ofClassLabels_pattern {k : ℕ} {τ : Fin k → BipartiteShape}
    {d m : ℕ} (p : TraceOverlapPattern τ)
    (s : Quotient p.square ↪ Fin m) (c : Quotient p.circle ↪ Fin d) :
    (p.ofClassLabels s c).pattern = p := by
  apply traceOverlapPattern_ext
  · apply Setoid.ext
    intro a b
    change (s (Quotient.mk p.square a) = s (Quotient.mk p.square b)) ↔ p.square.r a b
    rw [s.injective.eq_iff, Quotient.eq]
  · apply Setoid.ext
    intro a b
    change (c (Quotient.mk p.circle a) = c (Quotient.mk p.circle b)) ↔ p.circle.r a b
    rw [c.injective.eq_iff, Quotient.eq]

/-- Each trace-compatible labeling is uniquely its overlap partition together
with an injective label of each square and circle class. -/
noncomputable def traceClassLabelingEquiv {k : ℕ} (τ : Fin k → BipartiteShape) (d m : ℕ) :
    (Σ p : TraceOverlapPattern τ,
      (Quotient p.square ↪ Fin m) × (Quotient p.circle ↪ Fin d)) ≃
      TraceOccurrenceLabeling τ d m :=
  Equiv.ofBijective (fun l => l.1.ofClassLabels l.2.1 l.2.2) (by
    constructor
    · intro x y h
      rcases x with ⟨p, s, c⟩
      rcases y with ⟨q, s', c'⟩
      have hp : p = q := by
        have he := congrArg TraceOccurrenceLabeling.pattern h
        simpa only [TraceOverlapPattern.ofClassLabels_pattern] using he
      cases hp
      have hs : s = s' := by
        apply Function.Embedding.ext
        intro a
        induction a using Quotient.inductionOn with
        | h a => exact congrFun (congrArg TraceOccurrenceLabeling.square h) a
      have hc : c = c' := by
        apply Function.Embedding.ext
        intro a
        induction a using Quotient.inductionOn with
        | h a => exact congrFun (congrArg TraceOccurrenceLabeling.circle h) a
      cases hs
      cases hc
      rfl
    · intro l
      refine ⟨⟨l.pattern, ⟨Setoid.kerLift l.square, Setoid.kerLift_injective _⟩,
        ⟨Setoid.kerLift l.circle, Setoid.kerLift_injective _⟩⟩, ?_⟩
      exact TraceOccurrenceLabeling.ext rfl rfl)

private instance traceOccurrenceLabeling_finite {k : ℕ}
    (τ : Fin k → BipartiteShape) (d m : ℕ) : Finite (TraceOccurrenceLabeling τ d m) := by
  apply Finite.of_injective (fun l : TraceOccurrenceLabeling τ d m => (l.square, l.circle))
  intro l r h
  exact TraceOccurrenceLabeling.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

noncomputable instance {k : ℕ} (τ : Fin k → BipartiteShape) (d m : ℕ) :
    Fintype (TraceOccurrenceLabeling τ d m) := Fintype.ofFinite _

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) := Fintype.ofFinite _

/-- The multiplicity of an overlap pattern is exactly the two descending
factorials appearing in `overlapWeight`. -/
theorem sum_traceOccurrenceLabelings {k : ℕ} (τ : Fin k → BipartiteShape)
    (d m : ℕ) (F : TraceOverlapPattern τ → ℝ) :
    (∑ l : TraceOccurrenceLabeling τ d m, F l.pattern) =
      ∑ p : TraceOverlapPattern τ,
        (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
        (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * F p := by
  classical
  rw [← (traceClassLabelingEquiv τ d m).sum_comp]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  change (∑ y : (Quotient p.square ↪ Fin m) × (Quotient p.circle ↪ Fin d),
    F (p.ofClassLabels y.1 y.2).pattern) = _
  simp only [TraceOverlapPattern.ofClassLabels_pattern, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_embedding_eq,
    Fintype.card_fin, Nat.card_eq_fintype_card, Nat.cast_mul]

/-- The product of all edge Hermite factors in one trace-compatible labeling. -/
noncomputable def TraceOccurrenceLabeling.weight {k : ℕ} {τ : Fin k → BipartiteShape}
    {d m : ℕ} (l : TraceOccurrenceLabeling τ d m) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏ i, ∏ b : Fin (τ i).squares, ∏ e : Fin (τ i).circles,
    (sampleHermite d ((τ i).index b e)).eval
      (v (l.square ⟨i, b⟩) (l.circle ⟨i, e⟩))

/-- The scalar Gaussian product moments attached to the coordinate classes of
an overlap pattern. -/
noncomputable def overlapMoment {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) : ℝ :=
  ∏ s : Quotient p.square, ∏ c : Quotient p.circle,
    ∫ x : ℝ, ∏ i, ∏ b : Fin (τ i).squares, ∏ e : Fin (τ i).circles,
      if Quotient.mk p.square ⟨i, b⟩ = s ∧ Quotient.mk p.circle ⟨i, e⟩ = c
      then (sampleHermite d ((τ i).index b e)).eval x else 1
      ∂gaussianReal 0 (d : ℝ≥0)⁻¹

theorem integral_weight_ofClassLabels {k : ℕ} {τ : Fin k → BipartiteShape}
    {d m : ℕ} (p : TraceOverlapPattern τ)
    (s : Quotient p.square ↪ Fin m) (c : Quotient p.circle ↪ Fin d) :
    (∫ v, (p.ofClassLabels s c).weight v ∂gaussianSample d m) = overlapMoment d p := by
  classical
  let I := Σ i : Fin k, Fin (τ i).squares × Fin (τ i).circles
  let classOf (a : I) : Quotient p.square × Quotient p.circle :=
    (Quotient.mk p.square ⟨a.1, a.2.1⟩, Quotient.mk p.circle ⟨a.1, a.2.2⟩)
  let F (a : I) (x : ℝ) : ℝ := (sampleHermite d ((τ a.1).index a.2.1 a.2.2)).eval x
  have h := TraceWords.integral_partitioned_product classOf (s.prodMap c) F
  simpa only [I, classOf, F, TraceOccurrenceLabeling.weight,
    TraceOverlapPattern.ofClassLabels, overlapMoment, Fintype.prod_sigma,
    Fintype.prod_prod_type, Function.Embedding.coe_prodMap, Prod.map_apply,
    Prod.mk.injEq] using h

theorem integral_traceOccurrenceLabeling_weight {k : ℕ} {τ : Fin k → BipartiteShape}
    {d m : ℕ} (l : TraceOccurrenceLabeling τ d m) :
    (∫ v, l.weight v ∂gaussianSample d m) = overlapMoment d l.pattern := by
  have h := integral_weight_ofClassLabels l.pattern
    (Function.Embedding.mk (Setoid.kerLift l.square) (Setoid.kerLift_injective _))
    (Function.Embedding.mk (Setoid.kerLift l.circle) (Setoid.kerLift_injective _))
  exact h

/-- Exact sum over every overlap partition, with all finite-dimensional
labeling multiplicities and scalar Gaussian moments retained. -/
theorem sum_integral_traceOccurrenceLabeling_weight {k : ℕ}
    (τ : Fin k → BipartiteShape) (d m : ℕ) :
    (∑ l : TraceOccurrenceLabeling τ d m,
      ∫ v, l.weight v ∂gaussianSample d m) =
      ∑ p : TraceOverlapPattern τ, overlapWeight d m p := by
  simp_rw [integral_traceOccurrenceLabeling_weight]
  rw [sum_traceOccurrenceLabelings]
  apply Finset.sum_congr rfl
  intro p _
  rfl

theorem nextIndex_last (n : ℕ) : nextIndex (Fin.last n) = 0 := by
  apply Fin.ext
  simp [nextIndex]

theorem nextIndex_castSucc {n : ℕ} (i : Fin n) : nextIndex i.castSucc = i.succ := by
  apply Fin.ext
  simp only [nextIndex, Fin.val_castSucc, Fin.val_succ]
  apply Nat.mod_eq_of_lt
  omega

theorem matrixUnit_mul {d : ℕ} (a b c e : Fin d) :
    (Matrix.single a b (1 : ℝ)) * Matrix.single c e 1 =
      if b = c then Matrix.single a e 1 else 0 := by
  classical
  by_cases h : b = c
  · subst c
    simp only [ite_true, Matrix.single_mul_single_same, mul_one]
  · rw [ite_eq_right h]
    exact Matrix.single_mul_single_of_ne (c := (1 : ℝ)) a b c h 1

theorem matrixUnits_product {d : ℕ} (n : ℕ) (l r : Fin (n + 1) → Fin d) :
    (List.ofFn (fun i => Matrix.single (l i) (r i) (1 : ℝ))).prod =
      if (∀ i : Fin n, r i.castSucc = l i.succ)
      then Matrix.single (l 0) (r (Fin.last n)) 1 else 0 := by
  classical
  induction n with
  | zero => simp [List.ofFn_succ]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih]
    have hcond : (∀ i : Fin (n + 1), r i.castSucc = l i.succ) ↔
        r 0 = l (0 : Fin (n + 1)).succ ∧
          ∀ i : Fin n, r i.castSucc.succ = l i.succ.succ := by
      rw [Fin.forall_fin_succ]
      rfl
    by_cases hh : r 0 = l (0 : Fin (n + 1)).succ <;>
      by_cases ht : ∀ i : Fin n, r i.castSucc.succ = l i.succ.succ <;>
      simp [hcond, hh, ht, matrixUnit_mul]

/-- A nonempty cyclic word of matrix units has trace one precisely when every
adjacent boundary label matches, and has trace zero otherwise. -/
theorem matrixUnits_trace {d k : ℕ} (l r : Fin k → Fin d) (hk : 0 < k) :
    (List.ofFn (fun i => Matrix.single (l i) (r i) (1 : ℝ))).prod.trace =
      if (∀ i, r i = l (nextIndex i)) then 1 else 0 := by
  classical
  cases k with
  | zero => omega
  | succ n =>
    rw [matrixUnits_product]
    have hcycle : (∀ i, r i = l (nextIndex i)) ↔
        (∀ i : Fin n, r i.castSucc = l i.succ) ∧ r (Fin.last n) = l 0 := by
      rw [Fin.forall_iff_castSucc]
      simp only [nextIndex_last, nextIndex_castSucc]
      exact and_comm
    by_cases hi : ∀ i : Fin n, r i.castSucc = l i.succ
    · rw [ite_eq_left hi]
      by_cases hc : r (Fin.last n) = l 0
      · simp [hcycle, hi, hc]
      · simp [hcycle, hi, hc, Ne.symm hc]
    · simp [hcycle, hi]

theorem matrixProduct_sum {d k : ℕ} (α : Fin k → Type*) [∀ i, Fintype (α i)]
    (A : ∀ i, α i → Mat d) :
    (List.ofFn (fun i => ∑ a : α i, A i a)).prod =
      ∑ choices : ∀ i, α i, (List.ofFn (fun i => A i (choices i))).prod := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv α)]
    simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, List.ofFn_succ,
      List.prod_cons, Fin.cons_zero, Fin.cons_succ]
    rw [ih]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]

theorem matrixProduct_smul {d k : ℕ} (a : Fin k → ℝ) (A : Fin k → Mat d) :
    (List.ofFn (fun i => a i • A i)).prod =
      (∏ i, a i) • (List.ofFn A).prod := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons, ih, Fin.prod_univ_succ,
      smul_mul_smul_comm]

theorem graph_matrix_eq_sum_units (τ : BipartiteShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    τ.matrix v = ∑ l : (Fin τ.squares ↪ Fin m) × (Fin τ.circles ↪ Fin d),
      τ.labelingWeight v l.1 l.2 • Matrix.single (l.2 τ.left) (l.2 τ.right) 1 := by
  classical
  ext i j
  simp only [BipartiteShape.matrix, Matrix.sum_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]

def traceFactorCondition {k d m : ℕ} (τ : Fin k → BipartiteShape)
    (l : ∀ i, (Fin (τ i).squares ↪ Fin m) × (Fin (τ i).circles ↪ Fin d)) : Prop :=
  ∀ i, (l i).2 (τ i).right = (l (nextIndex i)).2 (τ (nextIndex i)).left

abbrev TraceFactorLabeling {k : ℕ} (τ : Fin k → BipartiteShape) (d m : ℕ) :=
  {l : ∀ i, (Fin (τ i).squares ↪ Fin m) × (Fin (τ i).circles ↪ Fin d) //
    traceFactorCondition τ l}

def traceFactorOccurrenceEquiv {k : ℕ} (τ : Fin k → BipartiteShape) (d m : ℕ) :
    TraceFactorLabeling τ d m ≃ TraceOccurrenceLabeling τ d m where
  toFun l := {
    square := fun a => (l.val a.1).1 a.2
    circle := fun a => (l.val a.1).2 a.2
    square_injective := fun i => (l.val i).1.injective
    circle_injective := fun i => (l.val i).2.injective
    trace_boundary := l.property }
  invFun l := ⟨fun i =>
    (⟨fun a => l.square ⟨i, a⟩, l.square_injective i⟩,
      ⟨fun a => l.circle ⟨i, a⟩, l.circle_injective i⟩), l.trace_boundary⟩
  left_inv l := by
    apply Subtype.ext
    funext i
    apply Prod.ext <;> apply Function.Embedding.ext <;> intro a <;> rfl
  right_inv l := TraceOccurrenceLabeling.ext rfl rfl

/-- Deterministic trace expansion into all trace-compatible injective
labelings of the individual graph factors. -/
theorem matrixProduct_trace_eq_occurrenceLabelings {k d m : ℕ}
    (τ : Fin k → BipartiteShape) (v : Fin m → Fin d → ℝ) (hk : 0 < k) :
    (List.ofFn (fun i => (τ i).matrix v)).prod.trace =
      ∑ l : TraceOccurrenceLabeling τ d m, l.weight v := by
  classical
  simp_rw [graph_matrix_eq_sum_units]
  rw [matrixProduct_sum, Matrix.trace_sum]
  simp_rw [matrixProduct_smul, Matrix.trace_smul, matrixUnits_trace _ _ hk]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype _ (p := traceFactorCondition τ) (by simp [traceFactorCondition])]
  apply Fintype.sum_equiv (traceFactorOccurrenceEquiv τ d m)
  intro l
  rfl

theorem TraceOccurrenceLabeling.weight_isPolyFn {k : ℕ} {τ : Fin k → BipartiteShape}
    {d m : ℕ} (l : TraceOccurrenceLabeling τ d m) : IsPolyFn l.weight := by
  apply IsPolyFn.prod
  intro i _
  exact (τ i).labelingWeight_isPolyFn
    ⟨fun a => l.square ⟨i, a⟩, l.square_injective i⟩
    ⟨fun a => l.circle ⟨i, a⟩, l.circle_injective i⟩

theorem integral_matrixProduct_trace_overlap {k d m : ℕ}
    (τ : Fin k → BipartiteShape) (hk : 0 < k) :
    (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i => (τ i).matrix v)).prod.trace
      ∂gaussianSample d m) =
      ∑ p : TraceOverlapPattern τ, overlapWeight d m p := by
  simp_rw [matrixProduct_trace_eq_occurrenceLabelings τ _ hk]
  rw [integral_finsetSum]
  · exact sum_integral_traceOccurrenceLabeling_weight τ d m
  · intro l _
    exact l.weight_isPolyFn.integrable

/-- The exact finite overlap expansion of a nonempty trace cycle. -/
theorem evaluate_trace_overlap_expansion {d m : ℕ}
    (f : Quantitative.DerivationTree →₀ ℝ) (k : ℕ) (hk : 0 < k) :
    (∫ v, (ProperRecursion.evaluate v f ^ k).trace ∂gaussianSample d m) =
      traceOverlapSum d m f k := by
  rw [TraceWords.integral_evaluate_trace_pow_eq_words]
  unfold traceOverlapSum
  apply Finset.sum_congr rfl
  intro ts _
  apply congrArg (fun x : ℝ => (∏ i, f (ts i).val) * x)
  exact integral_matrixProduct_trace_overlap
    (fun i => (Cactus.encode (ts i).val).toShape) hk


end EllipsoidFitting.Graph.OriginalEstimatesProof

end
