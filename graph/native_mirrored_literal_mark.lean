import graph.positive.rank_one_inverse_error
import graph.k2.unit_scalar_envelope
import graph.small_coefficient_word_budget
import graph.minimal
import graph.actual.centered_collision_survivors

/-!
# Native mirrored literal mark

This module collects the following parts, each in its own section:

- `geometric_trace_assembly`: The actual deficit envelopes give the complete Gaussian trace bound
- `native_mirrored_literal_mark`: A reflected collision is a literal native source-right generator
-/

/-! ## `geometric_trace_assembly` -/

section

/-!
# The actual deficit envelopes give the complete Gaussian trace bound

This assembly sums the actual finite deficit fibers. The ideal Catalan
contribution uses at most half the radius, while all positive deficits use
at most one third. Signed coefficients reduce to an actual nonnegative
separated expansion with the same variance and smaller original budgets.
No weighted core estimate is asserted here: its exact input is displayed
as the bound on actualDeficitCoefficientSum.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

theorem sum_quarter_pow_Ico_le (D : ℕ) :
    (∑ δ ∈ Finset.Ico 1 (D+1), (1/4 : ℝ)^δ) ≤ 1/3 := by
  rw [Finset.sum_Ico_eq_sum_range]
  simpa only [Nat.add_sub_cancel, Nat.add_comm] using
    K2ScalarEnvelope.sum_quarter_pow_succ_le D

/-- The signed reduction keeps the original Proper, vertex and coefficient
budgets. The nonnegative input need only be proved on separated expansions.
The final noise parameter E is kept at the original budget throughout. -/
theorem gaussianPolynomialExpectation_even_le_of_nonnegative_separated
    {d m q Dv : ℕ} {γ A E : ℝ}
    (hbound : ∀ g : DerivationTree →₀ ℝ,
      (∀ t ∈ g.support, Cactus.Proper t) →
      (∀ t ∈ g.support, (Cactus.encode t).toShape.vertexCount ≤ Dv) →
      finiteCoefficientL1 g ≤ A → NonnegativeMoments.Separated g → (∀ t, 0 ≤ g t) →
      gaussianPolynomialExpectation d m (traceMomentPolynomial d m g (2*q)) ≤
        (d : ℝ)*(2*Real.sqrt (leadingVariance γ g)+E)^(2*q))
    (f : DerivationTree →₀ ℝ)
    (hproper : ∀ t ∈ f.support, Cactus.Proper t)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hA : finiteCoefficientL1 f ≤ A) :
    |gaussianPolynomialExpectation d m (traceMomentPolynomial d m f (2*q))| ≤
      (d : ℝ)*(2*Real.sqrt (leadingVariance γ f)+E)^(2*q) := by
  obtain ⟨g,hsub,hL,hsep,hpos,hvar,htrace⟩ :=
    NonnegativeMoments.exists_nonnegative_separated_majorant f
  have hg := hbound g (fun t ht => hproper t (hsub ht))
    (fun t ht => hsize t (hsub ht)) (hL.trans hA) hsep hpos
  have hh := htrace d m (2*q)
  rw [integral_evaluate_trace_pow,integral_evaluate_trace_pow] at hh
  exact hh.trans (by simpa only [hvar γ] using hg)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `native_mirrored_literal_mark` -/

section

/-! # A reflected collision is a literal native source-right generator -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.TraceReflection
open HorizontalInterval MinimalMarkedWick

noncomputable def literalMarkEquiv {K : ℕ} (ts : Fin K → Quantitative.DerivationTree) :
    LiteralCollisionMark (CorePhysical.Shapes (reverseTrees ts)) ≃ LiteralCollisionMark (CorePhysical.Shapes ts) :=
  Equiv.sumCongr (Equiv.prodCongr (squareEquiv ts) (squareEquiv ts))
    (Equiv.prodCongr (circleEquiv ts) (circleEquiv ts))

/-- Native source-right mark geometry, excluding its prescribed incoming
boundary glue. The first endpoint remains the actual source endpoint. -/
def LiteralCollisionMark.RealizedAtRight {K : ℕ} {τ : Fin K → BipartiteShape}
    (a : LiteralCollisionMark τ) (p : TraceOverlapPattern τ) (lo near source : Fin K) : Prop :=
  match a with
  | .inl (u,v) => u.1=source ∧ lo ≤ v.1 ∧ v.1 < source ∧ p.square.r u v
  | .inr (u,v) => u.1=source ∧ lo ≤ v.1 ∧ v.1 < source ∧ p.circle.r u v ∧
      (u.2≠(τ u.1).left ∨ v.1≠near ∨ v.2≠(τ v.1).right)

theorem literalMarkEquiv_realizedAtRight {K : ℕ}
    (ts : Fin K → Quantitative.DerivationTree) (p : TraceOverlapPattern (CorePhysical.Shapes ts))
    (i n j : Fin K) (a : LiteralCollisionMark (CorePhysical.Shapes (reverseTrees ts)))
    (ha : a.RealizedIn (reflected ts p) i n j) :
    LiteralCollisionMark.RealizedAtRight (literalMarkEquiv ts a) p j.rev n.rev i.rev := by
  cases a with
  | inl z =>
    rcases z with ⟨⟨u,a⟩,⟨v,b⟩⟩
    change u=i ∧ i < v ∧ v ≤ j ∧ _ at ha
    change u.rev=i.rev ∧ j.rev ≤ v.rev ∧ v.rev < i.rev ∧ _
    exact ⟨congrArg Fin.rev ha.1,Fin.rev_le_rev.mpr ha.2.2.1,
      Fin.rev_lt_rev.mpr ha.2.1,ha.2.2.2⟩
  | inr z =>
    rcases z with ⟨⟨u,a⟩,⟨v,b⟩⟩
    change u=i ∧ i < v ∧ v ≤ j ∧ _ ∧ _ at ha
    change u.rev=i.rev ∧ j.rev ≤ v.rev ∧ v.rev < i.rev ∧ _ ∧ _
    refine ⟨congrArg Fin.rev ha.1,Fin.rev_le_rev.mpr ha.2.2.1,
      Fin.rev_lt_rev.mpr ha.2.1,ha.2.2.2.1,?_⟩
    rcases ha.2.2.2.2 with hbad | hbad | hbad
    · left
      intro he
      apply hbad
      apply (mirrorIso ts u).circle.injective
      exact he.trans (mirrorIso ts u).right.symm
    · right; left
      intro he
      change v.rev=n.rev at he
      apply hbad
      simpa only [Fin.rev_rev] using congrArg Fin.rev he
    · right; right
      intro he
      apply hbad
      apply (mirrorIso ts v).circle.injective
      exact he.trans (mirrorIso ts v).left.symm

/-- Membership is expressed in actual native original occurrence order,
which is exactly what the finite oriented mark decoder records. -/
def NativeMarkMem {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    {C : Type*} {copy : Fin K → C} (M : WithinCopyCollisionMarks (CorePhysical.Shapes ts) copy)
    (a : LiteralCollisionMark (CorePhysical.Shapes (reverseTrees ts))) : Prop :=
  match a with
  | .inl (u,v) => (squareEquiv ts u,squareEquiv ts v) ∈ M.square
  | .inr (u,v) => (circleEquiv ts u,circleEquiv ts v) ∈ M.circle

/-- Realization of the stored native pair makes the same actual reflected
collision nonfresh on any refined quotient in which the generators hold. -/
theorem reflected_nonfresh_of_native_mark {K : ℕ}
    (ts : Fin K → Quantitative.DerivationTree) (p p0 : TraceOverlapPattern (CorePhysical.Shapes ts))
    {C : Type*} {copy : Fin K → C} (M : WithinCopyCollisionMarks (CorePhysical.Shapes ts) copy)
    (hM : M.Realized p0) (i n j : Fin K)
    (a : LiteralCollisionMark (CorePhysical.Shapes (reverseTrees ts)))
    (ha : a.RealizedIn (reflected ts p) i n j) (hmem : NativeMarkMem ts M a) :
    IntervalNonfresh (reflected ts p0) i n j := by
  cases a with
  | inl z =>
    rcases z with ⟨⟨u,a⟩,⟨v,b⟩⟩
    change u=i ∧ i < v ∧ v ≤ j ∧ _ at ha
    obtain ⟨rfl,hi,hj,_⟩ := ha
    exact ⟨v,hi,hj,Or.inl ⟨a,b,hM.1 _ hmem⟩⟩
  | inr z =>
    rcases z with ⟨⟨u,a⟩,⟨v,b⟩⟩
    change u=i ∧ i < v ∧ v ≤ j ∧ _ ∧ _ at ha
    obtain ⟨rfl,hi,hj,_,hbad⟩ := ha
    exact ⟨v,hi,hj,Or.inr ⟨a,b,hM.2 _ hmem,hbad⟩⟩

/-- The genuine generated minimal quotient has an actual S step in the
native source-right interval. The finite mark family only needs to store
the one chosen native literal pair from the reflected actual labels. -/
theorem minimal_marked_mirrored_interval_has_S {K d m : ℕ}
    (ts : Fin K → Quantitative.DerivationTree) (hd : 0 < d)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m) (W : OverlapWickWitness l.pattern)
    {C : Type*} {copy : Fin K → C} (M : WithinCopyCollisionMarks (CorePhysical.Shapes ts) copy)
    (hM : M.Realized l.pattern) (start n : ℕ) (hend : start+n+1 < K)
    (L : IntervalLabeling (reverseTrees ts) (labeling ts l) start n hend)
    (a : LiteralCollisionMark (CorePhysical.Shapes (reverseTrees ts)))
    (ha : a.RealizedIn (reflected ts l.pattern) (sourceBlock start n hend)
      (firstBlock start n hend) (lastBlock start n hend))
    (hmem : NativeMarkMem ts M a)
    (hsupported : ¬L.labels.BacktracksHead ∨
      ∃ x : FourierSlotOccurrence (CorePhysical.Shapes ts),
        (x.1.1=(sourceBlock start n hend).rev ∨ x.1.1=(firstBlock start n hend).rev) ∧
          (W.mate x).1.1≠(sourceBlock start n hend).rev ∧
          (W.mate x).1.1≠(firstBlock start n hend).rev) :
    ∃ s : Fin K, (lastBlock start n hend).rev ≤ s ∧
      s ≤ (sourceBlock start n hend).rev ∧ MiddleBlockStep (pattern W M hM) s := by
  have href := pattern_le_original W M hM
  exact refined_mirrored_interval_has_S ts hd l W (pattern W M hM) (MinimalMarkedWick.witness W M hM)
    href.1 href.2 (MinimalMarkedWick.witness_mate W M hM) start n hend L
    (reflected_nonfresh_of_native_mark ts l.pattern (pattern W M hM) M
      (marks_realized_pattern W M hM) _ _ _ a ha hmem) hsupported

end EllipsoidFitting.Graph.OriginalEstimatesProof.TraceReflection

end
