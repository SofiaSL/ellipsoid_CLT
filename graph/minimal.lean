import graph.overlap.wick_global_pairing
import graph.dimension_deficit
import Mathlib.Data.Setoid.Basic
import graph.horizontal.interval_labels
import graph.wick.matching_edge_chart
import graph.horizontal.oriented_refined_tail_tags

/-!
# Minimal

This module collects the following parts, each in its own section:

- `marked_wick_quotient`: The minimal original-slot Wick quotient with literal collision marks
- `marked_collision_gap`: The actual collision gap survives passage to the minimal marked quotient
- `marked_wick_invariance`: The marked Wick quotient depends only on the stored original-slot data
- `refined_mirrored_gap`: Source-right gaps on an actual refined Wick quotient
-/

/-! ## `marked_wick_quotient` -/

section

/-!
# The minimal original-slot Wick quotient with literal collision marks

The original shapes and the original global mate permutation are retained.
Only mandatory trace glue, mate endpoint identifications, and explicitly
chosen within-copy vertex collisions generate the new equivalence relations.
Every generator is a true relation in the original pattern. Consequently the
new quotient remains injective in each original factor and carries a genuine
coordinate-family Wick witness with exactly the same original-slot mates.

This construction does not claim that an arbitrary collection of marks forces
a positive deficit. Any marked geometric lower bound is a separate statement.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

/-- Literal chosen vertex pairs in distinct original factors of one residual
copy. The record does not supply a counting estimate or a deficit lower bound. -/
structure WithinCopyCollisionMarks {k : ℕ} (τ : Fin k → BipartiteShape)
    {C : Type*} (copy : Fin k → C) where
  square : Finset (SquareOccurrence τ × SquareOccurrence τ)
  circle : Finset (CircleOccurrence τ × CircleOccurrence τ)
  square_copy : ∀ z ∈ square, copy z.1.1 = copy z.2.1
  circle_copy : ∀ z ∈ circle, copy z.1.1 = copy z.2.1
  square_blocks_ne : ∀ z ∈ square, z.1.1 ≠ z.2.1
  circle_blocks_ne : ∀ z ∈ circle, z.1.1 ≠ z.2.1

/-- Realization says only that the stored literal vertex equalities occur in
this original pattern. In particular it does not assert independence of marks. -/
def WithinCopyCollisionMarks.Realized {k : ℕ} {τ : Fin k → BipartiteShape}
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (p : TraceOverlapPattern τ) : Prop :=
  (∀ z ∈ M.square, p.square.r z.1 z.2) ∧
    (∀ z ∈ M.circle, p.circle.r z.1 z.2)

def squareEndpoint {k : ℕ} {τ : Fin k → BipartiteShape}
    (a : FourierSlotOccurrence τ) : SquareOccurrence τ := ⟨a.1.1,a.1.2.1⟩

def circleEndpoint {k : ℕ} {τ : Fin k → BipartiteShape}
    (a : FourierSlotOccurrence τ) : CircleOccurrence τ := ⟨a.1.1,a.1.2.2⟩

/-- The square generators contain no unrecorded relation from the old pattern. -/
inductive SquareStep {k : ℕ} {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) {C : Type*} {copy : Fin k → C}
    (M : WithinCopyCollisionMarks τ copy) : SquareOccurrence τ → SquareOccurrence τ → Prop
  | mate (a : FourierSlotOccurrence τ) : SquareStep W M
      (squareEndpoint (W.mate a)) (squareEndpoint a)
  | mark {a b : SquareOccurrence τ} (h : (a,b) ∈ M.square) : SquareStep W M a b

/-- Circle generators also retain the mandatory trace boundary glue. -/
inductive CircleStep {k : ℕ} {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) {C : Type*} {copy : Fin k → C}
    (M : WithinCopyCollisionMarks τ copy) : CircleOccurrence τ → CircleOccurrence τ → Prop
  | trace (i : Fin k) : CircleStep W M
      ⟨i,(τ i).right⟩ ⟨nextIndex i,(τ (nextIndex i)).left⟩
  | mate (a : FourierSlotOccurrence τ) : CircleStep W M
      (circleEndpoint (W.mate a)) (circleEndpoint a)
  | mark {a b : CircleOccurrence τ} (h : (a,b) ∈ M.circle) : CircleStep W M a b

def squareSetoid {k : ℕ} {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) {C : Type*} {copy : Fin k → C}
    (M : WithinCopyCollisionMarks τ copy) : Setoid (SquareOccurrence τ) :=
  Relation.EqvGen.setoid (SquareStep W M)

def circleSetoid {k : ℕ} {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) {C : Type*} {copy : Fin k → C}
    (M : WithinCopyCollisionMarks τ copy) : Setoid (CircleOccurrence τ) :=
  Relation.EqvGen.setoid (CircleStep W M)

theorem squareStep_realized {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (hM : M.Realized p) {a b : SquareOccurrence τ} (h : SquareStep W M a b) :
    p.square.r a b := by
  cases h with
  | mate a => exact Quotient.exact (W.mate_square_class a)
  | mark hm => exact hM.1 _ hm

theorem circleStep_realized {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (hM : M.Realized p) {a b : CircleOccurrence τ} (h : CircleStep W M a b) :
    p.circle.r a b := by
  cases h with
  | trace i => exact p.trace_boundary i
  | mate a => exact Quotient.exact (W.mate_circle_class a)
  | mark hm => exact hM.2 _ hm

theorem squareSetoid_le {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (hM : M.Realized p) : squareSetoid W M ≤ p.square :=
  Setoid.eqvGen_le (fun _ _ h => squareStep_realized W M hM h)

theorem circleSetoid_le {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (hM : M.Realized p) : circleSetoid W M ≤ p.circle :=
  Setoid.eqvGen_le (fun _ _ h => circleStep_realized W M hM h)

/-- The genuine original-shape overlap pattern generated by exactly the data
listed above. Within-factor injectivity is inherited from the original p. -/
def pattern {k : ℕ} {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) {C : Type*} {copy : Fin k → C}
    (M : WithinCopyCollisionMarks τ copy) (hM : M.Realized p) : TraceOverlapPattern τ where
  square := squareSetoid W M
  circle := circleSetoid W M
  square_injective i a b h := p.square_injective i a b ((squareSetoid_le W M hM) h)
  circle_injective i a b h := p.circle_injective i a b ((circleSetoid_le W M hM) h)
  trace_boundary i := Relation.EqvGen.rel _ _ (CircleStep.trace i)

theorem pattern_le_original {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (hM : M.Realized p) :
    (pattern W M hM).square ≤ p.square ∧ (pattern W M hM).circle ≤ p.circle :=
  ⟨squareSetoid_le W M hM,circleSetoid_le W M hM⟩

theorem marks_realized_pattern {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (hM : M.Realized p) : M.Realized (pattern W M hM) := by
  constructor
  · rintro ⟨a,b⟩ hm
    exact Relation.EqvGen.rel _ _ (SquareStep.mark hm)
  · rintro ⟨a,b⟩ hm
    exact Relation.EqvGen.rel _ _ (CircleStep.mark hm)

/-- Leastness of the actual construction: every overlap pattern containing
these mate endpoints and marks contains every generated equivalence. -/
theorem pattern_le_of_generators {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (hM : M.Realized p) (q : TraceOverlapPattern τ)
    (hqs : ∀ a, q.square.r (squareEndpoint (W.mate a)) (squareEndpoint a))
    (hqc : ∀ a, q.circle.r (circleEndpoint (W.mate a)) (circleEndpoint a))
    (hqM : M.Realized q) :
    (pattern W M hM).square ≤ q.square ∧ (pattern W M hM).circle ≤ q.circle := by
  constructor
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | mate a => exact hqs a
    | mark hm => exact hqM.1 _ hm
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | trace i => exact q.trace_boundary i
    | mate a => exact hqc a
    | mark hm => exact hqM.2 _ hm

/-- The unchanged full-slot pairing preserves the newly generated coordinate
classes. This uses the actual mate-endpoint generators, not a supplied decoder. -/
theorem globalPairing_preserves_pattern {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (hM : M.Realized p) :
    Wick.PreservesPartition (fun a : FourierSlotOccurrence τ =>
      overlapCoordinateOf (pattern W M hM) a.1) (overlapWickGlobalPairingEquiv p W).val := by
  intro a
  rw [overlapWickGlobalPairingEquiv_mate]
  apply Prod.ext
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (SquareStep.mate a))
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (CircleStep.mate a))

/-- Transport through the checked original-slot/coordinate-family equivalence
produces an actual legal Wick witness on p0. -/
noncomputable def witness {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (hM : M.Realized p) : OverlapWickWitness (pattern W M hM) :=
  (overlapWickGlobalPairingEquiv (pattern W M hM)).symm
    ⟨(overlapWickGlobalPairingEquiv p W).val,globalPairing_preserves_pattern W M hM⟩

/-- Every original Fourier-slot mate is literally unchanged by the quotient. -/
theorem witness_mate {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (hM : M.Realized p) (a : FourierSlotOccurrence τ) :
    (witness W M hM).mate a = W.mate a := by
  have hh := congrArg (fun z :
      {P : Wick.Pairing (fun a : FourierSlotOccurrence τ => a.1) //
        Wick.PreservesPartition (fun a => overlapCoordinateOf (pattern W M hM) a.1) P} =>
      z.val.val a)
    ((overlapWickGlobalPairingEquiv (pattern W M hM)).apply_symm_apply
      ⟨(overlapWickGlobalPairingEquiv p W).val,globalPairing_preserves_pattern W M hM⟩)
  change ((overlapWickGlobalPairingEquiv (pattern W M hM) (witness W M hM)).val).val a =
    ((overlapWickGlobalPairingEquiv p W).val).val a at hh
  rw [overlapWickGlobalPairingEquiv_mate,overlapWickGlobalPairingEquiv_mate] at hh
  exact hh

/-- The same-mate transport also preserves every literal copy-isolation test. -/
theorem witness_copyIsolated_iff {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (hM : M.Realized p) {B : Type*} (groups : Fin k → B) (b : B) :
    WickCopyIsolated groups (witness W M hM) b ↔ WickCopyIsolated groups W b := by
  unfold WickCopyIsolated
  simp_rw [witness_mate]

/-- Projection of quotient classes under a refinement is an actual surjection. -/
def quotientProjection {α : Type*} {r s : Setoid α} (h : r ≤ s) :
    Quotient r → Quotient s := Quotient.map id (fun _ _ hab => h hab)

theorem quotientProjection_surjective {α : Type*} {r s : Setoid α} (h : r ≤ s) :
    Function.Surjective (quotientProjection h) := by
  intro q
  induction q using Quotient.inductionOn with
  | h a => exact ⟨Quotient.mk r a,rfl⟩

theorem quotient_card_antitone {α : Type*} [Finite α] {r s : Setoid α} (h : r ≤ s) :
    Nat.card (Quotient s) ≤ Nat.card (Quotient r) :=
  Nat.card_le_card_of_surjective (quotientProjection h) (quotientProjection_surjective h)

/-- Extra class identifications, after the literal marked Wick quotient has
been fixed. Squares retain their actual weight two in the dimension count. -/
noncomputable def weightedClassLoss {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 p : TraceOverlapPattern τ) : ℕ :=
  2*(Nat.card (Quotient p0.square)-Nat.card (Quotient p.square)) +
    (Nat.card (Quotient p0.circle)-Nat.card (Quotient p.circle))

/-- Exact deficit accounting on the SAME original encoded word. No geometric
lower bound for the marked quotient is asserted by this identity. -/
theorem dimensionDeficit_sub_pattern {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)}
    (W : OverlapWickWitness p) {C : Type*} {copy : Fin k → C}
    (M : WithinCopyCollisionMarks (fun i => (Cactus.encode (ts i)).toShape) copy)
    (hM : M.Realized p) :
    dimensionDeficit ts p - dimensionDeficit ts (pattern W M hM) =
      (weightedClassLoss (pattern W M hM) p : ℤ) := by
  have hs := quotient_card_antitone (squareSetoid_le W M hM)
  have hc := quotient_card_antitone (circleSetoid_le W M hM)
  change Nat.card (Quotient p.square) ≤ Nat.card (Quotient (pattern W M hM).square) at hs
  change Nat.card (Quotient p.circle) ≤ Nat.card (Quotient (pattern W M hM).circle) at hc
  unfold dimensionDeficit weightedClassLoss
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hs,Nat.cast_sub hc]
  ring

theorem dimensionDeficit_pattern_le {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)}
    (W : OverlapWickWitness p) {C : Type*} {copy : Fin k → C}
    (M : WithinCopyCollisionMarks (fun i => (Cactus.encode (ts i)).toShape) copy)
    (hM : M.Realized p) :
    dimensionDeficit ts (pattern W M hM) ≤ dimensionDeficit ts p := by
  have hh := dimensionDeficit_sub_pattern ts W M hM
  have hn : (0 : ℤ) ≤ (weightedClassLoss (pattern W M hM) p : ℤ) := Int.natCast_nonneg _
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

end

/-! ## `marked_collision_gap` -/

section

/-!
# The actual collision gap survives passage to the minimal marked quotient

A chosen literal nonfresh collision remains a generator of the minimal
quotient. Injective-tail separation is inherited by refinement, and an
excluded full backtrack remains excluded. The unchanged genuine Wick mate
also preserves every crossing out of a compensated matched pair.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

/-- A stored literal collision inside the designated source/tail interval,
excluding its prescribed single boundary glue. -/
def WithinCopyCollisionMarks.MarksInterval {k : ℕ} {τ : Fin k → BipartiteShape}
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (i n j : Fin k) : Prop :=
  ∃ r : Fin k, i < r ∧ r ≤ j ∧
    ((∃ a : Fin (τ i).squares, ∃ b : Fin (τ r).squares,
      ((⟨i,a⟩,⟨r,b⟩) : SquareOccurrence τ × SquareOccurrence τ) ∈ M.square) ∨
    (∃ a : Fin (τ i).circles, ∃ b : Fin (τ r).circles,
      ((⟨i,a⟩,⟨r,b⟩) : CircleOccurrence τ × CircleOccurrence τ) ∈ M.circle ∧
        (a≠(τ i).right ∨ r≠n ∨ b≠(τ r).left)))

theorem WithinCopyCollisionMarks.intervalNonfresh_of_realized {k : ℕ}
    {τ : Fin k → BipartiteShape} {C : Type*} {copy : Fin k → C}
    (M : WithinCopyCollisionMarks τ copy) {p : TraceOverlapPattern τ}
    (hM : M.Realized p) {i n j : Fin k} (hi : M.MarksInterval i n j) :
    IntervalNonfresh p i n j := by
  obtain ⟨r,hir,hrj,hc⟩ := hi
  refine ⟨r,hir,hrj,?_⟩
  rcases hc with ⟨a,b,hm⟩ | ⟨a,b,hm,hbad⟩
  · exact Or.inl ⟨a,b,hM.1 _ hm⟩
  · exact Or.inr ⟨a,b,hM.2 _ hm,hbad⟩

/-- Complete reversed identifications persist when more vertex classes are
identified. This uses the same original graph isomorphism. -/
theorem quotientReversedIso_mono {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p0 p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape)}
    (hs : p0.square ≤ p.square) (hc : p0.circle ≤ p.circle) {i n : Fin k}
    (he : QuotientReversedIso ts p0 i n) : QuotientReversedIso ts p i n := by
  obtain ⟨e,hes,hec⟩ := he
  exact ⟨e,fun a => Quotient.sound (hs (Quotient.exact (hes a))),
    fun b => Quotient.sound (hc (Quotient.exact (hec b)))⟩

/-- Local S-step existence on the genuine minimal quotient, rather than an
assumed minimum deficit supplied to an extension encoder. -/
theorem minimal_marked_interval_has_S {k d : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hd : 0 < d)
    {p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape)}
    (W : OverlapWickWitness p) {C : Type*} {copy : Fin k → C}
    (M : WithinCopyCollisionMarks (fun t => (Cactus.encode (ts t)).toShape) copy)
    (hM : M.Realized p) (i n j : Fin k) (hn : n.val=i.val+1) (hnj : n ≤ j)
    (hsquare : ∀ u r, i < u → u ≤ j → i < r → r ≤ j → u≠r →
      ∀ a : Fin (Cactus.encode (ts u)).toShape.squares,
      ∀ b : Fin (Cactus.encode (ts r)).toShape.squares, ¬p.square.r ⟨u,a⟩ ⟨r,b⟩)
    (hincoming : ∀ r, i < r → r ≤ j → ∀ b : Fin (Cactus.encode (ts r)).toShape.circles,
      p.circle.r ⟨n,(Cactus.encode (ts n)).toShape.left⟩ ⟨r,b⟩ →
        r=n ∧ b=(Cactus.encode (ts r)).toShape.left)
    (hmark : M.MarksInterval i n j)
    (hsupported : ¬QuotientReversedIso ts p i n ∨
      ∃ a : FourierSlotOccurrence (fun t => (Cactus.encode (ts t)).toShape),
        (a.1.1=i ∨ a.1.1=n) ∧ (W.mate a).1.1≠i ∧ (W.mate a).1.1≠n) :
    ∃ s : Fin k, i ≤ s ∧ s ≤ j ∧ MiddleBlockStep (pattern W M hM) s := by
  have href := pattern_le_original W M hM
  have h0 := overlapMoment_ne_zero_of_witness ts hd (pattern W M hM) (witness W M hM)
  apply nonfresh_supported_copy_has_S ts d (pattern W M hM) h0 (witness W M hM)
    i n j hn hnj
  · intro u r hiu huj hir hrj hur a b he
    exact hsquare u r hiu huj hir hrj hur a b (href.1 he)
  · intro r hir hrj b he
    exact hincoming r hir hrj b (href.2 he)
  · exact M.intervalNonfresh_of_realized (marks_realized_pattern W M hM) hmark
  · rcases hsupported with hno | ⟨a,ha,hmi,hmn⟩
    · exact Or.inl (fun he => hno (quotientReversedIso_mono ts href.1 href.2 he))
    · exact Or.inr ⟨a,ha,by simpa only [witness_mate] using hmi,
        by simpa only [witness_mate] using hmn⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

end

/-! ## `marked_wick_invariance` -/

section

/-!
# The marked Wick quotient depends only on the stored original-slot data

Different old overlap patterns with the same original shapes, literal marks,
and global mate permutation generate literally the same minimal pattern.
Thus the minimal quotient is not a hidden copy of the original partition.
Its weighted class-loss reference can be shared when comparing old patterns.
No reconstruction or counting estimate is asserted here.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

theorem squareStep_iff_of_mate_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    {p q : TraceOverlapPattern τ} (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (h : W.mate=V.mate) (a b : SquareOccurrence τ) :
    SquareStep W M a b ↔ SquareStep V M a b := by
  have hm (x : FourierSlotOccurrence τ) : W.mate x=V.mate x :=
    congrArg (fun e : Equiv.Perm (FourierSlotOccurrence τ) => e x) h
  constructor
  · intro hab
    cases hab with
    | mate x =>
        rw [hm x]
        exact SquareStep.mate x
    | mark hmark => exact SquareStep.mark hmark
  · intro hab
    cases hab with
    | mate x =>
        rw [← hm x]
        exact SquareStep.mate x
    | mark hmark => exact SquareStep.mark hmark

theorem circleStep_iff_of_mate_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    {p q : TraceOverlapPattern τ} (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (h : W.mate=V.mate) (a b : CircleOccurrence τ) :
    CircleStep W M a b ↔ CircleStep V M a b := by
  have hm (x : FourierSlotOccurrence τ) : W.mate x=V.mate x :=
    congrArg (fun e : Equiv.Perm (FourierSlotOccurrence τ) => e x) h
  constructor
  · intro hab
    cases hab with
    | trace i => exact CircleStep.trace i
    | mate x =>
        rw [hm x]
        exact CircleStep.mate x
    | mark hmark => exact CircleStep.mark hmark
  · intro hab
    cases hab with
    | trace i => exact CircleStep.trace i
    | mate x =>
        rw [← hm x]
        exact CircleStep.mate x
    | mark hmark => exact CircleStep.mark hmark

theorem squareSetoid_eq_of_mate_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    {p q : TraceOverlapPattern τ} (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (h : W.mate=V.mate) : squareSetoid W M=squareSetoid V M :=
  le_antisymm
    (Setoid.eqvGen_mono (fun a b hab => (squareStep_iff_of_mate_eq W V M h a b).mp hab))
    (Setoid.eqvGen_mono (fun a b hab => (squareStep_iff_of_mate_eq W V M h a b).mpr hab))

theorem circleSetoid_eq_of_mate_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    {p q : TraceOverlapPattern τ} (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (h : W.mate=V.mate) : circleSetoid W M=circleSetoid V M :=
  le_antisymm
    (Setoid.eqvGen_mono (fun a b hab => (circleStep_iff_of_mate_eq W V M h a b).mp hab))
    (Setoid.eqvGen_mono (fun a b hab => (circleStep_iff_of_mate_eq W V M h a b).mpr hab))

/-- The generated pattern is an actual function of the mate permutation and
literal marks, even when the old patterns and their coordinate witnesses differ. -/
theorem pattern_eq_of_mate_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    {p q : TraceOverlapPattern τ} (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (hMp : M.Realized p) (hMq : M.Realized q) (h : W.mate=V.mate) :
    pattern W M hMp=pattern V M hMq := by
  apply traceOverlapPattern_ext
  · exact squareSetoid_eq_of_mate_eq W V M h
  · exact circleSetoid_eq_of_mate_eq W V M h

/-- The weighted loss is computed relative to the same literal minimal
partition, independently of which old pattern supplied its witness. -/
theorem weightedClassLoss_reference_eq_of_mate_eq {k : ℕ}
    {τ : Fin k → BipartiteShape} {p q : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (hMp : M.Realized p) (hMq : M.Realized q) (h : W.mate=V.mate)
    (r : TraceOverlapPattern τ) :
    weightedClassLoss (pattern W M hMp) r=weightedClassLoss (pattern V M hMq) r := by
  rw [pattern_eq_of_mate_eq W V M hMp hMq h]

/-- On one original encoded word, differences between old deficits are
exactly differences of their extra identification budgets above the common p0. -/
theorem dimensionDeficit_sub_eq_loss_sub_of_mate_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    {C : Type*} {copy : Fin k → C}
    (M : WithinCopyCollisionMarks (fun i => (Cactus.encode (ts i)).toShape) copy)
    (hMp : M.Realized p) (hMq : M.Realized q) (h : W.mate=V.mate) :
    dimensionDeficit ts p-dimensionDeficit ts q =
      (weightedClassLoss (pattern W M hMp) p : ℤ)-
        (weightedClassLoss (pattern W M hMp) q : ℤ) := by
  have hp := dimensionDeficit_sub_pattern ts W M hMp
  have hq := dimensionDeficit_sub_pattern ts V M hMq
  have h0 := pattern_eq_of_mate_eq W V M hMp hMq h
  rw [← h0] at hq
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

end

/-! ## `refined_mirrored_gap` -/

section

/-! # Source-right gaps on an actual refined Wick quotient

Reflect the refined quotient itself. Its genuine witness retains the actual
original mates, its tail separations follow by refinement from the original
labels, and its stored mirrored collision supplies nonfreshness. No claim
about permuting chronological FIRST/LAST words is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.TraceReflection
open HorizontalInterval MinimalMarkedWick

/-- This applies in particular to the generated minimal marked quotient.
Only its proved refinement and same-mate facts are needed; reflection need
not commute with the generated equivalence-relation construction. -/
theorem refined_mirrored_interval_has_S {K d m : ℕ}
    (ts : Fin K → Quantitative.DerivationTree) (hd : 0 < d)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m)
    (W : OverlapWickWitness l.pattern)
    (p0 : TraceOverlapPattern (CorePhysical.Shapes ts)) (W0 : OverlapWickWitness p0)
    (hrefS : p0.square ≤ l.pattern.square) (hrefC : p0.circle ≤ l.pattern.circle)
    (hmates : ∀ a, W0.mate a = W.mate a)
    (start n : ℕ) (hend : start+n+1 < K)
    (L : IntervalLabeling (reverseTrees ts) (labeling ts l) start n hend)
    (hnonfresh0 : IntervalNonfresh (reflected ts p0)
      (sourceBlock start n hend) (firstBlock start n hend) (lastBlock start n hend))
    (hsupported : ¬L.labels.BacktracksHead ∨
      ∃ a : FourierSlotOccurrence (CorePhysical.Shapes ts),
        (a.1.1=(sourceBlock start n hend).rev ∨ a.1.1=(firstBlock start n hend).rev) ∧
          (W.mate a).1.1≠(sourceBlock start n hend).rev ∧
          (W.mate a).1.1≠(firstBlock start n hend).rev) :
    ∃ s : Fin K, (lastBlock start n hend).rev ≤ s ∧
      s ≤ (sourceBlock start n hend).rev ∧ MiddleBlockStep p0 s := by
  have hsref : (reflected ts p0).square ≤ (labeling ts l).pattern.square := by
    intro a b hab
    exact hrefS hab
  have hcref : (reflected ts p0).circle ≤ (labeling ts l).pattern.circle := by
    intro a b hab
    exact hrefC hab
  let W' := witness ts W0
  have h0 : overlapMoment d (reflected ts p0) ≠ 0 := overlapMoment_reflected_ne_zero ts hd W0
  have hsupp0 : ¬QuotientReversedIso (reverseTrees ts) (reflected ts p0)
        (sourceBlock start n hend) (firstBlock start n hend) ∨
      ∃ a : FourierSlotOccurrence (CorePhysical.Shapes (reverseTrees ts)),
        (a.1.1=sourceBlock start n hend ∨ a.1.1=firstBlock start n hend) ∧
          (W'.mate a).1.1≠sourceBlock start n hend ∧
          (W'.mate a).1.1≠firstBlock start n hend := by
    rcases hsupported with hn | ⟨a,ha,hs,hf⟩
    · left
      intro hi
      apply hn
      apply L.backtracksHead_iff.mpr
      exact quotientReversedIso_mono (reverseTrees ts) hsref hcref hi
    · right
      refine ⟨(slotEquiv ts).symm a,?_,?_,?_⟩
      · rw [slotEquiv_symm_block]
        rcases ha with h | h <;> simp only [h,Fin.rev_rev] <;> tauto
      · change ((witness ts W0).mate ((slotEquiv ts).symm a)).1.1 ≠ sourceBlock start n hend
        rw [witness_mate_original_block,hmates a]
        intro he
        apply hs
        simpa only [Fin.rev_rev] using congrArg Fin.rev he
      · change ((witness ts W0).mate ((slotEquiv ts).symm a)).1.1 ≠ firstBlock start n hend
        rw [witness_mate_original_block,hmates a]
        intro he
        apply hf
        simpa only [Fin.rev_rev] using congrArg Fin.rev he
  obtain ⟨s,his,hsj,hS⟩ := nonfresh_supported_copy_has_S (reverseTrees ts) d
    (reflected ts p0) h0 W' (sourceBlock start n hend) (firstBlock start n hend)
    (lastBlock start n hend) rfl (tail_le_last start n hend 0)
    (fun u r hiu huj hir hrj hur a b he =>
      L.tail_square_disjoint u r hiu huj hir hrj hur a b (hsref he))
    (fun r hir hrj b he => L.tail_incoming_unique r hir hrj b (hcref he))
    hnonfresh0 hsupp0
  exact ⟨s.rev,Fin.rev_le_rev.mpr hsj,Fin.rev_le_rev.mpr his,(middleBlock_iff ts p0 s).mp hS⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.TraceReflection

end
