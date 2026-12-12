import graph.minimal
import graph.finite.surjection_anchors

/-!
# Counting only identifications above the minimal marked Wick quotient

The source alphabet is the disjoint sum of the minimal pattern's square and
circle classes. An actual extension projects those classes onto the original
pattern's classes. Its sparse anchor record has exactly one pointer per extra
unweighted identification. The support is therefore bounded by the weighted
class loss, with square identifications retaining weight two.

Both old setoids are recovered from this one record. This counts only the
extra identifications; no global Wick permutation or collision mark is encoded
or counted by this theorem.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

noncomputable local instance markedQuotientExtensionQuotientFintype
    {α : Type*} [Finite α] (r : Setoid α) : Fintype (Quotient r) := Fintype.ofFinite _

abbrev PooledClass {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :=
  Quotient p.square ⊕ Quotient p.circle

noncomputable def extraClassLoss {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 p : TraceOverlapPattern τ) : ℕ :=
  (Nat.card (Quotient p0.square)-Nat.card (Quotient p.square))+
    (Nat.card (Quotient p0.circle)-Nat.card (Quotient p.circle))

def pooledProjection {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 p : TraceOverlapPattern τ) (hs : p0.square ≤ p.square) (hc : p0.circle ≤ p.circle) :
    PooledClass p0 → PooledClass p :=
  Sum.map (quotientProjection hs) (quotientProjection hc)

theorem pooledProjection_surjective {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 p : TraceOverlapPattern τ) (hs : p0.square ≤ p.square) (hc : p0.circle ≤ p.circle) :
    Function.Surjective (pooledProjection p0 p hs hc) := by
  intro q
  cases q with
  | inl q =>
      obtain ⟨a,rfl⟩ := quotientProjection_surjective hs q
      exact ⟨Sum.inl a,rfl⟩
  | inr q =>
      obtain ⟨a,rfl⟩ := quotientProjection_surjective hc q
      exact ⟨Sum.inr a,rfl⟩

theorem pooled_class_loss_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 p : TraceOverlapPattern τ) (hs : p0.square ≤ p.square) (hc : p0.circle ≤ p.circle) :
    Nat.card (PooledClass p0)-Nat.card (PooledClass p)=extraClassLoss p0 p := by
  have hS := quotient_card_antitone hs
  have hC := quotient_card_antitone hc
  unfold extraClassLoss
  simp only [PooledClass,Nat.card_sum]
  omega

theorem extraClassLoss_le_weightedClassLoss {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 p : TraceOverlapPattern τ) : extraClassLoss p0 p ≤ weightedClassLoss p0 p := by
  unfold extraClassLoss weightedClassLoss
  omega

abbrev BoundedPatternExtensions {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 : TraceOverlapPattern τ) (e : ℕ) :=
  {p : TraceOverlapPattern τ //
    p0.square ≤ p.square ∧ p0.circle ≤ p.circle ∧ weightedClassLoss p0 p ≤ e}

theorem extension_projection_loss_le {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 : TraceOverlapPattern τ) (e : ℕ) (P : BoundedPatternExtensions p0 e) :
    Nat.card (PooledClass p0)-Nat.card (PooledClass P.val) ≤ e :=
  (pooled_class_loss_eq p0 P.val P.property.1 P.property.2.1).le.trans
    ((extraClassLoss_le_weightedClassLoss p0 P.val).trans P.property.2.2)

/-- The support is stored once, together with its actual pooled class anchors. -/
noncomputable def extensionRecord {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 : TraceOverlapPattern τ) (e : ℕ) (P : BoundedPatternExtensions p0 e) :
    SparseAnchorRecord (PooledClass p0) e :=
  ExcessAnchors.record (pooledProjection p0 P.val P.property.1 P.property.2.1)
    (pooledProjection_surjective p0 P.val P.property.1 P.property.2.1)
    e (extension_projection_loss_le p0 e P)

/-- The pointer support has exactly the extra unweighted class loss. -/
theorem extensionRecord_support_card {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 : TraceOverlapPattern τ) (e : ℕ) (P : BoundedPatternExtensions p0 e) :
    (extensionRecord p0 e P).1.val.card=extraClassLoss p0 P.val := by
  change (ExcessAnchors.support
    (pooledProjection p0 P.val P.property.1 P.property.2.1)
    (pooledProjection_surjective p0 P.val P.property.1 P.property.2.1)).card = _
  rw [ExcessAnchors.support_card]
  exact pooled_class_loss_eq p0 P.val P.property.1 P.property.2.1

/-- All original square relations are read from the sparse pooled record. -/
theorem square_rel_iff_extensionRecord {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 : TraceOverlapPattern τ) (e : ℕ) (P : BoundedPatternExtensions p0 e)
    (a b : SquareOccurrence τ) :
    P.val.square.r a b ↔
      ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inl (Quotient.mk p0.square a))=
        ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inl (Quotient.mk p0.square b)) := by
  have hh := ExcessAnchors.lookup_record_eq_iff
    (pooledProjection p0 P.val P.property.1 P.property.2.1)
    (pooledProjection_surjective p0 P.val P.property.1 P.property.2.1)
    e (extension_projection_loss_le p0 e P)
    (Sum.inl (Quotient.mk p0.square a)) (Sum.inl (Quotient.mk p0.square b))
  change (ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inl (Quotient.mk p0.square a))=
      ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inl (Quotient.mk p0.square b))) ↔
    (Sum.inl (Quotient.mk P.val.square a) : PooledClass P.val)=
      Sum.inl (Quotient.mk P.val.square b) at hh
  simpa only [Sum.inl.injEq,Quotient.eq] using hh.symm

/-- All original circle relations are read from the same sparse record. -/
theorem circle_rel_iff_extensionRecord {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 : TraceOverlapPattern τ) (e : ℕ) (P : BoundedPatternExtensions p0 e)
    (a b : CircleOccurrence τ) :
    P.val.circle.r a b ↔
      ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inr (Quotient.mk p0.circle a))=
        ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inr (Quotient.mk p0.circle b)) := by
  have hh := ExcessAnchors.lookup_record_eq_iff
    (pooledProjection p0 P.val P.property.1 P.property.2.1)
    (pooledProjection_surjective p0 P.val P.property.1 P.property.2.1)
    e (extension_projection_loss_le p0 e P)
    (Sum.inr (Quotient.mk p0.circle a)) (Sum.inr (Quotient.mk p0.circle b))
  change (ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inr (Quotient.mk p0.circle a))=
      ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inr (Quotient.mk p0.circle b))) ↔
    (Sum.inr (Quotient.mk P.val.circle a) : PooledClass P.val)=
      Sum.inr (Quotient.mk P.val.circle b) at hh
  simpa only [Sum.inr.injEq,Quotient.eq] using hh.symm

theorem extensionRecord_injective {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 : TraceOverlapPattern τ) (e : ℕ) : Function.Injective (extensionRecord p0 e) := by
  intro P Q hrecord
  apply Subtype.ext
  apply traceOverlapPattern_ext
  · apply Setoid.ext
    intro a b
    rw [square_rel_iff_extensionRecord p0 e P,square_rel_iff_extensionRecord p0 e Q,hrecord]
  · apply Setoid.ext
    intro a b
    rw [circle_rel_iff_extensionRecord p0 e P,circle_rel_iff_extensionRecord p0 e Q,hrecord]

/-- The exact count concerns only extensions of the fixed genuine p0. -/
theorem boundedPatternExtensions_natCard_le {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 : TraceOverlapPattern τ) (e : ℕ) :
    Nat.card (BoundedPatternExtensions p0 e) ≤
      (e+1)*(max 1 (Nat.card (PooledClass p0)))^(2*e) := by
  calc
    _ ≤ Nat.card (SparseAnchorRecord (PooledClass p0) e) :=
      Nat.card_le_card_of_injective (extensionRecord p0 e) (extensionRecord_injective p0 e)
    _ ≤ _ := sparseAnchorRecord_natCard_le (PooledClass p0) e

noncomputable def occurrencePool {k : ℕ} (τ : Fin k → BipartiteShape) : ℕ :=
  Nat.card (SquareOccurrence τ)+Nat.card (CircleOccurrence τ)

theorem pooledClass_card_le_occurrencePool {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 : TraceOverlapPattern τ) : Nat.card (PooledClass p0) ≤ occurrencePool τ := by
  have hS := Nat.card_le_card_of_surjective
    (Quotient.mk p0.square) (Quotient.mk_surjective (s := p0.square))
  have hC := Nat.card_le_card_of_surjective
    (Quotient.mk p0.circle) (Quotient.mk_surjective (s := p0.circle))
  simp only [PooledClass,Nat.card_sum,occurrencePool]
  omega

/-- In the original occurrence pool, polynomial degree three per weighted
excess unit suffices, independently of the amount of baseline marked data. -/
theorem boundedPatternExtensions_natCard_le_pool {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 : TraceOverlapPattern τ) (e : ℕ) :
    Nat.card (BoundedPatternExtensions p0 e) ≤ (max 2 (occurrencePool τ))^(3*e) := by
  calc
    _ ≤ Nat.card (SparseAnchorRecord (PooledClass p0) e) :=
      Nat.card_le_card_of_injective (extensionRecord p0 e) (extensionRecord_injective p0 e)
    _ ≤ _ := ExcessAnchors.sparseAnchorRecord_natCard_le_pool (PooledClass p0) e
      (occurrencePool τ) (pooledClass_card_le_occurrencePool p0)

/-- Every original witness supplies an actual extension of its genuine minimal
marked quotient with precisely its extra weighted-identification budget. -/
def originalExtension {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p)
    {C : Type*} {copy : Fin k → C} (M : WithinCopyCollisionMarks τ copy)
    (hM : M.Realized p) :
    BoundedPatternExtensions (pattern W M hM) (weightedClassLoss (pattern W M hM) p) :=
  ⟨p,(pattern_le_original W M hM).1,(pattern_le_original W M hM).2,le_rfl⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick
