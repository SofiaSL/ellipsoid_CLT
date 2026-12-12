import graph.offdiag.gram.zero.deficit
import graph.finite.partition.sparse_encoding

/-! # Positive Gram deficit is exactly the sparse non-tree coordinate loss

Every actual coordinate class is reached by the literal projection from
non-discovery coordinate ports. Its kernel has class loss exactly the
actual Gram deficit. The sparse finite-partition record therefore recovers
all non-tree coordinate relations with one pointer per deficit unit.

The fixed-pool alphabet bound concerns these restricted relations only;
it does not count sample partitions or original Wick pairings.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance restrictedCoordinateQuotientFintype
    {α : Type*} [Finite α] (r : Setoid α) : Fintype (Quotient r) := Fintype.ofFinite _

def gramNonTreeCoordinateProjection {k : ℕ} (p : GramWickPattern k) :
    GramNonTreeCoordinateOccurrence p → Quotient p.coordinate :=
  fun a => Quotient.mk p.coordinate a.val

/-- Surjectivity is proved by the actual mate-based non-tree anchor, rather
than being a hypothesis on a proposed coordinate encoding. -/
theorem gramNonTreeCoordinateProjection_surjective {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) :
    Function.Surjective (gramNonTreeCoordinateProjection p) := by
  intro C
  exact ⟨gramNonTreeCoordinateAnchor p W C,gramNonTreeCoordinateAnchor_class p W C⟩

def gramRestrictedCoordinateSetoid {k : ℕ} (p : GramWickPattern k) :
    Setoid (GramNonTreeCoordinateOccurrence p) :=
  Setoid.ker (gramNonTreeCoordinateProjection p)

noncomputable def gramRestrictedCoordinateQuotientEquiv {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) :
    Quotient (gramRestrictedCoordinateSetoid p) ≃ Quotient p.coordinate :=
  Setoid.quotientKerEquivOfSurjective (gramNonTreeCoordinateProjection p)
    (gramNonTreeCoordinateProjection_surjective p W)

theorem gramRestrictedCoordinateQuotient_card {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) :
    Nat.card (Quotient (gramRestrictedCoordinateSetoid p))=Nat.card (Quotient p.coordinate) :=
  Nat.card_congr (gramRestrictedCoordinateQuotientEquiv p W)

/-- The non-tree pool's rank loss equals the signed dimension deficit,
including all actual numerical coordinate identifications. -/
theorem gram_nonTree_coordinate_loss_int {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k) :
    (Nat.card (GramNonTreeCoordinateOccurrence p) : ℤ)-
      (Nat.card (Quotient p.coordinate) : ℤ)=gramDimensionDeficit p := by
  have ht := gramDiscoveryTree_card p hk
  have hb := Finset.card_le_univ (gramDiscoveryTreeEdges p)
  simp only [Fintype.card_fin] at hb
  rw [gramNonTreeCoordinateOccurrence_card]
  unfold gramDimensionDeficit
  omega

/-- Exactly delta non-tree sources are nonrepresentatives of their actual
coordinate class. There is no baseline record support. -/
theorem gramRestrictedCoordinate_class_loss {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) :
    Nat.card (GramNonTreeCoordinateOccurrence p)-
      Nat.card (Quotient (gramRestrictedCoordinateSetoid p))=
        (gramDimensionDeficit p).toNat := by
  rw [gramRestrictedCoordinateQuotient_card p W]
  have hi := gram_nonTree_coordinate_loss_int p hk
  have hn := gram_dimension_deficit_nonneg p W hk
  omega

noncomputable def gramRestrictedCoordinatePartition {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) :
    ExcessPartitions.BoundedClassLoss (GramNonTreeCoordinateOccurrence p)
      (gramDimensionDeficit p).toNat :=
  ⟨gramRestrictedCoordinateSetoid p,(gramRestrictedCoordinate_class_loss p W hk).le⟩

noncomputable def gramRestrictedCoordinateRecord {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) :
    SparseAnchorRecord (GramNonTreeCoordinateOccurrence p) (gramDimensionDeficit p).toNat :=
  ExcessPartitions.record _ (gramRestrictedCoordinatePartition p W hk)

theorem gramRestrictedCoordinateRecord_support_card {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) :
    (gramRestrictedCoordinateRecord p W hk).1.val.card=(gramDimensionDeficit p).toNat := by
  rw [gramRestrictedCoordinateRecord,ExcessPartitions.record_support_card]
  exact gramRestrictedCoordinate_class_loss p W hk

/-- All literal non-tree coordinate relations are recovered from the sparse
record. The original pairing is used only to prove the actual class budget. -/
theorem gram_nonTree_coordinate_rel_iff_record {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (a b : GramNonTreeCoordinateOccurrence p) :
    p.coordinate.r a.val b.val ↔
      ExcessAnchors.lookup (gramRestrictedCoordinateRecord p W hk) a=
        ExcessAnchors.lookup (gramRestrictedCoordinateRecord p W hk) b := by
  have hh := ExcessPartitions.rel_iff_record _ (gramRestrictedCoordinatePartition p W hk) a b
  change (Quotient.mk p.coordinate a.val=Quotient.mk p.coordinate b.val) ↔
    ExcessAnchors.lookup (gramRestrictedCoordinateRecord p W hk) a=
      ExcessAnchors.lookup (gramRestrictedCoordinateRecord p W hk) b at hh
  simpa only [Quotient.eq] using hh

/-- For a fixed actual sample partition, hence a fixed discovery pool, the
entire restricted-partition alphabet costs only polynomial data per defect.
The zero-defect bound is one. -/
theorem gramRestrictedCoordinateAlphabet_natCard_le {k : ℕ}
    (p : GramWickPattern k) (e : ℕ) :
    Nat.card (ExcessPartitions.BoundedClassLoss (GramNonTreeCoordinateOccurrence p) e)≤
      (max 2 (2*k))^(3*e) := by
  apply ExcessPartitions.boundedClassLoss_natCard_le_pool
  rw [gramNonTreeCoordinateOccurrence_card]
  omega

end EllipsoidFitting.Graph.CompressedLiftGram
