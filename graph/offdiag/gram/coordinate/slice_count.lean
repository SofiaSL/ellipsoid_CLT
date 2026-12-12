import graph.offdiag.gram.tree_orientation

/-! # The actual coordinate-pattern count at a fixed sample partition

A realized pattern with a fixed sample relation is encoded by its actual
sparse non-tree coordinate record and one orientation bit per discovery
edge. This counts full coordinate relations, while the Wick pairing is only
a propositionally supplied witness of realizability. Sample-partition and
Wick-multiplicity enumeration remain separate.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

abbrev GramFixedSampleCoordinatePatterns {k : ℕ} (base : GramWickPattern k) (e : ℕ) :=
  {p : GramWickPattern k // p.sample=base.sample ∧ Nonempty (GramPatternPairing p) ∧
    (gramDimensionDeficit p).toNat≤ e}

noncomputable def gramFixedSamplePairing {k : ℕ} (base : GramWickPattern k) (e : ℕ)
    (p : GramFixedSampleCoordinatePatterns base e) : GramPatternPairing p.val :=
  Classical.choice p.property.2.1

/-- The shared literal non-tree pool has precisely the writer's defect
loss, even though it is indexed by the fixed base sample relation. -/
theorem gramFixedSampleCoordinate_loss_le {k : ℕ}
    (base : GramWickPattern k) (e : ℕ) (hk : 0< k)
    (p : GramFixedSampleCoordinatePatterns base e) :
    Nat.card (GramNonTreeCoordinateOccurrence base)-Nat.card (Quotient p.val.coordinate)≤ e := by
  have hpool : Nat.card (GramNonTreeCoordinateOccurrence base)=
      Nat.card (GramNonTreeCoordinateOccurrence p.val) := by
    rw [gramNonTreeCoordinateOccurrence_card,gramNonTreeCoordinateOccurrence_card,
      gramDiscoveryTreeEdges_eq_of_sample_eq base p.val p.property.1.symm]
  rw [hpool]
  have hl := gramRestrictedCoordinate_class_loss p.val (gramFixedSamplePairing base e p) hk
  rw [gramRestrictedCoordinateQuotient_card p.val (gramFixedSamplePairing base e p)] at hl
  rw [hl]
  exact p.property.2.2

abbrev GramCoordinateSliceAlphabet {k : ℕ} (base : GramWickPattern k) (e : ℕ) :=
  SparseAnchorRecord (GramNonTreeCoordinateOccurrence base) e ×
    (gramDiscoveryTreeEdges base → Bool)

noncomputable def gramCoordinateSliceCode {k : ℕ}
    (base : GramWickPattern k) (e : ℕ) (hk : 0< k)
    (p : GramFixedSampleCoordinatePatterns base e) : GramCoordinateSliceAlphabet base e :=
  let W := gramFixedSamplePairing base e p
  let hs := p.property.1.symm
  let R := gramCoordinateRecordOn base p.val W hs e (gramFixedSampleCoordinate_loss_le base e hk p)
  (R,gramCoordinateTreeOrientationOn base p.val W hs R)

theorem gramCoordinateSliceCode_injective {k : ℕ}
    (base : GramWickPattern k) (e : ℕ) (hk : 0< k) :
    Function.Injective (gramCoordinateSliceCode base e hk) := by
  intro p q h
  apply Subtype.ext
  apply GramWickPattern.ext
  · exact p.property.1.trans q.property.1.symm
  · exact gramCoordinate_eq_of_record_orientationOn base p.val q.val
      (gramFixedSamplePairing base e p) (gramFixedSamplePairing base e q)
      p.property.1.symm q.property.1.symm e
      (gramFixedSampleCoordinate_loss_le base e hk p)
      (gramFixedSampleCoordinate_loss_le base e hk q)
      (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- There is no factor C^k hidden in this coordinate-pattern count. The
only baseline term is exactly one Boolean per actual discovery edge. -/
theorem gramFixedSampleCoordinatePatterns_natCard_le {k : ℕ}
    (base : GramWickPattern k) (e : ℕ) (hk : 0< k) :
    Nat.card (GramFixedSampleCoordinatePatterns base e)≤
      (max 2 (2*k))^(3*e)*2^((gramDiscoveryTreeEdges base).card) := by
  have hpool : Nat.card (GramNonTreeCoordinateOccurrence base)≤2*k := by
    rw [gramNonTreeCoordinateOccurrence_card]
    omega
  calc
    _≤ Nat.card (GramCoordinateSliceAlphabet base e) :=
      Nat.card_le_card_of_injective (gramCoordinateSliceCode base e hk)
        (gramCoordinateSliceCode_injective base e hk)
    _=Nat.card (SparseAnchorRecord (GramNonTreeCoordinateOccurrence base) e)*
        2^((gramDiscoveryTreeEdges base).card) := by
      simp only [GramCoordinateSliceAlphabet,Nat.card_eq_fintype_card,
        Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
    _≤_ := Nat.mul_le_mul_right _
      (ExcessAnchors.sparseAnchorRecord_natCard_le_pool
        (GramNonTreeCoordinateOccurrence base) e (2*k) hpool)

/-- At zero actual defect the coordinate-pattern bound is the sharp
orientation scale 2^(sample classes minus one). -/
theorem gramFixedSampleCoordinatePatterns_zero_natCard_le {k : ℕ}
    (base : GramWickPattern k) (hk : 0< k) :
    Nat.card (GramFixedSampleCoordinatePatterns base 0)≤
      2^(Nat.card (Quotient base.sample)-1) := by
  have ht := gramDiscoveryTree_card base hk
  have he : (gramDiscoveryTreeEdges base).card=Nat.card (Quotient base.sample)-1 := by omega
  simpa only [mul_zero,pow_zero,one_mul,he] using
    gramFixedSampleCoordinatePatterns_natCard_le base 0 hk

end EllipsoidFitting.Graph.CompressedLiftGram
