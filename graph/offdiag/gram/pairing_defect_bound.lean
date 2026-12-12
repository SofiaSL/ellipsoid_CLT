import graph.offdiag.gram.wick.branching_capacity
import graph.offdiag.gram.quotient_extensions
import graph.offdiag.gram.singleton_sample_mates
import graph.offdiag.gram.coordinate.slice_count

/-!
# Pairing defect bound

This module collects the following parts, each in its own section:

- `exceptional_ports`: Literal exceptional Gram Wick ports cost only the actual deficit
- `pairing_defect_bound`: Actual Gram coordinate and Wick entropy is polynomial per defect
-/

/-! ## `exceptional_ports` -/

section

/-! # Literal exceptional Gram Wick ports cost only the actual deficit

Bad sample-coordinate fibers have degree at least four. Their actual
original Gaussian slots cost at most four times their branching capacity.
Coordinate classes with two or more non-tree coordinate ports cost at
most twice their restricted-partition excess. All exceptional sets below
are canonical finite sets of the original occurrences, with no surgery,
noncrossing-deletion or configuration-count premise.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramMatchingFibers

noncomputable local instance exceptionalQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramFiberDegree {k : ℕ} (p : GramWickPattern k) (z : FiberIndex p) : ℕ :=
  gramSampleDegree p (coordinateEdgeSupport p z.2) z.1

noncomputable def gramFiberExcess {k : ℕ} (p : GramWickPattern k) (z : FiberIndex p) : ℕ :=
  gramFiberDegree p z/2-1

noncomputable def gramBadFibers {k : ℕ} (p : GramWickPattern k) : Finset (FiberIndex p) :=
  Finset.univ.filter (fun z => 4≤ gramFiberDegree p z)

noncomputable def gramBadSlots {k : ℕ} (p : GramWickPattern k) : Finset (GramWickSlot k) :=
  Finset.univ.filter (fun x => gramPatternCoordinate p x.1∈gramBadFibers p)

theorem mem_gramBadFibers {k : ℕ} (p : GramWickPattern k) (z : FiberIndex p) :
    z∈gramBadFibers p ↔ 4≤ gramFiberDegree p z := by
  simp only [gramBadFibers,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mem_gramBadSlots {k : ℕ} (p : GramWickPattern k) (x : GramWickSlot k) :
    x∈gramBadSlots p ↔ gramPatternCoordinate p x.1∈gramBadFibers p := by
  simp only [gramBadSlots,Finset.mem_filter,Finset.mem_univ,true_and]

theorem gramFiberDegree_eq_slot_card {k : ℕ} (p : GramWickPattern k) (z : FiberIndex p) :
    gramFiberDegree p z=Nat.card (SlotFiber p z) :=
  (gramCoordinateSampleSlotFiber_card p z.1 z.2).symm

theorem gramFiberExcess_sum_le_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (∑ z : FiberIndex p,gramFiberExcess p z)≤(gramDimensionDeficit p).toNat := by
  have hsum : (∑ z : FiberIndex p,gramFiberExcess p z)=gramWickBranchingCapacity p := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  rw [hsum]
  exact gramWickBranchingCapacity_le_deficit p W hk

theorem gramBadFibers_excess_sum_le_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (∑ z∈gramBadFibers p,gramFiberExcess p z)≤(gramDimensionDeficit p).toNat := by
  calc
    _≤∑ z : FiberIndex p,gramFiberExcess p z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
    _≤_ := gramFiberExcess_sum_le_deficit p W hk

/-- There is at most one bad-fiber marker per actual deficit unit. -/
theorem gramBadFibers_card_le_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramBadFibers p).card≤(gramDimensionDeficit p).toNat := by
  calc
    _=∑ _z∈gramBadFibers p,1 := by simp
    _≤∑ z∈gramBadFibers p,gramFiberExcess p z := by
      apply Finset.sum_le_sum
      intro z hz
      have hh := (mem_gramBadFibers p z).mp hz
      unfold gramFiberExcess
      omega
    _≤_ := gramBadFibers_excess_sum_le_deficit p W hk

/-- The preimage is counted over the genuine original Gaussian slots. -/
theorem gramBadSlots_card_eq {k : ℕ} (p : GramWickPattern k) :
    (gramBadSlots p).card=∑ z∈gramBadFibers p,Nat.card (SlotFiber p z) := by
  classical
  have hcard (z : FiberIndex p) :
      Nat.card (SlotFiber p z)=(Finset.univ.filter
        (fun x : GramWickSlot k => gramPatternCoordinate p x.1=z)).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp_rw [hcard]
  exact (Finset.sum_card_fiberwise_eq_card_filter Finset.univ
    (gramBadFibers p) (fun x : GramWickSlot k => gramPatternCoordinate p x.1)).symm

/-- Every bad even fiber has at most four slots per excess pair. -/
theorem gramBadFiber_degree_le_four_excess {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (z : FiberIndex p) (hz : z∈gramBadFibers p) :
    gramFiberDegree p z≤4*gramFiberExcess p z := by
  have hh := (mem_gramBadFibers p z).mp hz
  obtain ⟨n,hn⟩ := gramCoordinateSupport_degree_even p W z.2 z.1
  change gramFiberDegree p z=n+n at hn
  unfold gramFiberExcess
  omega

/-- At most 4 delta of the original Gaussian slots lie in branching
sample-coordinate fibers, regardless of their copy positions. -/
theorem gramBadSlots_card_le_four_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramBadSlots p).card≤4*(gramDimensionDeficit p).toNat := by
  rw [gramBadSlots_card_eq]
  calc
    _≤∑ z∈gramBadFibers p,4*gramFiberExcess p z := by
      apply Finset.sum_le_sum
      intro z hz
      rw [←gramFiberDegree_eq_slot_card]
      exact gramBadFiber_degree_le_four_excess p W z hz
    _=4*(∑ z∈gramBadFibers p,gramFiberExcess p z) := by rw [Finset.mul_sum]
    _≤_ := Nat.mul_le_mul_left 4 (gramBadFibers_excess_sum_le_deficit p W hk)

noncomputable def gramCoordinateNonTreePortCount {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) : ℕ :=
  (coordinateEdgeSupport p C\gramDiscoveryTreeEdges p).card

noncomputable def gramBadCoordinateClasses {k : ℕ} (p : GramWickPattern k) :
    Finset (Quotient p.coordinate) :=
  Finset.univ.filter (fun C => 2≤ gramCoordinateNonTreePortCount p C)

noncomputable def gramCoordinateNonTreePorts {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) : Finset (GramNonTreeCoordinateOccurrence p) :=
  Finset.univ.filter (fun a => Quotient.mk p.coordinate a.val=C)

noncomputable def gramBadNonTreePorts {k : ℕ} (p : GramWickPattern k) :
    Finset (GramNonTreeCoordinateOccurrence p) :=
  Finset.univ.filter (fun a => Quotient.mk p.coordinate a.val∈gramBadCoordinateClasses p)

theorem mem_gramBadCoordinateClasses {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) :
    C∈gramBadCoordinateClasses p ↔ 2≤ gramCoordinateNonTreePortCount p C := by
  simp only [gramBadCoordinateClasses,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mem_gramCoordinateNonTreePorts {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) (a : GramNonTreeCoordinateOccurrence p) :
    a∈gramCoordinateNonTreePorts p C ↔ Quotient.mk p.coordinate a.val=C := by
  simp only [gramCoordinateNonTreePorts,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mem_gramBadNonTreePorts {k : ℕ} (p : GramWickPattern k)
    (a : GramNonTreeCoordinateOccurrence p) :
    a∈gramBadNonTreePorts p ↔ Quotient.mk p.coordinate a.val∈gramBadCoordinateClasses p := by
  simp only [gramBadNonTreePorts,Finset.mem_filter,Finset.mem_univ,true_and]

/-- Within an original edge the coordinate classes are distinct, so each
selected edge contributes exactly one literal non-tree coordinate port. -/
theorem gramCoordinateNonTreePorts_card {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) :
    (gramCoordinateNonTreePorts p C).card=gramCoordinateNonTreePortCount p C := by
  classical
  apply Finset.card_bij (fun a _ => a.val.1)
  · intro a ha
    have hc := (mem_gramCoordinateNonTreePorts p C a).mp ha
    exact Finset.mem_sdiff.mpr ⟨(mem_coordinateEdgeSupport_iff_exists p C _).mpr
      ⟨a.val.2,hc⟩,a.property⟩
  · intro a ha b hb he
    apply Subtype.ext
    apply Prod.ext he
    have ha' := (mem_gramCoordinateNonTreePorts p C a).mp ha
    have hb' := (mem_gramCoordinateNonTreePorts p C b).mp hb
    change Quotient.mk p.coordinate (b.val.1,b.val.2)=C at hb'
    rw [←he] at hb'
    exact gramCoordinateClass_port_injective p a.val.1 (ha'.trans hb'.symm)
  · intro e he
    obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp he
    obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists p C e).mp hs
    exact ⟨⟨(e,u),ht⟩,(mem_gramCoordinateNonTreePorts p C _).mpr hu,rfl⟩

/-- The full non-tree coordinate merging excess is exactly the signed Gram
deficit, after its proved nonnegativity converts it to a natural number. -/
theorem gramCoordinateNonTreeExcess_sum_eq_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (∑ C : Quotient p.coordinate,(gramCoordinateNonTreePortCount p C-1))=
      (gramDimensionDeficit p).toNat := by
  have hloss := gramRestrictedCoordinate_class_loss p W hk
  rw [gramRestrictedCoordinateQuotient_card p W,gramNonTreeCoordinateOccurrence_card] at hloss
  calc
    _=(∑ C : Quotient p.coordinate,gramCoordinateNonTreePortCount p C)-
        Nat.card (Quotient p.coordinate) := by
      rw [Finset.sum_tsub_distrib]
      · simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
          Nat.card_eq_fintype_card]
      · intro C _
        have hh := gramCoordinateSupport_nonTree_card_pos p W C
        change 0 < gramCoordinateNonTreePortCount p C at hh
        omega
    _=(gramDimensionDeficit p).toNat := by
      rw [show (∑ C : Quotient p.coordinate,gramCoordinateNonTreePortCount p C)=
        2*(k-(gramDiscoveryTreeEdges p).card) from gramCoordinateSupport_sum_nonTree_card p]
      exact hloss

theorem gramBadCoordinateClasses_excess_sum_le_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (∑ C∈gramBadCoordinateClasses p,(gramCoordinateNonTreePortCount p C-1))≤
      (gramDimensionDeficit p).toNat := by
  calc
    _≤∑ C : Quotient p.coordinate,(gramCoordinateNonTreePortCount p C-1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
    _=_ := gramCoordinateNonTreeExcess_sum_eq_deficit p W hk

theorem gramBadCoordinateClasses_card_le_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramBadCoordinateClasses p).card≤(gramDimensionDeficit p).toNat := by
  calc
    _=∑ _C∈gramBadCoordinateClasses p,1 := by simp
    _≤∑ C∈gramBadCoordinateClasses p,(gramCoordinateNonTreePortCount p C-1) := by
      apply Finset.sum_le_sum
      intro C hC
      have hh := (mem_gramBadCoordinateClasses p C).mp hC
      omega
    _≤_ := gramBadCoordinateClasses_excess_sum_le_deficit p W hk

theorem gramBadNonTreePorts_card_eq {k : ℕ} (p : GramWickPattern k) :
    (gramBadNonTreePorts p).card=
      ∑ C∈gramBadCoordinateClasses p,gramCoordinateNonTreePortCount p C := by
  symm
  simp_rw [←gramCoordinateNonTreePorts_card]
  exact Finset.sum_card_fiberwise_eq_card_filter Finset.univ
    (gramBadCoordinateClasses p) (fun a : GramNonTreeCoordinateOccurrence p => Quotient.mk p.coordinate a.val)

/-- All original non-tree coordinate ports in multiply anchored classes
cost at most two ports per actual deficit unit. -/
theorem gramBadNonTreePorts_card_le_two_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramBadNonTreePorts p).card≤2*(gramDimensionDeficit p).toNat := by
  rw [gramBadNonTreePorts_card_eq]
  calc
    _≤∑ C∈gramBadCoordinateClasses p,2*(gramCoordinateNonTreePortCount p C-1) := by
      apply Finset.sum_le_sum
      intro C hC
      have hh := (mem_gramBadCoordinateClasses p C).mp hC
      omega
    _=2*(∑ C∈gramBadCoordinateClasses p,(gramCoordinateNonTreePortCount p C-1)) := by
      rw [Finset.mul_sum]
    _≤_ := Nat.mul_le_mul_left 2 (gramBadCoordinateClasses_excess_sum_le_deficit p W hk)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `pairing_defect_bound` -/

section

/-! # Actual Gram coordinate and Wick entropy is polynomial per defect

At a fixed sample partition, the only baseline factor is exactly one
orientation bit per chronological discovery edge. All matching branches
and extra coordinate identifications are paid by the genuine deficit.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramMatchingFibers

noncomputable local instance gramDefectBoundQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance gramDefectBoundPairingFintype {k : ℕ}
    (p : GramWickPattern k) : Fintype (GramPatternPairing p) := Fintype.ofFinite _

/-- Ordinary numerical fibers contribute no multiplicity. Every branching
power is charged to twice the actual nonnegative signed deficit. -/
theorem gramPatternPairing_card_le_deficit {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    Nat.card (GramPatternPairing p) ≤ (4*k)^(2*(gramDimensionDeficit p).toNat) := by
  by_cases hW : Nonempty (GramPatternPairing p)
  · let W := Classical.choice hW
    have he : (∑ z : FiberIndex p,(Nat.card (SlotFiber p z)-2)) ≤
        2*(gramDimensionDeficit p).toNat := by
      simpa only [FiberIndex,SlotFiber,Fintype.sum_prod_type] using
        gram_slot_fiber_branching_capacity_le_deficit p W hk
    exact (gramPatternPairing_card_le_fiber_excess p).trans
      (Nat.pow_le_pow_right (by omega : 0 < 4*k) he)
  · have : IsEmpty (GramPatternPairing p) := not_nonempty_iff.mp hW
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

abbrev GramFixedSampleConfigurations {k : ℕ} (base : GramWickPattern k) (e : ℕ) :=
  Σ p : GramFixedSampleCoordinatePatterns base e,GramPatternPairing p.val

/-- This bound counts full coordinate patterns AND their actual raw mate
permutations. The remaining entropy is entirely the sample partition. -/
theorem gramFixedSampleConfigurations_card_le {k : ℕ}
    (base : GramWickPattern k) (e : ℕ) (hk : 0 < k) :
    Nat.card (GramFixedSampleConfigurations base e) ≤
      ((max 2 (2*k))^(3*e)*2^((gramDiscoveryTreeEdges base).card))*(4*k)^(2*e) := by
  classical
  let : Fintype (GramFixedSampleCoordinatePatterns base e) := Fintype.ofFinite _
  have hlocal (p : GramFixedSampleCoordinatePatterns base e) :
      Nat.card (GramPatternPairing p.val) ≤ (4*k)^(2*e) :=
    (gramPatternPairing_card_le_deficit p.val hk).trans
      (Nat.pow_le_pow_right (by omega : 0 < 4*k) (Nat.mul_le_mul_left 2 p.property.2.2))
  calc
    _=∑ p : GramFixedSampleCoordinatePatterns base e,Nat.card (GramPatternPairing p.val) := Nat.card_sigma
    _ ≤ ∑ _p : GramFixedSampleCoordinatePatterns base e,(4*k)^(2*e) :=
      Finset.sum_le_sum (fun p _ => hlocal p)
    _=Nat.card (GramFixedSampleCoordinatePatterns base e)*(4*k)^(2*e) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id]
    _ ≤ _ := Nat.mul_le_mul_right _ (gramFixedSampleCoordinatePatterns_natCard_le base e hk)

/-- The exact leading orientation scale has no extra Wick factor. -/
theorem gramFixedSampleConfigurations_zero_card_le {k : ℕ}
    (base : GramWickPattern k) (hk : 0 < k) :
    Nat.card (GramFixedSampleConfigurations base 0) ≤
      2^(Nat.card (Quotient base.sample)-1) := by
  have ht := gramDiscoveryTree_card base hk
  have he : (gramDiscoveryTreeEdges base).card=Nat.card (Quotient base.sample)-1 := by omega
  simpa only [mul_zero,pow_zero,one_mul,mul_one,he] using
    gramFixedSampleConfigurations_card_le base 0 hk

end EllipsoidFitting.Graph.CompressedLiftGram

end
