import graph.offdiag.gram.active_sample_support
import graph.offdiag.gram.restricted.coordinate_partition

/-! # Actual total Wick branching capacity is paid by the Gram deficit

Each physical non-tree edge supplies two distinct coordinate classes.
Summing the active-sample forest bound over those classes pays every
factor-fiber slot beyond its first forced pair by twice the actual deficit.
There is no baseline factor per physical Gram edge in this capacity.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite

noncomputable local instance branchingQuotientFintype
    {α : Type*} [Finite α] (r : Setoid α) : Fintype (Quotient r) := Fintype.ofFinite _

/-- The two original coordinates of an edge belong to two different full
coordinate classes, so that edge is counted exactly twice. -/
theorem gramCoordinateSupport_edge_multiplicity {k : ℕ}
    (p : GramWickPattern k) (e : Fin k) :
    (∑ C : Quotient p.coordinate,if e∈coordinateEdgeSupport p C then (1 : ℕ) else 0)=2 := by
  have hne : Quotient.mk p.coordinate (e,0)≠Quotient.mk p.coordinate (e,1) :=
    fun h => p.coordinate_distinct e (Quotient.exact h)
  have hsplit (C : Quotient p.coordinate) :
      (if e∈coordinateEdgeSupport p C then (1 : ℕ) else 0)=
      (if Quotient.mk p.coordinate (e,0)=C then 1 else 0)+
        (if Quotient.mk p.coordinate (e,1)=C then 1 else 0) := by
    simp only [mem_coordinateEdgeSupport]
    by_cases h0 : Quotient.mk p.coordinate (e,0)=C
    all_goals by_cases h1 : Quotient.mk p.coordinate (e,1)=C
    all_goals simp_all
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

/-- Exact incidence sum on an arbitrary selected set of literal edges. -/
theorem gramCoordinateSupport_sum_inter_card {k : ℕ}
    (p : GramWickPattern k) (E : Finset (Fin k)) :
    (∑ C : Quotient p.coordinate,(coordinateEdgeSupport p C∩E).card)=2*E.card := by
  have hcard (C : Quotient p.coordinate) :
      (coordinateEdgeSupport p C∩E).card=
        ∑ e∈E,if e∈coordinateEdgeSupport p C then (1 : ℕ) else 0 := by
    have hh : coordinateEdgeSupport p C∩E=E.filter (fun e => e∈coordinateEdgeSupport p C) := by
      apply Finset.ext
      intro e
      simp only [Finset.mem_inter,Finset.mem_filter,and_comm]
    rw [hh,Finset.card_filter]
  simp_rw [hcard]
  rw [Finset.sum_comm]
  simp_rw [gramCoordinateSupport_edge_multiplicity]
  simp only [Finset.sum_const,smul_eq_mul]
  ring

theorem gramCoordinateSupport_sum_nonTree_card {k : ℕ} (p : GramWickPattern k) :
    (∑ C : Quotient p.coordinate,
      (coordinateEdgeSupport p C\gramDiscoveryTreeEdges p).card)=
      2*(k-(gramDiscoveryTreeEdges p).card) := by
  have hh := gramCoordinateSupport_sum_inter_card p (Finset.univ\gramDiscoveryTreeEdges p)
  have hi (C : Quotient p.coordinate) :
      coordinateEdgeSupport p C∩(Finset.univ\gramDiscoveryTreeEdges p)=
        coordinateEdgeSupport p C\gramDiscoveryTreeEdges p := by
    apply Finset.ext
    intro e
    simp only [Finset.mem_inter,Finset.mem_sdiff,Finset.mem_univ,true_and]
  have hE : (Finset.univ\gramDiscoveryTreeEdges p).card=k-(gramDiscoveryTreeEdges p).card := by
    simp only [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,Fintype.card_fin]
  simpa only [hi,hE] using hh

theorem gramCoordinateSupport_nonTree_card_pos {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (C : Quotient p.coordinate) :
    0<(coordinateEdgeSupport p C\gramDiscoveryTreeEdges p).card := by
  let a := gramNonTreeCoordinateAnchor p W C
  apply Finset.card_pos.mpr
  exact ⟨a.val.1,Finset.mem_sdiff.mpr
    ⟨(mem_coordinateEdgeSupport_iff_exists p C _).mpr
      ⟨a.val.2,gramNonTreeCoordinateAnchor_class p W C⟩,a.property⟩⟩

noncomputable def gramWickBranchingCapacity {k : ℕ} (p : GramWickPattern k) : ℕ :=
  ∑ C : Quotient p.coordinate,∑ S : Quotient p.sample,
    (gramSampleDegree p (coordinateEdgeSupport p C) S/2-1)

/-- All actual sample-coordinate fibers together have at most delta
independent excess pairs. -/
theorem gramWickBranchingCapacity_le_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) :
    gramWickBranchingCapacity p≤(gramDimensionDeficit p).toNat := by
  have hloss := gramRestrictedCoordinate_class_loss p W hk
  rw [gramRestrictedCoordinateQuotient_card p W,gramNonTreeCoordinateOccurrence_card] at hloss
  calc
    _≤∑ C : Quotient p.coordinate,
        ((coordinateEdgeSupport p C\gramDiscoveryTreeEdges p).card-1) := by
      apply Finset.sum_le_sum
      intro C _
      exact gramCoordinate_branching_le_nonTree_sub_one p W C
    _=(∑ C : Quotient p.coordinate,(coordinateEdgeSupport p C\gramDiscoveryTreeEdges p).card)-
        Nat.card (Quotient p.coordinate) := by
      rw [Finset.sum_tsub_distrib]
      · simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
          Nat.card_eq_fintype_card]
      · intro C _
        have hh := gramCoordinateSupport_nonTree_card_pos p W C
        omega
    _=(gramDimensionDeficit p).toNat := by
      rw [gramCoordinateSupport_sum_nonTree_card]
      exact hloss

/-- Slots have one literal ordinal each, so the actual global Wick fiber
is equivalent to the factor fiber used in the checked incidence proof. -/
def gramCoordinateSampleSlotFiberEquiv {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (C : Quotient p.coordinate) :
    {x : GramWickSlot k // gramPatternCoordinate p x.1=(S,C)} ≃
      GramCoordinateSampleFactorFiber p S C where
  toFun x := ⟨x.val.1,x.property⟩
  invFun x := ⟨gramFactorSlot x.val,x.property⟩
  left_inv x := by
    rcases x with ⟨⟨f,r⟩,hr⟩
    have hz : r=0 := Subsingleton.elim _ _
    subst r
    rfl
  right_inv x := by apply Subtype.ext;rfl

theorem gramCoordinateSampleSlotFiber_card {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (C : Quotient p.coordinate) :
    Nat.card {x : GramWickSlot k // gramPatternCoordinate p x.1=(S,C)}=
      gramSampleDegree p (coordinateEdgeSupport p C) S := by
  rw [Nat.card_congr (gramCoordinateSampleSlotFiberEquiv p S C)]
  exact gramCoordinateSampleFactor_card p S C

/-- The precise slot-fiber exponent needed by the actual Wick matching
count is at most twice the genuine dimension deficit. Empty fibers cost 0. -/
theorem gram_slot_fiber_branching_capacity_le_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) :
    (∑ S : Quotient p.sample,∑ C : Quotient p.coordinate,
      (Nat.card {x : GramWickSlot k // gramPatternCoordinate p x.1=(S,C)}-2))≤
        2*(gramDimensionDeficit p).toNat := by
  have hlocal (S : Quotient p.sample) (C : Quotient p.coordinate) :
      Nat.card {x : GramWickSlot k // gramPatternCoordinate p x.1=(S,C)}-2=
        2*(gramSampleDegree p (coordinateEdgeSupport p C) S/2-1) := by
    rw [gramCoordinateSampleSlotFiber_card]
    obtain ⟨t,ht⟩ := gramCoordinateSupport_degree_even p W C S
    omega
  calc
    _=∑ S : Quotient p.sample,∑ C : Quotient p.coordinate,
        2*(gramSampleDegree p (coordinateEdgeSupport p C) S/2-1) := by
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro C _
      exact hlocal S C
    _=2*gramWickBranchingCapacity p := by
      rw [Finset.sum_comm]
      simp only [gramWickBranchingCapacity,Finset.mul_sum]
    _≤_ := Nat.mul_le_mul_left 2 (gramWickBranchingCapacity_le_deficit p W hk)

end EllipsoidFitting.Graph.CompressedLiftGram
