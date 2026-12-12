import graph.offdiag.gram.pairing_defect_bound
import graph.offdiag.gram.pairing_fiber_uniqueness
import graph.wick.copy_partition

/-!
# Block restriction

This module collects the following parts, each in its own section:

- `supports`: Genuine clean cycle blocks at positive Gram deficit
- `block_restriction`: Exact original-slot restriction to clean block sample slices
-/

/-! ## `supports` -/

section

/-! # Genuine clean cycle blocks at positive Gram deficit

A non-tree edge is clean when each of its two coordinate classes has only
one non-tree port. Actual even-support uniqueness makes these two classes
twins on every original edge in their support. The resulting supports are
disjoint and two-regular, while at most two delta non-tree anchors are dirty.
No near-noncrossing or repaired trace partition is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanSupportQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramCleanAnchorEdges {k : ℕ} (p : GramWickPattern k) : Finset (Fin k) :=
  Finset.univ.filter (fun e => e∉gramDiscoveryTreeEdges p ∧
    gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,0))=1 ∧
    gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,1))=1)

noncomputable def gramDirtyAnchorEdges {k : ℕ} (p : GramWickPattern k) : Finset (Fin k) :=
  (Finset.univ\gramDiscoveryTreeEdges p)\gramCleanAnchorEdges p

noncomputable def gramCleanSupport {k : ℕ} (p : GramWickPattern k) (e : Fin k) : Finset (Fin k) :=
  coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0))

theorem mem_gramCleanAnchorEdges {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    e∈gramCleanAnchorEdges p ↔ e∉gramDiscoveryTreeEdges p ∧
      gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,0))=1 ∧
      gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,1))=1 := by
  simp only [gramCleanAnchorEdges,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mem_gramDirtyAnchorEdges {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    e∈gramDirtyAnchorEdges p ↔ e∉gramDiscoveryTreeEdges p ∧ e∉gramCleanAnchorEdges p := by
  simp only [gramDirtyAnchorEdges,Finset.mem_sdiff,Finset.mem_univ,true_and]

theorem gramCleanAnchor_portCount {k : ℕ} (p : GramWickPattern k)
    (e : Fin k) (he : e∈gramCleanAnchorEdges p) (u : Fin 2) :
    gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,u))=1 := by
  have hh := (mem_gramCleanAnchorEdges p e).mp he
  fin_cases u
  · exact hh.2.1
  · exact hh.2.2

/-- A one-port class has its exact literal non-tree edge singleton. -/
theorem gramCoordinateSupport_singleton_of_portCount_one {k : ℕ} (p : GramWickPattern k)
    (e : Fin k) (he : e∉gramDiscoveryTreeEdges p) (u : Fin 2)
    (hcount : gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,u))=1) :
    coordinateEdgeSupport p (Quotient.mk p.coordinate (e,u))\gramDiscoveryTreeEdges p={e} := by
  change (coordinateEdgeSupport p (Quotient.mk p.coordinate (e,u))\gramDiscoveryTreeEdges p).card=1 at hcount
  obtain ⟨f,hf⟩ := Finset.card_eq_one.mp hcount
  have hm : e∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e,u))\gramDiscoveryTreeEdges p :=
    Finset.mem_sdiff.mpr ⟨(mem_coordinateEdgeSupport_iff_exists p _ e).mpr ⟨u,rfl⟩,he⟩
  rw [hf] at hm
  have hfe : f=e := (Finset.mem_singleton.mp hm).symm
  simpa only [hfe] using hf

theorem gramCleanSupport_nonTree_eq_singleton {k : ℕ} (p : GramWickPattern k)
    (e : Fin k) (he : e∈gramCleanAnchorEdges p) :
    gramCleanSupport p e\gramDiscoveryTreeEdges p={e} :=
  gramCoordinateSupport_singleton_of_portCount_one p e
    ((mem_gramCleanAnchorEdges p e).mp he).1 0 (gramCleanAnchor_portCount p e he 0)

/-- This is actual support reconstruction from the forest parity theorem,
not a supplied simple-cycle shape for the clean coordinate classes. -/
theorem gramCleanSupport_twins {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Fin k) (he : e∈gramCleanAnchorEdges p) :
    coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0))=
      coordinateEdgeSupport p (Quotient.mk p.coordinate (e,1)) := by
  apply gramCoordinateSupport_eq_of_nonTree_eq p W
  rw [gramCoordinateSupport_singleton_of_portCount_one p e
    ((mem_gramCleanAnchorEdges p e).mp he).1 0 (gramCleanAnchor_portCount p e he 0),
    gramCoordinateSupport_singleton_of_portCount_one p e
    ((mem_gramCleanAnchorEdges p e).mp he).1 1 (gramCleanAnchor_portCount p e he 1)]

/-- Both original coordinate ports at every member edge are occupied by
the two clean anchor classes. -/
theorem gramCleanSupport_twin_capacity {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Fin k) (he : e∈gramCleanAnchorEdges p)
    (b : Fin k) (hb : b∈gramCleanSupport p e) :
    ({Quotient.mk p.coordinate (b,0),Quotient.mk p.coordinate (b,1)} :
      Finset (Quotient p.coordinate))=
      {Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} := by
  have hb' : b∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e,1)) := by
    rw [←gramCleanSupport_twins p W e he]
    exact hb
  obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists p _ b).mp hb
  obtain ⟨v,hv⟩ := (mem_coordinateEdgeSupport_iff_exists p _ b).mp hb'
  have hne : Quotient.mk p.coordinate (e,0)≠Quotient.mk p.coordinate (e,1) :=
    fun h => p.coordinate_distinct e (Quotient.exact h)
  fin_cases u <;> fin_cases v
  · exact False.elim (hne (hu.symm.trans hv))
  · change Quotient.mk p.coordinate (b,0)=Quotient.mk p.coordinate (e,0) at hu
    change Quotient.mk p.coordinate (b,1)=Quotient.mk p.coordinate (e,1) at hv
    rw [hu,hv]
  · change Quotient.mk p.coordinate (b,1)=Quotient.mk p.coordinate (e,0) at hu
    change Quotient.mk p.coordinate (b,0)=Quotient.mk p.coordinate (e,1) at hv
    rw [hu,hv]
    exact Finset.pair_comm _ _
  · exact False.elim (hne (hu.symm.trans hv))

theorem gramCleanSupports_disjoint {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e f : Fin k)
    (he : e∈gramCleanAnchorEdges p) (hf : f∈gramCleanAnchorEdges p) (hef : e≠f) :
    Disjoint (gramCleanSupport p e) (gramCleanSupport p f) := by
  apply Finset.disjoint_left.mpr
  intro b hb hb'
  have hpair := gramCleanSupport_twin_capacity p W e he b hb
  obtain ⟨v,hv⟩ := (mem_coordinateEdgeSupport_iff_exists p _ b).mp hb'
  have hm : Quotient.mk p.coordinate (f,0)∈
      ({Quotient.mk p.coordinate (b,0),Quotient.mk p.coordinate (b,1)} :
        Finset (Quotient p.coordinate)) := by
    fin_cases v
    · rw [←hv];exact Finset.mem_insert_self _ _
    · rw [←hv];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [hpair] at hm
  have hc : Quotient.mk p.coordinate (f,0)=Quotient.mk p.coordinate (e,0) ∨
      Quotient.mk p.coordinate (f,0)=Quotient.mk p.coordinate (e,1) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  have hfn := ((mem_gramCleanAnchorEdges p f).mp hf).1
  rcases hc with hc|hc
  · have hmem : f∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0))\gramDiscoveryTreeEdges p :=
      Finset.mem_sdiff.mpr ⟨(mem_coordinateEdgeSupport_iff_exists p _ f).mpr ⟨0,hc⟩,hfn⟩
    change f∈gramCleanSupport p e\gramDiscoveryTreeEdges p at hmem
    rw [gramCleanSupport_nonTree_eq_singleton p e he] at hmem
    exact hef (Finset.mem_singleton.mp hmem).symm
  · have hmem : f∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e,1))\gramDiscoveryTreeEdges p :=
      Finset.mem_sdiff.mpr ⟨(mem_coordinateEdgeSupport_iff_exists p _ f).mpr ⟨0,hc⟩,hfn⟩
    rw [gramCoordinateSupport_singleton_of_portCount_one p e
      ((mem_gramCleanAnchorEdges p e).mp he).1 1 (gramCleanAnchor_portCount p e he 1)] at hmem
    exact hef (Finset.mem_singleton.mp hmem).symm

/-- Every clean block is genuinely two-regular on its active sample
classes, even when the full pattern has positive deficit. -/
theorem gramCleanSupport_degree_zero_or_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Fin k) (he : e∈gramCleanAnchorEdges p)
    (S : Quotient p.sample) :
    gramSampleDegree p (gramCleanSupport p e) S=0 ∨ gramSampleDegree p (gramCleanSupport p e) S=2 := by
  let C := Quotient.mk p.coordinate (e,0)
  have hcap := gramCoordinate_branching_le_nonTree_sub_one p W C
  have hc : (coordinateEdgeSupport p C\gramDiscoveryTreeEdges p).card=1 := gramCleanAnchor_portCount p e he 0
  rw [hc] at hcap
  have hsingle := Finset.single_le_sum
    (f := fun T : Quotient p.sample => gramSampleDegree p (coordinateEdgeSupport p C) T/2-1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ S)
  obtain ⟨n,hn⟩ := gramCoordinateSupport_degree_even p W C S
  change gramSampleDegree p (gramCleanSupport p e) S=n+n at hn
  change gramSampleDegree p (gramCleanSupport p e) S/2-1≤_ at hsingle
  omega

theorem gramCleanSupport_active_card_eq_edges {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Fin k) (he : e∈gramCleanAnchorEdges p) :
    (gramActiveSamples p (gramCleanSupport p e)).card=(gramCleanSupport p e).card := by
  have hb := gramCoordinate_branching_add_active p W (Quotient.mk p.coordinate (e,0))
  have hzero : (∑ S : Quotient p.sample,
      (gramSampleDegree p (coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0))) S/2-1))=0 := by
    apply Finset.sum_eq_zero
    intro S _
    change gramSampleDegree p (gramCleanSupport p e) S/2-1=0
    rcases gramCleanSupport_degree_zero_or_two p W e he S with h|h <;> omega
  rw [hzero,zero_add] at hb
  exact hb

/-- Dirty anchors are exactly the edge projection of the literal
exceptional non-tree coordinate ports; no extra anchor selector is stored. -/
theorem gramDirtyAnchorEdges_eq_badPort_image {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) :
    gramDirtyAnchorEdges p=(gramBadNonTreePorts p).image (fun a => a.val.1) := by
  classical
  apply Finset.ext
  intro e
  constructor
  · intro he
    obtain ⟨hn,hc⟩ := (mem_gramDirtyAnchorEdges p e).mp he
    have hp0 := gramCoordinateSupport_nonTree_card_pos p W (Quotient.mk p.coordinate (e,0))
    have hp1 := gramCoordinateSupport_nonTree_card_pos p W (Quotient.mk p.coordinate (e,1))
    change 0 < gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,0)) at hp0
    change 0 < gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,1)) at hp1
    by_cases h0 : gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,0))=1
    · have h1 : 2≤ gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,1)) := by
        by_contra h
        have hh : gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,1))=1 := by omega
        exact hc ((mem_gramCleanAnchorEdges p e).mpr ⟨hn,h0,hh⟩)
      refine Finset.mem_image.mpr ⟨⟨(e,1),hn⟩,?_,rfl⟩
      exact (mem_gramBadNonTreePorts p _).mpr ((mem_gramBadCoordinateClasses p _).mpr h1)
    · have hh : 2≤ gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate (e,0)) := by omega
      refine Finset.mem_image.mpr ⟨⟨(e,0),hn⟩,?_,rfl⟩
      exact (mem_gramBadNonTreePorts p _).mpr ((mem_gramBadCoordinateClasses p _).mpr hh)
  · intro he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    refine (mem_gramDirtyAnchorEdges p _).mpr ⟨a.property,?_⟩
    intro hc
    have hbad := (mem_gramBadCoordinateClasses p _).mp ((mem_gramBadNonTreePorts p a).mp ha)
    have hone := gramCleanAnchor_portCount p a.val.1 hc a.val.2
    change gramCoordinateNonTreePortCount p (Quotient.mk p.coordinate a.val)=1 at hone
    omega

theorem gramDirtyAnchorEdges_card_le_two_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramDirtyAnchorEdges p).card≤2*(gramDimensionDeficit p).toNat := by
  rw [gramDirtyAnchorEdges_eq_badPort_image p W]
  exact (Finset.card_image_le).trans (gramBadNonTreePorts_card_le_two_deficit p W hk)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `block_restriction` -/

section

/-! # Exact original-slot restriction to clean block sample slices

Clean twin supports occupy both literal coordinate ports of every member
edge. Actual coordinate preservation therefore keeps every original mate
in that same support; sample preservation keeps its precise sample slice.
Restriction and gluing use the existing exact Wick partition equivalence.
No local closure or quantitative attachment estimate is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

/-- Every original mate of a factor in a genuine clean block stays in that
same block. This is derived from the actual two coordinate classes. -/
theorem gramCleanSupport_mate_mem {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Fin k) (he : e∈gramCleanAnchorEdges p)
    (x : GramWickSlot k) (hx : x.1.1∈gramCleanSupport p e) :
    (W.val.val x).1.1∈gramCleanSupport p e := by
  have hpair := gramCleanSupport_twin_capacity p W e he x.1.1 hx
  have hsource (u : Fin 2) : Quotient.mk p.coordinate (x.1.1,u)∈
      ({Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} :
        Finset (Quotient p.coordinate)) := by
    rw [←hpair]
    fin_cases u <;> simp
  have hc := hsource (gramFactorCoordinate x.1).2
  change Quotient.mk p.coordinate (gramFactorCoordinate x.1)∈
    ({Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} :
      Finset (Quotient p.coordinate)) at hc
  have hmate : Quotient.mk p.coordinate (gramFactorCoordinate (W.val.val x).1)=
      Quotient.mk p.coordinate (gramFactorCoordinate x.1) := congrArg Prod.snd (W.property x)
  rw [←hmate] at hc
  rcases Finset.mem_insert.mp hc with hzero|hone
  · exact (mem_coordinateEdgeSupport_iff_exists p _ _).mpr
      ⟨(gramFactorCoordinate (W.val.val x).1).2,hzero⟩
  · have hone' := Finset.mem_singleton.mp hone
    have hh := (mem_coordinateEdgeSupport_iff_exists p _ _).mpr
      ⟨(gramFactorCoordinate (W.val.val x).1).2,hone'⟩
    rw [←gramCleanSupport_twins p W e he] at hh
    exact hh

theorem gramCleanSupport_mate_mem_iff {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Fin k) (he : e∈gramCleanAnchorEdges p)
    (x : GramWickSlot k) :
    (W.val.val x).1.1∈gramCleanSupport p e ↔ x.1.1∈gramCleanSupport p e := by
  constructor
  · intro hx
    have hh := gramCleanSupport_mate_mem p W e he (W.val.val x) hx
    rw [W.val.property.1 x] at hh
    exact hh
  · exact gramCleanSupport_mate_mem p W e he x

/-- Each of the two coordinate colors contributes exactly two original
Gaussian slots at an active clean sample incidence. Thus the boundary slice
has two fibers of size two, rather than two Gaussian slots in total. -/
theorem gramCleanSampleCoordinateFiber_card_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Fin k) (he : e∈gramCleanAnchorEdges p)
    (S : Quotient p.sample) (hS : 0 < gramSampleDegree p (gramCleanSupport p e) S)
    (u : Fin 2) :
    Nat.card {x : GramWickSlot k //
      gramPatternCoordinate p x.1=(S,Quotient.mk p.coordinate (e,u))}=2 := by
  have hdegree : gramSampleDegree p (gramCleanSupport p e) S=2 := by
    rcases gramCleanSupport_degree_zero_or_two p W e he S with hz|htwo
    · omega
    · exact htwo
  rw [gramCoordinateSampleSlotFiber_card]
  fin_cases u
  · exact hdegree
  · change gramSampleDegree p (coordinateEdgeSupport p (Quotient.mk p.coordinate (e,(1 : Fin 2)))) S=2
    rw [←gramCleanSupport_twins p W e he]
    exact hdegree

/-- The tag records the actual sample class inside a fixed clean block;
all other original slots remain together in the complementary fiber. -/
noncomputable def gramCleanBlockSlotPartition {k : ℕ} (p : GramWickPattern k)
    (e : Fin k) (x : GramWickSlot k) : Option (Quotient p.sample) :=
  if x.1.1∈gramCleanSupport p e then
    some (Quotient.mk p.sample (gramFactorSample x.1)) else none

theorem gramCleanBlockSlotPartition_preserves {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Fin k) (he : e∈gramCleanAnchorEdges p) :
    Wick.PreservesPartition (gramCleanBlockSlotPartition p e) W.val := by
  intro x
  by_cases hx : x.1.1∈gramCleanSupport p e
  · have hy := (gramCleanSupport_mate_mem_iff p W e he x).mpr hx
    simp only [gramCleanBlockSlotPartition,ite_eq_left hx,ite_eq_left hy]
    exact congrArg some (congrArg Prod.fst (W.property x))
  · have hy : (W.val.val x).1.1∉gramCleanSupport p e :=
      fun hy => hx ((gramCleanSupport_mate_mem_iff p W e he x).mp hy)
    simp only [gramCleanBlockSlotPartition,ite_eq_right hx,ite_eq_right hy]

/-- These are genuine original-color pairings on the actual slice fibers,
including the complement. They introduce no new mate choices. -/
noncomputable def gramCleanBlockRestrictedPairings {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Fin k) (he : e∈gramCleanAnchorEdges p) :
    ∀ j : Option (Quotient p.sample),
      Wick.Pairing (fun a : Wick.PartitionFiber (gramCleanBlockSlotPartition p e) j => a.val.1) :=
  Wick.restrictPartition (gramCleanBlockSlotPartition p e) W.val
    (gramCleanBlockSlotPartition_preserves p W e he)

/-- Restriction retains the same literal original mate at every slot. -/
@[simp] theorem gramCleanBlockRestrictedPairings_mate {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Fin k) (he : e∈gramCleanAnchorEdges p)
    (j : Option (Quotient p.sample))
    (x : Wick.PartitionFiber (gramCleanBlockSlotPartition p e) j) :
    ((gramCleanBlockRestrictedPairings p W e he j).val x).val=W.val.val x.val := rfl

/-- The existing partition equivalence supplies exact insertion as well as
deletion; equal actual restricted fibers recover the entire original W. -/
theorem gramCleanBlockRestrictedPairings_injective {k : ℕ} (p : GramWickPattern k)
    (e : Fin k) (he : e∈gramCleanAnchorEdges p) :
    Function.Injective (fun W : GramPatternPairing p =>
      gramCleanBlockRestrictedPairings p W e he) := by
  intro W V h
  have hh : (⟨W.val,gramCleanBlockSlotPartition_preserves p W e he⟩ :
      {P : GramRawPairing k // Wick.PreservesPartition (gramCleanBlockSlotPartition p e) P})=
      ⟨V.val,gramCleanBlockSlotPartition_preserves p V e he⟩ :=
    (Wick.partitionPairingEquiv (fun x : GramWickSlot k => x.1)
      (gramCleanBlockSlotPartition p e)).injective h
  have hraw : W.val=V.val := congrArg
    (fun P : {P : GramRawPairing k //
      Wick.PreservesPartition (gramCleanBlockSlotPartition p e) P} => P.val) hh
  exact Subtype.ext hraw

end EllipsoidFitting.Graph.CompressedLiftGram

end
