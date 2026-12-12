import graph.offdiag.gram.intrinsic.core_segments
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Segment coordinates

This module collects the following parts, each in its own section:

- `dart_paths`: Literal dart-path witnesses for suppressed core segments
- `dart_components`: Whole alternating components are literal boundary-to-boundary paths
- `segment_coverage`: Actual typed-segment coverage from intrinsic core connectedness
- `segment_boundary_fibers`: Exact original boundary fibers of intrinsic marked-core segments
- `segment_physical_edges`: Exact physical core-edge partition over actual dart components
- `segment_coordinates`: Literal whole-segment coordinates and exact original length units
-/

/-! ## `dart_paths` -/

section

/-! # Literal dart-path witnesses for suppressed core segments

Paths are simple in the DART graph; their original physical endpoints may
coincide. Every step retains either the original edge reversal or a turn
at the same original nonattachment vertex. No physical simple-path claim
is made for the cyclic core.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialRootedWick.RootSkeleton

noncomputable local instance dartPathQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance dartPathCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

def gramIntrinsicCoreDartGraph {k : ℕ} (p : GramWickPattern k) :
    SimpleGraph (GramIntrinsicCoreDart p) where
  Adj d e := d≠e ∧ GramIntrinsicCoreDartStep p d e
  symm := ⟨by
    intro d e h
    refine ⟨h.1.symm,?_⟩
    rcases h.2 with he|⟨hf,hn⟩
    · left
      rw [he,SimpleGraph.Dart.symm_symm]
    · exact Or.inr ⟨hf.symm,hf ▸ hn⟩⟩
  loopless := ⟨by intro d h;exact h.1 rfl⟩

theorem gramIntrinsicCoreSegment_reachable {k : ℕ} (p : GramWickPattern k)
    {d e : GramIntrinsicCoreDart p} (h : (gramIntrinsicCoreSegmentSetoid p).r d e) :
    (gramIntrinsicCoreDartGraph p).Reachable d e := by
  have hle : gramIntrinsicCoreSegmentSetoid p≤(gramIntrinsicCoreDartGraph p).reachableSetoid := by
    apply Setoid.eqvGen_le
    intro a b hab
    by_cases he : a=b
    · exact he ▸ SimpleGraph.Reachable.refl a
    · exact (show (gramIntrinsicCoreDartGraph p).Adj a b from ⟨he,hab⟩).reachable
  exact hle h

/-- A boundary dart has only the original edge-reversal neighbor. It
cannot turn through another branch dart at its attachment. -/
theorem gramIntrinsicCoreDartGraph_boundary_neighbors {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreDart p) (hd : d.fst∈gramIntrinsicCoreAttachments p) :
    (gramIntrinsicCoreDartGraph p).neighborFinset d={d.symm} := by
  classical
  ext e
  simp only [SimpleGraph.mem_neighborFinset,Finset.mem_singleton]
  constructor
  · rintro ⟨_,he|⟨_,hn⟩⟩
    · exact he
    · exact False.elim (hn hd)
  · intro he
    subst e
    exact ⟨(SimpleGraph.Dart.symm_ne d).symm,Or.inl rfl⟩

theorem gramIntrinsicCoreDartGraph_boundary_degree {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreDart p) (hd : d.fst∈gramIntrinsicCoreAttachments p) :
    (gramIntrinsicCoreDartGraph p).degree d=1 := by
  rw [←SimpleGraph.card_neighborFinset_eq_degree,
    gramIntrinsicCoreDartGraph_boundary_neighbors p d hd,Finset.card_singleton]

/-- Every paired boundary halfedge has a positive literal alternating
path to its mate, whose interior NEVER contains an attachment vertex.
Same physical endpoint returns remain valid because the two darts differ. -/
theorem exists_gramIntrinsicCore_boundary_dart_path {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreBoundaryDart p) :
    ∃ w : (gramIntrinsicCoreDartGraph p).Walk d.val
        ((gramIntrinsicCoreBoundaryMatching p).val d).val,
      w.IsPath ∧ 0 < w.length ∧ ∀ i : ℕ,0 < i → i < w.length →
        (w.getVert i).fst∉gramIntrinsicCoreAttachments p := by
  classical
  have hr := gramIntrinsicCoreSegment_reachable p (gramIntrinsicCoreBoundaryMatching_same_segment p d)
  obtain ⟨w,hw⟩ := hr.symm.exists_isPath
  have hne : d.val≠((gramIntrinsicCoreBoundaryMatching p).val d).val := by
    intro h
    exact (gramIntrinsicCoreBoundaryMatching p).property.2 d (Subtype.ext h.symm)
  have hpos : 0 < w.length := by
    by_contra hn
    have hz : w.length=0 := by omega
    exact hne (w.eq_of_length_eq_zero hz)
  refine ⟨w,hw,hpos,?_⟩
  intro i hi hil ha
  have htwo := hw.ncard_neighborSet_toSubgraph_internal_eq_two (by omega : i≠0) hil
  have hle : (w.toSubgraph.neighborSet (w.getVert i)).ncard≤
      ((gramIntrinsicCoreDartGraph p).neighborSet (w.getVert i)).ncard :=
    Set.ncard_le_ncard (w.toSubgraph.neighborSet_subset (w.getVert i))
  rw [htwo,SimpleGraph.ncard_neighborSet] at hle
  have hone := gramIntrinsicCoreDartGraph_boundary_degree p (w.getVert i) ha
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dart_components` -/

section

/-! # Whole alternating components are literal boundary-to-boundary paths

The auxiliary graph has degree at most two. A positive simple path between
two boundary darts is neighbor-closed, hence covers its entire component.
Its ORIGINAL physical endpoints may coincide. No independent choices of
long-path endpoints, mates, or sample-class identifications are introduced.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance dartComponentQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance dartComponentCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- Only the original reversal and the unique other outgoing interior
dart can be adjacent. This is the actual degree-two geometry. -/
theorem gramIntrinsicCoreDartGraph_degree_le_two {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreDart p) : (gramIntrinsicCoreDartGraph p).degree d≤2 := by
  classical
  by_cases hd : d.fst∈gramIntrinsicCoreAttachments p
  · rw [gramIntrinsicCoreDartGraph_boundary_degree p d hd]
    omega
  let F : Finset (GramIntrinsicCoreDart p) := Finset.univ.filter (fun e => e.fst=d.fst)
  have hdF : d∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hF : F.card=2 := by
    rw [show F=Finset.univ.filter (fun e : GramIntrinsicCoreDart p => e.fst=d.fst) from rfl,
      SimpleGraph.dart_fst_fiber_card_eq_degree]
    exact gramIntrinsicCore_degree_two_of_not_attachment p d.fst hd
  have hE : (F.erase d).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hdF,hF]
    omega
  obtain ⟨e,he⟩ := hE
  obtain ⟨hed,heF⟩ := Finset.mem_erase.mp he
  have hpair : ({d,e} : Finset (GramIntrinsicCoreDart p)).card=2 := Finset.card_pair hed.symm
  have hsub : ({d,e} : Finset (GramIntrinsicCoreDart p))⊆F := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h|h
    · exact h.symm ▸ hdF
    · exact (Finset.mem_singleton.mp h).symm ▸ heF
  have hEq : ({d,e} : Finset (GramIntrinsicCoreDart p))=F :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hN : (gramIntrinsicCoreDartGraph p).neighborFinset d⊆{d.symm,e} := by
    intro f hf
    obtain ⟨hdf,hrev|⟨hfst,_⟩⟩ := (SimpleGraph.mem_neighborFinset (G := gramIntrinsicCoreDartGraph p) d f).mp hf
    · exact Finset.mem_insert.mpr (Or.inl hrev)
    · have hfF : f∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfst.symm⟩
      rw [←hEq] at hfF
      rcases Finset.mem_insert.mp hfF with hfD|hfE
      · exact False.elim (hdf hfD.symm)
      · exact Finset.mem_insert.mpr (Or.inr hfE)
  have hn := Finset.card_le_card hN
  have hp : ({d.symm,e} : Finset (GramIntrinsicCoreDart p)).card≤2 := by
    simpa only [Finset.card_singleton] using
      (Finset.card_insert_le d.symm ({e} : Finset (GramIntrinsicCoreDart p)))
  exact hn.trans hp

/-- Endpoints are degree one and every other vertex degree at most two,
so the chosen positive dart path has no undiscovered neighbor. -/
theorem gramIntrinsicCore_dart_path_neighbor_closed {k : ℕ} (p : GramWickPattern k)
    (d e : GramIntrinsicCoreBoundaryDart p)
    (w : (gramIntrinsicCoreDartGraph p).Walk d.val e.val)
    (hw : w.IsPath) (hpos : 0 < w.length) :
    ∀ z∈w.support,∀ v,(gramIntrinsicCoreDartGraph p).Adj z v → v∈w.support := by
  classical
  intro z hz v hzv
  have hn : ¬w.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr hpos
  have hcard : ((gramIntrinsicCoreDartGraph p).neighborSet z).ncard≤
      (w.toSubgraph.neighborSet z).ncard := by
    obtain ⟨i,rfl,hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
    by_cases hi : i=0
    · subst i
      simp only [SimpleGraph.Walk.getVert_zero]
      rw [hw.neighborSet_toSubgraph_startpoint hn,Set.ncard_singleton,
        SimpleGraph.ncard_neighborSet,gramIntrinsicCoreDartGraph_boundary_degree p d.val d.property]
    · by_cases hie : i=w.length
      · subst i
        simp only [SimpleGraph.Walk.getVert_length]
        rw [hw.neighborSet_toSubgraph_endpoint hn,Set.ncard_singleton,
          SimpleGraph.ncard_neighborSet,gramIntrinsicCoreDartGraph_boundary_degree p e.val e.property]
      · rw [hw.ncard_neighborSet_toSubgraph_internal_eq_two hi (by omega),
          SimpleGraph.ncard_neighborSet]
        exact gramIntrinsicCoreDartGraph_degree_le_two p _
  have heq := Set.eq_of_subset_of_ncard_le (w.toSubgraph.neighborSet_subset z) hcard
  have hsub : w.toSubgraph.Adj z v := by
    change v∈w.toSubgraph.neighborSet z
    rw [heq]
    exact hzv
  exact w.mem_verts_toSubgraph.mp (w.toSubgraph.edge_vert hsub.symm)

/-- A full alternating component, including every original typed dart,
is retained by the boundary pair and this single actual dart path. -/
theorem exists_gramIntrinsicCore_whole_segment_dart_path {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreBoundaryDart p) :
    ∃ w : (gramIntrinsicCoreDartGraph p).Walk d.val
        ((gramIntrinsicCoreBoundaryMatching p).val d).val,
      w.IsPath ∧ 0 < w.length ∧
        (∀ i : ℕ,0 < i → i < w.length →
          (w.getVert i).fst∉gramIntrinsicCoreAttachments p) ∧
        ∀ z : GramIntrinsicCoreDart p,z∈w.support ↔
          (gramIntrinsicCoreDartGraph p).Reachable d.val z := by
  obtain ⟨w,hw,hpos,hinterior⟩ := exists_gramIntrinsicCore_boundary_dart_path p d
  have hc := gramIntrinsicCore_dart_path_neighbor_closed p d
    ((gramIntrinsicCoreBoundaryMatching p).val d) w hw hpos
  have propagate : ∀ {u v : GramIntrinsicCoreDart p},
      (gramIntrinsicCoreDartGraph p).Walk u v → u∈w.support → v∈w.support := by
    intro u v q
    induction q with
    | nil => exact id
    | cons h q ih => exact fun hu => ih (hc _ hu _ h)
  refine ⟨w,hw,hpos,hinterior,?_⟩
  intro z
  constructor
  · intro hz
    exact (w.takeUntil z hz).reachable
  · rintro ⟨q⟩
    exact propagate q w.start_mem_support

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `segment_coverage` -/

section

/-! # Actual typed-segment coverage from intrinsic core connectedness

With a nonempty attachment set, a dart component avoiding all attachments
would have a neighbor-closed source set in the original connected core.
That contradiction supplies its actual boundary seed. Thus every original
core dart lies in a whole boundary-to-boundary segment, with O(delta)
components. The attachment-free pure cycle is handled separately.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance segmentCoverageQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance segmentCoverageCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- No supplied segment-seed coverage premise is needed: it follows from
the original physical core network and the literal allowed turns. -/
theorem gramIntrinsicCore_dart_component_has_boundary {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (hA : (gramIntrinsicCoreAttachments p).Nonempty)
    (d : GramIntrinsicCoreDart p) :
    ∃ b : GramIntrinsicCoreBoundaryDart p,(gramIntrinsicCoreDartGraph p).Reachable d b.val := by
  classical
  by_contra hn
  have hno (e : GramIntrinsicCoreDart p)
      (he : (gramIntrinsicCoreDartGraph p).Reachable d e) :
      e.fst∉gramIntrinsicCoreAttachments p := fun ha => hn ⟨⟨e,ha⟩,he⟩
  let known : GramIntrinsicCoreVertex p→ Prop := fun v =>
    ∃ e : GramIntrinsicCoreDart p,(gramIntrinsicCoreDartGraph p).Reachable d e ∧ e.fst=v
  have hs : known d.fst := ⟨d,.refl _,rfl⟩
  have hstep {u v : GramIntrinsicCoreVertex p} (hu : known u)
      (huv : (gramIntrinsicCoreGraph p).Adj u v) : known v := by
    obtain ⟨e,hde,he⟩ := hu
    let f : GramIntrinsicCoreDart p := ⟨(u,v),huv⟩
    have hef : (gramIntrinsicCoreDartGraph p).Reachable e f := by
      by_cases h : e=f
      · exact h ▸ SimpleGraph.Reachable.refl e
      · exact (show (gramIntrinsicCoreDartGraph p).Adj e f from
          ⟨h,Or.inr ⟨he,hno e hde⟩⟩).reachable
    have hflip : (gramIntrinsicCoreDartGraph p).Adj f f.symm :=
      ⟨(SimpleGraph.Dart.symm_ne f).symm,Or.inl rfl⟩
    exact ⟨f.symm,(hde.trans hef).trans hflip.reachable,rfl⟩
  have hw : ∀ {u v : GramIntrinsicCoreVertex p},
      (gramIntrinsicCoreGraph p).Walk u v → known u → known v := by
    intro u v q
    induction q with
    | nil => exact id
    | cons h q ih => exact fun hu => ih (hstep hu h)
  obtain ⟨a,ha⟩ := hA
  have hc := gramIntrinsicCoreGraph_connected p hk ⟨d.fst.val,d.fst.property⟩
  obtain ⟨q⟩ := hc d.fst a
  obtain ⟨e,hde,he⟩ := hw q hs
  exact hno e hde (he.symm ▸ ha)

noncomputable def gramIntrinsicCoreBoundarySegmentProjection {k : ℕ} (p : GramWickPattern k) :
    GramIntrinsicCoreBoundaryDart p→ Quotient (gramIntrinsicCoreDartGraph p).reachableSetoid :=
  fun b => Quotient.mk _ b.val

theorem gramIntrinsicCoreBoundarySegmentProjection_surjective {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (hA : (gramIntrinsicCoreAttachments p).Nonempty) :
    Function.Surjective (gramIntrinsicCoreBoundarySegmentProjection p) := by
  intro C
  induction C using Quotient.inductionOn with
  | h d =>
    obtain ⟨b,hb⟩ := gramIntrinsicCore_dart_component_has_boundary p hk hA d
    exact ⟨b,Quotient.sound hb.symm⟩

/-- This counts actual alternating components, without choosing arbitrary
entry samples or replacing long typed paths by free endpoint addresses. -/
theorem gramIntrinsicCoreSegmentClasses_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate)
    (hk : 0 < k) (hA : (gramIntrinsicCoreAttachments p).Nonempty) :
    Nat.card (Quotient (gramIntrinsicCoreDartGraph p).reachableSetoid)≤
      28*(gramDimensionDeficit p).toNat :=
  (Nat.card_le_card_of_surjective _
    (gramIntrinsicCoreBoundarySegmentProjection_surjective p hk hA)).trans
      (gramIntrinsicCoreBoundaryDart_card_le p W hcoord hk)

/-- Every original typed dart belongs to one of the actual whole segments. -/
theorem gramIntrinsicCore_original_dart_on_whole_segment {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (hA : (gramIntrinsicCoreAttachments p).Nonempty)
    (z : GramIntrinsicCoreDart p) :
    ∃ b : GramIntrinsicCoreBoundaryDart p,
      ∃ w : (gramIntrinsicCoreDartGraph p).Walk b.val
          ((gramIntrinsicCoreBoundaryMatching p).val b).val,
        w.IsPath ∧ 0 < w.length ∧ z∈w.support ∧
          ∀ i : ℕ,0 < i → i < w.length →
            (w.getVert i).fst∉gramIntrinsicCoreAttachments p := by
  obtain ⟨b,hb⟩ := gramIntrinsicCore_dart_component_has_boundary p hk hA z
  obtain ⟨w,hw,hpos,hinterior,hcover⟩ := exists_gramIntrinsicCore_whole_segment_dart_path p b
  exact ⟨b,w,hw,hpos,(hcover z).mpr hb.symm,hinterior⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `segment_boundary_fibers` -/

section

/-! # Exact original boundary fibers of intrinsic marked-core segments

A whole alternating component has precisely its two matched boundary
darts. No turn at an attachment is allowed. Physical endpoint returns and
all original typed darts remain distinct. This identifies actual component
classes with unordered matched boundary pairs; it is not a path-length or
scheme-reconstruction count.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance segmentBoundaryQuotientFintype
    {X : Type*} [Finite X] (r : Setoid X) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance segmentBoundaryCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _
noncomputable local instance segmentBoundaryDartFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreBoundaryDart p) := Fintype.ofFinite _

/-- The endpoints of an actual whole segment are the only boundary darts
in its component. Their original physical attachment vertices may coincide. -/
theorem gramIntrinsicCoreBoundary_reachable_iff {k : ℕ} (p : GramWickPattern k)
    (b c : GramIntrinsicCoreBoundaryDart p) :
    (gramIntrinsicCoreDartGraph p).Reachable b.val c.val ↔
      c=b ∨ c=(gramIntrinsicCoreBoundaryMatching p).val b := by
  constructor
  · intro hbc
    obtain ⟨w,hw,hpos,hinside,hcover⟩ := exists_gramIntrinsicCore_whole_segment_dart_path p b
    have hc := (hcover c.val).mpr hbc
    obtain ⟨i,hi,hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hc
    by_cases hz : i=0
    · subst i
      left
      apply Subtype.ext
      exact hi.symm.trans w.getVert_zero
    · by_cases he : i=w.length
      · subst i
        right
        apply Subtype.ext
        exact hi.symm.trans w.getVert_length
      · have hn := hinside i (by omega) (by omega)
        exact False.elim (hn (hi.symm ▸ c.property))
  · rintro (rfl|rfl)
    · exact .refl _
    · exact (gramIntrinsicCoreSegment_reachable p (gramIntrinsicCoreBoundaryMatching_same_segment p b)).symm

/-- Equality of the actual component labels is precisely the unordered
pair relation of the true reduced boundary matching. -/
theorem gramIntrinsicCoreBoundarySegmentProjection_eq_iff {k : ℕ} (p : GramWickPattern k)
    (b c : GramIntrinsicCoreBoundaryDart p) :
    gramIntrinsicCoreBoundarySegmentProjection p c=gramIntrinsicCoreBoundarySegmentProjection p b ↔
      c=b ∨ c=(gramIntrinsicCoreBoundaryMatching p).val b := by
  constructor
  · intro h
    exact (gramIntrinsicCoreBoundary_reachable_iff p b c).mp (Quotient.exact h).symm
  · intro h
    exact Quotient.sound ((gramIntrinsicCoreBoundary_reachable_iff p b c).mpr h).symm

/-- The class is the actual original dart component, not a supplied scheme
index or independently chosen endpoint identification. -/
abbrev GramIntrinsicCoreSegmentClass {k : ℕ} (p : GramWickPattern k) :=
  Quotient (gramIntrinsicCoreDartGraph p).reachableSetoid

noncomputable def gramIntrinsicCoreSegmentBoundaryPair {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) : Finset (GramIntrinsicCoreBoundaryDart p) :=
  Finset.univ.filter (fun b => gramIntrinsicCoreBoundarySegmentProjection p b=C)

/-- The actual boundary fiber of a represented component is its two
original matched boundary darts, with no endpoint deduplication. -/
theorem gramIntrinsicCoreSegmentBoundaryPair_at_boundary {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) :
    gramIntrinsicCoreSegmentBoundaryPair p (gramIntrinsicCoreBoundarySegmentProjection p b)=
      {b,(gramIntrinsicCoreBoundaryMatching p).val b} := by
  ext c
  simp only [gramIntrinsicCoreSegmentBoundaryPair,Finset.mem_filter,Finset.mem_univ,true_and,
    gramIntrinsicCoreBoundarySegmentProjection_eq_iff,Finset.mem_insert,Finset.mem_singleton]

theorem gramIntrinsicCoreSegmentBoundaryPair_card {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (hA : (gramIntrinsicCoreAttachments p).Nonempty)
    (C : GramIntrinsicCoreSegmentClass p) :
    (gramIntrinsicCoreSegmentBoundaryPair p C).card=2 := by
  obtain ⟨b,rfl⟩ := gramIntrinsicCoreBoundarySegmentProjection_surjective p hk hA C
  rw [gramIntrinsicCoreSegmentBoundaryPair_at_boundary]
  apply Finset.card_pair
  intro h
  exact (gramIntrinsicCoreBoundaryMatching p).property.2 b h.symm

/-- With actual nonempty attachment set, the exact unordered pair is an
injective label of every original segment class. -/
theorem gramIntrinsicCoreSegmentBoundaryPair_injective {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (hA : (gramIntrinsicCoreAttachments p).Nonempty) :
    Function.Injective (gramIntrinsicCoreSegmentBoundaryPair p) := by
  intro C D h
  obtain ⟨b,hb⟩ := gramIntrinsicCoreBoundarySegmentProjection_surjective p hk hA C
  have hm : b∈gramIntrinsicCoreSegmentBoundaryPair p C :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  have hd : b∈gramIntrinsicCoreSegmentBoundaryPair p D := h ▸ hm
  exact hb.symm.trans (Finset.mem_filter.mp hd).2

/-- Every genuine component has exactly two original boundary representatives. -/
theorem gramIntrinsicCoreSegmentBoundaryFiber_card {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (hA : (gramIntrinsicCoreAttachments p).Nonempty)
    (C : GramIntrinsicCoreSegmentClass p) :
    Nat.card {b : GramIntrinsicCoreBoundaryDart p // gramIntrinsicCoreBoundarySegmentProjection p b=C}=2 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact gramIntrinsicCoreSegmentBoundaryPair_card p hk hA C

/-- The actual boundary matching has one pair for each whole segment.
The pure attachment-free case is intentionally not collapsed to this formula. -/
theorem gramIntrinsicCoreBoundaryDart_card_eq_two_segments {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (hA : (gramIntrinsicCoreAttachments p).Nonempty) :
    Nat.card (GramIntrinsicCoreBoundaryDart p)=2*Nat.card (GramIntrinsicCoreSegmentClass p) := by
  calc
    _=Nat.card (ΣC : GramIntrinsicCoreSegmentClass p,
      {b : GramIntrinsicCoreBoundaryDart p // gramIntrinsicCoreBoundarySegmentProjection p b=C}) :=
        (Nat.card_congr (Equiv.sigmaFiberEquiv (gramIntrinsicCoreBoundarySegmentProjection p))).symm
    _=∑C : GramIntrinsicCoreSegmentClass p,
      Nat.card {b : GramIntrinsicCoreBoundaryDart p // gramIntrinsicCoreBoundarySegmentProjection p b=C} := Nat.card_sigma
    _=∑_C : GramIntrinsicCoreSegmentClass p,2 :=
      Finset.sum_congr rfl (fun C _ => gramIntrinsicCoreSegmentBoundaryFiber_card p hk hA C)
    _=_ := by simp [Nat.card_eq_fintype_card,Nat.mul_comm]

/-- The exact whole-segment partition has at most 14 delta components;
all original typed darts and their two boundary representatives remain. -/
theorem gramIntrinsicCoreSegmentClasses_card_le_fourteen_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate)
    (hk : 0 < k) (hA : (gramIntrinsicCoreAttachments p).Nonempty) :
    Nat.card (GramIntrinsicCoreSegmentClass p)≤14*(gramDimensionDeficit p).toNat := by
  have hb := gramIntrinsicCoreBoundaryDart_card_le p W hcoord hk
  have he := gramIntrinsicCoreBoundaryDart_card_eq_two_segments p hk hA
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `segment_physical_edges` -/

section

/-! # Exact physical core-edge partition over actual dart components

The literal reversal is an edge in the actual dart graph. Therefore both
orientations of one original physical core incidence lie in one segment.
Each physical-edge fiber contains exactly those two original darts, even
for a whole segment returning to the same physical attachment vertex.
No path-length compression or generalized inverse-clean claim is used.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance segmentEdgeQuotientFintype
    {X : Type*} [Finite X] (r : Setoid X) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance segmentEdgeCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

noncomputable abbrev GramIntrinsicCorePhysicalEdge {k : ℕ} (p : GramWickPattern k) :=
  (gramIntrinsicCoreGraph p).edgeSet

noncomputable local instance segmentPhysicalEdgeFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCorePhysicalEdge p) := Fintype.ofFinite _

noncomputable def gramIntrinsicCoreDartPhysicalEdge {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreDart p) : GramIntrinsicCorePhysicalEdge p :=
  ⟨d.edge,d.edge_mem⟩

@[simp] theorem gramIntrinsicCoreDartPhysicalEdge_symm {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreDart p) :
    gramIntrinsicCoreDartPhysicalEdge p d.symm=gramIntrinsicCoreDartPhysicalEdge p d :=
  Subtype.ext d.edge_symm

/-- Component preservation comes from the ORIGINAL literal edge reversal,
not from a supplied suppression invariant or assumed segment label. -/
theorem gramIntrinsicCoreDart_symm_reachable {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreDart p) :
    (gramIntrinsicCoreDartGraph p).Reachable d d.symm :=
  (show (gramIntrinsicCoreDartGraph p).Adj d d.symm from
    ⟨(SimpleGraph.Dart.symm_ne d).symm,Or.inl rfl⟩).reachable

@[simp] theorem gramIntrinsicCoreDart_class_symm {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreDart p) :
    Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid d.symm=
      Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid d :=
  Quotient.sound (gramIntrinsicCoreDart_symm_reachable p d).symm

theorem gramIntrinsicCoreDartPhysicalEdge_surjective {k : ℕ} (p : GramWickPattern k) :
    Function.Surjective (gramIntrinsicCoreDartPhysicalEdge p) := by
  intro e
  obtain ⟨⟨u,v⟩,h⟩ := Sym2.mk_surjective e.val
  change s(u,v)=e.val at h
  have huv : (gramIntrinsicCoreGraph p).Adj u v := by
    change s(u,v)∈(gramIntrinsicCoreGraph p).edgeSet
    rw [h]
    exact e.property
  exact ⟨⟨(u,v),huv⟩,Subtype.ext h⟩

/-- A section chooses an orientation only; the segment label below is
proved independent of that orientation. It is not an extra seed address. -/
noncomputable def gramIntrinsicCorePhysicalEdgeDart {k : ℕ} (p : GramWickPattern k)
    (e : GramIntrinsicCorePhysicalEdge p) : GramIntrinsicCoreDart p :=
  Classical.choose (gramIntrinsicCoreDartPhysicalEdge_surjective p e)

theorem gramIntrinsicCorePhysicalEdgeDart_edge {k : ℕ} (p : GramWickPattern k)
    (e : GramIntrinsicCorePhysicalEdge p) :
    gramIntrinsicCoreDartPhysicalEdge p (gramIntrinsicCorePhysicalEdgeDart p e)=e :=
  Classical.choose_spec (gramIntrinsicCoreDartPhysicalEdge_surjective p e)

noncomputable def gramIntrinsicCorePhysicalEdgeSegment {k : ℕ} (p : GramWickPattern k)
    (e : GramIntrinsicCorePhysicalEdge p) : GramIntrinsicCoreSegmentClass p :=
  Quotient.mk _ (gramIntrinsicCorePhysicalEdgeDart p e)

/-- The physical-edge segment is the actual component of EITHER literal
original dart orientation. -/
@[simp] theorem gramIntrinsicCorePhysicalEdgeSegment_at_dart {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreDart p) :
    gramIntrinsicCorePhysicalEdgeSegment p (gramIntrinsicCoreDartPhysicalEdge p d)=
      Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid d := by
  have hh := congrArg Subtype.val (gramIntrinsicCorePhysicalEdgeDart_edge p
    (gramIntrinsicCoreDartPhysicalEdge p d))
  change (gramIntrinsicCorePhysicalEdgeDart p (gramIntrinsicCoreDartPhysicalEdge p d)).edge=d.edge at hh
  change Quotient.mk _ (gramIntrinsicCorePhysicalEdgeDart p
    (gramIntrinsicCoreDartPhysicalEdge p d))=Quotient.mk _ d
  rcases (SimpleGraph.dart_edge_eq_iff _ _).mp hh with h|h
  · rw [h]
  · rw [h]
    exact gramIntrinsicCoreDart_class_symm p d

theorem gramIntrinsicCorePhysicalEdgeSegment_eq_iff {k : ℕ} (p : GramWickPattern k)
    (d e : GramIntrinsicCoreDart p) :
    gramIntrinsicCorePhysicalEdgeSegment p (gramIntrinsicCoreDartPhysicalEdge p e)=
      gramIntrinsicCorePhysicalEdgeSegment p (gramIntrinsicCoreDartPhysicalEdge p d) ↔
      (gramIntrinsicCoreDartGraph p).Reachable d e := by
  rw [gramIntrinsicCorePhysicalEdgeSegment_at_dart,gramIntrinsicCorePhysicalEdgeSegment_at_dart]
  exact ⟨fun h => (Quotient.exact h).symm,fun h => Quotient.sound h.symm⟩

/-- Each actual original physical incidence has exactly two typed darts. -/
theorem gramIntrinsicCorePhysicalEdgeDartFiber_card {k : ℕ} (p : GramWickPattern k)
    (e : GramIntrinsicCorePhysicalEdge p) :
    Nat.card {d : GramIntrinsicCoreDart p // gramIntrinsicCoreDartPhysicalEdge p d=e}=2 := by
  let d := gramIntrinsicCorePhysicalEdgeDart p e
  have hd : gramIntrinsicCoreDartPhysicalEdge p d=e := gramIntrinsicCorePhysicalEdgeDart_edge p e
  have hf (a : GramIntrinsicCoreDart p) :
      gramIntrinsicCoreDartPhysicalEdge p a=e ↔ a=d ∨ a=d.symm := by
    constructor
    · intro h
      have he := congrArg Subtype.val (h.trans hd.symm)
      exact (SimpleGraph.dart_edge_eq_iff _ _).mp he
    · rintro (rfl|rfl)
      · exact hd
      · exact (gramIntrinsicCoreDartPhysicalEdge_symm p d).trans hd
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hs : Finset.univ.filter (fun a : GramIntrinsicCoreDart p =>
      gramIntrinsicCoreDartPhysicalEdge p a=e)={d,d.symm} := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hf,Finset.mem_insert,Finset.mem_singleton]
  rw [hs]
  exact Finset.card_pair (SimpleGraph.Dart.symm_ne d).symm

abbrev GramIntrinsicSegmentOriginalDart {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) :=
  {d : GramIntrinsicCoreDart p // Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid d=C}

abbrev GramIntrinsicSegmentPhysicalEdge {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) :=
  {e : GramIntrinsicCorePhysicalEdge p // gramIntrinsicCorePhysicalEdgeSegment p e=C}

noncomputable def gramIntrinsicSegmentDartPhysicalEdge {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) (d : GramIntrinsicSegmentOriginalDart p C) :
    GramIntrinsicSegmentPhysicalEdge p C :=
  ⟨gramIntrinsicCoreDartPhysicalEdge p d.val,
    (gramIntrinsicCorePhysicalEdgeSegment_at_dart p d.val).trans d.property⟩

/-- Restriction to a true component does not remove either orientation
from the physical-edge fiber. -/
noncomputable def gramIntrinsicSegmentPhysicalEdgeFiberEquiv {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) (e : GramIntrinsicSegmentPhysicalEdge p C) :
    {d : GramIntrinsicSegmentOriginalDart p C // gramIntrinsicSegmentDartPhysicalEdge p C d=e} ≃
      {d : GramIntrinsicCoreDart p // gramIntrinsicCoreDartPhysicalEdge p d=e.val} where
  toFun d := ⟨d.val.val,congrArg Subtype.val d.property⟩
  invFun d := ⟨⟨d.val,(gramIntrinsicCorePhysicalEdgeSegment_at_dart p d.val).symm.trans
    ((congrArg (gramIntrinsicCorePhysicalEdgeSegment p) d.property).trans e.property)⟩,
      Subtype.ext d.property⟩
  left_inv d := by rfl
  right_inv d := by rfl

theorem gramIntrinsicSegmentPhysicalEdgeFiber_card {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) (e : GramIntrinsicSegmentPhysicalEdge p C) :
    Nat.card {d : GramIntrinsicSegmentOriginalDart p C //
      gramIntrinsicSegmentDartPhysicalEdge p C d=e}=2 := by
  rw [Nat.card_congr (gramIntrinsicSegmentPhysicalEdgeFiberEquiv p C e)]
  exact gramIntrinsicCorePhysicalEdgeDartFiber_card p e.val

/-- Exact 2-to-1 original-dart/physical-edge ledger inside EVERY actual
segment component. Same-attachment returns stay in one component. -/
theorem gramIntrinsicSegmentOriginalDart_card_eq_two_edges {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) :
    Nat.card (GramIntrinsicSegmentOriginalDart p C)=2*Nat.card (GramIntrinsicSegmentPhysicalEdge p C) := by
  calc
    _=Nat.card (Σ e : GramIntrinsicSegmentPhysicalEdge p C,
      {d : GramIntrinsicSegmentOriginalDart p C // gramIntrinsicSegmentDartPhysicalEdge p C d=e}) :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv (gramIntrinsicSegmentDartPhysicalEdge p C))).symm
    _=∑ e : GramIntrinsicSegmentPhysicalEdge p C,
      Nat.card {d : GramIntrinsicSegmentOriginalDart p C //
        gramIntrinsicSegmentDartPhysicalEdge p C d=e} := Nat.card_sigma
    _=∑ _e : GramIntrinsicSegmentPhysicalEdge p C,2 :=
      Finset.sum_congr rfl (fun e _ => gramIntrinsicSegmentPhysicalEdgeFiber_card p C e)
    _=_ := by simp [Nat.card_eq_fintype_card,Nat.mul_comm]

/-- The physical edges themselves have a genuine disjoint partition by
actual segments, not a supplied family of path labels. -/
theorem gramIntrinsicCorePhysicalEdge_card_eq_sum_segments {k : ℕ} (p : GramWickPattern k) :
    Nat.card (GramIntrinsicCorePhysicalEdge p)=
      ∑ C : GramIntrinsicCoreSegmentClass p,Nat.card (GramIntrinsicSegmentPhysicalEdge p C) := by
  calc
    _=Nat.card (Σ C : GramIntrinsicCoreSegmentClass p,
      GramIntrinsicSegmentPhysicalEdge p C) :=
        (Nat.card_congr (Equiv.sigmaFiberEquiv (gramIntrinsicCorePhysicalEdgeSegment p))).symm
    _=_ := Nat.card_sigma

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `segment_coordinates` -/

section

/-! # Literal whole-segment coordinates and exact original length units

The selected path is constructed from the checked actual boundary-matching
path theorem. Its positions biject with every original typed dart in that
component. The exact physical-edge ledger gives length+1=2*edgeCount.
The start boundary is an original matched-boundary label, not an extra
unbounded component address. No compressed signed length fiber is claimed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance segmentCoordinateQuotientFintype
    {X : Type*} [Finite X] (r : Setoid X) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance segmentCoordinateCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

noncomputable def gramIntrinsicWholeSegmentPath {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) :
    (gramIntrinsicCoreDartGraph p).Walk b.val ((gramIntrinsicCoreBoundaryMatching p).val b).val :=
  Classical.choose (exists_gramIntrinsicCore_whole_segment_dart_path p b)

theorem gramIntrinsicWholeSegmentPath_properties {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) :
    (gramIntrinsicWholeSegmentPath p b).IsPath ∧
    0 < (gramIntrinsicWholeSegmentPath p b).length ∧
    (∀ i : ℕ,0 < i → i < (gramIntrinsicWholeSegmentPath p b).length →
      ((gramIntrinsicWholeSegmentPath p b).getVert i).fst∉gramIntrinsicCoreAttachments p) ∧
    ∀ z : GramIntrinsicCoreDart p,z∈(gramIntrinsicWholeSegmentPath p b).support ↔
      (gramIntrinsicCoreDartGraph p).Reachable b.val z :=
  Classical.choose_spec (exists_gramIntrinsicCore_whole_segment_dart_path p b)

noncomputable def gramIntrinsicWholeSegmentDartAt {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p)
    (i : Fin ((gramIntrinsicWholeSegmentPath p b).length+1)) :
    GramIntrinsicSegmentOriginalDart p (gramIntrinsicCoreBoundarySegmentProjection p b) :=
  ⟨(gramIntrinsicWholeSegmentPath p b).getVert i.val,
    Quotient.sound (((gramIntrinsicWholeSegmentPath_properties p b).2.2.2 _).mp
      ((gramIntrinsicWholeSegmentPath p b).getVert_mem_support i.val)).symm⟩

theorem gramIntrinsicWholeSegmentDartAt_injective {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) :
    Function.Injective (gramIntrinsicWholeSegmentDartAt p b) := by
  intro i j hij
  apply Fin.ext
  exact (gramIntrinsicWholeSegmentPath_properties p b).1.getVert_injOn
    (show i.val≤(gramIntrinsicWholeSegmentPath p b).length from by omega)
    (show j.val≤(gramIntrinsicWholeSegmentPath p b).length from by omega)
    (congrArg Subtype.val hij)

theorem gramIntrinsicWholeSegmentDartAt_surjective {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) :
    Function.Surjective (gramIntrinsicWholeSegmentDartAt p b) := by
  rintro ⟨d,hd⟩
  have hr : (gramIntrinsicCoreDartGraph p).Reachable b.val d := (Quotient.exact hd).symm
  have hm := ((gramIntrinsicWholeSegmentPath_properties p b).2.2.2 d).mpr hr
  obtain ⟨i,hi,hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hm
  exact ⟨⟨i,by omega⟩,Subtype.ext hi⟩

/-- This is a true coordinate bijection of the ORIGINAL component, not
an independently supplied path reconstruction or component-cover premise. -/
noncomputable def gramIntrinsicWholeSegmentDartEquiv {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) :
    Fin ((gramIntrinsicWholeSegmentPath p b).length+1) ≃
      GramIntrinsicSegmentOriginalDart p (gramIntrinsicCoreBoundarySegmentProjection p b) :=
  Equiv.ofBijective (gramIntrinsicWholeSegmentDartAt p b)
    ⟨gramIntrinsicWholeSegmentDartAt_injective p b,gramIntrinsicWholeSegmentDartAt_surjective p b⟩

/-- One unit is one ORIGINAL physical core incidence. Literal dart paths
have two original orientations for each such incidence, including returns. -/
theorem gramIntrinsicWholeSegmentPath_length_add_one {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) :
    (gramIntrinsicWholeSegmentPath p b).length+1=
      2*Nat.card (GramIntrinsicSegmentPhysicalEdge p (gramIntrinsicCoreBoundarySegmentProjection p b)) := by
  have h := Nat.card_congr (gramIntrinsicWholeSegmentDartEquiv p b)
  rw [Nat.card_fin] at h
  exact h.trans (gramIntrinsicSegmentOriginalDart_card_eq_two_edges p _)

theorem gramIntrinsicWholeSegmentPhysicalEdge_card_pos {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) :
    0 < Nat.card (GramIntrinsicSegmentPhysicalEdge p (gramIntrinsicCoreBoundarySegmentProjection p b)) := by
  have h := gramIntrinsicWholeSegmentPath_length_add_one p b
  omega

/-- Positive odd dart-walk length is derived from the actual edge fiber,
without assuming alternating path parity or physical endpoint inequality. -/
theorem gramIntrinsicWholeSegmentPath_length_odd {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) :
    ∃ n : ℕ,(gramIntrinsicWholeSegmentPath p b).length=2*n+1 := by
  refine ⟨Nat.card (GramIntrinsicSegmentPhysicalEdge p
    (gramIntrinsicCoreBoundarySegmentProjection p b))-1,?_⟩
  have h := gramIntrinsicWholeSegmentPath_length_add_one p b
  have hp := gramIntrinsicWholeSegmentPhysicalEdge_card_pos p b
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end
