import graph.offdiag.gram.cyclic.permutation_uniqueness
import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.cyclic.unit_chart
import graph.offdiag.gram.clean.pivot_rechart

/-!
# Last root roundtrip

This module collects the following parts, each in its own section:

- `root_rotation_recovery`: Last-root normalization without a rotation record
- `rooted_rechart`: A genuine clean chart retained at the actual marked root
- `last_root_roundtrip`: Actual last-rooted clean-strip primitive roundtrip
-/

/-! ## `root_rotation_recovery` -/

section

/-! # Last-root normalization without a rotation record

The output root's literal edge computes the single normalizing rotation.
If an actual chart sends that edge to the original last root, successor
commutation identifies this computed rotation with the chart inverse.
Thus literal raw reconstruction needs no additional cyclic address.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- The actual pullback of a tag rooted at i is literally last-rooted.
The endpoint side and S/B attachment tag are retained by the full cyclic
tag equivalence. -/
theorem gramCleanRoot_pullback_last {n : ℕ} (p : GramWickPattern (n+2))
    (W : GramPatternPairing p) (i : Fin (n+2)) (z : GramIntrinsicTaggedCorePort p)
    (hi : (gramIntrinsicTaggedCorePort_original z).1 = i) :
    (gramIntrinsicTaggedCorePort_original
      ((gramIntrinsicTaggedCorePortCyclicEquiv p W (gramSingletonRotation i)
        (gramSingletonRotation_next i)).symm z)).1 = Fin.last (n+1) := by
  let E := gramIntrinsicTaggedCorePortCyclicEquiv p W (gramSingletonRotation i)
    (gramSingletonRotation_next i)
  have h := congrArg Prod.fst
    (gramIntrinsicTaggedCorePortCyclicEquiv_original p W (gramSingletonRotation i)
      (gramSingletonRotation_next i) (E.symm z))
  change (gramIntrinsicTaggedCorePort_original (E (E.symm z))).1 =
    gramSingletonRotation i (gramIntrinsicTaggedCorePort_original (E.symm z)).1 at h
  rw [Equiv.apply_symm_apply,hi] at h
  apply (gramSingletonRotation i).injective
  exact h.symm.trans (gramSingletonRotation_last i).symm

/-- A chart with the true root image has its inverse rotation completely
determined by that computed output root. -/
theorem gramCleanRoot_rotation_eq_inverse {n : ℕ}
    (e : Equiv.Perm (Fin (n+2))) (he : ∀j,e (nextIndex j) = nextIndex (e j))
    (i : Fin (n+2)) (hi : e i = Fin.last (n+1)) :
    gramSingletonRotation i = e.symm := by
  apply gramNextCommutingPerm_eq_of_apply_eq
    (gramSingletonRotation i) e.symm (gramSingletonRotation_next i)
    (gramReindex_symm_next e he) (Fin.last (n+1))
  apply e.injective
  rw [gramSingletonRotation_last,hi,Equiv.apply_symm_apply]

/-- Full raw reconstruction followed by computed last-root normalization
recovers the original raw word. No rotation index is added to the code. -/
theorem gramCleanRoot_raw_rotation_recovery {n : ℕ} (P Q : GramRawPairing (n+2))
    (e : Equiv.Perm (Fin (n+2))) (he : ∀j,e (nextIndex j) = nextIndex (e j))
    (i : Fin (n+2)) (hi : e i = Fin.last (n+1))
    (hraw : Q = gramRawPairingReindex P e) :
    gramRawPairingReindex Q (gramSingletonRotation i) = P := by
  rw [hraw,gramCleanRoot_rotation_eq_inverse e he i hi,gramRawPairingReindex_symm]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `rooted_rechart` -/

section

/-! # A genuine clean chart retained at the actual marked root

The original tag determines its retained endpoint. An arbitrary genuine
safe chart proves that endpoint belongs to the retained clean block;
recharting then uses this literal edge as last. No original retained-edge
address, old-clean premise or root-fiber oracle is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance rootedRechartQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance rootedRechartCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

namespace GramCleanLongStripPivot
variable {k : ℕ} {p : GramWickPattern (k+2)} {C : GramIntrinsicCoreSegmentClass p}
  (P : GramCleanLongStripPivot p C) (W : GramPatternPairing p)
  (hmin : gramMinimalPattern W = p)
  (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
  (R : GramCyclicUnitChart p P.N P.X)

local notation "L" => R.layout
local notation "q" => R.rotatedPattern
local notation "V" => R.rotatedPairing W
local notation "hm" => R.rotatedPairing_minimal W hmin
local notation "B'" => R.rotatedOther P.B
local notation "N'" => R.rotatedBlock
local notation "hn" => R.rotatedOther_ne P.B P.block_ne
local notation "X'" => R.rotatedSample
local notation "hnb" => R.rotatedNeighbors P.B P.full_neighbors
local notation "hN" => R.edges_eq
local notation "A" => R.boundary
local notation "hr" => P.retained_inactive_at W hmin R
local notation "hf" => P.erased_all_core_at W hmin R hfull
local notation "root" => GramMateEndpointPair.sampleClass
  (GramSafeUnitErasure.retainedPair L q V hm B' N' hn X' hnb hN A)
local notation "hBc" => hf (Sum.inr (Sum.inl (P.oldBlock_at W hmin R)))
local notation "hSc" => hf (Sum.inl root)

/-- Exact attachment-dependent old-to-original tags at any genuine safe
cyclic chart of the same actual pivot. -/
noncomputable def taggedPortEquiv_at :
    GramIntrinsicTaggedCorePort (R.erasedPattern W) ≃ GramIntrinsicTaggedCorePort p :=
  (GramSafeUnitErasure.forwardTaggedPortEquiv L q V hm B' N' hn X' hnb hN A hr hBc hSc).trans
    (gramIntrinsicTaggedCorePortCyclicEquiv p W R.rotation
      (gramSingletonRotation_next R.retained))

/-- The actual unit-edge or fresh-sample root test survives the literal
cyclic chart; neither input is a chosen endpoint-fiber representation. -/
theorem root_condition_at (z : GramIntrinsicTaggedCorePort p)
    (hz : (gramIntrinsicTaggedCorePort_original z).1 ∈ gramIntrinsicCleanBlockEdges p P.N ∨
      gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z) = P.X) :
    let z' := (gramIntrinsicTaggedCorePortCyclicEquiv p W R.rotation
      (gramSingletonRotation_next R.retained)).symm z
    (gramIntrinsicTaggedCorePort_original z').1 ∈ gramIntrinsicCleanBlockEdges q N' ∨
      gramSampleEndpointClass q (gramIntrinsicTaggedCorePort_original z') = X' := by
  let E := gramIntrinsicTaggedCorePortCyclicEquiv p W R.rotation
    (gramSingletonRotation_next R.retained)
  let z' := E.symm z
  have he : gramSampleEndpointCyclicEquiv R.rotation
      (gramIntrinsicTaggedCorePort_original z') = gramIntrinsicTaggedCorePort_original z := by
    have h := gramIntrinsicTaggedCorePortCyclicEquiv_original p W R.rotation
      (gramSingletonRotation_next R.retained) z'
    exact h.symm.trans (congrArg gramIntrinsicTaggedCorePort_original (E.apply_symm_apply z))
  rcases hz with hu|hx
  · left
    apply (gramIntrinsicCleanBlock_cyclicPullback_edge_mem p R.rotation
      (gramSingletonRotation_next R.retained) P.N _).mpr
    change R.rotation (gramIntrinsicTaggedCorePort_original z').1 ∈ gramIntrinsicCleanBlockEdges p P.N
    have he' : R.rotation (gramIntrinsicTaggedCorePort_original z').1 =
        (gramIntrinsicTaggedCorePort_original z).1 := congrArg Prod.fst he
    exact he'.symm ▸ hu
  · right
    apply (p.cyclicSampleEquiv R.rotation).injective
    calc
      p.cyclicSampleEquiv R.rotation
          (gramSampleEndpointClass q (gramIntrinsicTaggedCorePort_original z')) =
          gramSampleEndpointClass p
            (gramSampleEndpointCyclicEquiv R.rotation (gramIntrinsicTaggedCorePort_original z')) :=
        gramSampleEndpointClass_cyclic p R.rotation (gramSingletonRotation_next R.retained) _
      _ = gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z) :=
        congrArg (gramSampleEndpointClass p) he
      _ = P.X := hx
      _ = p.cyclicSampleEquiv R.rotation X' := (Equiv.apply_symm_apply _ _).symm

/-- The old image of the inverse root equals the endpoint computed
directly from the ORIGINAL tag, independently of this chart. -/
theorem root_counterpart_at (z : GramIntrinsicTaggedCorePort p)
    (hz : (gramIntrinsicTaggedCorePort_original z).1 ∈ gramIntrinsicCleanBlockEdges p P.N ∨
      gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z) = P.X) :
    gramSampleEndpointCyclicEquiv R.rotation
      (gramCorePathOldEndpoint L (gramIntrinsicTaggedCorePort_original
        ((P.taggedPortEquiv_at W hmin hfull R).symm z))) =
      GramSafeUnitErasure.originalRootCounterpart p P.N z := by
  let E := gramIntrinsicTaggedCorePortCyclicEquiv p W R.rotation
    (gramSingletonRotation_next R.retained)
  let z' := E.symm z
  have hz' := P.root_condition_at W R z hz
  have hlocal := GramSafeUnitErasure.inverse_root_counterpart L q V hm B' N' hn X' hnb hN A
    hr hBc hSc z' hz'
  have hcyclic := GramSafeUnitErasure.originalRootCounterpart_cyclic p W P.N R.rotation
    (gramSingletonRotation_next R.retained) z'
  have ht : E z' = z := E.apply_symm_apply z
  exact (congrArg (gramSampleEndpointCyclicEquiv R.rotation) hlocal).trans
    (hcyclic.trans (congrArg (GramSafeUnitErasure.originalRootCounterpart p P.N) ht))

include W hmin hfull R in
/-- The computed original counterpart belongs to the retained block,
so it is a valid retained edge for a new actual chart. -/
theorem root_counterpart_mem_at (z : GramIntrinsicTaggedCorePort p)
    (hz : (gramIntrinsicTaggedCorePort_original z).1 ∈ gramIntrinsicCleanBlockEdges p P.N ∨
      gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z) = P.X) :
    (GramSafeUnitErasure.originalRootCounterpart p P.N z).1 ∈ gramIntrinsicCleanBlockEdges p P.B := by
  let E := gramIntrinsicTaggedCorePortCyclicEquiv p W R.rotation
    (gramSingletonRotation_next R.retained)
  let z' := E.symm z
  have hz' := P.root_condition_at W R z hz
  have hm' := GramSafeUnitErasure.originalRootCounterpart_mem L q V hm B' N' hn X' hnb hN A
    hr hBc hSc z' hz'
  have hmemGlobal := (gramIntrinsicCleanBlock_cyclicPullback_edge_mem p R.rotation
    (gramSingletonRotation_next R.retained) P.B _).mp hm'
  have hc := GramSafeUnitErasure.originalRootCounterpart_cyclic p W P.N R.rotation
    (gramSingletonRotation_next R.retained) z'
  have ht : E z' = z := E.apply_symm_apply z
  have hh := congrArg Prod.fst
    (hc.trans (congrArg (GramSafeUnitErasure.originalRootCounterpart p P.N) ht))
  exact hh ▸ hmemGlobal

/-- The real root computes the retained original edge; all additional
arguments below only prove that this computed chart is valid. -/
noncomputable def rootChart (z : GramIntrinsicTaggedCorePort p)
    (hz : (gramIntrinsicTaggedCorePort_original z).1 ∈ gramIntrinsicCleanBlockEdges p P.N ∨
      gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z) = P.X) :
    GramCyclicUnitChart p P.N P.X := by
  have hX : P.X ∈ gramActiveSamples p (gramIntrinsicCleanBlockEdges p P.N) := by
    have h := P.middle_adj
    change (gramIntrinsicDamagedGraph p).Adj P.n.val P.x.val at h
    rw [P.block_unit,P.sample_fresh] at h
    exact h
  apply GramCyclicUnitChart.ofRetained p P.N P.X P.unit_card hX
    (GramSafeUnitErasure.originalRootCounterpart p P.N z).1
  intro h
  exact (Finset.disjoint_left.mp (gramIntrinsicCleanBlockEdges_disjoint p P.B P.N P.block_ne))
    (P.root_counterpart_mem_at W hmin hfull P.chart z hz) h

@[simp] theorem rootChart_retained (z : GramIntrinsicTaggedCorePort p)
    (hz : (gramIntrinsicTaggedCorePort_original z).1 ∈ gramIntrinsicCleanBlockEdges p P.N ∨
      gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z) = P.X) :
    (P.rootChart W hmin hfull z hz).retained =
      (GramSafeUnitErasure.originalRootCounterpart p P.N z).1 := rfl

end GramCleanLongStripPivot
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_root_roundtrip` -/

section

/-! # Actual last-rooted clean-strip primitive roundtrip

A real marked root selects its retained counterpart chart. The proper
restricted old word has its true inverse tag literally at last. The
independent reader computes the sorted boundary and output root from that
old word/tag plus Fin2 orientation, then performs the computed last-root
rotation. Every original raw mate is recovered. No global multi-strip
family equivalence or coefficient identity is asserted here.
-/

open scoped Classical
set_option quotPrecheck false
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance lastCleanRootQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance lastCleanRootCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- The reader computes the new original root endpoint using only the
proper old word, its genuine root attachment and retained root port. -/
noncomputable def gramCanonicalCleanPortEndpoint {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (a : GramCleanIncidencePort (gramMinimalPattern W))
    (π : Equiv.Perm (Fin 2)) (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    GramSampleEndpoint (k+2) :=
  gramCorePathPortImage p W (gramCleanIncidencePortBlock (gramMinimalPattern W) a)
    (gramSampleEndpointClass (gramMinimalPattern W) a.val)
    (gramCleanIncidencePortBoundary (gramMinimalPattern W) a) π u a.val

/-- Any genuine selected old fiber gives exactly the same computed
root endpoint; layout and side are not supplied reader metadata. -/
theorem gramCanonicalCleanPortEndpoint_eq_boundary {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (a : GramCleanIncidencePort (gramMinimalPattern W))
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W)) (S : Quotient (gramMinimalPattern W).sample)
    (A : GramCorePathBoundary (gramMinimalPattern W) B S)
    (ha : a.val.1 ∈ gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B)
    (hs : gramSampleEndpointClass (gramMinimalPattern W) a.val = S)
    (π : Equiv.Perm (Fin 2)) (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) :
    gramCanonicalCleanPortEndpoint p W a π u = gramCorePathPortImage p W B S A π u a.val := by
  have hb : gramCleanIncidencePortBlock (gramMinimalPattern W) a = B := by
    by_contra hn
    exact (Finset.disjoint_left.mp (gramIntrinsicCleanBlockEdges_disjoint (gramMinimalPattern W)
      (gramCleanIncidencePortBlock (gramMinimalPattern W) a) B hn))
      (gramCleanIncidencePortBlock_mem _ a) ha
  subst B
  subst S
  have hA := (gramCleanIncidencePortBoundary (gramMinimalPattern W) a).unique A
  unfold gramCanonicalCleanPortEndpoint
  rw [hA]

namespace GramCleanLongStripPivot
variable {n : ℕ} {p : GramWickPattern ((n+1)+2)} {C : GramIntrinsicCoreSegmentClass p}
  (P : GramCleanLongStripPivot p C) (W : GramPatternPairing p)
  (hmin : gramMinimalPattern W = p)
  (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
  (z : GramIntrinsicTaggedCorePort p)
  (hz : (gramIntrinsicTaggedCorePort_original z).1 ∈ gramIntrinsicCleanBlockEdges p P.N ∨
    gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z) = P.X)

local notation "R" => P.rootChart W hmin hfull z hz
local notation "L" => (R).layout
local notation "q" => (R).rotatedPattern
local notation "V" => (R).rotatedPairing W
local notation "hm" => (R).rotatedPairing_minimal W hmin
local notation "B'" => (R).rotatedOther P.B
local notation "N'" => (R).rotatedBlock
local notation "hn" => (R).rotatedOther_ne P.B P.block_ne
local notation "X'" => (R).rotatedSample
local notation "hnb" => (R).rotatedNeighbors P.B P.full_neighbors
local notation "hN" => (R).edges_eq
local notation "A" => (R).boundary
local notation "hr" => P.retained_inactive_at W hmin R
local notation "hf" => P.erased_all_core_at W hmin R hfull
local notation "root" => GramMateEndpointPair.sampleClass
  (GramSafeUnitErasure.retainedPair L q V hm B' N' hn X' hnb hN A)
local notation "hBc" => hf (Sum.inr (Sum.inl (P.oldBlock_at W hmin R)))
local notation "hSc" => hf (Sum.inl root)
local notation "D" => GramSafeUnitErasure.oldBoundary L q V hm B' N' hn X' hnb hN A hr
local notation "Qold" => gramCorePathRestrictedOldEnvelope L q
local notation "Vold" => gramCorePathRestrictedOldEnvelopePairing L q V N' hN
local notation "E" => gramIntrinsicTaggedCorePortCyclicEquiv p W (R).rotation
  (gramSingletonRotation_next (R).retained)
local notation "zrot" => (E).symm z
local notation "y" => (P.taggedPortEquiv_at W hmin hfull R).symm z

/-- The actual inverse old root needs no renormalization or address:
the retained counterpart chart makes its literal edge old-last. -/
theorem inverse_root_last :
    (gramIntrinsicTaggedCorePort_original y).1 = Fin.last n := by
  apply gramCleanRoot_old_last_of_retained L (R).retained
  have h := congrArg Prod.fst (P.root_counterpart_at W hmin hfull R z hz)
  change (R).rotation (FiniteDoubleGap.old L (gramIntrinsicTaggedCorePort_original y).1) =
    (GramSafeUnitErasure.originalRootCounterpart p P.N z).1 at h
  exact h.trans (P.rootChart_retained W hmin hfull z hz).symm

/-- The root port is the ORIGINAL inverse tag, with membership derived
from the actual unit/fresh test, not a chosen endpoint-zero selector. -/
noncomputable def lastRootPort :
    GramCleanIncidencePort (gramMinimalPattern ((R).erasedPairing W)) :=
  GramSafeUnitErasure.inverseRootPort L q V hm B' N' hn X' hnb hN A hr hBc hSc zrot
    (P.root_condition_at W R z hz)

@[simp] theorem lastRootPort_val :
    (P.lastRootPort W hmin hfull z hz).val = gramIntrinsicTaggedCorePort_original y := rfl

private theorem lastRootPort_selected : (D).Selected (P.lastRootPort W hmin hfull z hz).val :=
  GramSafeUnitErasure.inverse_root_selected L q V hm B' N' hn X' hnb hN A hr hBc hSc zrot
    (P.root_condition_at W R z hz)

/-- The actual forward original endpoint formula, retaining the S/B
tag branch through the reconstructed-pattern cast and cyclic chart. -/
private theorem lastRootPort_target :
    gramIntrinsicTaggedCorePort_original z =
      gramSampleEndpointCyclicEquiv (R).rotation
        (gramCorePathPortImage Qold Vold (P.oldBlock_at W hmin R) root D
          ((R).permutation W) (gramIntrinsicTaggedCorePort_attachment y).val
          (gramIntrinsicTaggedCorePort_original y)) := by
  have hlocal := GramSafeUnitErasure.forwardTaggedPort_original L q V hm B' N' hn X' hnb hN A
    hr hBc hSc
    ((GramSafeUnitErasure.forwardTaggedPortEquiv L q V hm B' N' hn X' hnb hN A
      hr hBc hSc).symm zrot)
  have he : gramIntrinsicTaggedCorePort_original zrot =
      gramCorePathPortImage Qold Vold (P.oldBlock_at W hmin R) root D
        ((R).permutation W) (gramIntrinsicTaggedCorePort_attachment y).val
        (gramIntrinsicTaggedCorePort_original y) := by
    exact (congrArg gramIntrinsicTaggedCorePort_original
      ((GramSafeUnitErasure.forwardTaggedPortEquiv L q V hm B' N' hn X' hnb hN A
        hr hBc hSc).apply_symm_apply zrot)).symm.trans hlocal
  have hcyclic := gramIntrinsicTaggedCorePortCyclicEquiv_original p W (R).rotation
    (gramSingletonRotation_next (R).retained) zrot
  have hzrot : E zrot = z := (E).apply_symm_apply z
  exact (congrArg gramIntrinsicTaggedCorePort_original hzrot).symm.trans
    (hcyclic.trans (congrArg (gramSampleEndpointCyclicEquiv (R).rotation) he))

/-- The independent one-step reader: the proper old word and genuine
old tag determine the port and output rotation, leaving only Fin2 as the
new strip symbol. It recovers ALL original raw mates. -/
theorem last_root_raw_roundtrip
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1 = Fin.last (n+2)) :
    W.val =
      gramRawPairingReindex
        (gramCanonicalCleanPortInsert ((R).erasedPattern W) ((R).erasedPairing W)
          (P.lastRootPort W hmin hfull z hz) ((R).permutation W))
        (gramSingletonRotation
          (gramCanonicalCleanPortEndpoint ((R).erasedPattern W) ((R).erasedPairing W)
            (P.lastRootPort W hmin hfull z hz) ((R).permutation W)
            (gramIntrinsicTaggedCorePort_attachment y).val).1) := by
  let a := P.lastRootPort W hmin hfull z hz
  have hselected : (D).Selected a.val := P.lastRootPort_selected W hmin hfull z hz
  obtain ⟨j,hj⟩ := hselected
  have ha : a.val.1 ∈ gramIntrinsicCleanBlockEdges (gramMinimalPattern ((R).erasedPairing W))
      (P.oldBlock_at W hmin R) := hj ▸ ((D).member j).1
  have hs : gramSampleEndpointClass (gramMinimalPattern ((R).erasedPairing W)) a.val = root :=
    hj ▸ ((D).member j).2
  have hport := gramCanonicalCleanPortEndpoint_eq_boundary
    ((R).erasedPattern W) ((R).erasedPairing W) a (P.oldBlock_at W hmin R) root D ha hs
    ((R).permutation W) (gramIntrinsicTaggedCorePort_attachment y).val
  have hraw := GramSafeUnitErasure.raw_forward_inverse_root L q V hm B' N' hn X' hnb hN A
    hr hBc hSc zrot (P.root_condition_at W R z hz)
  have hraw' : gramCanonicalCleanPortInsert ((R).erasedPattern W) ((R).erasedPairing W) a
      ((R).permutation W) = gramRawPairingReindex W.val (R).rotation := hraw.symm
  have htarget := P.lastRootPort_target W hmin hfull z hz
  have hi : (R).rotation
      (gramCanonicalCleanPortEndpoint ((R).erasedPattern W) ((R).erasedPairing W) a
        ((R).permutation W) (gramIntrinsicTaggedCorePort_attachment y).val).1 = Fin.last (n+2) := by
    rw [hport]
    exact (congrArg Prod.fst htarget).symm.trans hzlast
  exact (gramCleanRoot_raw_rotation_recovery W.val
    (gramCanonicalCleanPortInsert ((R).erasedPattern W) ((R).erasedPairing W) a ((R).permutation W))
    (R).rotation (gramSingletonRotation_next (R).retained) _ hi hraw').symm

end GramCleanLongStripPivot
end EllipsoidFitting.Graph.CompressedLiftGram

end
