import graph.offdiag.gram.clean.root_counterpart
import graph.offdiag.gram.clean.pivot_erasure

/-!
# Pivot rechart

This module collects the following parts, each in its own section:

- `inverse_root_port`: Actual inverse root ports at a safe clean-strip chart
- `pivot_rechart`: Recharting a genuine safe clean pivot at its actual root
-/

/-! ## `inverse_root_port` -/

section

/-! # Actual inverse root ports at a safe clean-strip chart

The true original root tag is pulled back through the complete
attachment-dependent tag equivalence. Its original endpoint, rather than
a newly chosen boundary index, supplies the canonical old insertion port.
The unit-edge or fresh-sample test is checked on the genuine target tag.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance inverseRootQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance inverseRootCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

namespace GramSafeUnitErasure
variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W = p)
  (B N : GramIntrinsicCleanBlocks p) (hne : B ≠ N) (X : Quotient p.sample)
  (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X) =
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
  (hN : gramIntrinsicCleanBlockEdges p N = {FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (A : GramCorePathBoundary p N X)
  (hroot : retainedSample L p W hmin B N hne X hneighbors hN A ∉
    gramActiveSamples p (gramIntrinsicCleanBlockEdges p B))
  (hBc : GramIntrinsicBridgeCore (gramCorePathRestrictedOldPattern L p W N hN)
    (.inr (.inl (oldBlock L p W hmin B N hne X hneighbors hN A hroot))))
  (hSc : GramIntrinsicBridgeCore (gramCorePathRestrictedOldPattern L p W N hN)
    (.inl (GramMateEndpointPair.sampleClass
      (retainedPair L p W hmin B N hne X hneighbors hN A))))

local notation "D" => oldBoundary L p W hmin B N hne X hneighbors hN A hroot
local notation "Q" => gramCorePathRestrictedOldEnvelope L p
local notation "V" => gramCorePathRestrictedOldEnvelopePairing L p W N hN
local notation "OB" => oldBlock L p W hmin B N hne X hneighbors hN A hroot
local notation "OS" => GramMateEndpointPair.sampleClass
  (retainedPair L p W hmin B N hne X hneighbors hN A)
local notation "π" => gramCorePathFreshPermutation L p W N hN X A

/-- Actual old-to-original tags, retaining the two distinct attachment
tags over a selected original endpoint. -/
noncomputable def forwardTaggedPortEquiv :
    GramIntrinsicTaggedCorePort (gramCorePathRestrictedOldPattern L p W N hN) ≃
      GramIntrinsicTaggedCorePort p :=
  (gramCorePathTaggedPortEquiv Q V OB OS D π hBc hSc).trans
    (reconstructedTaggedPortEquiv L p W hmin B N hne X hneighbors hN A hroot)

@[simp] theorem forwardTaggedPort_original
    (z : GramIntrinsicTaggedCorePort (gramCorePathRestrictedOldPattern L p W N hN)) :
    gramIntrinsicTaggedCorePort_original
      (forwardTaggedPortEquiv L p W hmin B N hne X hneighbors hN A hroot hBc hSc z) =
    gramCorePathPortImage Q V OB OS D π
      (gramIntrinsicTaggedCorePort_attachment z).val (gramIntrinsicTaggedCorePort_original z) := by
  change gramIntrinsicTaggedCorePort_original
    (reconstructedTaggedPortEquiv L p W hmin B N hne X hneighbors hN A hroot
      (gramCorePathTaggedPortEquiv Q V OB OS D π hBc hSc z)) = _
  exact (reconstructedTaggedPort_original L p W hmin B N hne X hneighbors hN A hroot
    (gramCorePathTaggedPortEquiv Q V OB OS D π hBc hSc z)).trans
      (gramCorePathTaggedPortEquiv_original Q V OB OS D π hBc hSc z)

/-- Either actual root-incidence geometry forces the pulled-back
original endpoint into the same computed old boundary. -/
theorem inverse_root_selected (z : GramIntrinsicTaggedCorePort p)
    (hz : (gramIntrinsicTaggedCorePort_original z).1 ∈ gramIntrinsicCleanBlockEdges p N ∨
      gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z) = X) :
    (D).Selected (gramIntrinsicTaggedCorePort_original
      ((forwardTaggedPortEquiv L p W hmin B N hne X hneighbors hN A hroot hBc hSc).symm z)) := by
  let E := forwardTaggedPortEquiv L p W hmin B N hne X hneighbors hN A hroot hBc hSc
  let y := E.symm z
  have he : gramIntrinsicTaggedCorePort_original z =
      gramCorePathPortImage Q V OB OS D π
        (gramIntrinsicTaggedCorePort_attachment y).val
        (gramIntrinsicTaggedCorePort_original y) := by
    have h := forwardTaggedPort_original L p W hmin B N hne X hneighbors hN A hroot hBc hSc y
    exact (congrArg gramIntrinsicTaggedCorePort_original (E.apply_symm_apply z)).symm.trans h
  rcases hz with hu|hf
  · apply oldBoundary_selected_of_image_unit L p W hmin B N hne X hneighbors hN A hroot
      (gramIntrinsicTaggedCorePort_attachment y).val (gramIntrinsicTaggedCorePort_original y)
    exact he ▸ hu
  · apply oldBoundary_selected_of_image_fresh L p W hmin B N hne X hneighbors hN A hroot
      (gramIntrinsicTaggedCorePort_attachment y).val (gramIntrinsicTaggedCorePort_original y)
    exact he ▸ hf

/-- The canonical old clean incidence is the actual inverse tag's port;
the proof of selection adds no address data to this construction. -/
noncomputable def inverseRootPort (z : GramIntrinsicTaggedCorePort p)
    (hz : (gramIntrinsicTaggedCorePort_original z).1 ∈ gramIntrinsicCleanBlockEdges p N ∨
      gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z) = X) :
    GramCleanIncidencePort (gramCorePathRestrictedOldPattern L p W N hN) :=
  selectedPort L p W hmin B N hne X hneighbors hN A hroot
    (gramIntrinsicTaggedCorePort_original
      ((forwardTaggedPortEquiv L p W hmin B N hne X hneighbors hN A hroot hBc hSc).symm z))
    (inverse_root_selected L p W hmin B N hne X hneighbors hN A hroot hBc hSc z hz)

@[simp] theorem inverseRootPort_val (z : GramIntrinsicTaggedCorePort p)
    (hz : (gramIntrinsicTaggedCorePort_original z).1 ∈ gramIntrinsicCleanBlockEdges p N ∨
      gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z) = X) :
    (inverseRootPort L p W hmin B N hne X hneighbors hN A hroot hBc hSc z hz).val =
      gramIntrinsicTaggedCorePort_original
        ((forwardTaggedPortEquiv L p W hmin B N hne X hneighbors hN A hroot hBc hSc).symm z) := rfl

include L p W hmin B N hne X hneighbors hN A hroot hBc hSc in
/-- The true root tag supplies an independent canonical primitive that
rebuilds the full original raw word with its actual orientation. -/
theorem raw_forward_inverse_root (z : GramIntrinsicTaggedCorePort p)
    (hz : (gramIntrinsicTaggedCorePort_original z).1 ∈ gramIntrinsicCleanBlockEdges p N ∨
      gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z) = X) :
    W.val = gramCanonicalCleanPortInsert Q V
      (inverseRootPort L p W hmin B N hne X hneighbors hN A hroot hBc hSc z hz) π :=
  raw_forward_selected L p W hmin B N hne X hneighbors hN A hroot _ _

/-- The actual original endpoint that must be retained as the chart's
last edge. This depends only on the genuine target root and unit support,
not on a boundary address or on a chosen inverse-tag proof. -/
noncomputable def originalRootCounterpart (z : GramIntrinsicTaggedCorePort p) :
    GramSampleEndpoint (k+2) :=
  if (gramIntrinsicTaggedCorePort_original z).1 ∈ gramIntrinsicCleanBlockEdges p N then
    gramOppositeEndpoint (gramCleanRootOtherEnd (gramIntrinsicTaggedCorePort_original z))
  else gramIntrinsicTaggedCorePort_original z

/-- The literal old endpoint image equals the counterpart computed
directly from the original target tag. -/
theorem inverse_root_counterpart (z : GramIntrinsicTaggedCorePort p)
    (_hz : (gramIntrinsicTaggedCorePort_original z).1 ∈ gramIntrinsicCleanBlockEdges p N ∨
      gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z) = X) :
    gramCorePathOldEndpoint L
      (gramIntrinsicTaggedCorePort_original
        ((forwardTaggedPortEquiv L p W hmin B N hne X hneighbors hN A hroot hBc hSc).symm z)) =
      originalRootCounterpart p N z := by
  let E := forwardTaggedPortEquiv L p W hmin B N hne X hneighbors hN A hroot hBc hSc
  let y := E.symm z
  have he : gramIntrinsicTaggedCorePort_original z =
      gramCorePathPortImage Q V OB OS D π
        (gramIntrinsicTaggedCorePort_attachment y).val
        (gramIntrinsicTaggedCorePort_original y) := by
    have h := forwardTaggedPort_original L p W hmin B N hne X hneighbors hN A hroot hBc hSc y
    exact (congrArg gramIntrinsicTaggedCorePort_original (E.apply_symm_apply z)).symm.trans h
  have hD : @GramCorePathBoundary.layout k (gramMinimalPattern V) OB OS D = L :=
    oldBoundary_layout L p W hmin B N hne X hneighbors hN A hroot
  have hset : ({FiniteDoubleGap.left (D).layout,FiniteDoubleGap.right (D).layout} : Finset _) =
      gramIntrinsicCleanBlockEdges p N :=
    (congrArg (fun K : FiniteDoubleGap.Layout k =>
      ({FiniteDoubleGap.left K,FiniteDoubleGap.right K} : Finset _)) hD).trans hN.symm
  have hOld := congrArg (fun K : FiniteDoubleGap.Layout k =>
    gramCorePathOldEndpoint K (gramIntrinsicTaggedCorePort_original y)) hD
  by_cases hu : (gramIntrinsicTaggedCorePort_original z).1 ∈ gramIntrinsicCleanBlockEdges p N
  · have hn : (gramCorePathPortImage Q V OB OS D π
        (gramIntrinsicTaggedCorePort_attachment y).val (gramIntrinsicTaggedCorePort_original y)).1 ∈
        ({FiniteDoubleGap.left (D).layout,FiniteDoubleGap.right (D).layout} : Finset _) :=
      hset.symm ▸ (he ▸ hu)
    have hc := gramCorePathPortImage_counterpart_of_new_edge Q V OB OS D π
      (gramIntrinsicTaggedCorePort_attachment y).val (gramIntrinsicTaggedCorePort_original y) hn
    unfold originalRootCounterpart
    rw [ite_eq_left hu]
    exact hOld.symm.trans (hc.trans (congrArg
      (fun a : GramSampleEndpoint (k+2) => gramOppositeEndpoint (gramCleanRootOtherEnd a)) he.symm))
  · have hn : (gramCorePathPortImage Q V OB OS D π
        (gramIntrinsicTaggedCorePort_attachment y).val (gramIntrinsicTaggedCorePort_original y)).1 ∉
        ({FiniteDoubleGap.left (D).layout,FiniteDoubleGap.right (D).layout} : Finset _) := by
      intro h
      exact hu (he.symm ▸ (hset ▸ h))
    have hc := gramCorePathPortImage_old_of_not_new_edge Q V OB OS D π
      (gramIntrinsicTaggedCorePort_attachment y).val (gramIntrinsicTaggedCorePort_original y) hn
    unfold originalRootCounterpart
    rw [ite_eq_right hu]
    exact hOld.symm.trans (hc.symm.trans he.symm)

include L W hmin hne hneighbors hN A hroot hBc hSc in
/-- The root's computed retained edge really lies in the old retained
block. It therefore supplies a valid original cyclic chart. -/
theorem originalRootCounterpart_mem (z : GramIntrinsicTaggedCorePort p)
    (hz : (gramIntrinsicTaggedCorePort_original z).1 ∈ gramIntrinsicCleanBlockEdges p N ∨
      gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z) = X) :
    (originalRootCounterpart p N z).1 ∈ gramIntrinsicCleanBlockEdges p B := by
  have hs := inverse_root_selected L p W hmin B N hne X hneighbors hN A hroot hBc hSc z hz
  obtain ⟨j,hj⟩ := hs
  have hm := retainedPair_endpoint_edge_mem L p W hmin B N hne X hneighbors hN A j
  change (gramCorePathOldEndpoint L ((D).endpoint j)).1 ∈ gramIntrinsicCleanBlockEdges p B at hm
  rw [hj] at hm
  have he := congrArg Prod.fst
    (inverse_root_counterpart L p W hmin B N hne X hneighbors hN A hroot hBc hSc z hz)
  exact he ▸ hm

/-- Rechart at the actual root counterpart, rather than recording an
arbitrary retained original edge at each strip step. -/
noncomputable def rootRetainedChart (z : GramIntrinsicTaggedCorePort p)
    (hz : (gramIntrinsicTaggedCorePort_original z).1 ∈ gramIntrinsicCleanBlockEdges p N ∨
      gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z) = X) :
    GramCyclicUnitChart p N X := by
  have hc : (gramIntrinsicCleanBlockEdges p N).card = 2 := by
    rw [hN]
    exact Finset.card_pair (FiniteDoubleGap.left_ne_right L)
  have hX : X ∈ gramActiveSamples p (gramIntrinsicCleanBlockEdges p N) := by
    have h := gramSampleEndpointClass_mem_active p _ (A.endpoint 0) (A.member 0).1
    exact (A.member 0).2 ▸ h
  apply GramCyclicUnitChart.ofRetained p N X hc hX (originalRootCounterpart p N z).1
  intro h
  exact (Finset.disjoint_left.mp (gramIntrinsicCleanBlockEdges_disjoint p B N hne))
    (originalRootCounterpart_mem L p W hmin B N hne X hneighbors hN A hroot hBc hSc z hz) h

@[simp] theorem rootRetainedChart_retained (z : GramIntrinsicTaggedCorePort p)
    (hz : (gramIntrinsicTaggedCorePort_original z).1 ∈ gramIntrinsicCleanBlockEdges p N ∨
      gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z) = X) :
    (rootRetainedChart L p W hmin B N hne X hneighbors hN A hroot hBc hSc z hz).retained =
      (originalRootCounterpart p N z).1 := rfl

end GramSafeUnitErasure
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `pivot_rechart` -/

section

/-! # Recharting a genuine safe clean pivot at its actual root

Every genuine cyclic chart of the same original two-edge unit has the
same actual no-fold geometry. Thus its restricted old minimum is clean
and all-core when the original is all-core. The chart may be chosen at
the computed retained root edge, rather than recorded as a free address.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance rechartQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance rechartCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- The retained counterpart computed from a real root tag is cyclically
natural; it does not depend on sorting a fresh double-gap chart. -/
theorem GramSafeUnitErasure.originalRootCounterpart_cyclic {k : ℕ}
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p)
    (N : GramIntrinsicCleanBlocks p) (e : Equiv.Perm (Fin (k+2)))
    (he : ∀i,e (OriginalEstimatesProof.nextIndex i) = OriginalEstimatesProof.nextIndex (e i))
    (z : GramIntrinsicTaggedCorePort (p.cyclicReindex e)) :
    gramSampleEndpointCyclicEquiv e
      (GramSafeUnitErasure.originalRootCounterpart (p.cyclicReindex e)
        ((gramIntrinsicCleanBlockCyclicEquiv p e he).symm N) z) =
      GramSafeUnitErasure.originalRootCounterpart p N
        (gramIntrinsicTaggedCorePortCyclicEquiv p W e he z) := by
  have hm := gramIntrinsicCleanBlock_cyclicPullback_edge_mem p e he N
    (gramIntrinsicTaggedCorePort_original z).1
  have horig := gramIntrinsicTaggedCorePortCyclicEquiv_original p W e he z
  by_cases h : (gramIntrinsicTaggedCorePort_original z).1 ∈
      gramIntrinsicCleanBlockEdges (p.cyclicReindex e)
        ((gramIntrinsicCleanBlockCyclicEquiv p e he).symm N)
  · have h' : (gramIntrinsicTaggedCorePort_original
        (gramIntrinsicTaggedCorePortCyclicEquiv p W e he z)).1 ∈ gramIntrinsicCleanBlockEdges p N := by
      rw [horig]
      exact hm.mp h
    simp only [GramSafeUnitErasure.originalRootCounterpart,ite_eq_left h,ite_eq_left h']
    rw [horig]
    exact gramCleanRootCounterpart_cyclic e he _
  · have h' : (gramIntrinsicTaggedCorePort_original
        (gramIntrinsicTaggedCorePortCyclicEquiv p W e he z)).1 ∉ gramIntrinsicCleanBlockEdges p N := by
      rw [horig]
      exact fun hh => h (hm.mpr hh)
    simp only [GramSafeUnitErasure.originalRootCounterpart,ite_eq_right h,ite_eq_right h']
    exact horig.symm

namespace GramCleanLongStripPivot
variable {k : ℕ} {p : GramWickPattern (k+2)} {C : GramIntrinsicCoreSegmentClass p}
  (P : GramCleanLongStripPivot p C) (W : GramPatternPairing p)
  (hmin : gramMinimalPattern W = p) (R : GramCyclicUnitChart p P.N P.X)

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

/-- The actual retained quotient sample is independent of which
retained original edge was used to form the cyclic chart. -/
theorem retained_inactive_at :
    GramSafeUnitErasure.retainedSample L q V hm B' N' hn X' hnb hN A ∉
      gramActiveSamples q (gramIntrinsicCleanBlockEdges q B') := by
  let T := (p.cyclicSampleEquiv R.rotation).symm P.S
  have htne : T ≠ X' := by
    intro h
    exact P.sample_ne ((p.cyclicSampleEquiv R.rotation).symm.injective h)
  have htmem : T ∈ gramActiveSamples q (gramIntrinsicCleanBlockEdges q N') := by
    have h := P.left_adj
    change (gramIntrinsicDamagedGraph p).Adj P.s.val P.n.val at h
    rw [P.sample_left,P.block_unit] at h
    exact gramIntrinsicCleanBlock_cyclicPullback_active p R.rotation
      (gramSingletonRotation_next R.retained) P.N P.S h
  have htinactive : T ∉ gramActiveSamples q (gramIntrinsicCleanBlockEdges q B') := by
    intro h
    have hh := (gramIntrinsicDamagedBlockCyclicEquiv_sample_mem p R.rotation
      (gramSingletonRotation_next R.retained) (.inl B') T).mp h
    apply P.no_fold
    change p.cyclicSampleEquiv R.rotation ((p.cyclicSampleEquiv R.rotation).symm P.S) ∈
      gramActiveSamples p (gramIntrinsicCleanBlockEdges p
        (gramIntrinsicCleanBlockCyclicEquiv p R.rotation
          (gramSingletonRotation_next R.retained)
          ((gramIntrinsicCleanBlockCyclicEquiv p R.rotation
            (gramSingletonRotation_next R.retained)).symm P.B))) at hh
    simpa only [Equiv.apply_symm_apply] using hh
  have he := GramSafeUnitErasure.other_N_sample_eq_retained L q V hm B' N' hn X' hnb hN A
    T htne htmem
  exact he ▸ htinactive

/-- The retained old block is genuinely intrinsic clean for this
recomputed root chart. -/
noncomputable def oldBlock_at : GramIntrinsicCleanBlocks (R.erasedPattern W) :=
  GramSafeUnitErasure.oldBlock L q V hm B' N' hn X' hnb hN A
    (P.retained_inactive_at W hmin R)

include hmin in
/-- Arbitrary genuine recharting preserves old all-core status; neither
old endpoint-core membership nor an old-clean premise is supplied. -/
theorem erased_all_core_at
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v) :
    ∀v : GramIntrinsicDamagedVertex (R.erasedPattern W),
      GramIntrinsicBridgeCore (R.erasedPattern W) v := by
  have hrot : ∀v : GramIntrinsicDamagedVertex q,GramIntrinsicBridgeCore q v := by
    intro v
    exact (gramIntrinsicBridgeCore_cyclic_iff p R.rotation
      (gramSingletonRotation_next R.retained) v).mpr (hfull _)
  have hforward : ∀v : GramIntrinsicDamagedVertex
      (GramSafeUnitErasure.forwardPattern L q V hm B' N' hn X' hnb hN A
        (P.retained_inactive_at W hmin R)),GramIntrinsicBridgeCore _ v := by
    rw [GramSafeUnitErasure.forwardPattern_eq]
    exact hrot
  exact gramCorePath_all_core_old_of_inserted
    (gramCorePathRestrictedOldEnvelope L q)
    (gramCorePathRestrictedOldEnvelopePairing L q V N' hN)
    (P.oldBlock_at W hmin R)
    (GramMateEndpointPair.sampleClass
      (GramSafeUnitErasure.retainedPair L q V hm B' N' hn X' hnb hN A))
    (GramSafeUnitErasure.oldBoundary L q V hm B' N' hn X' hnb hN A
      (P.retained_inactive_at W hmin R))
    (R.permutation W) hforward

end GramCleanLongStripPivot
end EllipsoidFitting.Graph.CompressedLiftGram

end
