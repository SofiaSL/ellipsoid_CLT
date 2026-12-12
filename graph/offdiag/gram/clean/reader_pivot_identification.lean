import graph.offdiag.gram.clean.last_root_roundtrip
import graph.offdiag.gram.last.tagged
import graph.offdiag.gram.core.path_finite_weight
import graph.offdiag.gram.clean.pivot_rechart
import graph.offdiag.gram.marked.clean_boundary_pivot

/-!
# Reader pivot identification

This module collects the following parts, each in its own section:

- `last_reader`: A genuine independent last-rooted clean reader
- `reader_counterpart`: The independent clean reader's actual retained counterpart
- `reader_pivot_identification`: A genuine boundary pivot identifies an independently inserted unit
-/

/-! ## `last_reader` -/

section

/-! # A genuine independent last-rooted clean reader

The reader takes a proper old mate word, its genuine tagged root and one
Fin2 orientation. It computes the clean incidence boundary and new root,
constructs the actual generated minimum, and normalizes the resulting
true tag at last. There is no supplied output kernel or decoder oracle.
-/

open scoped Classical
set_option quotPrecheck false
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanReaderQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cleanReaderCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),
    GramIntrinsicBridgeCore (gramMinimalPattern W) v)
  (hc : (gramIntrinsicTaggedCorePort_original z).1 ∈ gramIntrinsicCoveredEdges (gramMinimalPattern W))
  (π : Equiv.Perm (Fin 2))

local notation "a" => (Subtype.mk (gramIntrinsicTaggedCorePort_original z) hc :
  GramCleanIncidencePort (gramMinimalPattern W))
local notation "B" => gramCleanIncidencePortBlock (gramMinimalPattern W) a
local notation "S" => gramSampleEndpointClass (gramMinimalPattern W) (a).val
local notation "A" => gramCleanIncidencePortBoundary (gramMinimalPattern W) a
local notation "Q" => gramCorePathInsertedPattern p W B S A π
local notation "U" => gramCorePathInsertedPairing p W B S A π
local notation "hBc" => hfull (Sum.inr (Sum.inl B))
local notation "hSc" => hfull (Sum.inl S)
local notation "znew" => gramCorePathTaggedPortEquiv p W B S A π hBc hSc z
local notation "i" => (gramIntrinsicTaggedCorePort_original znew).1
local notation "r" => gramSingletonRotation i

/-- The complete output is an actual minimal configuration and its
actual distinguished last tag, not merely a raw pairing candidate. -/
noncomputable def gramCanonicalCleanLastReader : GramActualTaggedLastRootConfiguration (n+2) :=
  let Y : GramMinimalConfiguration ((n+1)+2) :=
    gramMinimalConfigurationReindex (⟨Q,U,rfl⟩ : GramMinimalConfiguration ((n+1)+2))
      r (gramSingletonRotation_next i)
  ⟨Y,⟨(gramIntrinsicTaggedCorePortCyclicEquiv Q U r
    (gramSingletonRotation_next i)).symm znew,
    gramCleanRoot_pullback_last Q U i znew rfl⟩⟩

/-- The only new finite symbol is the orientation; both the two-gap
layout and last-root output rotation are computed from the old root. -/
theorem gramCanonicalCleanLastReader_raw :
    (gramCanonicalCleanLastReader p W z hfull hc π).1.2.val.val =
      gramRawPairingReindex
        (gramCanonicalCleanPortInsert p W a π)
        (gramSingletonRotation (gramCanonicalCleanPortEndpoint p W a π
          (gramIntrinsicTaggedCorePort_attachment z).val).1) := rfl

include hfull in
private theorem cleanReaderInserted_all_core :
    ∀v : GramIntrinsicDamagedVertex Q,GramIntrinsicBridgeCore Q v := by
  intro v
  obtain ⟨u,rfl⟩ := (gramCorePathGraphIso p W B S A π).toEquiv.surjective v
  cases u with
  | inl u =>
    exact (gramCorePathBridgeCore_old_iff p W B S A π hBc hSc u).mpr (hfull u)
  | inr j => exact gramCorePathBridgeCore_new p W B S A π hBc hSc j

/-- The independently decoded state stays genuinely all-core, so it
can be used as the next actual strip-reader state. -/
theorem gramCanonicalCleanLastReader_all_core :
    ∀v : GramIntrinsicDamagedVertex (gramCanonicalCleanLastReader p W z hfull hc π).1.1,
      GramIntrinsicBridgeCore (gramCanonicalCleanLastReader p W z hfull hc π).1.1 v := by
  intro v
  exact (gramIntrinsicBridgeCore_cyclic_iff Q r (gramSingletonRotation_next i) v).mpr
    (cleanReaderInserted_all_core p W z hfull hc π _)

/-- Actual deficit is unchanged by the clean reader and its computed
cyclic normalization. -/
theorem gramCanonicalCleanLastReader_deficit :
    gramDimensionDeficit (gramCanonicalCleanLastReader p W z hfull hc π).1.1 =
      gramDimensionDeficit (gramMinimalPattern W) := by
  change gramDimensionDeficit ((Q).cyclicReindex r) = _
  rw [gramDimensionDeficit_cyclicReindex]
  exact gramCorePathInsert_deficit p W B S A π

/-- Exact finite-label weight of the decoded original raw word; the
computed root rotation introduces no numerical correction. -/
theorem gramCanonicalCleanLastReader_weight (d m : ℕ) :
    gramGeneratedColorWeight (gramCanonicalCleanLastReader p W z hfull hc π).1.2.val.val d m =
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*gramGeneratedColorWeight W.val d m := by
  have hrot := gramMinimalColorWeight_reindex
    (⟨Q,U,rfl⟩ : GramMinimalConfiguration ((n+1)+2)) r (gramSingletonRotation_next i) d m
  simp only [gramMinimalColorWeight_eq_generated] at hrot
  change gramGeneratedColorWeight
      (gramRawPairingReindex (gramCorePathInsert (A).layout (A).side π W.val) r) d m =
        gramGeneratedColorWeight (gramCorePathInsert (A).layout (A).side π W.val) d m at hrot
  change gramGeneratedColorWeight
      (gramRawPairingReindex (gramCorePathInsert (A).layout (A).side π W.val) r) d m = _
  exact hrot.trans (gramCorePathGeneratedColorWeight p W B S A π d m)

/-- At a fixed genuine old word and root tag, the two orientation
symbols produce distinct actual raw outputs after computed normalization.
The output-root rotation itself is independent of the orientation. -/
theorem gramCanonicalCleanLastReader_orientation_injective :
    Function.Injective (fun σ : Equiv.Perm (Fin 2) =>
      (gramCanonicalCleanLastReader p W z hfull hc σ).1.2.val.val) := by
  intro σ τ h
  simp only [gramCanonicalCleanLastReader_raw] at h
  have hroot : gramCanonicalCleanPortEndpoint p W a σ
      (gramIntrinsicTaggedCorePort_attachment z).val =
      gramCanonicalCleanPortEndpoint p W a τ (gramIntrinsicTaggedCorePort_attachment z).val := rfl
  rw [hroot] at h
  have hh := congrArg (fun P : GramRawPairing ((n+1)+2) =>
    gramRawPairingReindex P (gramSingletonRotation
      (gramCanonicalCleanPortEndpoint p W a τ (gramIntrinsicTaggedCorePort_attachment z).val).1).symm) h
  have hraw : gramCanonicalCleanPortInsert p W a σ = gramCanonicalCleanPortInsert p W a τ := by
    simpa only [gramRawPairingReindex_symm] using hh
  exact (gramCanonicalCleanPortInsert_joint_recovery p p W W a a σ τ rfl rfl hraw).1

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `reader_counterpart` -/

section

/-! # The independent clean reader's actual retained counterpart

The two original attachment kinds have different forward endpoint maps,
but the literal retained counterpart always returns the old endpoint.
With an actual old last root, this computes the inverse output rotation.
No new rotation address or erased-layout premise is supplied.
-/

open scoped Classical
set_option quotPrecheck false
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance readerCounterpartQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance readerCounterpartCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
  (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
  (S : Quotient (gramMinimalPattern W).sample)
  (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))
  (hBc : GramIntrinsicBridgeCore (gramMinimalPattern W) (Sum.inr (Sum.inl B)))
  (hSc : GramIntrinsicBridgeCore (gramMinimalPattern W) (Sum.inl S))
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
local notation "Q" => gramCorePathInsertedPattern p W B S A π
local notation "N" => gramCorePathNewBlock p W B S A π
local notation "zn" => gramCorePathTaggedPortEquiv p W B S A π hBc hSc z

/-- The original tag's computed counterpart recovers its literal old
endpoint, whether that tag moves to a new edge or keeps the old image. -/
theorem gramCorePathTaggedPort_counterpart :
    GramSafeUnitErasure.originalRootCounterpart Q N zn=
      gramCorePathOldEndpoint A.layout (gramIntrinsicTaggedCorePort_original z) := by
  unfold GramSafeUnitErasure.originalRootCounterpart
  rw [gramCorePathTaggedPortEquiv_original,gramCorePathNewBlock_edges]
  split_ifs with h
  · exact (gramCorePathPortImage_counterpart_of_new_edge p W B S A π
      (gramIntrinsicTaggedCorePort_attachment z).val (gramIntrinsicTaggedCorePort_original z) h).symm
  · exact gramCorePathPortImage_old_of_not_new_edge p W B S A π
      (gramIntrinsicTaggedCorePort_attachment z).val (gramIntrinsicTaggedCorePort_original z) h
end

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),
    GramIntrinsicBridgeCore (gramMinimalPattern W) v)
  (hc : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
  (π : Equiv.Perm (Fin 2))
local notation "a" => (Subtype.mk (gramIntrinsicTaggedCorePort_original z) hc :
  GramCleanIncidencePort (gramMinimalPattern W))
local notation "B" => gramCleanIncidencePortBlock (gramMinimalPattern W) a
local notation "S" => gramSampleEndpointClass (gramMinimalPattern W) (a).val
local notation "A" => gramCleanIncidencePortBoundary (gramMinimalPattern W) a
local notation "Q" => gramCorePathInsertedPattern p W B S A π
local notation "U" => gramCorePathInsertedPairing p W B S A π
local notation "N" => gramCorePathNewBlock p W B S A π
local notation "hBc" => hfull (Sum.inr (Sum.inl B))
local notation "hSc" => hfull (Sum.inl S)
local notation "zn" => gramCorePathTaggedPortEquiv p W B S A π hBc hSc z
local notation "i" => (gramIntrinsicTaggedCorePort_original zn).1
local notation "r" => gramSingletonRotation i
local notation "X" => gramCanonicalCleanLastReader p W z hfull hc π

/-- The independently inserted unit is an actual intrinsic block of the
normalized output minimum, obtained by the true cyclic class equivalence. -/
noncomputable def gramCanonicalCleanLastReaderUnit : GramIntrinsicCleanBlocks (X).1.1 :=
  (gramIntrinsicCleanBlockCyclicEquiv Q r (gramSingletonRotation_next i)).symm N

/-- The retained-counterpart edge of an actual old-last input computes
precisely the inverse output rotation. -/
theorem gramCanonicalCleanLastReader_counterpart_rotation
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n) :
    gramSingletonRotation
      (GramSafeUnitErasure.originalRootCounterpart (X).1.1
        (gramCanonicalCleanLastReaderUnit p W z hfull hc π) (X).2.val).1=(r).symm := by
  let E:=gramIntrinsicTaggedCorePortCyclicEquiv Q U r (gramSingletonRotation_next i)
  have h:=GramSafeUnitErasure.originalRootCounterpart_cyclic Q U N r
    (gramSingletonRotation_next i) (E.symm zn)
  have he : E (E.symm zn)=zn:=E.apply_symm_apply zn
  have htarget : gramSampleEndpointCyclicEquiv r
      (GramSafeUnitErasure.originalRootCounterpart (X).1.1
        (gramCanonicalCleanLastReaderUnit p W z hfull hc π) (X).2.val)=
      gramCorePathOldEndpoint (A).layout (gramIntrinsicTaggedCorePort_original z) :=
    h.trans ((congrArg (GramSafeUnitErasure.originalRootCounterpart Q N) he).trans
      (gramCorePathTaggedPort_counterpart p W B S A π hBc hSc z))
  have hi : r (GramSafeUnitErasure.originalRootCounterpart (X).1.1
      (gramCanonicalCleanLastReaderUnit p W z hfull hc π) (X).2.val).1=Fin.last (n+2) := by
    have hh:=congrArg Prod.fst htarget
    change r _=FiniteDoubleGap.old (A).layout (gramIntrinsicTaggedCorePort_original z).1 at hh
    exact hh.trans ((congrArg (FiniteDoubleGap.old (A).layout) hzlast).trans
      (gramDoubleGap_old_last (A).layout))
  exact gramCleanRoot_rotation_eq_inverse r (gramSingletonRotation_next i) _ hi

/-- Undoing that computed counterpart chart recovers the unnormalized
inserted raw word, so literal old-slot restriction can recover the input. -/
theorem gramCanonicalCleanLastReader_counterpart_raw
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n) :
    gramRawPairingReindex (X).1.2.val.val
      (gramSingletonRotation
        (GramSafeUnitErasure.originalRootCounterpart (X).1.1
          (gramCanonicalCleanLastReaderUnit p W z hfull hc π) (X).2.val).1)=
      gramCanonicalCleanPortInsert p W a π := by
  rw [gramCanonicalCleanLastReader_counterpart_rotation p W z hfull hc π hzlast]
  exact gramRawPairingReindex_symm (gramCanonicalCleanPortInsert p W a π) r

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `reader_pivot_identification` -/

section

/-! # A genuine boundary pivot identifies an independently inserted unit

At a selected sample tag the new original edge identifies the inserted
clean block. At the retained block tag, the actual fresh sample has just
the retained block and the inserted block as neighbors. Thus any genuine
strengthened boundary pivot identifies that same unit and fresh sample.
This is local inverse geometry, not a supplied decoder or global cover.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance readerPivotQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance readerPivotCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

attribute [local irreducible] gramCorePathInsertedPattern

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))
variable (hBc : GramIntrinsicBridgeCore (gramMinimalPattern W) (Sum.inr (Sum.inl B)))
variable (hSc : GramIntrinsicBridgeCore (gramMinimalPattern W) (Sum.inl S))
local notation "old" => gramMinimalPattern W
local notation "new" => gramCorePathInsertedPattern p W B S A π
local notation "U" => gramCorePathInsertedPairing p W B S A π
local notation "N" => gramCorePathNewBlock p W B S A π
local notation "fresh" => gramCorePathNewSampleClass p W B S A π
local notation "OB" => gramCorePathOldBlock p W B S A π B
local notation "T" => gramCorePathTaggedPortEquiv p W B S A π hBc hSc

variable (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hsel : A.Selected (gramIntrinsicTaggedCorePort_original z))
  (B0 N0 : GramIntrinsicCleanBlocks (gramCorePathInsertedPattern p W B S A π))
  (S0 X0 : Quotient (gramCorePathInsertedPattern p W B S A π).sample)
  (hBN : B0≠N0) (hSX : S0≠X0)
  (hm : X0∈gramActiveSamples (gramCorePathInsertedPattern p W B S A π)
    (gramIntrinsicCleanBlockEdges (gramCorePathInsertedPattern p W B S A π) N0))

include hsel hBN hSX hm

/-- The strengthened actual boundary data distinguishes the true inserted
unit in both attachment kinds. It does not select an arbitrary inner edge. -/
theorem gramCorePathTaggedReader_pivot_unit_fresh
    (hdata :
      (gramCorePathDamagedVertexMap p W B S A π (gramIntrinsicTaggedCorePort_attachment z).val=(Sum.inl S0 : GramIntrinsicDamagedVertex new) ∧
        (gramCorePathPortImage p W B S A π (gramIntrinsicTaggedCorePort_attachment z).val (gramIntrinsicTaggedCorePort_original z)).1∈gramIntrinsicCleanBlockEdges new N0 ∧
        gramSampleEndpointClass new (gramCorePathPortImage p W B S A π (gramIntrinsicTaggedCorePort_attachment z).val (gramIntrinsicTaggedCorePort_original z))=S0) ∨
      (gramCorePathDamagedVertexMap p W B S A π (gramIntrinsicTaggedCorePort_attachment z).val=(Sum.inr (Sum.inl B0) : GramIntrinsicDamagedVertex new) ∧
        (gramCorePathPortImage p W B S A π (gramIntrinsicTaggedCorePort_attachment z).val (gramIntrinsicTaggedCorePort_original z)).1∈gramIntrinsicCleanBlockEdges new B0 ∧
        gramSampleEndpointClass new (gramCorePathPortImage p W B S A π (gramIntrinsicTaggedCorePort_attachment z).val (gramIntrinsicTaggedCorePort_original z))=X0)) :
    N0=N ∧ X0=fresh := by
  have hz := (gramIntrinsicCoreAttachmentPortsAt_mem_iff old
    (gramIntrinsicTaggedCorePort_attachment z) (gramIntrinsicTaggedCorePort_original z)).mp z.2.property
  rw [A.selected_class _ hsel,gramCorePathSelectedEndpoint_block p W B S A _ hsel] at hz
  rcases hz.2.2 with hs|hb
  · have htarget : gramCorePathDamagedVertexMap p W B S A π (gramIntrinsicTaggedCorePort_attachment z).val=
        Sum.inl (gramCorePathSampleClass p W B S A π S) := by
      rw [hs]
      rfl
    rcases hdata with hdata|hdata
    · have hPS : S0=gramCorePathSampleClass p W B S A π S := by
        exact Sum.inl.inj (hdata.1.symm.trans htarget)
      obtain ⟨j,hj⟩:=hsel
      have he : gramCorePathPortImage p W B S A π (gramIntrinsicTaggedCorePort_attachment z).val (gramIntrinsicTaggedCorePort_original z)=gramCorePathNewEndpoint A 0 j := by
        rw [←hj,
          gramCorePathPortImage_sample_selected p W B S A π _ hs]
      have hc : gramIntrinsicDamagedBlockOfEdge new (gramCorePathPortImage p W B S A π (gramIntrinsicTaggedCorePort_attachment z).val (gramIntrinsicTaggedCorePort_original z)).1=
          Sum.inl N := by
        rw [he]
        exact gramCorePathNewEndpoint_block p W B S A π j
      have hPN : N0=N := by
        have hp := gramIntrinsicDamagedBlock_mem_unique new U
          (gramCorePathPortImage p W B S A π (gramIntrinsicTaggedCorePort_attachment z).val (gramIntrinsicTaggedCorePort_original z)).1
          (gramIntrinsicDamagedBlockOfEdge new (gramCorePathPortImage p W B S A π (gramIntrinsicTaggedCorePort_attachment z).val (gramIntrinsicTaggedCorePort_original z)).1)
          (Sum.inl N0) (gramIntrinsicDamagedBlockOfEdge_mem new _) hdata.2.1
        exact Sum.inl.inj (hp.symm.trans hc)
      refine ⟨hPN,?_⟩
      rcases gramCorePathSampleClass_cases p W B S A π X0 with ⟨D,hD⟩|hD
      · have hmem : gramCorePathSampleClass p W B S A π D∈
            gramIntrinsicDamagedBlockSamples new (Sum.inl N) := by
          rw [←hPN,←hD]
          exact hm
        have hDS := (gramCorePathNewBlockSamples_old_iff p W B S A π D).mp hmem
        have hPX : X0=gramCorePathSampleClass p W B S A π S :=
          hD.trans (congrArg (gramCorePathSampleClass p W B S A π) hDS)
        exact False.elim (hSX (hPS.trans hPX.symm))
      · exact hD
    · have h:=hdata.1.symm.trans htarget
      cases h
  · have htarget : gramCorePathDamagedVertexMap p W B S A π (gramIntrinsicTaggedCorePort_attachment z).val=Sum.inr (Sum.inl OB) := by
      rw [hb]
      rfl
    rcases hdata with hdata|hdata
    · have h:=hdata.1.symm.trans htarget
      cases h
    · have hPB : B0=OB := by
        exact Sum.inl.inj (Sum.inr.inj (hdata.1.symm.trans htarget))
      have he : gramCorePathPortImage p W B S A π (gramIntrinsicTaggedCorePort_attachment z).val (gramIntrinsicTaggedCorePort_original z)=
          gramCorePathOldEndpoint A.layout (gramIntrinsicTaggedCorePort_original z) := by
        apply gramCorePathPortImage_unselected
        rintro ⟨h,_⟩
        have hh:=hb.symm.trans h
        cases hh
      have hPX : X0=fresh := by
        have h:=hdata.2.2
        rw [he,gramCorePathOldEndpoint_sample,ite_eq_left hsel] at h
        exact h.symm
      refine ⟨?_,hPX⟩
      rcases gramCorePathBlock_cases p W B S A π N0 with ⟨D,hD⟩|hD
      · have hAdj : (gramIntrinsicDamagedGraph new).Adj (Sum.inl fresh)
            (gramCorePathDamagedVertexMap p W B S A π (Sum.inr (Sum.inl D))) := by
          change fresh∈gramActiveSamples new (gramIntrinsicCleanBlockEdges new
            (gramCorePathOldBlock p W B S A π D))
          rw [←hPX,←hD]
          exact hm
        have hDB : D=B := Sum.inl.inj (Sum.inr.inj
          ((gramCorePathFresh_old_adj_iff p W B S A π (Sum.inr (Sum.inl D))).mp hAdj))
        have hPN : N0=OB:=hD.trans (congrArg (gramCorePathOldBlock p W B S A π) hDB)
        exact False.elim (hBN (hPB.trans hPN.symm))
      · exact hD

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
