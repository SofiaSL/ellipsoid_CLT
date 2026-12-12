import graph.offdiag.gram.actual.unit_erasure_weight
import graph.offdiag.gram.retained_coordinate_pair
import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.intrinsic.segment
import graph.offdiag.gram.core.path_old_coordinate_degrees

/-!
# Unit

This module collects the following parts, each in its own section:

- `unit_sample_labels`: Computable sample labels of a genuine clean-unit erasure
- `unit_old_clean`: Genuine old intrinsic cleanliness at a nonfolding clean-unit erasure
- `unit_long_strip`: Actual retained old cleanliness on a long original core strip
- `unit_boundary`: The actual aligned old clean boundary after a safe erasure
- `unit_forward_rebuild`: Full original raw and generated-pattern recovery at a safe pivot
-/

/-! ## `unit_sample_labels` -/

section

/-! # Computable sample labels of a genuine clean-unit erasure

The actual original raw rebuild and the proved mate-endpoint-pair kernel
provide this quotient. The definition uses quotient congruence rather
than rewriting quotient types, so its literal endpoint rules compute.
No intrinsic-clean status of the retained old block is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance safeUnitLabelsQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _

namespace GramSafeUnitErasure
variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
  (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
  (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
  (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (A : GramCorePathBoundary p N X)
include L p W hmin B N hne X hneighbors hN A

noncomputable abbrev retainedPair :
    GramMateEndpointPair (gramCorePathRestrictedOldRaw L p W N hN) :=
  GramAlignedErasure.pair L p W hmin B N hne X hneighbors hN A

private theorem sampleSetoid_eq_pair :
    p.sample=gramSampleSetoid
      (gramCorePathInsert (retainedPair L p W hmin B N hne X hneighbors hN A).layout
        (retainedPair L p W hmin B N hne X hneighbors hN A).side
        (gramCorePathFreshPermutation L p W N hN X A)
        (gramCorePathRestrictedOldRaw L p W N hN)) := by
  rw [GramAlignedErasure.pair_layout,GramAlignedErasure.pair_side]
  exact GramActualErasure.sample_eq_aligned_insert L p W hmin B N hne X hneighbors hN A

/-- The quotient is the actual generated sample quotient after literal
original raw erasure, with the original selected pair retained. -/
noncomputable def sampleEquiv :
    Quotient p.sample ≃ Quotient (gramCorePathRestrictedOldPattern L p W N hN).sample⊕Unit :=
  (Quotient.congrRight (Setoid.ext_iff.mp
    (sampleSetoid_eq_pair L p W hmin B N hne X hneighbors hN A))).trans
      ((retainedPair L p W hmin B N hne X hneighbors hN A).sampleQuotientEquiv
        (gramCorePathFreshPermutation L p W N hN X A))

@[simp] theorem sampleEquiv_mk (i : Fin (k+2)) :
    sampleEquiv L p W hmin B N hne X hneighbors hN A (Quotient.mk p.sample i)=
      (retainedPair L p W hmin B N hne X hneighbors hN A).sampleLabel i := rfl

/-- Every literal retained endpoint is sent to fresh exactly when it is
one of the two actual selected endpoints. -/
theorem sampleEquiv_old_endpoint (a : GramSampleEndpoint k) :
    sampleEquiv L p W hmin B N hne X hneighbors hN A
      (gramSampleEndpointClass p (gramCorePathOldEndpoint L a))=
      if (retainedPair L p W hmin B N hne X hneighbors hN A).Selected a then .inr () else
        .inl (gramSampleEndpointClass (gramCorePathRestrictedOldPattern L p W N hN) a) := by
  simp only [gramSampleEndpointClass_index,sampleEquiv_mk]
  change (retainedPair L p W hmin B N hne X hneighbors hN A).sampleLabel
      (gramSampleEndpointIndex (gramCorePathOldEndpoint L a))=
    if (retainedPair L p W hmin B N hne X hneighbors hN A).Selected a then .inr () else
      .inl (gramRawSampleEndpointClass (gramCorePathRestrictedOldRaw L p W N hN) a)
  rw [show gramCorePathOldEndpoint L a=(FiniteDoubleGap.old L a.1,a.2) from rfl]
  simpa only [retainedPair,GramAlignedErasure.pair_layout] using
    (retainedPair L p W hmin B N hne X hneighbors hN A).sampleLabel_old_endpoint a

noncomputable def sampleEmbedding :
    Quotient (gramCorePathRestrictedOldPattern L p W N hN).sample ↪ Quotient p.sample :=
  Function.Embedding.inl.trans
    (sampleEquiv L p W hmin B N hne X hneighbors hN A).symm.toEmbedding

@[simp] theorem sampleEquiv_embedding
    (S : Quotient (gramCorePathRestrictedOldPattern L p W N hN).sample) :
    sampleEquiv L p W hmin B N hne X hneighbors hN A
      (sampleEmbedding L p W hmin B N hne X hneighbors hN A S)=.inl S :=
  (sampleEquiv L p W hmin B N hne X hneighbors hN A).apply_symm_apply _

noncomputable def freshSample : Quotient p.sample :=
  (sampleEquiv L p W hmin B N hne X hneighbors hN A).symm (.inr ())

/-- The retained old root is a computed original sample class. It is
not an assumed clean sample, and can meet another retained block. -/
noncomputable def retainedSample : Quotient p.sample :=
  sampleEmbedding L p W hmin B N hne X hneighbors hN A
    (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass

theorem old_endpoint_sample (a : GramSampleEndpoint k) :
    gramSampleEndpointClass p (gramCorePathOldEndpoint L a)=
      if (retainedPair L p W hmin B N hne X hneighbors hN A).Selected a then
        freshSample L p W hmin B N hne X hneighbors hN A else
        sampleEmbedding L p W hmin B N hne X hneighbors hN A
          (gramSampleEndpointClass (gramCorePathRestrictedOldPattern L p W N hN) a) := by
  apply (sampleEquiv L p W hmin B N hne X hneighbors hN A).injective
  rw [sampleEquiv_old_endpoint]
  by_cases ha : (retainedPair L p W hmin B N hne X hneighbors hN A).Selected a
  · simp only [ite_eq_left ha]
    change Sum.inr ()=(sampleEquiv L p W hmin B N hne X hneighbors hN A)
      ((sampleEquiv L p W hmin B N hne X hneighbors hN A).symm (.inr ()))
    exact (Equiv.apply_symm_apply _ _).symm
  · simp only [ite_eq_right ha,sampleEquiv_embedding]

/-- The actual two erased edge endpoints have their proved old/fresh
labels in the computed erasure quotient. -/
theorem sampleEquiv_new_endpoint (j t : Fin 2) :
    sampleEquiv L p W hmin B N hne X hneighbors hN A
      (gramSampleEndpointClass p (FiniteDoubleGap.edgeEquiv L (.inr j),t))=
      if t=gramCorePathRetainedSide L p W N hN X A j then
        .inl (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass else .inr () := by
  simp only [gramSampleEndpointClass_index,sampleEquiv_mk]
  change (retainedPair L p W hmin B N hne X hneighbors hN A).sampleLabel
      (gramSampleEndpointIndex (FiniteDoubleGap.edgeEquiv L (.inr j),t))=
    (if t=gramCorePathRetainedSide L p W N hN X A j then
      Sum.inl (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass else Sum.inr () :
        Quotient (gramSampleSetoid (gramCorePathRestrictedOldRaw L p W N hN))⊕Unit)
  simpa only [retainedPair,GramAlignedErasure.pair_layout,GramAlignedErasure.pair_side] using
    (retainedPair L p W hmin B N hne X hneighbors hN A).sampleLabel_new_endpoint j t

theorem new_endpoint_sample_retained (j : Fin 2) :
    gramSampleEndpointClass p (FiniteDoubleGap.edgeEquiv L (.inr j),
      gramCorePathRetainedSide L p W N hN X A j)=
        retainedSample L p W hmin B N hne X hneighbors hN A := by
  apply (sampleEquiv L p W hmin B N hne X hneighbors hN A).injective
  rw [sampleEquiv_new_endpoint,ite_eq_left rfl]
  exact (sampleEquiv_embedding L p W hmin B N hne X hneighbors hN A _).symm

/-- The computed fresh class is exactly the ORIGINAL two-neighbor
sample X, not a chosen label or additional sample-kernel premise. -/
theorem freshSample_eq : freshSample L p W hmin B N hne X hneighbors hN A=X := by
  let E := sampleEquiv L p W hmin B N hne X hneighbors hN A
  let s := gramCorePathFreshBoundarySide L p W N hN X A (0 : Fin 2)
  have hn : s≠gramCorePathRetainedSide L p W N hN X A 0 := by
    change s≠gramCorePathSidePerm s 1
    intro h
    have hh : gramCorePathSidePerm s 0=gramCorePathSidePerm s 1 :=
      (gramCorePathSidePerm_zero s).trans h
    have hc : (0 : Fin 2)=1 := (gramCorePathSidePerm s).injective hh
    exact (by decide : (0 : Fin 2)≠1) hc
  have hs := gramCorePathFreshBoundarySide_sample L p W N hN X A (0 : Fin 2)
  have he := sampleEquiv_new_endpoint L p W hmin B N hne X hneighbors hN A (0 : Fin 2) s
  rw [ite_eq_right hn] at he
  apply E.injective
  calc
    E (freshSample L p W hmin B N hne X hneighbors hN A)=.inr () := E.apply_symm_apply _
    _=E (gramSampleEndpointClass p (FiniteDoubleGap.edgeEquiv L (.inr (0 : Fin 2)),s)) := he.symm
    _=E X := congrArg E hs

theorem retainedSample_ne_X : retainedSample L p W hmin B N hne X hneighbors hN A≠X := by
  let E := sampleEquiv L p W hmin B N hne X hneighbors hN A
  have hx : E X=.inr () :=
    (congrArg E (freshSample_eq L p W hmin B N hne X hneighbors hN A)).symm.trans
      (E.apply_symm_apply _)
  have hr : E (retainedSample L p W hmin B N hne X hneighbors hN A)=
      .inl (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass :=
    sampleEquiv_embedding L p W hmin B N hne X hneighbors hN A _
  intro h
  have hh := hr.symm.trans ((congrArg E h).trans hx)
  cases hh

theorem retainedSample_mem_N : retainedSample L p W hmin B N hne X hneighbors hN A∈
    gramActiveSamples p (gramIntrinsicCleanBlockEdges p N) := by
  have he : FiniteDoubleGap.edgeEquiv L (.inr (0 : Fin 2))∈gramIntrinsicCleanBlockEdges p N := by
    rw [FiniteDoubleGap.edgeEquiv_left,hN]
    exact Finset.mem_insert_self _ _
  have hm := gramSampleEndpointClass_mem_active p (gramIntrinsicCleanBlockEdges p N)
    (FiniteDoubleGap.edgeEquiv L (.inr (0 : Fin 2)),gramCorePathRetainedSide L p W N hN X A 0) he
  exact (new_endpoint_sample_retained L p W hmin B N hne X hneighbors hN A 0) ▸ hm

end GramSafeUnitErasure
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `unit_old_clean` -/

section

/-! # Genuine old intrinsic cleanliness at a nonfolding clean-unit erasure

Only the exact other-side sample inactivity is assumed here. It is the
local geometric no-fold condition, not an old-clean or kernel hypothesis.
The two selected original endpoint occurrences are the entire possible
old root fiber. Every other old fiber embeds into the original clean
block's degree-two fiber. Actual old Wick parity and generated support
connectivity then prove the retained declared pair intrinsically clean.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance safeOldCleanQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _

namespace GramSafeUnitErasure
variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
  (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
  (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
  (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (A : GramCorePathBoundary p N X)
include L p W hmin B N hne X hneighbors hN A

noncomputable def oldEdges : Finset (Fin k) :=
  Finset.univ.filter (fun e => FiniteDoubleGap.old L e∈gramIntrinsicCleanBlockEdges p B)

/-- The exact finite original endpoint fibers give degree at most two.
No full desired degree or old intrinsic-clean predicate is supplied. -/
theorem oldEdges_degree_le_two
    (hroot : retainedSample L p W hmin B N hne X hneighbors hN A∉
      gramActiveSamples p (gramIntrinsicCleanBlockEdges p B))
    (T : Quotient (gramCorePathRestrictedOldPattern L p W N hN).sample) :
    gramSampleDegree (gramCorePathRestrictedOldPattern L p W N hN)
      (oldEdges L p B) T ≤ 2 := by
  let q := gramCorePathRestrictedOldPattern L p W N hN
  let E := retainedPair L p W hmin B N hne X hneighbors hN A
  let F := oldEdges L p B
  let FO : Finset (GramSampleEndpoint k) := Finset.univ.filter
    (fun a => a.1∈F ∧ gramSampleEndpointClass q a=T)
  have hFO : FO.card=gramSampleDegree q F T := gramSampleEndpointFiber_card q F T
  rw [←hFO]
  by_cases hT : T=E.sampleClass
  · have hsub : FO⊆Finset.univ.image E.endpoint := by
      intro a ha
      have ha' := (Finset.mem_filter.mp ha).2
      have hsel : E.Selected a := by
        by_contra hn
        have hs := old_endpoint_sample L p W hmin B N hne X hneighbors hN A a
        rw [ite_eq_right hn] at hs
        have hclass : gramSampleEndpointClass p (gramCorePathOldEndpoint L a)=
            retainedSample L p W hmin B N hne X hneighbors hN A :=
          hs.trans (congrArg (sampleEmbedding L p W hmin B N hne X hneighbors hN A)
            (ha'.2.trans hT))
        have he : FiniteDoubleGap.old L a.1∈gramIntrinsicCleanBlockEdges p B :=
          (Finset.mem_filter.mp ha'.1).2
        have hm := gramSampleEndpointClass_mem_active p (gramIntrinsicCleanBlockEdges p B)
          (gramCorePathOldEndpoint L a) he
        exact hroot (hclass ▸ hm)
      obtain ⟨j,hj⟩ := hsel
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
    calc
      FO.card ≤ (Finset.univ.image E.endpoint).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
      _ = 2 := by simp
  · let FG : Finset (GramSampleEndpoint (k+2)) := Finset.univ.filter
      (fun a => a.1∈gramIntrinsicCleanBlockEdges p B ∧
        gramSampleEndpointClass p a=sampleEmbedding L p W hmin B N hne X hneighbors hN A T)
    have hsub : FO.image (gramCorePathOldEndpoint L)⊆FG := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      have hb' := (Finset.mem_filter.mp hb).2
      have hn : ¬E.Selected b := by
        intro hs
        have hc : gramSampleEndpointClass q b=E.sampleClass := by
          rw [gramSampleEndpointClass_index]
          change Quotient.mk (gramSampleSetoid (gramCorePathRestrictedOldRaw L p W N hN))
            (gramSampleEndpointIndex b)=E.sampleClass
          exact E.selected_class b hs
        exact hT (hb'.2.symm.trans hc)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_,?_⟩
      · exact (Finset.mem_filter.mp hb'.1).2
      · have hs := old_endpoint_sample L p W hmin B N hne X hneighbors hN A b
        rw [ite_eq_right hn] at hs
        exact hs.trans (congrArg (sampleEmbedding L p W hmin B N hne X hneighbors hN A) hb'.2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (gramCorePathOldEndpoint L).injective] at hc
    have hFG : FG.card=gramSampleDegree p (gramIntrinsicCleanBlockEdges p B)
        (sampleEmbedding L p W hmin B N hne X hneighbors hN A T) :=
      gramSampleEndpointFiber_card p _ _
    rw [hFG] at hc
    rcases gramIntrinsicCleanBlockEdges_degree_zero_or_two p B
      (sampleEmbedding L p W hmin B N hne X hneighbors hN A T) with h|h <;> omega

/-- The actual retained declared pair is intrinsically clean after a
nonfolding erasure. Sample parity is supplied by the genuine restricted
old Wick pairing, and connectivity by its generated coordinate kernel. -/
theorem oldClasses_clean
    (hroot : retainedSample L p W hmin B N hne X hneighbors hN A∉
      gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)) :
    GramIntrinsicCleanBlock (gramCorePathRestrictedOldPattern L p W N hN)
      (GramRetainedCoordinatePair.classes L p W hmin N hN X A B) := by
  let q := gramCorePathRestrictedOldPattern L p W N hN
  let V := gramCorePathRestrictedOldPairing L p W N hN
  refine ⟨GramRetainedCoordinatePair.classes_card L p W hmin N hN X A B hne,?_⟩
  intro C hC
  have hsupport : coordinateEdgeSupport q C=oldEdges L p B :=
    GramRetainedCoordinatePair.support_eq L p W hmin N hN X A B C hC
  refine ⟨gramCoordinateSupport_nonempty q C,
    gramCoordinateSupport_connected_of_generated_coordinate q V rfl C,?_,?_⟩
  · intro T
    have hle := oldEdges_degree_le_two L p W hmin B N hne X hneighbors hN A hroot T
    have heven := gramCoordinateSupport_degree_even q V C T
    rw [hsupport] at heven ⊢
    obtain ⟨n,hn⟩ := heven
    have hnle : n+n≤2 := by
      calc
        n+n=gramSampleDegree q (oldEdges L p B) T := hn.symm
        _≤2 := hle
    have hn01 : n=0 ∨ n=1 := by omega
    rcases hn01 with rfl|rfl
    · exact Or.inl (by simpa using hn)
    · exact Or.inr (by simpa using hn)
  · intro D hD
    have hDsupport : coordinateEdgeSupport q D=oldEdges L p B :=
      GramRetainedCoordinatePair.support_eq L p W hmin N hN X A B D hD
    exact hDsupport.trans hsupport.symm

/-- This is a constructed actual old clean block, not a recomputed clean
annotation or an additional field of the original erasure data. -/
noncomputable def oldBlock
    (hroot : retainedSample L p W hmin B N hne X hneighbors hN A∉
      gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)) :
    GramIntrinsicCleanBlocks (gramCorePathRestrictedOldPattern L p W N hN) :=
  ⟨GramRetainedCoordinatePair.classes L p W hmin N hN X A B,
    oldClasses_clean L p W hmin B N hne X hneighbors hN A hroot⟩

@[simp] theorem oldBlock_classes
    (hroot : retainedSample L p W hmin B N hne X hneighbors hN A∉
      gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)) :
    (oldBlock L p W hmin B N hne X hneighbors hN A hroot).val=
      GramRetainedCoordinatePair.classes L p W hmin N hN X A B := rfl

theorem oldBlock_edges
    (hroot : retainedSample L p W hmin B N hne X hneighbors hN A∉
      gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)) :
    gramIntrinsicCleanBlockEdges (gramCorePathRestrictedOldPattern L p W N hN)
      (oldBlock L p W hmin B N hne X hneighbors hN A hroot)=oldEdges L p B := by
  let D := oldBlock L p W hmin B N hne X hneighbors hN A hroot
  exact GramRetainedCoordinatePair.support_eq L p W hmin N hN X A B _
    (gramIntrinsicCleanBlockClass_mem _ D)

end GramSafeUnitErasure
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `unit_long_strip` -/

section

/-! # Actual retained old cleanliness on a long original core strip

The computed retained erasure sample is identified with the other actual
neighbor of the two-edge clean unit. A fold would close the literal
four-cycle S-N-X-B, trapping its original dart component in four physical
edges. Thus a genuinely longer segment supplies the exact root inactivity
needed by the finite endpoint-fiber old-clean proof. No old-clean or
kernel-preservation hypothesis is added to the inverse operation.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance safeLongQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance safeLongCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

namespace GramSafeUnitErasure
variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
  (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
  (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
  (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (A : GramCorePathBoundary p N X)
include L p W hmin B N hne X hneighbors hN A

/-- The retained root of the actual quotient is the unique other sample
of N; it is identified from real support membership and its exact card2. -/
theorem other_N_sample_eq_retained (S : Quotient p.sample) (hSX : S≠X)
    (hS : S∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p N)) :
    S=retainedSample L p W hmin B N hne X hneighbors hN A := by
  let F := gramActiveSamples p (gramIntrinsicCleanBlockEdges p N)
  let T := retainedSample L p W hmin B N hne X hneighbors hN A
  have hX : X∈F := by
    have hm := gramSampleEndpointClass_mem_active p (gramIntrinsicCleanBlockEdges p N)
      (A.endpoint 0) (A.member 0).1
    exact (A.member 0).2 ▸ hm
  have hT : T∈F := retainedSample_mem_N L p W hmin B N hne X hneighbors hN A
  have hXT : X≠T := (retainedSample_ne_X L p W hmin B N hne X hneighbors hN A).symm
  have hs : ({X,T} : Finset (Quotient p.sample))⊆F := by
    intro Z hZ
    rcases Finset.mem_insert.mp hZ with h|h
    · exact h.symm ▸ hX
    · exact (Finset.mem_singleton.mp h).symm ▸ hT
  have hF : F.card=2 :=
    (gramIntrinsicCleanBlock_active_card p W N).trans (by
      rw [hN,Finset.card_pair (FiniteDoubleGap.left_ne_right L)])
  have hEq : ({X,T} : Finset (Quotient p.sample))=F :=
    Finset.eq_of_subset_of_card_le hs (by rw [hF,Finset.card_pair hXT])
  have hm : S∈F := hS
  rw [←hEq] at hm
  rcases Finset.mem_insert.mp hm with h|h
  · exact False.elim (hSX h)
  · exact Finset.mem_singleton.mp h

/-- On a genuinely longer original segment S-N-X-B, the computed
retained sample cannot already meet B. All vertices and edges below
are the actual original core vertices and incidences. -/
theorem retainedSample_not_mem_B_of_long_chain
    (S : Quotient p.sample) (s n x b : GramIntrinsicCoreVertex p)
    (hs : s.val=Sum.inl S) (hn : n.val=Sum.inr (Sum.inl N))
    (hx : x.val=Sum.inl X) (hb : b.val=Sum.inr (Sum.inl B))
    (hsn : (gramIntrinsicCoreGraph p).Adj s n)
    (hnx : (gramIntrinsicCoreGraph p).Adj n x)
    (hxb : (gramIntrinsicCoreGraph p).Adj x b) (hSX : S≠X)
    (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p
      (Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid
        (⟨(n,x),hnx⟩ : GramIntrinsicCoreDart p)))) :
    retainedSample L p W hmin B N hne X hneighbors hN A∉
      gramActiveSamples p (gramIntrinsicCleanBlockEdges p B) := by
  have hSN : S∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p N) := by
    have h := hsn
    change (gramIntrinsicDamagedGraph p).Adj s.val n.val at h
    rw [hs,hn] at h
    exact h
  have hS := other_N_sample_eq_retained L p W hmin B N hne X hneighbors hN A S hSX hSN
  have hsx : s≠x := by
    intro h
    have hh := congrArg Subtype.val h
    rw [hs,hx] at hh
    exact hSX (Sum.inl.inj hh)
  have hnb : n≠b := by
    intro h
    have hh := congrArg Subtype.val h
    rw [hn,hb] at hh
    exact hne (Sum.inl.inj (Sum.inr.inj hh)).symm
  have hfold := gramIntrinsicCoreSegment_long_chain_no_fold p s n x b hsn hnx hxb hsx hnb hlong
  intro hactive
  apply hfold
  change (gramIntrinsicDamagedGraph p).Adj b.val s.val
  rw [hb,hs]
  exact hS.symm ▸ hactive

/-- Actual safe long-strip contraction preserves the retained declared
coordinate pair as a genuine intrinsic old clean block. The longer-strip
hypothesis is on the true original physical-edge component, not a parity
surrogate or a supplied reconstruction/count bound. -/
theorem oldClasses_clean_of_long_chain
    (S : Quotient p.sample) (s n x b : GramIntrinsicCoreVertex p)
    (hs : s.val=Sum.inl S) (hn : n.val=Sum.inr (Sum.inl N))
    (hx : x.val=Sum.inl X) (hb : b.val=Sum.inr (Sum.inl B))
    (hsn : (gramIntrinsicCoreGraph p).Adj s n)
    (hnx : (gramIntrinsicCoreGraph p).Adj n x)
    (hxb : (gramIntrinsicCoreGraph p).Adj x b) (hSX : S≠X)
    (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p
      (Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid
        (⟨(n,x),hnx⟩ : GramIntrinsicCoreDart p)))) :
    GramIntrinsicCleanBlock (gramCorePathRestrictedOldPattern L p W N hN)
      (GramRetainedCoordinatePair.classes L p W hmin N hN X A B) :=
  oldClasses_clean L p W hmin B N hne X hneighbors hN A
    (retainedSample_not_mem_B_of_long_chain L p W hmin B N hne X hneighbors hN A
      S s n x b hs hn hx hb hsn hnx hxb hSX hlong)

end GramSafeUnitErasure
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `unit_boundary` -/

section

/-! # The actual aligned old clean boundary after a safe erasure

The boundary retains the ORIGINAL mate-endpoint pair E.endpoint. Its
membership comes from the actual opposite-endpoint law; exact cover comes
from the same no-fold inactivity used to prove old cleanliness. The old
layout and side vector are derived, not supplied by an endpoint oracle.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance safeBoundaryQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _

namespace GramSafeUnitErasure
variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
  (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
  (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
  (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (A : GramCorePathBoundary p N X)
include L p W hmin B N hne X hneighbors hN A

/-- The two selected retained endpoints really belong to B, by the
original chronological opposite-endpoint law at X. -/
theorem retainedPair_endpoint_edge_mem (j : Fin 2) :
    FiniteDoubleGap.old L ((retainedPair L p W hmin B N hne X hneighbors hN A).endpoint j).1 ∈
      gramIntrinsicCleanBlockEdges p B := by
  let a : GramSampleEndpoint (k+2) :=
    (FiniteDoubleGap.edgeEquiv L (.inr j),gramCorePathFreshBoundarySide L p W N hN X A j)
  have he : a.1∈gramIntrinsicCleanBlockEdges p N := by
    rw [hN]
    fin_cases j
    · change FiniteDoubleGap.edgeEquiv L (.inr (0 : Fin 2))∈_
      rw [FiniteDoubleGap.edgeEquiv_left]
      exact Finset.mem_insert_self _ _
    · change FiniteDoubleGap.edgeEquiv L (.inr (1 : Fin 2))∈_
      rw [FiniteDoubleGap.edgeEquiv_right]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hclass : gramSampleEndpointClass p a=X :=
    gramCorePathFreshBoundarySide_sample L p W N hN X A j
  have hmem := gramTwoCleanNeighbors_opposite_mem p W hmin B N hne X hneighbors a he hclass
  have hEq := congrArg (fun a : GramSampleEndpoint (k+2) => a.1)
    (GramAlignedErasure.endpoint_image L p W hmin B N hne X hneighbors hN A j)
  change FiniteDoubleGap.old L ((retainedPair L p W hmin B N hne X hneighbors hN A).endpoint j).1=
    (gramOppositeEndpoint a).1 at hEq
  exact hEq.symm ▸ hmem

/-- Any old B endpoint at the old root is one of the genuine selected
pair. No endpoint cover is assumed in this inverse construction. -/
theorem selected_of_old_root
    (hroot : retainedSample L p W hmin B N hne X hneighbors hN A∉
      gramActiveSamples p (gramIntrinsicCleanBlockEdges p B))
    (a : GramSampleEndpoint k) (ha : a.1∈oldEdges L p B)
    (hs : gramSampleEndpointClass (gramCorePathRestrictedOldPattern L p W N hN) a=
      (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass) :
    (retainedPair L p W hmin B N hne X hneighbors hN A).Selected a := by
  by_contra hn
  have hc := old_endpoint_sample L p W hmin B N hne X hneighbors hN A a
  rw [ite_eq_right hn] at hc
  have hret : gramSampleEndpointClass p (gramCorePathOldEndpoint L a)=
      retainedSample L p W hmin B N hne X hneighbors hN A :=
    hc.trans (congrArg (sampleEmbedding L p W hmin B N hne X hneighbors hN A) hs)
  have he : FiniteDoubleGap.old L a.1∈gramIntrinsicCleanBlockEdges p B :=
    (Finset.mem_filter.mp ha).2
  have hm := gramSampleEndpointClass_mem_active p (gramIntrinsicCleanBlockEdges p B)
    (gramCorePathOldEndpoint L a) he
  exact hroot (hret ▸ hm)

/-- A genuine old boundary with exactly the original sorted E.endpoint.
All member, cover and ordering fields are proved from the actual erasure. -/
noncomputable def oldBoundary
    (hroot : retainedSample L p W hmin B N hne X hneighbors hN A∉
      gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)) :
    GramCorePathBoundary (gramCorePathRestrictedOldPattern L p W N hN)
      (oldBlock L p W hmin B N hne X hneighbors hN A hroot)
      (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass where
  endpoint := (retainedPair L p W hmin B N hne X hneighbors hN A).endpoint
  member j := by
    constructor
    · rw [oldBlock_edges]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        retainedPair_endpoint_edge_mem L p W hmin B N hne X hneighbors hN A j⟩
    · rw [gramSampleEndpointClass_index]
      change Quotient.mk (gramSampleSetoid (gramCorePathRestrictedOldRaw L p W N hN))
        (gramSampleEndpointIndex ((retainedPair L p W hmin B N hne X hneighbors hN A).endpoint j))=_
      exact (retainedPair L p W hmin B N hne X hneighbors hN A).endpoint_class j
  cover a ha hs := by
    rw [oldBlock_edges] at ha
    exact selected_of_old_root L p W hmin B N hne X hneighbors hN A hroot a ha hs
  ordered := (retainedPair L p W hmin B N hne X hneighbors hN A).ordered

@[simp] theorem oldBoundary_endpoint
    (hroot : retainedSample L p W hmin B N hne X hneighbors hN A∉
      gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)) :
    (oldBoundary L p W hmin B N hne X hneighbors hN A hroot).endpoint=
      (retainedPair L p W hmin B N hne X hneighbors hN A).endpoint := rfl

/-- The forward chart is literally the erased old chart. -/
@[simp] theorem oldBoundary_layout
    (hroot : retainedSample L p W hmin B N hne X hneighbors hN A∉
      gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)) :
    (oldBoundary L p W hmin B N hne X hneighbors hN A hroot).layout=L := by
  change (retainedPair L p W hmin B N hne X hneighbors hN A).layout=L
  exact GramAlignedErasure.pair_layout L p W hmin B N hne X hneighbors hN A

/-- The side is the derived retained side, including the equal-gap case. -/
@[simp] theorem oldBoundary_side
    (hroot : retainedSample L p W hmin B N hne X hneighbors hN A∉
      gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)) :
    (oldBoundary L p W hmin B N hne X hneighbors hN A hroot).side=
      gramCorePathRetainedSide L p W N hN X A := by
  change (retainedPair L p W hmin B N hne X hneighbors hN A).side=_
  exact GramAlignedErasure.pair_side L p W hmin B N hne X hneighbors hN A

end GramSafeUnitErasure
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `unit_forward_rebuild` -/

section

/-! # Full original raw and generated-pattern recovery at a safe pivot

The forward clean insertion uses the actual restricted envelope pairing;
its generated minimum is the actual proper old pattern by definition.
The old boundary is the original aligned pair, so layout, side and Fin2
permutation are literal. Declared coordinate twins are transported without
recomputing a potentially dirty contracted annotation.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance safeRebuildQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _

namespace GramSafeUnitErasure
variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
  (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
  (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
  (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (A : GramCorePathBoundary p N X)
  (hroot : retainedSample L p W hmin B N hne X hneighbors hN A∉
    gramActiveSamples p (gramIntrinsicCleanBlockEdges p B))
include L p W hmin B N hne X hneighbors hN A hroot

/-- Full ORIGINAL raw word recovery, with both actual layout and actual
retained side vector derived by the boundary proof. -/
theorem raw_forward : W.val=
    gramCorePathInsert (oldBoundary L p W hmin B N hne X hneighbors hN A hroot).layout
      (oldBoundary L p W hmin B N hne X hneighbors hN A hroot).side
      (gramCorePathFreshPermutation L p W N hN X A)
      (gramCorePathRestrictedOldRaw L p W N hN) := by
  rw [oldBoundary_layout,oldBoundary_side]
  exact gramActualUnitRaw_rebuild_retained L p W N hN X A

/-- The proper forward generated pattern uses the actual old minimum,
not the universal sample envelope as a generated-kernel assumption. -/
noncomputable def forwardPattern : GramWickPattern (k+2) :=
  gramCorePathInsertedPattern (gramCorePathRestrictedOldEnvelope L p)
    (gramCorePathRestrictedOldEnvelopePairing L p W N hN)
    (oldBlock L p W hmin B N hne X hneighbors hN A hroot)
    (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass
    (oldBoundary L p W hmin B N hne X hneighbors hN A hroot)
    (gramCorePathFreshPermutation L p W N hN X A)

noncomputable def forwardPairing :
    GramPatternPairing (forwardPattern L p W hmin B N hne X hneighbors hN A hroot) :=
  gramCorePathInsertedPairing (gramCorePathRestrictedOldEnvelope L p)
    (gramCorePathRestrictedOldEnvelopePairing L p W N hN)
    (oldBlock L p W hmin B N hne X hneighbors hN A hroot)
    (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass
    (oldBoundary L p W hmin B N hne X hneighbors hN A hroot)
    (gramCorePathFreshPermutation L p W N hN X A)

/-- Both reconstructed generated kernels are the ORIGINAL minimum. -/
theorem forwardPattern_eq : forwardPattern L p W hmin B N hne X hneighbors hN A hroot=p := by
  have hr := raw_forward L p W hmin B N hne X hneighbors hN A hroot
  apply GramWickPattern.ext
  · change gramSampleSetoid (gramCorePathInsert
      (oldBoundary L p W hmin B N hne X hneighbors hN A hroot).layout
      (oldBoundary L p W hmin B N hne X hneighbors hN A hroot).side
      (gramCorePathFreshPermutation L p W N hN X A)
      (gramCorePathRestrictedOldRaw L p W N hN))=p.sample
    rw [←hr]
    exact congrArg GramWickPattern.sample hmin
  · change gramCoordinateSetoid (gramCorePathInsert
      (oldBoundary L p W hmin B N hne X hneighbors hN A hroot).layout
      (oldBoundary L p W hmin B N hne X hneighbors hN A hroot).side
      (gramCorePathFreshPermutation L p W N hN X A)
      (gramCorePathRestrictedOldRaw L p W N hN))=p.coordinate
    rw [←hr]
    exact congrArg GramWickPattern.coordinate hmin

theorem forwardPairing_raw :
    (forwardPairing L p W hmin B N hne X hneighbors hN A hroot).val=W.val :=
  (raw_forward L p W hmin B N hne X hneighbors hN A hroot).symm

/-- The actual old retained coordinate pair maps onto exactly B's
original two classes. Numerical labels across other blocks remain free. -/
theorem oldBlock_classes_image :
    (oldBlock L p W hmin B N hne X hneighbors hN A hroot).val.image
      (GramRetainedCoordinatePair.coordinateEmbedding L p W hmin N hN X A)=B.val := by
  have hs : (oldBlock L p W hmin B N hne X hneighbors hN A hroot).val.image
      (GramRetainedCoordinatePair.coordinateEmbedding L p W hmin N hN X A)⊆B.val := by
    intro C hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    exact (GramRetainedCoordinatePair.mem_classes L p W hmin N hN X A B D).mp hD
  apply Finset.eq_of_subset_of_card_le hs
  rw [Finset.card_image_of_injective _
    (GramRetainedCoordinatePair.coordinateEmbedding L p W hmin N hN X A).injective,
    (oldBlock L p W hmin B N hne X hneighbors hN A hroot).property.1,B.property.1]

/-- No B edge is deleted: its old support image is its exact original
support. This is proved from actual disjointness from N and literal edge
coordinates, not an image-surjectivity premise. -/
theorem oldBlock_edges_image :
    (gramIntrinsicCleanBlockEdges (gramCorePathRestrictedOldPattern L p W N hN)
      (oldBlock L p W hmin B N hne X hneighbors hN A hroot)).image (FiniteDoubleGap.old L)=
        gramIntrinsicCleanBlockEdges p B := by
  rw [oldBlock_edges]
  ext e
  simp only [Finset.mem_image,oldEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact hf
  · intro he
    have hnot : e∉gramIntrinsicCleanBlockEdges p N := fun h =>
      (Finset.disjoint_left.mp (gramIntrinsicCleanBlockEdges_disjoint p B N hne)) he h
    obtain ⟨f,hf⟩ := (FiniteDoubleGap.edgeEquiv L).surjective e
    cases f with
    | inl f =>
      have hfe : FiniteDoubleGap.old L f=e := by
        simpa only [FiniteDoubleGap.edgeEquiv_old] using hf
      exact ⟨f,hfe.symm ▸ he,hfe⟩
    | inr j =>
      have hj : FiniteDoubleGap.edgeEquiv L (.inr j)∈gramIntrinsicCleanBlockEdges p N := by
        rw [hN]
        fin_cases j
        · change FiniteDoubleGap.edgeEquiv L (.inr (0 : Fin 2))∈
            ({FiniteDoubleGap.left L,FiniteDoubleGap.right L} : Finset (Fin (k+2)))
          rw [FiniteDoubleGap.edgeEquiv_left]
          exact Finset.mem_insert_self _ _
        · change FiniteDoubleGap.edgeEquiv L (.inr (1 : Fin 2))∈
            ({FiniteDoubleGap.left L,FiniteDoubleGap.right L} : Finset (Fin (k+2)))
          rw [FiniteDoubleGap.edgeEquiv_right]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact False.elim (hnot (hf ▸ hj))

end GramSafeUnitErasure
end EllipsoidFitting.Graph.CompressedLiftGram

end
