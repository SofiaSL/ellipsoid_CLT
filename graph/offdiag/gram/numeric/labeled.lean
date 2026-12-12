import graph.offdiag.gram.actual.tag_last_normalization
import graph.finite.label.single_class_merge

/-!
# Labeled

This module collects the following parts, each in its own section:

- `labeled_normalization`: All genuine numeric labels through computed active-root normalization
- `labeled_reroot_equiv`: Temporary numeric-label roots have a genuine inverse
- `labeled_segment_schedule`: Numeric schedules and the true masks survive temporary rerooting
- `labeled_strip_units`: Computed numeric strip units and a genuine termination measure
-/

/-! ## `labeled_normalization` -/

section

/-! # All genuine numeric labels through computed active-root normalization

The external carrier Fin N is fixed throughout a temporary normalization.
The operation changes only the actual cyclic presentation of the same
word. Every tag, including coincident S/B attachment copies, is retained.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramNumericLabeledConfiguration (n N : ℕ):=
  ΣA : GramMinimalConfiguration (n+1),Fin N ≃ GramIntrinsicTaggedCorePort A.1

abbrev GramNumericLabeledLastRootConfiguration (n N : ℕ) (i : Fin N):=
  {X : GramNumericLabeledConfiguration n N //
    (gramIntrinsicTaggedCorePort_original (X.2 i)).1=Fin.last n}

theorem gramNumericLabeledConfiguration_ext {n N : ℕ}
    (X Y : GramNumericLabeledConfiguration n N)
    (hraw : X.1.2.val.val=Y.1.2.val.val)
    (hport : ∀i,gramIntrinsicTaggedCorePort_original (X.2 i)=
      gramIntrinsicTaggedCorePort_original (Y.2 i))
    (hkind : ∀i,gramIntrinsicTaggedCorePortKind (X.2 i)=
      gramIntrinsicTaggedCorePortKind (Y.2 i)) : X=Y:=by
  rcases X with ⟨A,e⟩
  rcases Y with ⟨B,f⟩
  have hAB : A=B:=gramMinimalConfigurationRaw_injective hraw
  subst B
  have hef : e=f:=by
    apply Equiv.ext
    intro i
    exact gramIntrinsicTaggedCorePort_ext_original_kind (e i) (f i) (hport i) (hkind i)
  subst f
  rfl

noncomputable def gramNumericLabeledNormalize {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) :
    GramNumericLabeledLastRootConfiguration n N i:=
  ⟨⟨gramActualTagLastNormalizedMinimal X.1 (X.2 i),
    X.2.trans (gramActualTagLastNormalizationTags X.1 (X.2 i))⟩,
      gramActualTagLastNormalizationTags_root X.1 (X.2 i)⟩

@[simp] theorem gramNumericLabeledNormalize_raw {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) :
    (gramNumericLabeledNormalize X i).val.1.2.val.val=
      gramRawPairingReindex X.1.2.val.val
        (gramActualLastRotation (gramIntrinsicTaggedCorePort_original (X.2 i)).1):=rfl

@[simp] theorem gramNumericLabeledNormalize_original {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i j : Fin N) :
    gramIntrinsicTaggedCorePort_original ((gramNumericLabeledNormalize X i).val.2 j)=
      ((gramActualLastRotation (gramIntrinsicTaggedCorePort_original (X.2 i)).1).symm
        (gramIntrinsicTaggedCorePort_original (X.2 j)).1,
        (gramIntrinsicTaggedCorePort_original (X.2 j)).2):=
  gramActualTagLastNormalizationTags_original X.1 (X.2 i) (X.2 j)

@[simp] theorem gramNumericLabeledNormalize_kind {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i j : Fin N) :
    gramIntrinsicTaggedCorePortKind ((gramNumericLabeledNormalize X i).val.2 j)=
      gramIntrinsicTaggedCorePortKind (X.2 j):=
  gramActualTagLastNormalizationTags_kind X.1 (X.2 i) (X.2 j)

@[simp] theorem gramNumericLabeledNormalize_deficit {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) :
    gramDimensionDeficit (gramNumericLabeledNormalize X i).val.1.1=
      gramDimensionDeficit X.1.1:=gramActualTagLastNormalizedMinimal_deficit _ _

@[simp] theorem gramNumericLabeledNormalize_weight {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) (d m : ℕ) :
    gramGeneratedColorWeight (gramNumericLabeledNormalize X i).val.1.2.val.val d m=
      gramGeneratedColorWeight X.1.2.val.val d m:=gramActualTagLastNormalizedMinimal_weight _ _ _ _

theorem gramNumericLabeledNormalize_all_core {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N)
    (hc : ∀v : GramIntrinsicDamagedVertex X.1.1,GramIntrinsicBridgeCore X.1.1 v) :
    ∀v : GramIntrinsicDamagedVertex (gramNumericLabeledNormalize X i).val.1.1,
      GramIntrinsicBridgeCore (gramNumericLabeledNormalize X i).val.1.1 v:=
  gramActualTagLastNormalizedMinimal_all_core _ _ hc

@[simp] theorem gramNumericLabeledNormalize_length {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i j : Fin N) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge (gramNumericLabeledNormalize X i).val.1.1
      (gramIntrinsicTaggedCorePortSegment (gramNumericLabeledNormalize X i).val.1.1
        ((gramNumericLabeledNormalize X i).val.2 j)))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1
        (gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 j))):=
  gramActualTagLastNormalizationTags_length _ _ _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `labeled_reroot_equiv` -/

section

/-! # Temporary numeric-label roots have a genuine inverse

Moving the active root from label i to label j and restoring label i
recovers the complete raw word and all numeric labels. This uses only
the actual selected tag and successor commutation; it stores no rotation.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {n N : ℕ} (X : GramNumericLabeledConfiguration n N) (i j : Fin N)
  (hi : (gramIntrinsicTaggedCorePort_original (X.2 i)).1=Fin.last n)

include hi in
theorem gramNumericLabeledNormalize_return_rotation :
    gramActualLastRotation
      (gramIntrinsicTaggedCorePort_original ((gramNumericLabeledNormalize X j).val.2 i)).1=
      (gramActualLastRotation (gramIntrinsicTaggedCorePort_original (X.2 j)).1).symm:=by
  apply gramActualLastRotation_eq_of_last
  · exact gramReindex_symm_next _ (gramActualLastRotation_next _)
  · rw [gramNumericLabeledNormalize_original,hi]

include hi in
theorem gramNumericLabeledNormalize_roundtrip :
    (gramNumericLabeledNormalize (gramNumericLabeledNormalize X j).val i).val=X:=by
  apply gramNumericLabeledConfiguration_ext
  · rw [gramNumericLabeledNormalize_raw,gramNumericLabeledNormalize_return_rotation X i j hi,
      gramNumericLabeledNormalize_raw,gramRawPairingReindex_symm]
  · intro a
    calc
      _=((gramActualLastRotation (gramIntrinsicTaggedCorePort_original
          ((gramNumericLabeledNormalize X j).val.2 i)).1).symm
            (gramIntrinsicTaggedCorePort_original ((gramNumericLabeledNormalize X j).val.2 a)).1,
          (gramIntrinsicTaggedCorePort_original ((gramNumericLabeledNormalize X j).val.2 a)).2):=
        gramNumericLabeledNormalize_original (gramNumericLabeledNormalize X j).val i a
      _=((gramActualLastRotation (gramIntrinsicTaggedCorePort_original (X.2 j)).1)
            (gramIntrinsicTaggedCorePort_original ((gramNumericLabeledNormalize X j).val.2 a)).1,
          (gramIntrinsicTaggedCorePort_original ((gramNumericLabeledNormalize X j).val.2 a)).2):=by
        rw [gramNumericLabeledNormalize_return_rotation X i j hi,Equiv.symm_symm]
      _=gramIntrinsicTaggedCorePort_original (X.2 a):=by
        rw [gramNumericLabeledNormalize_original]
        exact Prod.ext (Equiv.apply_symm_apply _ _) rfl
  · intro a
    rw [gramNumericLabeledNormalize_kind,gramNumericLabeledNormalize_kind]

end

/-- All labels travel with the actual cyclic word. The inverse restores
its original surviving-root convention using the same numeric carrier. -/
noncomputable def gramNumericLabeledRerootEquiv {n N : ℕ} (i j : Fin N) :
    GramNumericLabeledLastRootConfiguration n N i ≃
      GramNumericLabeledLastRootConfiguration n N j where
  toFun X:=gramNumericLabeledNormalize X.val j
  invFun Y:=gramNumericLabeledNormalize Y.val i
  left_inv X:=Subtype.ext (gramNumericLabeledNormalize_roundtrip X.val i j X.property)
  right_inv Y:=Subtype.ext (gramNumericLabeledNormalize_roundtrip Y.val j i Y.property)

@[simp] theorem gramNumericLabeledRerootEquiv_apply {n N : ℕ} (i j : Fin N)
    (X : GramNumericLabeledLastRootConfiguration n N i) :
    gramNumericLabeledRerootEquiv i j X=gramNumericLabeledNormalize X.val j:=rfl

@[simp] theorem gramNumericLabeledRerootEquiv_symm_apply {n N : ℕ} (i j : Fin N)
    (X : GramNumericLabeledLastRootConfiguration n N j) :
    (gramNumericLabeledRerootEquiv i j).symm X=gramNumericLabeledNormalize X.val i:=rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `labeled_segment_schedule` -/

section

/-! # Numeric schedules and the true masks survive temporary rerooting

The representative is the least original numeric label on its genuine
physical segment. Its definition reads only the actual tag projection.
Computed normalization preserves that label and the true physical mask.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

private theorem numericLabeledSegment_surjective {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) :
    Function.Surjective (gramIntrinsicTaggedCorePortSegment X.1.1):=
  gramIntrinsicTaggedCorePortSegment_surjective X.1.1 X.1.2.val (by omega)
    ⟨(X.2 i).1.val,(X.2 i).1.property⟩

noncomputable def gramNumericLabeledRepresentative {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) : Fin N:=
  finiteLabelSegmentRepresentative X.2 (gramIntrinsicTaggedCorePortSegment X.1.1)
    (numericLabeledSegment_surjective X i) i

theorem gramNumericLabeledRepresentative_le {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) :
    gramNumericLabeledRepresentative X i ≤ i:=finiteLabelSegmentRepresentative_le _ _ _ _

theorem gramNumericLabeledNormalize_representative {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (j i : Fin N) :
    gramNumericLabeledRepresentative (gramNumericLabeledNormalize X j).val i=
      gramNumericLabeledRepresentative X i:=by
  let E:=gramIntrinsicCoreSegmentCyclicEquiv X.1.1
    (gramActualLastRotation (gramIntrinsicTaggedCorePort_original (X.2 j)).1)
    (gramActualLastRotation_next (gramIntrinsicTaggedCorePort_original (X.2 j)).1)
  have hn : ∀a : GramIntrinsicTaggedCorePort X.1.1,
      gramIntrinsicTaggedCorePortSegment (gramNumericLabeledNormalize X j).val.1.1
        (gramActualTagLastNormalizationTags X.1 (X.2 j) a)=
        E.symm (gramIntrinsicTaggedCorePortSegment X.1.1 a):=by
    intro a
    apply E.injective
    rw [Equiv.apply_symm_apply]
    exact gramActualTagLastNormalizationTags_segment X.1 (X.2 j) a
  exact finiteLabelSegmentRepresentative_transport X.2
    (gramActualTagLastNormalizationTags X.1 (X.2 j)) E.symm
    (gramIntrinsicTaggedCorePortSegment X.1.1)
    (gramIntrinsicTaggedCorePortSegment (gramNumericLabeledNormalize X j).val.1.1)
    (numericLabeledSegment_surjective X i) hn i

theorem gramNumericLabeledNormalize_clean_iff {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (j i : Fin N) :
    (gramIntrinsicTaggedCorePort_original ((gramNumericLabeledNormalize X j).val.2 i)).1∈
      gramIntrinsicCoveredEdges (gramNumericLabeledNormalize X j).val.1.1 ↔
    (gramIntrinsicTaggedCorePort_original (X.2 i)).1∈gramIntrinsicCoveredEdges X.1.1:=by
  rw [gramNumericLabeledNormalize_original]
  change (gramActualLastRotation (gramIntrinsicTaggedCorePort_original (X.2 j)).1).symm
      (gramIntrinsicTaggedCorePort_original (X.2 i)).1∈
      gramIntrinsicCoveredEdges (X.1.1.cyclicReindex
        (gramActualLastRotation (gramIntrinsicTaggedCorePort_original (X.2 j)).1)) ↔ _
  rw [gramIntrinsicCoveredEdges_cyclic_mem _ _ (gramActualLastRotation_next _),Equiv.apply_symm_apply]

theorem gramNumericLabeledNormalize_dirty_iff {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (j i : Fin N) :
    (gramIntrinsicTaggedCorePort_original ((gramNumericLabeledNormalize X j).val.2 i)).1∈
      gramIntrinsicDirtyOriginalEdges (gramNumericLabeledNormalize X j).val.1.1 ↔
    (gramIntrinsicTaggedCorePort_original (X.2 i)).1∈gramIntrinsicDirtyOriginalEdges X.1.1:=by
  rw [gramNumericLabeledNormalize_original]
  change (gramActualLastRotation (gramIntrinsicTaggedCorePort_original (X.2 j)).1).symm
      (gramIntrinsicTaggedCorePort_original (X.2 i)).1∈
      gramIntrinsicDirtyOriginalEdges (X.1.1.cyclicReindex
        (gramActualLastRotation (gramIntrinsicTaggedCorePort_original (X.2 j)).1)) ↔ _
  rw [gramIntrinsicDirtyOriginalEdges_cyclic_mem _ _ (gramActualLastRotation_next _),Equiv.apply_symm_apply]

theorem gramNumericLabeledNormalize_frozen_iff {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (j i : Fin N) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge (gramNumericLabeledNormalize X j).val.1.1
      (gramIntrinsicTaggedCorePortSegment (gramNumericLabeledNormalize X j).val.1.1
        ((gramNumericLabeledNormalize X j).val.2 i))) ≤ 2 ↔
      Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1
        (gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 i))) ≤ 2:=by
  rw [gramNumericLabeledNormalize_length]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `labeled_strip_units` -/

section

/-! # Computed numeric strip units and a genuine termination measure

Only the least label of a true physical component carries its units.
The other original tags remain labeled but contribute zero to the
measure. Temporary rerooting preserves every complete normal form,
representative, unit entry and the resulting total.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem GramCanonicalStripLength.units_pos_iff_four_lt_decode (L : GramCanonicalStripLength) :
    0 < L.units ↔ 4 < L.decode:=by
  have hb:=L.base.isLt
  constructor
  · intro hu
    have hbase : 2 ≤ L.base.val:=by
      by_contra h
      have hf:=L.frozen (by omega)
      omega
    unfold GramCanonicalStripLength.decode
    omega
  · intro h
    unfold GramCanonicalStripLength.decode at h
    omega

theorem gramNumericLabeledRepresentative_eq_iff_segment_eq {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i j : Fin N) :
    gramNumericLabeledRepresentative X i=gramNumericLabeledRepresentative X j ↔
      gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 i)=
        gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 j):=by
  unfold gramNumericLabeledRepresentative finiteLabelSegmentRepresentative
  exact (finiteLabelSegmentFirst_injective X.2 (gramIntrinsicTaggedCorePortSegment X.1.1) _).eq_iff

noncomputable def gramNumericLabeledStripLength {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) : GramCanonicalStripLength:=
  gramIntrinsicSegmentStripLength X.1.1 (gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 i))

noncomputable def gramNumericLabeledStripUnits {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) : ℕ:=
  if gramNumericLabeledRepresentative X i=i then (gramNumericLabeledStripLength X i).units else 0

noncomputable def gramNumericLabeledTotalStripUnits {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) : ℕ:=∑i,gramNumericLabeledStripUnits X i

theorem gramNumericLabeledStripLength_decode {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) :
    (gramNumericLabeledStripLength X i).decode=
      Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1
        (gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 i))):=
  gramIntrinsicSegmentStripLength_decode _ _

theorem gramNumericLabeledNormalize_stripLength {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (j i : Fin N) :
    gramNumericLabeledStripLength (gramNumericLabeledNormalize X j).val i=
      gramNumericLabeledStripLength X i:=by
  apply GramCanonicalStripLength.decode_injective
  rw [gramNumericLabeledStripLength_decode,gramNumericLabeledStripLength_decode,
    gramNumericLabeledNormalize_length]

theorem gramNumericLabeledNormalize_stripUnits {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (j i : Fin N) :
    gramNumericLabeledStripUnits (gramNumericLabeledNormalize X j).val i=
      gramNumericLabeledStripUnits X i:=by
  simp only [gramNumericLabeledStripUnits,gramNumericLabeledNormalize_representative,
    gramNumericLabeledNormalize_stripLength]

theorem gramNumericLabeledNormalize_totalStripUnits {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (j : Fin N) :
    gramNumericLabeledTotalStripUnits (gramNumericLabeledNormalize X j).val=
      gramNumericLabeledTotalStripUnits X:=by
  apply Finset.sum_congr rfl
  intro i _
  exact gramNumericLabeledNormalize_stripUnits X j i

theorem gramNumericLabeledStripUnits_pos_iff {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) :
    0 < gramNumericLabeledStripUnits X i ↔
      gramNumericLabeledRepresentative X i=i ∧
        4 < Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1
          (gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 i))):=by
  unfold gramNumericLabeledStripUnits
  by_cases hr:gramNumericLabeledRepresentative X i=i
  · rw [ite_eq_left hr]
    simp only [hr,true_and]
    rw [GramCanonicalStripLength.units_pos_iff_four_lt_decode,gramNumericLabeledStripLength_decode]
  · simp only [hr,ite_false,false_and,lt_self_iff_false]

end EllipsoidFitting.Graph.CompressedLiftGram

end
