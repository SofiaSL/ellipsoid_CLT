import graph.universal.metadata_polynomial_bound
import graph.varying.boundary_mode
import graph.core.mate_owner_partition

/-!
# Universal metadata supplies the actual varying-word decoder inputs

The literal seed graph derives the entire raw seed-image table across
different words. Exceptional support derives the initialized tree-block
set. Once the actual word and regular mates agree, compact-record
faithfulness recovers the original overlap and Wick witness.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def universalMetadataSeedImages {k Dv e c r : ℕ}
    (R : UniversalRawMetadataAlphabet k Dv e c r) : Finset (RawRow k × RawSlot k) :=
  R.2.2.2.2.val.image (fun a => ((a.1.1,a.1.2.1.val),boundedRawSlotValue a.2))

theorem universalMetadataSeedImages_actual {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) (e c r : ℕ)
    (he : (exceptionalSquareOccurrences p).card ≤ e)
    (hc : (expandedCircleCuts ts W).card ≤ c)
    (hr : (prefixSeedRows ts (mateVertexCuts ts W)).card ≤ r) :
    universalMetadataSeedImages (universalRawMetadata ts hsize W e c r he hc hr) =
      prefixRawSeedImages ts W (mateVertexCuts ts W) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    change a ∈ sparseFunctionGraph (prefixSeedRows ts (mateVertexCuts ts W)) _ _ _ at ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨b.val,b.property,rfl⟩
  · intro hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    let s := rowFiberSlot ts b (prefixCanonicalEnter ts (mateVertexCuts ts W) b)
    exact Finset.mem_image.mpr ⟨
      (actualBoundedRawSlot ts hsize s,actualBoundedRawSlot ts hsize (W.mate s)),
      Finset.mem_image.mpr ⟨⟨b,hb⟩,Finset.mem_univ _,rfl⟩,rfl⟩

/-- Metadata derives a shared complete seed table; common seed addresses
are not supplied as a separate decoder hypothesis. -/
theorem universalRawMetadata_seedImages_eq {k Dv : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv) (hsize' : ∀ i, (Shapes us i).vertexCount ≤ Dv)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) (e c r : ℕ)
    (he : (exceptionalSquareOccurrences p).card ≤ e) (he' : (exceptionalSquareOccurrences q).card ≤ e)
    (hc : (expandedCircleCuts ts W).card ≤ c) (hc' : (expandedCircleCuts us V).card ≤ c)
    (hr : (prefixSeedRows ts (mateVertexCuts ts W)).card ≤ r)
    (hr' : (prefixSeedRows us (mateVertexCuts us V)).card ≤ r)
    (hR : universalRawMetadata ts hsize W e c r he hc hr =
      universalRawMetadata us hsize' V e c r he' hc' hr') :
    prefixRawSeedImages ts W (mateVertexCuts ts W) =
      prefixRawSeedImages us V (mateVertexCuts us V) := by
  have h := congrArg (fun R : UniversalRawMetadataAlphabet k Dv e c r => universalMetadataSeedImages R) hR
  simpa only [universalMetadataSeedImages_actual] using h

theorem universalRawMetadata_initialExceptionalTreeBlocks_eq {k Dv : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv) (hsize' : ∀ i, (Shapes us i).vertexCount ≤ Dv)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) (e c r : ℕ)
    (he : (exceptionalSquareOccurrences p).card ≤ e) (he' : (exceptionalSquareOccurrences q).card ≤ e)
    (hc : (expandedCircleCuts ts W).card ≤ c) (hc' : (expandedCircleCuts us V).card ≤ c)
    (hr : (prefixSeedRows ts (mateVertexCuts ts W)).card ≤ r)
    (hr' : (prefixSeedRows us (mateVertexCuts us V)).card ≤ r)
    (hR : universalRawMetadata ts hsize W e c r he hc hr =
      universalRawMetadata us hsize' V e c r he' hc' hr') :
    initialExceptionalTreeBlocks ts p = initialExceptionalTreeBlocks us q := by
  have h := congrArg (fun R : UniversalRawMetadataAlphabet k Dv e c r => universalInitialExceptionalBlocks R) hR
  simpa only [universalInitialExceptionalBlocks_actual,initialExceptionalTreeBlocks] using h

/-- The final fixed-word closure uses actual regular mates, with neither
setoid equality nor a generic reconstruction certificate assumed. -/
theorem patternWick_eq_of_universalRawMetadata_and_regular_rows {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    {p q : TraceOverlapPattern (Shapes ts)} (hp : NoAdjacentFR p) (hq : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) (e c r : ℕ)
    (he : (exceptionalSquareOccurrences p).card ≤ e) (he' : (exceptionalSquareOccurrences q).card ≤ e)
    (hc : (expandedCircleCuts ts W).card ≤ c) (hc' : (expandedCircleCuts ts V).card ≤ c)
    (hr : (prefixSeedRows ts (mateVertexCuts ts W)).card ≤ r)
    (hr' : (prefixSeedRows ts (mateVertexCuts ts V)).card ≤ r)
    (hR : universalRawMetadata ts hsize W e c r he hc hr =
      universalRawMetadata ts hsize V e c r he' hc' hr')
    (hregular : ∀ b, RegularSquare ts p b → ∀ a : RowFiber ts b,
      W.mate (rowFiberSlot ts b a) = V.mate (rowFiberSlot ts b a)) :
    (⟨p,W⟩ : PatternWickWitness (Shapes ts)) = ⟨q,V⟩ := by
  obtain ⟨hA,hM,hC⟩ := universalRawMetadata_compact_records_eq ts hsize W V e c r
    he he' hc hc' hr hr' hR
  exact patternWick_eq_of_compact_records_and_regular_rows ts hp hq W V hM hA hC hregular

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
