import graph.offdiag.gram.intrinsic.local
import graph.offdiag.gram.leading.word_glue

/-!
# Generated interval

This module collects the following parts, each in its own section:

- `clean_far_coordinates`: Both original coordinate classes of a whole clean far interval
- `block_far_samples`: Exact sample quotient of an interval containing every branch at one sample
- `generated_interval`: A proper generated minimum for any original mate-closed interval. Coordinate distinctness comes from the actual containing word. No sample endpoint relation is needed to define this minimum. If its co
-/

/-! ## `clean_far_coordinates` -/

section

/-! # Both original coordinate classes of a whole clean far interval -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
noncomputable local instance localCleanFarCoordinateFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramClosedFarCoordinateImage {k n : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (a : Fin k) (hn : n≤ k) : Finset (Quotient p.coordinate) :=
  Finset.univ.image (fun u : GramCoordinateOccurrence n =>
    Quotient.mk p.coordinate (gramLocalCyclicEdge hk a hn u.1,u.2))

 theorem gramClosedFarCoordinateImage_eq_clean_far {k n : ℕ} (p : GramWickPattern k)
    (_W : GramPatternPairing p) (hk : 0< k) (a : Fin k) (hn : n≤ k)
    (x y : GramIntrinsicDamagedVertex p) (hxy : (gramIntrinsicDamagedGraph p).Adj x y)
    (hx : GramIntrinsicBridgeCore p x) (hy : ¬GramIntrinsicBridgeCore p y)
    (hE : gramLocalCyclicEdges hk a hn=gramIntrinsicFarEdges p x y) :
    gramClosedFarCoordinateImage p hk a hn=gramIntrinsicFarCoordinateClasses p x y := by
  ext C
  constructor
  · intro hC
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hC
    let e := gramLocalCyclicEdge hk a hn u.1
    have he : e∈gramIntrinsicFarEdges p x y := by
      rw [←hE]
      exact Finset.mem_image.mpr ⟨u.1,Finset.mem_univ _,rfl⟩
    obtain ⟨b,hb,heB⟩ := (mem_gramIntrinsicFarEdges p x y e).mp he
    obtain ⟨B,rfl⟩ := gramIntrinsicFar_block_clean p hk x y hxy hx hy b hb
    exact Finset.mem_biUnion.mpr ⟨B,(mem_gramIntrinsicFarCleanBlocks p x y B).mpr hb,
      gramIntrinsicCleanBlock_edge_port_mem p B e heB u.2⟩
  · intro hC
    obtain ⟨B,hB,hCB⟩ := Finset.mem_biUnion.mp hC
    have hb := (mem_gramIntrinsicFarCleanBlocks p x y B).mp hB
    obtain ⟨e,he⟩ := gramCoordinateSupport_nonempty p C
    have heB : e∈gramIntrinsicCleanBlockEdges p B := by
      rw [gramIntrinsicCleanBlockEdges_eq_support p B C hCB]
      exact he
    have heF : e∈gramIntrinsicFarEdges p x y :=
      (mem_gramIntrinsicFarEdges p x y e).mpr ⟨.inl B,hb,heB⟩
    rw [←hE] at heF
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp heF
    obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists p C e).mp he
    exact Finset.mem_image.mpr ⟨(i,u),Finset.mem_univ _,by
      change Quotient.mk p.coordinate (gramLocalCyclicEdge hk a hn i,u)=C
      rw [hi]
      exact hu⟩

noncomputable def gramClosedFarCoordinateImageEquiv {k n : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (a : Fin k) (hn : n≤ k) :
    Quotient (gramLocalClosedPattern p hk a hn).coordinate ≃ gramClosedFarCoordinateImage p hk a hn := by
  let f := fun v : GramCoordinateOccurrence n => (gramLocalCyclicEdge hk a hn v.1,v.2)
  have he : Set.range (@Quotient.mk'' _ p.coordinate ∘ f)=
      (gramClosedFarCoordinateImage p hk a hn : Set (Quotient p.coordinate)) := by
    ext C
    simp only [Set.mem_range,Function.comp_apply,Finset.mem_coe,
      gramClosedFarCoordinateImage,Finset.mem_image,Finset.mem_univ,true_and,f]
  exact (Setoid.comapQuotientEquiv f p.coordinate).trans (Set.equivOfEq he)

 theorem gramLocalClosedPattern_coordinate_card_of_clean_far {k n : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (a : Fin k) (hn : n≤ k)
    (x y : GramIntrinsicDamagedVertex p) (hxy : (gramIntrinsicDamagedGraph p).Adj x y)
    (hx : GramIntrinsicBridgeCore p x) (hy : ¬GramIntrinsicBridgeCore p y)
    (hE : gramLocalCyclicEdges hk a hn=gramIntrinsicFarEdges p x y) :
    Nat.card (Quotient (gramLocalClosedPattern p hk a hn).coordinate)=
      2*(gramIntrinsicFarBlocks p x y).card := by
  rw [Nat.card_congr (gramClosedFarCoordinateImageEquiv p hk a hn),
    Nat.card_eq_fintype_card,Fintype.card_coe,
    gramClosedFarCoordinateImage_eq_clean_far p W hk a hn x y hxy hx hy hE,
    gramIntrinsicFarCoordinateClasses_card,
    gramIntrinsicFarBlocks_eq_clean_image p hk x y hxy hx hy,
    Finset.card_image_of_injective _ Sum.inl_injective]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `block_far_samples` -/

section

/-! # Exact sample quotient of an interval containing every branch at one sample -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
noncomputable local instance localBlockFarSampleFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramClosedBlockFarSampleImage {k n : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (b : Fin k) (hn : n≤ k) : Finset (Quotient p.sample) :=
  Finset.univ.image (fun i : Fin n => Quotient.mk p.sample (gramLocalCyclicEdge hk b hn i))

private theorem farBlockRoot_sample_crossing_eq {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (B : GramIntrinsicDamagedBlock p) (S T : Quotient p.sample)
    (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr B) (.inl S))
    (hB : GramIntrinsicBridgeCore p (.inr B)) (hS : ¬GramIntrinsicBridgeCore p (.inl S))
    (hT : GramIntrinsicFarComponent p (.inr B) (.inl S) (.inl T))
    (hTB : (gramIntrinsicDamagedGraph p).Adj (.inl T) (.inr B)) : T=S := by
  have he : s(Sum.inl T,Sum.inr B)=s(Sum.inr B,Sum.inl S) := by
    by_contra hn
    have hd : ((gramIntrinsicDamagedGraph p).deleteEdges {s(Sum.inr B,Sum.inl S)}).Adj
        (.inl T) (.inr B) := SimpleGraph.deleteEdges_adj.mpr
      ⟨hTB,by simpa only [Set.mem_singleton_iff] using hn⟩
    exact gramIntrinsicFar_not_core p hk (.inr B) (.inl S) hBS hB hS _ (hT.trans hd.reachable) hB
  rcases Sym2.eq_iff.mp he with ⟨hbad,_⟩|⟨hTS,_⟩
  · cases hbad
  · exact Sum.inl.inj hTS

 theorem gramClosedBlockFarSampleImage_eq_block_far {k n : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (b : Fin k) (hn : n≤ k) (hn0 : 0< n)
    (a : Fin k) (B : GramIntrinsicDamagedBlock p)
    (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr B) (.inl (Quotient.mk p.sample a)))
    (hB : GramIntrinsicBridgeCore p (.inr B))
    (hS : ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hstart : p.sample.r b a)
    (hE : gramLocalCyclicEdges hk b hn=gramIntrinsicFarEdges p (.inr B) (.inl (Quotient.mk p.sample a))) :
    gramClosedBlockFarSampleImage p hk b hn=gramIntrinsicFarSampleClasses p (.inr B) (.inl (Quotient.mk p.sample a)) := by
  let x : GramIntrinsicDamagedVertex p := .inr B
  let y : GramIntrinsicDamagedVertex p := .inl (Quotient.mk p.sample a)
  ext T
  constructor
  · intro hT
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hT
    have he : gramLocalCyclicEdge hk b hn i∈gramIntrinsicFarEdges p x y := by
      rw [←hE]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨C,hC,heC⟩ := (mem_gramIntrinsicFarEdges p x y _).mp he
    have hadj : (gramIntrinsicDamagedGraph p).Adj (.inr C)
        (.inl (Quotient.mk p.sample (gramLocalCyclicEdge hk b hn i))) :=
      (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ _ heC)
    have hport := gramIntrinsicFar_full_neighbor p hk x y hBS hB hS _ _ hC hadj
    apply (mem_gramIntrinsicFarSampleClasses p x y T).mpr
    rcases hport with hfar|hbad
    · exact hi ▸ hfar
    · change Sum.inl (Quotient.mk p.sample (gramLocalCyclicEdge hk b hn i))=Sum.inr B at hbad
      cases hbad
  · intro hT
    by_cases hroot : T=Quotient.mk p.sample a
    · subst T
      apply Finset.mem_image.mpr
      refine ⟨⟨0,hn0⟩,Finset.mem_univ _,?_⟩
      change Quotient.mk p.sample (gramChronologicalEdgeAt hk b 0)=_
      rw [gramChronologicalEdgeAt_zero]
      exact Quotient.sound hstart
    · obtain ⟨i,rfl⟩ := Quotient.exists_rep T
      have hi := (mem_gramIntrinsicFarSampleClasses p x y _).mp hT
      have hadj : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample i))
          (.inr (gramIntrinsicDamagedBlockOfEdge p i)) :=
        (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ _
          (gramIntrinsicDamagedBlockOfEdge_mem p i))
      have hport := gramIntrinsicFar_full_neighbor p hk x y hBS hB hS _ _ hi hadj
      have hblock : GramIntrinsicFarComponent p x y (.inr (gramIntrinsicDamagedBlockOfEdge p i)) := by
        rcases hport with hf|hbad
        · exact hf
        · have he : gramIntrinsicDamagedBlockOfEdge p i=B := Sum.inr.inj hbad
          rw [he] at hadj
          exact False.elim (hroot (farBlockRoot_sample_crossing_eq p hk B _ _ hBS hB hS hi hadj))
      have he := (mem_gramIntrinsicFarEdges_iff_blockOfEdge p W x y i).mpr hblock
      rw [←hE] at he
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg (Quotient.mk p.sample) hj⟩

noncomputable def gramClosedBlockFarSampleImageEquiv {k n : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (b : Fin k) (hn : n≤ k) :
    Quotient (gramLocalClosedPattern p hk b hn).sample ≃ gramClosedBlockFarSampleImage p hk b hn := by
  let f := gramLocalCyclicEdge hk b hn
  have he : Set.range (@Quotient.mk'' _ p.sample ∘ f)=
      (gramClosedBlockFarSampleImage p hk b hn : Set (Quotient p.sample)) := by
    ext C
    simp only [Set.mem_range,Function.comp_apply,Finset.mem_coe,
      gramClosedBlockFarSampleImage,Finset.mem_image,Finset.mem_univ,true_and,f]
  exact (Setoid.comapQuotientEquiv f p.sample).trans (Set.equivOfEq he)

 theorem gramLocalClosedPattern_sample_card_of_block_far {k n : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (b : Fin k) (hn : n≤ k) (hn0 : 0< n)
    (a : Fin k) (B : GramIntrinsicDamagedBlock p)
    (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr B) (.inl (Quotient.mk p.sample a)))
    (hB : GramIntrinsicBridgeCore p (.inr B))
    (hS : ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hstart : p.sample.r b a)
    (hE : gramLocalCyclicEdges hk b hn=gramIntrinsicFarEdges p (.inr B) (.inl (Quotient.mk p.sample a))) :
    Nat.card (Quotient (gramLocalClosedPattern p hk b hn).sample)=
      (gramIntrinsicFarSampleClasses p (.inr B) (.inl (Quotient.mk p.sample a))).card := by
  rw [Nat.card_congr (gramClosedBlockFarSampleImageEquiv p hk b hn),
    Nat.card_eq_fintype_card,Fintype.card_coe,
    gramClosedBlockFarSampleImage_eq_block_far p W hk b hn hn0 a B hBS hB hS hstart hE]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `generated_interval` -/

section

/-! A proper generated minimum for any original mate-closed interval.
Coordinate distinctness comes from the actual containing word. No sample
endpoint relation is needed to define this minimum. If its computed
Deficit is zero, its original opened mates derive that endpoint relation. -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section Interval
variable {k n : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
  (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
  (hclosed : GramLocalIntervalMateClosed hk a hn W.val)
local notation "R" => gramLocalClosedRawPairing hk a hn W.val hclosed

 theorem gramLocalGeneratedInterval_coordinate_le : gramCoordinateSetoid R ≤
    Setoid.comap (gramLocalCyclicCoordinate hk a hn) p.coordinate := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate x =>
    have hraw := gramLocalClosedRawPairing_original hk a hn W.val hclosed x
    have hh := Quotient.exact (congrArg Prod.snd (W.property (gramLocalCyclicSlot hk a hn x)))
    rw [←hraw] at hh
    change p.coordinate.r
      (gramFactorCoordinate (gramLocalCyclicFactor hk a hn ((R).val x).1))
      (gramFactorCoordinate (gramLocalCyclicFactor hk a hn x.1)) at hh
    rw [gramLocalCyclicFactor_coordinate,gramLocalCyclicFactor_coordinate] at hh
    exact hh

noncomputable def gramLocalGeneratedIntervalPattern : GramWickPattern n where
  sample := gramSampleSetoid R
  coordinate := gramCoordinateSetoid R
  coordinate_distinct i h := p.coordinate_distinct (gramLocalCyclicEdge hk a hn i)
    (gramLocalGeneratedInterval_coordinate_le p W hk a hn hclosed h)

noncomputable def gramLocalGeneratedIntervalPairing :
    GramPatternPairing (gramLocalGeneratedIntervalPattern p W hk a hn hclosed) := by
  refine ⟨R,?_⟩
  intro x
  apply Prod.ext
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramSampleStep.mate x))
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate x))

 theorem gramLocalGeneratedInterval_minimal :
    gramMinimalPattern (gramLocalGeneratedIntervalPairing p W hk a hn hclosed)=
      gramLocalGeneratedIntervalPattern p W hk a hn hclosed := GramWickPattern.ext rfl rfl

noncomputable def gramLocalGeneratedIntervalConfiguration : GramMinimalConfiguration n :=
  ⟨gramLocalGeneratedIntervalPattern p W hk a hn hclosed,
    gramLocalGeneratedIntervalPairing p W hk a hn hclosed,
    gramLocalGeneratedInterval_minimal p W hk a hn hclosed⟩

 theorem gramLocalGeneratedIntervalConfiguration_raw :
    gramMinimalConfigurationRaw (gramLocalGeneratedIntervalConfiguration p W hk a hn hclosed)=R := rfl

 theorem gramLocalGeneratedInterval_opened_le : gramOpenedSampleSetoid R ≤
    Setoid.comap (fun i : Fin (n+1) => gramChronologicalEdgeAt hk a i.val) p.sample := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate x =>
    have hraw := gramLocalClosedRawPairing_original hk a hn W.val hclosed x
    have hh := Quotient.exact (congrArg Prod.fst (W.property (gramLocalCyclicSlot hk a hn x)))
    rw [←hraw] at hh
    change p.sample.r
      (gramFactorSample (gramLocalCyclicFactor hk a hn ((R).val x).1))
      (gramFactorSample (gramLocalCyclicFactor hk a hn x.1)) at hh
    rw [gramLocalCyclicFactor_opened_sample,gramLocalCyclicFactor_opened_sample] at hh
    exact hh

 theorem gramLocalGeneratedInterval_leading_boundary (hn0 : 0 < n)
    (hδ : gramDimensionDeficit (gramLocalGeneratedIntervalPattern p W hk a hn hclosed)=0) :
    p.sample.r (gramChronologicalEdgeAt hk a n) a := by
  have h := gramLocalGeneratedInterval_opened_le p W hk a hn hclosed
    (gramOpenedSample_root_connected_of_zero_deficit
      (gramLocalGeneratedIntervalPattern p W hk a hn hclosed)
      (gramLocalGeneratedIntervalPairing p W hk a hn hclosed) hn0 hδ)
  change p.sample.r (gramChronologicalEdgeAt hk a 0) (gramChronologicalEdgeAt hk a n) at h
  rw [gramChronologicalEdgeAt_zero] at h
  exact p.sample.symm h

 theorem gramLocalGeneratedInterval_eq_minimal_closed
    (hclose : p.sample.r (gramChronologicalEdgeAt hk a n) a) :
    gramLocalGeneratedIntervalPattern p W hk a hn hclosed=
      gramMinimalPattern (gramLocalClosedPairing p W hk a hn hclose hclosed) :=
  GramWickPattern.ext rfl rfl
end Interval

 theorem gramLeadingClosedInterval_generated_deficit {k n : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (hδ : gramDimensionDeficit p=0)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n)
    (hclosed : GramLocalIntervalMateClosed hk a hn W.val) :
    gramDimensionDeficit (gramLocalGeneratedIntervalPattern p W hk a hn hclosed)=0 := by
  rw [gramLocalGeneratedInterval_eq_minimal_closed p W hk a hn hclosed
    (gramLeadingClosedInterval_boundary p W hk hδ a hn hclosed)]
  exact gramLeadingClosedInterval_minimal_zero_deficit p W hk hδ a hn hn0 hclosed

end EllipsoidFitting.Graph.CompressedLiftGram

end
