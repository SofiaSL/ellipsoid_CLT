import graph.offdiag.gram.glued.support_degrees
import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.intrinsic.bridge_core

/-!
# Intrinsic

This module collects the following parts, each in its own section:

- `intrinsic_clean_classes`: Intrinsic clean classes are preserved by actual leading insertion
- `intrinsic_blocks`: Exact intrinsic block split of actual interval gluing
- `intrinsic_incidence_supports`: Actual incidence supports of the inserted intrinsic pieces
- `intrinsic_block_maps`: Literal maps of all intrinsic incidence blocks under leading insertion
-/

/-! ## `intrinsic_clean_classes` -/

section

/-! # Intrinsic clean classes are preserved by actual leading insertion

The two original coordinate domains stay disjoint. Literal twin supports
and actual sample degrees transport in both directions, so each inserted
piece has exactly its own intrinsic clean classes. Consequently inserting
an actual leading word introduces no dirty coordinate class. This uses
the proved root chain of the leading word, not a supplied stability claim.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance gluedCleanClassQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

theorem gramGluedLocalCoordinateSupport_degree_zero_or_two_iff {k n : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val)).r
      (gramChronologicalEdgeAt hk a n) a)
    (C : Quotient (gramMinimalPattern W).coordinate) :
    (∀ T : Quotient (gramClosedIntervalGluedPattern hk a hn p q W V).sample,
      gramSampleDegree (gramClosedIntervalGluedPattern hk a hn p q W V)
        (coordinateEdgeSupport (gramClosedIntervalGluedPattern hk a hn p q W V)
          (gramGluedLocalCoordinateClass hk a hn W.val V.val C)) T=0 ∨
      gramSampleDegree (gramClosedIntervalGluedPattern hk a hn p q W V)
        (coordinateEdgeSupport (gramClosedIntervalGluedPattern hk a hn p q W V)
          (gramGluedLocalCoordinateClass hk a hn W.val V.val C)) T=2) ↔
    ∀ S : Quotient (gramMinimalPattern W).sample,
      gramSampleDegree (gramMinimalPattern W) (coordinateEdgeSupport (gramMinimalPattern W) C) S=0 ∨
      gramSampleDegree (gramMinimalPattern W) (coordinateEdgeSupport (gramMinimalPattern W) C) S=2 := by
  constructor
  · intro h S
    have hh := h (gramGluedSampleLocalClass hk a hn W.val V.val hclose S)
    simpa only [gramGluedLocalCoordinateSupport_degree hk a hn hn0 hq0 p q W V hclose C S] using hh
  · intro h T
    by_cases hT : T∈Set.range (gramGluedSampleLocalClass hk a hn W.val V.val hclose)
    · obtain ⟨S,rfl⟩ := hT
      simpa only [gramGluedLocalCoordinateSupport_degree hk a hn hn0 hq0 p q W V hclose C S] using h S
    · exact Or.inl (gramGluedLocalCoordinateSupport_degree_eq_zero_of_not_mem_range
        hk a hn p q W V hclose C T hT)

theorem gramGluedExteriorCoordinateSupport_degree_zero_or_two_iff {k n : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val)).r
      (gramChronologicalEdgeAt hk a n) a)
    (C : Quotient (gramMinimalPattern V).coordinate) :
    (∀ T : Quotient (gramClosedIntervalGluedPattern hk a hn p q W V).sample,
      gramSampleDegree (gramClosedIntervalGluedPattern hk a hn p q W V)
        (coordinateEdgeSupport (gramClosedIntervalGluedPattern hk a hn p q W V)
          (gramGluedExteriorCoordinateClass hk a hn W.val V.val C)) T=0 ∨
      gramSampleDegree (gramClosedIntervalGluedPattern hk a hn p q W V)
        (coordinateEdgeSupport (gramClosedIntervalGluedPattern hk a hn p q W V)
          (gramGluedExteriorCoordinateClass hk a hn W.val V.val C)) T=2) ↔
    ∀ S : Quotient (gramMinimalPattern V).sample,
      gramSampleDegree (gramMinimalPattern V) (coordinateEdgeSupport (gramMinimalPattern V) C) S=0 ∨
      gramSampleDegree (gramMinimalPattern V) (coordinateEdgeSupport (gramMinimalPattern V) C) S=2 := by
  constructor
  · intro h S
    have hh := h (gramGluedSampleExteriorClass hk a hn W.val V.val hclose S)
    simpa only [gramGluedExteriorCoordinateSupport_degree hk a hn hn0 hq0 p q W V hclose C S] using hh
  · intro h T
    by_cases hT : T∈Set.range (gramGluedSampleExteriorClass hk a hn W.val V.val hclose)
    · obtain ⟨S,rfl⟩ := hT
      simpa only [gramGluedExteriorCoordinateSupport_degree hk a hn hn0 hq0 p q W V hclose C S] using h S
    · exact Or.inl (gramGluedExteriorCoordinateSupport_degree_eq_zero_of_not_mem_range
        hk a hn p q W V hclose C T hT)

/-- A clean twin in the local edge image is precisely a local clean twin;
its connectedness follows from the actual generated mate kernel. -/
theorem gramGluedLocalCoordinateClass_clean_iff {k n : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val)).r
      (gramChronologicalEdgeAt hk a n) a)
    (C : Quotient (gramMinimalPattern W).coordinate) :
    gramGluedLocalCoordinateClass hk a hn W.val V.val C∈
        gramIntrinsicCleanCoordinateClasses (gramClosedIntervalGluedPattern hk a hn p q W V) ↔
      C∈gramIntrinsicCleanCoordinateClasses (gramMinimalPattern W) := by
  induction C using Quotient.inductionOn with
  | h c =>
    rcases c with ⟨e,u⟩
    erw [gramGluedLocalCoordinateClass_mk]
    change Quotient.mk (gramClosedIntervalGluedPattern hk a hn p q W V).coordinate
      (gramLocalCyclicEdge hk a hn e,u)∈_ ↔ _
    erw [gramIntrinsicCleanCoordinateClass_at_edge_iff,
      gramIntrinsicCleanCoordinateClass_at_edge_iff]
    erw [gramIntrinsicCleanBlock_pair_iff _ (gramClosedIntervalGluedPairing hk a hn p q W V) rfl,
      gramIntrinsicCleanBlock_pair_iff _ (gramMinimalPairing W) rfl]
    erw [←gramGluedLocalCoordinateClass_mk hk a hn W.val V.val (e,0),
      ←gramGluedLocalCoordinateClass_mk hk a hn W.val V.val (e,1)]
    erw [gramGluedLocalCoordinate_support_eq_iff,
      gramGluedLocalCoordinateSupport_degree_zero_or_two_iff hk a hn hn0 hq0 p q W V hclose]
    rfl

theorem gramGluedExteriorCoordinateClass_clean_iff {k n : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val)).r
      (gramChronologicalEdgeAt hk a n) a)
    (C : Quotient (gramMinimalPattern V).coordinate) :
    gramGluedExteriorCoordinateClass hk a hn W.val V.val C∈
        gramIntrinsicCleanCoordinateClasses (gramClosedIntervalGluedPattern hk a hn p q W V) ↔
      C∈gramIntrinsicCleanCoordinateClasses (gramMinimalPattern V) := by
  induction C using Quotient.inductionOn with
  | h c =>
    rcases c with ⟨e,u⟩
    erw [gramGluedExteriorCoordinateClass_mk]
    change Quotient.mk (gramClosedIntervalGluedPattern hk a hn p q W V).coordinate
      (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) e,u)∈_ ↔ _
    erw [gramIntrinsicCleanCoordinateClass_at_edge_iff,
      gramIntrinsicCleanCoordinateClass_at_edge_iff]
    erw [gramIntrinsicCleanBlock_pair_iff _ (gramClosedIntervalGluedPairing hk a hn p q W V) rfl,
      gramIntrinsicCleanBlock_pair_iff _ (gramMinimalPairing V) rfl]
    erw [←gramGluedExteriorCoordinateClass_mk hk a hn W.val V.val (e,0),
      ←gramGluedExteriorCoordinateClass_mk hk a hn W.val V.val (e,1)]
    erw [gramGluedExteriorCoordinate_support_eq_iff,
      gramGluedExteriorCoordinateSupport_degree_zero_or_two_iff hk a hn hn0 hq0 p q W V hclose]
    rfl

/-- This is equality of the actual dirty coordinate domain, with its
literal exterior class embedding. All local classes are clean because the
inserted matching is genuinely leading. -/
theorem gramGluedIntrinsicDirtyCoordinateClasses_eq_exterior {k n : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hδ : gramDimensionDeficit p=0) :
    gramIntrinsicDirtyCoordinateClasses (gramClosedIntervalGluedPattern hk a hn p q W V)=
      (gramIntrinsicDirtyCoordinateClasses (gramMinimalPattern V)).image
        (gramGluedExteriorCoordinateClass hk a hn W.val V.val) := by
  let hclose := gramClosedIntervalGlue_root_connected_of_zero_deficit hk a hn hn0 p W hδ V.val
  have hmin := gramMinimalPattern_eq_of_zero_deficit p W hn0 hδ
  have hδmin : gramDimensionDeficit (gramMinimalPattern W)=0 := by rw [hmin];exact hδ
  have hclean := gramIntrinsicCleanCoordinateClasses_eq_univ_of_zero_deficit
    (gramMinimalPattern W) (gramMinimalPairing W) hn0 hδmin
  ext C
  constructor
  · intro hC
    obtain ⟨D,rfl⟩ := (gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val).symm.surjective C
    cases D with
    | inl D =>
      have hD : D∈gramIntrinsicCleanCoordinateClasses (gramMinimalPattern W) := by
        rw [hclean]
        exact Finset.mem_univ D
      have hg := (gramGluedLocalCoordinateClass_clean_iff hk a hn hn0 hq0 p q W V hclose D).mpr hD
      exact False.elim ((mem_gramIntrinsicDirtyCoordinateClasses _ _).mp hC hg)
    | inr D =>
      refine Finset.mem_image.mpr ⟨D,?_,rfl⟩
      apply (mem_gramIntrinsicDirtyCoordinateClasses _ _).mpr
      intro hD
      have hg := (gramGluedExteriorCoordinateClass_clean_iff hk a hn hn0 hq0 p q W V hclose D).mpr hD
      exact (mem_gramIntrinsicDirtyCoordinateClasses _ _).mp hC hg
  · intro hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    apply (mem_gramIntrinsicDirtyCoordinateClasses _ _).mpr
    intro hg
    have hd := (gramGluedExteriorCoordinateClass_clean_iff hk a hn hn0 hq0 p q W V hclose D).mp hg
    exact (mem_gramIntrinsicDirtyCoordinateClasses _ _).mp hD hd

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `intrinsic_blocks` -/

section

/-! # Exact intrinsic block split of actual interval gluing

Each intrinsic block is the image of exactly one genuine block of one
piece. The class image maps are literal, including clean one-edge loops.
No new gluing choice, support hypothesis, or count estimate is inserted.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance gluedBlockQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

section
variable {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
variable (p : GramWickPattern n) (q : GramWickPattern (k-n))
variable (W : GramPatternPairing p) (V : GramPatternPairing q)
variable (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val)).r
  (gramChronologicalEdgeAt hk a n) a)

include hn0 hq0 hclose

noncomputable def gramGluedLocalIntrinsicBlock (B : GramIntrinsicCleanBlocks (gramMinimalPattern W)) :
    GramIntrinsicCleanBlocks (gramClosedIntervalGluedPattern hk a hn p q W V) := by
  let f := gramGluedLocalCoordinateClass hk a hn W.val V.val
  let e := Classical.choose (gramIntrinsicCleanBlockEdges_nonempty (gramMinimalPattern W) B)
  have he := Classical.choose_spec (gramIntrinsicCleanBlockEdges_nonempty (gramMinimalPattern W) B)
  have hp := gramIntrinsicCleanBlock_edge_pair (gramMinimalPattern W) B e he
  have h0 : Quotient.mk (gramMinimalPattern W).coordinate (e,0)∈B.val := by
    rw [←hp]
    exact Finset.mem_insert_self _ _
  have hc : Quotient.mk (gramMinimalPattern W).coordinate (e,0)∈
      gramIntrinsicCleanCoordinateClasses (gramMinimalPattern W) :=
    (mem_gramIntrinsicCleanCoordinateClasses _ _).mpr ⟨B,h0⟩
  have hg := (gramGluedLocalCoordinateClass_clean_iff hk a hn hn0 hq0 p q W V hclose _).mpr hc
  erw [gramGluedLocalCoordinateClass_mk] at hg
  have hgp := (gramIntrinsicCleanCoordinateClass_at_edge_iff
    (gramClosedIntervalGluedPattern hk a hn p q W V) (gramLocalCyclicEdge hk a hn e) 0).mp hg
  have himage : B.val.image f=
      ({Quotient.mk (gramClosedIntervalGluedPattern hk a hn p q W V).coordinate
          (gramLocalCyclicEdge hk a hn e,0),
        Quotient.mk (gramClosedIntervalGluedPattern hk a hn p q W V).coordinate
          (gramLocalCyclicEdge hk a hn e,1)} : Finset _) := by
    dsimp only [f]
    erw [←hp,Finset.image_insert,Finset.image_singleton,
      gramGluedLocalCoordinateClass_mk,gramGluedLocalCoordinateClass_mk]
    try rfl
  refine ⟨B.val.image f,?_⟩
  erw [himage]
  exact hgp

@[simp] theorem gramGluedLocalIntrinsicBlock_classes
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W)) :
    (gramGluedLocalIntrinsicBlock hk a hn hn0 hq0 p q W V hclose B).val=
      B.val.image (gramGluedLocalCoordinateClass hk a hn W.val V.val) := rfl

noncomputable def gramGluedExteriorIntrinsicBlock (B : GramIntrinsicCleanBlocks (gramMinimalPattern V)) :
    GramIntrinsicCleanBlocks (gramClosedIntervalGluedPattern hk a hn p q W V) := by
  let f := gramGluedExteriorCoordinateClass hk a hn W.val V.val
  let e := Classical.choose (gramIntrinsicCleanBlockEdges_nonempty (gramMinimalPattern V) B)
  have he := Classical.choose_spec (gramIntrinsicCleanBlockEdges_nonempty (gramMinimalPattern V) B)
  have hp := gramIntrinsicCleanBlock_edge_pair (gramMinimalPattern V) B e he
  have h0 : Quotient.mk (gramMinimalPattern V).coordinate (e,0)∈B.val := by
    rw [←hp]
    exact Finset.mem_insert_self _ _
  have hc : Quotient.mk (gramMinimalPattern V).coordinate (e,0)∈
      gramIntrinsicCleanCoordinateClasses (gramMinimalPattern V) :=
    (mem_gramIntrinsicCleanCoordinateClasses _ _).mpr ⟨B,h0⟩
  have hg := (gramGluedExteriorCoordinateClass_clean_iff hk a hn hn0 hq0 p q W V hclose _).mpr hc
  erw [gramGluedExteriorCoordinateClass_mk] at hg
  have hgp := (gramIntrinsicCleanCoordinateClass_at_edge_iff
    (gramClosedIntervalGluedPattern hk a hn p q W V)
      (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) e) 0).mp hg
  have himage : B.val.image f=
      ({Quotient.mk (gramClosedIntervalGluedPattern hk a hn p q W V).coordinate
          (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) e,0),
        Quotient.mk (gramClosedIntervalGluedPattern hk a hn p q W V).coordinate
          (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) e,1)} : Finset _) := by
    dsimp only [f]
    erw [←hp,Finset.image_insert,Finset.image_singleton,
      gramGluedExteriorCoordinateClass_mk,gramGluedExteriorCoordinateClass_mk]
    try rfl
  refine ⟨B.val.image f,?_⟩
  erw [himage]
  exact hgp

@[simp] theorem gramGluedExteriorIntrinsicBlock_classes
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern V)) :
    (gramGluedExteriorIntrinsicBlock hk a hn hn0 hq0 p q W V hclose B).val=
      B.val.image (gramGluedExteriorCoordinateClass hk a hn W.val V.val) := rfl

theorem gramGluedLocalIntrinsicBlock_injective :
    Function.Injective (gramGluedLocalIntrinsicBlock hk a hn hn0 hq0 p q W V hclose) := by
  intro B D h
  apply Subtype.ext
  have hh := congrArg Subtype.val h
  exact Finset.image_injective (gramGluedLocalCoordinateClass hk a hn W.val V.val).injective hh

theorem gramGluedExteriorIntrinsicBlock_injective :
    Function.Injective (gramGluedExteriorIntrinsicBlock hk a hn hn0 hq0 p q W V hclose) := by
  intro B D h
  apply Subtype.ext
  have hh := congrArg Subtype.val h
  exact Finset.image_injective (gramGluedExteriorCoordinateClass hk a hn W.val V.val).injective hh

theorem gramGluedIntrinsicBlock_no_cross
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
    (D : GramIntrinsicCleanBlocks (gramMinimalPattern V)) :
    gramGluedLocalIntrinsicBlock hk a hn hn0 hq0 p q W V hclose B ≠
      gramGluedExteriorIntrinsicBlock hk a hn hn0 hq0 p q W V hclose D := by
  intro h
  obtain ⟨C,hC⟩ := gramIntrinsicCleanBlock_nonempty (gramMinimalPattern W) B
  have hm : gramGluedLocalCoordinateClass hk a hn W.val V.val C∈
      (gramGluedLocalIntrinsicBlock hk a hn hn0 hq0 p q W V hclose B).val :=
    Finset.mem_image.mpr ⟨C,hC,rfl⟩
  erw [h,gramGluedExteriorIntrinsicBlock_classes] at hm
  obtain ⟨E,hE,he⟩ := Finset.mem_image.mp hm
  exact gramGluedCoordinateClass_no_cross hk a hn W.val V.val C E he.symm

noncomputable def gramGluedIntrinsicBlockMap :
    GramIntrinsicCleanBlocks (gramMinimalPattern W) ⊕ GramIntrinsicCleanBlocks (gramMinimalPattern V) →
      GramIntrinsicCleanBlocks (gramClosedIntervalGluedPattern hk a hn p q W V) :=
  Sum.elim (gramGluedLocalIntrinsicBlock hk a hn hn0 hq0 p q W V hclose)
    (gramGluedExteriorIntrinsicBlock hk a hn hn0 hq0 p q W V hclose)

theorem gramGluedIntrinsicBlockMap_bijective :
    Function.Bijective (gramGluedIntrinsicBlockMap hk a hn hn0 hq0 p q W V hclose) := by
  constructor
  · intro x y h
    cases x with
    | inl B =>
      cases y with
      | inl D =>
        exact congrArg Sum.inl
          (gramGluedLocalIntrinsicBlock_injective hk a hn hn0 hq0 p q W V hclose h)
      | inr D =>
        exact False.elim
          (gramGluedIntrinsicBlock_no_cross hk a hn hn0 hq0 p q W V hclose B D h)
    | inr B =>
      cases y with
      | inl D =>
        exact False.elim
          (gramGluedIntrinsicBlock_no_cross hk a hn hn0 hq0 p q W V hclose D B h.symm)
      | inr D =>
        exact congrArg Sum.inr
          (gramGluedExteriorIntrinsicBlock_injective hk a hn hn0 hq0 p q W V hclose h)
  · intro B
    obtain ⟨C,hC⟩ := gramIntrinsicCleanBlock_nonempty
      (gramClosedIntervalGluedPattern hk a hn p q W V) B
    obtain ⟨D,hD⟩ := (gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val).symm.surjective C
    cases D with
    | inl D =>
      have hD' : gramGluedLocalCoordinateClass hk a hn W.val V.val D=C := hD
      have hg : gramGluedLocalCoordinateClass hk a hn W.val V.val D∈
          gramIntrinsicCleanCoordinateClasses (gramClosedIntervalGluedPattern hk a hn p q W V) := by
        erw [hD']
        exact (mem_gramIntrinsicCleanCoordinateClasses _ _).mpr ⟨B,hC⟩
      have hl := (gramGluedLocalCoordinateClass_clean_iff hk a hn hn0 hq0 p q W V hclose D).mp hg
      obtain ⟨A,hA⟩ := (mem_gramIntrinsicCleanCoordinateClasses _ _).mp hl
      refine ⟨.inl A,?_⟩
      exact gramIntrinsicCleanBlock_eq_of_common_class _ _ B C
        (hD' ▸ (Finset.mem_image.mpr ⟨D,hA,rfl⟩)) hC
    | inr D =>
      have hD' : gramGluedExteriorCoordinateClass hk a hn W.val V.val D=C := hD
      have hg : gramGluedExteriorCoordinateClass hk a hn W.val V.val D∈
          gramIntrinsicCleanCoordinateClasses (gramClosedIntervalGluedPattern hk a hn p q W V) := by
        erw [hD']
        exact (mem_gramIntrinsicCleanCoordinateClasses _ _).mpr ⟨B,hC⟩
      have hl := (gramGluedExteriorCoordinateClass_clean_iff hk a hn hn0 hq0 p q W V hclose D).mp hg
      obtain ⟨A,hA⟩ := (mem_gramIntrinsicCleanCoordinateClasses _ _).mp hl
      refine ⟨.inr A,?_⟩
      exact gramIntrinsicCleanBlock_eq_of_common_class _ _ B C
        (hD' ▸ (Finset.mem_image.mpr ⟨D,hA,rfl⟩)) hC

noncomputable def gramGluedIntrinsicBlockEquiv :
    GramIntrinsicCleanBlocks (gramClosedIntervalGluedPattern hk a hn p q W V) ≃
      GramIntrinsicCleanBlocks (gramMinimalPattern W) ⊕ GramIntrinsicCleanBlocks (gramMinimalPattern V) :=
  (Equiv.ofBijective (gramGluedIntrinsicBlockMap hk a hn hn0 hq0 p q W V hclose)
    (gramGluedIntrinsicBlockMap_bijective hk a hn hn0 hq0 p q W V hclose)).symm

theorem gramGluedIntrinsicBlocks_card :
    Nat.card (GramIntrinsicCleanBlocks (gramClosedIntervalGluedPattern hk a hn p q W V))=
      Nat.card (GramIntrinsicCleanBlocks (gramMinimalPattern W))+
        Nat.card (GramIntrinsicCleanBlocks (gramMinimalPattern V)) := by
  rw [Nat.card_congr (gramGluedIntrinsicBlockEquiv hk a hn hn0 hq0 p q W V hclose),Nat.card_sum]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `intrinsic_incidence_supports` -/

section

/-! # Actual incidence supports of the inserted intrinsic pieces

The full original support and both endpoint incidences are retained. Each
piece's active sample set is its literal sample-class image, intrinsic
block edges are its original edge image, and dirty original edges come
only from the exterior after an actual leading insertion.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance gluedIncidenceSupportQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

section
variable {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
variable (p : GramWickPattern n) (q : GramWickPattern (k-n))
variable (W : GramPatternPairing p) (V : GramPatternPairing q)
variable (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val)).r
  (gramChronologicalEdgeAt hk a n) a)
include hn0 hq0 hclose

theorem gramGluedLocalActiveSamples (F : Finset (Fin n)) :
    gramActiveSamples (gramClosedIntervalGluedPattern hk a hn p q W V)
        (F.image (gramLocalCyclicEdge hk a hn))=
      (gramActiveSamples (gramMinimalPattern W) F).image
        (gramGluedSampleLocalClass hk a hn W.val V.val hclose) := by
  ext T
  constructor
  · intro hT
    have hp := (mem_gramActiveSamples _ _ T).mp hT
    by_cases hr : T∈Set.range (gramGluedSampleLocalClass hk a hn W.val V.val hclose)
    · obtain ⟨S,rfl⟩ := hr
      refine Finset.mem_image.mpr ⟨S,?_,rfl⟩
      apply (mem_gramActiveSamples (gramMinimalPattern W) F S).mpr
      simpa only [gramGluedLocalSupport_degree hk a hn hn0 hq0 p q W V hclose F S] using hp
    · have hz := gramGluedLocalSupport_degree_eq_zero_of_not_mem_range hk a hn p q W V hclose F T hr
      omega
  · intro hT
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hT
    apply (mem_gramActiveSamples _ _ _).mpr
    have hp := (mem_gramActiveSamples (gramMinimalPattern W) F S).mp hS
    simpa only [gramGluedLocalSupport_degree hk a hn hn0 hq0 p q W V hclose F S] using hp

theorem gramGluedExteriorActiveSamples (F : Finset (Fin (k-n))) :
    gramActiveSamples (gramClosedIntervalGluedPattern hk a hn p q W V)
        (F.image (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)))=
      (gramActiveSamples (gramMinimalPattern V) F).image
        (gramGluedSampleExteriorClass hk a hn W.val V.val hclose) := by
  ext T
  constructor
  · intro hT
    have hp := (mem_gramActiveSamples _ _ T).mp hT
    by_cases hr : T∈Set.range (gramGluedSampleExteriorClass hk a hn W.val V.val hclose)
    · obtain ⟨S,rfl⟩ := hr
      refine Finset.mem_image.mpr ⟨S,?_,rfl⟩
      apply (mem_gramActiveSamples (gramMinimalPattern V) F S).mpr
      simpa only [gramGluedExteriorSupport_degree hk a hn hn0 hq0 p q W V hclose F S] using hp
    · have hz := gramGluedExteriorSupport_degree_eq_zero_of_not_mem_range hk a hn p q W V hclose F T hr
      omega
  · intro hT
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hT
    apply (mem_gramActiveSamples _ _ _).mpr
    have hp := (mem_gramActiveSamples (gramMinimalPattern V) F S).mp hS
    simpa only [gramGluedExteriorSupport_degree hk a hn hn0 hq0 p q W V hclose F S] using hp

theorem gramGluedLocalIntrinsicBlock_edges
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W)) :
    gramIntrinsicCleanBlockEdges (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedLocalIntrinsicBlock hk a hn hn0 hq0 p q W V hclose B)=
      (gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B).image (gramLocalCyclicEdge hk a hn) := by
  obtain ⟨C,hC⟩ := gramIntrinsicCleanBlock_nonempty (gramMinimalPattern W) B
  have hm : gramGluedLocalCoordinateClass hk a hn W.val V.val C∈
      (gramGluedLocalIntrinsicBlock hk a hn hn0 hq0 p q W V hclose B).val :=
    Finset.mem_image.mpr ⟨C,hC,rfl⟩
  erw [gramIntrinsicCleanBlockEdges_eq_support _ _ _ hm,
    gramGluedLocalCoordinateClass_support,
    gramIntrinsicCleanBlockEdges_eq_support _ _ _ hC]
  try rfl

theorem gramGluedExteriorIntrinsicBlock_edges
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern V)) :
    gramIntrinsicCleanBlockEdges (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedExteriorIntrinsicBlock hk a hn hn0 hq0 p q W V hclose B)=
      (gramIntrinsicCleanBlockEdges (gramMinimalPattern V) B).image
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)) := by
  obtain ⟨C,hC⟩ := gramIntrinsicCleanBlock_nonempty (gramMinimalPattern V) B
  have hm : gramGluedExteriorCoordinateClass hk a hn W.val V.val C∈
      (gramGluedExteriorIntrinsicBlock hk a hn hn0 hq0 p q W V hclose B).val :=
    Finset.mem_image.mpr ⟨C,hC,rfl⟩
  erw [gramIntrinsicCleanBlockEdges_eq_support _ _ _ hm,
    gramGluedExteriorCoordinateClass_support,
    gramIntrinsicCleanBlockEdges_eq_support _ _ _ hC]
  try rfl

theorem gramGluedLocalDirtyEdge_iff (i : Fin n) :
    gramLocalCyclicEdge hk a hn i∈gramIntrinsicDirtyOriginalEdges
        (gramClosedIntervalGluedPattern hk a hn p q W V) ↔
      i∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W) := by
  have hc := gramGluedLocalCoordinateClass_clean_iff hk a hn hn0 hq0 p q W V hclose
    (Quotient.mk (gramMinimalPattern W).coordinate (i,0))
  erw [gramGluedLocalCoordinateClass_mk] at hc
  exact (gramIntrinsicDirtyOriginalEdges_iff_dirty_class _ _ 0).trans
    ((mem_gramIntrinsicDirtyCoordinateClasses _ _).trans
      ((not_congr hc).trans ((mem_gramIntrinsicDirtyCoordinateClasses _ _).symm.trans
        (gramIntrinsicDirtyOriginalEdges_iff_dirty_class _ _ 0).symm)))

theorem gramGluedExteriorDirtyEdge_iff (i : Fin (k-n)) :
    gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) i∈
        gramIntrinsicDirtyOriginalEdges (gramClosedIntervalGluedPattern hk a hn p q W V) ↔
      i∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern V) := by
  have hc := gramGluedExteriorCoordinateClass_clean_iff hk a hn hn0 hq0 p q W V hclose
    (Quotient.mk (gramMinimalPattern V).coordinate (i,0))
  erw [gramGluedExteriorCoordinateClass_mk] at hc
  exact (gramIntrinsicDirtyOriginalEdges_iff_dirty_class _ _ 0).trans
    ((mem_gramIntrinsicDirtyCoordinateClasses _ _).trans
      ((not_congr hc).trans ((mem_gramIntrinsicDirtyCoordinateClasses _ _).symm.trans
        (gramIntrinsicDirtyOriginalEdges_iff_dirty_class _ _ 0).symm)))

end

/-- Actual leading words have no uncovered original edge, including the
one-edge clean loop. No sample-containing far-component premise occurs. -/
theorem gramIntrinsicDirtyOriginalEdges_eq_empty_of_zero_deficit {n : ℕ}
    (p : GramWickPattern n) (W : GramPatternPairing p) (hn : 0 < n)
    (hδ : gramDimensionDeficit p=0) : gramIntrinsicDirtyOriginalEdges p=∅ := by
  have hall := gramIntrinsicCleanCoordinateClasses_eq_univ_of_zero_deficit p W hn hδ
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hc := (gramIntrinsicDirtyOriginalEdges_iff_dirty_class p i 0).mp hi
  have hnclean := (mem_gramIntrinsicDirtyCoordinateClasses p _).mp hc
  rw [hall] at hnclean
  exact hnclean (Finset.mem_univ _)

theorem gramGluedIntrinsicDirtyOriginalEdges_eq_exterior {k n : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hδ : gramDimensionDeficit p=0) :
    gramIntrinsicDirtyOriginalEdges (gramClosedIntervalGluedPattern hk a hn p q W V)=
      (gramIntrinsicDirtyOriginalEdges (gramMinimalPattern V)).image
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)) := by
  let hclose := gramClosedIntervalGlue_root_connected_of_zero_deficit hk a hn hn0 p W hδ V.val
  have hmin := gramMinimalPattern_eq_of_zero_deficit p W hn0 hδ
  have hδmin : gramDimensionDeficit (gramMinimalPattern W)=0 := by rw [hmin];exact hδ
  have hempty := gramIntrinsicDirtyOriginalEdges_eq_empty_of_zero_deficit
    (gramMinimalPattern W) (gramMinimalPairing W) hn0 hδmin
  ext e
  constructor
  · intro he
    obtain ⟨i,rfl⟩ := (gramClosedIntervalEdgeEquiv hk a hn).surjective e
    cases i with
    | inl i =>
      have hi := (gramGluedLocalDirtyEdge_iff hk a hn hn0 hq0 p q W V hclose i).mp he
      rw [hempty] at hi
      simp at hi
    | inr i =>
      exact Finset.mem_image.mpr ⟨i,
        (gramGluedExteriorDirtyEdge_iff hk a hn hn0 hq0 p q W V hclose i).mp he,rfl⟩
  · intro he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact (gramGluedExteriorDirtyEdge_iff hk a hn hn0 hq0 p q W V hclose i).mpr hi

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `intrinsic_block_maps` -/

section

/-! # Literal maps of all intrinsic incidence blocks under leading insertion

Clean blocks use their exact class-pair images. An exterior dirty block
uses the same original edge in the exterior interval. The leading local
word has no dirty original edge, which is proved rather than assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance gluedBlockMapQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

section
variable {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
variable (p : GramWickPattern n) (q : GramWickPattern (k-n))
variable (W : GramPatternPairing p) (V : GramPatternPairing q)
variable (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val)).r
  (gramChronologicalEdgeAt hk a n) a)
include hn0 hq0 hclose

private theorem local_minimal_dirty_impossible (hδ : gramDimensionDeficit p=0)
    (i : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)) : False := by
  have hmin := gramMinimalPattern_eq_of_zero_deficit p W hn0 hδ
  have hz : gramDimensionDeficit (gramMinimalPattern W)=0 := by rw [hmin];exact hδ
  have he := gramIntrinsicDirtyOriginalEdges_eq_empty_of_zero_deficit
    (gramMinimalPattern W) (gramMinimalPairing W) hn0 hz
  have hi : i.val∈(∅ : Finset (Fin n)) :=
    (congrArg (fun F : Finset (Fin n) => i.val∈F) he).mp i.property
  simp at hi

noncomputable def gramGluedExteriorDirtyEdge :
    gramIntrinsicDirtyOriginalEdges (gramMinimalPattern V) ↪
      gramIntrinsicDirtyOriginalEdges (gramClosedIntervalGluedPattern hk a hn p q W V) where
  toFun i := ⟨gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) i.val,
    (gramGluedExteriorDirtyEdge_iff hk a hn hn0 hq0 p q W V hclose i.val).mpr i.property⟩
  inj' := by
    intro i j h
    apply Subtype.ext
    exact (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)).injective
      (congrArg Subtype.val h)

@[simp] theorem gramGluedExteriorDirtyEdge_val
    (i : gramIntrinsicDirtyOriginalEdges (gramMinimalPattern V)) :
    (gramGluedExteriorDirtyEdge hk a hn hn0 hq0 p q W V hclose i).val=
      gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) i.val := rfl

noncomputable def gramGluedLocalDamagedBlock (hδ : gramDimensionDeficit p=0) :
    GramIntrinsicDamagedBlock (gramMinimalPattern W) →
      GramIntrinsicDamagedBlock (gramClosedIntervalGluedPattern hk a hn p q W V)
  | .inl B => .inl (gramGluedLocalIntrinsicBlock hk a hn hn0 hq0 p q W V hclose B)
  | .inr i => False.elim (local_minimal_dirty_impossible hk a hn hn0 hq0 p q W V hclose hδ i)

noncomputable def gramGluedExteriorDamagedBlock :
    GramIntrinsicDamagedBlock (gramMinimalPattern V) →
      GramIntrinsicDamagedBlock (gramClosedIntervalGluedPattern hk a hn p q W V)
  | .inl B => .inl (gramGluedExteriorIntrinsicBlock hk a hn hn0 hq0 p q W V hclose B)
  | .inr i => .inr (gramGluedExteriorDirtyEdge hk a hn hn0 hq0 p q W V hclose i)

theorem gramGluedLocalDamagedBlock_injective (hδ : gramDimensionDeficit p=0) :
    Function.Injective (gramGluedLocalDamagedBlock hk a hn hn0 hq0 p q W V hclose hδ) := by
  intro B D h
  cases B with
  | inl B =>
    cases D with
    | inl D =>
      exact congrArg Sum.inl (gramGluedLocalIntrinsicBlock_injective
        hk a hn hn0 hq0 p q W V hclose (Sum.inl.inj h))
    | inr i => exact False.elim (local_minimal_dirty_impossible hk a hn hn0 hq0 p q W V hclose hδ i)
  | inr i => exact False.elim (local_minimal_dirty_impossible hk a hn hn0 hq0 p q W V hclose hδ i)

theorem gramGluedExteriorDamagedBlock_injective :
    Function.Injective (gramGluedExteriorDamagedBlock hk a hn hn0 hq0 p q W V hclose) := by
  intro B D h
  cases B with
  | inl B =>
    cases D with
    | inl D =>
      exact congrArg Sum.inl (gramGluedExteriorIntrinsicBlock_injective
        hk a hn hn0 hq0 p q W V hclose (Sum.inl.inj h))
    | inr i => cases h
  | inr i =>
    cases D with
    | inl D => cases h
    | inr j =>
      exact congrArg Sum.inr ((gramGluedExteriorDirtyEdge hk a hn hn0 hq0 p q W V hclose).injective
        (Sum.inr.inj h))

theorem gramGluedDamagedBlock_no_cross (hδ : gramDimensionDeficit p=0)
    (B : GramIntrinsicDamagedBlock (gramMinimalPattern W))
    (D : GramIntrinsicDamagedBlock (gramMinimalPattern V)) :
    gramGluedLocalDamagedBlock hk a hn hn0 hq0 p q W V hclose hδ B ≠
      gramGluedExteriorDamagedBlock hk a hn hn0 hq0 p q W V hclose D := by
  intro h
  cases B with
  | inr i => exact local_minimal_dirty_impossible hk a hn hn0 hq0 p q W V hclose hδ i
  | inl B =>
    cases D with
    | inr i => cases h
    | inl D =>
      exact gramGluedIntrinsicBlock_no_cross hk a hn hn0 hq0 p q W V hclose B D (Sum.inl.inj h)

theorem gramGluedDamagedBlocks_cover (hδ : gramDimensionDeficit p=0)
    (B : GramIntrinsicDamagedBlock (gramClosedIntervalGluedPattern hk a hn p q W V)) :
    (∃ D,gramGluedLocalDamagedBlock hk a hn hn0 hq0 p q W V hclose hδ D=B) ∨
      ∃ D,gramGluedExteriorDamagedBlock hk a hn hn0 hq0 p q W V hclose D=B := by
  cases B with
  | inl B =>
    obtain ⟨D,hD⟩ := (gramGluedIntrinsicBlockMap_bijective hk a hn hn0 hq0 p q W V hclose).surjective B
    cases D with
    | inl D => exact Or.inl ⟨.inl D,congrArg Sum.inl hD⟩
    | inr D => exact Or.inr ⟨.inl D,congrArg Sum.inl hD⟩
  | inr i =>
    have hi : i.val∈(gramIntrinsicDirtyOriginalEdges (gramMinimalPattern V)).image
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)) :=
      (congrArg (fun F : Finset (Fin k) => i.val∈F)
        (gramGluedIntrinsicDirtyOriginalEdges_eq_exterior hk a hn hn0 hq0 p q W V hδ)).mp i.property
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hi
    exact Or.inr ⟨.inr ⟨j,hj⟩,congrArg Sum.inr (Subtype.ext he)⟩

theorem gramGluedLocalDamagedBlock_edges (hδ : gramDimensionDeficit p=0)
    (B : GramIntrinsicDamagedBlock (gramMinimalPattern W)) :
    gramIntrinsicDamagedBlockEdges (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedLocalDamagedBlock hk a hn hn0 hq0 p q W V hclose hδ B)=
      (gramIntrinsicDamagedBlockEdges (gramMinimalPattern W) B).image (gramLocalCyclicEdge hk a hn) := by
  cases B with
  | inl B => exact gramGluedLocalIntrinsicBlock_edges hk a hn hn0 hq0 p q W V hclose B
  | inr i => exact False.elim (local_minimal_dirty_impossible hk a hn hn0 hq0 p q W V hclose hδ i)

theorem gramGluedExteriorDamagedBlock_edges
    (B : GramIntrinsicDamagedBlock (gramMinimalPattern V)) :
    gramIntrinsicDamagedBlockEdges (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedExteriorDamagedBlock hk a hn hn0 hq0 p q W V hclose B)=
      (gramIntrinsicDamagedBlockEdges (gramMinimalPattern V) B).image
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)) := by
  cases B with
  | inl B => exact gramGluedExteriorIntrinsicBlock_edges hk a hn hn0 hq0 p q W V hclose B
  | inr i =>
    simp only [gramGluedExteriorDamagedBlock,gramIntrinsicDamagedBlockEdges,
      gramGluedExteriorDirtyEdge_val,Finset.image_singleton]

theorem gramGluedLocalDamagedBlock_samples (hδ : gramDimensionDeficit p=0)
    (B : GramIntrinsicDamagedBlock (gramMinimalPattern W)) :
    gramIntrinsicDamagedBlockSamples (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedLocalDamagedBlock hk a hn hn0 hq0 p q W V hclose hδ B)=
      (gramIntrinsicDamagedBlockSamples (gramMinimalPattern W) B).image
        (gramGluedSampleLocalClass hk a hn W.val V.val hclose) := by
  unfold gramIntrinsicDamagedBlockSamples
  erw [gramGluedLocalDamagedBlock_edges hk a hn hn0 hq0 p q W V hclose hδ B,
    gramGluedLocalActiveSamples hk a hn hn0 hq0 p q W V hclose
      (gramIntrinsicDamagedBlockEdges (gramMinimalPattern W) B)]
  try rfl

theorem gramGluedExteriorDamagedBlock_samples
    (B : GramIntrinsicDamagedBlock (gramMinimalPattern V)) :
    gramIntrinsicDamagedBlockSamples (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedExteriorDamagedBlock hk a hn hn0 hq0 p q W V hclose B)=
      (gramIntrinsicDamagedBlockSamples (gramMinimalPattern V) B).image
        (gramGluedSampleExteriorClass hk a hn W.val V.val hclose) := by
  unfold gramIntrinsicDamagedBlockSamples
  erw [gramGluedExteriorDamagedBlock_edges hk a hn hn0 hq0 p q W V hclose B,
    gramGluedExteriorActiveSamples hk a hn hn0 hq0 p q W V hclose
      (gramIntrinsicDamagedBlockEdges (gramMinimalPattern V) B)]
  try rfl

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
