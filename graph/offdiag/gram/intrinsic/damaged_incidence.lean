import graph.offdiag.gram.coordinate.support_connected
import graph.offdiag.gram.clean.coordinate_classes
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Damaged incidence

This module collects the following parts, each in its own section:

- `clean_blocks`: Intrinsic unordered clean twin blocks
- `clean_classes`: The actual intrinsic dirty coordinate domain has size at most 3 delta
- `damaged_incidence`: The intrinsic damaged incidence network, including dirty loops
-/

/-! ## `clean_blocks` -/

section

/-! # Intrinsic unordered clean twin blocks

A block is an actual unordered pair of coordinate classes with the same
nonempty connected two-regular support. This definition uses no discovery
tree anchor. Old anchor-clean blocks embed into it for generated coordinate
kernels. Every original edge in such a support has precisely its two block
classes, including the legitimate one-edge sample-loop case.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance intrinsicBlockQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

def GramIntrinsicCleanBlock {k : ℕ} (p : GramWickPattern k)
    (B : Finset (Quotient p.coordinate)) : Prop :=
  B.card=2 ∧ ∀ C∈B,
    (coordinateEdgeSupport p C).Nonempty ∧ GramSupportConnected p (coordinateEdgeSupport p C) ∧
      (∀ S : Quotient p.sample,gramSampleDegree p (coordinateEdgeSupport p C) S=0 ∨
        gramSampleDegree p (coordinateEdgeSupport p C) S=2) ∧
      ∀ D∈B,coordinateEdgeSupport p D=coordinateEdgeSupport p C

abbrev GramIntrinsicCleanBlocks {k : ℕ} (p : GramWickPattern k) :=
  {B : Finset (Quotient p.coordinate) // GramIntrinsicCleanBlock p B}

noncomputable instance gramIntrinsicCleanBlocksFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCleanBlocks p) := Fintype.ofFinite _

theorem gramIntrinsicCleanBlock_nonempty {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) : B.val.Nonempty := by
  apply Finset.card_pos.mp
  rw [B.property.1]
  omega

noncomputable def gramIntrinsicCleanBlockClass {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) : Quotient p.coordinate :=
  Classical.choose (gramIntrinsicCleanBlock_nonempty p B)

theorem gramIntrinsicCleanBlockClass_mem {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) : gramIntrinsicCleanBlockClass p B∈B.val :=
  Classical.choose_spec (gramIntrinsicCleanBlock_nonempty p B)

noncomputable def gramIntrinsicCleanBlockEdges {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) : Finset (Fin k) :=
  coordinateEdgeSupport p (gramIntrinsicCleanBlockClass p B)

theorem gramIntrinsicCleanBlockEdges_eq_support {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) (C : Quotient p.coordinate) (hC : C∈B.val) :
    gramIntrinsicCleanBlockEdges p B=coordinateEdgeSupport p C :=
  (B.property.2 C hC).2.2.2 _ (gramIntrinsicCleanBlockClass_mem p B)

theorem gramIntrinsicCleanBlockEdges_nonempty {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) : (gramIntrinsicCleanBlockEdges p B).Nonempty :=
  (B.property.2 _ (gramIntrinsicCleanBlockClass_mem p B)).1

theorem gramIntrinsicCleanBlockEdges_connected {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) : GramSupportConnected p (gramIntrinsicCleanBlockEdges p B) :=
  (B.property.2 _ (gramIntrinsicCleanBlockClass_mem p B)).2.1

theorem gramIntrinsicCleanBlockEdges_degree_zero_or_two {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) (S : Quotient p.sample) :
    gramSampleDegree p (gramIntrinsicCleanBlockEdges p B) S=0 ∨
      gramSampleDegree p (gramIntrinsicCleanBlockEdges p B) S=2 :=
  (B.property.2 _ (gramIntrinsicCleanBlockClass_mem p B)).2.2.1 S

/-- Common twin support fills the two literal coordinate ports exactly. -/
theorem gramIntrinsicCleanBlock_edge_pair {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) (e : Fin k) (he : e∈gramIntrinsicCleanBlockEdges p B) :
    ({Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} :
      Finset (Quotient p.coordinate))=B.val := by
  have hsub : B.val⊆{Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} := by
    intro C hC
    have hm : e∈coordinateEdgeSupport p C := by
      rw [←gramIntrinsicCleanBlockEdges_eq_support p B C hC]
      exact he
    obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists p C e).mp hm
    fin_cases u
    · rw [←hu];exact Finset.mem_insert_self _ _
    · rw [←hu];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hne : Quotient.mk p.coordinate (e,0)≠Quotient.mk p.coordinate (e,1) :=
    fun h => p.coordinate_distinct e (Quotient.exact h)
  apply (Finset.eq_of_subset_of_card_le hsub _).symm
  simpa only [Finset.card_pair hne,B.property.1] using (le_refl (2 : ℕ))

theorem gramIntrinsicCleanBlock_eq_of_common_class {k : ℕ} (p : GramWickPattern k)
    (B D : GramIntrinsicCleanBlocks p) (C : Quotient p.coordinate)
    (hB : C∈B.val) (hD : C∈D.val) : B=D := by
  obtain ⟨e,he⟩ := gramCoordinateSupport_nonempty p C
  have heB : e∈gramIntrinsicCleanBlockEdges p B := by
    rw [gramIntrinsicCleanBlockEdges_eq_support p B C hB];exact he
  have heD : e∈gramIntrinsicCleanBlockEdges p D := by
    rw [gramIntrinsicCleanBlockEdges_eq_support p D C hD];exact he
  apply Subtype.ext
  exact (gramIntrinsicCleanBlock_edge_pair p B e heB).symm.trans
    (gramIntrinsicCleanBlock_edge_pair p D e heD)

theorem gramIntrinsicCleanBlockEdges_disjoint {k : ℕ} (p : GramWickPattern k)
    (B D : GramIntrinsicCleanBlocks p) (hne : B≠D) :
    Disjoint (gramIntrinsicCleanBlockEdges p B) (gramIntrinsicCleanBlockEdges p D) := by
  apply Finset.disjoint_left.mpr
  intro e heB heD
  apply hne
  apply Subtype.ext
  exact (gramIntrinsicCleanBlock_edge_pair p B e heB).symm.trans
    (gramIntrinsicCleanBlock_edge_pair p D e heD)

/-- Each old clean anchor gives a true unordered intrinsic twin block.
The generated-coordinate hypothesis is exactly what proves connectivity. -/
noncomputable def gramCleanAnchorIntrinsicBlock {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate)
    (e : gramCleanAnchorEdges p) : GramIntrinsicCleanBlocks p := by
  let C0 := Quotient.mk p.coordinate (e.val,0)
  let C1 := Quotient.mk p.coordinate (e.val,1)
  have hne : C0≠C1 := fun h => p.coordinate_distinct e.val (Quotient.exact h)
  refine ⟨{C0,C1},Finset.card_pair hne,?_⟩
  have hs (C : Quotient p.coordinate) (hC : C∈({C0,C1} : Finset _)) :
      coordinateEdgeSupport p C=gramCleanSupport p e.val := by
    have hh : C=C0 ∨ C=C1 := by simpa only [Finset.mem_insert,Finset.mem_singleton] using hC
    rcases hh with rfl|rfl
    · rfl
    · exact (gramCleanSupport_twins p W e.val e.property).symm
  intro C hC
  refine ⟨gramCoordinateSupport_nonempty p C,
    gramCoordinateSupport_connected_of_generated_coordinate p W hcoord C,?_,?_⟩
  · intro S
    rw [hs C hC]
    exact gramCleanSupport_degree_zero_or_two p W e.val e.property S
  · intro D hD
    exact (hs D hD).trans (hs C hC).symm

theorem gramCleanAnchorIntrinsicBlock_classes {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate)
    (e : gramCleanAnchorEdges p) :
    (gramCleanAnchorIntrinsicBlock p W hcoord e).val=
      {Quotient.mk p.coordinate (e.val,0),Quotient.mk p.coordinate (e.val,1)} := rfl

theorem gramCleanAnchorIntrinsicBlock_edges {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate)
    (e : gramCleanAnchorEdges p) :
    gramIntrinsicCleanBlockEdges p (gramCleanAnchorIntrinsicBlock p W hcoord e)=
      gramCleanSupport p e.val := by
  exact gramIntrinsicCleanBlockEdges_eq_support p (gramCleanAnchorIntrinsicBlock p W hcoord e)
    (Quotient.mk p.coordinate (e.val,0)) (Finset.mem_insert_self _ _)

theorem gramCleanAnchorIntrinsicBlock_injective {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) :
    Function.Injective (gramCleanAnchorIntrinsicBlock p W hcoord) := by
  intro e f h
  have hh := congrArg Subtype.val h
  change ({Quotient.mk p.coordinate (e.val,0),Quotient.mk p.coordinate (e.val,1)} :
    Finset (Quotient p.coordinate))=
      {Quotient.mk p.coordinate (f.val,0),Quotient.mk p.coordinate (f.val,1)} at hh
  have hm : Quotient.mk p.coordinate (e.val,0)∈
      ({Quotient.mk p.coordinate (f.val,0),Quotient.mk p.coordinate (f.val,1)} :
        Finset (Quotient p.coordinate)) := by rw [←hh];exact Finset.mem_insert_self _ _
  have hchoice : Quotient.mk p.coordinate (e.val,0)=Quotient.mk p.coordinate (f.val,0) ∨
      Quotient.mk p.coordinate (e.val,0)=Quotient.mk p.coordinate (f.val,1) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  rcases hchoice with h0|h1
  · have heq : (e,(0 : Fin 2))=(f,(0 : Fin 2)) := gramCleanCoordinateClass_injective p h0
    exact congrArg Prod.fst heq
  · have heq : (e,(0 : Fin 2))=(f,(1 : Fin 2)) := gramCleanCoordinateClass_injective p h1
    exact congrArg Prod.fst heq

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_classes` -/

section

/-! # The actual intrinsic dirty coordinate domain has size at most 3 delta

Intrinsic clean classes are the union of genuine unordered twin blocks.
Generated coordinate minima contain every old anchor-clean class in that
union. Therefore the actual complement is bounded by the already checked
old dirty domain. No clean anchor or coordinate label is added to the code.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance intrinsicClassQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramIntrinsicCleanCoordinateClasses {k : ℕ} (p : GramWickPattern k) :
    Finset (Quotient p.coordinate) :=
  Finset.univ.biUnion (fun B : GramIntrinsicCleanBlocks p => B.val)

noncomputable def gramIntrinsicDirtyCoordinateClasses {k : ℕ} (p : GramWickPattern k) :
    Finset (Quotient p.coordinate) := Finset.univ\gramIntrinsicCleanCoordinateClasses p

theorem mem_gramIntrinsicCleanCoordinateClasses {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) :
    C∈gramIntrinsicCleanCoordinateClasses p ↔ ∃ B : GramIntrinsicCleanBlocks p,C∈B.val := by
  simp only [gramIntrinsicCleanCoordinateClasses,Finset.mem_biUnion,Finset.mem_univ,true_and]

theorem mem_gramIntrinsicDirtyCoordinateClasses {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) :
    C∈gramIntrinsicDirtyCoordinateClasses p ↔ C∉gramIntrinsicCleanCoordinateClasses p := by
  simp only [gramIntrinsicDirtyCoordinateClasses,Finset.mem_sdiff,Finset.mem_univ,true_and]

theorem gramCleanCoordinateClasses_subset_intrinsic {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) :
    gramCleanCoordinateClasses p⊆gramIntrinsicCleanCoordinateClasses p := by
  intro C hC
  obtain ⟨⟨e,u⟩,hu⟩ := (mem_gramCleanCoordinateClasses p C).mp hC
  refine (mem_gramIntrinsicCleanCoordinateClasses p C).mpr
    ⟨gramCleanAnchorIntrinsicBlock p W hcoord e,?_⟩
  rw [gramCleanAnchorIntrinsicBlock_classes]
  change Quotient.mk p.coordinate (e.val,u)=C at hu
  fin_cases u
  · rw [←hu];exact Finset.mem_insert_self _ _
  · rw [←hu];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem gramIntrinsicDirtyCoordinateClasses_subset_old {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) :
    gramIntrinsicDirtyCoordinateClasses p⊆gramDirtyCoordinateClasses p := by
  intro C hC
  apply (mem_gramDirtyCoordinateClasses p C).mpr
  intro hold
  exact (mem_gramIntrinsicDirtyCoordinateClasses p C).mp hC
    (gramCleanCoordinateClasses_subset_intrinsic p W hcoord hold)

/-- This is the actual intrinsic class complement, not an assumed core
cardinality. Coordinate generation is essential for the oldclean inclusion. -/
theorem gramIntrinsicDirtyCoordinateClasses_card_le_three_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k) :
    (gramIntrinsicDirtyCoordinateClasses p).card≤3*(gramDimensionDeficit p).toNat :=
  (Finset.card_le_card (gramIntrinsicDirtyCoordinateClasses_subset_old p W hcoord)).trans
    (gramDirtyCoordinateClasses_card_le_three_deficit p W hk)

theorem gramIntrinsicDirtyCoordinateClasses_card_le_three_deficit_of_minimal {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (hk : 0 < k) :
    (gramIntrinsicDirtyCoordinateClasses p).card≤3*(gramDimensionDeficit p).toNat := by
  have hcoord : gramCoordinateSetoid W.val=p.coordinate := congrArg GramWickPattern.coordinate hmin
  exact gramIntrinsicDirtyCoordinateClasses_card_le_three_deficit p W hcoord hk

/-- Every literal original conflict is an isolated intrinsic clean pair,
or both endpoints lie in the true dirty coordinate class domain. -/
theorem gramIntrinsicCoordinateConflict_clean_or_dirty {k : ℕ} (p : GramWickPattern k)
    (e : Fin k) :
    (∃ B : GramIntrinsicCleanBlocks p,
      ({Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} :
        Finset (Quotient p.coordinate))=B.val) ∨
    (Quotient.mk p.coordinate (e,0)∈gramIntrinsicDirtyCoordinateClasses p ∧
      Quotient.mk p.coordinate (e,1)∈gramIntrinsicDirtyCoordinateClasses p) := by
  have hclean (u : Fin 2) (hu : Quotient.mk p.coordinate (e,u)∈gramIntrinsicCleanCoordinateClasses p) :
      ∃ B : GramIntrinsicCleanBlocks p,
        ({Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} :
          Finset (Quotient p.coordinate))=B.val := by
    obtain ⟨B,hB⟩ := (mem_gramIntrinsicCleanCoordinateClasses p _).mp hu
    have he : e∈gramIntrinsicCleanBlockEdges p B := by
      rw [gramIntrinsicCleanBlockEdges_eq_support p B _ hB]
      exact (mem_coordinateEdgeSupport_iff_exists p _ e).mpr ⟨u,rfl⟩
    exact ⟨B,gramIntrinsicCleanBlock_edge_pair p B e he⟩
  by_cases h0 : Quotient.mk p.coordinate (e,0)∈gramIntrinsicCleanCoordinateClasses p
  · exact Or.inl (hclean 0 h0)
  by_cases h1 : Quotient.mk p.coordinate (e,1)∈gramIntrinsicCleanCoordinateClasses p
  · exact Or.inl (hclean 1 h1)
  exact Or.inr ⟨(mem_gramIntrinsicDirtyCoordinateClasses p _).mpr h0,
    (mem_gramIntrinsicDirtyCoordinateClasses p _).mpr h1⟩

theorem gramIntrinsicCleanBlocks_classes_disjoint {k : ℕ} (p : GramWickPattern k)
    (B D : GramIntrinsicCleanBlocks p) (hne : B≠D) : Disjoint B.val D.val := by
  apply Finset.disjoint_left.mpr
  intro C hB hD
  exact hne (gramIntrinsicCleanBlock_eq_of_common_class p B D C hB hD)

theorem gramIntrinsicCleanCoordinateClasses_card {k : ℕ} (p : GramWickPattern k) :
    (gramIntrinsicCleanCoordinateClasses p).card=2*Nat.card (GramIntrinsicCleanBlocks p) := by
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (GramIntrinsicCleanBlocks p)))
      (fun B : GramIntrinsicCleanBlocks p => B.val) := by
    intro B _ D _ hne
    exact gramIntrinsicCleanBlocks_classes_disjoint p B D hne
  calc
    _=∑ B : GramIntrinsicCleanBlocks p,B.val.card := Finset.card_biUnion hd
    _=∑ _B : GramIntrinsicCleanBlocks p,2 := Finset.sum_congr rfl (fun B _ => B.property.1)
    _=_ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id]
      omega

theorem gramIntrinsicCoordinateClasses_clean_dirty_card {k : ℕ} (p : GramWickPattern k) :
    2*Nat.card (GramIntrinsicCleanBlocks p)+(gramIntrinsicDirtyCoordinateClasses p).card=
      Nat.card (Quotient p.coordinate) := by
  have h := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (gramIntrinsicCleanCoordinateClasses p))
  change (gramIntrinsicDirtyCoordinateClasses p).card+(gramIntrinsicCleanCoordinateClasses p).card=_ at h
  rw [gramIntrinsicCleanCoordinateClasses_card] at h
  simpa only [Nat.card_eq_fintype_card,Finset.card_univ,Nat.add_comm] using h

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `damaged_incidence` -/

section

/-! # The intrinsic damaged incidence network, including dirty loops

The actual unordered intrinsic clean blocks and uncovered literal dirty
edges partition all original Gram edges. Simple incidence forgets one
incidence at each dirty sample loop; that loss is retained explicitly.
No discovery anchor or spanning tree is part of the graph definition.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance intrinsicDamagedQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramIntrinsicCoveredEdges {k : ℕ} (p : GramWickPattern k) : Finset (Fin k) :=
  Finset.univ.biUnion (gramIntrinsicCleanBlockEdges p)

noncomputable def gramIntrinsicDirtyOriginalEdges {k : ℕ} (p : GramWickPattern k) : Finset (Fin k) :=
  Finset.univ\gramIntrinsicCoveredEdges p

abbrev GramIntrinsicDamagedBlock {k : ℕ} (p : GramWickPattern k) :=
  GramIntrinsicCleanBlocks p ⊕ gramIntrinsicDirtyOriginalEdges p

noncomputable def gramIntrinsicDamagedBlockEdges {k : ℕ} (p : GramWickPattern k) :
    GramIntrinsicDamagedBlock p→ Finset (Fin k)
  | .inl a => gramIntrinsicCleanBlockEdges p a
  | .inr a => {a.val}

noncomputable def gramIntrinsicDamagedBlockSamples {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicDamagedBlock p) : Finset (Quotient p.sample) :=
  gramActiveSamples p (gramIntrinsicDamagedBlockEdges p b)

abbrev GramIntrinsicDamagedVertex {k : ℕ} (p : GramWickPattern k) :=
  Quotient p.sample ⊕ GramIntrinsicDamagedBlock p

abbrev GramIntrinsicDamagedIncidence {k : ℕ} (p : GramWickPattern k) :=
  Σ b : GramIntrinsicDamagedBlock p,gramIntrinsicDamagedBlockSamples p b

theorem gramIntrinsicDamagedBlock_cover {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    ∃ b : GramIntrinsicDamagedBlock p,e∈gramIntrinsicDamagedBlockEdges p b := by
  classical
  by_cases he : e∈gramIntrinsicCoveredEdges p
  · obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp he
    exact ⟨.inl a,he⟩
  · exact ⟨.inr ⟨e,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,he⟩⟩,
      Finset.mem_singleton_self _⟩

theorem gramIntrinsicDamagedBlock_mem_unique {k : ℕ} (p : GramWickPattern k)
    (_W : GramPatternPairing p) (e : Fin k) (b c : GramIntrinsicDamagedBlock p)
    (hb : e∈gramIntrinsicDamagedBlockEdges p b) (hc : e∈gramIntrinsicDamagedBlockEdges p c) : b=c := by
  classical
  rcases b with a|a <;> rcases c with d|d
  · apply congrArg Sum.inl
    by_contra had
    exact (Finset.disjoint_left.mp
      (gramIntrinsicCleanBlockEdges_disjoint p a d had)) hb hc
  · have he : e=d.val := Finset.mem_singleton.mp hc
    have hn := (Finset.mem_sdiff.mp d.property).2
    exact False.elim (hn (he ▸ Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hb⟩))
  · have he : e=a.val := Finset.mem_singleton.mp hb
    have hn := (Finset.mem_sdiff.mp a.property).2
    exact False.elim (hn (he ▸ Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,hc⟩))
  · apply congrArg Sum.inr
    apply Subtype.ext
    exact (Finset.mem_singleton.mp hb).symm.trans (Finset.mem_singleton.mp hc)

noncomputable def gramIntrinsicDamagedBlockOfEdge {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    GramIntrinsicDamagedBlock p := Classical.choose (gramIntrinsicDamagedBlock_cover p e)

theorem gramIntrinsicDamagedBlockOfEdge_mem {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    e∈gramIntrinsicDamagedBlockEdges p (gramIntrinsicDamagedBlockOfEdge p e) :=
  Classical.choose_spec (gramIntrinsicDamagedBlock_cover p e)

noncomputable def gramIntrinsicDamagedEdgeEquiv {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) :
    (Σ b : GramIntrinsicDamagedBlock p,gramIntrinsicDamagedBlockEdges p b)≃Fin k where
  toFun x := x.2.val
  invFun e := ⟨gramIntrinsicDamagedBlockOfEdge p e,⟨e,gramIntrinsicDamagedBlockOfEdge_mem p e⟩⟩
  left_inv x := by
    rcases x with ⟨b,⟨e,he⟩⟩
    have hb := gramIntrinsicDamagedBlock_mem_unique p W e (gramIntrinsicDamagedBlockOfEdge p e) b
      (gramIntrinsicDamagedBlockOfEdge_mem p e) he
    cases hb
    rfl
  right_inv _ := rfl

theorem gramIntrinsicDamagedBlockEdges_card_sum {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) : (∑ b : GramIntrinsicDamagedBlock p,(gramIntrinsicDamagedBlockEdges p b).card)=k := by
  have h := Fintype.card_congr (gramIntrinsicDamagedEdgeEquiv p W)
  simpa only [Fintype.card_sigma,Fintype.card_coe,Fintype.card_fin] using h

def gramIntrinsicDamagedGraph {k : ℕ} (p : GramWickPattern k) : SimpleGraph (GramIntrinsicDamagedVertex p) where
  Adj u v := match u,v with
    | .inl S,.inr b => S∈gramIntrinsicDamagedBlockSamples p b
    | .inr b,.inl S => S∈gramIntrinsicDamagedBlockSamples p b
    | _,_ => False
  symm := ⟨by intro u v h;cases u <;> cases v <;> exact h⟩
  loopless := ⟨by intro u;cases u <;> exact id⟩

noncomputable def gramIntrinsicDamagedIncidenceEdgeEquiv {k : ℕ} (p : GramWickPattern k) :
    GramIntrinsicDamagedIncidence p≃(gramIntrinsicDamagedGraph p).edgeSet := by
  classical
  let f : GramIntrinsicDamagedIncidence p→(gramIntrinsicDamagedGraph p).edgeSet :=
    fun x => ⟨s(.inl x.2.val,.inr x.1),x.2.property⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨b,⟨S,hS⟩⟩ ⟨c,⟨T,hT⟩⟩ h
    have he := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp he with ⟨hST,hbc⟩|⟨hbad,_⟩
    · have hb := Sum.inr.inj hbc
      have hs := Sum.inl.inj hST
      change b=c at hb
      change S=T at hs
      subst c
      subst T
      rfl
    · cases hbad
  · rintro ⟨⟨u|u,v|v⟩,h⟩
    · contradiction
    · exact ⟨⟨v,⟨u,h⟩⟩,rfl⟩
    · refine ⟨⟨u,⟨v,h⟩⟩,?_⟩
      apply Subtype.ext
      exact Sym2.eq_swap
    · contradiction

theorem gramIntrinsicDamagedGraph_edge_samples_reachable {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    (gramIntrinsicDamagedGraph p).Reachable (.inl (Quotient.mk p.sample e))
      (.inl (Quotient.mk p.sample (nextIndex e))) := by
  let b := gramIntrinsicDamagedBlockOfEdge p e
  have he : e∈gramIntrinsicDamagedBlockEdges p b := gramIntrinsicDamagedBlockOfEdge_mem p e
  have hs : Quotient.mk p.sample e∈gramIntrinsicDamagedBlockSamples p b :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ e he)
  have ht : Quotient.mk p.sample (nextIndex e)∈gramIntrinsicDamagedBlockSamples p b :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_target_pos p _ e he)
  exact (show (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample e)) (.inr b) from hs).reachable.trans
    (show (gramIntrinsicDamagedGraph p).Adj (.inr b) (.inl (Quotient.mk p.sample (nextIndex e))) from ht).reachable

private theorem gramIntrinsicDamaged_root_to_sample {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (S : Quotient p.sample) :
    (gramIntrinsicDamagedGraph p).Reachable (.inl (gramRootSampleClass p hk)) (.inl S) := by
  have hprefix : ∀ (n : ℕ) (hn : n < k),(gramIntrinsicDamagedGraph p).Reachable
      (.inl (gramRootSampleClass p hk)) (.inl (Quotient.mk p.sample ⟨n,hn⟩)) := by
    intro n
    induction n with
    | zero => intro hn;exact .refl _
    | succ n ih =>
      intro hn
      have hn0 : n < k := by omega
      have hnext : nextIndex (⟨n,hn0⟩ : Fin k)=⟨n+1,hn⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hn
      have hstep := gramIntrinsicDamagedGraph_edge_samples_reachable p (⟨n,hn0⟩ : Fin k)
      rw [hnext] at hstep
      exact (ih hn0).trans hstep
  induction S using Quotient.inductionOn with
  | h i => exact hprefix i.val i.isLt

theorem gramIntrinsicDamagedGraph_connected {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    (gramIntrinsicDamagedGraph p).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable (gramIntrinsicDamagedGraph p)).mpr
  refine ⟨.inl (gramRootSampleClass p hk),?_⟩
  intro x
  rcases x with S|b
  · exact gramIntrinsicDamaged_root_to_sample p hk S
  · have hblock : ∃ e : Fin k,e∈gramIntrinsicDamagedBlockEdges p b := by
      rcases b with a|a
      · exact gramIntrinsicCleanBlockEdges_nonempty p a
      · exact ⟨a.val,Finset.mem_singleton_self _⟩
    obtain ⟨e,he⟩ := hblock
    have hs : Quotient.mk p.sample e∈gramIntrinsicDamagedBlockSamples p b :=
      (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ e he)
    exact (gramIntrinsicDamaged_root_to_sample p hk _).trans
      (show (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample e)) (.inr b) from hs).reachable

end EllipsoidFitting.Graph.CompressedLiftGram

end
