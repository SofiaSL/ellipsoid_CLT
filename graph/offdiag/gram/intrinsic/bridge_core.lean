import graph.offdiag.gram.intrinsic.damaged_incidence
import graph.graph.root_wedge_transport

/-!
# Bridge core

This module collects the following parts, each in its own section:

- `dirty_mates`: The actual original dirty Gaussian slots form a mate-closed domain
- `loop_ledger`: Exact loop-corrected intrinsic incidence accounting
- `bridge_core`: Canonical protected pruning in the actual intrinsic graph
-/

/-! ## `dirty_mates` -/

section

/-! # The actual original dirty Gaussian slots form a mate-closed domain

Each endpoint of an intrinsic dirty edge is a dirty coordinate class.
Original coordinate preservation therefore keeps its literal Wick mate in
the dirty domain. Hanging clean excursions cannot change these mates.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramIntrinsicCoveredEdges_iff_clean_class {k : ℕ} (p : GramWickPattern k)
    (e : Fin k) (u : Fin 2) :
    e∈gramIntrinsicCoveredEdges p ↔
      Quotient.mk p.coordinate (e,u)∈gramIntrinsicCleanCoordinateClasses p := by
  constructor
  · intro he
    obtain ⟨B,_,hB⟩ := Finset.mem_biUnion.mp he
    apply (mem_gramIntrinsicCleanCoordinateClasses p _).mpr
    refine ⟨B,?_⟩
    rw [←gramIntrinsicCleanBlock_edge_pair p B e hB]
    fin_cases u
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · intro hC
    obtain ⟨B,hB⟩ := (mem_gramIntrinsicCleanCoordinateClasses p _).mp hC
    apply Finset.mem_biUnion.mpr
    refine ⟨B,Finset.mem_univ _,?_⟩
    rw [gramIntrinsicCleanBlockEdges_eq_support p B _ hB]
    exact (mem_coordinateEdgeSupport_iff_exists p _ e).mpr ⟨u,rfl⟩

theorem gramIntrinsicDirtyOriginalEdges_iff_dirty_class {k : ℕ} (p : GramWickPattern k)
    (e : Fin k) (u : Fin 2) :
    e∈gramIntrinsicDirtyOriginalEdges p ↔
      Quotient.mk p.coordinate (e,u)∈gramIntrinsicDirtyCoordinateClasses p := by
  simp only [gramIntrinsicDirtyOriginalEdges,Finset.mem_sdiff,Finset.mem_univ,true_and,
    mem_gramIntrinsicDirtyCoordinateClasses]
  exact not_congr (gramIntrinsicCoveredEdges_iff_clean_class p e u)

theorem gramIntrinsicDirtyOriginalSlots_mate_mem_iff {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (x : GramWickSlot k) :
    (W.val.val x).1.1∈gramIntrinsicDirtyOriginalEdges p ↔
      x.1.1∈gramIntrinsicDirtyOriginalEdges p := by
  rw [gramIntrinsicDirtyOriginalEdges_iff_dirty_class p _
      (gramFactorCoordinate (W.val.val x).1).2,
    gramIntrinsicDirtyOriginalEdges_iff_dirty_class p _ (gramFactorCoordinate x.1).2]
  have hc := congrArg Prod.snd (W.property x)
  change Quotient.mk p.coordinate (gramFactorCoordinate (W.val.val x).1)∈
      gramIntrinsicDirtyCoordinateClasses p ↔
    Quotient.mk p.coordinate (gramFactorCoordinate x.1)∈gramIntrinsicDirtyCoordinateClasses p
  change Quotient.mk p.coordinate (gramFactorCoordinate (W.val.val x).1)=
    Quotient.mk p.coordinate (gramFactorCoordinate x.1) at hc
  rw [hc]

abbrev GramIntrinsicDirtySlot {k : ℕ} (p : GramWickPattern k) :=
  {x : GramWickSlot k // x.1.1∈gramIntrinsicDirtyOriginalEdges p}

noncomputable def gramIntrinsicDirtyMate {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (x : GramIntrinsicDirtySlot p) : GramIntrinsicDirtySlot p :=
  ⟨W.val.val x.val,(gramIntrinsicDirtyOriginalSlots_mate_mem_iff p W x.val).mpr x.property⟩

theorem gramIntrinsicDirtyMate_involutive {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) : Function.Involutive (gramIntrinsicDirtyMate p W) := by
  intro x
  apply Subtype.ext
  exact W.val.property.1 x.val

/-- The restricted matching retains the original Gaussian factor colors.
It is literally the original mate on every retained dirty slot. -/
noncomputable def gramIntrinsicDirtySlotPairing {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) : Wick.Pairing (fun x : GramIntrinsicDirtySlot p => x.val.1) := by
  let f := gramIntrinsicDirtyMate p W
  have hf : Function.Involutive f := gramIntrinsicDirtyMate_involutive p W
  refine ⟨⟨f,f,hf,hf⟩,hf,?_⟩
  intro x h
  exact W.val.property.2 x.val h

@[simp] theorem gramIntrinsicDirtySlotPairing_original {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (x : GramIntrinsicDirtySlot p) :
    ((gramIntrinsicDirtySlotPairing p W).val x).val=W.val.val x.val := rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `loop_ledger` -/

section

/-! # Exact loop-corrected intrinsic incidence accounting

An uncovered sample loop is a genuine original edge with two endpoint
ports but only one simple graph incidence. The exact correction is kept
in the ledger instead of silently asserting a no-loop formula.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance intrinsicLedgerQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance intrinsicLedgerEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _

def GramIntrinsicDirtyLoop {k : ℕ} (p : GramWickPattern k)
    (e : gramIntrinsicDirtyOriginalEdges p) : Prop :=
  Quotient.mk p.sample e.val=Quotient.mk p.sample (nextIndex e.val)

noncomputable def gramIntrinsicDirtyLoopEdges {k : ℕ} (p : GramWickPattern k) :
    Finset (gramIntrinsicDirtyOriginalEdges p) :=
  Finset.univ.filter (GramIntrinsicDirtyLoop p)

theorem gramIntrinsicCleanBlock_active_card {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p) :
    (gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)).card=
      (gramIntrinsicCleanBlockEdges p B).card := by
  have hb := gramCoordinate_branching_add_active p W (gramIntrinsicCleanBlockClass p B)
  have hz : (∑ S : Quotient p.sample,
      (gramSampleDegree p (gramIntrinsicCleanBlockEdges p B) S/2-1))=0 := by
    apply Finset.sum_eq_zero
    intro S _
    rcases gramIntrinsicCleanBlockEdges_degree_zero_or_two p B S with h|h <;> omega
  change (∑ S : Quotient p.sample,
    (gramSampleDegree p (gramIntrinsicCleanBlockEdges p B) S/2-1))+
      (gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)).card=
      (gramIntrinsicCleanBlockEdges p B).card at hb
  rw [hz,zero_add] at hb
  exact hb

theorem gramIntrinsic_single_edge_active {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    gramActiveSamples p {e}=
      {Quotient.mk p.sample e,Quotient.mk p.sample (nextIndex e)} := by
  apply Finset.ext
  intro S
  constructor
  · intro hS
    obtain ⟨f,hf,h⟩ := gramActiveSample_exists_endpoint p {e} S hS
    have hfe : f=e := Finset.mem_singleton.mp hf
    subst f
    simpa only [Finset.mem_insert,Finset.mem_singleton,eq_comm] using h
  · intro hS
    rcases Finset.mem_insert.mp hS with h|h
    · subst S
      exact (mem_gramActiveSamples p _ _).mpr
        (gramSampleDegree_source_pos p {e} e (Finset.mem_singleton_self _))
    · have h := Finset.mem_singleton.mp h
      subst S
      exact (mem_gramActiveSamples p _ _).mpr
        (gramSampleDegree_target_pos p {e} e (Finset.mem_singleton_self _))

theorem gramIntrinsic_single_edge_active_card {k : ℕ} (p : GramWickPattern k)
    (e : gramIntrinsicDirtyOriginalEdges p) :
    (gramActiveSamples p {e.val}).card+(if GramIntrinsicDirtyLoop p e then 1 else 0)=2 := by
  rw [gramIntrinsic_single_edge_active]
  by_cases h : GramIntrinsicDirtyLoop p e
  · have he : Quotient.mk p.sample e.val=Quotient.mk p.sample (nextIndex e.val) := h
    simp [he,h]
  · have he : Quotient.mk p.sample e.val≠Quotient.mk p.sample (nextIndex e.val) := h
    simp [Finset.card_pair he,h]

theorem gramIntrinsicDamagedIncidence_card_add_loops {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) :
    Nat.card (GramIntrinsicDamagedIncidence p)+(gramIntrinsicDirtyLoopEdges p).card=
      k+(gramIntrinsicDirtyOriginalEdges p).card := by
  have hedge := gramIntrinsicDamagedBlockEdges_card_sum p W
  have hedge' : (∑ B : GramIntrinsicCleanBlocks p,(gramIntrinsicCleanBlockEdges p B).card)+
      (gramIntrinsicDirtyOriginalEdges p).card=k := by
    simpa only [Fintype.sum_sum_type,gramIntrinsicDamagedBlockEdges,Finset.card_singleton,
      Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul,mul_one] using hedge
  have hdirty : (∑ e : gramIntrinsicDirtyOriginalEdges p,
      (gramActiveSamples p {e.val}).card)+(gramIntrinsicDirtyLoopEdges p).card=
        2*(gramIntrinsicDirtyOriginalEdges p).card := by
    have hh := Finset.sum_congr rfl
      (fun e (_ : e∈(Finset.univ : Finset (gramIntrinsicDirtyOriginalEdges p))) =>
        gramIntrinsic_single_edge_active_card p e)
    rw [Finset.sum_add_distrib] at hh
    have hloop : (gramIntrinsicDirtyLoopEdges p).card=
        ∑ e : gramIntrinsicDirtyOriginalEdges p,if GramIntrinsicDirtyLoop p e then 1 else 0 := by
      exact Finset.card_filter _ _
    rw [←hloop] at hh
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul,
      Nat.mul_comm] using hh
  have hinc : Nat.card (GramIntrinsicDamagedIncidence p)=
      (∑ B : GramIntrinsicCleanBlocks p,(gramIntrinsicCleanBlockEdges p B).card)+
        ∑ e : gramIntrinsicDirtyOriginalEdges p,(gramActiveSamples p {e.val}).card := by
    simp only [GramIntrinsicDamagedIncidence,Nat.card_eq_fintype_card,Fintype.card_sigma,
      Fintype.card_coe,Fintype.sum_sum_type,gramIntrinsicDamagedBlockSamples,
      gramIntrinsicDamagedBlockEdges,gramIntrinsicCleanBlock_active_card p W]
  rw [hinc]
  omega

theorem gramIntrinsicDamagedVertex_card {k : ℕ} (p : GramWickPattern k) :
    Nat.card (GramIntrinsicDamagedVertex p)=Nat.card (Quotient p.sample)+
      Nat.card (GramIntrinsicCleanBlocks p)+(gramIntrinsicDirtyOriginalEdges p).card := by
  simp only [GramIntrinsicDamagedVertex,GramIntrinsicDamagedBlock,
    Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_coe,Nat.add_assoc]

/-- Exact simple incidence Euler ledger, with every dirty loop visible. -/
theorem gramIntrinsicDamaged_loop_ledger {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) :
    2*((Nat.card (GramIntrinsicDamagedIncidence p) : ℤ)+1)+
      2*((gramIntrinsicDirtyLoopEdges p).card : ℤ)=
      2*(Nat.card (GramIntrinsicDamagedVertex p) : ℤ)+gramDimensionDeficit p+
        ((gramIntrinsicDirtyCoordinateClasses p).card : ℤ) := by
  have hI := gramIntrinsicDamagedIncidence_card_add_loops p W
  have hV := gramIntrinsicDamagedVertex_card p
  have hC := gramIntrinsicCoordinateClasses_clean_dirty_card p
  unfold gramDimensionDeficit
  omega

/-- For any genuine tree subgraph, omitted simple incidences and actual
sample loops share the same 2 delta budget. No chosen-tree invariance is
assumed by this statement. -/
theorem gramIntrinsicDamaged_tree_extra_add_loops_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate)
    (hk : 0 < k) (T : SimpleGraph (GramIntrinsicDamagedVertex p))
    (hT : T≤ gramIntrinsicDamagedGraph p) (htree : T.IsTree) :
    ((gramIntrinsicDamagedGraph p).edgeFinset\T.edgeFinset).card+
      (gramIntrinsicDirtyLoopEdges p).card≤2*(gramDimensionDeficit p).toNat := by
  have hs := SimpleGraph.edgeFinset_mono hT
  have hc := Finset.card_sdiff_add_card_eq_card hs
  have ht := htree.card_edgeFinset
  have hg : (gramIntrinsicDamagedGraph p).edgeFinset.card=
      Nat.card (GramIntrinsicDamagedIncidence p) := by
    rw [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card]
    exact (Nat.card_congr (gramIntrinsicDamagedIncidenceEdgeEquiv p)).symm
  have hv : Fintype.card (GramIntrinsicDamagedVertex p)=Nat.card (GramIntrinsicDamagedVertex p) :=
    Nat.card_eq_fintype_card.symm
  rw [hg] at hc
  rw [hv] at ht
  have hledger := gramIntrinsicDamaged_loop_ledger p W
  have hd := gramIntrinsicDirtyCoordinateClasses_card_le_three_deficit p W hcoord hk
  have hn := gram_dimension_deficit_nonneg p W hk
  have hδ : (gramDimensionDeficit p : ℤ)=((gramDimensionDeficit p).toNat : ℤ) :=
    (Int.toNat_of_nonneg hn).symm
  rw [hδ] at hledger
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `bridge_core` -/

section

/-! # Canonical protected pruning in the actual intrinsic graph

Dirty singleton block vertices and endpoints of nonbridge incidences are
protected. The core is the intersection of bridge-cut sides which contain
a protected vertex. It uses the original intrinsic graph, without choosing
a spanning tree. Protected sets and their hull may have long degree-two
paths; this file makes no cardinal claim about those vertices.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance intrinsicCoreQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

def GramIntrinsicProtectedVertex {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicDamagedVertex p) : Prop :=
  (∃ d : gramIntrinsicDirtyOriginalEdges p,v=Sum.inr (Sum.inr d)) ∨
    ∃ u : GramIntrinsicDamagedVertex p,(gramIntrinsicDamagedGraph p).Adj v u ∧
      ¬(gramIntrinsicDamagedGraph p).IsBridge s(v,u)

def GramIntrinsicBridgeCore {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicDamagedVertex p) : Prop :=
  ∀ x y : GramIntrinsicDamagedVertex p,(gramIntrinsicDamagedGraph p).Adj x y →
    (gramIntrinsicDamagedGraph p).IsBridge s(x,y) →
    ∃ q : GramIntrinsicDamagedVertex p,GramIntrinsicProtectedVertex p q ∧
      ((gramIntrinsicDamagedGraph p).deleteEdges {s(x,y)}).Reachable v q

theorem gramIntrinsicProtected_mem_core {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicDamagedVertex p) (hv : GramIntrinsicProtectedVertex p v) :
    GramIntrinsicBridgeCore p v := by
  intro x y _ _
  exact ⟨v,hv,.refl _⟩

theorem gramIntrinsicDirtyBlock_mem_core {k : ℕ} (p : GramWickPattern k)
    (d : gramIntrinsicDirtyOriginalEdges p) :
    GramIntrinsicBridgeCore p (Sum.inr (Sum.inr d)) :=
  gramIntrinsicProtected_mem_core p _ (Or.inl ⟨d,rfl⟩)

theorem gramIntrinsic_nonbridge_end_mem_core {k : ℕ} (p : GramWickPattern k)
    (u v : GramIntrinsicDamagedVertex p) (huv : (gramIntrinsicDamagedGraph p).Adj u v)
    (hbr : ¬(gramIntrinsicDamagedGraph p).IsBridge s(u,v)) :
    GramIntrinsicBridgeCore p u :=
  gramIntrinsicProtected_mem_core p _ (Or.inr ⟨v,huv,hbr⟩)

theorem gramIntrinsic_not_core_bridge_witness {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicDamagedVertex p) (hv : ¬GramIntrinsicBridgeCore p v) :
    ∃ x y : GramIntrinsicDamagedVertex p,(gramIntrinsicDamagedGraph p).Adj x y ∧
      (gramIntrinsicDamagedGraph p).IsBridge s(x,y) ∧
      ∀ q : GramIntrinsicDamagedVertex p,GramIntrinsicProtectedVertex p q →
        ¬((gramIntrinsicDamagedGraph p).deleteEdges {s(x,y)}).Reachable v q := by
  simp only [GramIntrinsicBridgeCore,not_forall,not_exists,not_and] at hv
  obtain ⟨x,y,hxy,hbr,hfree⟩ := hv
  exact ⟨x,y,hxy,hbr,hfree⟩

theorem gramIntrinsic_bridge_far_not_protected {k : ℕ} (p : GramWickPattern k)
    (x y v w : GramIntrinsicDamagedVertex p)
    (hfree : ∀ q : GramIntrinsicDamagedVertex p,GramIntrinsicProtectedVertex p q →
      ¬((gramIntrinsicDamagedGraph p).deleteEdges {s(x,y)}).Reachable v q)
    (hw : ((gramIntrinsicDamagedGraph p).deleteEdges {s(x,y)}).Reachable v w) :
    ¬GramIntrinsicProtectedVertex p w := fun hp => hfree w hp hw

/-- Every block on a genuinely boundary-free bridge side is an intrinsic
clean twin block, including a possible attachment block at the cut. -/
theorem gramIntrinsic_bridge_far_block_clean {k : ℕ} (p : GramWickPattern k)
    (x y v : GramIntrinsicDamagedVertex p) (b : GramIntrinsicDamagedBlock p)
    (hfree : ∀ q : GramIntrinsicDamagedVertex p,GramIntrinsicProtectedVertex p q →
      ¬((gramIntrinsicDamagedGraph p).deleteEdges {s(x,y)}).Reachable v q)
    (hb : ((gramIntrinsicDamagedGraph p).deleteEdges {s(x,y)}).Reachable v (Sum.inr b)) :
    ∃ B : GramIntrinsicCleanBlocks p,b=Sum.inl B := by
  rcases b with B|d
  · exact ⟨B,rfl⟩
  · exact False.elim (hfree _ (Or.inl ⟨d,rfl⟩) hb)

/-- The canonical hull is convex for original simple paths. This proof
uses bridge-cut semantics directly and does not select a tree. -/
theorem gramIntrinsicBridgeCore_path_convex {k : ℕ} (p : GramWickPattern k)
    {u v z : GramIntrinsicDamagedVertex p}
    (hu : GramIntrinsicBridgeCore p u) (hv : GramIntrinsicBridgeCore p v)
    (w : (gramIntrinsicDamagedGraph p).Walk u v) (hw : w.IsPath) (hz : z∈w.support) :
    GramIntrinsicBridgeCore p z := by
  intro x y hxy hbr
  by_contra hn
  push Not at hn
  obtain ⟨q,hq,hqu⟩ := hu x y hxy hbr
  obtain ⟨r,hr,hrv⟩ := hv x y hxy hbr
  have huN : ¬((gramIntrinsicDamagedGraph p).deleteEdges {s(x,y)}).Reachable u z :=
    fun h => hn q hq (h.symm.trans hqu)
  have hvN : ¬((gramIntrinsicDamagedGraph p).deleteEdges {s(x,y)}).Reachable v z :=
    fun h => hn r hr (h.symm.trans hrv)
  have htwo := graphHull_walk_cut_count_ge_two _ w hz huN hvN
  have hone := hw.isTrail.count_edges_le_one s(x,y)
  omega

def gramIntrinsicOffcoreGraph {k : ℕ} (p : GramWickPattern k) :
    SimpleGraph (GramIntrinsicDamagedVertex p) where
  Adj u v := (gramIntrinsicDamagedGraph p).Adj u v ∧
    ¬GramIntrinsicBridgeCore p u ∧ ¬GramIntrinsicBridgeCore p v
  symm := ⟨by intro u v h;exact ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨by intro u h;exact h.1.ne rfl⟩

theorem gramIntrinsicOffcoreGraph_le {k : ℕ} (p : GramWickPattern k) :
    gramIntrinsicOffcoreGraph p≤ gramIntrinsicDamagedGraph p := by
  intro u v h
  exact h.1

/-- Every original incidence wholly outside the core is a bridge.
Consequently the entire literal offcore subgraph is acyclic. -/
theorem gramIntrinsicOffcoreGraph_isAcyclic {k : ℕ} (p : GramWickPattern k) :
    (gramIntrinsicOffcoreGraph p).IsAcyclic := by
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v h
  have hbr : (gramIntrinsicDamagedGraph p).IsBridge s(u,v) := by
    by_contra hn
    exact h.2.1 (gramIntrinsic_nonbridge_end_mem_core p u v h.1 hn)
  exact hbr.anti (gramIntrinsicOffcoreGraph_le p)

end EllipsoidFitting.Graph.CompressedLiftGram

end
