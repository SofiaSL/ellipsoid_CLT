import graph.offdiag.gram.intrinsic.bridge_core
import graph.offdiag.gram.intrinsic.core
import graph.offdiag.gram.endpoint_slots

/-!
# Core ports

This module collects the following parts, each in its own section:

- `dirty_circulation`: Dirty nonloop incidences lie on actual graph cycles
- `core_leaves`: Actual intrinsic core leaves charge only to literal dirty loops
- `core_budget`: Linear intrinsic attachment budget, with dirty-loop neighbor samples
- `core_ports`: Literal original ports at intrinsic core attachments
-/

/-! ## `dirty_circulation` -/

section

/-! # Dirty nonloop incidences lie on actual graph cycles

Every dirty coordinate support uses only uncovered literal singleton
blocks. Its actual Wick-even boundary forbids exactly one sample-side
crossing. Therefore neither incidence of a dirty nonloop block is a bridge.
Dirty sample loops are kept as the explicit exceptional leaf case.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance dirtyCirculationQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

theorem gramIntrinsicDirtyCoordinateSupport_subset_dirty {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) (hC : C∈gramIntrinsicDirtyCoordinateClasses p) :
    coordinateEdgeSupport p C⊆gramIntrinsicDirtyOriginalEdges p := by
  intro e he
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hcovered
  obtain ⟨B,_,hB⟩ := Finset.mem_biUnion.mp hcovered
  obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists p C e).mp he
  have hpair := gramIntrinsicCleanBlock_edge_pair p B e hB
  have hmem : C∈B.val := by
    rw [←hpair,←hu]
    fin_cases u
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact (mem_gramIntrinsicDirtyCoordinateClasses p C).mp hC
    ((mem_gramIntrinsicCleanCoordinateClasses p C).mpr ⟨B,hmem⟩)

theorem gramIntrinsicDirtyOriginal_coordinate_dirty {k : ℕ} (p : GramWickPattern k)
    (e : gramIntrinsicDirtyOriginalEdges p) (u : Fin 2) :
    Quotient.mk p.coordinate (e.val,u)∈gramIntrinsicDirtyCoordinateClasses p := by
  apply (mem_gramIntrinsicDirtyCoordinateClasses p _).mpr
  intro hclean
  obtain ⟨B,hB⟩ := (mem_gramIntrinsicCleanCoordinateClasses p _).mp hclean
  have he : e.val∈gramIntrinsicCleanBlockEdges p B := by
    rw [gramIntrinsicCleanBlockEdges_eq_support p B _ hB]
    exact (mem_coordinateEdgeSupport_iff_exists p _ e.val).mpr ⟨u,rfl⟩
  exact (Finset.mem_sdiff.mp e.property).2
    (Finset.mem_biUnion.mpr ⟨B,Finset.mem_univ _,he⟩)

/-- Testing the genuine Wick-even boundary by any finite sample cut. -/
theorem gramCoordinateSupport_cut_sum_zero {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (C : Quotient p.coordinate)
    (f : Quotient p.sample→ ZMod 2) :
    (∑ e : Fin k,if e∈coordinateEdgeSupport p C then
      f (Quotient.mk p.sample e)+f (Quotient.mk p.sample (nextIndex e)) else 0)=0 := by
  have hz : (∑ S : Quotient p.sample,f S*gramSupportBoundary p (coordinateEdgeSupport p C) S)=0 := by
    simp only [gramCoordinateSupport_boundary_zero p W C,mul_zero,Finset.sum_const_zero]
  unfold gramSupportBoundary at hz
  simp_rw [Finset.mul_sum] at hz
  rw [Finset.sum_comm] at hz
  convert hz using 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e∈coordinateEdgeSupport p C
  · simp only [he,ite_true,gramEdgeIncidence,mul_add,Finset.sum_add_distrib,
      mul_ite,mul_one,mul_zero]
    simp [eq_comm]
  · simp only [he,ite_false,zero_mul,mul_zero,Finset.sum_const_zero]

private theorem intrinsic_dirty_endpoint_adj {k : ℕ} (p : GramWickPattern k)
    (e : gramIntrinsicDirtyOriginalEdges p) (S : Quotient p.sample)
    (hS : S∈({Quotient.mk p.sample e.val,Quotient.mk p.sample (nextIndex e.val)} : Finset _)) :
    (gramIntrinsicDamagedGraph p).Adj (Sum.inl S) (Sum.inr (Sum.inr e)) := by
  change S∈gramActiveSamples p {e.val}
  rw [gramIntrinsic_single_edge_active]
  exact hS

private theorem intrinsic_dirty_endpoint_delete_adj {k : ℕ} (p : GramWickPattern k)
    (e f : gramIntrinsicDirtyOriginalEdges p) (S A : Quotient p.sample)
    (hS : S∈({Quotient.mk p.sample f.val,Quotient.mk p.sample (nextIndex f.val)} : Finset _))
    (hkeep : S≠A ∨ f.val≠e.val) :
    ((gramIntrinsicDamagedGraph p).deleteEdges
      {s(Sum.inl A,Sum.inr (Sum.inr e))}).Adj
      (Sum.inl S) (Sum.inr (Sum.inr f)) := by
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨intrinsic_dirty_endpoint_adj p f S hS,?_⟩
  intro h
  have heq := Set.mem_singleton_iff.mp h
  rcases Sym2.eq_iff.mp heq with ⟨hSA,hfe⟩|⟨hbad,_⟩
  · have hS' : S=A := Sum.inl.inj hSA
    have hf' : f.val=e.val := congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj hfe))
    rcases hkeep with hn|hn
    · exact hn hS'
    · exact hn hf'
  · cases hbad

/-- The two endpoint incidences of an actual dirty nonloop block are
nonbridges. The endpoint order is explicit so both orientations apply. -/
theorem gramIntrinsicDirty_nonloop_incidence_not_bridge {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : gramIntrinsicDirtyOriginalEdges p)
    (S T : Quotient p.sample)
    (hends : (S=Quotient.mk p.sample e.val ∧ T=Quotient.mk p.sample (nextIndex e.val)) ∨
      (S=Quotient.mk p.sample (nextIndex e.val) ∧ T=Quotient.mk p.sample e.val))
    (hne : S≠T) :
    ¬(gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl S,Sum.inr (Sum.inr e)) := by
  intro hbridge
  let H := (gramIntrinsicDamagedGraph p).deleteEdges
    {s(Sum.inl S,Sum.inr (Sum.inr e))}
  let R : GramIntrinsicDamagedVertex p→ Prop := fun v => H.Reachable (Sum.inl S) v
  let χ : Quotient p.sample→ ZMod 2 := fun A => if R (Sum.inl A) then 1 else 0
  have hS : R (Sum.inl S) := .refl _
  have hb : ¬R (Sum.inr (Sum.inr e)) := hbridge
  have hTmem : T∈({Quotient.mk p.sample e.val,Quotient.mk p.sample (nextIndex e.val)} : Finset _) := by
    rcases hends with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp
  have hTadj : H.Adj (Sum.inl T) (Sum.inr (Sum.inr e)) :=
    intrinsic_dirty_endpoint_delete_adj p e e T S hTmem (Or.inl (Ne.symm hne))
  have hT : ¬R (Sum.inl T) := fun h => hb (h.trans hTadj.reachable)
  let C := Quotient.mk p.coordinate (e.val,(0 : Fin 2))
  have hC : C∈gramIntrinsicDirtyCoordinateClasses p :=
    gramIntrinsicDirtyOriginal_coordinate_dirty p e 0
  have heC : e.val∈coordinateEdgeSupport p C :=
    (mem_coordinateEdgeSupport_iff_exists p C e.val).mpr ⟨0,rfl⟩
  have hcurrent : χ (Quotient.mk p.sample e.val)+χ (Quotient.mk p.sample (nextIndex e.val))=1 := by
    rcases hends with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [←h1,←h2]
      simp only [χ,hS,hT,ite_true,ite_false,add_zero]
    · rw [←h2,←h1]
      simp only [χ,hS,hT,ite_true,ite_false,zero_add]
  have hother (f : Fin k) (hf : f≠e.val) :
      (if f∈coordinateEdgeSupport p C then
        χ (Quotient.mk p.sample f)+χ (Quotient.mk p.sample (nextIndex f)) else 0)=0 := by
    by_cases hfc : f∈coordinateEdgeSupport p C
    · let a : gramIntrinsicDirtyOriginalEdges p :=
        ⟨f,gramIntrinsicDirtyCoordinateSupport_subset_dirty p C hC hfc⟩
      have ha1 : H.Adj (Sum.inl (Quotient.mk p.sample f)) (Sum.inr (Sum.inr a)) :=
        intrinsic_dirty_endpoint_delete_adj p e a _ S (Finset.mem_insert_self _ _) (Or.inr hf)
      have ha2 : H.Adj (Sum.inl (Quotient.mk p.sample (nextIndex f))) (Sum.inr (Sum.inr a)) :=
        intrinsic_dirty_endpoint_delete_adj p e a _ S
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Or.inr hf)
      have hr : R (Sum.inl (Quotient.mk p.sample f)) ↔
          R (Sum.inl (Quotient.mk p.sample (nextIndex f))) := by
        constructor
        · intro h
          exact (h.trans ha1.reachable).trans ha2.reachable.symm
        · intro h
          exact (h.trans ha2.reachable).trans ha1.reachable.symm
      by_cases h1 : R (Sum.inl (Quotient.mk p.sample f))
      · have h2 := hr.mp h1
        norm_num [hfc,χ,h1,h2]
        decide
      · have h2 : ¬R (Sum.inl (Quotient.mk p.sample (nextIndex f))) := fun h => h1 (hr.mpr h)
        norm_num [hfc,χ,h1,h2]
    · simp only [hfc,ite_false]
  have hsum : (∑ f : Fin k,if f∈coordinateEdgeSupport p C then
      χ (Quotient.mk p.sample f)+χ (Quotient.mk p.sample (nextIndex f)) else 0)=1 := by
    rw [Finset.sum_eq_single e.val (fun f _ hf => hother f hf) (by simp)]
    simp only [heC,ite_true,hcurrent]
  have hz := gramCoordinateSupport_cut_sum_zero p W C χ
  rw [hsum] at hz
  exact one_ne_zero hz

theorem gramIntrinsicDirty_nonloop_endpoints_mem_core {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : gramIntrinsicDirtyOriginalEdges p)
    (hne : Quotient.mk p.sample e.val≠Quotient.mk p.sample (nextIndex e.val)) :
    GramIntrinsicBridgeCore p (Sum.inl (Quotient.mk p.sample e.val)) ∧
      GramIntrinsicBridgeCore p (Sum.inl (Quotient.mk p.sample (nextIndex e.val))) := by
  constructor
  · exact gramIntrinsic_nonbridge_end_mem_core p _ _
      (intrinsic_dirty_endpoint_adj p e _ (Finset.mem_insert_self _ _))
      (gramIntrinsicDirty_nonloop_incidence_not_bridge p W e _ _ (Or.inl ⟨rfl,rfl⟩) hne)
  · exact gramIntrinsic_nonbridge_end_mem_core p _ _
      (intrinsic_dirty_endpoint_adj p e _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (gramIntrinsicDirty_nonloop_incidence_not_bridge p W e _ _ (Or.inr ⟨rfl,rfl⟩) (Ne.symm hne))

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_leaves` -/

section

/-! # Actual intrinsic core leaves charge only to literal dirty loops

Nonbridge endpoints have two core neighbors. An uncovered nonloop edge has
nonbridge incidences by actual dirty-coordinate circulation. Thus a low
degree core vertex can only be an explicit dirty singleton loop block.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance intrinsicLeafQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance intrinsicLeafCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- The assertion retains the actual original loop edge, rather than
charging a possibly long protected set as independent metadata. -/
theorem gramIntrinsicCoreGraph_low_is_dirty_loop {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (v : GramIntrinsicCoreVertex p)
    (hv : (gramIntrinsicCoreGraph p).degree v≤1) :
    ∃ e∈gramIntrinsicDirtyLoopEdges p,v.val=Sum.inr (Sum.inr e) := by
  obtain ⟨e,he⟩|⟨u,hvu,hbr⟩ := gramIntrinsicCoreGraph_low_protected p hk v hv
  · have hloop : GramIntrinsicDirtyLoop p e := by
      by_contra hn
      have hne : Quotient.mk p.sample e.val≠Quotient.mk p.sample (nextIndex e.val) := hn
      have hb := gramIntrinsicDirty_nonloop_incidence_not_bridge p W e
        (Quotient.mk p.sample e.val) (Quotient.mk p.sample (nextIndex e.val))
        (Or.inl ⟨rfl,rfl⟩) hne
      have hG : (gramIntrinsicDamagedGraph p).Adj (Sum.inr (Sum.inr e))
          (Sum.inl (Quotient.mk p.sample e.val)) :=
        (mem_gramActiveSamples p _ _).mpr
          (gramSampleDegree_source_pos p _ e.val (Finset.mem_singleton_self _))
      have hge := gramIntrinsicCoreGraph_degree_ge_two_of_nonbridge p v
        (Sum.inl (Quotient.mk p.sample e.val))
        (by simpa only [he] using hG)
        (by simpa only [he,Sym2.eq_swap] using hb)
      omega
    exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hloop⟩,he⟩
  · have hge := gramIntrinsicCoreGraph_degree_ge_two_of_nonbridge p v u hvu hbr
    omega

theorem gramIntrinsicCoreGraph_low_card_le_loops {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (Finset.univ.filter (fun v : GramIntrinsicCoreVertex p =>
      (gramIntrinsicCoreGraph p).degree v≤1)).card≤(gramIntrinsicDirtyLoopEdges p).card := by
  classical
  let L := Finset.univ.filter (fun v : GramIntrinsicCoreVertex p =>
    (gramIntrinsicCoreGraph p).degree v≤1)
  have hsub : L.image Subtype.val⊆(gramIntrinsicDirtyLoopEdges p).image
      (fun e => (Sum.inr (Sum.inr e) : GramIntrinsicDamagedVertex p)) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨e,he,hev⟩ := gramIntrinsicCoreGraph_low_is_dirty_loop p W hk v
      (Finset.mem_filter.mp hv).2
    exact Finset.mem_image.mpr ⟨e,he,hev.symm⟩
  calc
    _=(L.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _≤((gramIntrinsicDirtyLoopEdges p).image
        (fun e => (Sum.inr (Sum.inr e) : GramIntrinsicDamagedVertex p))).card := Finset.card_le_card hsub
    _≤_ := Finset.card_image_le

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_budget` -/

section

/-! # Linear intrinsic attachment budget, with dirty-loop neighbor samples

Long degree-two paths and cycles remain literal. Loop-neighbor samples are
attachments even at degree two: different dirty coordinate pairs can meet
there. Only CORE incidences will be marked; hanging corners are retained.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance intrinsicBudgetQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance intrinsicBudgetEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _
noncomputable local instance intrinsicBudgetCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

private theorem branch_handshake {A : Type*} [Fintype A] (G : SimpleGraph A) :
    2*Fintype.card A+(Finset.univ.filter (fun v : A => 3≤ G.degree v)).card≤
      2*G.edgeFinset.card+2*(Finset.univ.filter (fun v : A => G.degree v≤1)).card := by
  classical
  have hp (v : A) : 2+(if 3≤ G.degree v then 1 else 0)≤
      G.degree v+2*(if G.degree v≤1 then 1 else 0) := by split_ifs <;> omega
  have hs := Finset.sum_le_sum (fun v (_ : v∈(Finset.univ : Finset A)) => hp v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ←Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at hs
  have hd : (∑ v,G.degree v)=2*G.edgeFinset.card := by
    simpa only [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card] using
      G.sum_degrees_eq_twice_card_edges
  omega

theorem gramIntrinsicDirtyLoopEdges_card_le_twice_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k) :
    (gramIntrinsicDirtyLoopEdges p).card≤2*(gramDimensionDeficit p).toNat := by
  obtain ⟨T,hTG,hT⟩ := (gramIntrinsicDamagedGraph_connected p hk).exists_isTree_le
  have h := gramIntrinsicDamaged_tree_extra_add_loops_le p W hcoord hk T hTG hT
  omega

theorem gramIntrinsicCoreGraph_low_card_le_twice_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k) :
    (Finset.univ.filter (fun v : GramIntrinsicCoreVertex p =>
      (gramIntrinsicCoreGraph p).degree v≤1)).card≤2*(gramDimensionDeficit p).toNat :=
  (gramIntrinsicCoreGraph_low_card_le_loops p W hk).trans
    (gramIntrinsicDirtyLoopEdges_card_le_twice_deficit p W hcoord hk)

theorem gramIntrinsicCoreGraph_branch_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k) :
    (Finset.univ.filter (fun v : GramIntrinsicCoreVertex p =>
      3≤(gramIntrinsicCoreGraph p).degree v)).card≤8*(gramDimensionDeficit p).toNat := by
  have hh := branch_handshake (gramIntrinsicCoreGraph p)
  have he := gramIntrinsicCoreGraph_edges_le_vertices_add_twice_deficit p W hcoord hk
  have hl := gramIntrinsicCoreGraph_low_card_le_twice_deficit p W hcoord hk
  omega

noncomputable def gramIntrinsicCoreBasicAttachments {k : ℕ} (p : GramWickPattern k) :
    Finset (GramIntrinsicCoreVertex p) :=
  Finset.univ.filter (fun v => (gramIntrinsicCoreGraph p).degree v≤1 ∨
    3≤(gramIntrinsicCoreGraph p).degree v)

noncomputable def gramIntrinsicCoreLoopNeighborAttachments {k : ℕ} (p : GramWickPattern k) :
    Finset (GramIntrinsicCoreVertex p) :=
  Finset.univ.filter (fun v => ∃ e∈gramIntrinsicDirtyLoopEdges p,
    v.val=Sum.inl (Quotient.mk p.sample e.val))

noncomputable def gramIntrinsicCoreAttachments {k : ℕ} (p : GramWickPattern k) :
    Finset (GramIntrinsicCoreVertex p) :=
  gramIntrinsicCoreBasicAttachments p∪gramIntrinsicCoreLoopNeighborAttachments p

theorem gramIntrinsicCore_degree_two_of_not_basic {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreVertex p) (hv : v∉gramIntrinsicCoreBasicAttachments p) :
    (gramIntrinsicCoreGraph p).degree v=2 := by
  have hn : ¬((gramIntrinsicCoreGraph p).degree v≤1 ∨3≤(gramIntrinsicCoreGraph p).degree v) := by
    simpa only [gramIntrinsicCoreBasicAttachments,Finset.mem_filter,Finset.mem_univ,true_and] using hv
  omega

theorem gramIntrinsicCore_degree_two_of_not_attachment {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreVertex p) (hv : v∉gramIntrinsicCoreAttachments p) :
    (gramIntrinsicCoreGraph p).degree v=2 :=
  gramIntrinsicCore_degree_two_of_not_basic p v
    (fun h => hv (Finset.mem_union_left _ h))

theorem gramIntrinsicCoreBasicAttachments_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k) :
    (gramIntrinsicCoreBasicAttachments p).card≤10*(gramDimensionDeficit p).toNat := by
  have h := Finset.card_union_le
    (Finset.univ.filter (fun v : GramIntrinsicCoreVertex p => (gramIntrinsicCoreGraph p).degree v≤1))
    (Finset.univ.filter (fun v : GramIntrinsicCoreVertex p => 3≤(gramIntrinsicCoreGraph p).degree v))
  rw [←Finset.filter_or] at h
  have hl := gramIntrinsicCoreGraph_low_card_le_twice_deficit p W hcoord hk
  have hb := gramIntrinsicCoreGraph_branch_card_le p W hcoord hk
  exact h.trans (by omega)

theorem gramIntrinsicCoreLoopNeighborAttachments_card_le_loops {k : ℕ} (p : GramWickPattern k) :
    (gramIntrinsicCoreLoopNeighborAttachments p).card≤(gramIntrinsicDirtyLoopEdges p).card := by
  classical
  let N := gramIntrinsicCoreLoopNeighborAttachments p
  have hsub : N.image Subtype.val⊆(gramIntrinsicDirtyLoopEdges p).image
      (fun e => (Sum.inl (Quotient.mk p.sample e.val) : GramIntrinsicDamagedVertex p)) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨e,he,hev⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_image.mpr ⟨e,he,hev.symm⟩
  calc
    _=(N.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _≤((gramIntrinsicDirtyLoopEdges p).image
        (fun e => (Sum.inl (Quotient.mk p.sample e.val) : GramIntrinsicDamagedVertex p))).card :=
      Finset.card_le_card hsub
    _≤_ := Finset.card_image_le

theorem gramIntrinsicCoreAttachments_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k) :
    (gramIntrinsicCoreAttachments p).card≤12*(gramDimensionDeficit p).toNat := by
  have h := Finset.card_union_le (gramIntrinsicCoreBasicAttachments p)
    (gramIntrinsicCoreLoopNeighborAttachments p)
  have hb := gramIntrinsicCoreBasicAttachments_card_le p W hcoord hk
  have hn := gramIntrinsicCoreLoopNeighborAttachments_card_le_loops p
  have hl := gramIntrinsicDirtyLoopEdges_card_le_twice_deficit p W hcoord hk
  exact h.trans (by omega)

private theorem degree_sum_outside_two {A : Type*} [Fintype A] (G : SimpleGraph A)
    (R : Finset A) (hR : ∀ v : A,v∉R → G.degree v=2) :
    (∑ v∈R,G.degree v)+2*Fintype.card A=2*G.edgeFinset.card+2*R.card := by
  classical
  have hs := Finset.sum_add_sum_compl R (fun v : A => G.degree v)
  have hc := Finset.sum_add_sum_compl R (fun _v : A => (1 : ℕ))
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at hc
  have hco : (∑ v∈Rᶜ,G.degree v)=2*Rᶜ.card := by
    calc
      _=∑ _v∈Rᶜ,2 := Finset.sum_congr rfl (fun v hv => hR v (Finset.mem_compl.mp hv))
      _=_ := by simp [Nat.mul_comm]
  rw [hco] at hs
  have hd : (∑ v,G.degree v)=2*G.edgeFinset.card := by
    simpa only [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card] using
      G.sum_degrees_eq_twice_card_edges
  omega

theorem gramIntrinsicCoreBasicAttachments_degree_sum_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k) :
    (∑ v∈gramIntrinsicCoreBasicAttachments p,(gramIntrinsicCoreGraph p).degree v)≤
      24*(gramDimensionDeficit p).toNat := by
  have hs := degree_sum_outside_two (gramIntrinsicCoreGraph p) (gramIntrinsicCoreBasicAttachments p)
    (gramIntrinsicCore_degree_two_of_not_basic p)
  have he := gramIntrinsicCoreGraph_edges_le_vertices_add_twice_deficit p W hcoord hk
  have hc := gramIntrinsicCoreBasicAttachments_card_le p W hcoord hk
  omega

theorem gramIntrinsicCoreAttachments_degree_sum_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k) :
    (∑ v∈gramIntrinsicCoreAttachments p,(gramIntrinsicCoreGraph p).degree v)≤
      28*(gramDimensionDeficit p).toNat := by
  classical
  let B := gramIntrinsicCoreBasicAttachments p
  let N := gramIntrinsicCoreLoopNeighborAttachments p
  have hd : Disjoint B (N\B) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact (Finset.mem_sdiff.mp hv').2 hv
  have hA : gramIntrinsicCoreAttachments p=B∪(N\B) := by
    ext v
    simp only [gramIntrinsicCoreAttachments,B,N,Finset.mem_union,Finset.mem_sdiff]
    tauto
  have hnew : (∑ v∈N\B,(gramIntrinsicCoreGraph p).degree v)=2*(N\B).card := by
    calc
      _=∑ _v∈N\B,2 := Finset.sum_congr rfl (fun v hv =>
        gramIntrinsicCore_degree_two_of_not_basic p v (Finset.mem_sdiff.mp hv).2)
      _=_ := by simp [Nat.mul_comm]
  have hcard : (N\B).card≤ N.card := Finset.card_le_card Finset.sdiff_subset
  have hn := gramIntrinsicCoreLoopNeighborAttachments_card_le_loops p
  have hl := gramIntrinsicDirtyLoopEdges_card_le_twice_deficit p W hcoord hk
  have hb := gramIntrinsicCoreBasicAttachments_degree_sum_le p W hcoord hk
  rw [hA,Finset.sum_union hd,hnew]
  change (∑ v∈gramIntrinsicCoreBasicAttachments p,(gramIntrinsicCoreGraph p).degree v)+
    2*(N\B).card≤_
  change N.card≤_ at hn
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_ports` -/

section

/-! # Literal original ports at intrinsic core attachments

Only actual retained CORE incidences are marked. Hanging incidences at
an attachment are excluded. The Fin k × Fin 2 ports retain both endpoints
of original loops and permit several marked ports at one original position.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance intrinsicPortQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance intrinsicPortCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

noncomputable def gramIntrinsicEndpointEdge {k : ℕ} (p : GramWickPattern k)
    (a : GramSampleEndpoint k) : Sym2 (GramIntrinsicDamagedVertex p) :=
  s(Sum.inl (gramSampleEndpointClass p a),Sum.inr (gramIntrinsicDamagedBlockOfEdge p a.1))

theorem gramIntrinsicEndpointEdge_eq_iff {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (a : GramSampleEndpoint k) (i : GramIntrinsicDamagedIncidence p) :
    gramIntrinsicEndpointEdge p a=s(Sum.inl i.2.val,Sum.inr i.1) ↔
      a.1∈gramIntrinsicDamagedBlockEdges p i.1 ∧ gramSampleEndpointClass p a=i.2.val := by
  constructor
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨hS,hB⟩|⟨hbad,_⟩
    · have hBe : gramIntrinsicDamagedBlockOfEdge p a.1=i.1 := Sum.inr.inj hB
      exact ⟨hBe ▸ gramIntrinsicDamagedBlockOfEdge_mem p a.1,Sum.inl.inj hS⟩
    · cases hbad
  · rintro ⟨he,hS⟩
    have hB := gramIntrinsicDamagedBlock_mem_unique p W a.1
      (gramIntrinsicDamagedBlockOfEdge p a.1) i.1 (gramIntrinsicDamagedBlockOfEdge_mem p a.1) he
    simp only [gramIntrinsicEndpointEdge,hB,hS]

theorem gramIntrinsicDamagedBlock_degree_le_two {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicDamagedBlock p) (S : Quotient p.sample) :
    gramSampleDegree p (gramIntrinsicDamagedBlockEdges p b) S≤2 := by
  rcases b with B|e
  · change gramSampleDegree p (gramIntrinsicCleanBlockEdges p B) S≤2
    rcases gramIntrinsicCleanBlockEdges_degree_zero_or_two p B S with h|h <;> omega
  · have hh : gramSampleDegree p {e.val} S=
        (if Quotient.mk p.sample e.val=S then 1 else 0)+
          (if Quotient.mk p.sample (nextIndex e.val)=S then 1 else 0) := by
      simp [gramSampleDegree]
    change gramSampleDegree p {e.val} S≤2
    rw [hh]
    split_ifs <;> omega

theorem gramIntrinsic_global_endpoint_traversals_le_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (i : GramIntrinsicDamagedIncidence p) :
    (Finset.univ.filter (fun a : GramSampleEndpoint k =>
      gramIntrinsicEndpointEdge p a=s(Sum.inl i.2.val,Sum.inr i.1))).card≤2 := by
  have he : Finset.univ.filter (fun a : GramSampleEndpoint k =>
      gramIntrinsicEndpointEdge p a=s(Sum.inl i.2.val,Sum.inr i.1))=
      Finset.univ.filter (fun a : GramSampleEndpoint k =>
        a.1∈gramIntrinsicDamagedBlockEdges p i.1 ∧ gramSampleEndpointClass p a=i.2.val) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,gramIntrinsicEndpointEdge_eq_iff p W]
  rw [he,gramSampleEndpointFiber_card]
  exact gramIntrinsicDamagedBlock_degree_le_two p i.1 i.2.val

noncomputable def gramIntrinsicCorePortFiber {k : ℕ} (p : GramWickPattern k)
    (u v : GramIntrinsicCoreVertex p) : Finset (GramSampleEndpoint k) :=
  Finset.univ.filter (fun a => gramIntrinsicEndpointEdge p a=s(u.val,v.val))

noncomputable def gramIntrinsicCoreAttachmentPortsAt {k : ℕ} (p : GramWickPattern k)
    (u : GramIntrinsicCoreVertex p) : Finset (GramSampleEndpoint k) :=
  ((gramIntrinsicCoreGraph p).neighborFinset u).biUnion (gramIntrinsicCorePortFiber p u)

noncomputable def gramIntrinsicCoreAttachmentPorts {k : ℕ} (p : GramWickPattern k) :
    Finset (GramSampleEndpoint k) :=
  (gramIntrinsicCoreAttachments p).biUnion (gramIntrinsicCoreAttachmentPortsAt p)

theorem mem_gramIntrinsicCoreAttachmentPorts {k : ℕ} (p : GramWickPattern k)
    (a : GramSampleEndpoint k) : a∈gramIntrinsicCoreAttachmentPorts p ↔
    ∃ u∈gramIntrinsicCoreAttachments p,∃ v : GramIntrinsicCoreVertex p,
      (gramIntrinsicCoreGraph p).Adj u v ∧ gramIntrinsicEndpointEdge p a=s(u.val,v.val) := by
  simp only [gramIntrinsicCoreAttachmentPorts,gramIntrinsicCoreAttachmentPortsAt,
    gramIntrinsicCorePortFiber,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,
    true_and,SimpleGraph.mem_neighborFinset]

theorem gramIntrinsicCorePortFiber_card_le_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (u v : GramIntrinsicCoreVertex p)
    (huv : (gramIntrinsicCoreGraph p).Adj u v) :
    (gramIntrinsicCorePortFiber p u v).card≤2 := by
  have hG : s(u.val,v.val)∈(gramIntrinsicDamagedGraph p).edgeSet := huv
  let i := (gramIntrinsicDamagedIncidenceEdgeEquiv p).symm ⟨s(u.val,v.val),hG⟩
  have hi := congrArg Subtype.val
    ((gramIntrinsicDamagedIncidenceEdgeEquiv p).apply_symm_apply ⟨s(u.val,v.val),hG⟩)
  change s(Sum.inl i.2.val,Sum.inr i.1)=s(u.val,v.val) at hi
  have h := gramIntrinsic_global_endpoint_traversals_le_two p W i
  rw [hi] at h
  exact h

theorem gramIntrinsicCoreAttachmentPortsAt_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (u : GramIntrinsicCoreVertex p) :
    (gramIntrinsicCoreAttachmentPortsAt p u).card≤2*(gramIntrinsicCoreGraph p).degree u := by
  calc
    _≤∑ v∈(gramIntrinsicCoreGraph p).neighborFinset u,
        (gramIntrinsicCorePortFiber p u v).card := Finset.card_biUnion_le
    _≤∑ _v∈(gramIntrinsicCoreGraph p).neighborFinset u,2 := by
      apply Finset.sum_le_sum
      intro v hv
      exact gramIntrinsicCorePortFiber_card_le_two p W u v
        (by simpa only [SimpleGraph.mem_neighborFinset] using hv)
    _=_ := by simp [Nat.mul_comm]

theorem gramIntrinsicCoreAttachmentPorts_card_le_degree_sum {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) :
    (gramIntrinsicCoreAttachmentPorts p).card≤
      2*∑ u∈gramIntrinsicCoreAttachments p,(gramIntrinsicCoreGraph p).degree u := by
  calc
    _≤∑ u∈gramIntrinsicCoreAttachments p,(gramIntrinsicCoreAttachmentPortsAt p u).card :=
      Finset.card_biUnion_le
    _≤∑ u∈gramIntrinsicCoreAttachments p,2*(gramIntrinsicCoreGraph p).degree u :=
      Finset.sum_le_sum (fun u _ => gramIntrinsicCoreAttachmentPortsAt_card_le p W u)
    _=_ := by rw [Finset.mul_sum]

/-- Uniform O(delta) original endpoint marks, without replacing ports by
positions or adjoining every offcore neighbor of an attachment. -/
theorem gramIntrinsicCoreAttachmentPorts_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k) :
    (gramIntrinsicCoreAttachmentPorts p).card≤56*(gramDimensionDeficit p).toNat := by
  have hp := gramIntrinsicCoreAttachmentPorts_card_le_degree_sum p W
  have hd := gramIntrinsicCoreAttachments_degree_sum_le p W hcoord hk
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end
