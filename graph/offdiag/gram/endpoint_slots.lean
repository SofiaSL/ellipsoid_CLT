import graph.offdiag.gram.clean.block_restriction
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import graph.offdiag.gram.singleton_sample_mates

/-!
# Endpoint slots

This module collects the following parts, each in its own section:

- `damaged_incidence`: The actual positive-deficit Gram incidence network has few cycles
- `damaged_spanning_tree`: Actual incidence pruning with bounded original attachment ports
- `endpoint_slots`: Literal endpoint and coordinate-port coordinates for Gaussian slots
-/

/-! ## `damaged_incidence` -/

section

/-! # The actual positive-deficit Gram incidence network has few cycles

Keep every genuine clean twin-support block. Every remaining original edge
is a separate dirty block. This literal edge partition still follows the
original cyclic sample chronology. Its connected incidence graph has edge
excess at most the number of dirty non-tree anchors, hence at most 2 delta.
The possibly long dirty supports are not asserted to have small cardinal.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance damagedQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramCleanCoveredEdges {k : ℕ} (p : GramWickPattern k) : Finset (Fin k) :=
  (gramCleanAnchorEdges p).biUnion (gramCleanSupport p)

noncomputable def gramDirtyOriginalEdges {k : ℕ} (p : GramWickPattern k) : Finset (Fin k) :=
  Finset.univ\gramCleanCoveredEdges p

abbrev GramDamagedBlock {k : ℕ} (p : GramWickPattern k) :=
  gramCleanAnchorEdges p ⊕ gramDirtyOriginalEdges p

noncomputable def gramDamagedBlockEdges {k : ℕ} (p : GramWickPattern k) :
    GramDamagedBlock p→ Finset (Fin k)
  | .inl a => gramCleanSupport p a.val
  | .inr a => {a.val}

noncomputable def gramDamagedBlockSamples {k : ℕ} (p : GramWickPattern k)
    (b : GramDamagedBlock p) : Finset (Quotient p.sample) :=
  gramActiveSamples p (gramDamagedBlockEdges p b)

abbrev GramDamagedVertex {k : ℕ} (p : GramWickPattern k) :=
  Quotient p.sample ⊕ GramDamagedBlock p

abbrev GramDamagedIncidence {k : ℕ} (p : GramWickPattern k) :=
  Σ b : GramDamagedBlock p,gramDamagedBlockSamples p b

theorem gramDamagedBlock_cover {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    ∃ b : GramDamagedBlock p,e∈gramDamagedBlockEdges p b := by
  classical
  by_cases he : e∈gramCleanCoveredEdges p
  · obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp he
    exact ⟨.inl ⟨a,ha⟩,he⟩
  · exact ⟨.inr ⟨e,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,he⟩⟩,
      Finset.mem_singleton_self _⟩

theorem gramDamagedBlock_mem_unique {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Fin k) (b c : GramDamagedBlock p)
    (hb : e∈gramDamagedBlockEdges p b) (hc : e∈gramDamagedBlockEdges p c) : b=c := by
  classical
  rcases b with a|a <;> rcases c with d|d
  · apply congrArg Sum.inl
    apply Subtype.ext
    by_contra had
    exact (Finset.disjoint_left.mp
      (gramCleanSupports_disjoint p W a.val d.val a.property d.property had)) hb hc
  · have he : e=d.val := Finset.mem_singleton.mp hc
    have hn := (Finset.mem_sdiff.mp d.property).2
    exact False.elim (hn (he ▸ Finset.mem_biUnion.mpr ⟨a.val,a.property,hb⟩))
  · have he : e=a.val := Finset.mem_singleton.mp hb
    have hn := (Finset.mem_sdiff.mp a.property).2
    exact False.elim (hn (he ▸ Finset.mem_biUnion.mpr ⟨d.val,d.property,hc⟩))
  · apply congrArg Sum.inr
    apply Subtype.ext
    exact (Finset.mem_singleton.mp hb).symm.trans (Finset.mem_singleton.mp hc)

noncomputable def gramDamagedBlockOfEdge {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    GramDamagedBlock p := Classical.choose (gramDamagedBlock_cover p e)

theorem gramDamagedBlockOfEdge_mem {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    e∈gramDamagedBlockEdges p (gramDamagedBlockOfEdge p e) :=
  Classical.choose_spec (gramDamagedBlock_cover p e)

noncomputable def gramDamagedEdgeEquiv {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) :
    (Σ b : GramDamagedBlock p,gramDamagedBlockEdges p b)≃Fin k where
  toFun x := x.2.val
  invFun e := ⟨gramDamagedBlockOfEdge p e,⟨e,gramDamagedBlockOfEdge_mem p e⟩⟩
  left_inv x := by
    rcases x with ⟨b,⟨e,he⟩⟩
    have hb := gramDamagedBlock_mem_unique p W e (gramDamagedBlockOfEdge p e) b
      (gramDamagedBlockOfEdge_mem p e) he
    cases hb
    rfl
  right_inv _ := rfl

theorem gramDamagedBlockEdges_card_sum {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) : (∑ b : GramDamagedBlock p,(gramDamagedBlockEdges p b).card)=k := by
  have h := Fintype.card_congr (gramDamagedEdgeEquiv p W)
  simpa only [Fintype.card_sigma,Fintype.card_coe,Fintype.card_fin] using h

private theorem gram_single_edge_active_card_le_two {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    (gramActiveSamples p {e}).card≤2 := by
  classical
  have hsub : gramActiveSamples p {e}⊆
      {Quotient.mk p.sample e,Quotient.mk p.sample (nextIndex e)} := by
    intro S hS
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_cases hs : S=Quotient.mk p.sample e
    · exact Or.inl hs
    by_cases ht : S=Quotient.mk p.sample (nextIndex e)
    · exact Or.inr ht
    have hp := (mem_gramActiveSamples p {e} S).mp hS
    have hz : gramSampleDegree p {e} S=0 := by
      simp [gramSampleDegree,Ne.symm hs,Ne.symm ht]
    omega
  have hpair : ({Quotient.mk p.sample e,Quotient.mk p.sample (nextIndex e)} :
      Finset (Quotient p.sample)).card≤2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le
      (Quotient.mk p.sample e) ({Quotient.mk p.sample (nextIndex e)} : Finset (Quotient p.sample))
  exact (Finset.card_le_card hsub).trans hpair

/-- All clean blocks cost one incidence per original edge; every leftover
physical edge costs at most two sample incidences. -/
theorem gramDamagedIncidence_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) :
    Nat.card (GramDamagedIncidence p)≤ k+(gramDirtyOriginalEdges p).card := by
  have he := gramDamagedBlockEdges_card_sum p W
  have he' : (∑ a : gramCleanAnchorEdges p,(gramCleanSupport p a.val).card)+
      (gramDirtyOriginalEdges p).card=k := by
    simpa only [Fintype.sum_sum_type,gramDamagedBlockEdges,Finset.card_singleton,
      Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul,mul_one] using he
  have hc (a : gramCleanAnchorEdges p) :
      (gramDamagedBlockSamples p (.inl a)).card=(gramCleanSupport p a.val).card :=
    gramCleanSupport_active_card_eq_edges p W a.val a.property
  have hd (a : gramDirtyOriginalEdges p) : (gramDamagedBlockSamples p (.inr a)).card≤2 :=
    gram_single_edge_active_card_le_two p a.val
  calc
    _=(∑ a : gramCleanAnchorEdges p,(gramDamagedBlockSamples p (.inl a)).card)+
        ∑ a : gramDirtyOriginalEdges p,(gramDamagedBlockSamples p (.inr a)).card := by
      simp only [GramDamagedIncidence,Nat.card_eq_fintype_card,Fintype.card_sigma,
        Fintype.card_coe,Fintype.sum_sum_type]
    _≤(∑ a : gramCleanAnchorEdges p,(gramCleanSupport p a.val).card)+
        ∑ _a : gramDirtyOriginalEdges p,2 := by
      apply Nat.add_le_add
      · exact le_of_eq (Finset.sum_congr rfl (fun a _ => hc a))
      · exact Finset.sum_le_sum (fun a _ => hd a)
    _=k+(gramDirtyOriginalEdges p).card := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul]
      omega

def gramDamagedGraph {k : ℕ} (p : GramWickPattern k) : SimpleGraph (GramDamagedVertex p) where
  Adj u v := match u,v with
    | .inl S,.inr b => S∈gramDamagedBlockSamples p b
    | .inr b,.inl S => S∈gramDamagedBlockSamples p b
    | _,_ => False
  symm := ⟨by intro u v h;cases u <;> cases v <;> exact h⟩
  loopless := ⟨by intro u;cases u <;> exact id⟩

noncomputable def gramDamagedIncidenceEdgeEquiv {k : ℕ} (p : GramWickPattern k) :
    GramDamagedIncidence p≃(gramDamagedGraph p).edgeSet := by
  classical
  let f : GramDamagedIncidence p→(gramDamagedGraph p).edgeSet :=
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

theorem gramDamagedGraph_edge_samples_reachable {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    (gramDamagedGraph p).Reachable (.inl (Quotient.mk p.sample e))
      (.inl (Quotient.mk p.sample (nextIndex e))) := by
  let b := gramDamagedBlockOfEdge p e
  have he : e∈gramDamagedBlockEdges p b := gramDamagedBlockOfEdge_mem p e
  have hs : Quotient.mk p.sample e∈gramDamagedBlockSamples p b :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ e he)
  have ht : Quotient.mk p.sample (nextIndex e)∈gramDamagedBlockSamples p b :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_target_pos p _ e he)
  exact (show (gramDamagedGraph p).Adj (.inl (Quotient.mk p.sample e)) (.inr b) from hs).reachable.trans
    (show (gramDamagedGraph p).Adj (.inr b) (.inl (Quotient.mk p.sample (nextIndex e))) from ht).reachable

private theorem gramDamaged_root_to_sample {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (S : Quotient p.sample) :
    (gramDamagedGraph p).Reachable (.inl (gramRootSampleClass p hk)) (.inl S) := by
  have hprefix : ∀ (n : ℕ) (hn : n < k),(gramDamagedGraph p).Reachable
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
      have hstep := gramDamagedGraph_edge_samples_reachable p (⟨n,hn0⟩ : Fin k)
      rw [hnext] at hstep
      exact (ih hn0).trans hstep
  induction S using Quotient.inductionOn with
  | h i => exact hprefix i.val i.isLt

theorem gramDamagedGraph_connected {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    (gramDamagedGraph p).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable (gramDamagedGraph p)).mpr
  refine ⟨.inl (gramRootSampleClass p hk),?_⟩
  intro x
  rcases x with S|b
  · exact gramDamaged_root_to_sample p hk S
  · have hblock : ∃ e : Fin k,e∈gramDamagedBlockEdges p b := by
      rcases b with a|a
      · exact ⟨a.val,(mem_coordinateEdgeSupport_iff_exists p _ a.val).mpr ⟨0,rfl⟩⟩
      · exact ⟨a.val,Finset.mem_singleton_self _⟩
    obtain ⟨e,he⟩ := hblock
    have hs : Quotient.mk p.sample e∈gramDamagedBlockSamples p b :=
      (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ e he)
    exact (gramDamaged_root_to_sample p hk _).trans
      (show (gramDamagedGraph p).Adj (.inl (Quotient.mk p.sample e)) (.inr b) from hs).reachable

theorem gramDamagedVertex_card {k : ℕ} (p : GramWickPattern k) :
    Nat.card (GramDamagedVertex p)=Nat.card (Quotient p.sample)+
      (gramCleanAnchorEdges p).card+(gramDirtyOriginalEdges p).card := by
  simp only [GramDamagedVertex,GramDamagedBlock,
    Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_coe,Nat.add_assoc]

theorem gramClean_dirty_anchor_count {k : ℕ} (p : GramWickPattern k) :
    (gramCleanAnchorEdges p).card+(gramDirtyAnchorEdges p).card=
      k-(gramDiscoveryTreeEdges p).card := by
  have hsub : gramCleanAnchorEdges p⊆Finset.univ\gramDiscoveryTreeEdges p := by
    intro e he
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,((mem_gramCleanAnchorEdges p e).mp he).1⟩
  have hh := Finset.card_sdiff_add_card_eq_card hsub
  change (gramDirtyAnchorEdges p).card+(gramCleanAnchorEdges p).card=_ at hh
  have hc : (Finset.univ\gramDiscoveryTreeEdges p).card=k-(gramDiscoveryTreeEdges p).card := by
    simp only [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,Fintype.card_fin]
  rw [hc] at hh
  omega

/-- The actual connected damaged incidence network has at most 2 delta
independent graph cycles. The dirty physical edge set itself may be long. -/
theorem gramDamagedGraph_edge_excess_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    Nat.card (gramDamagedGraph p).edgeSet+1≤
      Nat.card (GramDamagedVertex p)+2*(gramDimensionDeficit p).toNat := by
  have he := gramDamagedIncidence_card_le p W
  rw [Nat.card_congr (gramDamagedIncidenceEdgeEquiv p)] at he
  have hv := gramDamagedVertex_card p
  have ha := gramClean_dirty_anchor_count p
  have hd := gramDirtyAnchorEdges_card_le_two_deficit p W hk
  have ht := gramDiscoveryTree_card p hk
  have hle : (gramDiscoveryTreeEdges p).card≤ k := by
    simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_univ (gramDiscoveryTreeEdges p)
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `damaged_spanning_tree` -/

section

/-! # Actual incidence pruning with bounded original attachment ports

Choose a spanning tree of the genuine damaged incidence network. At most
2 delta original incidences are removed. Each incidence has at most two
literal sample-endpoint ports in its original block, so the entire cut is
located by at most 4 delta original endpoint ports. Clean twin-support
blocks and their actual coordinate identities remain explicit throughout.
This is graph pruning; no repaired cyclic trace or noncrossing partition
is asserted without a later original-position surgery.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance damagedTreeQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance damagedTreeEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _

noncomputable def gramDamagedSpanningTree {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    SimpleGraph (GramDamagedVertex p) :=
  Classical.choose ((gramDamagedGraph_connected p hk).exists_isTree_le)

theorem gramDamagedSpanningTree_le {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    gramDamagedSpanningTree p hk≤ gramDamagedGraph p :=
  (Classical.choose_spec ((gramDamagedGraph_connected p hk).exists_isTree_le)).1

theorem gramDamagedSpanningTree_isTree {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    (gramDamagedSpanningTree p hk).IsTree :=
  (Classical.choose_spec ((gramDamagedGraph_connected p hk).exists_isTree_le)).2

noncomputable def gramDamagedExtraEdges {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    Finset (Sym2 (GramDamagedVertex p)) :=
  (gramDamagedGraph p).edgeFinset\(gramDamagedSpanningTree p hk).edgeFinset

theorem gramDamagedExtraEdges_card_le_two_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramDamagedExtraEdges p hk).card≤2*(gramDimensionDeficit p).toNat := by
  have hs := SimpleGraph.edgeFinset_mono (gramDamagedSpanningTree_le p hk)
  have hc := Finset.card_sdiff_add_card_eq_card hs
  change (gramDamagedExtraEdges p hk).card+
    (gramDamagedSpanningTree p hk).edgeFinset.card=(gramDamagedGraph p).edgeFinset.card at hc
  have ht := (gramDamagedSpanningTree_isTree p hk).card_edgeFinset
  have he := gramDamagedGraph_edge_excess_le p W hk
  have hg : (gramDamagedGraph p).edgeFinset.card=Nat.card (gramDamagedGraph p).edgeSet := by
    rw [SimpleGraph.edgeFinset_card,Nat.card_eq_fintype_card]
  have hv : Fintype.card (GramDamagedVertex p)=Nat.card (GramDamagedVertex p) :=
    (Nat.card_eq_fintype_card).symm
  rw [hg] at hc
  rw [hv] at ht
  omega

/-- These are actual sample/block incidences, not arbitrary graph edge addresses. -/
noncomputable def gramDamagedExtraIncidences {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    Finset (GramDamagedIncidence p) :=
  Finset.univ.filter (fun a => s(Sum.inl a.2.val,Sum.inr a.1)∈gramDamagedExtraEdges p hk)

theorem gramDamagedExtraIncidences_card {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    (gramDamagedExtraIncidences p hk).card=(gramDamagedExtraEdges p hk).card := by
  classical
  apply Finset.card_bij (fun a _ => s(Sum.inl a.2.val,Sum.inr a.1))
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro a _ b _ hab
    apply (gramDamagedIncidenceEdgeEquiv p).injective
    exact Subtype.ext hab
  · intro e he
    have hG : e∈(gramDamagedGraph p).edgeSet := by
      exact (SimpleGraph.mem_edgeFinset).mp (Finset.mem_sdiff.mp he).1
    let a := (gramDamagedIncidenceEdgeEquiv p).symm ⟨e,hG⟩
    have ha := congrArg Subtype.val ((gramDamagedIncidenceEdgeEquiv p).apply_symm_apply ⟨e,hG⟩)
    change s(Sum.inl a.2.val,Sum.inr a.1)=e at ha
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha.symm ▸ he⟩,ha⟩

theorem gramDamagedExtraIncidences_card_le_two_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramDamagedExtraIncidences p hk).card≤2*(gramDimensionDeficit p).toNat := by
  rw [gramDamagedExtraIncidences_card]
  exact gramDamagedExtraEdges_card_le_two_deficit p W hk

abbrev GramSampleEndpoint (k : ℕ) := Fin k×Fin 2

noncomputable def gramSampleEndpointClass {k : ℕ} (p : GramWickPattern k)
    (a : GramSampleEndpoint k) : Quotient p.sample :=
  if a.2=0 then Quotient.mk p.sample a.1 else Quotient.mk p.sample (nextIndex a.1)

noncomputable def gramDamagedAttachmentPorts {k : ℕ} (p : GramWickPattern k)
    (a : GramDamagedIncidence p) : Finset (GramSampleEndpoint k) :=
  Finset.univ.filter (fun x => x.1∈gramDamagedBlockEdges p a.1 ∧
    gramSampleEndpointClass p x=a.2.val)

/-- An incidence fiber counts the original source and target endpoints,
including the two distinct endpoints of an original loop. -/
theorem gramSampleEndpointFiber_card {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (S : Quotient p.sample) :
    (Finset.univ.filter (fun a : GramSampleEndpoint k =>
      a.1∈F ∧ gramSampleEndpointClass p a=S)).card=gramSampleDegree p F S := by
  classical
  rw [Finset.card_filter,Fintype.sum_prod_type]
  unfold gramSampleDegree
  apply Finset.sum_congr rfl
  intro e _
  conv_lhs => simp only [Fin.sum_univ_two]
  by_cases he : e∈F
  · simp [gramSampleEndpointClass,he]
  · simp [he]

theorem gramDamagedBlock_degree_le_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (b : GramDamagedBlock p) (S : Quotient p.sample) :
    gramSampleDegree p (gramDamagedBlockEdges p b) S≤2 := by
  rcases b with a|a
  · change gramSampleDegree p (gramCleanSupport p a.val) S≤2
    rcases gramCleanSupport_degree_zero_or_two p W a.val a.property S with h|h <;> omega
  · have hh : gramSampleDegree p {a.val} S=
        (if Quotient.mk p.sample a.val=S then 1 else 0)+
          (if Quotient.mk p.sample (nextIndex a.val)=S then 1 else 0) := by
      simp [gramSampleDegree]
    change gramSampleDegree p {a.val} S≤2
    rw [hh]
    split_ifs <;> omega

theorem gramDamagedAttachmentPorts_card_le_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (a : GramDamagedIncidence p) :
    (gramDamagedAttachmentPorts p a).card≤2 := by
  rw [gramDamagedAttachmentPorts,gramSampleEndpointFiber_card]
  exact gramDamagedBlock_degree_le_two p W a.1 a.2.val

noncomputable def gramDamagedExceptionalSamplePorts {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) : Finset (GramSampleEndpoint k) :=
  (gramDamagedExtraIncidences p hk).biUnion (gramDamagedAttachmentPorts p)

/-- The actual cycle cut is located by at most 4 delta literal endpoint
ports; their original block identities are preserved by the incidence code. -/
theorem gramDamagedExceptionalSamplePorts_card_le_four_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramDamagedExceptionalSamplePorts p hk).card≤4*(gramDimensionDeficit p).toNat := by
  calc
    _≤∑ a∈gramDamagedExtraIncidences p hk,(gramDamagedAttachmentPorts p a).card :=
      Finset.card_biUnion_le
    _≤∑ _a∈gramDamagedExtraIncidences p hk,2 :=
      Finset.sum_le_sum (fun a _ => gramDamagedAttachmentPorts_card_le_two p W a)
    _=2*(gramDamagedExtraIncidences p hk).card := by
      simp only [Finset.sum_const,smul_eq_mul];omega
    _≤4*(gramDimensionDeficit p).toNat := by
      have hh := gramDamagedExtraIncidences_card_le_two_deficit p W hk
      omega

/-- This is literal graph surgery: deleting exactly the recorded extra
edges gives the chosen genuine spanning tree. -/
theorem gramDamaged_delete_extra_eq_spanningTree {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    (gramDamagedGraph p).deleteEdges (gramDamagedExtraEdges p hk : Set (Sym2 (GramDamagedVertex p)))=
      gramDamagedSpanningTree p hk := by
  classical
  ext u v
  rw [SimpleGraph.deleteEdges_adj]
  constructor
  · intro h
    by_contra hn
    have he : s(u,v)∈gramDamagedExtraEdges p hk := Finset.mem_sdiff.mpr
      ⟨SimpleGraph.mem_edgeFinset.mpr h.1,fun ht => hn (SimpleGraph.mem_edgeFinset.mp ht)⟩
    exact h.2 he
  · intro h
    refine ⟨gramDamagedSpanningTree_le p hk h,?_⟩
    intro he
    exact (Finset.mem_sdiff.mp he).2 (SimpleGraph.mem_edgeFinset.mpr h)

theorem gramDamaged_delete_extra_isTree {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    ((gramDamagedGraph p).deleteEdges
      (gramDamagedExtraEdges p hk : Set (Sym2 (GramDamagedVertex p)))).IsTree := by
  rw [gramDamaged_delete_extra_eq_spanningTree]
  exact gramDamagedSpanningTree_isTree p hk

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `endpoint_slots` -/

section

/-! # Literal endpoint and coordinate-port coordinates for Gaussian slots -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

def gramEndpointSlot {k : ℕ} (a : GramSampleEndpoint k) (u : Fin 2) : GramWickSlot k :=
  if a.2=0 then gramOutgoingSlot a.1 u else gramIncomingSlot a.1 u

def gramSlotEndpoint {k : ℕ} (x : GramWickSlot k) : GramSampleEndpoint k :=
  (x.1.1,if x.1.2.val<2 then 0 else 1)

def gramSlotPort {k : ℕ} (x : GramWickSlot k) : Fin 2 := (gramFactorCoordinate x.1).2

@[simp] theorem gramEndpointSlot_endpoint {k : ℕ} (a : GramSampleEndpoint k) (u : Fin 2) :
    gramSlotEndpoint (gramEndpointSlot a u)=a := by
  rcases a with ⟨e,s⟩
  fin_cases s <;> fin_cases u <;> rfl

@[simp] theorem gramEndpointSlot_port {k : ℕ} (a : GramSampleEndpoint k) (u : Fin 2) :
    gramSlotPort (gramEndpointSlot a u)=u := by
  rcases a with ⟨e,s⟩
  fin_cases s <;> fin_cases u <;> rfl

@[simp] theorem gramEndpointSlot_coordinate {k : ℕ} (a : GramSampleEndpoint k) (u : Fin 2) :
    gramFactorCoordinate (gramEndpointSlot a u).1=(a.1,u) := by
  rcases a with ⟨e,s⟩
  fin_cases s <;> fin_cases u <;> rfl

@[simp] theorem gramEndpointSlot_edge {k : ℕ} (a : GramSampleEndpoint k) (u : Fin 2) :
    (gramEndpointSlot a u).1.1=a.1 := by
  rcases a with ⟨e,s⟩
  fin_cases s <;> fin_cases u <;> rfl

@[simp] theorem gramEndpointSlot_sample_class {k : ℕ} (p : GramWickPattern k)
    (a : GramSampleEndpoint k) (u : Fin 2) :
    Quotient.mk p.sample (gramFactorSample (gramEndpointSlot a u).1)=
      gramSampleEndpointClass p a := by
  rcases a with ⟨e,s⟩
  fin_cases s <;> fin_cases u <;> rfl

@[simp] theorem gramEndpointSlot_eta {k : ℕ} (x : GramWickSlot k) :
    gramEndpointSlot (gramSlotEndpoint x) (gramSlotPort x)=x := by
  rcases x with ⟨⟨e,u⟩,r⟩
  have hr : r=0 := Subsingleton.elim _ _
  subst r
  fin_cases u <;> rfl

def gramEndpointSlotEquiv (k : ℕ) : GramSampleEndpoint k × Fin 2 ≃ GramWickSlot k where
  toFun x := gramEndpointSlot x.1 x.2
  invFun x := (gramSlotEndpoint x,gramSlotPort x)
  left_inv x := Prod.ext (gramEndpointSlot_endpoint x.1 x.2) (gramEndpointSlot_port x.1 x.2)
  right_inv x := gramEndpointSlot_eta x

@[simp] theorem gramSlotEndpoint_sample_class {k : ℕ} (p : GramWickPattern k)
    (x : GramWickSlot k) :
    gramSampleEndpointClass p (gramSlotEndpoint x)=Quotient.mk p.sample (gramFactorSample x.1) := by
  rw [←gramEndpointSlot_sample_class p (gramSlotEndpoint x) (gramSlotPort x),gramEndpointSlot_eta]

end EllipsoidFitting.Graph.CompressedLiftGram

end
