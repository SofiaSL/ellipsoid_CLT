import graph.offdiag.gram.endpoint_slots
import graph.cyclic_bool_cut_count
import graph.offdiag.gram.sample.noncrossing
import graph.finite.noncrossing.partition
import Mathlib.Data.Finset.Sort

/-!
# Interval

This module collects the following parts, each in its own section:

- `interval_noncrossing`: Actual sample noncrossing on intervals avoiding the recorded cut ports
- `interval_partition`: Canonical unchanged-label noncrossing pieces at positive Gram deficit
-/

/-! ## `interval_noncrossing` -/

section

/-! # Actual sample noncrossing on intervals avoiding the recorded cut ports

Both original source and target endpoint ports are retained in the actual
spanning tree on a clean interval. A tree cut separating two sample classes
then has at most two transitions along that interval. Three changes forced
by an alternating crossing contradict this literal degree bound.

The sample relation and all original positions are unchanged. This does
not discard the cross-interval class identifications needed for weights.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof OriginalEstimatesProof.CyclicCutCount

noncomputable local instance cleanIntervalQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cleanIntervalEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _

noncomputable def gramDamagedMarkedPositions {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    Finset (Fin k) := (gramDamagedExceptionalSamplePorts p hk).image Prod.fst

theorem gramDamagedMarkedPositions_card_le_four_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramDamagedMarkedPositions p hk).card≤4*(gramDimensionDeficit p).toNat :=
  Finset.card_image_le.trans (gramDamagedExceptionalSamplePorts_card_le_four_deficit p W hk)

theorem gramDamaged_not_marked_iff {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) (e : Fin k) :
    e∉gramDamagedMarkedPositions p hk ↔
      (e,0)∉gramDamagedExceptionalSamplePorts p hk ∧
      (e,1)∉gramDamagedExceptionalSamplePorts p hk := by
  classical
  constructor
  · intro h
    constructor
    · intro hm;exact h (Finset.mem_image.mpr ⟨(e,0),hm,rfl⟩)
    · intro hm;exact h (Finset.mem_image.mpr ⟨(e,1),hm,rfl⟩)
  · rintro ⟨h0,h1⟩ he
    obtain ⟨⟨b,u⟩,hu,hb⟩ := Finset.mem_image.mp he
    change b=e at hb
    subst b
    fin_cases u
    · exact h0 hu
    · exact h1 hu

def GramDamagedCleanInterval {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) (a d : Fin k) : Prop :=
  ∀ e : Fin k,a≤ e → e < d →
    (e,0)∉gramDamagedExceptionalSamplePorts p hk ∧
    (e,1)∉gramDamagedExceptionalSamplePorts p hk

/-- A literal unmarked endpoint lies on an actual retained incidence.
This also specifies exactly how every recorded cut port is attached. -/
theorem gramDamaged_endpoint_incidence_retained {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (i : GramDamagedIncidence p) (e : Fin k) (u : Fin 2)
    (he : e∈gramDamagedBlockEdges p i.1)
    (hc : gramSampleEndpointClass p (e,u)=i.2.val)
    (hclean : (e,u)∉gramDamagedExceptionalSamplePorts p hk) :
    (gramDamagedSpanningTree p hk).Adj (.inl i.2.val) (.inr i.1) := by
  classical
  by_contra hT
  have heG : s(Sum.inl i.2.val,Sum.inr i.1)∈(gramDamagedGraph p).edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr i.2.property
  have hnT : s(Sum.inl i.2.val,Sum.inr i.1)∉(gramDamagedSpanningTree p hk).edgeFinset :=
    fun h => hT (SimpleGraph.mem_edgeFinset.mp h)
  have hi : i∈gramDamagedExtraIncidences p hk :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨heG,hnT⟩⟩
  exact hclean (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hc⟩⟩)

noncomputable def gramDamagedTreeCutColor {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (cut : GramDamagedIncidence p) (root v : GramDamagedVertex p) : Bool :=
  decide (((gramDamagedSpanningTree p hk).deleteEdges
    {s(Sum.inl cut.2.val,Sum.inr cut.1)}).Reachable root v)

theorem gramDamagedTreeCutColor_eq_of_other {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (cut : GramDamagedIncidence p) (root : GramDamagedVertex p)
    (S : Quotient p.sample) (b : GramDamagedBlock p)
    (hT : (gramDamagedSpanningTree p hk).Adj (.inl S) (.inr b))
    (hne : ¬(S=cut.2.val ∧ b=cut.1)) :
    gramDamagedTreeCutColor p hk cut root (.inl S)=gramDamagedTreeCutColor p hk cut root (.inr b) := by
  classical
  have he : s(Sum.inl S,Sum.inr b)≠s(Sum.inl cut.2.val,Sum.inr cut.1) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨hS,hb⟩|⟨hbad,_⟩
    · exact hne ⟨Sum.inl.inj hS,Sum.inr.inj hb⟩
    · cases hbad
  have ha : ((gramDamagedSpanningTree p hk).deleteEdges
      {s(Sum.inl cut.2.val,Sum.inr cut.1)}).Adj (.inl S) (.inr b) :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hT,by simpa only [Set.mem_singleton_iff] using he⟩
  unfold gramDamagedTreeCutColor
  exact decide_eq_decide.mpr ⟨fun h => h.trans ha.reachable,fun h => h.trans ha.reachable.symm⟩

theorem gramDamagedTree_exists_separating_cut {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (u v : GramDamagedVertex p) (hne : u≠v) :
    ∃ cut : GramDamagedIncidence p,
      gramDamagedTreeCutColor p hk cut u u≠gramDamagedTreeCutColor p hk cut u v := by
  classical
  have htree := gramDamagedSpanningTree_isTree p hk
  obtain ⟨w,hw,_⟩ := htree.existsUnique_path u v
  have hnil : w.edges≠[] := SimpleGraph.Walk.edges_eq_nil.not.mpr (SimpleGraph.Walk.not_nil_of_ne hne)
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil w.edges hnil
  have heG : e∈(gramDamagedGraph p).edgeSet :=
    SimpleGraph.edgeSet_mono (gramDamagedSpanningTree_le p hk) (w.edges_subset_edgeSet he)
  let cut := (gramDamagedIncidenceEdgeEquiv p).symm ⟨e,heG⟩
  have hcut := congrArg Subtype.val ((gramDamagedIncidenceEdgeEquiv p).apply_symm_apply ⟨e,heG⟩)
  change s(Sum.inl cut.2.val,Sum.inr cut.1)=e at hcut
  have he' : s(Sum.inl cut.2.val,Sum.inr cut.1)∈w.edges := hcut.symm ▸ he
  have hnot := gramTree_path_edge_separates _ htree w hw he'
  refine ⟨cut,?_⟩
  have htrue : gramDamagedTreeCutColor p hk cut u u=true := by
    unfold gramDamagedTreeCutColor
    simp only [decide_eq_true_eq]
    exact SimpleGraph.Reachable.refl u
  have hfalse : gramDamagedTreeCutColor p hk cut u v=false := by
    unfold gramDamagedTreeCutColor
    exact decide_eq_false_iff_not.mpr hnot
  rw [htrue,hfalse]
  decide

noncomputable def gramIntervalBoolCutEdges {k : ℕ} (f : Fin k→ Bool) (a d : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun e => a≤ e ∧ e < d ∧ f e≠f (nextIndex e))

/-- On a literal clean interval every transition crosses only the single
retained cut incidence, whose original block/sample degree is at most two. -/
theorem gramDamagedCleanInterval_cut_count_le_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (a d : Fin k)
    (hclean : GramDamagedCleanInterval p hk a d) (cut : GramDamagedIncidence p)
    (root : GramDamagedVertex p) :
    (gramIntervalBoolCutEdges (fun e => gramDamagedTreeCutColor p hk cut root
      (.inl (Quotient.mk p.sample e))) a d).card≤2 := by
  classical
  have hdegree : (gramIntervalBoolCutEdges (fun e => gramDamagedTreeCutColor p hk cut root
      (.inl (Quotient.mk p.sample e))) a d).card≤
      gramSampleDegree p (gramDamagedBlockEdges p cut.1) cut.2.val := by
    rw [gramIntervalBoolCutEdges,Finset.card_filter]
    unfold gramSampleDegree
    apply Finset.sum_le_sum
    intro e _
    by_cases hlow : a≤ e
    · by_cases hhigh : e < d
      · simp only [hlow,hhigh,true_and]
        let b := gramDamagedBlockOfEdge p e
        have he : e∈gramDamagedBlockEdges p b := gramDamagedBlockOfEdge_mem p e
        have hs : Quotient.mk p.sample e∈gramDamagedBlockSamples p b :=
          (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ e he)
        have ht : Quotient.mk p.sample (nextIndex e)∈gramDamagedBlockSamples p b :=
          (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_target_pos p _ e he)
        let isrc : GramDamagedIncidence p := ⟨b,⟨Quotient.mk p.sample e,hs⟩⟩
        let itgt : GramDamagedIncidence p := ⟨b,⟨Quotient.mk p.sample (nextIndex e),ht⟩⟩
        have hTs : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample e)) (.inr b) :=
          gramDamaged_endpoint_incidence_retained p hk isrc e 0 he rfl (hclean e hlow hhigh).1
        have hTt : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample (nextIndex e))) (.inr b) :=
          gramDamaged_endpoint_incidence_retained p hk itgt e 1 he
            (by simp [gramSampleEndpointClass,itgt]) (hclean e hlow hhigh).2
        by_cases hb : b=cut.1
        · have hecut : e∈gramDamagedBlockEdges p cut.1 := hb ▸ he
          simp only [hecut,ite_true]
          by_cases hsource : Quotient.mk p.sample e=cut.2.val
          · split_ifs <;> omega
          · by_cases htarget : Quotient.mk p.sample (nextIndex e)=cut.2.val
            · split_ifs <;> omega
            · have hs' := gramDamagedTreeCutColor_eq_of_other p hk cut root _ b hTs (fun h => hsource h.1)
              have ht' := gramDamagedTreeCutColor_eq_of_other p hk cut root _ b hTt (fun h => htarget h.1)
              have heq := hs'.trans ht'.symm
              simp only [heq,ne_eq,not_true_eq_false,ite_false,hsource,htarget,zero_add]
              exact le_rfl
        · have hs' := gramDamagedTreeCutColor_eq_of_other p hk cut root _ b hTs (fun h => hb h.2)
          have ht' := gramDamagedTreeCutColor_eq_of_other p hk cut root _ b hTt (fun h => hb h.2)
          have heq := hs'.trans ht'.symm
          simp only [heq,ne_eq,not_true_eq_false,ite_false]
          exact Nat.zero_le _
      · simp only [hhigh,false_and,and_false,ite_false]
        exact Nat.zero_le _
    · simp only [hlow,false_and,ite_false]
      exact Nat.zero_le _
  exact hdegree.trans (gramDamagedBlock_degree_le_two p W cut.1 cut.2.val)

/-- The actual unchanged sample relation is noncrossing inside every
original interval avoiding BOTH recorded endpoint ports at every edge. -/
theorem gram_sample_noncrossing_on_clean_interval {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (a b c d : Fin k)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hclean : GramDamagedCleanInterval p hk a d)
    (hac : p.sample.r a c) (hbd : p.sample.r b d) : p.sample.r a b := by
  classical
  by_contra hne
  have hab' : (Sum.inl (Quotient.mk p.sample a) : GramDamagedVertex p)≠
      Sum.inl (Quotient.mk p.sample b) := fun h => hne (Quotient.exact (Sum.inl.inj h))
  obtain ⟨cut,hsep⟩ := gramDamagedTree_exists_separating_cut p hk _ _ hab'
  let f : Fin k→ Bool := fun e => gramDamagedTreeCutColor p hk cut
    (.inl (Quotient.mk p.sample a)) (.inl (Quotient.mk p.sample e))
  have hfac : f a=f c := congrArg (fun S => gramDamagedTreeCutColor p hk cut
    (.inl (Quotient.mk p.sample a)) (.inl S)) (Quotient.sound hac)
  have hfbd : f b=f d := congrArg (fun S => gramDamagedTreeCutColor p hk cut
    (.inl (Quotient.mk p.sample a)) (.inl S)) (Quotient.sound hbd)
  have hbc' : f b≠f c := by rw [←hfac];exact Ne.symm hsep
  have hcd' : f c≠f d := by rw [←hfac,←hfbd];exact hsep
  obtain ⟨x,hax,hxb,hx⟩ := exists_color_change_between f a b hab hsep
  obtain ⟨y,hby,hyc,hy⟩ := exists_color_change_between f b c hbc hbc'
  obtain ⟨z,hcz,hzd,hz⟩ := exists_color_change_between f c d hcd hcd'
  have hxy : x≠y := by intro h;subst y;omega
  have hxz : x≠z := by intro h;subst z;omega
  have hyz : y≠z := by intro h;subst z;omega
  have hsub : ({x,y,z} : Finset (Fin k))⊆gramIntervalBoolCutEdges f a d := by
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with he|he|he
    · subst e;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hax,by omega,hx⟩
    · subst e;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,by omega,hy⟩
    · subst e;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,hzd,hz⟩
  have hc3 : ({x,y,z} : Finset (Fin k)).card=3 := by simp [hxy,hxz,hyz]
  have hge := Finset.card_le_card hsub
  have hle := gramDamagedCleanInterval_cut_count_le_two p W hk a d hclean cut
    (.inl (Quotient.mk p.sample a))
  change (gramIntervalBoolCutEdges f a d).card≤2 at hle
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `interval_partition` -/

section

/-! # Canonical unchanged-label noncrossing pieces at positive Gram deficit

The number of recorded original positions strictly before a position is
its canonical gap index. Equal indices leave every intervening edge clean.
Thus at most 4 delta + 1 ordered pieces partition the literal original word,
and each restricted sample partition is genuinely noncrossing. Every piece
maps injectively into the SAME original sample quotient; cross-piece class
identifications have not been replaced by independent label choices.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanPieceQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramCleanPieceIndex {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) (i : Fin k) :
    Fin ((gramDamagedMarkedPositions p hk).card+1) :=
  ⟨((gramDamagedMarkedPositions p hk).filter (fun e => e < i)).card,by
    have h := Finset.card_le_card (Finset.filter_subset (fun e => e < i) (gramDamagedMarkedPositions p hk))
    omega⟩

noncomputable def gramCleanPiecePositions {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (j : Fin ((gramDamagedMarkedPositions p hk).card+1)) : Finset (Fin k) :=
  Finset.univ.filter (fun i => gramCleanPieceIndex p hk i=j)

theorem mem_gramCleanPiecePositions {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (j : Fin ((gramDamagedMarkedPositions p hk).card+1)) (i : Fin k) :
    i∈gramCleanPiecePositions p hk j ↔ gramCleanPieceIndex p hk i=j := by
  simp only [gramCleanPiecePositions,Finset.mem_filter,Finset.mem_univ,true_and]

/-- Gap equality forbids every recorded original position between the two
positions. The exact source AND target endpoint avoidance is recovered. -/
theorem gramDamagedCleanInterval_of_pieceIndex_eq {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (a d : Fin k) (heq : gramCleanPieceIndex p hk a=gramCleanPieceIndex p hk d) :
    GramDamagedCleanInterval p hk a d := by
  classical
  have hcard := congrArg Fin.val heq
  change ((gramDamagedMarkedPositions p hk).filter (fun e => e < a)).card=
    ((gramDamagedMarkedPositions p hk).filter (fun e => e < d)).card at hcard
  intro e hae hed
  apply (gramDamaged_not_marked_iff p hk e).mp
  intro hem
  let A := (gramDamagedMarkedPositions p hk).filter (fun j => j < a)
  let D := (gramDamagedMarkedPositions p hk).filter (fun j => j < d)
  have hsub : A⊆D := by
    intro j hj
    obtain ⟨hjm,hja⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjm,by omega⟩
  have heD : e∈D := Finset.mem_filter.mpr ⟨hem,hed⟩
  have heA : e∉A := by
    intro h
    have hh := (Finset.mem_filter.mp h).2
    omega
  have hss : A⊂D := (Finset.ssubset_iff_of_subset hsub).mpr ⟨e,heD,heA⟩
  have hlt := Finset.card_lt_card hss
  change ((gramDamagedMarkedPositions p hk).filter (fun e => e < a)).card <
    ((gramDamagedMarkedPositions p hk).filter (fun e => e < d)).card at hlt
  omega

theorem gramCleanPiece_card_sum {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    (∑ j : Fin ((gramDamagedMarkedPositions p hk).card+1),
      (gramCleanPiecePositions p hk j).card)=k := by
  have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin k))
    (Finset.univ : Finset (Fin ((gramDamagedMarkedPositions p hk).card+1)))
    (gramCleanPieceIndex p hk)
  simpa only [gramCleanPiecePositions,Finset.mem_univ,Finset.filter_true,
    Finset.card_univ,Fintype.card_fin] using h

theorem gramCleanPiece_index_card_le_four_deficit_add_one {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k) :
    Nat.card (Fin ((gramDamagedMarkedPositions p hk).card+1))≤
      4*(gramDimensionDeficit p).toNat+1 := by
  rw [Nat.card_fin]
  have h := gramDamagedMarkedPositions_card_le_four_deficit p W hk
  omega

noncomputable def gramCleanPieceOrderEmb {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (j : Fin ((gramDamagedMarkedPositions p hk).card+1)) :
    Fin ((gramCleanPiecePositions p hk j).card)↪o Fin k :=
  (gramCleanPiecePositions p hk j).orderEmbOfFin rfl

theorem gramCleanPieceOrderEmb_mem {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (j : Fin ((gramDamagedMarkedPositions p hk).card+1))
    (i : Fin ((gramCleanPiecePositions p hk j).card)) :
    gramCleanPieceOrderEmb p hk j i∈gramCleanPiecePositions p hk j :=
  Finset.orderEmbOfFin_mem _ rfl i

noncomputable def gramCleanPieceSampleSetoid {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (j : Fin ((gramDamagedMarkedPositions p hk).card+1)) :
    Setoid (Fin ((gramCleanPiecePositions p hk j).card)) :=
  Setoid.comap (gramCleanPieceOrderEmb p hk j) p.sample

/-- Every canonical ordered piece satisfies the checked generic NC
condition on its literal sorted original positions. -/
theorem gramCleanPieceSample_noncrossing {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k)
    (j : Fin ((gramDamagedMarkedPositions p hk).card+1)) :
    FiniteNoncrossing.Noncrossing (gramCleanPieceSampleSetoid p hk j) := by
  intro a b c d hab hbc hcd hac hbd
  let E := gramCleanPieceOrderEmb p hk j
  have ha : gramCleanPieceIndex p hk (E a)=j :=
    (mem_gramCleanPiecePositions p hk j _).mp (gramCleanPieceOrderEmb_mem p hk j a)
  have hd : gramCleanPieceIndex p hk (E d)=j :=
    (mem_gramCleanPiecePositions p hk j _).mp (gramCleanPieceOrderEmb_mem p hk j d)
  have hclean := gramDamagedCleanInterval_of_pieceIndex_eq p hk (E a) (E d) (ha.trans hd.symm)
  exact gram_sample_noncrossing_on_clean_interval p W hk (E a) (E b) (E c) (E d)
    (E.strictMono hab) (E.strictMono hbc) (E.strictMono hcd) hclean hac hbd

/-- Piece labels refer to the original quotient, so one shared sample
class can still occur in several pieces without paying another sample label. -/
noncomputable def gramCleanPieceSampleClassMap {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (j : Fin ((gramDamagedMarkedPositions p hk).card+1)) :
    Quotient (gramCleanPieceSampleSetoid p hk j)→ Quotient p.sample :=
  Quotient.map (gramCleanPieceOrderEmb p hk j) (fun _ _ h => h)

theorem gramCleanPieceSampleClassMap_injective {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (j : Fin ((gramDamagedMarkedPositions p hk).card+1)) :
    Function.Injective (gramCleanPieceSampleClassMap p hk j) := by
  intro S T
  refine Quotient.inductionOn₂ S T ?_
  intro a b h
  change Quotient.mk p.sample (gramCleanPieceOrderEmb p hk j a)=
    Quotient.mk p.sample (gramCleanPieceOrderEmb p hk j b) at h
  apply Quotient.sound
  change p.sample.r (gramCleanPieceOrderEmb p hk j a) (gramCleanPieceOrderEmb p hk j b)
  exact Quotient.exact h

end EllipsoidFitting.Graph.CompressedLiftGram

end
