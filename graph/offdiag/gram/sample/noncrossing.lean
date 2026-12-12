import graph.offdiag.gram.incidence_tree
import graph.cyclic_bool_cut_count
import graph.finite.noncrossing.partition

/-! # Actual zero-deficit Gram sample classes are noncrossing

Deleting a sample/block incidence colors the two components of the actual
incidence tree. Along the original cyclic sample word every color change
uses one of the two literal incidences of that block at that sample class.
Thus a cut has at most two transitions. An alternating crossing forces
four transitions and is impossible.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof OriginalEstimatesProof.CyclicCutCount

noncomputable local instance noncrossingQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramIncidenceCutColor {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (b : GramBlockIndex p) (root v : GramBlockVertex p) : Bool :=
  decide (((gramIncidenceGraph p).deleteEdges {s(.inl S,.inr b)}).Reachable root v)

/-- Every incidence except the deleted one has equal endpoint colors. -/
theorem gramIncidenceCutColor_eq_of_other {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (b : GramBlockIndex p) (root : GramBlockVertex p)
    (T : Quotient p.sample) (c : GramBlockIndex p) (hT : T∈gramBlockSamples p c)
    (hne : ¬(T=S ∧ c=b)) :
    gramIncidenceCutColor p S b root (.inl T)=
      gramIncidenceCutColor p S b root (.inr c) := by
  classical
  have he : s(Sum.inl T,Sum.inr c)≠s(Sum.inl S,Sum.inr b) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨hTS,hcb⟩|⟨hbad,_⟩
    · exact hne ⟨Sum.inl.inj hTS,Sum.inr.inj hcb⟩
    · cases hbad
  have ha : ((gramIncidenceGraph p).deleteEdges {s(.inl S,.inr b)}).Adj
      (.inl T) (.inr c) :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hT,by simpa only [Set.mem_singleton_iff] using he⟩
  unfold gramIncidenceCutColor
  exact decide_eq_decide.mpr ⟨fun h => h.trans ha.reachable,fun h => h.trans ha.reachable.symm⟩

/-- A path edge in a tree separates the path's two endpoints. -/
theorem gramTree_path_edge_separates {A : Type*} (G : SimpleGraph A)
    (hG : G.IsTree) {u v x y : A} (w : G.Walk u v) (hw : w.IsPath)
    (he : s(x,y)∈w.edges) : ¬(G.deleteEdges {s(x,y)}).Reachable u v := by
  classical
  intro hr
  obtain ⟨q,hq⟩ := SimpleGraph.reachable_deleteEdges_iff_exists_walk.mp hr
  have heq : (⟨w,hw⟩ : G.Path u v)=q.toPath :=
    (hG.isAcyclic.subsingleton_path u v).elim _ _
  have heq' := congrArg Subtype.val heq
  change w=(q.toPath : G.Walk u v) at heq'
  rw [heq'] at he
  exact hq (SimpleGraph.Walk.edges_toPath_subset_edges q he)

/-- Any two distinct actual vertices are separated by deleting one literal
sample/block incidence, with the color defined by actual reachability. -/
theorem gramIncidence_exists_separating_cut {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (hz : gramDimensionDeficit p=0)
    (u v : GramBlockVertex p) (hne : u≠v) :
    ∃ (S : Quotient p.sample) (b : GramBlockIndex p),
      gramIncidenceCutColor p S b u u≠gramIncidenceCutColor p S b u v := by
  classical
  have htree := gramIncidenceGraph_isTree p W hk hz
  obtain ⟨w,hw,_⟩ := htree.existsUnique_path u v
  have hnil : w.edges≠[] := SimpleGraph.Walk.edges_eq_nil.not.mpr
    (SimpleGraph.Walk.not_nil_of_ne hne)
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil w.edges hnil
  let a := (gramIncidenceEdgeEquiv p).symm ⟨e,w.edges_subset_edgeSet he⟩
  have ha := congrArg Subtype.val
    ((gramIncidenceEdgeEquiv p).apply_symm_apply ⟨e,w.edges_subset_edgeSet he⟩)
  change s(Sum.inl a.2.val,Sum.inr a.1)=e at ha
  have he' : s(Sum.inl a.2.val,Sum.inr a.1)∈w.edges := ha.symm ▸ he
  have hnot := gramTree_path_edge_separates _ htree w hw he'
  refine ⟨a.2.val,a.1,?_⟩
  have htrue : gramIncidenceCutColor p a.2.val a.1 u u=true := by
    unfold gramIncidenceCutColor
    simp only [decide_eq_true_eq]
    exact SimpleGraph.Reachable.refl u
  have hfalse : gramIncidenceCutColor p a.2.val a.1 u v=false := by
    unfold gramIncidenceCutColor
    exact decide_eq_false_iff_not.mpr hnot
  rw [htrue,hfalse]
  decide

/-- The sample-word cut charges only the literal degree of the single
removed incidence. This keeps loops and repeated sample classes exact. -/
theorem gramSample_cut_count_le_degree {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (hz : gramDimensionDeficit p=0)
    (S : Quotient p.sample) (b : GramBlockIndex p) (f : GramBlockVertex p→ Bool)
    (hconst : ∀ (T : Quotient p.sample) (c : GramBlockIndex p),
      T∈gramBlockSamples p c → ¬(T=S ∧ c=b) → f (.inl T)=f (.inr c)) :
    (cyclicBoolCutEdges (fun i => f (.inl (Quotient.mk p.sample i)))).card≤
      gramSampleDegree p (gramBlockEdges p b) S := by
  classical
  rw [cyclicBoolCutEdges,Finset.card_filter]
  unfold gramSampleDegree
  apply Finset.sum_le_sum
  intro e _
  let c := gramZeroBlockOfEdge p W hk hz e
  have he : e∈gramBlockEdges p c := gramZeroBlockOfEdge_mem p W hk hz e
  have hs : Quotient.mk p.sample e∈gramBlockSamples p c :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ e he)
  have ht : Quotient.mk p.sample (nextIndex e)∈gramBlockSamples p c :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_target_pos p _ e he)
  by_cases hc : c=b
  · have heb : e∈gramBlockEdges p b := hc ▸ he
    simp only [heb,ite_true]
    by_cases hsource : Quotient.mk p.sample e=S
    · split_ifs <;> omega
    · by_cases htarget : Quotient.mk p.sample (nextIndex e)=S
      · split_ifs <;> omega
      · have hs' := hconst _ c hs (fun h => hsource h.1)
        have ht' := hconst _ c ht (fun h => htarget h.1)
        have heq := hs'.trans ht'.symm
        simp only [heq,ne_eq,not_true_eq_false,ite_false,hsource,htarget,zero_add]
        exact le_rfl
  · have hs' := hconst _ c hs (fun h => hc h.2)
    have ht' := hconst _ c ht (fun h => hc h.2)
    have heq := hs'.trans ht'.symm
    simp only [heq,ne_eq,not_true_eq_false,ite_false]
    exact Nat.zero_le _

theorem gramSample_cut_count_le_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (hz : gramDimensionDeficit p=0)
    (S : Quotient p.sample) (b : GramBlockIndex p) (root : GramBlockVertex p) :
    (cyclicBoolCutEdges (fun i => gramIncidenceCutColor p S b root
      (.inl (Quotient.mk p.sample i)))).card≤2 := by
  have hh := gramSample_cut_count_le_degree p W hk hz S b
    (gramIncidenceCutColor p S b root)
    (gramIncidenceCutColor_eq_of_other p S b root)
  rcases gramSampleDegree_eq_zero_or_two_of_zero_deficit p W hk hz S
    (Quotient.mk p.coordinate (b.val,0)) with h|h
  · change gramSampleDegree p (gramBlockEdges p b) S=0 at h
    omega
  · change gramSampleDegree p (gramBlockEdges p b) S=2 at h
    omega

/-- The actual sample equivalence has no alternating crossing at genuine
zero deficit. This is the sample noncrossing condition itself. -/
theorem gram_sample_noncrossing_of_zero_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (hz : gramDimensionDeficit p=0)
    (a b c d : Fin k) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hac : p.sample.r a c) (hbd : p.sample.r b d) : p.sample.r a b := by
  classical
  by_contra hne
  have hab' : (Sum.inl (Quotient.mk p.sample a) : GramBlockVertex p)≠
      Sum.inl (Quotient.mk p.sample b) := by
    intro h
    exact hne (Quotient.exact (Sum.inl.inj h))
  obtain ⟨S,B,hsep⟩ := gramIncidence_exists_separating_cut p W hk hz _ _ hab'
  let f : Fin k→ Bool := fun i => gramIncidenceCutColor p S B
    (.inl (Quotient.mk p.sample a)) (.inl (Quotient.mk p.sample i))
  have hfac : f a=f c := congrArg (fun T => gramIncidenceCutColor p S B
    (.inl (Quotient.mk p.sample a)) (.inl T)) (Quotient.sound hac)
  have hfbd : f b=f d := congrArg (fun T => gramIncidenceCutColor p S B
    (.inl (Quotient.mk p.sample a)) (.inl T)) (Quotient.sound hbd)
  have hge := cyclicBoolCut_card_ge_four_of_crossing f a b c d hab hbc hcd hfac hfbd hsep
  have hle := gramSample_cut_count_le_two p W hk hz S B
    (.inl (Quotient.mk p.sample a))
  change (cyclicBoolCutEdges f).card≤2 at hle
  omega

/-- Direct interface for the checked generic finite noncrossing encoder. -/
theorem gramSample_noncrossing_of_zero_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (hz : gramDimensionDeficit p=0) :
    FiniteNoncrossing.Noncrossing p.sample :=
  gram_sample_noncrossing_of_zero_deficit p W hk hz

end EllipsoidFitting.Graph.CompressedLiftGram
