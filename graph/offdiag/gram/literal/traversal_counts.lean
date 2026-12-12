import graph.offdiag.gram.clean.interval
import Mathlib.Data.List.Nodup

/-!
# Traversal counts

This module collects the following parts, each in its own section:

- `tree_walks`: Literal chronological walks in the retained tree
- `traversal_counts`: Chronological tree edge lists obey the original global port budget
-/

/-! ## `tree_walks` -/

section

/-! # Literal chronological walks in the retained tree

Each original source/target endpoint maps to its actual unique sample/block
incidence. Its full original fiber has cardinal at most two. Clean intervals
produce genuine retained-tree walks whose edge LIST is the original cyclic
chronology, not an arbitrary chosen path. These identities retain the ports
needed to localize cross-piece identifications in a boundary tree hull.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance literalWalkQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramDamagedEndpointIncidence {k : ℕ} (p : GramWickPattern k)
    (a : GramSampleEndpoint k) : GramDamagedIncidence p := by
  refine ⟨gramDamagedBlockOfEdge p a.1,⟨gramSampleEndpointClass p a,?_⟩⟩
  rcases a with ⟨e,u⟩
  have he := gramDamagedBlockOfEdge_mem p e
  fin_cases u
  · exact (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ e he)
  · exact (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_target_pos p _ e he)

noncomputable def gramDamagedEndpointEdge {k : ℕ} (p : GramWickPattern k)
    (a : GramSampleEndpoint k) : Sym2 (GramDamagedVertex p) :=
  s(Sum.inl (gramSampleEndpointClass p a),Sum.inr (gramDamagedBlockOfEdge p a.1))

theorem gramDamagedEndpointIncidence_eq_iff {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (a : GramSampleEndpoint k) (i : GramDamagedIncidence p) :
    gramDamagedEndpointIncidence p a=i ↔
      a.1∈gramDamagedBlockEdges p i.1 ∧ gramSampleEndpointClass p a=i.2.val := by
  constructor
  · intro h
    have hb := congrArg Sigma.fst h
    have hc := congrArg (fun j : GramDamagedIncidence p => j.2.val) h
    exact ⟨hb ▸ gramDamagedBlockOfEdge_mem p a.1,hc⟩
  · rcases i with ⟨b,⟨S,hS⟩⟩
    rintro ⟨he,hc⟩
    have hb := gramDamagedBlock_mem_unique p W a.1 (gramDamagedBlockOfEdge p a.1) b
      (gramDamagedBlockOfEdge_mem p a.1) he
    cases hb
    refine Sigma.ext (show (gramDamagedEndpointIncidence p a).1=gramDamagedBlockOfEdge p a.1 from rfl) ?_
    exact heq_of_eq (Subtype.ext hc)

theorem gramDamagedEndpointEdge_eq_iff {k : ℕ} (p : GramWickPattern k)
    (a : GramSampleEndpoint k) (i : GramDamagedIncidence p) :
    gramDamagedEndpointEdge p a=s(Sum.inl i.2.val,Sum.inr i.1) ↔
      gramDamagedEndpointIncidence p a=i := by
  constructor
  · intro h
    apply (gramDamagedIncidenceEdgeEquiv p).injective
    exact Subtype.ext h
  · intro h
    exact congrArg (fun j : GramDamagedIncidence p => s(Sum.inl j.2.val,Sum.inr j.1)) h

/-- The global traversal fiber refers to EVERY original endpoint exactly
once, before dividing the trace into clean pieces. -/
theorem gramDamagedEndpointEdgeFiber_eq_attachment {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (i : GramDamagedIncidence p) :
    Finset.univ.filter (fun a : GramSampleEndpoint k =>
      gramDamagedEndpointEdge p a=s(Sum.inl i.2.val,Sum.inr i.1))=
        gramDamagedAttachmentPorts p i := by
  apply Finset.ext
  intro a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,
    gramDamagedEndpointEdge_eq_iff,gramDamagedEndpointIncidence_eq_iff p W,gramDamagedAttachmentPorts]

theorem gramDamaged_global_endpoint_traversals_le_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (i : GramDamagedIncidence p) :
    (Finset.univ.filter (fun a : GramSampleEndpoint k =>
      gramDamagedEndpointEdge p a=s(Sum.inl i.2.val,Sum.inr i.1))).card≤2 := by
  rw [gramDamagedEndpointEdgeFiber_eq_attachment p W]
  exact gramDamagedAttachmentPorts_card_le_two p W i

noncomputable def gramCleanOriginalEdgeWalk {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (e : Fin k) (hports : (e,0)∉gramDamagedExceptionalSamplePorts p hk ∧
      (e,1)∉gramDamagedExceptionalSamplePorts p hk) :
    (gramDamagedSpanningTree p hk).Walk (.inl (Quotient.mk p.sample e))
      (.inl (Quotient.mk p.sample (nextIndex e))) := by
  let b := gramDamagedBlockOfEdge p e
  have he := gramDamagedBlockOfEdge_mem p e
  have hs : Quotient.mk p.sample e∈gramDamagedBlockSamples p b :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ e he)
  have ht : Quotient.mk p.sample (nextIndex e)∈gramDamagedBlockSamples p b :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_target_pos p _ e he)
  let isrc : GramDamagedIncidence p := ⟨b,⟨Quotient.mk p.sample e,hs⟩⟩
  let itgt : GramDamagedIncidence p := ⟨b,⟨Quotient.mk p.sample (nextIndex e),ht⟩⟩
  have hTs : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample e)) (.inr b) :=
    gramDamaged_endpoint_incidence_retained p hk isrc e 0 he rfl hports.1
  have hTt : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample (nextIndex e))) (.inr b) :=
    gramDamaged_endpoint_incidence_retained p hk itgt e 1 he
      (by simp [gramSampleEndpointClass,itgt]) hports.2
  exact .cons hTs (.cons hTt.symm .nil)

theorem gramCleanOriginalEdgeWalk_edges {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (e : Fin k) (hports : (e,0)∉gramDamagedExceptionalSamplePorts p hk ∧
      (e,1)∉gramDamagedExceptionalSamplePorts p hk) :
    (gramCleanOriginalEdgeWalk p hk e hports).edges=
      [gramDamagedEndpointEdge p (e,0),gramDamagedEndpointEdge p (e,1)] := by
  simp [gramCleanOriginalEdgeWalk,gramDamagedEndpointEdge,gramSampleEndpointClass,Sym2.eq_swap]

def gramChronologicalEdgeAt {k : ℕ} (hk : 0 < k) (a : Fin k) (n : ℕ) : Fin k :=
  ⟨(a.val+n)%k,Nat.mod_lt _ hk⟩

noncomputable def gramChronologicalEndpointTrace {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (n : ℕ) : List (Sym2 (GramDamagedVertex p)) :=
  (List.range n).flatMap (fun t =>
    [gramDamagedEndpointEdge p (gramChronologicalEdgeAt hk a t,0),
      gramDamagedEndpointEdge p (gramChronologicalEdgeAt hk a t,1)])

theorem gramChronologicalEndpointTrace_succ {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (n : ℕ) :
    gramChronologicalEndpointTrace p hk a (n+1)=gramChronologicalEndpointTrace p hk a n++
      [gramDamagedEndpointEdge p (gramChronologicalEdgeAt hk a n,0),
        gramDamagedEndpointEdge p (gramChronologicalEdgeAt hk a n,1)] := by
  simp [gramChronologicalEndpointTrace,List.range_succ,List.flatMap_append]

/-- Exact original edge-list realization, with no chosen shortest-path
replacement of the chronology. -/
theorem exists_gramLiteralCleanIntervalWalk_nat {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (a : Fin k) (n : ℕ) (hn : a.val+n < k)
    (hclean : GramDamagedCleanInterval p hk a ⟨a.val+n,hn⟩) :
    ∃ w : (gramDamagedSpanningTree p hk).Walk (.inl (Quotient.mk p.sample a))
        (.inl (Quotient.mk p.sample (⟨a.val+n,hn⟩ : Fin k))),
      w.edges=gramChronologicalEndpointTrace p hk a n := by
  classical
  induction n with
  | zero =>
    have heq : (⟨a.val+0,hn⟩ : Fin k)=a := Fin.ext rfl
    let w : (gramDamagedSpanningTree p hk).Walk (.inl (Quotient.mk p.sample a))
        (.inl (Quotient.mk p.sample (⟨a.val+0,hn⟩ : Fin k))) :=
      SimpleGraph.Walk.nil.copy rfl (congrArg (fun i : Fin k => Sum.inl (Quotient.mk p.sample i)) heq.symm)
    exact ⟨w,by simp [w,gramChronologicalEndpointTrace]⟩
  | succ n ih =>
    have hn0 : a.val+n < k := by omega
    let e : Fin k := ⟨a.val+n,hn0⟩
    have hae : a≤ e := by change a.val≤ a.val+n;omega
    have hed : e < (⟨a.val+(n+1),hn⟩ : Fin k) := by change a.val+n < a.val+(n+1);omega
    have hc0 : GramDamagedCleanInterval p hk a e := by
      intro f haf hfe
      exact hclean f haf (hfe.trans hed)
    obtain ⟨w,hw⟩ := ih hn0 hc0
    have hports := hclean e hae hed
    let step := gramCleanOriginalEdgeWalk p hk e hports
    have hnext : nextIndex e=(⟨a.val+(n+1),hn⟩ : Fin k) := by
      apply Fin.ext
      change (a.val+n+1)%k=a.val+(n+1)
      rw [Nat.mod_eq_of_lt (by omega : a.val+n+1 < k)]
      omega
    let step' := step.copy rfl (congrArg (fun i : Fin k => Sum.inl (Quotient.mk p.sample i)) hnext)
    have hchron : gramChronologicalEdgeAt hk a n=e := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt hn0
    refine ⟨w.append step',?_⟩
    rw [SimpleGraph.Walk.edges_append]
    simp only [step',SimpleGraph.Walk.edges_copy,step,gramCleanOriginalEdgeWalk_edges,hw]
    rw [gramChronologicalEndpointTrace_succ,hchron]

theorem exists_gramLiteralCleanIntervalWalk {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (a d : Fin k) (had : a≤ d) (hclean : GramDamagedCleanInterval p hk a d) :
    ∃ w : (gramDamagedSpanningTree p hk).Walk (.inl (Quotient.mk p.sample a))
        (.inl (Quotient.mk p.sample d)),
      w.edges=gramChronologicalEndpointTrace p hk a (d.val-a.val) := by
  have hn : a.val+(d.val-a.val) < k := by omega
  let d' : Fin k := ⟨a.val+(d.val-a.val),hn⟩
  have hd : d'=d := by
    apply Fin.ext
    change a.val+(d.val-a.val)=d.val
    omega
  have hc : GramDamagedCleanInterval p hk a d' := hd.symm ▸ hclean
  obtain ⟨w,hw⟩ := exists_gramLiteralCleanIntervalWalk_nat p hk a (d.val-a.val) hn hc
  exact ⟨w.copy rfl (congrArg (fun i : Fin k => Sum.inl (Quotient.mk p.sample i)) hd),
    by simpa only [SimpleGraph.Walk.edges_copy] using hw⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `traversal_counts` -/

section

/-! # Chronological tree edge lists obey the original global port budget

The original endpoint list has no repetitions before wrapping. Counting
an incidence in one list, or in two disjoint chronological intervals,
therefore injects into its full original endpoint fiber of size at most two.
No independent per-piece traversal budget is introduced.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramChronologicalPorts {k : ℕ} (hk : 0 < k) (a : Fin k) (n : ℕ) :
    List (GramSampleEndpoint k) :=
  ((List.range n)×ˢ([0,1] : List (Fin 2))).map
    (fun x => (gramChronologicalEdgeAt hk a x.1,x.2))

theorem mem_gramChronologicalPorts {k : ℕ} (hk : 0 < k) (a : Fin k) (n : ℕ)
    (x : GramSampleEndpoint k) :
    x∈gramChronologicalPorts hk a n ↔
      ∃ t : ℕ,t < n ∧ ∃ u : Fin 2,x=(gramChronologicalEdgeAt hk a t,u) := by
  constructor
  · intro hx
    obtain ⟨⟨t,u⟩,htu,hx⟩ := List.mem_map.mp hx
    exact ⟨t,List.mem_range.mp (List.mem_product.mp htu).1,u,hx.symm⟩
  · rintro ⟨t,ht,u,hx⟩
    refine List.mem_map.mpr ⟨(t,u),List.mem_product.mpr ⟨List.mem_range.mpr ht,?_⟩,hx.symm⟩
    fin_cases u <;> simp

theorem gramChronologicalPorts_nodup {k : ℕ} (hk : 0 < k) (a : Fin k) (n : ℕ)
    (hn : a.val+n≤ k) : (gramChronologicalPorts hk a n).Nodup := by
  have hb : ((List.range n)×ˢ([0,1] : List (Fin 2))).Nodup :=
    List.nodup_range.product (by decide)
  apply hb.map_on
  intro x hx y hy hxy
  have hxt := List.mem_range.mp (List.mem_product.mp hx).1
  have hyt := List.mem_range.mp (List.mem_product.mp hy).1
  have hxk : a.val+x.1 < k := by omega
  have hyk : a.val+y.1 < k := by omega
  have hv := congrArg (fun z : GramSampleEndpoint k => z.1.val) hxy
  change (a.val+x.1)%k=(a.val+y.1)%k at hv
  rw [Nat.mod_eq_of_lt hxk,Nat.mod_eq_of_lt hyk] at hv
  have hs : x.2=y.2 := congrArg (fun z : GramSampleEndpoint k => z.2) hxy
  exact Prod.ext (by omega) hs

theorem gramChronologicalEndpointTrace_eq_map_ports {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (n : ℕ) :
    gramChronologicalEndpointTrace p hk a n=
      (gramChronologicalPorts hk a n).map (gramDamagedEndpointEdge p) := by
  simp [gramChronologicalEndpointTrace,gramChronologicalPorts,SProd.sprod,List.product,
    List.map_flatMap]

private theorem count_map_eq_filter_card {A B : Type*} [DecidableEq A] [DecidableEq B]
    (l : List A) (hl : l.Nodup) (f : A→ B) (y : B) :
    (l.map f).count y=(l.toFinset.filter (fun x => f x=y)).card := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hl
    by_cases hy : f a=y <;> simp [hy,ha,ih hn,Finset.filter_insert]

theorem gramChronologicalEndpointTrace_count_le_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (a : Fin k) (n : ℕ) (hn : a.val+n≤ k)
    (i : GramDamagedIncidence p) :
    (gramChronologicalEndpointTrace p hk a n).count s(Sum.inl i.2.val,Sum.inr i.1)≤2 := by
  classical
  rw [gramChronologicalEndpointTrace_eq_map_ports,
    count_map_eq_filter_card _ (gramChronologicalPorts_nodup hk a n hn)]
  have hsub : (gramChronologicalPorts hk a n).toFinset.filter
      (fun x => gramDamagedEndpointEdge p x=s(Sum.inl i.2.val,Sum.inr i.1))⊆
    Finset.univ.filter (fun x : GramSampleEndpoint k =>
      gramDamagedEndpointEdge p x=s(Sum.inl i.2.val,Sum.inr i.1)) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
  exact (Finset.card_le_card hsub).trans (gramDamaged_global_endpoint_traversals_le_two p W i)

theorem gramChronologicalPorts_append_nodup {k : ℕ} (hk : 0 < k)
    (a b : Fin k) (n m : ℕ) (hab : a.val+n≤ b.val) (hb : b.val+m≤ k) :
    (gramChronologicalPorts hk a n++gramChronologicalPorts hk b m).Nodup := by
  refine List.nodup_append.mpr ⟨gramChronologicalPorts_nodup hk a n (by omega),
    gramChronologicalPorts_nodup hk b m hb,?_⟩
  intro x hx y hy hxy
  obtain ⟨t,ht,u,hx⟩ := (mem_gramChronologicalPorts hk a n x).mp hx
  obtain ⟨s,hs,v,hy⟩ := (mem_gramChronologicalPorts hk b m y).mp hy
  have he := congrArg (fun z : GramSampleEndpoint k => z.1.val) (hx.symm.trans (hxy.trans hy))
  change (a.val+t)%k=(b.val+s)%k at he
  rw [Nat.mod_eq_of_lt (by omega : a.val+t < k),
    Nat.mod_eq_of_lt (by omega : b.val+s < k)] at he
  omega

/-- Two different chronological pieces share ONE global count of the
original ports, rather than two independent budgets of size two. -/
theorem gramChronologicalEndpointTrace_count_add_le_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (a b : Fin k) (n m : ℕ)
    (hab : a.val+n≤ b.val) (hb : b.val+m≤ k) (i : GramDamagedIncidence p) :
    (gramChronologicalEndpointTrace p hk a n).count s(Sum.inl i.2.val,Sum.inr i.1)+
      (gramChronologicalEndpointTrace p hk b m).count s(Sum.inl i.2.val,Sum.inr i.1)≤2 := by
  classical
  let l := gramChronologicalPorts hk a n++gramChronologicalPorts hk b m
  have hl : l.Nodup := gramChronologicalPorts_append_nodup hk a b n m hab hb
  have hc := count_map_eq_filter_card l hl (gramDamagedEndpointEdge p) s(Sum.inl i.2.val,Sum.inr i.1)
  have hsub : l.toFinset.filter (fun x => gramDamagedEndpointEdge p x=s(Sum.inl i.2.val,Sum.inr i.1))⊆
      Finset.univ.filter (fun x : GramSampleEndpoint k =>
        gramDamagedEndpointEdge p x=s(Sum.inl i.2.val,Sum.inr i.1)) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
  have hle := (Finset.card_le_card hsub).trans (gramDamaged_global_endpoint_traversals_le_two p W i)
  rw [←hc] at hle
  simpa only [l,List.map_append,←gramChronologicalEndpointTrace_eq_map_ports,List.count_append] using hle

end EllipsoidFitting.Graph.CompressedLiftGram

end
