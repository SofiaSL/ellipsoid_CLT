import graph.offdiag.gram.literal.traversal_counts
import Mathlib.Data.Nat.ModEq
import graph.offdiag.gram.exact_finite_trace_split

/-!
# Degree budget

This module collects the following parts, each in its own section:

- `interval_walk`: The full original cyclic trace as a literal damaged-graph walk
- `degree_budget`: Exact degree budget at actual core attachments
-/

/-! ## `interval_walk` -/

section

/-! # The full original cyclic trace as a literal damaged-graph walk

Every Gram edge produces its actual sample/block/sample two-step walk,
including removed incidences. Rotation retains the original four factor
colors. The full endpoint fiber, not independent interval budgets, bounds
every incidence traversal by two.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramOriginalEdgeWalk {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    (gramDamagedGraph p).Walk (.inl (Quotient.mk p.sample e))
      (.inl (Quotient.mk p.sample (nextIndex e))) := by
  have he := gramDamagedBlockOfEdge_mem p e
  have hs : (gramDamagedGraph p).Adj (.inl (Quotient.mk p.sample e))
      (.inr (gramDamagedBlockOfEdge p e)) :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ e he)
  have ht : (gramDamagedGraph p).Adj (.inl (Quotient.mk p.sample (nextIndex e)))
      (.inr (gramDamagedBlockOfEdge p e)) :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_target_pos p _ e he)
  exact .cons hs (.cons ht.symm .nil)

@[simp] theorem gramOriginalEdgeWalk_edges {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    (gramOriginalEdgeWalk p e).edges=
      [gramDamagedEndpointEdge p (e,0),gramDamagedEndpointEdge p (e,1)] := by
  change [s(Sum.inl (Quotient.mk p.sample e),Sum.inr (gramDamagedBlockOfEdge p e)),
      s(Sum.inr (gramDamagedBlockOfEdge p e),Sum.inl (Quotient.mk p.sample (nextIndex e)))]=
    [s(Sum.inl (Quotient.mk p.sample e),Sum.inr (gramDamagedBlockOfEdge p e)),
      s(Sum.inl (Quotient.mk p.sample (nextIndex e)),Sum.inr (gramDamagedBlockOfEdge p e))]
  exact congrArg (fun z =>
    [s(Sum.inl (Quotient.mk p.sample e),Sum.inr (gramDamagedBlockOfEdge p e)),z]) Sym2.eq_swap

@[simp] theorem gramChronologicalEdgeAt_zero {k : ℕ} (hk : 0 < k) (a : Fin k) :
    gramChronologicalEdgeAt hk a 0=a := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

@[simp] theorem gramChronologicalEdgeAt_next {k : ℕ} (hk : 0 < k) (a : Fin k) (n : ℕ) :
    nextIndex (gramChronologicalEdgeAt hk a n)=gramChronologicalEdgeAt hk a (n+1) := by
  apply Fin.ext
  change (((a.val+n)%k)+1)%k=(a.val+(n+1))%k
  rw [Nat.mod_add_mod]
  congr 1

@[simp] theorem gramChronologicalEdgeAt_period {k : ℕ} (hk : 0 < k) (a : Fin k) :
    gramChronologicalEdgeAt hk a k=a := by
  apply Fin.ext
  simp only [gramChronologicalEdgeAt,Fin.val_mk,Nat.add_mod,Nat.mod_self,Nat.add_zero,
    Nat.mod_eq_of_lt a.isLt]

theorem gramChronologicalEdgeAt_injective {k : ℕ} (hk : 0 < k) (a : Fin k) :
    Function.Injective (fun t : Fin k => gramChronologicalEdgeAt hk a t.val) := by
  intro s t h
  have hm := congrArg Fin.val h
  change Nat.ModEq k (a.val+s.val) (a.val+t.val) at hm
  have ht := Nat.ModEq.add_left_cancel' a.val hm
  change s.val%k=t.val%k at ht
  rw [Nat.mod_eq_of_lt s.isLt,Nat.mod_eq_of_lt t.isLt] at ht
  exact Fin.ext ht

noncomputable def gramChronologicalIndexEquiv {k : ℕ} (hk : 0 < k) (a : Fin k) :
    Fin k ≃ Fin k :=
  Equiv.ofBijective (fun t : Fin k => gramChronologicalEdgeAt hk a t.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨gramChronologicalEdgeAt_injective hk a,rfl⟩)

/-- Actual original chronology, now in the FULL graph, with literal
sample/block vertex parity and no interval-cleanliness premise. -/
theorem exists_gramOriginalTraceWalk {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (n : ℕ) :
    ∃ w : (gramDamagedGraph p).Walk (.inl (Quotient.mk p.sample a))
        (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a n))),
      w.edges=gramChronologicalEndpointTrace p hk a n ∧ w.length=2*n ∧
      (∀ t : ℕ,t ≤ n → w.getVert (2*t)=
        .inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t))) ∧
      (∀ t : ℕ,t < n → w.getVert (2*t+1)=
        .inr (gramDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t))) := by
  induction n with
  | zero =>
    let w : (gramDamagedGraph p).Walk (.inl (Quotient.mk p.sample a))
        (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a 0))) :=
      SimpleGraph.Walk.nil.copy rfl
        (congrArg (fun i : Fin k => Sum.inl (Quotient.mk p.sample i))
          (gramChronologicalEdgeAt_zero hk a).symm)
    refine ⟨w,by simp [w,gramChronologicalEndpointTrace],by simp [w],?_,?_⟩
    · intro t ht
      have ht0 : t=0 := by omega
      subst t
      simp [w]
    · intro t ht
      omega
  | succ n ih =>
    obtain ⟨w,hw,hlen,heven,hodd⟩ := ih
    let e := gramChronologicalEdgeAt hk a n
    let step := gramOriginalEdgeWalk p e
    let step' := step.copy rfl
      (congrArg (fun i : Fin k => Sum.inl (Quotient.mk p.sample i))
        (gramChronologicalEdgeAt_next hk a n))
    have hstep : step'.length=2 := by
      simpa only [step',SimpleGraph.Walk.length_copy] using (show step.length=2 from rfl)
    refine ⟨w.append step',?_,?_,?_,?_⟩
    · rw [SimpleGraph.Walk.edges_append]
      simp only [step',SimpleGraph.Walk.edges_copy,step,gramOriginalEdgeWalk_edges,hw]
      exact (gramChronologicalEndpointTrace_succ p hk a n).symm
    · rw [SimpleGraph.Walk.length_append,hlen,hstep]
      omega
    · intro t ht
      by_cases ht0 : t ≤ n
      · rw [SimpleGraph.Walk.getVert_append',hlen,ite_eq_left (by omega : 2*t ≤ 2*n)]
        exact heven t ht0
      · have htlast : t=n+1 := by omega
        subst t
        exact SimpleGraph.Walk.getVert_of_length_le _ (by
          rw [SimpleGraph.Walk.length_append,hlen,hstep]
          omega)
    · intro t ht
      by_cases ht0 : t < n
      · rw [SimpleGraph.Walk.getVert_append,hlen,
          ite_eq_left (by omega : 2*t+1 < 2*n)]
        exact hodd t ht0
      · have htlast : t=n := by omega
        subst t
        rw [SimpleGraph.Walk.getVert_append,hlen,
          ite_eq_right (by omega : ¬2*n+1 < 2*n)]
        have hs : 2*n+1-2*n=1 := by omega
        rw [hs]
        simp [step',step,e,gramOriginalEdgeWalk,SimpleGraph.Walk.getVert]

/-- Rotation does not repeat any original port before a full revolution. -/
theorem gramChronologicalPorts_nodup_rotated {k : ℕ} (hk : 0 < k)
    (a : Fin k) (n : ℕ) (hn : n ≤ k) :
    (gramChronologicalPorts hk a n).Nodup := by
  have hb : ((List.range n)×ˢ([0,1] : List (Fin 2))).Nodup :=
    List.nodup_range.product (by decide)
  apply hb.map_on
  intro x hx y hy hxy
  have hxt := List.mem_range.mp (List.mem_product.mp hx).1
  have hyt := List.mem_range.mp (List.mem_product.mp hy).1
  have hv := congrArg (fun z : GramSampleEndpoint k => z.1.val) hxy
  change Nat.ModEq k (a.val+x.1) (a.val+y.1) at hv
  have hc := Nat.ModEq.add_left_cancel' a.val hv
  change x.1%k=y.1%k at hc
  rw [Nat.mod_eq_of_lt (by omega : x.1 < k),
    Nat.mod_eq_of_lt (by omega : y.1 < k)] at hc
  have hs : x.2=y.2 := congrArg (fun z : GramSampleEndpoint k => z.2) hxy
  exact Prod.ext hc hs

theorem rotated_count_map_eq_filter_card {A B : Type*}
    [DecidableEq A] [DecidableEq B] (l : List A) (hl : l.Nodup) (f : A → B) (y : B) :
    (l.map f).count y=(l.toFinset.filter (fun x => f x=y)).card := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hl
    by_cases hy : f a=y <;> simp [hy,ha,ih hn,Finset.filter_insert]

theorem gramChronologicalEndpointTrace_count_le_two_rotated {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (n : ℕ) (hn : n ≤ k) (i : GramDamagedIncidence p) :
    (gramChronologicalEndpointTrace p hk a n).count
      s(Sum.inl i.2.val,Sum.inr i.1) ≤ 2 := by
  classical
  rw [gramChronologicalEndpointTrace_eq_map_ports,
    rotated_count_map_eq_filter_card _ (gramChronologicalPorts_nodup_rotated hk a n hn)]
  have hsub : (gramChronologicalPorts hk a n).toFinset.filter
      (fun x => gramDamagedEndpointEdge p x=s(Sum.inl i.2.val,Sum.inr i.1)) ⊆
    Finset.univ.filter (fun x : GramSampleEndpoint k =>
      gramDamagedEndpointEdge p x=s(Sum.inl i.2.val,Sum.inr i.1)) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
  exact (Finset.card_le_card hsub).trans
    (gramDamaged_global_endpoint_traversals_le_two p W i)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `degree_budget` -/

section

/-! # Exact degree budget at actual core attachments

The degree here is in the retained induced CORE. Full-graph hanging corner
excursions are not charged as separate core metadata or discarded.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.TreeAttachments

/-- Suppressing degree-two interiors leaves this exact finite-tree budget.
It also handles a one-vertex tree without a nontriviality assumption. -/
theorem attachment_degree_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsTree) (A : Finset V) (hdegree : ∀ u : V,u∉A → G.degree u=2) :
    (∑ u∈A,G.degree u)+2=2*A.card := by
  classical
  have hs := Finset.sum_add_sum_compl A (fun u : V => G.degree u)
  have hc := Finset.sum_add_sum_compl A (fun _u : V => (1 : ℕ))
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at hc
  have hco : (∑ u∈Aᶜ,G.degree u)=2*Aᶜ.card := by
    calc
      _=∑ _u∈Aᶜ,2 := Finset.sum_congr rfl (fun u hu => hdegree u (Finset.mem_compl.mp hu))
      _=_ := by simp [Nat.mul_comm]
  rw [hco] at hs
  have he := hG.card_edgeFinset
  have hd := G.sum_degrees_eq_twice_card_edges
  omega

end EllipsoidFitting.Graph.TreeAttachments
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance attachmentDegreeQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance attachmentDegreeCoreFintype {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) : Fintype (GramBoundaryCoreVertex p hk (gramEnrichedBoundaryClasses p hk)) :=
  Fintype.ofFinite _

theorem gramEnrichedCore_attachment_degree_sum {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    (∑ u∈gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk),
      (gramBoundaryCoreGraph p hk (gramEnrichedBoundaryClasses p hk)).degree u)+2=
      2*(gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk)).card := by
  apply TreeAttachments.attachment_degree_sum _
    (gramBoundaryCoreGraph_isTree p hk _ (gramEnrichedBoundaryClasses_nonempty p hk))
  exact fun u hu => gramBoundaryCore_degree_two_of_not_attachment p hk _
    (gramEnrichedBoundaryClasses_nonempty p hk) u hu

/-- Only O(delta) retained core incidences meet actual attachments. Hanging
excursion returns in the full graph remain in their original corner data. -/
theorem gramEnrichedCore_attachment_degree_sum_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (∑ u∈gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk),
      (gramBoundaryCoreGraph p hk (gramEnrichedBoundaryClasses p hk)).degree u)≤
      96*(gramDimensionDeficit p).toNat+6 := by
  have h := gramEnrichedCore_attachment_degree_sum p hk
  have hc := gramEnrichedBoundaryCore_attachment_card_le p W hk
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end
