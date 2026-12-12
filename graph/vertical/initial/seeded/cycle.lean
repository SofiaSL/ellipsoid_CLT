import graph.vertical.initial.seeded.cycle_writer
import graph.vertical.initial.cycle.walk

/-!
# Cycle

This module collects the following parts, each in its own section:

- `cycle_coverage`: A seeded cycle record recovers both ports of its entire component
- `cycle_code_faithful`: Actual seeded cycle codes are locally faithful
- `cycle_query_disjoint`: Distinct actual mate cycles cannot repeat a physical query
- `cycle_component_sync`: Common seeded edge output synchronizes the entire physical component
-/

/-! ## `cycle_coverage` -/

section

/-! # A seeded cycle record recovers both ports of its entire component

The already known seed edge plus the edges produced by the actual writer
cover every port in the actual mate component. Equality of these records
therefore determines the matching on the whole component, including the
opposite ports, without assuming a component reconstruction oracle.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle
open CycleWalk

section
variable {C : Type} [Fintype C] [DecidableEq C]

def seededEdges (P : PlainMatching (C×Bool)) (x : C×Bool)
    (r : Record (C×Bool)) : List ((C×Bool)×(C×Bool)) := (x,P.val x)::r.edges

theorem writeSeededCycle_edge_length (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hw : writeSeededCycle P known x=some r) : r.edges.length=cycleLength P x-1 := by
  obtain ⟨s,hs,hlen,_⟩ := writeSeededCycle_exists P known x
  have he : r=s := Option.some.inj (hw.symm.trans hs)
  simpa only [he] using hlen

/-- The known seed and the writer enumerate every oriented cycle edge. -/
theorem seededEdges_contains_cyclePort (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hw : writeSeededCycle P known x=some r) (i : Fin (cycleLength P x)) :
    (cyclePort P x i,P.val (cyclePort P x i))∈seededEdges P x r := by
  by_cases hi : i.val=0
  · have he : i=⟨0,cycleLength_pos P x⟩ := Fin.ext hi
    simp only [he,cyclePort_zero,seededEdges,List.mem_cons_self]
  · have hlen := writeSeededCycle_edge_length P known x r hw
    have hj : i.val-1< r.edges.length := by omega
    have he := writeWalk_flat_edge_at P known x (Fintype.card C) (step P x) r hw
      (i.val-1) hj
    have hiter : (step P)^[i.val-1] (step P x)=cyclePort P x i := by
      rw [←Function.iterate_succ_apply]
      have hn : (i.val-1).succ=i.val := by omega
      rw [hn]
      rfl
    rw [hiter] at he
    apply List.mem_cons_of_mem
    rw [←he]
    exact List.getElem_mem _

/-- The seed plus recorded edges never assert a false mate. -/
theorem seededEdges_actual (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hw : writeSeededCycle P known x=some r) :
    ∀ e∈seededEdges P x r,e.2=P.val e.1 := by
  intro e he
  rcases List.mem_cons.mp he with he|he
  · subst e
    rfl
  · exact writeSeededCycle_edges_actual P known x r hw e he

/-- Source and target endpoints cover BOTH ports at every actual component
node. The opposite orientation is supplied by the matching involution. -/
theorem seededEdges_cover_component (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hw : writeSeededCycle P known x=some r) (y : C×Bool)
    (hy : (mateNodeSetoid P).r x.1 y.1) :
    ∃ e∈seededEdges P x r,e.1=y ∨ e.2=y := by
  obtain ⟨i,hi|hi⟩ := cyclePort_covers_both_ports P x y hy
  · exact ⟨_,seededEdges_contains_cyclePort P known x r hw i,Or.inl hi.symm⟩
  · obtain ⟨j,hj⟩ := cycleNext_surjective P x i
    refine ⟨_,seededEdges_contains_cyclePort P known x r hw j,Or.inr ?_⟩
    rw [cyclePort_mate,hj,←hi]

/-- Any matching agreeing with the actual recorded edges agrees on every
port of this entire physical component, including ports never queried. -/
theorem seededEdges_determine_component (P V : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hw : writeSeededCycle P known x=some r)
    (hagrees : ∀ e∈seededEdges P x r,V.val e.1=e.2)
    (y : C×Bool) (hy : (mateNodeSetoid P).r x.1 y.1) : V.val y=P.val y := by
  obtain ⟨e,he,hsource|htarget⟩ := seededEdges_cover_component P known x r hw y hy
  · rw [←hsource,hagrees e he,seededEdges_actual P known x r hw e he]
  · have hP : P.val e.1=e.2 := (seededEdges_actual P known x r hw e he).symm
    have hV := hagrees e he
    calc
      V.val y=V.val e.2 := congrArg V.val htarget.symm
      _=V.val (V.val e.1) := congrArg V.val hV.symm
      _=e.1 := V.property.1 e.1
      _=P.val (P.val e.1) := (P.property.1 e.1).symm
      _=P.val e.2 := congrArg P.val hP
      _=P.val y := congrArg P.val htarget

/-- A common reconstructed seed edge and common reader edge output suffice
for local faithfulness. No known cycle length is part of this premise. -/
theorem writeSeededCycle_same_edges_determine_component (P V : PlainMatching (C×Bool))
    (knownP knownV : (C×Bool)→ Option (C×Bool)) (x : C×Bool)
    (r s : Record (C×Bool)) (hP : writeSeededCycle P knownP x=some r)
    (hV : writeSeededCycle V knownV x=some s)
    (hseed : P.val x=V.val x) (hedges : r.edges=s.edges)
    (y : C×Bool) (hy : (mateNodeSetoid P).r x.1 y.1) : V.val y=P.val y := by
  apply seededEdges_determine_component P V knownP x r hP
  intro e he
  have heV : e∈seededEdges V x s := by
    simpa only [seededEdges,hseed,hedges] using he
  exact (seededEdges_actual V knownV x s hV e heV).symm
  exact hy

end
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle

end

/-! ## `cycle_code_faithful` -/

section

/-! # Actual seeded cycle codes are locally faithful

A common dictionary, common per-port closing flags, one already known seed
mate and the actual compressed target stream determine all mates on the
seed component. The closing flags need be correct only where the writer
queries an unknown mate; unvisited ports supply no oracle information.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle
open CycleWalk

section
variable {C : Type} [Fintype C] [DecidableEq C]

/-- Replay through a genuinely common reader recovers the edge output.
The input code consists of targets and local flags, not the edge list. -/
theorem writeSeededCycle_same_code_same_edges
    (P V : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (close : (C×Bool)→ Bool)
    (hknownP : ∀ u v,known u=some v → P.val u=v)
    (hknownV : ∀ u v,known u=some v → V.val u=v)
    (x : C×Bool) (r s : Record (C×Bool))
    (hwP : writeSeededCycle P known x=some r)
    (hwV : writeSeededCycle V known x=some s)
    (hflagsP : ∀ e∈r.edges,known e.1=none →
      close e.1=closeFlags P.val (flipPort x) e.1)
    (hflagsV : ∀ e∈s.edges,known e.1=none →
      close e.1=closeFlags V.val (flipPort x) e.1)
    (hseed : P.val x=V.val x) (htargets : r.targets=s.targets) :
    r.edges=s.edges := by
  have hP := writeSeededCycle_replay_of_local_flags P known close hknownP
    x r hwP hflagsP ([] : List (C×Bool))
  have hV := writeSeededCycle_replay_of_local_flags V known close hknownV
    x s hwV hflagsV ([] : List (C×Bool))
  rw [hseed,htargets] at hP
  have he : (r.edges,([] : List (C×Bool)))=(s.edges,[]) :=
    Option.some.inj (hP.symm.trans hV)
  exact congrArg Prod.fst he

/-- The compressed code determines the ENTIRE actual component. Opposite
ports follow from the recorded edges and the matching involution. -/
theorem writeSeededCycle_same_code_determine_component
    (P V : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (close : (C×Bool)→ Bool)
    (hknownP : ∀ u v,known u=some v → P.val u=v)
    (hknownV : ∀ u v,known u=some v → V.val u=v)
    (x : C×Bool) (r s : Record (C×Bool))
    (hwP : writeSeededCycle P known x=some r)
    (hwV : writeSeededCycle V known x=some s)
    (hflagsP : ∀ e∈r.edges,known e.1=none →
      close e.1=closeFlags P.val (flipPort x) e.1)
    (hflagsV : ∀ e∈s.edges,known e.1=none →
      close e.1=closeFlags V.val (flipPort x) e.1)
    (hseed : P.val x=V.val x) (htargets : r.targets=s.targets)
    (y : C×Bool) (hy : (mateNodeSetoid P).r x.1 y.1) : V.val y=P.val y := by
  exact writeSeededCycle_same_edges_determine_component P V known known x r s hwP hwV
    hseed (writeSeededCycle_same_code_same_edges P V known close hknownP hknownV
      x r s hwP hwV hflagsP hflagsV hseed htargets) y hy

end
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle

end

/-! ## `cycle_query_disjoint` -/

section

/-! # Distinct actual mate cycles cannot repeat a physical query

Within-cycle distinctness comes from the genuine first return. Across
cycles it comes from actual mate-component separation. These local facts
justify writing one flag per queried literal port when the future global
scheduler marks whole actual components as processed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle
open CycleWalk

section
variable {C : Type} [Fintype C] [DecidableEq C]

/-- Every actual query lies in the seed's physical mate component. -/
theorem writeSeededCycle_query_component (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hw : writeSeededCycle P known x=some r) (i : Fin r.edges.length) :
    (mateNodeSetoid P).r x.1 (r.edges[i.val]'i.isLt).1.1 := by
  have hlen := writeSeededCycle_edge_length P known x r hw
  have hi : i.val+1< cycleLength P x := by omega
  let j : Fin (cycleLength P x) := ⟨i.val+1,hi⟩
  have he := writeWalk_flat_edge_at P known x (Fintype.card C) (step P x) r hw
    i.val i.isLt
  have hiter : (step P)^[i.val] (step P x)=cyclePort P x j := by
    rw [←Function.iterate_succ_apply]
    rfl
  rw [hiter] at he
  rw [he]
  exact (mateNodeSetoid_iff_sameCycle_or_flip P x (cyclePort P x j)).mpr
    (Or.inl (cyclePort_sameCycle P x j))

/-- Two records rooted in different ACTUAL components have disjoint
physical query nodes, hence disjoint literal input ports. -/
theorem writeSeededCycle_distinct_components_disjoint_queries
    (P : PlainMatching (C×Bool))
    (knownX knownY : (C×Bool)→ Option (C×Bool)) (x y : C×Bool)
    (r s : Record (C×Bool))
    (hx : writeSeededCycle P knownX x=some r)
    (hy : writeSeededCycle P knownY y=some s)
    (hxy : ¬(mateNodeSetoid P).r x.1 y.1)
    (i : Fin r.edges.length) (j : Fin s.edges.length) :
    (r.edges[i.val]'i.isLt).1.1≠(s.edges[j.val]'j.isLt).1.1 := by
  intro he
  have hi := writeSeededCycle_query_component P knownX x r hx i
  have hj := writeSeededCycle_query_component P knownY y s hy j
  rw [←he] at hj
  exact hxy ((mateNodeSetoid P).trans hi ((mateNodeSetoid P).symm hj))

/-- Together with physical injectivity inside each record, this is the
literal no-repeat property needed by per-port flag accumulation. -/
theorem writeSeededCycle_distinct_components_disjoint_inputs
    (P : PlainMatching (C×Bool))
    (knownX knownY : (C×Bool)→ Option (C×Bool)) (x y : C×Bool)
    (r s : Record (C×Bool))
    (hx : writeSeededCycle P knownX x=some r)
    (hy : writeSeededCycle P knownY y=some s)
    (hxy : ¬(mateNodeSetoid P).r x.1 y.1)
    (i : Fin r.edges.length) (j : Fin s.edges.length) :
    (r.edges[i.val]'i.isLt).1≠(s.edges[j.val]'j.isLt).1 := by
  intro he
  exact writeSeededCycle_distinct_components_disjoint_queries P knownX knownY
    x y r s hx hy hxy i j (congrArg Prod.fst he)

/-- A successful actual seeded record does not repeat a physical query. -/
theorem writeSeededCycle_physical_queries_injective (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hw : writeSeededCycle P known x=some r) :
    Function.Injective (fun i : Fin r.edges.length => (r.edges[i.val]'i.isLt).1.1) :=
  writeWalk_physical_queries_injective P known x (Fintype.card C) (step P x) r hw

end
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle

end

/-! ## `cycle_component_sync` -/

section

/-! # Common seeded edge output synchronizes the entire physical component

Every endpoint of a successful actual record lies in its seed component.
Conversely those endpoints cover both ports of that entire component.
Thus common seed and reader edges determine the exact processed component,
not only the matching on an externally supplied set of nodes.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle
open CycleWalk

section
variable {C : Type} [Fintype C] [DecidableEq C]

/-- All source and target nodes in the actual seeded edge list belong to
the seed's physical mate component, including the already known seed edge. -/
theorem seededEdges_endpoints_component (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hw : writeSeededCycle P known x=some r)
    (e : (C×Bool)×(C×Bool)) (he : e∈seededEdges P x r) :
    (mateNodeSetoid P).r x.1 e.1.1 ∧ (mateNodeSetoid P).r x.1 e.2.1 := by
  have hsource : (mateNodeSetoid P).r x.1 e.1.1 := by
    rcases List.mem_cons.mp he with he|he
    · subst e
      exact (mateNodeSetoid P).refl _
    · obtain ⟨i,hi,hie⟩ := List.mem_iff_getElem.mp he
      have hh := writeSeededCycle_query_component P known x r hw ⟨i,hi⟩
      simpa only [hie] using hh
  refine ⟨hsource,(mateNodeSetoid P).trans hsource ?_⟩
  have hmate := seededEdges_actual P known x r hw e he
  rw [hmate]
  apply Relation.EqvGen.rel
  exact ⟨e.1.2,rfl⟩

/-- Two successful actual writers with common seed mate and common reader
edge output have exactly the same physical seed component. -/
theorem writeSeededCycle_same_edges_components_iff
    (P V : PlainMatching (C×Bool))
    (knownP knownV : (C×Bool)→ Option (C×Bool)) (x : C×Bool)
    (r s : Record (C×Bool))
    (hP : writeSeededCycle P knownP x=some r)
    (hV : writeSeededCycle V knownV x=some s)
    (hseed : P.val x=V.val x) (hedges : r.edges=s.edges) (c : C) :
    (mateNodeSetoid P).r x.1 c ↔ (mateNodeSetoid V).r x.1 c := by
  have hcommon : seededEdges P x r=seededEdges V x s := by
    simp only [seededEdges,hseed,hedges]
  constructor
  · intro hc
    obtain ⟨e,he,hsource|htarget⟩ :=
      seededEdges_cover_component P knownP x r hP (c,false) hc
    · rw [hcommon] at he
      have hh := (seededEdges_endpoints_component V knownV x s hV e he).1
      simpa only [hsource] using hh
    · rw [hcommon] at he
      have hh := (seededEdges_endpoints_component V knownV x s hV e he).2
      simpa only [htarget] using hh
  · intro hc
    obtain ⟨e,he,hsource|htarget⟩ :=
      seededEdges_cover_component V knownV x s hV (c,false) hc
    · rw [←hcommon] at he
      have hh := (seededEdges_endpoints_component P knownP x r hP e he).1
      simpa only [hsource] using hh
    · rw [←hcommon] at he
      have hh := (seededEdges_endpoints_component P knownP x r hP e he).2
      simpa only [htarget] using hh

/-- The finite processed-node sets computed from the two actual cycles
therefore agree; no equality of unknown quotient partitions is required. -/
theorem writeSeededCycle_same_edges_componentSupport_eq
    (P V : PlainMatching (C×Bool))
    (knownP knownV : (C×Bool)→ Option (C×Bool)) (x : C×Bool)
    (r s : Record (C×Bool))
    (hP : writeSeededCycle P knownP x=some r)
    (hV : writeSeededCycle V knownV x=some s)
    (hseed : P.val x=V.val x) (hedges : r.edges=s.edges) :
    Finset.univ.filter (fun c => (mateNodeSetoid P).r x.1 c)=
      Finset.univ.filter (fun c => (mateNodeSetoid V).r x.1 c) := by
  ext c
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact writeSeededCycle_same_edges_components_iff P V knownP knownV x
    r s hP hV hseed hedges c

end
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle

end
