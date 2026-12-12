import graph.graph.root_wedge_transport
import graph.finite.allocation_composition_count
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Wedge

This module collects the following parts, each in its own section:

- `wedge_bridge_hull`: Original bridge-cut hulls after attaching a tree at one root
- `wedge_protected_core`: A clean tree attachment preserves the original protected core
-/

/-! ## `wedge_bridge_hull` -/

section

/-! # Original bridge-cut hulls after attaching a tree at one root -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem GraphRootWedge.left_right_edge_ne {A B V : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) {a a' : A} (haa' : T.Adj a a') (b b' : B) :
    s(W.left a,W.left a')≠s(W.right b,W.right b') := by
  intro he
  rcases Sym2.eq_iff.mp he with ⟨ha,ha'⟩|⟨ha,ha'⟩
  · have hx := ((W.intersection a b).mp ha).1
    have hy := ((W.intersection a' b').mp ha').1
    exact haa'.ne (hx.trans hy.symm)
  · have hx := ((W.intersection a b').mp ha).1
    have hy := ((W.intersection a' b).mp ha').1
    exact haa'.ne (hx.trans hy.symm)

theorem GraphRootWedge.right_reachable_avoiding_left_edge {A B V : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) {a a' : A} (haa' : T.Adj a a') {b b' : B}
    (h : H.Reachable b b') :
    (G.deleteEdges {s(W.left a,W.left a')}).Reachable (W.right b) (W.right b') := by
  apply graph_reachable_map_of_adj_reachable W.right (fun x y hxy => ?_) h
  apply SimpleGraph.Adj.reachable
  rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff]
  exact ⟨W.right.map_rel_iff.mpr hxy,
    fun he => W.left_right_edge_ne haa' x y he.symm⟩

/-- On the exterior piece, a nonempty protected hull is unchanged by a
one-root attachment carrying no protected vertices of its own. -/
theorem GraphRootWedge.bridgeHull_right_iff {A B V : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) (hH : H.Connected) (P : B → Prop) (Q : V → Prop)
    (hP : ∀ v,Q v ↔ ∃ b,P b ∧ W.right b=v) (hPN : ∃ b,P b) (b : B) :
    graphBridgeCutHull G Q (W.right b) ↔ graphBridgeCutHull H P b := by
  constructor
  · intro hg x y hxy hbr
    obtain ⟨v,hv,hr⟩ := hg (W.right x) (W.right y) (W.right.map_rel_iff.mpr hxy)
      ((W.swap.left_isBridge_iff x y).mpr hbr)
    obtain ⟨q,hq,heq⟩ := (hP v).mp hv
    rw [←heq] at hr
    have hh := W.swap.leftProjection_delete_reachable x y hr
    change (H.deleteEdges {s(x,y)}).Reachable
      (W.swap.leftProjection (W.swap.left b)) (W.swap.leftProjection (W.swap.left q)) at hh
    rw [W.swap.leftProjection_left,W.swap.leftProjection_left] at hh
    exact ⟨q,hq,hh⟩
  · intro hh v w hvw hbr
    rcases W.edges hvw with ⟨a,a',haa',ha,ha'⟩|⟨x,y,hxy,hx,hy⟩
    · subst v
      subst w
      obtain ⟨q,hq⟩ := hPN
      refine ⟨W.right q,(hP _).mpr ⟨q,hq,rfl⟩,?_⟩
      exact W.right_reachable_avoiding_left_edge haa' (hH b q)
    · subst v
      subst w
      obtain ⟨q,hq,hr⟩ := hh x y hxy ((W.swap.left_isBridge_iff x y).mp hbr)
      exact ⟨W.right q,(hP _).mpr ⟨q,hq,rfl⟩,W.swap.left_delete_reachable x y hr⟩

theorem tree_exists_separating_edge {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    (a r : A) (har : a≠r) :
    ∃ x y : A,T.Adj x y ∧ T.IsBridge s(x,y) ∧
      ¬(T.deleteEdges {s(x,y)}).Reachable a r := by
  obtain ⟨w,hw,_⟩ := hT.existsUnique_path a r
  cases w with
  | nil => exact False.elim (har rfl)
  | @cons a c r hac w =>
    have hbr : T.IsBridge s(a,c) :=
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) hac
    have hnot : s(a,c)∉w.edges := (SimpleGraph.Walk.isTrail_cons hac w).mp hw.isTrail |>.2
    refine ⟨a,c,hac,hbr,?_⟩
    intro hr
    have htail : (T.deleteEdges {s(a,c)}).Reachable c r :=
      SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨w,hnot⟩
    exact (SimpleGraph.isBridge_iff.mp hbr) (hr.trans htail.symm)

/-- A new tree vertex other than the root lies on a bridge side containing
none of the exterior protected vertices. -/
theorem GraphRootWedge.not_bridgeHull_left_of_ne_root {A B V : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) (hT : T.IsTree) (P : B → Prop) (Q : V → Prop)
    (hP : ∀ v,Q v → ∃ b,P b ∧ W.right b=v) (a : A) (ha : a≠W.leftRoot) :
    ¬graphBridgeCutHull G Q (W.left a) := by
  obtain ⟨x,y,hxy,hbr,hsep⟩ := tree_exists_separating_edge hT a W.leftRoot ha
  intro hcore
  obtain ⟨v,hv,hr⟩ := hcore (W.left x) (W.left y) (W.left.map_rel_iff.mpr hxy)
    ((W.left_isBridge_iff x y).mpr hbr)
  obtain ⟨b,_,hb⟩ := hP v hv
  rw [←hb] at hr
  have hh := W.leftProjection_delete_reachable x y hr
  rw [W.leftProjection_left,W.leftProjection_right] at hh
  exact hsep hh

/-- The full protected core is precisely the old exterior core image.
This is a bridge-cut statement, independent of any selected spanning tree. -/
theorem GraphRootWedge.bridgeHull_iff_exterior {A B V : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) (hT : T.IsTree) (hH : H.Connected)
    (P : B → Prop) (Q : V → Prop) (hP : ∀ v,Q v ↔ ∃ b,P b ∧ W.right b=v)
    (hPN : ∃ b,P b) (v : V) :
    graphBridgeCutHull G Q v ↔ ∃ b,graphBridgeCutHull H P b ∧ W.right b=v := by
  constructor
  · intro hv
    rcases W.vertices v with ⟨a,rfl⟩|⟨b,rfl⟩
    · by_cases ha : a=W.leftRoot
      · subst a
        rw [W.root_eq] at hv ⊢
        exact ⟨W.rightRoot,(W.bridgeHull_right_iff hH P Q hP hPN _).mp hv,rfl⟩
      · exact False.elim (W.not_bridgeHull_left_of_ne_root hT P Q (fun z hz => (hP z).mp hz) a ha hv)
    · exact ⟨b,(W.bridgeHull_right_iff hH P Q hP hPN b).mp hv,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact (W.bridgeHull_right_iff hH P Q hP hPN b).mpr hb

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `wedge_protected_core` -/

section

/-! # A clean tree attachment preserves the original protected core

Protected vertices are dirty vertices or endpoints of nonbridge edges.
An attached tree adds neither kind. The entire bridge-cut core is exactly
the literal exterior core image.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

def graphProtectedVertex {A : Type*} (G : SimpleGraph A) (D : A → Prop) (v : A) : Prop :=
  D v ∨ ∃ w,G.Adj v w ∧ ¬G.IsBridge s(v,w)

theorem GraphRootWedge.nonbridgeVertex_iff_exterior {A B V : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) (hT : T.IsTree) (v : V) :
    (∃ w,G.Adj v w ∧ ¬G.IsBridge s(v,w)) ↔
      ∃ b,(∃ c,H.Adj b c ∧ ¬H.IsBridge s(b,c)) ∧ W.right b=v := by
  constructor
  · rintro ⟨w,hvw,hNB⟩
    rcases W.edges hvw with ⟨a,a',haa',ha,ha'⟩|⟨b,c,hbc,hb,hc⟩
    · apply False.elim
      apply hNB
      rw [←ha,←ha']
      exact (W.left_isBridge_iff a a').mpr
        ((SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) haa')
    · refine ⟨b,⟨c,hbc,?_⟩,hb⟩
      intro hbr
      apply hNB
      rw [←hb,←hc]
      exact (W.swap.left_isBridge_iff b c).mpr hbr
  · rintro ⟨b,⟨c,hbc,hNB⟩,rfl⟩
    refine ⟨W.right c,W.right.map_rel_iff.mpr hbc,?_⟩
    intro hbr
    exact hNB ((W.swap.left_isBridge_iff b c).mp hbr)

theorem GraphRootWedge.protectedVertex_iff_exterior {A B V : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) (hT : T.IsTree) (D : B → Prop) (E : V → Prop)
    (hD : ∀ v,E v ↔ ∃ b,D b ∧ W.right b=v) (v : V) :
    graphProtectedVertex G E v ↔
      ∃ b,graphProtectedVertex H D b ∧ W.right b=v := by
  constructor
  · intro hv
    rcases hv with hd|hn
    · obtain ⟨b,hb,heq⟩ := (hD v).mp hd
      exact ⟨b,Or.inl hb,heq⟩
    · obtain ⟨b,hb,heq⟩ := (W.nonbridgeVertex_iff_exterior hT v).mp hn
      exact ⟨b,Or.inr hb,heq⟩
  · rintro ⟨b,hb,rfl⟩
    rcases hb with hd|hn
    · exact Or.inl ((hD _).mpr ⟨b,hd,rfl⟩)
    · exact Or.inr ((W.nonbridgeVertex_iff_exterior hT _).mpr ⟨b,hn,rfl⟩)

/-- The only structural inputs are the literal one-root graph wedge,
the genuine local tree, and the exact exterior dirty vertex image. -/
theorem GraphRootWedge.protectedCore_iff_exterior {A B V : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) (hT : T.IsTree) (hH : H.Connected)
    (D : B → Prop) (E : V → Prop) (hD : ∀ v,E v ↔ ∃ b,D b ∧ W.right b=v)
    (hP : ∃ b,graphProtectedVertex H D b) (v : V) :
    graphBridgeCutHull G (graphProtectedVertex G E) v ↔
      ∃ b,graphBridgeCutHull H (graphProtectedVertex H D) b ∧ W.right b=v :=
  W.bridgeHull_iff_exterior hT hH (graphProtectedVertex H D) (graphProtectedVertex G E)
    (W.protectedVertex_iff_exterior hT D E hD) hP v

end EllipsoidFitting.Graph.CompressedLiftGram

end
