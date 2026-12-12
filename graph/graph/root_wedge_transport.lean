import graph.finite.allocation_composition_count
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Push
import Lean.Elab.Tactic.Omega
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Root wedge transport

This module collects the following parts, each in its own section:

- `bridge_hull_convex`: Exact closure and path convexity of bridge-cut protected hulls
- `delete_edge_component_partition`: The two actual components after deleting one bridge
- `root_wedge`: Two literal graph pieces joined at one root
- `root_wedge_neighbors`: Exact neighbor fibers of a literal rooted wedge
- `root_wedge_transport`: A rooted wedge retains its literal structure under a target isomorphism
-/

/-! ## `bridge_hull_convex` -/

section

/-! # Exact closure and path convexity of bridge-cut protected hulls -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem graphBridgeCutHull_of_mem {A : Type*} (G : SimpleGraph A) (P : A → Prop)
    (v : A) (hv : P v) : graphBridgeCutHull G P v := by
  intro x y _ _
  exact ⟨v,hv,.refl _⟩

theorem graphBridgeCutHull_mono {A : Type*} (G : SimpleGraph A) (P Q : A → Prop)
    (hPQ : ∀v,P v → Q v) (v : A) : graphBridgeCutHull G P v → graphBridgeCutHull G Q v := by
  intro hv x y hxy hbr
  obtain ⟨q,hq,hr⟩ := hv x y hxy hbr
  exact ⟨q,hPQ q hq,hr⟩

/-- Adding only vertices already in the literal hull cannot enlarge it. -/
theorem graphBridgeCutHull_absorb {A : Type*} (G : SimpleGraph A) (P Q : A → Prop)
    (hQP : ∀v,Q v → graphBridgeCutHull G P v) (v : A) :
    graphBridgeCutHull G Q v → graphBridgeCutHull G P v := by
  intro hv x y hxy hbr
  obtain ⟨q,hq,hr⟩ := hv x y hxy hbr
  obtain ⟨r,hrP,hqr⟩ := hQP q hq x y hxy hbr
  exact ⟨r,hrP,hr.trans hqr⟩

theorem graphHull_walk_cut_count_ge_two {A : Type*} [DecidableEq A]
    (G : SimpleGraph A) {a b v x y : A} (w : G.Walk a b) (hv : v∈w.support)
    (ha : ¬(G.deleteEdges {s(x,y)}).Reachable a v)
    (hb : ¬(G.deleteEdges {s(x,y)}).Reachable b v) :
    2≤ w.edges.count s(x,y) := by
  have hl := (w.takeUntil v hv).mem_edges_of_not_reachable_deleteEdges ha
  have hr := (w.dropUntil v hv).reverse.mem_edges_of_not_reachable_deleteEdges hb
  have hr' : s(x,y)∈(w.dropUntil v hv).edges := by simpa using hr
  have h1 := List.one_le_count_iff.mpr hl
  have h2 := List.one_le_count_iff.mpr hr'
  have hs := congrArg (fun q : G.Walk a b => q.edges.count s(x,y)) (w.take_spec hv)
  simp only [SimpleGraph.Walk.edges_append,List.count_append] at hs
  omega

/-- Every vertex on an actual simple path between hull vertices is in the hull. -/
theorem graphBridgeCutHull_path_convex {A : Type*} (G : SimpleGraph A) (P : A → Prop)
    {u v z : A} (hu : graphBridgeCutHull G P u) (hv : graphBridgeCutHull G P v)
    (w : G.Walk u v) (hw : w.IsPath) (hz : z∈w.support) : graphBridgeCutHull G P z := by
  intro x y hxy hbr
  by_contra hn
  push Not at hn
  obtain ⟨q,hq,hqu⟩ := hu x y hxy hbr
  obtain ⟨r,hr,hrv⟩ := hv x y hxy hbr
  have huN : ¬(G.deleteEdges {s(x,y)}).Reachable u z := fun h => hn q hq (h.symm.trans hqu)
  have hvN : ¬(G.deleteEdges {s(x,y)}).Reachable v z := fun h => hn r hr (h.symm.trans hrv)
  have htwo := graphHull_walk_cut_count_ge_two G w hz huN hvN
  have hone := hw.isTrail.count_edges_le_one s(x,y)
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `delete_edge_component_partition` -/

section

/-! # The two actual components after deleting one bridge -/

namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem graphDeleteEdge_components_cover {V : Type*} (G : SimpleGraph V)
    (hG : G.Connected) (x y v : V) :
    (G.deleteEdges {s(x,y)}).Reachable x v ∨
      (G.deleteEdges {s(x,y)}).Reachable y v := by
  let D := G.deleteEdges {s(x,y)}
  have step : ∀{u v : V},G.Adj u v →
      (D.Reachable x u ∨ D.Reachable y u) → (D.Reachable x v ∨ D.Reachable y v) := by
    intro u v huv hu
    by_cases he : s(u,v)=s(x,y)
    · rcases Sym2.eq_iff.mp he with ⟨_,hvy⟩|⟨_,hvx⟩
      · subst v
        exact Or.inr (.refl _)
      · subst v
        exact Or.inl (.refl _)
    · have hd : D.Adj u v := SimpleGraph.deleteEdges_adj.mpr
        ⟨huv,by simpa only [Set.mem_singleton_iff] using he⟩
      exact hu.elim (fun h => Or.inl (h.trans hd.reachable))
        (fun h => Or.inr (h.trans hd.reachable))
  have walks : ∀{u v : V},G.Walk u v →
      (D.Reachable x u ∨ D.Reachable y u) → (D.Reachable x v ∨ D.Reachable y v) := by
    intro u v q
    induction q with
    | nil => exact fun h => h
    | cons h q ih => exact fun hu => ih (step h hu)
  obtain ⟨q⟩ := hG x v
  exact walks q (Or.inl (.refl _))

 theorem graphDeleteEdge_component_iff_not_other {V : Type*} (G : SimpleGraph V)
    (hG : G.Connected) (x y : V) (hb : G.IsBridge s(x,y)) (v : V) :
    (G.deleteEdges {s(x,y)}).Reachable y v ↔
      ¬(G.deleteEdges {s(x,y)}).Reachable x v := by
  constructor
  · intro hy hx
    exact (SimpleGraph.isBridge_iff.mp hb) (hx.trans hy.symm)
  · intro hn
    exact (graphDeleteEdge_components_cover G hG x y v).resolve_left hn

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `root_wedge` -/

section

/-! # Two literal graph pieces joined at one root

Both embeddings, all original vertices and every original edge are kept.
Collapsing either piece gives an exact reachability retraction, also after
deleting an edge of the other piece.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

structure GraphRootWedge {A B V : Type*}
    (T : SimpleGraph A) (H : SimpleGraph B) (G : SimpleGraph V) where
  left : T ↪g G
  right : H ↪g G
  leftRoot : A
  rightRoot : B
  root_eq : left leftRoot=right rightRoot
  intersection : ∀ a b,left a=right b ↔ a=leftRoot ∧ b=rightRoot
  vertices : ∀ v,(∃ a,left a=v) ∨ ∃ b,right b=v
  edges : ∀ {v w},G.Adj v w →
    (∃ a a',T.Adj a a' ∧ left a=v ∧ left a'=w) ∨
      ∃ b b',H.Adj b b' ∧ right b=v ∧ right b'=w

def GraphRootWedge.swap {A B V : Type*} {T : SimpleGraph A} {H : SimpleGraph B}
    {G : SimpleGraph V} (W : GraphRootWedge T H G) : GraphRootWedge H T G where
  left := W.right
  right := W.left
  leftRoot := W.rightRoot
  rightRoot := W.leftRoot
  root_eq := W.root_eq.symm
  intersection a b := by rw [eq_comm,W.intersection];exact and_comm
  vertices v := (W.vertices v).symm
  edges h := (W.edges h).symm

noncomputable def GraphRootWedge.leftProjection {A B V : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) (v : V) : A :=
  if h : ∃ a,W.left a=v then Classical.choose h else W.leftRoot

@[simp] theorem GraphRootWedge.leftProjection_left {A B V : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) (a : A) : W.leftProjection (W.left a)=a := by
  rw [GraphRootWedge.leftProjection,dite_eq_left ⟨a,rfl⟩]
  exact W.left.injective (Classical.choose_spec (show ∃ b,W.left b=W.left a from ⟨a,rfl⟩))

@[simp] theorem GraphRootWedge.leftProjection_right {A B V : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) (b : B) : W.leftProjection (W.right b)=W.leftRoot := by
  by_cases h : ∃ a,W.left a=W.right b
  · rw [GraphRootWedge.leftProjection,dite_eq_left h]
    exact ((W.intersection _ b).mp (Classical.choose_spec h)).1
  · rw [GraphRootWedge.leftProjection,dite_eq_right h]

theorem graph_reachable_map_of_adj_reachable {A B : Type*} {G : SimpleGraph A}
    {H : SimpleGraph B} (f : A → B)
    (hmap : ∀ ⦃u v⦄,G.Adj u v → H.Reachable (f u) (f v)) {u v : A}
    (h : G.Reachable u v) : H.Reachable (f u) (f v) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .refl _
  | cons hxy _ ih => exact (hmap hxy).trans ih

theorem GraphRootWedge.leftProjection_reachable {A B V : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) {v w : V} (h : G.Reachable v w) :
    T.Reachable (W.leftProjection v) (W.leftProjection w) := by
  apply graph_reachable_map_of_adj_reachable W.leftProjection (fun x y hxy => ?_) h
  rcases W.edges hxy with ⟨a,b,hab,rfl,rfl⟩|⟨a,b,_,rfl,rfl⟩
  · simpa only [W.leftProjection_left] using hab.reachable
  · simp only [W.leftProjection_right]
    exact .refl _

theorem GraphRootWedge.leftProjection_delete_reachable {A B V : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) (u v : A) {x y : V}
    (h : (G.deleteEdges {s(W.left u,W.left v)}).Reachable x y) :
    (T.deleteEdges {s(u,v)}).Reachable (W.leftProjection x) (W.leftProjection y) := by
  apply graph_reachable_map_of_adj_reachable W.leftProjection (fun x y hxy => ?_) h
  rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff] at hxy
  rcases W.edges hxy.1 with ⟨a,b,hab,ha,hb⟩|⟨a,b,_,ha,hb⟩
  · subst x
    subst y
    rw [W.leftProjection_left,W.leftProjection_left]
    apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff]
    refine ⟨hab,?_⟩
    intro he
    apply hxy.2
    exact congrArg (Sym2.map W.left) he
  · subst x
    subst y
    rw [W.leftProjection_right,W.leftProjection_right]

theorem GraphRootWedge.left_delete_reachable {A B V : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) (u v : A) {a b : A}
    (h : (T.deleteEdges {s(u,v)}).Reachable a b) :
    (G.deleteEdges {s(W.left u,W.left v)}).Reachable (W.left a) (W.left b) := by
  apply graph_reachable_map_of_adj_reachable W.left (fun x y hxy => ?_) h
  rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff] at hxy
  apply SimpleGraph.Adj.reachable
  rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff]
  refine ⟨W.left.map_rel_iff.mpr hxy.1,?_⟩
  intro he
  exact hxy.2 ((Sym2.map.injective W.left.injective) he)

/-- Joining another graph at one root does not change which edges of a
piece are bridges. No acyclicity premise on the other piece is needed. -/
theorem GraphRootWedge.left_isBridge_iff {A B V : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) (u v : A) :
    G.IsBridge s(W.left u,W.left v) ↔ T.IsBridge s(u,v) := by
  rw [SimpleGraph.isBridge_iff,SimpleGraph.isBridge_iff]
  constructor
  · intro hg ht
    exact hg (W.left_delete_reachable u v ht)
  · intro ht hg
    have hh := W.leftProjection_delete_reachable u v hg
    rw [W.leftProjection_left,W.leftProjection_left] at hh
    exact ht hh

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `root_wedge_neighbors` -/

section

/-! # Exact neighbor fibers of a literal rooted wedge -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def GraphRootWedge.rootNeighborEquiv {A B V : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) :
    T.neighborSet W.leftRoot ⊕ H.neighborSet W.rightRoot ≃
      G.neighborSet (W.left W.leftRoot) := by
  let f : T.neighborSet W.leftRoot ⊕ H.neighborSet W.rightRoot →
      G.neighborSet (W.left W.leftRoot) := fun z => match z with
    | .inl a => ⟨W.left a.val,W.left.map_rel_iff.mpr a.property⟩
    | .inr b => ⟨W.right b.val,by
        rw [W.root_eq]
        exact W.right.map_rel_iff.mpr b.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro u v huv
    cases u with
    | inl a =>
      cases v with
      | inl c =>
        have he : W.left a.val=W.left c.val := congrArg Subtype.val huv
        exact congrArg Sum.inl (Subtype.ext (W.left.injective he))
      | inr b =>
        have he : W.left a.val=W.right b.val := congrArg Subtype.val huv
        have ha := ((W.intersection a.val b.val).mp he).1
        exact False.elim (a.property.ne ha.symm)
    | inr b =>
      cases v with
      | inl a =>
        have he : W.left a.val=W.right b.val := (congrArg Subtype.val huv).symm
        have ha := ((W.intersection a.val b.val).mp he).1
        exact False.elim (a.property.ne ha.symm)
      | inr c =>
        have he : W.right b.val=W.right c.val := congrArg Subtype.val huv
        exact congrArg Sum.inr (Subtype.ext (W.right.injective he))
  · intro v
    rcases W.edges v.property with ⟨a,c,hac,ha,hc⟩|⟨b,c,hbc,hb,hc⟩
    · have har : a=W.leftRoot := W.left.injective ha
      subst a
      exact ⟨.inl ⟨c,hac⟩,Subtype.ext hc⟩
    · have hbr : b=W.rightRoot := W.right.injective (hb.trans W.root_eq)
      subst b
      exact ⟨.inr ⟨c,hbc⟩,Subtype.ext hc⟩

 theorem GraphRootWedge.root_degree {A B V : Type*}
    [Fintype A] [Fintype B] [Fintype V]
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) :
    G.degree (W.left W.leftRoot)=T.degree W.leftRoot+H.degree W.rightRoot := by
  classical
  have h := Fintype.card_congr W.rootNeighborEquiv
  simpa only [Fintype.card_sum,SimpleGraph.card_neighborSet_eq_degree] using h.symm

/-- Away from the shared root, all original neighbors remain in the same
piece, with no loss from possible numerical label coincidences. -/
noncomputable def GraphRootWedge.leftNeighborEquiv {A B V : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) (a : A) (ha : a≠W.leftRoot) :
    T.neighborSet a ≃ G.neighborSet (W.left a) := by
  let f : T.neighborSet a → G.neighborSet (W.left a) :=
    fun b => ⟨W.left b.val,W.left.map_rel_iff.mpr b.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro b c h
    exact Subtype.ext (W.left.injective (congrArg Subtype.val h))
  · intro v
    rcases W.edges v.property with ⟨b,c,hbc,hb,hc⟩|⟨b,c,hbc,hb,hc⟩
    · have hba : b=a := W.left.injective hb
      subst b
      exact ⟨⟨c,hbc⟩,Subtype.ext hc⟩
    · exact False.elim (ha ((W.intersection a b).mp hb.symm).1)

 theorem GraphRootWedge.left_degree {A B V : Type*}
    [Fintype A] [Fintype V]
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V}
    (W : GraphRootWedge T H G) (a : A) (ha : a≠W.leftRoot) :
    G.degree (W.left a)=T.degree a := by
  classical
  have h := Fintype.card_congr (W.leftNeighborEquiv a ha)
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using h.symm

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `root_wedge_transport` -/

section

/-! # A rooted wedge retains its literal structure under a target isomorphism -/

namespace EllipsoidFitting.Graph.CompressedLiftGram

 def GraphRootWedge.mapTarget {A B V U : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V} {J : SimpleGraph U}
    (W : GraphRootWedge T H G) (e : G≃g J) : GraphRootWedge T H J where
  left := e.toEmbedding.comp W.left
  right := e.toEmbedding.comp W.right
  leftRoot := W.leftRoot
  rightRoot := W.rightRoot
  root_eq := congrArg e W.root_eq
  intersection a b := by
    change e (W.left a)=e (W.right b) ↔ _
    rw [e.injective.eq_iff]
    exact W.intersection a b
  vertices v := by
    rcases W.vertices (e.symm v) with ⟨a,ha⟩|⟨b,hb⟩
    · exact Or.inl ⟨a,by change e (W.left a)=v;rw [ha,e.apply_symm_apply]⟩
    · exact Or.inr ⟨b,by change e (W.right b)=v;rw [hb,e.apply_symm_apply]⟩
  edges hvw := by
    have h : G.Adj (e.symm _) (e.symm _) := e.symm.map_rel_iff.mpr hvw
    rcases W.edges h with ⟨a,b,hab,ha,hb⟩|⟨a,b,hab,ha,hb⟩
    · exact Or.inl ⟨a,b,hab,(congrArg e ha).trans (e.apply_symm_apply _),
        (congrArg e hb).trans (e.apply_symm_apply _)⟩
    · exact Or.inr ⟨a,b,hab,(congrArg e ha).trans (e.apply_symm_apply _),
        (congrArg e hb).trans (e.apply_symm_apply _)⟩

@[simp] theorem GraphRootWedge.mapTarget_left {A B V U : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V} {J : SimpleGraph U}
    (W : GraphRootWedge T H G) (e : G≃g J) (a : A) :
    (W.mapTarget e).left a=e (W.left a) := rfl

@[simp] theorem GraphRootWedge.mapTarget_right {A B V U : Type*}
    {T : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph V} {J : SimpleGraph U}
    (W : GraphRootWedge T H G) (e : G≃g J) (b : B) :
    (W.mapTarget e).right b=e (W.right b) := rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end
