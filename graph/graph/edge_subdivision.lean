import graph.graph.root_wedge_transport
import graph.finite.allocation_composition_count
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.Finite
import Lean.Elab.Tactic.Omega

/-!
# Edge subdivision

This module collects the following parts, each in its own section:

- `edge_subdivision_three`: Literal subdivision of one graph edge by three incidences
- `edge_subdivision_bridges`: Exact edge-cut and bridge transport for a literal subdivision
- `edge_subdivision_degrees`: Exact original degrees under the actual three-edge subdivision
- `edge_subdivision_edge_fibers`: Actual physical edges of a three-incidence subdivision
- `edge_subdivision_hull`: Protected bridge hull under an actual length-three subdivision
-/

/-! ## `edge_subdivision_three` -/

section

/-! # Literal subdivision of one graph edge by three incidences

The vertex type is exactly the old vertices plus two fresh vertices. An old
edge is replaced by a length-three path. All reachability statements below
are proved from this actual graph construction, without a core premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

def graphEdgeSubdivision3 {A : Type*} (H : SimpleGraph A) (a b : A) : SimpleGraph (A ⊕ Fin 2) where
  Adj u v := match u,v with
    | .inl x,.inl y => H.Adj x y ∧ s(x,y)≠s(a,b)
    | .inl x,.inr i => if i=0 then x=a else x=b
    | .inr i,.inl x => if i=0 then x=a else x=b
    | .inr i,.inr j => i≠j
  symm := ⟨by
    intro u v h
    cases u with
    | inl x =>
      cases v with
      | inl y => exact ⟨h.1.symm,fun he => h.2 (Sym2.eq_swap.trans he)⟩
      | inr i => exact h
    | inr i =>
      cases v with
      | inl x => exact h
      | inr j => exact h.symm⟩
  loopless := ⟨by
    intro u h
    cases u with
    | inl x => exact h.1.ne rfl
    | inr i => exact h rfl⟩

@[simp] theorem graphEdgeSubdivision3_adj_old {A : Type*} (H : SimpleGraph A) (a b x y : A) :
    (graphEdgeSubdivision3 H a b).Adj (.inl x) (.inl y) ↔ H.Adj x y ∧s(x,y)≠s(a,b) := Iff.rfl

@[simp] theorem graphEdgeSubdivision3_adj_old_zero {A : Type*} (H : SimpleGraph A) (a b x : A) :
    (graphEdgeSubdivision3 H a b).Adj (.inl x) (.inr (0 : Fin 2)) ↔ x=a := by
  simp [graphEdgeSubdivision3]

@[simp] theorem graphEdgeSubdivision3_adj_old_one {A : Type*} (H : SimpleGraph A) (a b x : A) :
    (graphEdgeSubdivision3 H a b).Adj (.inl x) (.inr (1 : Fin 2)) ↔ x=b := by
  simp [graphEdgeSubdivision3]

@[simp] theorem graphEdgeSubdivision3_adj_new {A : Type*} (H : SimpleGraph A) (a b : A) (i j : Fin 2) :
    (graphEdgeSubdivision3 H a b).Adj (.inr i) (.inr j) ↔ i≠j := Iff.rfl

theorem graphEdgeSubdivision3_left_adj {A : Type*} (H : SimpleGraph A) (a b : A) :
    (graphEdgeSubdivision3 H a b).Adj (.inl a) (.inr (0 : Fin 2)) := by simp

theorem graphEdgeSubdivision3_middle_adj {A : Type*} (H : SimpleGraph A) (a b : A) :
    (graphEdgeSubdivision3 H a b).Adj (.inr (0 : Fin 2)) (.inr (1 : Fin 2)) := by simp

theorem graphEdgeSubdivision3_right_adj {A : Type*} (H : SimpleGraph A) (a b : A) :
    (graphEdgeSubdivision3 H a b).Adj (.inr (1 : Fin 2)) (.inl b) := by
  exact (graphEdgeSubdivision3_adj_old_one H a b b).mpr rfl |>.symm

/-- The endpoints and the two actual fresh vertices form the inserted path. -/
theorem graphEdgeSubdivision3_endpoints_reachable {A : Type*} (H : SimpleGraph A) (a b : A) :
    (graphEdgeSubdivision3 H a b).Reachable (.inl a) (.inl b) :=
  (graphEdgeSubdivision3_left_adj H a b).reachable.trans
    ((graphEdgeSubdivision3_middle_adj H a b).reachable.trans
      (graphEdgeSubdivision3_right_adj H a b).reachable)

def graphEdgeSubdivision3Projection {A : Type*} (a b : A) : A ⊕ Fin 2 → A :=
  Sum.elim id (fun i => if i=0 then a else b)

theorem graphEdgeSubdivision3_projection_edge {A : Type*} (H : SimpleGraph A) {a b : A}
    (hab : H.Adj a b) {u v : A ⊕ Fin 2} (h : (graphEdgeSubdivision3 H a b).Adj u v) :
    H.Reachable (graphEdgeSubdivision3Projection a b u) (graphEdgeSubdivision3Projection a b v) := by
  cases u with
  | inl x =>
    cases v with
    | inl y => exact h.1.reachable
    | inr i =>
      fin_cases i
      · change x=a at h
        subst x
        exact .refl _
      · change x=b at h
        subst x
        exact .refl _
  | inr i =>
    cases v with
    | inl x =>
      fin_cases i
      · change x=a at h
        subst x
        exact .refl _
      · change x=b at h
        subst x
        exact .refl _
    | inr j =>
      fin_cases i <;> fin_cases j
      · exact False.elim (h rfl)
      · exact hab.reachable
      · exact hab.symm.reachable
      · exact False.elim (h rfl)

theorem graphEdgeSubdivision3_projection_reachable {A : Type*} (H : SimpleGraph A) {a b : A}
    (hab : H.Adj a b) {u v : A ⊕ Fin 2} (h : (graphEdgeSubdivision3 H a b).Reachable u v) :
    H.Reachable (graphEdgeSubdivision3Projection a b u) (graphEdgeSubdivision3Projection a b v) :=
  graph_reachable_map_of_adj_reachable _ (fun _ _ hxy => graphEdgeSubdivision3_projection_edge H hab hxy) h

theorem graphEdgeSubdivision3_lift_old_edge {A : Type*} (H : SimpleGraph A) (a b : A)
    {x y : A} (hxy : H.Adj x y) : (graphEdgeSubdivision3 H a b).Reachable (.inl x) (.inl y) := by
  by_cases he : s(x,y)=s(a,b)
  · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact graphEdgeSubdivision3_endpoints_reachable H _ _
    · exact (graphEdgeSubdivision3_endpoints_reachable H _ _).symm
  · exact (show (graphEdgeSubdivision3 H a b).Adj (.inl x) (.inl y) from ⟨hxy,he⟩).reachable

theorem graphEdgeSubdivision3_old_reachable_iff {A : Type*} (H : SimpleGraph A) {a b : A}
    (hab : H.Adj a b) (x y : A) :
    (graphEdgeSubdivision3 H a b).Reachable (.inl x) (.inl y) ↔ H.Reachable x y := by
  constructor
  · intro h
    exact graphEdgeSubdivision3_projection_reachable H hab h
  · exact graph_reachable_map_of_adj_reachable Sum.inl (fun _ _ hxy => graphEdgeSubdivision3_lift_old_edge H a b hxy)

/-- The three actual path incidences, in their literal order. -/
def graphEdgeSubdivision3PathCut {A : Type*} (a b : A) (c : Fin 3) : Sym2 (A ⊕ Fin 2) :=
  ![s(Sum.inl a,Sum.inr (0 : Fin 2)),s(Sum.inr (0 : Fin 2),Sum.inr (1 : Fin 2)),
    s(Sum.inr (1 : Fin 2),Sum.inl b)] c

/-- A projection constant on each side of the deleted path incidence. -/
def graphEdgeSubdivision3CutProjection {A : Type*} (a b : A) (c : Fin 3) : A ⊕ Fin 2 → A :=
  if c=0 then graphEdgeSubdivision3Projection b b else
    if c=1 then graphEdgeSubdivision3Projection a b else graphEdgeSubdivision3Projection a a

@[simp] theorem graphEdgeSubdivision3CutProjection_old {A : Type*} (a b x : A) (c : Fin 3) :
    graphEdgeSubdivision3CutProjection a b c (.inl x)=x := by
  unfold graphEdgeSubdivision3CutProjection
  split <;> first | rfl | (split <;> rfl)

theorem graphEdgeSubdivision3_old_edge_ne_cut {A : Type*} (a b x y : A) (c : Fin 3) :
    s(Sum.inl x,Sum.inl y)≠graphEdgeSubdivision3PathCut a b c := by
  fin_cases c <;> simp [graphEdgeSubdivision3PathCut]

/-- Deleting any one new path incidence has exactly the old edge-cut geometry. -/
theorem graphEdgeSubdivision3_cut_projection_edge {A : Type*} (H : SimpleGraph A) (a b : A)
    (c : Fin 3) {u v : A ⊕ Fin 2}
    (h : ((graphEdgeSubdivision3 H a b).deleteEdges {graphEdgeSubdivision3PathCut a b c}).Adj u v) :
    (H.deleteEdges {s(a,b)}).Reachable
      (graphEdgeSubdivision3CutProjection a b c u) (graphEdgeSubdivision3CutProjection a b c v) := by
  rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff] at h
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      rw [graphEdgeSubdivision3CutProjection_old,graphEdgeSubdivision3CutProjection_old]
      exact (SimpleGraph.deleteEdges_adj.mpr ⟨h.1.1,by simpa only [Set.mem_singleton_iff] using h.1.2⟩).reachable
    | inr i =>
      fin_cases c <;> fin_cases i <;>
        simp_all [graphEdgeSubdivision3,graphEdgeSubdivision3PathCut,
          graphEdgeSubdivision3CutProjection,graphEdgeSubdivision3Projection]
  | inr i =>
    cases v with
    | inl x =>
      fin_cases c <;> fin_cases i <;>
        simp_all [graphEdgeSubdivision3,graphEdgeSubdivision3PathCut,
          graphEdgeSubdivision3CutProjection,graphEdgeSubdivision3Projection]
    | inr j =>
      fin_cases c <;> fin_cases i <;> fin_cases j <;>
        simp_all [graphEdgeSubdivision3,graphEdgeSubdivision3PathCut,
          graphEdgeSubdivision3CutProjection,graphEdgeSubdivision3Projection]

theorem graphEdgeSubdivision3_lift_cut_edge {A : Type*} (H : SimpleGraph A) (a b : A)
    (c : Fin 3) {x y : A} (h : (H.deleteEdges {s(a,b)}).Adj x y) :
    ((graphEdgeSubdivision3 H a b).deleteEdges {graphEdgeSubdivision3PathCut a b c}).Adj (.inl x) (.inl y) := by
  rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff] at h ⊢
  exact ⟨⟨h.1,h.2⟩,graphEdgeSubdivision3_old_edge_ne_cut a b x y c⟩

theorem graphEdgeSubdivision3_old_delete_path_reachable_iff {A : Type*} (H : SimpleGraph A) (a b : A)
    (c : Fin 3) (x y : A) :
    ((graphEdgeSubdivision3 H a b).deleteEdges {graphEdgeSubdivision3PathCut a b c}).Reachable (.inl x) (.inl y) ↔
      (H.deleteEdges {s(a,b)}).Reachable x y := by
  constructor
  · intro h
    have hh := graph_reachable_map_of_adj_reachable (graphEdgeSubdivision3CutProjection a b c)
      (fun _ _ hxy => graphEdgeSubdivision3_cut_projection_edge H a b c hxy) h
    simpa only [graphEdgeSubdivision3CutProjection_old] using hh
  · exact graph_reachable_map_of_adj_reachable Sum.inl
      (fun _ _ hxy => (graphEdgeSubdivision3_lift_cut_edge H a b c hxy).reachable)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `edge_subdivision_bridges` -/

section

/-! # Exact edge-cut and bridge transport for a literal subdivision -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- Every actual new edge is either an unchanged old edge or a literal path edge. -/
theorem graphEdgeSubdivision3_edge_cases {A : Type*} (H : SimpleGraph A) (a b : A)
    {u v : A ⊕ Fin 2} (h : (graphEdgeSubdivision3 H a b).Adj u v) :
    (∃x y,H.Adj x y ∧ s(x,y)≠s(a,b) ∧ s(u,v)=s(Sum.inl x,Sum.inl y)) ∨
      ∃c : Fin 3,s(u,v)=graphEdgeSubdivision3PathCut a b c := by
  cases u with
  | inl x =>
    cases v with
    | inl y => exact .inl ⟨x,y,h.1,h.2,rfl⟩
    | inr i =>
      fin_cases i
      · change x=a at h
        subst x
        exact .inr ⟨0,rfl⟩
      · change x=b at h
        subst x
        exact .inr ⟨2,Sym2.eq_swap⟩
  | inr i =>
    cases v with
    | inl x =>
      fin_cases i
      · change x=a at h
        subst x
        exact .inr ⟨0,Sym2.eq_swap⟩
      · change x=b at h
        subst x
        exact .inr ⟨2,rfl⟩
    | inr j =>
      fin_cases i <;> fin_cases j
      · exact False.elim (h rfl)
      · exact .inr ⟨1,rfl⟩
      · exact .inr ⟨1,Sym2.eq_swap⟩
      · exact False.elim (h rfl)

private theorem subdivOldPairEq {A : Type*} (x y c d : A) :
    (s(Sum.inl x,Sum.inl y) : Sym2 (A ⊕ Fin 2))=s(Sum.inl c,Sum.inl d) ↔ s(x,y)=s(c,d) := by
  simp only [Sym2.eq_iff,Sum.inl.injEq]

theorem graphEdgeSubdivision3_endpoints_delete_old {A : Type*} (H : SimpleGraph A)
    (a b c d : A) :
    ((graphEdgeSubdivision3 H a b).deleteEdges {s(Sum.inl c,Sum.inl d)}).Reachable (.inl a) (.inl b) := by
  have hl : ((graphEdgeSubdivision3 H a b).deleteEdges {s(Sum.inl c,Sum.inl d)}).Adj
      (.inl a) (.inr (0 : Fin 2)) := by
    rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff]
    exact ⟨graphEdgeSubdivision3_left_adj H a b,(graphEdgeSubdivision3_old_edge_ne_cut a b c d 0).symm⟩
  have hm : ((graphEdgeSubdivision3 H a b).deleteEdges {s(Sum.inl c,Sum.inl d)}).Adj
      (.inr (0 : Fin 2)) (.inr (1 : Fin 2)) := by
    rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff]
    exact ⟨graphEdgeSubdivision3_middle_adj H a b,(graphEdgeSubdivision3_old_edge_ne_cut a b c d 1).symm⟩
  have hr : ((graphEdgeSubdivision3 H a b).deleteEdges {s(Sum.inl c,Sum.inl d)}).Adj
      (.inr (1 : Fin 2)) (.inl b) := by
    rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff]
    exact ⟨graphEdgeSubdivision3_right_adj H a b,(graphEdgeSubdivision3_old_edge_ne_cut a b c d 2).symm⟩
  exact hl.reachable.trans (hm.reachable.trans hr.reachable)

theorem graphEdgeSubdivision3_lift_delete_old_edge {A : Type*} (H : SimpleGraph A)
    (a b c d : A) {x y : A} (h : (H.deleteEdges {s(c,d)}).Adj x y) :
    ((graphEdgeSubdivision3 H a b).deleteEdges {s(Sum.inl c,Sum.inl d)}).Reachable (.inl x) (.inl y) := by
  rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff] at h
  by_cases he : s(x,y)=s(a,b)
  · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact graphEdgeSubdivision3_endpoints_delete_old H _ _ c d
    · exact (graphEdgeSubdivision3_endpoints_delete_old H _ _ c d).symm
  · apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff]
    exact ⟨⟨h.1,he⟩,fun hh => h.2 ((subdivOldPairEq x y c d).mp hh)⟩

theorem graphEdgeSubdivision3_projection_delete_old_edge {A : Type*} (H : SimpleGraph A) {a b : A}
    (hab : H.Adj a b) (c d : A) (he : s(c,d)≠s(a,b)) {u v : A ⊕ Fin 2}
    (h : ((graphEdgeSubdivision3 H a b).deleteEdges {s(Sum.inl c,Sum.inl d)}).Adj u v) :
    (H.deleteEdges {s(c,d)}).Reachable
      (graphEdgeSubdivision3Projection a b u) (graphEdgeSubdivision3Projection a b v) := by
  rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff] at h
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff]
      exact ⟨h.1.1,fun hh => h.2 ((subdivOldPairEq x y c d).mpr hh)⟩
    | inr i =>
      fin_cases i <;> simp_all [graphEdgeSubdivision3,graphEdgeSubdivision3Projection]
  | inr i =>
    cases v with
    | inl x =>
      fin_cases i <;> simp_all [graphEdgeSubdivision3,graphEdgeSubdivision3Projection]
    | inr j =>
      fin_cases i <;> fin_cases j
      · exact False.elim (h.1 rfl)
      · apply SimpleGraph.Adj.reachable
        rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff]
        exact ⟨hab,he.symm⟩
      · apply SimpleGraph.Adj.reachable
        rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff]
        exact ⟨hab.symm,fun hh => he (hh.symm.trans Sym2.eq_swap)⟩
      · exact False.elim (h.1 rfl)

theorem graphEdgeSubdivision3_old_delete_old_reachable_iff {A : Type*} (H : SimpleGraph A) {a b : A}
    (hab : H.Adj a b) (c d : A) (he : s(c,d)≠s(a,b)) (x y : A) :
    ((graphEdgeSubdivision3 H a b).deleteEdges {s(Sum.inl c,Sum.inl d)}).Reachable (.inl x) (.inl y) ↔
      (H.deleteEdges {s(c,d)}).Reachable x y := by
  constructor
  · exact graph_reachable_map_of_adj_reachable (graphEdgeSubdivision3Projection a b)
      (fun _ _ hxy => graphEdgeSubdivision3_projection_delete_old_edge H hab c d he hxy)
  · exact graph_reachable_map_of_adj_reachable Sum.inl
      (fun _ _ hxy => graphEdgeSubdivision3_lift_delete_old_edge H a b c d hxy)

theorem graphEdgeSubdivision3_old_isBridge_iff {A : Type*} (H : SimpleGraph A) {a b : A}
    (hab : H.Adj a b) (c d : A) (he : s(c,d)≠s(a,b)) :
    (graphEdgeSubdivision3 H a b).IsBridge s(Sum.inl c,Sum.inl d) ↔ H.IsBridge s(c,d) := by
  rw [SimpleGraph.isBridge_iff,SimpleGraph.isBridge_iff]
  exact not_congr (graphEdgeSubdivision3_old_delete_old_reachable_iff H hab c d he c d)

theorem graphEdgeSubdivision3_pathCut_injective {A : Type*} (a b : A) :
    Function.Injective (graphEdgeSubdivision3PathCut a b) := by
  intro c d h
  fin_cases c <;> fin_cases d <;> simp_all [graphEdgeSubdivision3PathCut]

private theorem subdivLeftRetained {A : Type*} (H : SimpleGraph A) (a b : A) (c : Fin 3) (hc : c≠0) :
    ((graphEdgeSubdivision3 H a b).deleteEdges {graphEdgeSubdivision3PathCut a b c}).Adj (.inl a) (.inr (0 : Fin 2)) := by
  rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff]
  refine ⟨graphEdgeSubdivision3_left_adj H a b,?_⟩
  intro h
  have hh : graphEdgeSubdivision3PathCut a b (0 : Fin 3)=graphEdgeSubdivision3PathCut a b c := by
    simpa [graphEdgeSubdivision3PathCut] using h
  exact hc ((graphEdgeSubdivision3_pathCut_injective a b hh).symm)

private theorem subdivMiddleRetained {A : Type*} (H : SimpleGraph A) (a b : A) (c : Fin 3) (hc : c≠1) :
    ((graphEdgeSubdivision3 H a b).deleteEdges {graphEdgeSubdivision3PathCut a b c}).Adj (.inr (0 : Fin 2)) (.inr (1 : Fin 2)) := by
  rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff]
  refine ⟨graphEdgeSubdivision3_middle_adj H a b,?_⟩
  intro h
  have hh : graphEdgeSubdivision3PathCut a b (1 : Fin 3)=graphEdgeSubdivision3PathCut a b c := by
    simpa [graphEdgeSubdivision3PathCut] using h
  exact hc ((graphEdgeSubdivision3_pathCut_injective a b hh).symm)

private theorem subdivRightRetained {A : Type*} (H : SimpleGraph A) (a b : A) (c : Fin 3) (hc : c≠2) :
    ((graphEdgeSubdivision3 H a b).deleteEdges {graphEdgeSubdivision3PathCut a b c}).Adj (.inr (1 : Fin 2)) (.inl b) := by
  rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff]
  refine ⟨graphEdgeSubdivision3_right_adj H a b,?_⟩
  intro h
  have hh : graphEdgeSubdivision3PathCut a b (2 : Fin 3)=graphEdgeSubdivision3PathCut a b c := by
    simpa [graphEdgeSubdivision3PathCut] using h
  exact hc ((graphEdgeSubdivision3_pathCut_injective a b hh).symm)

private theorem subdivProjectCutReach {A : Type*} (H : SimpleGraph A) (a b : A) (c : Fin 3)
    {u v : A ⊕ Fin 2}
    (h : ((graphEdgeSubdivision3 H a b).deleteEdges {graphEdgeSubdivision3PathCut a b c}).Reachable u v) :
    (H.deleteEdges {s(a,b)}).Reachable
      (graphEdgeSubdivision3CutProjection a b c u) (graphEdgeSubdivision3CutProjection a b c v) :=
  graph_reachable_map_of_adj_reachable _ (fun _ _ hxy => graphEdgeSubdivision3_cut_projection_edge H a b c hxy) h

/-- Each of the three new incidences is a bridge exactly when the old edge was. -/
theorem graphEdgeSubdivision3_path_isBridge_iff {A : Type*} (H : SimpleGraph A) (a b : A) (c : Fin 3) :
    (graphEdgeSubdivision3 H a b).IsBridge (graphEdgeSubdivision3PathCut a b c) ↔ H.IsBridge s(a,b) := by
  fin_cases c
  · change (¬((graphEdgeSubdivision3 H a b).deleteEdges {graphEdgeSubdivision3PathCut a b 0}).Reachable
      (.inl a) (.inr (0 : Fin 2))) ↔ ¬(H.deleteEdges {s(a,b)}).Reachable a b
    constructor
    · intro hn hr
      apply hn
      have hl := (graphEdgeSubdivision3_old_delete_path_reachable_iff H a b 0 a b).mpr hr
      exact hl.trans (((subdivMiddleRetained H a b 0 (by decide)).reachable.trans
        (subdivRightRetained H a b 0 (by decide)).reachable).symm)
    · intro hn hr
      apply hn
      simpa [graphEdgeSubdivision3CutProjection,graphEdgeSubdivision3Projection] using
        subdivProjectCutReach H a b 0 hr
  · change (¬((graphEdgeSubdivision3 H a b).deleteEdges {graphEdgeSubdivision3PathCut a b 1}).Reachable
      (.inr (0 : Fin 2)) (.inr (1 : Fin 2))) ↔ ¬(H.deleteEdges {s(a,b)}).Reachable a b
    constructor
    · intro hn hr
      apply hn
      have hl := (graphEdgeSubdivision3_old_delete_path_reachable_iff H a b 1 a b).mpr hr
      exact (subdivLeftRetained H a b 1 (by decide)).reachable.symm.trans
        (hl.trans (subdivRightRetained H a b 1 (by decide)).reachable.symm)
    · intro hn hr
      apply hn
      simpa [graphEdgeSubdivision3CutProjection,graphEdgeSubdivision3Projection] using
        subdivProjectCutReach H a b 1 hr
  · change (¬((graphEdgeSubdivision3 H a b).deleteEdges {graphEdgeSubdivision3PathCut a b 2}).Reachable
      (.inr (1 : Fin 2)) (.inl b)) ↔ ¬(H.deleteEdges {s(a,b)}).Reachable a b
    constructor
    · intro hn hr
      apply hn
      have hl := (graphEdgeSubdivision3_old_delete_path_reachable_iff H a b 2 a b).mpr hr
      exact ((subdivLeftRetained H a b 2 (by decide)).reachable.trans
        (subdivMiddleRetained H a b 2 (by decide)).reachable).symm.trans hl
    · intro hn hr
      apply hn
      simpa [graphEdgeSubdivision3CutProjection,graphEdgeSubdivision3Projection] using
        subdivProjectCutReach H a b 2 hr

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `edge_subdivision_degrees` -/

section

/-! # Exact original degrees under the actual three-edge subdivision -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {A : Type*} [Fintype A] (H : SimpleGraph A) {a b : A}

private theorem subdivNeighbors_a (hab : H.Adj a b) :
    (graphEdgeSubdivision3 H a b).neighborFinset (.inl a)=
      insert (.inr (0 : Fin 2)) ((H.neighborFinset a).erase b |>.image Sum.inl) := by
  ext v
  cases v with
  | inl y => simp [SimpleGraph.mem_neighborFinset,hab.ne,and_comm]
  | inr i => fin_cases i <;> simp [SimpleGraph.mem_neighborFinset,hab.ne]

private theorem subdivNeighbors_b (hab : H.Adj a b) :
    (graphEdgeSubdivision3 H a b).neighborFinset (.inl b)=
      insert (.inr (1 : Fin 2)) ((H.neighborFinset b).erase a |>.image Sum.inl) := by
  ext v
  cases v with
  | inl y => simp [SimpleGraph.mem_neighborFinset,hab.ne.symm,and_comm]
  | inr i => fin_cases i <;> simp [SimpleGraph.mem_neighborFinset,hab.ne.symm]

private theorem subdivNeighbors_other (v : A) (hva : v≠a) (hvb : v≠b) :
    (graphEdgeSubdivision3 H a b).neighborFinset (.inl v)=
      (H.neighborFinset v).image Sum.inl := by
  ext w
  cases w with
  | inl y => simp [SimpleGraph.mem_neighborFinset,hva,hvb]
  | inr i => fin_cases i <;> simp [SimpleGraph.mem_neighborFinset,hva,hvb]

/-- The endpoint loses one old incidence and gains one actual path incidence. -/
theorem graphEdgeSubdivision3_degree_old (hab : H.Adj a b) (v : A) :
    (graphEdgeSubdivision3 H a b).degree (.inl v)=H.degree v := by
  classical
  by_cases hva : v=a
  · subst v
    rw [SimpleGraph.degree,subdivNeighbors_a H hab]
    have hmem : b∈H.neighborFinset a := (SimpleGraph.mem_neighborFinset H a b).mpr hab
    have hpos : 0<(H.neighborFinset a).card := Finset.card_pos.mpr ⟨b,hmem⟩
    have hcard := Finset.card_erase_of_mem hmem
    rw [Finset.card_insert_of_notMem (by simp),Finset.card_image_of_injective _ Sum.inl_injective,hcard]
    change (H.neighborFinset a).card-1+1=(H.neighborFinset a).card
    omega
  · by_cases hvb : v=b
    · subst v
      rw [SimpleGraph.degree,subdivNeighbors_b H hab]
      have hmem : a∈H.neighborFinset b := (SimpleGraph.mem_neighborFinset H b a).mpr hab.symm
      have hpos : 0<(H.neighborFinset b).card := Finset.card_pos.mpr ⟨a,hmem⟩
      have hcard := Finset.card_erase_of_mem hmem
      rw [Finset.card_insert_of_notMem (by simp),Finset.card_image_of_injective _ Sum.inl_injective,hcard]
      change (H.neighborFinset b).card-1+1=(H.neighborFinset b).card
      omega
    · rw [SimpleGraph.degree,subdivNeighbors_other H v hva hvb,
        Finset.card_image_of_injective _ Sum.inl_injective]
      rfl

private theorem subdivNeighbors_zero :
    (graphEdgeSubdivision3 H a b).neighborFinset (.inr (0 : Fin 2))=
      {Sum.inl a,Sum.inr (1 : Fin 2)} := by
  ext v
  rw [SimpleGraph.mem_neighborFinset]
  cases v with
  | inl x => simp [graphEdgeSubdivision3]
  | inr i => fin_cases i <;> simp [graphEdgeSubdivision3]

private theorem subdivNeighbors_one :
    (graphEdgeSubdivision3 H a b).neighborFinset (.inr (1 : Fin 2))=
      {Sum.inl b,Sum.inr (0 : Fin 2)} := by
  ext v
  rw [SimpleGraph.mem_neighborFinset]
  cases v with
  | inl x => simp [graphEdgeSubdivision3]
  | inr i => fin_cases i <;> simp [graphEdgeSubdivision3]

/-- Each inserted vertex has precisely its two literal path neighbors. -/
theorem graphEdgeSubdivision3_degree_new (i : Fin 2) :
    (graphEdgeSubdivision3 H a b).degree (.inr i)=2 := by
  fin_cases i
  · change ((graphEdgeSubdivision3 H a b).neighborFinset (.inr (0 : Fin 2))).card=2
    rw [subdivNeighbors_zero H]
    simp
  · change ((graphEdgeSubdivision3 H a b).neighborFinset (.inr (1 : Fin 2))).card=2
    rw [subdivNeighbors_one H]
    simp

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `edge_subdivision_edge_fibers` -/

section

/-! # Actual physical edges of a three-incidence subdivision

The new graph has the retained old edges and exactly three path edges.
The collapse below is defined by this genuine edge equivalence; no
segment label or reconstruction hypothesis is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {A : Type*} (H : SimpleGraph A) {a b : A} (hab : H.Adj a b)

 def graphSubdivisionRetainedEdge
    (e : {e : H.edgeSet // e.val≠s(a,b)}) : (graphEdgeSubdivision3 H a b).edgeSet := by
  refine ⟨Sym2.map Sum.inl e.val.val,?_⟩
  obtain ⟨⟨x,y⟩,hxy⟩:=Sym2.mk_surjective e.val.val
  change s(x,y)=e.val.val at hxy
  rw [←hxy]
  change H.Adj x y ∧ s(x,y)≠s(a,b)
  exact ⟨by change s(x,y)∈H.edgeSet;rw [hxy];exact e.val.property,
    by rw [hxy];exact e.property⟩

 def graphSubdivisionPathEdge (i : Fin 3) : (graphEdgeSubdivision3 H a b).edgeSet :=
  ⟨graphEdgeSubdivision3PathCut a b i,by
    fin_cases i <;> simp [graphEdgeSubdivision3PathCut,graphEdgeSubdivision3,SimpleGraph.mem_edgeSet]⟩

 theorem graphSubdivisionRetainedEdge_injective :
    Function.Injective (graphSubdivisionRetainedEdge H (a:=a) (b:=b)) := by
  intro e f h
  apply Subtype.ext
  apply Subtype.ext
  exact Sym2.map.injective Sum.inl_injective (congrArg Subtype.val h)

 theorem graphSubdivisionPathEdge_injective :
    Function.Injective (graphSubdivisionPathEdge H (a:=a) (b:=b)) := by
  intro i j h
  have he:=congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;>
    simp_all [graphSubdivisionPathEdge,graphEdgeSubdivision3PathCut]

 theorem graphSubdivisionRetainedEdge_ne_path
    (e : {e : H.edgeSet // e.val≠s(a,b)}) (i : Fin 3) :
    graphSubdivisionRetainedEdge H e≠graphSubdivisionPathEdge H i := by
  intro he
  have h:=congrArg Subtype.val he
  obtain ⟨⟨x,y⟩,hxy⟩:=Sym2.mk_surjective e.val.val
  change s(x,y)=e.val.val at hxy
  change Sym2.map Sum.inl e.val.val=graphEdgeSubdivision3PathCut a b i at h
  rw [←hxy] at h
  fin_cases i <;> simp [graphEdgeSubdivision3PathCut] at h

 def graphSubdivisionEdgeDecode :
    {e : H.edgeSet // e.val≠s(a,b)} ⊕ Fin 3 → (graphEdgeSubdivision3 H a b).edgeSet :=
  Sum.elim (graphSubdivisionRetainedEdge H) (graphSubdivisionPathEdge H)

 theorem graphSubdivisionEdgeDecode_injective :
    Function.Injective (graphSubdivisionEdgeDecode H (a:=a) (b:=b)) := by
  intro e f h
  cases e with
  | inl e =>
    cases f with
    | inl f => exact congrArg Sum.inl (graphSubdivisionRetainedEdge_injective H h)
    | inr f => exact False.elim (graphSubdivisionRetainedEdge_ne_path H e f h)
  | inr e =>
    cases f with
    | inl f => exact False.elim (graphSubdivisionRetainedEdge_ne_path H f e h.symm)
    | inr f => exact congrArg Sum.inr (graphSubdivisionPathEdge_injective H h)

 theorem graphSubdivisionEdgeDecode_surjective :
    Function.Surjective (graphSubdivisionEdgeDecode H (a:=a) (b:=b)) := by
  intro e
  obtain ⟨⟨u,v⟩,huv⟩:=Sym2.mk_surjective e.val
  change s(u,v)=e.val at huv
  have h : (graphEdgeSubdivision3 H a b).Adj u v:=by
    change s(u,v)∈(graphEdgeSubdivision3 H a b).edgeSet
    rw [huv]
    exact e.property
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      refine ⟨Sum.inl ⟨⟨s(x,y),h.1⟩,h.2⟩,?_⟩
      exact Subtype.ext huv
    | inr i =>
      fin_cases i
      · change x=a at h
        subst x
        exact ⟨Sum.inr 0,Subtype.ext huv⟩
      · change x=b at h
        subst x
        exact ⟨Sum.inr 2,Subtype.ext (Sym2.eq_swap.trans huv)⟩
  | inr i =>
    cases v with
    | inl x =>
      fin_cases i
      · change x=a at h
        subst x
        exact ⟨Sum.inr 0,Subtype.ext (Sym2.eq_swap.trans huv)⟩
      · change x=b at h
        subst x
        exact ⟨Sum.inr 2,Subtype.ext huv⟩
    | inr j =>
      fin_cases i <;> fin_cases j
      · exact False.elim (h rfl)
      · exact ⟨Sum.inr 1,Subtype.ext huv⟩
      · exact ⟨Sum.inr 1,Subtype.ext (Sym2.eq_swap.trans huv)⟩
      · exact False.elim (h rfl)

 noncomputable def graphSubdivisionEdgeEquiv :
    {e : H.edgeSet // e.val≠s(a,b)} ⊕ Fin 3 ≃ (graphEdgeSubdivision3 H a b).edgeSet :=
  Equiv.ofBijective (graphSubdivisionEdgeDecode H)
    ⟨graphSubdivisionEdgeDecode_injective H,graphSubdivisionEdgeDecode_surjective H⟩

 def graphSubdivisionEncodedCollapse :
    {e : H.edgeSet // e.val≠s(a,b)} ⊕ Fin 3 → H.edgeSet :=
  Sum.elim Subtype.val (fun _=>⟨s(a,b),hab⟩)

 noncomputable def graphSubdivisionEdgeCollapse :
    (graphEdgeSubdivision3 H a b).edgeSet → H.edgeSet :=
  graphSubdivisionEncodedCollapse H hab ∘ (graphSubdivisionEdgeEquiv H).symm

 @[simp] theorem graphSubdivisionEdgeCollapse_retained
    (e : {e : H.edgeSet // e.val≠s(a,b)}) :
    graphSubdivisionEdgeCollapse H hab (graphSubdivisionRetainedEdge H e)=e.val := by
  change graphSubdivisionEncodedCollapse H hab
    ((graphSubdivisionEdgeEquiv H).symm (graphSubdivisionEdgeEquiv H (Sum.inl e)))=e.val
  rw [Equiv.symm_apply_apply]
  rfl

 @[simp] theorem graphSubdivisionEdgeCollapse_path (i : Fin 3) :
    graphSubdivisionEdgeCollapse H hab (graphSubdivisionPathEdge H i)=⟨s(a,b),hab⟩ := by
  change graphSubdivisionEncodedCollapse H hab
    ((graphSubdivisionEdgeEquiv H).symm (graphSubdivisionEdgeEquiv H (Sum.inr i)))=⟨s(a,b),hab⟩
  rw [Equiv.symm_apply_apply]
  rfl

 theorem graphSubdivisionEdgeCollapse_surjective :
    Function.Surjective (graphSubdivisionEdgeCollapse H hab) := by
  intro e
  by_cases he : e.val=s(a,b)
  · refine ⟨graphSubdivisionPathEdge H 0,?_⟩
    rw [graphSubdivisionEdgeCollapse_path]
    exact Subtype.ext he.symm
  · exact ⟨graphSubdivisionRetainedEdge H ⟨e,he⟩,graphSubdivisionEdgeCollapse_retained H hab _⟩

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `edge_subdivision_hull` -/

section

/-! # Protected bridge hull under an actual length-three subdivision

Only the original protected vertices are needed to recover the original hull.
The inserted vertices belong to this hull when both original edge endpoints do.
Consequently any additional protection of the inserted vertices is absorbed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

def graphEdgeSubdivision3OldProtection {A : Type*} (P : A → Prop) : A ⊕ Fin 2 → Prop
  | .inl v => P v
  | .inr _ => False

@[simp] theorem graphEdgeSubdivision3OldProtection_old {A : Type*} (P : A → Prop) (v : A) :
    graphEdgeSubdivision3OldProtection P (.inl v) ↔ P v := Iff.rfl

@[simp] theorem graphEdgeSubdivision3OldProtection_new {A : Type*} (P : A → Prop) (i : Fin 2) :
    ¬graphEdgeSubdivision3OldProtection P (.inr i) := id

/-- Every old vertex has exactly its old bridge-cut hull status. -/
theorem graphEdgeSubdivision3_hull_old_iff {A : Type*} (H : SimpleGraph A) {a b : A}
    (hab : H.Adj a b) (P : A → Prop) (v : A) :
    graphBridgeCutHull (graphEdgeSubdivision3 H a b)
        (graphEdgeSubdivision3OldProtection P) (.inl v) ↔ graphBridgeCutHull H P v := by
  constructor
  · intro hv x y hxy hbr
    by_cases he : s(x,y)=s(a,b)
    · have hbase : H.IsBridge s(a,b) := by simpa only [he] using hbr
      have hm := (graphEdgeSubdivision3_path_isBridge_iff H a b 1).mpr hbase
      obtain ⟨q,hq,hr⟩ := hv (.inr (0 : Fin 2)) (.inr (1 : Fin 2))
        (graphEdgeSubdivision3_middle_adj H a b) hm
      cases q with
      | inl q =>
        refine ⟨q,hq,?_⟩
        have hh := (graphEdgeSubdivision3_old_delete_path_reachable_iff H a b 1 v q).mp hr
        simpa only [he] using hh
      | inr i => exact False.elim hq
    · have hnew : (graphEdgeSubdivision3 H a b).Adj (.inl x) (.inl y) := ⟨hxy,he⟩
      have hbnew := (graphEdgeSubdivision3_old_isBridge_iff H hab x y he).mpr hbr
      obtain ⟨q,hq,hr⟩ := hv (.inl x) (.inl y) hnew hbnew
      cases q with
      | inl q =>
        exact ⟨q,hq,(graphEdgeSubdivision3_old_delete_old_reachable_iff H hab x y he v q).mp hr⟩
      | inr i => exact False.elim hq
  · intro hv x y hxy hbr
    rcases graphEdgeSubdivision3_edge_cases H a b hxy with
      ⟨c,d,hcd,hne,he⟩ | ⟨i,he⟩
    · rw [he] at hbr ⊢
      have hbcd := (graphEdgeSubdivision3_old_isBridge_iff H hab c d hne).mp hbr
      obtain ⟨q,hq,hr⟩ := hv c d hcd hbcd
      exact ⟨.inl q,hq,(graphEdgeSubdivision3_old_delete_old_reachable_iff H hab c d hne v q).mpr hr⟩
    · rw [he] at hbr ⊢
      have hbab := (graphEdgeSubdivision3_path_isBridge_iff H a b i).mp hbr
      obtain ⟨q,hq,hr⟩ := hv a b hab hbab
      exact ⟨.inl q,hq,(graphEdgeSubdivision3_old_delete_path_reachable_iff H a b i v q).mpr hr⟩

def graphEdgeSubdivision3Walk {A : Type*} (H : SimpleGraph A) (a b : A) :
    (graphEdgeSubdivision3 H a b).Walk (.inl a) (.inl b) :=
  .cons (graphEdgeSubdivision3_left_adj H a b)
    (.cons (graphEdgeSubdivision3_middle_adj H a b)
      (.cons (graphEdgeSubdivision3_right_adj H a b) .nil))

theorem graphEdgeSubdivision3Walk_isPath {A : Type*} (H : SimpleGraph A) {a b : A}
    (hab : H.Adj a b) : (graphEdgeSubdivision3Walk H a b).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  simp [graphEdgeSubdivision3Walk,hab.ne]

/-- Both inserted vertices are genuinely in the hull between the old endpoints. -/
theorem graphEdgeSubdivision3_hull_new {A : Type*} (H : SimpleGraph A) {a b : A}
    (hab : H.Adj a b) (P : A → Prop)
    (ha : graphBridgeCutHull H P a) (hb : graphBridgeCutHull H P b) (i : Fin 2) :
    graphBridgeCutHull (graphEdgeSubdivision3 H a b)
      (graphEdgeSubdivision3OldProtection P) (.inr i) := by
  apply graphBridgeCutHull_path_convex _ _
    ((graphEdgeSubdivision3_hull_old_iff H hab P a).mpr ha)
    ((graphEdgeSubdivision3_hull_old_iff H hab P b).mpr hb)
    (graphEdgeSubdivision3Walk H a b) (graphEdgeSubdivision3Walk_isPath H hab)
  fin_cases i <;> simp [graphEdgeSubdivision3Walk]

/-- Extra protection of either new vertex does not enlarge the actual hull. -/
theorem graphEdgeSubdivision3_hull_extra_protection_iff {A : Type*} (H : SimpleGraph A) {a b : A}
    (hab : H.Adj a b) (P : A → Prop) (Q : A ⊕ Fin 2 → Prop)
    (hQ : ∀v,Q (.inl v) ↔ P v)
    (ha : graphBridgeCutHull H P a) (hb : graphBridgeCutHull H P b) (v : A ⊕ Fin 2) :
    graphBridgeCutHull (graphEdgeSubdivision3 H a b) Q v ↔
      graphBridgeCutHull (graphEdgeSubdivision3 H a b) (graphEdgeSubdivision3OldProtection P) v := by
  constructor
  · apply graphBridgeCutHull_absorb
    intro u hu
    cases u with
    | inl u =>
      exact graphBridgeCutHull_of_mem (graphEdgeSubdivision3 H a b)
        (graphEdgeSubdivision3OldProtection P) (Sum.inl u) ((hQ u).mp hu)
    | inr i => exact graphEdgeSubdivision3_hull_new H hab P ha hb i
  · apply graphBridgeCutHull_mono
    intro u hu
    cases u with
    | inl u => exact (hQ u).mpr hu
    | inr i => exact False.elim hu

theorem graphEdgeSubdivision3_hull_old_extra_iff {A : Type*} (H : SimpleGraph A) {a b : A}
    (hab : H.Adj a b) (P : A → Prop) (Q : A ⊕ Fin 2 → Prop)
    (hQ : ∀v,Q (.inl v) ↔ P v)
    (ha : graphBridgeCutHull H P a) (hb : graphBridgeCutHull H P b) (v : A) :
    graphBridgeCutHull (graphEdgeSubdivision3 H a b) Q (.inl v) ↔ graphBridgeCutHull H P v :=
  (graphEdgeSubdivision3_hull_extra_protection_iff H hab P Q hQ ha hb (.inl v)).trans
    (graphEdgeSubdivision3_hull_old_iff H hab P v)

end EllipsoidFitting.Graph.CompressedLiftGram

end
