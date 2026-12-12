import graph.graph.edge_subdivision
import graph.tree.wedge
import graph.offdiag.gram.physical_edge_segment_relation

/-!
# Marked edge singleton segment

This module collects the following parts, each in its own section:

- `edge_subdivision_protected_core`: Actual protected vertices and cores under a nonloop edge subdivision
- `edge_subdivision_induced`: Exact induced core subdivision, with original degree preservation
- `marked_edge_singleton_segment`: A physical incidence with two marked ends is a singleton segment
-/

/-! ## `edge_subdivision_protected_core` -/

section

/-! # Actual protected vertices and cores under a nonloop edge subdivision -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem graphEdgeSubdivision3_nonbridge_incident_old_iff {A : Type*} (H : SimpleGraph A) {a b : A}
    (hab : H.Adj a b) (v : A) :
    (∃w,(graphEdgeSubdivision3 H a b).Adj (.inl v) w ∧
      ¬(graphEdgeSubdivision3 H a b).IsBridge s(.inl v,w)) ↔
      ∃w,H.Adj v w ∧ ¬H.IsBridge s(v,w) := by
  constructor
  · rintro ⟨w,hw,hnb⟩
    cases w with
    | inl w =>
      exact ⟨w,hw.1,fun hb => hnb ((graphEdgeSubdivision3_old_isBridge_iff H hab v w hw.2).mpr hb)⟩
    | inr i =>
      fin_cases i
      · change v=a at hw
        subst v
        refine ⟨b,hab,fun hb => hnb ?_⟩
        exact (graphEdgeSubdivision3_path_isBridge_iff H a b 0).mpr hb
      · change v=b at hw
        subst v
        refine ⟨a,hab.symm,?_⟩
        intro hb
        have hba : H.IsBridge s(a,b) := by simpa only [Sym2.eq_swap] using hb
        have hn := (graphEdgeSubdivision3_path_isBridge_iff H a b 2).mpr hba
        apply hnb
        have he : (s(Sum.inl b,Sum.inr (1 : Fin 2)) : Sym2 (A ⊕ Fin 2))=
            graphEdgeSubdivision3PathCut a b 2 := Sym2.eq_swap
        change (graphEdgeSubdivision3 H a b).IsBridge s(Sum.inl b,Sum.inr (1 : Fin 2))
        rwa [he]
  · rintro ⟨w,hw,hnb⟩
    by_cases he : s(v,w)=s(a,b)
    · rcases Sym2.eq_iff.mp he with ⟨hva,hwb⟩ | ⟨hvb,hwa⟩
      · refine ⟨.inr (0 : Fin 2),?_,?_⟩
        · simpa only [hva] using graphEdgeSubdivision3_left_adj H a b
        · intro hb
          apply hnb
          rw [he]
          apply (graphEdgeSubdivision3_path_isBridge_iff H a b 0).mp
          change (graphEdgeSubdivision3 H a b).IsBridge s(Sum.inl a,Sum.inr (0 : Fin 2))
          simpa only [hva] using hb
      · refine ⟨.inr (1 : Fin 2),?_,?_⟩
        · simpa only [hvb] using (graphEdgeSubdivision3_right_adj H a b).symm
        · intro hb
          apply hnb
          rw [he]
          apply (graphEdgeSubdivision3_path_isBridge_iff H a b 2).mp
          change (graphEdgeSubdivision3 H a b).IsBridge s(Sum.inr (1 : Fin 2),Sum.inl b)
          rw [Sym2.eq_swap]
          simpa only [hvb] using hb
    · exact ⟨.inl w,⟨hw,he⟩,fun hb => hnb ((graphEdgeSubdivision3_old_isBridge_iff H hab v w he).mp hb)⟩

/-- Old protection is preserved even when the two new vertices are additionally dirty. -/
theorem graphEdgeSubdivision3_protected_old_iff {A : Type*} (H : SimpleGraph A) {a b : A}
    (hab : H.Adj a b) (D : A → Prop) (E : A ⊕ Fin 2 → Prop)
    (hD : ∀v,E (.inl v) ↔ D v) (v : A) :
    graphProtectedVertex (graphEdgeSubdivision3 H a b) E (.inl v) ↔ graphProtectedVertex H D v := by
  unfold graphProtectedVertex
  rw [hD,graphEdgeSubdivision3_nonbridge_incident_old_iff H hab v]

/-- Literal protected cores preserve every old vertex and include both new vertices.
No restriction on the new dirty flags is needed. -/
theorem graphEdgeSubdivision3_protectedCore_old_iff {A : Type*} (H : SimpleGraph A) {a b : A}
    (hab : H.Adj a b) (D : A → Prop) (E : A ⊕ Fin 2 → Prop)
    (hD : ∀v,E (.inl v) ↔ D v)
    (ha : graphBridgeCutHull H (graphProtectedVertex H D) a)
    (hb : graphBridgeCutHull H (graphProtectedVertex H D) b) (v : A) :
    graphBridgeCutHull (graphEdgeSubdivision3 H a b)
      (graphProtectedVertex (graphEdgeSubdivision3 H a b) E) (.inl v) ↔
      graphBridgeCutHull H (graphProtectedVertex H D) v :=
  graphEdgeSubdivision3_hull_old_extra_iff H hab (graphProtectedVertex H D)
    (graphProtectedVertex (graphEdgeSubdivision3 H a b) E)
    (graphEdgeSubdivision3_protected_old_iff H hab D E hD) ha hb v

theorem graphEdgeSubdivision3_protectedCore_new {A : Type*} (H : SimpleGraph A) {a b : A}
    (hab : H.Adj a b) (D : A → Prop) (E : A ⊕ Fin 2 → Prop)
    (hD : ∀v,E (.inl v) ↔ D v)
    (ha : graphBridgeCutHull H (graphProtectedVertex H D) a)
    (hb : graphBridgeCutHull H (graphProtectedVertex H D) b) (i : Fin 2) :
    graphBridgeCutHull (graphEdgeSubdivision3 H a b)
      (graphProtectedVertex (graphEdgeSubdivision3 H a b) E) (.inr i) := by
  apply (graphEdgeSubdivision3_hull_extra_protection_iff H hab (graphProtectedVertex H D)
    (graphProtectedVertex (graphEdgeSubdivision3 H a b) E)
    (graphEdgeSubdivision3_protected_old_iff H hab D E hD) ha hb (.inr i)).mpr
  exact graphEdgeSubdivision3_hull_new H hab (graphProtectedVertex H D) ha hb i

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `edge_subdivision_induced` -/

section

/-! # Exact induced core subdivision, with original degree preservation -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {A : Type*} (H : SimpleGraph A) (K : A → Prop) (L : A ⊕ Fin 2 → Prop)
variable (hOld : ∀u,L (.inl u) ↔ K u) (hNew : ∀i,L (.inr i))
variable {a b : A} (ha : K a) (hb : K b)

noncomputable def graphEdgeSubdivision3InducedVertexEquiv :
    ({u : A // K u} ⊕ Fin 2) ≃ {v : A ⊕ Fin 2 // L v} where
  toFun := fun v => match v with
    | .inl u => ⟨.inl u.val,(hOld u.val).mpr u.property⟩
    | .inr i => ⟨.inr i,hNew i⟩
  invFun := fun v => match v.val,v.property with
    | .inl u,hu => .inl ⟨u,(hOld u).mp hu⟩
    | .inr i,_ => .inr i
  left_inv := by intro v; cases v <;> rfl
  right_inv := by intro v; rcases v with ⟨v,hv⟩; cases v <;> rfl

/-- Taking an induced subgraph containing both inserted vertices commutes with
this literal subdivision whenever its old vertex membership is exact. -/
noncomputable def graphEdgeSubdivision3InducedIso :
    graphEdgeSubdivision3 (H.induce {u | K u}) ⟨a,ha⟩ ⟨b,hb⟩ ≃g
      (graphEdgeSubdivision3 H a b).induce {v | L v} where
  toEquiv := graphEdgeSubdivision3InducedVertexEquiv K L hOld hNew
  map_rel_iff' := by
    intro x y
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        change (H.Adj x.val y.val ∧ s(x.val,y.val)≠s(a,b)) ↔
          (H.Adj x.val y.val ∧ (s(x,y) : Sym2 {u : A // K u})≠s(⟨a,ha⟩,⟨b,hb⟩))
        have he : (s(x,y) : Sym2 {u : A // K u})=s(⟨a,ha⟩,⟨b,hb⟩) ↔
            s(x.val,y.val)=s(a,b) := by
          simp only [Sym2.eq_iff,Subtype.ext_iff]
        exact and_congr_right (fun _ => not_congr he.symm)
      | inr i =>
        fin_cases i <;>
          simp [graphEdgeSubdivision3,graphEdgeSubdivision3InducedVertexEquiv,Subtype.ext_iff]
    | inr i =>
      cases y with
      | inl y =>
        fin_cases i <;>
          simp [graphEdgeSubdivision3,graphEdgeSubdivision3InducedVertexEquiv,Subtype.ext_iff]
      | inr j => rfl

end

/-- Finite degrees transport under the actual graph isomorphism. -/
theorem graphIso_degree_eq {A B : Type*} [Fintype A] [Fintype B]
    {G : SimpleGraph A} {H : SimpleGraph B} (f : G ≃g H) (v : A) : H.degree (f v)=G.degree v := by
  exact f.degree_eq v

section
variable {A : Type*} [Fintype A] (H : SimpleGraph A) {a b : A} (hab : H.Adj a b)
variable (D : A → Prop) (E : A ⊕ Fin 2 → Prop) (hD : ∀v,E (.inl v) ↔ D v)
variable (ha : (graphBridgeCutHull H (graphProtectedVertex H D)) a) (hb : (graphBridgeCutHull H (graphProtectedVertex H D)) b)
include hab hD ha hb

/-- The new protected core is precisely a three-edge subdivision of the old core. -/
noncomputable def graphEdgeSubdivision3ProtectedCoreIso :
    graphEdgeSubdivision3 (H.induce {v | (graphBridgeCutHull H (graphProtectedVertex H D)) v}) ⟨a,ha⟩ ⟨b,hb⟩ ≃g
      (graphEdgeSubdivision3 H a b).induce {v | (graphBridgeCutHull (graphEdgeSubdivision3 H a b) (graphProtectedVertex (graphEdgeSubdivision3 H a b) E)) v} :=
  graphEdgeSubdivision3InducedIso H (graphBridgeCutHull H (graphProtectedVertex H D)) (graphBridgeCutHull (graphEdgeSubdivision3 H a b) (graphProtectedVertex (graphEdgeSubdivision3 H a b) E))
    (graphEdgeSubdivision3_protectedCore_old_iff H hab D E hD ha hb)
    (graphEdgeSubdivision3_protectedCore_new H hab D E hD ha hb) ha hb

theorem graphEdgeSubdivision3_protectedCore_degree_old (v : {u : A // (graphBridgeCutHull H (graphProtectedVertex H D)) u}) :
    ((graphEdgeSubdivision3 H a b).induce {u | (graphBridgeCutHull (graphEdgeSubdivision3 H a b) (graphProtectedVertex (graphEdgeSubdivision3 H a b) E)) u}).degree
      (graphEdgeSubdivision3ProtectedCoreIso H hab D E hD ha hb (.inl v))=
      (H.induce {u | (graphBridgeCutHull H (graphProtectedVertex H D)) u}).degree v := by
  classical
  exact ((graphEdgeSubdivision3ProtectedCoreIso H hab D E hD ha hb).degree_eq (.inl v)).trans
    (graphEdgeSubdivision3_degree_old (H.induce {u | (graphBridgeCutHull H (graphProtectedVertex H D)) u})
      (a:=⟨a,ha⟩) (b:=⟨b,hb⟩) hab v)

theorem graphEdgeSubdivision3_protectedCore_degree_new (i : Fin 2) :
    ((graphEdgeSubdivision3 H a b).induce {u | (graphBridgeCutHull (graphEdgeSubdivision3 H a b) (graphProtectedVertex (graphEdgeSubdivision3 H a b) E)) u}).degree
      (graphEdgeSubdivision3ProtectedCoreIso H hab D E hD ha hb (.inr i))=2 := by
  classical
  exact ((graphEdgeSubdivision3ProtectedCoreIso H hab D E hD ha hb).degree_eq (.inr i)).trans
    (graphEdgeSubdivision3_degree_new (H.induce {u | (graphBridgeCutHull H (graphProtectedVertex H D)) u}) i)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `marked_edge_singleton_segment` -/

section

/-! # A physical incidence with two marked ends is a singleton segment

Every original turn at either endpoint is forbidden by the actual marks.
The statement applies to physical incidences, including a dirty-loop
block/sample incidence, without an assumed simple path decomposition.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {X : Type*} (H : SimpleGraph X) (M : X→ Prop) (e : H.edgeSet)
variable (he : ∀x,x∈e.val→ M x)

include he in
theorem graphMarkedEdgeSetoid_singleton (f : H.edgeSet)
    (h : (graphMarkedEdgeSetoid H M).r e f) : e=f := by
  let K : Setoid H.edgeSet:=Setoid.ker (fun a : H.edgeSet=>a=e)
  have hk : graphMarkedEdgeSetoid H M ≤ K:=by
    apply Setoid.eqvGen_le
    intro a b hab
    obtain ⟨x,hx,ha,hb⟩:=hab
    change (a=e)=(b=e)
    apply propext
    constructor
    · intro hae
      subst a
      exact False.elim (hx (he x ha))
    · intro hbe
      subst b
      exact False.elim (hx (he x hb))
  have hp : (e=e)=(f=e):=hk h
  exact (Eq.mp hp rfl).symm

include he in
noncomputable def graphMarkedEdgeSegmentSingletonEquiv :
    {f : H.edgeSet // Quotient.mk (graphMarkedEdgeSetoid H M) f=
      Quotient.mk (graphMarkedEdgeSetoid H M) e} ≃ (PUnit : Type) where
  toFun _:=PUnit.unit
  invFun _:=⟨e,rfl⟩
  left_inv f:=by
    apply Subtype.ext
    exact (graphMarkedEdgeSetoid_singleton H M e he f.val
      ((graphMarkedEdgeSetoid H M).iseqv.symm (Quotient.exact f.property)))
  right_inv u:=by cases u;rfl

include he in
theorem graphMarkedEdgeSegmentSingleton_card :
    Nat.card {f : H.edgeSet // Quotient.mk (graphMarkedEdgeSetoid H M) f=
      Quotient.mk (graphMarkedEdgeSetoid H M) e}=1 := by
  rw [Nat.card_congr (graphMarkedEdgeSegmentSingletonEquiv H M e he)]
  exact Nat.card_unique

end

/-- The true original dart component has exactly one physical incidence
when both ends of that actual incidence are attachments. -/
theorem gramIntrinsicPhysicalSegment_card_one_of_marked {k : ℕ}
    (p : GramWickPattern k) (e : GramIntrinsicCorePhysicalEdge p)
    (he : ∀x : GramIntrinsicCoreVertex p,x∈e.val→ x∈gramIntrinsicCoreAttachments p) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge p (gramIntrinsicCorePhysicalEdgeSegment p e))=1 := by
  let E : GramIntrinsicSegmentPhysicalEdge p (gramIntrinsicCorePhysicalEdgeSegment p e) ≃
      {f : GramIntrinsicCorePhysicalEdge p //
        Quotient.mk (graphMarkedEdgeSetoid (gramIntrinsicCoreGraph p)
          (fun x=>x∈gramIntrinsicCoreAttachments p)) f=
        Quotient.mk (graphMarkedEdgeSetoid (gramIntrinsicCoreGraph p)
          (fun x=>x∈gramIntrinsicCoreAttachments p)) e}:=
    Equiv.subtypeEquiv (Equiv.refl _) (fun f=>
      ⟨fun h=>Quotient.sound ((gramIntrinsicCorePhysicalEdgeSegment_relation_iff p f e).mpr h),
        fun h=>(gramIntrinsicCorePhysicalEdgeSegment_relation_iff p f e).mp (Quotient.exact h)⟩)
  rw [Nat.card_congr E]
  exact graphMarkedEdgeSegmentSingleton_card (gramIntrinsicCoreGraph p)
    (fun x=>x∈gramIntrinsicCoreAttachments p) e he

end EllipsoidFitting.Graph.CompressedLiftGram

end
