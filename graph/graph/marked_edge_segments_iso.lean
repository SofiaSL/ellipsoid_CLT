import graph.graph.edge_subdivision
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Marked edge segments iso

This module collects the following parts, each in its own section:

- `edge_subdivision_marked_segments`: True marked physical-edge components under subdivision
- `edge_subdivision_edge_mass`: Exact physical-edge mass of each true subdivided segment
- `marked_edge_segments_iso`: Marked physical-edge segments respect genuine graph isomorphisms
-/

/-! ## `edge_subdivision_marked_segments` -/

section

/-! # True marked physical-edge components under subdivision

Turns are allowed exactly at unmarked vertices. The two new subdivision
vertices are unmarked. The actual edge collapse and lift preserve the
whole generated segment relation, including a component which returns to
the same marked vertex.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 def GraphMarkedEdgeStep {A : Type*} (H : SimpleGraph A) (M : A → Prop)
    (e f : H.edgeSet) : Prop := ∃x,¬M x ∧ x∈e.val ∧ x∈f.val

 def graphMarkedEdgeSetoid {A : Type*} (H : SimpleGraph A) (M : A → Prop) :
    Setoid H.edgeSet:=Relation.EqvGen.setoid (GraphMarkedEdgeStep H M)

 def graphSubdivisionMarks {A : Type*} (M : A → Prop) : A ⊕ Fin 2 → Prop:=
  Sum.elim M (fun _=>False)

section
variable {A : Type*} (H : SimpleGraph A) {a b : A} (hab : H.Adj a b) (M : A → Prop)
local notation "G" => graphEdgeSubdivision3 H a b
local notation "N" => graphSubdivisionMarks M
local notation "E" => graphSubdivisionEdgeEquiv H (a:=a) (b:=b)
local notation "collapse" => graphSubdivisionEdgeCollapse H hab
local notation "R" => graphMarkedEdgeSetoid G N

 theorem graphSubdivisionEdgeCollapse_old_mem (e : (G).edgeSet) (x : A)
    (hx : Sum.inl x∈e.val) : x∈(collapse e).val := by
  obtain ⟨u,rfl⟩:=(E).surjective e
  cases u with
  | inl u =>
    change Sum.inl x∈Sym2.map Sum.inl u.val.val at hx
    change x∈(collapse (graphSubdivisionRetainedEdge H u)).val
    rw [graphSubdivisionEdgeCollapse_retained]
    obtain ⟨y,hy,hxy⟩:=Sym2.mem_map.mp hx
    cases Sum.inl.inj hxy
    exact hy
  | inr i =>
    change Sum.inl x∈graphEdgeSubdivision3PathCut a b i at hx
    change x∈(collapse (graphSubdivisionPathEdge H i)).val
    rw [graphSubdivisionEdgeCollapse_path]
    fin_cases i <;>
      simp_all [
        graphEdgeSubdivision3PathCut,Sym2.mem_iff]

 theorem graphSubdivisionEdgeCollapse_fresh_mem (e : (G).edgeSet) (i : Fin 2)
    (hi : Sum.inr i∈e.val) : collapse e=⟨s(a,b),hab⟩ := by
  obtain ⟨u,rfl⟩:=(E).surjective e
  cases u with
  | inl u =>
    change Sum.inr i∈Sym2.map Sum.inl u.val.val at hi
    obtain ⟨y,_,hy⟩:=Sym2.mem_map.mp hi
    cases hy
  | inr j => exact graphSubdivisionEdgeCollapse_path H hab j

 theorem graphSubdivisionEdgeCollapse_preserves_segments :
    R ≤ Setoid.comap collapse (graphMarkedEdgeSetoid H M) := by
  apply Setoid.eqvGen_le
  intro e f h
  obtain ⟨x,hx,he,hf⟩:=h
  cases x with
  | inl x => exact Relation.EqvGen.rel _ _ ⟨x,hx,
      graphSubdivisionEdgeCollapse_old_mem H hab e x he,
      graphSubdivisionEdgeCollapse_old_mem H hab f x hf⟩
  | inr i =>
    have hh : collapse e=collapse f:=(graphSubdivisionEdgeCollapse_fresh_mem H hab e i he).trans
      (graphSubdivisionEdgeCollapse_fresh_mem H hab f i hf).symm
    change (graphMarkedEdgeSetoid H M).r (collapse e) (collapse f)
    rw [hh]

 theorem graphSubdivisionPathEdge_same_segment (i j : Fin 3) :
    (R).r (graphSubdivisionPathEdge H i) (graphSubdivisionPathEdge H j) := by
  have h01 : (R).r (graphSubdivisionPathEdge H 0) (graphSubdivisionPathEdge H 1):=
    Relation.EqvGen.rel _ _ ⟨Sum.inr (0 : Fin 2),by simp [graphSubdivisionMarks],
      by simp [graphSubdivisionPathEdge,graphEdgeSubdivision3PathCut],
      by simp [graphSubdivisionPathEdge,graphEdgeSubdivision3PathCut]⟩
  have h12 : (R).r (graphSubdivisionPathEdge H 1) (graphSubdivisionPathEdge H 2):=
    Relation.EqvGen.rel _ _ ⟨Sum.inr (1 : Fin 2),by simp [graphSubdivisionMarks],
      by simp [graphSubdivisionPathEdge,graphEdgeSubdivision3PathCut],
      by simp [graphSubdivisionPathEdge,graphEdgeSubdivision3PathCut]⟩
  fin_cases i <;> fin_cases j
  · exact .refl _
  · exact h01
  · exact (Relation.EqvGen.trans _ _ _ h01 h12)
  · exact h01.symm
  · exact .refl _
  · exact h12
  · exact ((Relation.EqvGen.trans _ _ _ h01 h12)).symm
  · exact h12.symm
  · exact .refl _

 theorem graphSubdivisionEdgeCollapse_fiber_same_segment (e f : (G).edgeSet)
    (h : collapse e=collapse f) : (R).r e f := by
  obtain ⟨u,rfl⟩:=(E).surjective e
  obtain ⟨v,rfl⟩:=(E).surjective f
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      change collapse (graphSubdivisionRetainedEdge H u)=collapse (graphSubdivisionRetainedEdge H v) at h
      rw [graphSubdivisionEdgeCollapse_retained,graphSubdivisionEdgeCollapse_retained] at h
      have huv : u=v:=Subtype.ext h
      rw [huv]
    | inr j =>
      change collapse (graphSubdivisionRetainedEdge H u)=collapse (graphSubdivisionPathEdge H j) at h
      rw [graphSubdivisionEdgeCollapse_retained,graphSubdivisionEdgeCollapse_path] at h
      exact False.elim (u.property (congrArg Subtype.val h))
  | inr i =>
    cases v with
    | inl v =>
      change collapse (graphSubdivisionPathEdge H i)=collapse (graphSubdivisionRetainedEdge H v) at h
      rw [graphSubdivisionEdgeCollapse_path,graphSubdivisionEdgeCollapse_retained] at h
      exact False.elim (v.property (congrArg Subtype.val h.symm))
    | inr j => exact graphSubdivisionPathEdge_same_segment H M i j

 noncomputable def graphSubdivisionEdgeLift (e : H.edgeSet) : (G).edgeSet :=
  if he : e.val=s(a,b) then graphSubdivisionPathEdge H 0
    else graphSubdivisionRetainedEdge H ⟨e,he⟩

 @[simp] theorem graphSubdivisionEdgeCollapse_lift (e : H.edgeSet) :
    collapse (graphSubdivisionEdgeLift H e)=e := by
  unfold graphSubdivisionEdgeLift
  split_ifs with he
  · rw [graphSubdivisionEdgeCollapse_path]
    exact Subtype.ext he.symm
  · exact graphSubdivisionEdgeCollapse_retained H hab _

 theorem graphSubdivisionEdgeLift_collapse (e : (G).edgeSet) :
    (R).r (graphSubdivisionEdgeLift H (collapse e)) e:=
  graphSubdivisionEdgeCollapse_fiber_same_segment H hab M _ _ (graphSubdivisionEdgeCollapse_lift H hab _)

 theorem exists_graphSubdivisionEdge_preimage_at_vertex (e : H.edgeSet) (x : A)
    (hx : x∈e.val) : ∃f : (G).edgeSet,collapse f=e ∧ Sum.inl x∈f.val := by
  by_cases he : e.val=s(a,b)
  · rw [he,Sym2.mem_iff] at hx
    rcases hx with rfl|rfl
    · refine ⟨graphSubdivisionPathEdge H 0,?_,?_⟩
      · rw [graphSubdivisionEdgeCollapse_path]
        exact Subtype.ext he.symm
      · simp [graphSubdivisionPathEdge,graphEdgeSubdivision3PathCut]
    · refine ⟨graphSubdivisionPathEdge H 2,?_,?_⟩
      · rw [graphSubdivisionEdgeCollapse_path]
        exact Subtype.ext he.symm
      · simp [graphSubdivisionPathEdge,graphEdgeSubdivision3PathCut]
  · refine ⟨graphSubdivisionRetainedEdge H ⟨e,he⟩,
      graphSubdivisionEdgeCollapse_retained H hab _,?_⟩
    exact Sym2.mem_map.mpr ⟨x,hx,rfl⟩

 include hab in
 theorem graphSubdivisionEdgeLift_preserves_segments :
    graphMarkedEdgeSetoid H M ≤ Setoid.comap (graphSubdivisionEdgeLift H) R := by
  apply Setoid.eqvGen_le
  intro e f h
  obtain ⟨x,hx,he,hf⟩:=h
  obtain ⟨u,hu,hux⟩:=exists_graphSubdivisionEdge_preimage_at_vertex H hab e x he
  obtain ⟨v,hv,hvx⟩:=exists_graphSubdivisionEdge_preimage_at_vertex H hab f x hf
  have h1 : (R).r (graphSubdivisionEdgeLift H e) u:=
    graphSubdivisionEdgeCollapse_fiber_same_segment H hab M _ _
      ((graphSubdivisionEdgeCollapse_lift H hab e).trans hu.symm)
  have h2 : (R).r u v:=Relation.EqvGen.rel _ _ ⟨Sum.inl x,hx,hux,hvx⟩
  have h3 : (R).r v (graphSubdivisionEdgeLift H f):=
    graphSubdivisionEdgeCollapse_fiber_same_segment H hab M _ _
      (hv.trans (graphSubdivisionEdgeCollapse_lift H hab f).symm)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 h2) h3

 theorem graphSubdivisionEdgeCollapse_segment_iff (e f : (G).edgeSet) :
    (R).r e f ↔ (graphMarkedEdgeSetoid H M).r (collapse e) (collapse f) := by
  constructor
  · intro h
    exact graphSubdivisionEdgeCollapse_preserves_segments H hab M h
  · intro h
    exact Relation.EqvGen.trans _ _ _
      ((R).iseqv.symm (graphSubdivisionEdgeLift_collapse H hab M e))
      (Relation.EqvGen.trans _ _ _ (graphSubdivisionEdgeLift_preserves_segments H hab M h)
        (graphSubdivisionEdgeLift_collapse H hab M f))

 noncomputable def graphSubdivisionMarkedSegmentEquiv :
    Quotient R ≃ Quotient (graphMarkedEdgeSetoid H M) where
  toFun:=Quotient.map collapse (graphSubdivisionEdgeCollapse_preserves_segments H hab M)
  invFun:=Quotient.map (graphSubdivisionEdgeLift H) (graphSubdivisionEdgeLift_preserves_segments H hab M)
  left_inv:=by
    intro e
    induction e using Quotient.inductionOn with
    | h e => exact Quotient.sound (graphSubdivisionEdgeLift_collapse H hab M e)
  right_inv:=by
    intro e
    induction e using Quotient.inductionOn with
    | h e => exact congrArg (Quotient.mk (graphMarkedEdgeSetoid H M)) (graphSubdivisionEdgeCollapse_lift H hab e)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `edge_subdivision_edge_mass` -/

section

/-! # Exact physical-edge mass of each true subdivided segment

An arbitrary old-edge weight gains exactly two copies of the replaced
edge. Applied to a genuine segment indicator, this gives the selected
component length increment and leaves every other component unchanged.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {A : Type*} [Fintype A] (H : SimpleGraph A) {a b : A} (hab : H.Adj a b)
local notation "G" => graphEdgeSubdivision3 H a b
local notation "e0" => (Subtype.mk s(a,b) hab : H.edgeSet)

 theorem graphSubdivisionEdgeCollapse_sum (f : H.edgeSet → ℕ) :
    (∑e : (G).edgeSet,f (graphSubdivisionEdgeCollapse H hab e))=
      (∑e : H.edgeSet,f e)+2*f e0 := by
  have he (e : H.edgeSet) : e.val≠s(a,b) ↔ e≠e0:=by
    constructor
    · intro h he
      exact h (congrArg Subtype.val he)
    · intro h he
      exact h (Subtype.ext he)
  have hret : (∑e : {e : H.edgeSet // e.val≠s(a,b)},f e.val)=
      ∑e∈(Finset.univ.erase e0),f e := by
    symm
    exact Finset.sum_subtype _ (by intro e;simp only [Finset.mem_erase,Finset.mem_univ,and_true];exact (he e).symm) f
  have hold:=Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ e0)
  calc
    _=∑u : {e : H.edgeSet // e.val≠s(a,b)} ⊕ Fin 3,
      f (graphSubdivisionEdgeCollapse H hab (graphSubdivisionEdgeEquiv H u)):=
        ((graphSubdivisionEdgeEquiv H).sum_comp
          (fun e=>f (graphSubdivisionEdgeCollapse H hab e))).symm
    _=(∑e : {e : H.edgeSet // e.val≠s(a,b)},f e.val)+3*f e0:=by
      rw [Fintype.sum_sum_type]
      change (∑e : {e : H.edgeSet // e.val≠s(a,b)},
        f (graphSubdivisionEdgeCollapse H hab (graphSubdivisionRetainedEdge H e)))+
        (∑i : Fin 3,f (graphSubdivisionEdgeCollapse H hab (graphSubdivisionPathEdge H i)))=_
      simp only [graphSubdivisionEdgeCollapse_retained,graphSubdivisionEdgeCollapse_path,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    _=_:=by
      rw [hret]
      calc
        _=((∑e∈(Finset.univ.erase e0),f e)+f e0)+2*f e0:=by omega
        _=_:=congrArg (fun t : ℕ=>t+2*f e0) hold

 theorem graphSubdivisionEdgeCollapse_label_fiber_card {L : Type*} (label : H.edgeSet → L) (C : L) :
    Nat.card {e : (G).edgeSet // label (graphSubdivisionEdgeCollapse H hab e)=C}=
      Nat.card {e : H.edgeSet // label e=C}+if label e0=C then 2 else 0 := by
  have h:=graphSubdivisionEdgeCollapse_sum H hab (fun e=>if label e=C then 1 else 0)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,
    mul_ite,mul_one,mul_zero,Nat.cast_id] using h

 theorem graphSubdivision_marked_segment_physical_card (M : A → Prop)
    (C : Quotient (graphMarkedEdgeSetoid H M)) :
    Nat.card {e : (G).edgeSet //
      Quotient.mk (graphMarkedEdgeSetoid H M) (graphSubdivisionEdgeCollapse H hab e)=C}=
      Nat.card {e : H.edgeSet // Quotient.mk (graphMarkedEdgeSetoid H M) e=C}+
        if Quotient.mk (graphMarkedEdgeSetoid H M) e0=C then 2 else 0 := by
  have h:=graphSubdivisionEdgeCollapse_sum H hab
    (fun e=>if Quotient.mk (graphMarkedEdgeSetoid H M) e=C then 1 else 0)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,
    mul_ite,mul_one,mul_zero,Nat.cast_id] using h

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `marked_edge_segments_iso` -/

section

/-! # Marked physical-edge segments respect genuine graph isomorphisms -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {A B : Type*} {H : SimpleGraph A} {G : SimpleGraph B} (f : H ≃g G)
    (M : A → Prop) (N : B → Prop) (hM : ∀x,M x ↔ N (f x))

 include hM in
 theorem graphMarkedEdgeIso_preserves_segments :
    graphMarkedEdgeSetoid H M ≤ Setoid.comap f.mapEdgeSet (graphMarkedEdgeSetoid G N) := by
  apply Setoid.eqvGen_le
  intro e t h
  obtain ⟨x,hx,he,ht⟩:=h
  exact Relation.EqvGen.rel _ _ ⟨f x,(hM x).not.mp hx,
    Sym2.mem_map.mpr ⟨x,he,rfl⟩,Sym2.mem_map.mpr ⟨x,ht,rfl⟩⟩

 include hM in
 theorem graphMarkedEdgeIso_segment_iff (e t : H.edgeSet) :
    (graphMarkedEdgeSetoid G N).r (f.mapEdgeSet e) (f.mapEdgeSet t) ↔
      (graphMarkedEdgeSetoid H M).r e t := by
  constructor
  · intro h
    have hinv : ∀y,N y ↔ M (f.symm y):=by
      intro y
      simpa only [RelIso.apply_symm_apply] using (hM (f.symm y)).symm
    have hh:=graphMarkedEdgeIso_preserves_segments f.symm N M hinv h
    change (graphMarkedEdgeSetoid H M).r
      (f.mapEdgeSet.symm (f.mapEdgeSet e)) (f.mapEdgeSet.symm (f.mapEdgeSet t)) at hh
    simpa only [Equiv.symm_apply_apply] using hh
  · intro h
    exact graphMarkedEdgeIso_preserves_segments f M N hM h

 noncomputable def graphMarkedEdgeSegmentIso :
    Quotient (graphMarkedEdgeSetoid H M) ≃ Quotient (graphMarkedEdgeSetoid G N) where
  toFun:=Quotient.map f.mapEdgeSet (graphMarkedEdgeIso_preserves_segments f M N hM)
  invFun:=Quotient.map f.mapEdgeSet.symm (fun _ _ h=>by
    apply (graphMarkedEdgeIso_segment_iff f M N hM _ _).mp
    simpa only [Equiv.apply_symm_apply] using h)
  left_inv:=by
    intro C
    induction C using Quotient.inductionOn with
    | h e => exact congrArg (Quotient.mk _) (f.mapEdgeSet.symm_apply_apply e)
  right_inv:=by
    intro C
    induction C using Quotient.inductionOn with
    | h e => exact congrArg (Quotient.mk _) (f.mapEdgeSet.apply_symm_apply e)

 @[simp] theorem graphMarkedEdgeSegmentIso_mk (e : H.edgeSet) :
    graphMarkedEdgeSegmentIso f M N hM (Quotient.mk _ e)=Quotient.mk _ (f.mapEdgeSet e):=rfl

 noncomputable def graphMarkedEdgeSegmentIsoFiber
    (C : Quotient (graphMarkedEdgeSetoid H M)) :
    {e : H.edgeSet // Quotient.mk (graphMarkedEdgeSetoid H M) e=C} ≃
      {e : G.edgeSet // Quotient.mk (graphMarkedEdgeSetoid G N) e=
        graphMarkedEdgeSegmentIso f M N hM C}:=
  Equiv.subtypeEquiv f.mapEdgeSet (fun e=>by
    rw [←graphMarkedEdgeSegmentIso_mk f M N hM]
    exact (graphMarkedEdgeSegmentIso f M N hM).injective.eq_iff.symm)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
