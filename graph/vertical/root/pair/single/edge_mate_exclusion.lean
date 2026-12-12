import graph.vertical.root.pair.free.loop_identification
import graph.vertical.root.pair.full_no_leading_domain
import graph.multi.walk.gap_no_leading
import graph.stationary.source_leading_interval_hereditary

/-!
# Edge mate exclusion

This module collects the following parts, each in its own section:

- `circle_loop`: One singleton physical Gram-circle already forces a sample loop
- `circle_mate_converse`: A literal Gram endpoint mate closes its genuine generated circle
- `edge_mate_exclusion`: A genuine self-contained one-edge Gram matching is a closed literal length-one interval. Original structural properness makes that interval leading, so the actual complete no-leading residual excludes
-/

/-! ## `circle_loop` -/

section

/-! # One singleton physical Gram-circle already forces a sample loop

Only the specified coordinate port is assumed singleton. The opposite
coordinate may belong to a larger generated class; no whole-edge erasure
or factorization follows from this per-port statement.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]

section Fixed
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (P : RawPairing τ k l) (b : B) (e : Fin (l b)) (u : Fin 2)
  (hs : ∀ x : PhysicalCircle τ l,
    (generatedCircleSetoid τ k l next P).r x (Sum.inr (Sum.inr ⟨b,e,u⟩)) →
      x=Sum.inr (Sum.inr ⟨b,e,u⟩))

include hs

 omit [Fintype B] in
 theorem gram_singleton_circle_left_mate :
    P.val (freeOutgoingSlot τ k l b e u)=gramEdgeRightSlot τ k l b e u := by
  have hc:=generatedCircleSetoid_mate τ k l next P (freeOutgoingSlot τ k l b e u)
  rw [freeOutgoingSlot_circle] at hc
  rcases gramPhysicalCircle_slots τ k l b e u _ (hs _ hc) with hm|hm
  · exact False.elim (P.property.2 _ (congrArg
      (fun z : GlobalSlots (productDegree τ k l) => z.1) hm))
  · exact hm

 omit [Fintype B] in
 theorem gram_singleton_circle_right_mate :
    P.val (gramEdgeRightSlot τ k l b e u)=freeOutgoingSlot τ k l b e u := by
  have h:=P.property.1 (freeOutgoingSlot τ k l b e u)
  rw [gram_singleton_circle_left_mate τ k l next P b e u hs] at h
  exact h

 omit [Fintype B] in
 theorem gram_singleton_circle_endpoint_rows_related :
    (generatedRowSetoid τ k l P).r (Sum.inr ⟨b,e.castSucc⟩) (Sum.inr ⟨b,e.succ⟩) := by
  have h:=generatedRowSetoid_mate τ k l P (freeOutgoingSlot τ k l b e u)
  rw [gram_singleton_circle_left_mate τ k l next P b e u hs,
    gramEdgeRightSlot_row,freeOutgoingSlot_row] at h
  exact (generatedRowSetoid τ k l P).symm h

 theorem gram_singleton_circle_not_protected :
    Quotient.mk (generatedCircleSetoid τ k l next P) (Sum.inr (Sum.inr ⟨b,e,u⟩))∉
      protectedGeneratedCircles τ k l next P := by
  intro h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨⟨c,v⟩,_,hc⟩:=Finset.mem_image.mp h
    have hh:=hs (Sum.inl ⟨c,v⟩) (Quotient.exact hc)
    cases hh
  · obtain ⟨⟨c,v⟩,_,hc⟩:=Finset.mem_image.mp h
    have hh:=hs (Sum.inr (Sum.inl (c,v))) (Quotient.exact hc)
    cases hh
end Fixed

 omit [Fintype B] in
 theorem gram_singleton_circle_support_of_card_one
    (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
    (P : RawPairing τ k l) (b : B) (e : Fin (l b)) (u : Fin 2)
    (hc : Nat.card {x : PhysicalCircle τ l //
      (generatedCircleSetoid τ k l next P).r x (Sum.inr (Sum.inr ⟨b,e,u⟩))}=1)
    (x : PhysicalCircle τ l)
    (hx : (generatedCircleSetoid τ k l next P).r x (Sum.inr (Sum.inr ⟨b,e,u⟩))) :
    x=Sum.inr (Sum.inr ⟨b,e,u⟩) := by
  let a : {x : PhysicalCircle τ l //
    (generatedCircleSetoid τ k l next P).r x (Sum.inr (Sum.inr ⟨b,e,u⟩))} :=
      ⟨Sum.inr (Sum.inr ⟨b,e,u⟩),(generatedCircleSetoid τ k l next P).refl _⟩
  exact congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp hc).1.elim ⟨x,hx⟩ a)

 omit [Fintype B] in
 theorem gram_singleton_circle_mate_of_card_one
    (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
    (P : RawPairing τ k l) (b : B) (e : Fin (l b)) (u : Fin 2)
    (hc : Nat.card {x : PhysicalCircle τ l //
      (generatedCircleSetoid τ k l next P).r x (Sum.inr (Sum.inr ⟨b,e,u⟩))}=1) :
    P.val (freeOutgoingSlot τ k l b e u)=gramEdgeRightSlot τ k l b e u :=
  gram_singleton_circle_left_mate τ k l next P b e u
    (gram_singleton_circle_support_of_card_one τ k l next P b e u hc)

 omit [Fintype B] in
 theorem gram_singleton_circle_endpoint_rows_related_of_card_one
    (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
    (P : RawPairing τ k l) (b : B) (e : Fin (l b)) (u : Fin 2)
    (hc : Nat.card {x : PhysicalCircle τ l //
      (generatedCircleSetoid τ k l next P).r x (Sum.inr (Sum.inr ⟨b,e,u⟩))}=1) :
    (generatedRowSetoid τ k l P).r (Sum.inr ⟨b,e.castSucc⟩) (Sum.inr ⟨b,e.succ⟩) :=
  gram_singleton_circle_endpoint_rows_related τ k l next P b e u
    (gram_singleton_circle_support_of_card_one τ k l next P b e u hc)

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `circle_mate_converse` -/

section

/-! # A literal Gram endpoint mate closes its genuine generated circle

The two original slots exhaust this physical circle. The actual mate
therefore closes it before and after every outer trace join. This is the
converse needed to detect a true loop ear from angular commutation.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]

 omit [Fintype B] in
 theorem gram_circle_singleton_of_endpoint_mate
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B) (P : RawPairing τ k l)
    (b : B) (e : Fin (l b)) (u : Fin 2)
    (hm : P.val (freeOutgoingSlot τ k l b e u)=gramEdgeRightSlot τ k l b e u)
    (x : PhysicalCircle τ l)
    (hx : (generatedCircleSetoid τ k l next P).r x (Sum.inr (Sum.inr ⟨b,e,u⟩))) :
    x=Sum.inr (Sum.inr ⟨b,e,u⟩):=by
  let c : PhysicalCircle τ l:=Sum.inr (Sum.inr ⟨b,e,u⟩)
  have hclosed (z : GlobalSlots (productDegree τ k l)) (hz : factorCircle τ l z.1=c) :
      factorCircle τ l (P.val z).1=c:=by
    rcases gramPhysicalCircle_slots τ k l b e u z hz with hz|hz
    · rw [hz,hm,gramEdgeRightSlot_circle]
    · rw [hz,←hm,P.property.1,freeOutgoingSlot_circle]
  have hle : generatedCircleSetoid τ k l next P≤ Setoid.ker (fun a : PhysicalCircle τ l=>a=c):=by
    apply Setoid.eqvGen_le
    intro a d h
    cases h with
    | mate z=>
      change (factorCircle τ l (P.val z).1=c)=(factorCircle τ l z.1=c)
      apply propext
      constructor
      · intro h
        have hh:=hclosed (P.val z) h
        simpa only [P.property.1] using hh
      · exact hclosed z
    | trace d=>
      change (Sum.inr (Sum.inl (d,1))=c)=(Sum.inr (Sum.inl (next d,0))=c)
      simp [c]
  have h:=hle hx
  change (x=c)=(c=c) at h
  simpa only [eq_self_iff_true,eq_iff_iff,iff_true] using h

 omit [Fintype B] in
 theorem gram_circle_singleton_iff_endpoint_mate
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B) (P : RawPairing τ k l)
    (b : B) (e : Fin (l b)) (u : Fin 2) :
    (∀x : PhysicalCircle τ l,(generatedCircleSetoid τ k l next P).r x
      (Sum.inr (Sum.inr ⟨b,e,u⟩))→ x=Sum.inr (Sum.inr ⟨b,e,u⟩))↔
      P.val (freeOutgoingSlot τ k l b e u)=gramEdgeRightSlot τ k l b e u:=by
  constructor
  · exact gram_singleton_circle_left_mate τ k l next P b e u
  · exact gram_circle_singleton_of_endpoint_mate τ k l next P b e u

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `edge_mate_exclusion` -/

section

/-! A genuine self-contained one-edge Gram matching is a closed literal
length-one interval. Original structural properness makes that interval
leading, so the actual complete no-leading residual excludes it. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite CompressedLiftGram StationaryGramSource.LeadingInterval
variable {F I : Type} [Fintype I]

 def singleEdgeLocalSlot {n : ℕ} (e : Fin n) (u t : Fin 2) :
    GramWickSlot (singleEdgeSite e).length :=
  ⟨(⟨0, by rw [singleEdgeSite_length]; omega⟩,
    ⟨u.val + 2 * t.val, by have hu := u.isLt; have ht := t.isLt; omega⟩), 0⟩

 theorem singleEdgeLocalSlot_cover {n : ℕ} (e : Fin n)
    (z : GramWickSlot (singleEdgeSite e).length) :
    ∃ u t : Fin 2, z = singleEdgeLocalSlot e u t := by
  rcases z with ⟨⟨j, v⟩, q⟩
  have hj : j.val = 0 := by
    have h : j.val < 1 := lt_of_lt_of_eq j.isLt (singleEdgeSite_length e)
    omega
  let u : Fin 2 := ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩
  let t : Fin 2 := ⟨v.val / 2, by have h := v.isLt; omega⟩
  refine ⟨u, t, ?_⟩
  have hf : (j, v) = (singleEdgeLocalSlot e u t).1 := by
    apply Prod.ext
    · exact Fin.ext hj
    · apply Fin.ext
      change v.val = v.val % 2 + 2 * (v.val / 2)
      omega
  exact Sigma.ext hf (heq_of_eq (Subsingleton.elim _ _))

 omit [Fintype I] in
 theorem singleEdgeLocalSlot_eval (r : F → ℕ) (l : I → ℕ) (a : Edge l) (u t : Fin 2) :
    OpenClean.intervalSlot r l a.1 (singleEdgeSite a.2) (singleEdgeLocalSlot a.2 u t) =
      gramSlot r l a u t := by
  rfl

 omit [Fintype I] in
 theorem singleEdge_closed_of_selfmates (r : F → ℕ) (l : I → ℕ) (P : RawPairing r l) (a : Edge l)
    (hm : ∀ u t : Fin 2, P.val (gramSlot r l a u t) = gramSlot r l a u t.rev) :
    Closed (OpenClean.retainedDegree r l a.1) (singleEdgeSite a.2) (OpenClean.selfRaw r l a.1 P) := by
  apply (OpenClean.self_closed_iff r l a.1 P (singleEdgeSite a.2)).mpr
  intro z
  obtain ⟨u, t, rfl⟩ := singleEdgeLocalSlot_cover a.2 z
  refine ⟨singleEdgeLocalSlot a.2 u t.rev, ?_⟩
  rw [singleEdgeLocalSlot_eval, singleEdgeLocalSlot_eval, hm]
end EllipsoidFitting.Graph.MultiWalkSource

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource
variable {B : Type} [Fintype B]

 theorem allNoLeading_no_self_gram_edge (σ : B → FramedShape) (κ : B → Fin 3)
    (L : B ⊕ B → ℕ) (next : B → B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (hs : StructurallyAdmissibleAt σ κ L next P)
    (hn : AllNoLeading (retainedDegree σ κ) L P) (a : MultiWalkSource.Edge L)
    (hm : ∀ u t : Fin 2, P.val (gramSlot (retainedDegree σ κ) L a u t) =
      gramSlot (retainedDegree σ κ) L a u t.rev) : False := by
  have hc := singleEdge_closed_of_selfmates (retainedDegree σ κ) L P a hm
  have hp := selfGramProper_of_structurallyAdmissible σ κ L a.1 next P hs
  have hl := StationaryGramSource.LeadingInterval.singleEdge_leading_of_closed
    (OpenClean.retainedDegree (retainedDegree σ κ) L a.1)
    (OpenCircles.retainedFactorCircle σ L a.1) (OpenCircles.retainedTrace σ L a.1 next)
    a.2 (OpenClean.selfRaw (retainedDegree σ κ) L a.1 P) hp hc
  exact ((noLeadingWalk_iff (retainedDegree σ κ) L P a.1
    (OpenCircles.retainedFactorCircle σ L a.1) (OpenCircles.retainedTrace σ L a.1 next) hp).mp
      (hn a.1)) _ hl
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
