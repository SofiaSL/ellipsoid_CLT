import graph.vertical.root.pair.native.forest_family
import graph.vertical.root.pair.free.loop_identification
import graph.offdiag.gram.one_edge_loop
import graph.vertical.root.pair.closed
import graph.vertical.root.pair.pretrace.ghost_budget
import graph.vertical.root.pair.uncut.normal_root_gram_last

/-!
# Exact cut mark ledger

This module collects the following parts, each in its own section:

- `no_leading_loops`: A literal original one-edge loop is a genuine leading interval. Thus the checked complete native forest really excludes these loops from its no-leading residual, without imposing another reduction.
- `jacket_slot_count`: Exact original slot normalization of the root-pair jacket
- `exact_cut_mark_ledger`: The cut-mark charge remains literal in the normal-copy remainder
-/

/-! ## `no_leading_loops` -/

section

/-! A literal original one-edge loop is a genuine leading interval.
Thus the checked complete native forest really excludes these loops
from its no-leading residual, without imposing another reduction. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar

 def singleEdgeSite {l : B → ℕ} (b : B) (e : Fin (l b)) : LinearSite l:=
  ⟨b,⟨(e.castSucc,e.succ),by change e.val < e.val+1;omega⟩⟩

 omit [Fintype B] in
 theorem singleEdgeSite_length {l : B → ℕ} (b : B) (e : Fin (l b)) :
    (singleEdgeSite b e).length=1:=by
  change e.val+1-e.val=1
  omega

 omit [Fintype B] in
 theorem singleEdge_on_iff (τ : B → FramedShape) (k : B → Fin 3) {l : B → ℕ}
    (b : B) (e : Fin (l b)) (z : GlobalSlots (productDegree τ k l)) :
    On τ k (singleEdgeSite b e) z ↔
      ∃ u : Fin 2,factorCircle τ l z.1=Sum.inr (Sum.inr ⟨b,e,u⟩):=by
  constructor
  · intro h
    obtain ⟨a,u,ha,hs,ht⟩:=(on_iff τ k (singleEdgeSite b e) z).mp h
    have he : a=e:=by
      apply Fin.ext
      change e.val ≤ a.val at hs
      change a.val < e.val+1 at ht
      omega
    subst a
    subst z
    fin_cases u
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · refine ⟨0,?_⟩
      norm_num [gramSlot,factorCircle,singleEdgeSite,gramFactorCoordinate]
      rfl
    · refine ⟨1,?_⟩
      norm_num [gramSlot,factorCircle,singleEdgeSite,gramFactorCoordinate]
      rfl
  · rintro ⟨u,hu⟩
    have h:=gramPhysicalCircle_slots τ k l b e u z hu
    fin_cases u
    · rcases h with h|h
      · subst z
        exact (on_iff τ k (singleEdgeSite b e) _).mpr ⟨e,0,rfl,le_rfl,Nat.lt_succ_self _⟩
      · subst z
        exact (on_iff τ k (singleEdgeSite b e) _).mpr ⟨e,2,rfl,le_rfl,Nat.lt_succ_self _⟩
    · rcases h with h|h
      · subst z
        exact (on_iff τ k (singleEdgeSite b e) _).mpr ⟨e,1,rfl,le_rfl,Nat.lt_succ_self _⟩
      · subst z
        exact (on_iff τ k (singleEdgeSite b e) _).mpr ⟨e,3,rfl,le_rfl,Nat.lt_succ_self _⟩

 omit [Fintype B] in
 theorem singleEdge_closed_of_loopAt (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l)
    (b : B) (e : Fin (l b)) (h : loopAt τ k next X b e) :
    Closed τ k (singleEdgeSite b e) X.1:=by
  intro z
  apply (singleEdge_on_iff τ k b e _).mpr
  exact free_loop_edge_mate_closed τ k l next X.1 b e h _
    ((singleEdge_on_iff τ k b e _).mp ⟨z,rfl⟩)

private theorem one_edge_deficit {L : ℕ} (h : L=1) (g : GramWickPattern L) :
    gramDimensionDeficit g=0:=by
  cases h
  exact gramOnePattern_deficit g

 omit [Fintype B] in
 theorem loopAt_leading (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l)
    (b : B) (e : Fin (l b)) (h : loopAt τ k next X b e) :
    LeadingAt τ k next X.1 X.2 (singleEdgeSite b e):=
  ⟨singleEdge_closed_of_loopAt τ k next X b e h,
    one_edge_deficit (singleEdgeSite_length b e) _⟩

 omit [Fintype B] in
 theorem NoLeadingWord.no_loopAt (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l)
    (h : NoLeadingWord τ k next X) (b : B) (e : Fin (l b)) :
    ¬loopAt τ k next X b e:=fun he => h _ (loopAt_leading τ k next X b e he)

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `jacket_slot_count` -/

section

/-! # Exact original slot normalization of the root-pair jacket

There is exactly one absent source-circle fiber in each one-H₂ sector,
and none in the two-H₂ sector. This is the SAME coefficient power that
completes the original Gaussian degree, without replacing the matching.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport VerticalRootPairWick
variable {B : Type} [Fintype B]

 theorem sourceGhostFiber_card (τ : FramedShape) (k : Fin 3) :
    Nat.card {c : Fin (τ.interior+4) // sourceCircleGhost τ k c}=VerticalRootPairWick.coefficientPower k := by
  let : Subsingleton {c : Fin (τ.interior+4) // sourceCircleGhost τ k c} :=
    ⟨fun c d=>Subtype.ext (OuterTransfer.sourceCircleGhost_index_eq τ k c.val d.val c.property d.property)⟩
  by_cases hk : k=0
  · subst k
    let : IsEmpty {c : Fin (τ.interior+4) // sourceCircleGhost τ 0 c} :=
      ⟨fun c=>by have h := c.property; simp [sourceCircleGhost] at h⟩
    simp [VerticalRootPairWick.coefficientPower]
  · have hj : k=1 ∨ k=2 := by fin_cases k <;> simp_all
    have hc : Nonempty {c : Fin (τ.interior+4) // sourceCircleGhost τ k c} := by
      rcases hj with hj|hj
      · exact ⟨⟨1,Or.inl ⟨hj,by rfl⟩⟩⟩
      · exact ⟨⟨0,Or.inr ⟨hj,by rfl⟩⟩⟩
    let : Unique {c : Fin (τ.interior+4) // sourceCircleGhost τ k c} :=
      ⟨⟨Classical.choice hc⟩,fun _=>Subsingleton.elim _ _⟩
    rw [Nat.card_unique]
    simp [VerticalRootPairWick.coefficientPower,hk]

noncomputable def sourceGhostSigmaEquiv (τ : B→ FramedShape) (k : B→ Fin 3) :
    SourceGhost τ k ≃ Σb : B,{c : Fin ((τ b).interior+4) // sourceCircleGhost (τ b) (k b) c} where
  toFun c := ⟨c.val.1,⟨c.val.2,c.property⟩⟩
  invFun c := ⟨⟨c.1,c.2.val⟩,c.2.property⟩
  left_inv c := by rcases c with ⟨⟨b,c⟩,h⟩;rfl
  right_inv c := by rcases c with ⟨b,c,h⟩;rfl

 theorem sourceGhost_card_sum (τ : B→ FramedShape) (k : B→ Fin 3) :
    Nat.card (SourceGhost τ k)=∑b : B,VerticalRootPairWick.coefficientPower (k b) := by
  rw [Nat.card_congr (sourceGhostSigmaEquiv τ k),Nat.card_sigma]
  simp only [sourceGhostFiber_card]

 theorem originalSlot_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) :
    Nat.card (GlobalSlots (productDegree τ k l))=
      ∑b : B,∑f : VerticalRootPairGramWick.Factor (τ b) (l b),VerticalRootPairGramWick.degree (τ b) (k b) (l b) f := by
  calc
    _ = ∑f : ProductFactor τ l,Nat.card (Fin (productDegree τ k l f)) := Nat.card_sigma
    _ = _ := by simp only [Nat.card_fin];rw [Fintype.sum_sigma];rfl

 theorem originalSlot_card_add_ghosts (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) :
    Nat.card (GlobalSlots (productDegree τ k l))+2*Nat.card (SourceGhost τ k)=
      4*generatedClassEdgeCount τ l := by
  have hrows (b : B) (q : Fin (τ b).squares) :
      (∑c : Fin ((τ b).interior+2),(τ b).edge q c)=4 :=
    degreeFourRows_of_horizontalShape (hτ b) q q.isLt
  rw [originalSlot_card,sourceGhost_card_sum]
  calc
    _ = ∑b : B,((∑f : VerticalRootPairGramWick.Factor (τ b) (l b),
        VerticalRootPairGramWick.degree (τ b) (k b) (l b) f)+2*VerticalRootPairWick.coefficientPower (k b)) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
    _ = ∑b : B,4*((τ b).squares+2+l b) := by
      apply Finset.sum_congr rfl
      intro b _
      exact VerticalRootPairGramWick.total_degree_with_coefficient (τ b) (hrows b) (k b) (l b)
    _ = _ := by rw [←Finset.mul_sum];rfl

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `exact_cut_mark_ledger` -/

section

/-! # The cut-mark charge remains literal in the normal-copy remainder

Only actual nonzero-sector copies whose active mark crosses a row cut are
charged here. The exact partition preserves unspent cut-circle continuation
for genuine free endcaps; it does not replace the mark count prematurely by
the entire cut budget.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

 theorem activeMarkedPhysicalCircle_mem_charged_iff
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3) (P : RawPairing τ k l) (b : B) :
    activeMarkedPhysicalCircle τ l k b∈chargedH2PhysicalCircles τ l k P ↔
      HasCircleRowCut τ l k P
        (Quotient.mk (pretraceCircleSetoid τ k l P) (activeMarkedPhysicalCircle τ l k b)) := by
  simp only [chargedH2PhysicalCircles,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h=>h.2,fun h=>⟨activeMarkedPhysicalCircle_isH2 τ l k b,h⟩⟩

noncomputable def cutGhostMarkedCopies (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) : Finset B:=
  Finset.univ.filter (fun b=>k b≠0 ∧HasCircleRowCut τ l k P
    (Quotient.mk (pretraceCircleSetoid τ k l P) (activeMarkedPhysicalCircle τ l k b)))

 theorem cutGhost_add_uncutGhost_exact
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3) (P : RawPairing τ k l) :
    (cutGhostMarkedCopies τ l k P).card+(uncutGhostCopies τ l k P).card=
      (Finset.univ.filter (fun b : B=>k b≠0)).card := by
  let G:=Finset.univ.filter (fun b : B=>k b≠0)
  let p (b : B):=HasCircleRowCut τ l k P
    (Quotient.mk (pretraceCircleSetoid τ k l P) (activeMarkedPhysicalCircle τ l k b))
  have hc : G.filter p=cutGhostMarkedCopies τ l k P:=by
    ext b
    simp only [G,p,cutGhostMarkedCopies,Finset.mem_filter,Finset.mem_univ,true_and]
  have hu : G.filter (fun b=>¬p b)=uncutGhostCopies τ l k P:=by
    ext b
    simp only [G,p,uncutGhostCopies,Finset.mem_filter,Finset.mem_univ,true_and,
      activeMarkedPhysicalCircle_mem_charged_iff]
  rw [←hc,←hu]
  exact Finset.card_filter_add_card_filter_not p

 theorem ghostCopies_card_le_exact_mark_row_uncut_charge
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (hmin : ∀R : Quotient (generatedRowSetoid τ k l W.val),
      2≤(quotientPhysicalSupport (generatedRowSetoid τ k l W.val) R).card) :
    (Finset.univ.filter (fun b : B=>k b≠0)).card≤
      (cutGhostMarkedCopies τ l k W.val).card+(normalUncutGhostCopies τ l k W.val).card+
        2*generatedRowContinuationCost τ k l W.val+uncutCircleContinuationCost τ l k W.val := by
  have he:=cutGhost_add_uncutGhost_exact τ l k W.val
  have hr:=uncutGhostCopies_card_le_row_circle_charge_add_normal τ k l S C A D i j W hshape hanchor hmin
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
