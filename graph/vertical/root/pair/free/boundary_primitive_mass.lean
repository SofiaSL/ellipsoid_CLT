import graph.vertical.root.pair.free.boundary_label_coordinates
import graph.vertical.root.pair.generated.label_equiv
import graph.vertical.root.pair.free.ear
import graph.vertical.root.pair.free.squeeze_word

/-!
# Boundary primitive mass

This module collects the following parts, each in its own section:

- `boundary_label_family`: The exact fixed-orientation singleton sample-label family
- `boundary_numeric_erasure`: The genuine shorter numerical word after initial singleton erasure
- `boundary_deficit`: The genuine initial singleton squeeze preserves the signed deficit
- `boundary_numeric_family`: The genuine fixed-orientation numerical singleton family
- `boundary_word_erasure`: Actual initial singleton deletion at an arbitrary original word length
- `boundary_primitive_equiv`: Full independent primitive for an actual initial-row singleton
- `boundary_primitive_mass`: Literal metadata and finite mass of the full singleton primitive
-/

/-! ## `boundary_label_family` -/

section

/-! # The exact fixed-orientation singleton sample-label family

The shorter word retains all source constraints and all coordinate labels.
Only the fresh generated sample class receives an arbitrary additional
label. Numerical coincidences with any unrelated class remain allowed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {d m : ℕ}
namespace FreeBoundary
section Fixed
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
  (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

private theorem rowQuotient_symm_source (c : B) (a : Fin ((τ c).squares+1)) :
    (rowQuotientEquiv τ k l b π P).symm (Sum.inl (generatedSourceRowClass τ k l P c a))=
      generatedSourceRowClass τ k (FreeLoop.growLength l b) (rawInsert τ k l b π P) c a := by
  have h:=(rowQuotientEquiv τ k l b π P).symm_apply_apply
    (generatedSourceRowClass τ k (FreeLoop.growLength l b) (rawInsert τ k l b π P) c a)
  rw [rowQuotient_source] at h
  exact h

omit [Fintype B] in
private theorem circleQuotient_symm_source (c : B) (a : Fin ((τ c).interior+4)) :
    (circleQuotientEquiv τ k l next b π P).symm (generatedSourceCircleClass τ k l next P c a)=
      generatedSourceCircleClass τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) c a := by
  have h:=(circleQuotientEquiv τ k l next b π P).symm_apply_apply
    (generatedSourceCircleClass τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) c a)
  rw [circleQuotient_source] at h
  exact h

omit [Fintype B] in
private theorem circleQuotient_symm_outer (c : B) (u : Fin 2) :
    (circleQuotientEquiv τ k l next b π P).symm (Quotient.mk _ (Sum.inr (Sum.inl (c,u))))=
      Quotient.mk _ (Sum.inr (Sum.inl (c,u))) := by
  have h:=(circleQuotientEquiv τ k l next b π P).symm_apply_apply
    (Quotient.mk _ (Sum.inr (Sum.inl (c,u))))
  rw [circleQuotient_outer] at h
  exact h

omit [Fintype B] in
private theorem circleQuotient_symm_retained (c : B) (e : Fin (l c)) (u : Fin 2) :
    (circleQuotientEquiv τ k l next b π P).symm (generatedGramClass τ k l next P c e u)=
      generatedGramClass τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P)
        c (FreeLoop.retainedEdge l b 0 c e) u := by
  have h:=(circleQuotientEquiv τ k l next b π P).symm_apply_apply
    (generatedGramClass τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P)
      c (FreeLoop.retainedEdge l b 0 c e) u)
  rw [circleQuotient_retained] at h
  exact h

noncomputable def lowerGeneratedLabels
    (X : GeneratedClassLabels τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) d m) :
    GeneratedClassLabels τ k l next P d m where
  row R:=X.row ((rowQuotientEquiv τ k l b π P).symm (Sum.inl R))
  circle C:=X.circle ((circleQuotientEquiv τ k l next b π P).symm C)
  sourceRow_injective:=by
    intro c a v h
    apply X.sourceRow_injective c
    simpa only [rowQuotient_symm_source] using h
  sourceCircle_injective:=by
    intro c a v h
    apply X.sourceCircle_injective c
    simpa only [circleQuotient_symm_source] using h
  outer_distinct:=by
    intro c
    simpa only [circleQuotient_symm_outer] using X.outer_distinct c
  gram_distinct:=by
    intro c e
    change X.circle ((circleQuotientEquiv τ k l next b π P).symm (generatedGramClass τ k l next P c e 0))≠
      X.circle ((circleQuotientEquiv τ k l next b π P).symm (generatedGramClass τ k l next P c e 1))
    rw [circleQuotient_symm_retained,circleQuotient_symm_retained]
    exact X.gram_distinct c (FreeLoop.retainedEdge l b 0 c e)

noncomputable def freshSampleLabel
    (X : GeneratedClassLabels τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) d m) : Fin m :=
  X.row ((rowQuotientEquiv τ k l b π P).symm (Sum.inr (0 : Fin 1)))

omit [Fintype B] in
private theorem outerLabel_injective (Y : GeneratedClassLabels τ k l next P d m)
    (c : B) : Function.Injective (fun u : Fin 2=>Y.circle (Quotient.mk _ (.inr (.inl (c,u))))) :=by
  intro u v hh
  fin_cases u <;> fin_cases v
  · rfl
  · exact False.elim (Y.outer_distinct c hh)
  · exact False.elim (Y.outer_distinct c hh.symm)
  · rfl

noncomputable def insertGeneratedLabels (Y : GeneratedClassLabels τ k l next P d m) (x : Fin m) :
    GeneratedClassLabels τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) d m where
  row R:=Sum.elim Y.row (fun _=>x) (rowQuotientEquiv τ k l b π P R)
  circle C:=Y.circle (circleQuotientEquiv τ k l next b π P C)
  sourceRow_injective:=by
    intro c a v h
    change Sum.elim Y.row (fun _=>x)
      (rowQuotientEquiv τ k l b π P (generatedSourceRowClass τ k (FreeLoop.growLength l b)
        (rawInsert τ k l b π P) c a))=
      Sum.elim Y.row (fun _=>x)
      (rowQuotientEquiv τ k l b π P (generatedSourceRowClass τ k (FreeLoop.growLength l b)
        (rawInsert τ k l b π P) c v)) at h
    rw [rowQuotient_source,rowQuotient_source] at h
    exact Y.sourceRow_injective c h
  sourceCircle_injective:=by
    intro c a v h
    change Y.circle (circleQuotientEquiv τ k l next b π P
      (generatedSourceCircleClass τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) c a))=
      Y.circle (circleQuotientEquiv τ k l next b π P
      (generatedSourceCircleClass τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) c v)) at h
    rw [circleQuotient_source,circleQuotient_source] at h
    exact Y.sourceCircle_injective c h
  outer_distinct:=by
    intro c
    change Y.circle (circleQuotientEquiv τ k l next b π P (Quotient.mk _ (Sum.inr (Sum.inl (c,0)))))≠
      Y.circle (circleQuotientEquiv τ k l next b π P (Quotient.mk _ (Sum.inr (Sum.inl (c,1)))))
    rw [circleQuotient_outer,circleQuotient_outer]
    exact Y.outer_distinct c
  gram_distinct:=by
    intro c e
    change Y.circle (circleQuotientEquiv τ k l next b π P
      (generatedGramClass τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) c e 0))≠
      Y.circle (circleQuotientEquiv τ k l next b π P
      (generatedGramClass τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) c e 1))
    rcases gramEdge_old_or_new l b c e with ⟨v,rfl⟩|⟨hc,he⟩
    · rw [circleQuotient_retained,circleQuotient_retained]
      exact Y.gram_distinct c v
    · subst c
      change e=firstEdge l b at he
      subst e
      rw [circleQuotient_new,circleQuotient_new]
      intro h
      have hh:=π.symm.injective (outerLabel_injective τ k l next P Y b h)
      have hn : (0 : Fin 2)≠1:=by decide
      exact hn hh

 theorem lowerGeneratedLabels_insert (Y : GeneratedClassLabels τ k l next P d m) (x : Fin m) :
    lowerGeneratedLabels τ k l next b π P (insertGeneratedLabels τ k l next b π P Y x)=Y := by
  apply GeneratedClassLabels.ext
  · funext R
    change Sum.elim Y.row (fun _=>x)
      (rowQuotientEquiv τ k l b π P ((rowQuotientEquiv τ k l b π P).symm (Sum.inl R)))=Y.row R
    rw [Equiv.apply_symm_apply]
    rfl
  · funext C
    change Y.circle (circleQuotientEquiv τ k l next b π P
      ((circleQuotientEquiv τ k l next b π P).symm C))=Y.circle C
    rw [Equiv.apply_symm_apply]

 theorem freshSampleLabel_insert (Y : GeneratedClassLabels τ k l next P d m) (x : Fin m) :
    freshSampleLabel τ k l next b π P (insertGeneratedLabels τ k l next b π P Y x)=x := by
  change Sum.elim Y.row (fun _=>x)
    (rowQuotientEquiv τ k l b π P ((rowQuotientEquiv τ k l b π P).symm (Sum.inr (0 : Fin 1))))=x
  rw [Equiv.apply_symm_apply]
  rfl

 theorem insertGeneratedLabels_lower
    (X : GeneratedClassLabels τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) d m) :
    insertGeneratedLabels τ k l next b π P (lowerGeneratedLabels τ k l next b π P X)
      (freshSampleLabel τ k l next b π P X)=X := by
  apply GeneratedClassLabels.ext
  · funext R
    change Sum.elim (fun R=>X.row ((rowQuotientEquiv τ k l b π P).symm (Sum.inl R)))
      (fun _=>X.row ((rowQuotientEquiv τ k l b π P).symm (Sum.inr (0 : Fin 1))))
        (rowQuotientEquiv τ k l b π P R)=X.row R
    cases h : rowQuotientEquiv τ k l b π P R with
    | inl r => exact congrArg X.row (by rw [←h,Equiv.symm_apply_apply])
    | inr u =>
      have hu : u=(0 : Fin 1):=Subsingleton.elim _ _
      subst u
      exact congrArg X.row (by rw [←h,Equiv.symm_apply_apply])
  · funext C
    change X.circle ((circleQuotientEquiv τ k l next b π P).symm
      (circleQuotientEquiv τ k l next b π P C))=X.circle C
    rw [Equiv.symm_apply_apply]

noncomputable def generatedLabelFamilyEquiv :
    GeneratedClassLabels τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) d m ≃
      GeneratedClassLabels τ k l next P d m × Fin m where
  toFun X:=(lowerGeneratedLabels τ k l next b π P X,freshSampleLabel τ k l next b π P X)
  invFun Y:=insertGeneratedLabels τ k l next b π P Y.1 Y.2
  left_inv:=insertGeneratedLabels_lower τ k l next b π P
  right_inv Y:=Prod.ext (lowerGeneratedLabels_insert τ k l next b π P Y.1 Y.2)
    (freshSampleLabel_insert τ k l next b π P Y.1 Y.2)

 theorem generatedLabelFamily_card :
    Nat.card (GeneratedClassLabels τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) d m)=
      Nat.card (GeneratedClassLabels τ k l next P d m)*m := by
  rw [Nat.card_congr (generatedLabelFamilyEquiv τ k l next b π P),Nat.card_prod,Nat.card_fin]
end Fixed
end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_numeric_erasure` -/

section

/-! # The genuine shorter numerical word after initial singleton erasure

The original source embeddings and outer trace coordinates stay literal.
The two actual quotient equivalences, not numerical injectivity of free
labels, give the exact generated sample and circle counts.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {d m : ℕ}
namespace FreeBoundary
section Actual
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
  (S : ∀c,Fin ((τ c).squares+1)↪Fin m) (C : ∀c,Fin ((τ c).interior+4)↪Fin d)
  (A : ∀c,Fin (FreeLoop.growLength l b c+1)→ Fin m)
  (D : ∀c,Fin (FreeLoop.growLength l b c)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k (FreeLoop.growLength l b))
    (productCoordinate τ (FreeLoop.growLength l b) S C (walkOutput (FreeLoop.growLength l b) A) i j
      (fun c=>pathLabels (A c) (D c))))
  (hs : ∀x : PhysicalRow τ (FreeLoop.growLength l b),
    (generatedRowSetoid τ k (FreeLoop.growLength l b) W.val).r x
      (Sum.inr ⟨b,(firstEdge l b).castSucc⟩)→ x=Sum.inr ⟨b,(firstEdge l b).castSucc⟩)
  (hD : (D b (firstEdge l b)).1≠(D b (firstEdge l b)).2)
  (hanchor : ∀c,A c (Fin.last (FreeLoop.growLength l b c))=S c 0)

include hanchor in
 omit [Fintype B] in
 theorem retainedWalkRows_anchor (c : B) :
    retainedWalkRows l b A c (Fin.last (l c))=S c 0 :=
  (congrArg (A c) (retainedPosition_last l b c)).trans (hanchor c)

noncomputable def erasedPairing :
    GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l (retainedWalkRows l b A)) i j
        (fun c=>pathLabels (retainedWalkRows l b A c) (retainedGramCircles l b D c))) := by
  refine ⟨erasedRaw τ k l b S C A D i j W hs hD,?_⟩
  intro z
  have hm:=erasedRaw_mate τ k l b S C A D i j W hs hD z
  have hc := (congrArg (fun x : GlobalSlots (productDegree τ k (FreeLoop.growLength l b)) =>
    productCoordinate τ (FreeLoop.growLength l b) S C (walkOutput (FreeLoop.growLength l b) A) i j
      (fun c=>pathLabels (A c) (D c)) x.1) hm).symm.trans
        (W.property (slotEquiv τ k l b (actualOrientation τ k l b S C A D i j W hs hD) (Sum.inl z)))
  change productCoordinate τ (FreeLoop.growLength l b) S C (walkOutput (FreeLoop.growLength l b) A) i j
      (fun c=>pathLabels (A c) (D c))
        ((slotEquiv τ k l b (actualOrientation τ k l b S C A D i j W hs hD)
          (Sum.inl ((erasedRaw τ k l b S C A D i j W hs hD).val z))).1)=
    productCoordinate τ (FreeLoop.growLength l b) S C (walkOutput (FreeLoop.growLength l b) A) i j
      (fun c=>pathLabels (A c) (D c))
        ((slotEquiv τ k l b (actualOrientation τ k l b S C A D i j W hs hD) (Sum.inl z)).1) at hc
  rw [slotEquiv_old_factor,slotEquiv_old_factor] at hc
  exact (factorEquiv_old_coordinate τ k l b S C A D i j W hs hD hanchor _).symm.trans
    (hc.trans (factorEquiv_old_coordinate τ k l b S C A D i j W hs hD hanchor _))

 theorem erasedPairing_raw :
    (erasedPairing τ k l b S C A D i j W hs hD hanchor).val=
      erasedRaw τ k l b S C A D i j W hs hD := rfl

omit [Fintype B] in
noncomputable def erasedNumericLabels (next : B→ B) (htrace : ∀c,j c=i (next c))
    (hij : ∀c,i c≠j c) (hDall : ∀c e,(D c e).1≠(D c e).2) :
    SameRawNumericLabels τ k l next (erasedRaw τ k l b S C A D i j W hs hD) d m where
  sourceRows:=S
  sourceCircles:=C
  walkRows:=retainedWalkRows l b A
  gramCircles:=retainedGramCircles l b D
  outerLeft:=i
  outerRight:=j
  anchor:=retainedWalkRows_anchor τ l b S A hanchor
  trace:=htrace
  outer_distinct:=hij
  gram_distinct:=fun c e=>hDall c (FreeLoop.retainedEdge l b 0 c e)
  preserving:=(erasedPairing τ k l b S C A D i j W hs hD hanchor).property

 theorem erasedRowQuotient_card :
    Nat.card (Quotient (generatedRowSetoid τ k (FreeLoop.growLength l b) W.val))=
      Nat.card (Quotient (generatedRowSetoid τ k l (erasedRaw τ k l b S C A D i j W hs hD)))+1 := by
  have h:=rowQuotient_card τ k l b (actualOrientation τ k l b S C A D i j W hs hD)
    (erasedRaw τ k l b S C A D i j W hs hD)
  rw [erasedRaw_rebuild τ k l b S C A D i j W hs hD] at h
  exact h

 omit [Fintype B] in
 theorem erasedCircleQuotient_card (next : B→ B) :
    Nat.card (Quotient (generatedCircleSetoid τ k (FreeLoop.growLength l b) next W.val))=
      Nat.card (Quotient (generatedCircleSetoid τ k l next (erasedRaw τ k l b S C A D i j W hs hD))) := by
  have h:=circleQuotient_card τ k l next b (actualOrientation τ k l b S C A D i j W hs hD)
    (erasedRaw τ k l b S C A D i j W hs hD)
  rw [erasedRaw_rebuild τ k l b S C A D i j W hs hD] at h
  exact h
end Actual
end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_deficit` -/

section

/-! # The genuine initial singleton squeeze preserves the signed deficit

The actual increments are (E,R,C)=(1,1,0). In particular, the boundary
case does not require any upper bound on its physical circle support.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeBoundary

 theorem rawInsert_deficit (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    generatedClassDeficit τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P)=
      generatedClassDeficit τ k l next P := by
  have hr:=rowQuotient_card τ k l b π P
  have hc:=circleQuotient_card τ k l next b π P
  change generatedRowCount τ k (FreeLoop.growLength l b) (rawInsert τ k l b π P)=
    generatedRowCount τ k l P+1 at hr
  change generatedCircleCount τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P)=
    generatedCircleCount τ k l next P at hc
  unfold generatedClassDeficit
  rw [hr,hc,ProtectedFreeEar.loop_edgeCount]
  push_cast
  ring

section Actual
variable {d m : ℕ}
  (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
  (S : ∀c,Fin ((τ c).squares+1)↪Fin m) (C : ∀c,Fin ((τ c).interior+4)↪Fin d)
  (A : ∀c,Fin (FreeLoop.growLength l b c+1)→ Fin m)
  (D : ∀c,Fin (FreeLoop.growLength l b c)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k (FreeLoop.growLength l b))
    (productCoordinate τ (FreeLoop.growLength l b) S C (walkOutput (FreeLoop.growLength l b) A) i j
      (fun c=>pathLabels (A c) (D c))))
  (hs : ∀x : PhysicalRow τ (FreeLoop.growLength l b),
    (generatedRowSetoid τ k (FreeLoop.growLength l b) W.val).r x
      (Sum.inr ⟨b,(firstEdge l b).castSucc⟩)→ x=Sum.inr ⟨b,(firstEdge l b).castSucc⟩)
  (hD : (D b (firstEdge l b)).1≠(D b (firstEdge l b)).2)

 theorem erasedRaw_deficit (next : B→ B) :
    generatedClassDeficit τ k l next (erasedRaw τ k l b S C A D i j W hs hD)=
      generatedClassDeficit τ k (FreeLoop.growLength l b) next W.val := by
  have h:=rawInsert_deficit τ k l next b (actualOrientation τ k l b S C A D i j W hs hD)
    (erasedRaw τ k l b S C A D i j W hs hD)
  rw [erasedRaw_rebuild τ k l b S C A D i j W hs hD] at h
  exact h.symm
end Actual
end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_numeric_family` -/

section

/-! # The genuine fixed-orientation numerical singleton family

The actual shorter numeric word and one arbitrary fresh sample label
parametrize the full upper numeric fiber, including unrelated numerical
coincidences. Every original source embedding and outer port is retained.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {d m : ℕ}
namespace FreeBoundary
section Fixed
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
  (b : B)  (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

noncomputable def numericLabelFamilyEquiv :
    SameRawNumericLabels τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) d m ≃
      SameRawNumericLabels τ k l next P d m × Fin m :=
  sameRawGeneratedLabelEquiv.trans ((generatedLabelFamilyEquiv τ k l next b π P).trans
    (Equiv.prodCongr sameRawGeneratedLabelEquiv.symm (Equiv.refl _)))

noncomputable def insertNumericLabels (Y : SameRawNumericLabels τ k l next P d m) (x : Fin m) :
    SameRawNumericLabels τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) d m :=
  (insertGeneratedLabels τ k l next b π P Y.toGenerated x).toNumeric

 theorem numericLabelFamilyEquiv_insert (Y : SameRawNumericLabels τ k l next P d m) (x : Fin m) :
    numericLabelFamilyEquiv τ k l next b π P (insertNumericLabels τ k l next b π P Y x)=(Y,x) := by
  change (numericLabelFamilyEquiv τ k l next b π P)
    ((numericLabelFamilyEquiv τ k l next b π P).symm (Y,x))=(Y,x)
  exact Equiv.apply_symm_apply _ _

 theorem insertNumericLabels_familyEquiv
    (X : SameRawNumericLabels τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) d m) :
    insertNumericLabels τ k l next b π P (numericLabelFamilyEquiv τ k l next b π P X).1
      (numericLabelFamilyEquiv τ k l next b π P X).2=X := by
  change (numericLabelFamilyEquiv τ k l next b π P).symm
    ((numericLabelFamilyEquiv τ k l next b π P) X)=X
  exact Equiv.symm_apply_apply _ _

 theorem numericLabelFamily_card :
    Nat.card (SameRawNumericLabels τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) d m)=
      Nat.card (SameRawNumericLabels τ k l next P d m)*m := by
  rw [sameRawGeneratedLabels_card,generatedLabelFamily_card,←sameRawGeneratedLabels_card]

 theorem insertNumericLabels_sourceRows (Y : SameRawNumericLabels τ k l next P d m) (x : Fin m) :
    (insertNumericLabels τ k l next b π P Y x).sourceRows=Y.sourceRows := by
  funext c
  apply Function.Embedding.ext
  intro a
  change Sum.elim Y.toGenerated.row (fun _=>x)
    (rowQuotientEquiv τ k l b π P
      (generatedSourceRowClass τ k (FreeLoop.growLength l b) (rawInsert τ k l b π P) c a))=Y.sourceRows c a
  rw [rowQuotient_source]
  exact Y.rowClassLabels_source c a

 theorem insertNumericLabels_sourceCircles (Y : SameRawNumericLabels τ k l next P d m) (x : Fin m) :
    (insertNumericLabels τ k l next b π P Y x).sourceCircles=Y.sourceCircles := by
  funext c
  apply Function.Embedding.ext
  intro a
  change Y.toGenerated.circle (circleQuotientEquiv τ k l next b π P
    (generatedSourceCircleClass τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) c a))=Y.sourceCircles c a
  rw [circleQuotient_source]
  rfl

 theorem insertNumericLabels_outerLeft (Y : SameRawNumericLabels τ k l next P d m) (x : Fin m) :
    (insertNumericLabels τ k l next b π P Y x).outerLeft=Y.outerLeft := by
  funext c
  change Y.toGenerated.circle (circleQuotientEquiv τ k l next b π P
    (Quotient.mk _ (Sum.inr (Sum.inl (c,0)))))=Y.outerLeft c
  rw [circleQuotient_outer]
  rfl

 theorem insertNumericLabels_outerRight (Y : SameRawNumericLabels τ k l next P d m) (x : Fin m) :
    (insertNumericLabels τ k l next b π P Y x).outerRight=Y.outerRight := by
  funext c
  change Y.toGenerated.circle (circleQuotientEquiv τ k l next b π P
    (Quotient.mk _ (Sum.inr (Sum.inl (c,1)))))=Y.outerRight c
  rw [circleQuotient_outer]
  rfl
end Fixed
end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_word_erasure` -/

section

/-! # Actual initial singleton deletion at an arbitrary original word length

The only reindexing is the computed shorter length at the selected copy.
The full raw decoder, original source data, signed deficit, and strict
length decrease are all retained for a subsequent terminating pruning.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar

 omit [Fintype B] in

 omit [Fintype B] in
 theorem boundary_firstEdge (l : B→ℕ) (b : B) (e : Fin (l b)) (he : e.val=0) :
    Fin.cast (congrFun (loopGrow_eq l b e).symm b) e=FreeBoundary.firstEdge (loopLowerLength l b) b := by
  apply Fin.ext
  exact he

 omit [Fintype B] in
 theorem boundaryUpperWord_at (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {d m : ℕ} {l : B→ℕ} (X : Word τ k next d m l) (b : B) (e : Fin (l b)) (he : e.val=0)
    (hs : GeneratedFreeSingleton τ k l X.1 b e) :
    GeneratedFreeSingleton τ k (FreeLoop.growLength (loopLowerLength l b) b)
      (loopUpperWord τ k next X b e).1 b (FreeBoundary.firstEdge (loopLowerLength l b) b) := by
  have h:=(wordCast_squeezeSingleton τ k next (loopGrow_eq l b e).symm X b e).mpr hs
  rw [boundary_firstEdge l b e he] at h
  exact h

noncomputable def boundaryOrientation (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {d m : ℕ} {l : B→ℕ} (X : Word τ k next d m l) (b : B) (e : Fin (l b)) (he : e.val=0)
    (hs : GeneratedFreeSingleton τ k l X.1 b e) : Equiv.Perm (Fin 2) := by
  let L:=loopLowerLength l b
  let Y:=loopUpperWord τ k next X b e
  have hs:=boundaryUpperWord_at τ k next X b e he hs
  exact FreeBoundary.actualOrientation τ k L b Y.2.sourceRows Y.2.sourceCircles Y.2.walkRows
    Y.2.gramCircles Y.2.outerLeft Y.2.outerRight Y.2.pairing hs
      (Y.2.gram_distinct b (FreeBoundary.firstEdge L b))

noncomputable def eraseBoundaryWord (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {d m : ℕ} {l : B→ℕ} (X : Word τ k next d m l) (b : B) (e : Fin (l b)) (he : e.val=0)
    (hs : GeneratedFreeSingleton τ k l X.1 b e) : Word τ k next d m (loopLowerLength l b) := by
  let L:=loopLowerLength l b
  let Y:=loopUpperWord τ k next X b e
  have hs:=boundaryUpperWord_at τ k next X b e he hs
  have hD:=Y.2.gram_distinct b (FreeBoundary.firstEdge L b)
  exact ⟨FreeBoundary.erasedRaw τ k L b Y.2.sourceRows Y.2.sourceCircles Y.2.walkRows
      Y.2.gramCircles Y.2.outerLeft Y.2.outerRight Y.2.pairing hs hD,
    FreeBoundary.erasedNumericLabels τ k L b Y.2.sourceRows Y.2.sourceCircles Y.2.walkRows
      Y.2.gramCircles Y.2.outerLeft Y.2.outerRight Y.2.pairing hs hD Y.2.anchor next
      Y.2.trace Y.2.outer_distinct Y.2.gram_distinct⟩

section Facts
variable (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
  {d m : ℕ} {l : B→ℕ} (X : Word τ k next d m l) (b : B) (e : Fin (l b)) (he : e.val=0)
  (hs : GeneratedFreeSingleton τ k l X.1 b e)

 theorem eraseBoundaryWord_originalData :
    originalData τ k next (eraseBoundaryWord τ k next X b e he hs)=originalData τ k next X :=
  wordCast_originalData τ k next (loopGrow_eq l b e).symm X

 theorem eraseBoundaryWord_raw_rebuild :
    FreeBoundary.rawInsert τ k (loopLowerLength l b) b (boundaryOrientation τ k next X b e he hs)
      (eraseBoundaryWord τ k next X b e he hs).1=(loopUpperWord τ k next X b e).1 := by
  let L:=loopLowerLength l b
  let Y:=loopUpperWord τ k next X b e
  have hs:=boundaryUpperWord_at τ k next X b e he hs
  exact FreeBoundary.erasedRaw_rebuild τ k L b Y.2.sourceRows Y.2.sourceCircles Y.2.walkRows
    Y.2.gramCircles Y.2.outerLeft Y.2.outerRight Y.2.pairing hs
      (Y.2.gram_distinct b (FreeBoundary.firstEdge L b))

 theorem eraseBoundaryWord_deficit :
    generatedClassDeficit τ k (loopLowerLength l b) next (eraseBoundaryWord τ k next X b e he hs).1=
      generatedClassDeficit τ k l next X.1 := by
  have h:=FreeBoundary.rawInsert_deficit τ k (loopLowerLength l b) next b
    (boundaryOrientation τ k next X b e he hs) (eraseBoundaryWord τ k next X b e he hs).1
  rw [eraseBoundaryWord_raw_rebuild τ k next X b e he hs] at h
  exact h.symm.trans (wordCast_deficit τ k next (loopGrow_eq l b e).symm X)

include e in
 theorem eraseBoundaryWord_size_lt :
    (∑c,loopLowerLength l b c)<∑c,l c := by
  have h:=loopLowerLength_sum l b e
  omega
end Facts
end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_primitive_equiv` -/

section

/-! # Full independent primitive for an actual initial-row singleton

At the literal initial insertion the complete upper singleton family
is equivalent to an arbitrary proper shorter word, one port permutation,
and one arbitrary sample label. Both directions use the actual original
raw matching. No structural circle-support condition or reconstruction
premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {d m : ℕ}
namespace FreeBoundary
open ProtectedFreeEar
section Primitive
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) 

abbrev PrimitiveInput := Equiv.Perm (Fin 2) × (Word τ k next d m l × Fin m)
abbrev SingletonOutput := {Y : Word τ k next d m (FreeLoop.growLength l b) //
  GeneratedFreeSingleton τ k (FreeLoop.growLength l b) Y.1 b (firstEdge l b)}

noncomputable def primitiveWord (x : PrimitiveInput τ k l next (d:=d) (m:=m)) :
    Word τ k next d m (FreeLoop.growLength l b) :=
  ⟨rawInsert τ k l b x.1 x.2.1.1,
    insertNumericLabels τ k l next b x.1 x.2.1.1 x.2.1.2 x.2.2⟩

noncomputable def primitiveOutput (x : PrimitiveInput τ k l next (d:=d) (m:=m)) :
    SingletonOutput τ k l next b (d:=d) (m:=m) :=
  ⟨primitiveWord τ k l next b x,rawInsert_singleton τ k l b x.1 x.2.1.1⟩

theorem primitiveOutput_injective : Function.Injective (primitiveOutput τ k l next b (d:=d) (m:=m)) := by
  rintro ⟨π,⟨⟨P,X⟩,x⟩⟩ ⟨σ,⟨⟨Q,Y⟩,y⟩⟩ h
  have hw:=congrArg Subtype.val h
  have hp:=congrArg (fun Z : Word τ k next d m (FreeLoop.growLength l b) => Z.1) hw
  change rawInsert τ k l b π P=rawInsert τ k l b σ Q at hp
  have he : (π,P)=(σ,Q):=rawInsert_joint_injective τ k l b hp
  have hπ:=congrArg Prod.fst he
  have hP:=congrArg Prod.snd he
  dsimp only at hπ hP
  subst σ
  subst Q
  have hL:=eq_of_heq (Sigma.mk.inj_iff.mp hw).2
  change insertNumericLabels τ k l next b π P X x=insertNumericLabels τ k l next b π P Y y at hL
  have hf:=congrArg (numericLabelFamilyEquiv τ k l next b π P) hL
  rw [numericLabelFamilyEquiv_insert,numericLabelFamilyEquiv_insert] at hf
  cases hf
  rfl

omit [Fintype B] in
private theorem numericWord_cast_eq {P Q : RawPairing τ k (FreeLoop.growLength l b)} (h : P=Q)
    (Y : SameRawNumericLabels τ k (FreeLoop.growLength l b) next Q d m) :
    (⟨P,h.symm ▸ Y⟩ : Word τ k next d m (FreeLoop.growLength l b))=⟨Q,Y⟩ := by
  cases h
  rfl

theorem primitiveOutput_surjective : Function.Surjective (primitiveOutput τ k l next b (d:=d) (m:=m)) := by
  rintro ⟨⟨Q,Y⟩,hs⟩
  let hD:=Y.gram_distinct b (firstEdge l b)
  let π:=actualOrientation τ k l b Y.sourceRows Y.sourceCircles Y.walkRows Y.gramCircles
    Y.outerLeft Y.outerRight Y.pairing hs hD
  let P:=erasedRaw τ k l b Y.sourceRows Y.sourceCircles Y.walkRows Y.gramCircles
    Y.outerLeft Y.outerRight Y.pairing hs hD
  have hr : rawInsert τ k l b π P=Q:=erasedRaw_rebuild τ k l b Y.sourceRows Y.sourceCircles
    Y.walkRows Y.gramCircles Y.outerLeft Y.outerRight Y.pairing hs hD
  let Y' : SameRawNumericLabels τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) d m:=hr.symm ▸ Y
  let Z:=numericLabelFamilyEquiv τ k l next b π P Y'
  refine ⟨(π,(⟨P,Z.1⟩,Z.2)),?_⟩
  apply Subtype.ext
  change (⟨rawInsert τ k l b π P,insertNumericLabels τ k l next b π P Z.1 Z.2⟩ :
    Word τ k next d m (FreeLoop.growLength l b))=⟨Q,Y⟩
  have hz:=insertNumericLabels_familyEquiv τ k l next b π P Y'
  change insertNumericLabels τ k l next b π P Z.1 Z.2=Y' at hz
  rw [hz]
  exact numericWord_cast_eq τ k l next b hr Y

noncomputable def primitiveEquiv : PrimitiveInput τ k l next (d:=d) (m:=m) ≃
    SingletonOutput τ k l next b (d:=d) (m:=m) :=
  Equiv.ofBijective (primitiveOutput τ k l next b)
    ⟨primitiveOutput_injective τ k l next b,primitiveOutput_surjective τ k l next b⟩

end Primitive
end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_primitive_mass` -/

section

/-! # Literal metadata and finite mass of the full singleton primitive

The two actual port permutations and arbitrary sample label account for
exactly 2m choices. Combined with the genuine extra Gram edge, this is
the normalized factor 2m/d², with original source data fixed throughout.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {d m : ℕ}
namespace FreeBoundary
open ProtectedFreeEar
section Primitive
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) 

theorem primitiveWord_originalData (x : PrimitiveInput τ k l next (d:=d) (m:=m)) :
    originalData τ k next (primitiveWord τ k l next b x)=originalData τ k next x.2.1 := by
  change ((insertNumericLabels τ k l next b x.1 x.2.1.1 x.2.1.2 x.2.2).sourceRows,
    (insertNumericLabels τ k l next b x.1 x.2.1.1 x.2.1.2 x.2.2).sourceCircles,
    (insertNumericLabels τ k l next b x.1 x.2.1.1 x.2.1.2 x.2.2).outerLeft,
    (insertNumericLabels τ k l next b x.1 x.2.1.1 x.2.1.2 x.2.2).outerRight)=_
  rw [insertNumericLabels_sourceRows,insertNumericLabels_sourceCircles,
    insertNumericLabels_outerLeft,insertNumericLabels_outerRight]
  rfl

theorem primitiveWord_deficit (x : PrimitiveInput τ k l next (d:=d) (m:=m)) :
    generatedClassDeficit τ k (FreeLoop.growLength l b) next (primitiveWord τ k l next b x).1=
      generatedClassDeficit τ k l next x.2.1.1 :=
  rawInsert_deficit τ k l next b x.1 x.2.1.1

theorem singletonOutput_card :
    Nat.card (SingletonOutput τ k l next b (d:=d) (m:=m))=
      2*m*Nat.card (Word τ k next d m l) := by
  have hp : Nat.card (Equiv.Perm (Fin 2))=2 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    norm_num
  rw [Nat.card_congr (primitiveEquiv τ k l next b).symm,Nat.card_prod,Nat.card_prod,hp,Nat.card_fin]
  ring

theorem singletonOutput_normalized_mass :
    (Nat.card (SingletonOutput τ k l next b (d:=d) (m:=m)) : ℝ)*
        ((d : ℝ)⁻¹)^(2*generatedClassEdgeCount τ (FreeLoop.growLength l b))=
      (2*(m : ℝ)*((d : ℝ)⁻¹)^2)*
        ((Nat.card (Word τ k next d m l) : ℝ)*((d : ℝ)⁻¹)^(2*generatedClassEdgeCount τ l)) := by
  rw [singletonOutput_card,ProtectedFreeEar.loop_edgeCount]
  push_cast
  rw [Nat.mul_add,pow_add]
  norm_num
  ring

end Primitive
end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
