import graph.vertical.root.pair.h2.mate_other_copy
import graph.vertical.root.pair.normal.h2_factor_alignment

/-! # Fully normal original sources transport both root boundary ports

The actual connected proper source determines one receiver copy. A genuine
old-source H₂ mate proves that copy is different from the source copy.
Each normal source boundary circle then transports its literal root H₁
mate into the same receiver copy. Free rows may repeat; no source/Gram
numerical disjointness is asserted.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer InitialRootedWick
variable {B : Type} [Fintype B]
section Actual
variable {d m : ℕ}
  (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
  (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
  (b : B) (hshape : ProperHorizontalShape (τ b))
  (hR : ∀q : Fin (τ b).squares,Nat.card {r : PhysicalRow τ l //
    rowLabel τ l S A r=rowLabel τ l S A (Sum.inl ⟨b,q⟩)}=2)
  (hC : ∀c : Fin ((τ b).interior+2),Nat.card {t : PhysicalCircle τ l //
    circleLabel τ l C D i j t=circleLabel τ l C D i j (sourcePhysicalCircle τ l ⟨b,c⟩)}=2)
include hanchor hshape hR hC

 theorem normal_source_all_old_mates_same_other_copy :
    ∃g : B,g≠b ∧∀(q : Fin (τ b).squares)(u : SourceRowSlots (τ b) q),
      (W.val.val (sourceSlot τ k l b q u)).1.1=g := by
  obtain ⟨q0,c0,h20,g,a,e,hgb,hm⟩:=normal_proper_source_has_other_source_mate
    τ k l S C A D i j hanchor W b hshape hR hC
  let r (q : Fin (τ b).squares):=normalFiberPartner (rowLabel τ l S A) (Sum.inl ⟨b,q⟩)
  have hr (q : Fin (τ b).squares) : TwoPhysicalRowFiber τ l S A (Sum.inl ⟨b,q⟩) (r q):=by
    have hh:=normalFiberPartner_spec (rowLabel τ l S A) (Sum.inl ⟨b,q⟩) (hR q)
    exact ⟨hh.1.symm,Ne.symm hh.2.1,hh.2.2⟩
  have hcopy (q : Fin (τ b).squares) (u : SourceRowSlots (τ b) q) :
      (W.val.val (sourceSlot τ k l b q u)).1.1=
        normalSourcePartnerCopy τ l S C A D i j b (Sum.inl q) := by
    have hh:=source_row_mate_of_twoPhysicalFiber τ k l S C A D i j hanchor W ⟨b,q⟩ (r q) (hr q) u
    exact (physicalRowCopy_factorRow τ l (W.val.val (sourceSlot τ k l b q u)).1).symm.trans
      (congrArg (physicalRowCopy τ l) hh)
  have hg : normalSourcePartnerCopy τ l S C A D i j b (Sum.inl q0)=g:=by
    have hh:=hcopy q0 ⟨c0,⟨0,by omega⟩⟩
    rw [hm] at hh
    exact hh.symm
  refine ⟨g,hgb,?_⟩
  intro q u
  exact (hcopy q u).trans ((normalSourcePartnerCopy_eq_of_fully_normal τ k l S C A D i j hanchor W
    b hshape hR hC q q0).trans hg)

 theorem normal_source_boundary_root_mates_same_other_copy :
    ∃g : B,g≠b ∧
      (∀(q : Fin (τ b).squares)(u : SourceRowSlots (τ b) q),(W.val.val (sourceSlot τ k l b q u)).1.1=g) ∧
      ∀v : Fin 2,(W.val.val (NormalMarkedGram.boundaryRootSlot τ k l b v)).1.1=g := by
  obtain ⟨g,hgb,hall⟩:=normal_source_all_old_mates_same_other_copy τ k l S C A D i j W hanchor b hshape hR hC
  refine ⟨g,hgb,hall,?_⟩
  intro v
  let c:=sourcePhysicalCircle τ l ⟨b,NormalMarkedGram.boundaryColumn (τ b) v⟩
  let T:=normalFiberPartner (circleLabel τ l C D i j) c
  have hc:=normalFiberPartner_spec (circleLabel τ l C D i j) c (hC (NormalMarkedGram.boundaryColumn (τ b) v))
  let zo:=NormalMarkedGram.boundaryOldSlot τ k l b hshape v
  let zr:=NormalMarkedGram.boundaryRootSlot τ k l b v
  have hzo : factorCircle τ l zo.1=c:=NormalMarkedGram.boundaryOldSlot_circle τ k l b hshape v
  have hzr : factorCircle τ l zr.1=c:=NormalMarkedGram.boundaryRootSlot_circle τ k l b v
  have hmate (z : GlobalSlots (productDegree τ k l)) (hz : factorCircle τ l z.1=c) :
      factorCircle τ l (W.val.val z).1=T := by
    have hnum : circleLabel τ l C D i j (factorCircle τ l (W.val.val z).1)=circleLabel τ l C D i j c:=by
      have hh:=pretraceCircleSetoid_le_numeric τ k l S C A D i j W (pretraceCircleSetoid_mate τ k l W.val z)
      rw [hz] at hh
      exact hh
    rcases hc.2.2 _ hnum with hs|hs
    · exact (protected_source_slot_mate_circle_ne τ k l S C A D i j W z b
        (NormalMarkedGram.boundaryColumn (τ b) v).succ.succ hz hs).elim
    · exact hs
  have he : (W.val.val zr).1.1=(W.val.val zo).1.1:=by
    calc
      (W.val.val zr).1.1=physicalCircleCopy τ l (factorCircle τ l (W.val.val zr).1):=
        (physicalCircleCopy_factorCircle τ l _).symm
      _=physicalCircleCopy τ l (factorCircle τ l (W.val.val zo).1):=congrArg (physicalCircleCopy τ l)
        ((hmate zr hzr).trans (hmate zo hzo).symm)
      _=(W.val.val zo).1.1:=physicalCircleCopy_factorCircle τ l _
  exact he.trans (hall (NormalMarkedGram.boundaryOldRow (τ b) hshape v)
    ⟨NormalMarkedGram.boundaryColumn (τ b) v,⟨0,NormalMarkedGram.boundaryOldRow_positive (τ b) hshape v⟩⟩)
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick
