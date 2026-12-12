import graph.vertical.root.pair.selected.clean
import graph.vertical.root.pair.open.no_leading_selected
import graph.stationary.open_clean
import graph.multi.walk.open.clean_slot_rows

/-!
# Protected

This module collects the following parts, each in its own section:

- `protected_circle_classes`: The actual OPEN clean circle quotient retains the true source trace and every ghost metadata class. For an ordinary Gram walk, every protected source circle is old and neither fresh circle belongs to 
- `protected_row_classes`: The original protected source rows through an ordinary-Gram OPEN unit. Every original source row, backbone position and actual last/root row stays in the old class sector. Neither fresh interior row i
-/

/-! ## `protected_circle_classes` -/

section

/-! The actual OPEN clean circle quotient retains the true source trace
and every ghost metadata class. For an ordinary Gram walk, every protected
source circle is old and neither fresh circle belongs to a source copy. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {B : Type} {n : ℕ}

noncomputable def cleanOldCircle (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B)
    (G : FiniteOpenDoubleGap.Layout n) :
    CircleAt σ (setLength L b n)→ CircleAt σ (setLength L b (n+2)):=fun x=>
  circleEquiv σ L b (n+2) (StationaryGramSource.OpenClean.circleEquiv G
    (.inl ((circleEquiv σ L b n).symm x)))

noncomputable def cleanFreshCircle (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B)
    (G : FiniteOpenDoubleGap.Layout n) (j u : Fin 2) : CircleAt σ (setLength L b (n+2)):=
  circleEquiv σ L b (n+2) (StationaryGramSource.OpenClean.circleEquiv G (.inr (j,u)))

noncomputable def cleanPhysicalCircleEquiv (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b : B⊕B) (G : FiniteOpenDoubleGap.Layout n) :
    CircleAt σ (setLength L b n)⊕(Fin 2×Fin 2)≃CircleAt σ (setLength L b (n+2)):=
  (Equiv.sumCongr (circleEquiv σ L b n).symm (Equiv.refl _)).trans
    ((StationaryGramSource.OpenClean.circleEquiv G).trans (circleEquiv σ L b (n+2)))

 theorem cleanOldCircle_metadata (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B)
    (G : FiniteOpenDoubleGap.Layout n) (x : CircleMetadata σ) :
    cleanOldCircle σ L b G (.inl x)=.inl x:=rfl

 theorem cleanOldCircle_sourceCopy (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B)
    (G : FiniteOpenDoubleGap.Layout n) (x : CircleAt σ (setLength L b n)) :
    sourceCircleCopyAt σ (setLength L b (n+2)) (cleanOldCircle σ L b G x)=
      sourceCircleCopyAt σ (setLength L b n) x := by
  obtain ⟨z,rfl⟩:=(circleEquiv σ L b n).surjective x
  unfold cleanOldCircle
  rw [Equiv.symm_apply_apply]
  cases z with
  | inl z=>cases z with
    | inl z=>cases z <;> rfl
    | inr z=>rfl
  | inr z=>rfl

 theorem cleanFreshCircle_sourceCopy (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B)
    (G : FiniteOpenDoubleGap.Layout n) (j u : Fin 2) :
    sourceCircleCopyAt σ (setLength L b (n+2)) (cleanFreshCircle σ L b G j u)=sourceWalkCopy b:=rfl

section Kernel
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (b : B⊕B) (next : B→ B)
  (G : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) n)
local notation "D" => MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b
local notation "fc" => retainedFactorCircle σ L b
local notation "U" => retainedTrace σ L b next
local notation "P₀" => MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P
local notation "Q₀" => StationaryGramSource.OpenClean.cleanRawInsert D G side π P
local notation "Q" => MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b (n+2) Q₀

noncomputable def insertedCircleQuotientEquiv :
    Quotient (circleSetoidAt σ κ (setLength L b (n+2)) next Q)≃
      Quotient (circleSetoidAt σ κ (setLength L b n) next P₀)⊕Fin 2:=
  (circleQuotientChartEquiv σ κ L b (n+2) next Q₀).symm.trans
    ((StationaryGramSource.OpenClean.circleQuotientEquiv D fc U G side π P).trans
      (Equiv.sumCongr (circleQuotientChartEquiv σ κ L b n next P) (Equiv.refl _)))

 theorem insertedCircleQuotientEquiv_old (x : CircleAt σ (setLength L b n)) :
    insertedCircleQuotientEquiv σ κ L b next G side π P
      (Quotient.mk _ (cleanOldCircle σ L b G x))=.inl (Quotient.mk _ x) := by
  change (Equiv.sumCongr (circleQuotientChartEquiv σ κ L b n next P) (Equiv.refl _))
    (StationaryGramSource.OpenClean.circleQuotientEquiv D fc U G side π P
      (Quotient.mk _ ((circleEquiv σ L b (n+2)).symm (cleanOldCircle σ L b G x))))=_
  unfold cleanOldCircle
  rw [Equiv.symm_apply_apply,StationaryGramSource.OpenClean.circleQuotientEquiv_old]
  change Sum.inl (Quotient.mk _ ((circleEquiv σ L b n) ((circleEquiv σ L b n).symm x)))=_
  rw [Equiv.apply_symm_apply]

 theorem insertedCircleQuotientEquiv_fresh (j u : Fin 2) :
    insertedCircleQuotientEquiv σ κ L b next G side π P
      (Quotient.mk _ (cleanFreshCircle σ L b G j u))=.inr (gramCorePathNewCoordinateLabel π (j,u)) := by
  change (Equiv.sumCongr (circleQuotientChartEquiv σ κ L b n next P) (Equiv.refl _))
    (StationaryGramSource.OpenClean.circleQuotientEquiv D fc U G side π P
      (Quotient.mk _ ((circleEquiv σ L b (n+2)).symm (cleanFreshCircle σ L b G j u))))=_
  unfold cleanFreshCircle
  rw [Equiv.symm_apply_apply,StationaryGramSource.OpenClean.circleQuotientEquiv_new]
  rfl
end Kernel

 theorem inserted_ordinary_sourceCircle_injective_iff
    (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (b : B) (next : B→ B)
    (G : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L (.inl b)) n)
    (a : B) :
    Function.Injective (fun z : SourceCircleMarker (σ a) ((setLength L (.inl b) (n+2)) (.inr a))=>
      Quotient.mk (circleSetoidAt σ κ (setLength L (.inl b) (n+2)) next
        (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L (.inl b) (n+2)
          (StationaryGramSource.OpenClean.cleanRawInsert
            (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L (.inl b)) G side π P)))
        (sourceCircleMarkerAt σ (setLength L (.inl b) (n+2)) a z)) ↔
    Function.Injective (fun z : SourceCircleMarker (σ a) ((setLength L (.inl b) n) (.inr a))=>
      Quotient.mk (circleSetoidAt σ κ (setLength L (.inl b) n) next
        (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L (.inl b) n P))
        (sourceCircleMarkerAt σ (setLength L (.inl b) n) a z)) := by
  rw [sourceCircleMarkerAt_injective_class_iff,sourceCircleMarkerAt_injective_class_iff]
  exact protectedCopy_injective_coproduct_iff
    (cleanPhysicalCircleEquiv σ L (.inl b) G)
    (insertedCircleQuotientEquiv σ κ L (.inl b) next G side π P)
    (Quotient.mk _) (Quotient.mk _)
    (sourceCircleCopyAt σ (setLength L (.inl b) n))
    (sourceCircleCopyAt σ (setLength L (.inl b) (n+2)))
    (fun _ : Fin 2×Fin 2=>(none : Option B)) (gramCorePathNewCoordinateLabel π) a
    (insertedCircleQuotientEquiv_old σ κ L (.inl b) next G side π P)
    (fun z=>insertedCircleQuotientEquiv_fresh σ κ L (.inl b) next G side π P z.1 z.2)
    (cleanOldCircle_sourceCopy σ L (.inl b) G)
    (fun z=>cleanFreshCircle_sourceCopy σ L (.inl b) G z.1 z.2)
    (fun j k hj hk he=>by cases hj)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles

end

/-! ## `protected_row_classes` -/

section

/-! The original protected source rows through an ordinary-Gram OPEN
unit. Every original source row, backbone position and actual last/root
row stays in the old class sector. Neither fresh interior row is protected. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {B : Type} {n : ℕ}

 theorem walkSourceRowCopy_open_old (j : B⊕B) (A : FiniteOpenDoubleGap.Boundary n)
    (i : Fin (n+1)) : walkSourceRowCopy j (n+2) (A.oldPosition i)=walkSourceRowCopy j n i := by
  cases j with
  | inr b=>rfl
  | inl b=>
    have hi : A.oldPosition i=Fin.last (n+2) ↔ i=Fin.last n := by
      constructor
      · intro he
        exact A.section_injective (he.trans A.section_last.symm)
      · rintro rfl
        exact A.section_last
    have hv : (A.oldPosition i).val=n+2 ↔ i.val=n := by
      simpa only [Fin.ext_iff,Fin.val_last] using hi
    simp only [walkSourceRowCopy,hv]

 theorem walkSourceRowCopy_open_fresh (j : B⊕B) (A : FiniteOpenDoubleGap.Boundary n)
    (k : Fin 2) : walkSourceRowCopy j (n+2) (A.fresh k)=sourceWalkCopy j := by
  cases j with
  | inr b=>rfl
  | inl b=>
    have hn : (A.fresh k).val≠n+2:=fun he=>A.fresh_ne_last k (Fin.ext he)
    simp [walkSourceRowCopy,sourceWalkCopy,hn]

def selectedRowCopy (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B) (n : ℕ) :
    StationaryGramSource.PhysicalRow (MultiWalkSource.OpenClean.RetainedRow (R:=SourceRows σ) L b) n→ Option B
  | .inl (.inl ⟨a,_⟩)=>some a
  | .inl (.inr ⟨j,i⟩)=>walkSourceRowCopy j.val (L j.val) i
  | .inr i=>walkSourceRowCopy b n i

 theorem selectedRowCopy_chart (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B) (n : ℕ)
    (x : StationaryGramSource.PhysicalRow (MultiWalkSource.OpenClean.RetainedRow (R:=SourceRows σ) L b) n) :
    sourceRowCopyAt σ (setLength L b n) (MultiWalkSource.OpenClean.rowEquiv (R:=SourceRows σ) L b n x)=
      selectedRowCopy σ L b n x := by
  cases x with
  | inl x=>cases x with
    | inl x=>rfl
    | inr x=>
      rcases x with ⟨⟨j,hj⟩,i⟩
      cases j <;> simp [selectedRowCopy,sourceRowCopyAt,walkSourceRowCopy,
        MultiWalkSource.OpenClean.rowEquiv,MultiWalkSource.OpenClean.rowForward,
        setLength_other L b _ n hj]
  | inr i=>cases b <;> simp [selectedRowCopy,sourceRowCopyAt,walkSourceRowCopy,
      MultiWalkSource.OpenClean.rowEquiv,MultiWalkSource.OpenClean.rowForward,setLength_same]

noncomputable def cleanOldRow (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B)
    (A : FiniteOpenDoubleGap.Boundary n) :
    MultiWalkSource.Row (SourceRows σ) (B⊕B) (setLength L b n)→
      MultiWalkSource.Row (SourceRows σ) (B⊕B) (setLength L b (n+2)):=fun x=>
  MultiWalkSource.OpenClean.rowEquiv (R:=SourceRows σ) L b (n+2)
    (StationaryGramSource.OpenClean.rowEquiv A
      (.inl ((MultiWalkSource.OpenClean.rowEquiv (R:=SourceRows σ) L b n).symm x)))

noncomputable def cleanFreshRow (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B)
    (A : FiniteOpenDoubleGap.Boundary n) (j : Fin 2) :
    MultiWalkSource.Row (SourceRows σ) (B⊕B) (setLength L b (n+2)):=
  MultiWalkSource.OpenClean.rowEquiv (R:=SourceRows σ) L b (n+2)
    (StationaryGramSource.OpenClean.rowEquiv A (.inr j))

noncomputable def cleanPhysicalRowEquiv (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b : B⊕B) (A : FiniteOpenDoubleGap.Boundary n) :
    MultiWalkSource.Row (SourceRows σ) (B⊕B) (setLength L b n)⊕Fin 2≃
      MultiWalkSource.Row (SourceRows σ) (B⊕B) (setLength L b (n+2)):=
  (Equiv.sumCongr (MultiWalkSource.OpenClean.rowEquiv (R:=SourceRows σ) L b n).symm (Equiv.refl _)).trans
    ((StationaryGramSource.OpenClean.rowEquiv A).trans
      (MultiWalkSource.OpenClean.rowEquiv (R:=SourceRows σ) L b (n+2)))

 theorem cleanOldRow_sourceCopy (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B)
    (A : FiniteOpenDoubleGap.Boundary n)
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) (setLength L b n)) :
    sourceRowCopyAt σ (setLength L b (n+2)) (cleanOldRow σ L b A x)=
      sourceRowCopyAt σ (setLength L b n) x := by
  obtain ⟨z,rfl⟩:=(MultiWalkSource.OpenClean.rowEquiv (R:=SourceRows σ) L b n).surjective x
  unfold cleanOldRow
  rw [Equiv.symm_apply_apply,selectedRowCopy_chart,selectedRowCopy_chart]
  cases z with
  | inl z=>cases z <;> rfl
  | inr z=>exact walkSourceRowCopy_open_old _ _ _

 theorem cleanFreshRow_sourceCopy (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B)
    (A : FiniteOpenDoubleGap.Boundary n) (j : Fin 2) :
    sourceRowCopyAt σ (setLength L b (n+2)) (cleanFreshRow σ L b A j)=sourceWalkCopy b := by
  unfold cleanFreshRow
  rw [selectedRowCopy_chart]
  exact walkSourceRowCopy_open_fresh _ _ _

section Kernel
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (b : B⊕B)
  (A : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates
    (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) A P)
local notation "D" => MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b
local notation "α" => MultiWalkSource.OpenClean.retainedAttachment (retainedAttachment σ) L b
local notation "P₀" => MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P
local notation "Q₀" => StationaryGramSource.OpenClean.cleanRawInsert D A.layout A.side π P
local notation "Q" => MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b (n+2) Q₀
include hP

noncomputable def insertedRowQuotientEquiv :
    Quotient (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) (setLength L b (n+2)) Q)≃
      Quotient (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) (setLength L b n) P₀)⊕Fin 1:=
  (MultiWalkSource.OpenClean.rowQuotientChartEquiv (retainedDegree σ κ) (retainedAttachment σ) L b (n+2) Q₀).symm.trans
    ((StationaryGramSource.OpenClean.rowQuotientEquiv D α A π P hP).trans
      (Equiv.sumCongr (MultiWalkSource.OpenClean.rowQuotientChartEquiv (retainedDegree σ κ)
        (retainedAttachment σ) L b n P) (Equiv.refl _)))

 theorem insertedRowQuotientEquiv_old
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) (setLength L b n)) :
    insertedRowQuotientEquiv σ κ L b A π P hP (Quotient.mk _ (cleanOldRow σ L b A x))=.inl (Quotient.mk _ x) := by
  change (Equiv.sumCongr (MultiWalkSource.OpenClean.rowQuotientChartEquiv (retainedDegree σ κ)
    (retainedAttachment σ) L b n P) (Equiv.refl _))
    (StationaryGramSource.OpenClean.rowQuotientEquiv D α A π P hP
      (Quotient.mk _ ((MultiWalkSource.OpenClean.rowEquiv (R:=SourceRows σ) L b (n+2)).symm
        (cleanOldRow σ L b A x))))=_
  unfold cleanOldRow
  rw [Equiv.symm_apply_apply,StationaryGramSource.OpenClean.rowEquiv_old,
    StationaryGramSource.OpenClean.rowQuotientEquiv_old]
  change Sum.inl (Quotient.mk _ ((MultiWalkSource.OpenClean.rowEquiv (R:=SourceRows σ) L b n)
    ((MultiWalkSource.OpenClean.rowEquiv (R:=SourceRows σ) L b n).symm x)))=_
  rw [Equiv.apply_symm_apply]

 theorem insertedRowQuotientEquiv_fresh (j : Fin 2) :
    insertedRowQuotientEquiv σ κ L b A π P hP (Quotient.mk _ (cleanFreshRow σ L b A j))=.inr 0 := by
  change (Equiv.sumCongr (MultiWalkSource.OpenClean.rowQuotientChartEquiv (retainedDegree σ κ)
    (retainedAttachment σ) L b n P) (Equiv.refl _))
    (StationaryGramSource.OpenClean.rowQuotientEquiv D α A π P hP
      (Quotient.mk _ ((MultiWalkSource.OpenClean.rowEquiv (R:=SourceRows σ) L b (n+2)).symm
        (cleanFreshRow σ L b A j))))=_
  unfold cleanFreshRow
  rw [Equiv.symm_apply_apply,StationaryGramSource.OpenClean.rowEquiv_new,
    StationaryGramSource.OpenClean.rowQuotientEquiv_fresh]
  rfl
end Kernel

 theorem inserted_ordinary_sourceRow_injective_iff
    (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (b : B)
    (A : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L (.inl b)) n)
    (hP : StationaryGramSource.OpenClean.CrossMates
      (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L (.inl b)) A P)
    (a : B) :
    Function.Injective (fun z : SourceRowMarker (σ a) ((setLength L (.inl b) (n+2)) (.inr a))=>
      Quotient.mk (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
        (setLength L (.inl b) (n+2))
        (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L (.inl b) (n+2)
          (StationaryGramSource.OpenClean.cleanRawInsert
            (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L (.inl b)) A.layout A.side π P)))
        (sourceRowMarkerAt σ (setLength L (.inl b) (n+2)) a z)) ↔
    Function.Injective (fun z : SourceRowMarker (σ a) ((setLength L (.inl b) n) (.inr a))=>
      Quotient.mk (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
        (setLength L (.inl b) n)
        (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L (.inl b) n P))
        (sourceRowMarkerAt σ (setLength L (.inl b) n) a z)) := by
  rw [sourceRowMarkerAt_injective_class_iff,sourceRowMarkerAt_injective_class_iff]
  exact protectedCopy_injective_coproduct_iff
    (cleanPhysicalRowEquiv σ L (.inl b) A)
    (insertedRowQuotientEquiv σ κ L (.inl b) A π P hP)
    (Quotient.mk _) (Quotient.mk _)
    (sourceRowCopyAt σ (setLength L (.inl b) n))
    (sourceRowCopyAt σ (setLength L (.inl b) (n+2)))
    (fun _ : Fin 2=>(none : Option B)) (fun _ : Fin 2=>(0 : Fin 1)) a
    (insertedRowQuotientEquiv_old σ κ L (.inl b) A π P hP)
    (insertedRowQuotientEquiv_fresh σ κ L (.inl b) A π P hP)
    (cleanOldRow_sourceCopy σ L (.inl b) A)
    (cleanFreshRow_sourceCopy σ L (.inl b) A)
    (fun j k hj hk he=>by cases hj)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles

end
