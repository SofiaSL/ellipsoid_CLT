import graph.vertical.root.pair.compact.port_pairs
import graph.vertical.root.pair.selected.clean

/-!
# Compact port transport

This module collects the following parts, each in its own section:

- `source_numeric_split`: Exact numerical source-injection decomposition for the actual selected distinct-walk clean primitive. Fresh values may equal unrelated old values. Only within-original-source exclusions are retained.
- `compact_port_transport`: The actual full compact properness kernel splits into the SAME lower original labels and one injective fresh coordinate pair. This is an exact numerical predicate identity, independent of source injec
-/

/-! ## `source_numeric_split` -/

section

/-! Exact numerical source-injection decomposition for the actual
selected distinct-walk clean primitive. Fresh values may equal unrelated
old values. Only within-original-source exclusions are retained. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {B Z : Type}

/-- Numerical copy injectivity has precisely old, external old/fresh,
and within-fresh clauses. This is a literal coproduct case split. -/
theorem protectedCopy_numerical_injective_iff {A A' J : Type*}
    (E : A⊕J≃A') (copy : A→ Option B) (copy' : A'→ Option B)
    (freshCopy : J→ Option B) (f : A→ Z) (g : J→ Z) (f' : A'→ Z) (b : B)
    (ho : ∀x,f' (E (.inl x))=f x) (hn : ∀j,f' (E (.inr j))=g j)
    (hco : ∀x,copy' (E (.inl x))=copy x)
    (hcn : ∀j,copy' (E (.inr j))=freshCopy j) :
    (∀x y,copy' x=some b→ copy' y=some b→ f' x=f' y→ x=y)↔
      (∀x y,copy x=some b→ copy y=some b→ f x=f y→ x=y)∧
      (∀x j,copy x=some b→ freshCopy j=some b→ f x≠g j)∧
      (∀j k,freshCopy j=some b→ freshCopy k=some b→ g j=g k→ j=k):=by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro x y hx hy he
      exact Sum.inl.inj (E.injective (h _ _ (by rwa [hco]) (by rwa [hco])
        (by rw [ho,ho,he])))
    · intro x j hx hj he
      have hh:=E.injective (h _ _ (by rwa [hco]) (by rwa [hcn])
        (by rw [ho,hn,he]))
      cases hh
    · intro j k hj hk he
      exact Sum.inr.inj (E.injective (h _ _ (by rwa [hcn]) (by rwa [hcn])
        (by rw [hn,hn,he])))
  · rintro ⟨ho',hext,hn'⟩ x y hx hy he
    obtain ⟨z,rfl⟩:=E.surjective x
    obtain ⟨w,rfl⟩:=E.surjective y
    cases z with
    | inl z=>cases w with
      | inl w=>
        exact congrArg (fun v=>E (.inl v)) (ho' z w (by rwa [hco] at hx)
          (by rwa [hco] at hy) (by rwa [ho,ho] at he))
      | inr w=>exact False.elim (hext z w (by rwa [hco] at hx)
          (by rwa [hcn] at hy) (by rwa [ho,hn] at he))
    | inr z=>cases w with
      | inl w=>exact False.elim (hext w z (by rwa [hco] at hy)
          (by rwa [hcn] at hx) (by simpa only [hn,ho] using he.symm))
      | inr w=>
        exact congrArg (fun v=>E (.inr v)) (hn' z w (by rwa [hcn] at hx)
          (by rwa [hcn] at hy) (by rwa [hn,hn] at he))

def SourceRowLabelsInjectiveAt (σ : B→ FramedShape) (κ : B→ Fin 3)
    (L : B⊕B→ℕ) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (f : Quotient (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) L P)→ Z) : Prop:=
  ∀a,Function.Injective (fun z=>f (Quotient.mk _ (sourceRowMarkerAt σ L a z)))

def SourceCircleLabelsInjectiveAt (σ : B→ FramedShape) (κ : B→ Fin 3)
    (L : B⊕B→ℕ) (next : B→ B) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (f : Quotient (circleSetoidAt σ κ L next P)→ Z) : Prop:=
  ∀a,Function.Injective (fun z=>f (Quotient.mk _ (sourceCircleMarkerAt σ L a z)))

namespace SelectedCircles
variable {n k : ℕ}
section Split
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
  (b c : B⊕B) (hbc : b≠c) (e : Fin n) (f : Fin k)
  (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing
    (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates
    (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) e f side P)
  (next : B→ B)
local notation "D"=>MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c
local notation "lo"=>setLengths L b c n k
local notation "up"=>setLengths L b c (n+1) (k+1)
local notation "p"=>StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q"=>StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀"=>MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc n k P
local notation "Q"=>MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc (n+1) (k+1)
  (StationaryTwoWalkSource.rawInsert D p q side π P)
local notation "ER"=>insertedRowQuotientEquiv σ κ L b c hbc e f side π P hP
local notation "EC"=>insertedCircleQuotientEquiv σ κ L b c hbc next p q side π P
local notation "UpperR"=>Quotient (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) up Q)
local notation "LowerR"=>Quotient (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) lo P₀)
local notation "UpperC"=>Quotient (circleSetoidAt σ κ up next Q)
local notation "LowerC"=>Quotient (circleSetoidAt σ κ lo next P₀)

noncomputable def cleanSourceOldRowLabels (F : UpperR→ Z) : LowerR→ Z:=fun x=>F ((ER).symm (.inl x))
noncomputable def cleanSourceFreshRowLabel (F : UpperR→ Z) : Z:=F ((ER).symm (.inr 0))
noncomputable def cleanSourceOldCircleLabels (F : UpperC→ Z) : LowerC→ Z:=fun x=>F ((EC).symm (.inl x))
noncomputable def cleanSourceFreshCircleLabels (F : UpperC→ Z) : Fin 2→ Z:=fun u=>F ((EC).symm (.inr u))

theorem cleanSourceOldRowLabels_eval (F : UpperR→ Z)
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) lo) :
    F (Quotient.mk _ (cleanOldRow σ L b c hbc e f x))=
      cleanSourceOldRowLabels σ κ L b c hbc e f side π P hP F (Quotient.mk _ x):=by
  apply congrArg F
  have hh:=congrArg ((ER).symm) (insertedRowQuotientEquiv_old σ κ L b c hbc e f side π P hP x)
  simpa only [Equiv.symm_apply_apply] using hh

theorem cleanSourceFreshRowLabel_eval (F : UpperR→ Z) (j : Fin 2) :
    F (Quotient.mk _ (cleanFreshRow σ L b c hbc e f j))=
      cleanSourceFreshRowLabel σ κ L b c hbc e f side π P hP F:=by
  apply congrArg F
  have hh:=congrArg ((ER).symm) (insertedRowQuotientEquiv_fresh σ κ L b c hbc e f side π P hP j)
  simpa only [Equiv.symm_apply_apply] using hh

theorem cleanSourceOldCircleLabels_eval (F : UpperC→ Z) (x : CircleAt σ lo) :
    F (Quotient.mk _ (cleanOldCircle σ L b c hbc p q x))=
      cleanSourceOldCircleLabels σ κ L b c hbc e f side π P next F (Quotient.mk _ x):=by
  apply congrArg F
  have hh:=congrArg ((EC).symm) (insertedCircleQuotientEquiv_old σ κ L b c hbc next p q side π P x)
  simpa only [Equiv.symm_apply_apply] using hh

theorem cleanSourceFreshCircleLabels_eval (F : UpperC→ Z) (j u : Fin 2) :
    F (Quotient.mk _ (cleanFreshCircle σ L b c hbc p q j u))=
      cleanSourceFreshCircleLabels σ κ L b c hbc e f side π P next F
        (gramCorePathNewCoordinateLabel π (j,u)):=by
  apply congrArg F
  have hh:=congrArg ((EC).symm) (insertedCircleQuotientEquiv_fresh σ κ L b c hbc next p q side π P j u)
  simpa only [Equiv.symm_apply_apply] using hh

/-- Exact external numerical row exclusions. There are no fresh/fresh
row exclusions: distinct source walk indices give at most one fresh row
in any original source copy. -/
def CleanSourceExternalRows (F : UpperR→ Z) : Prop:=
  ∀a (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) lo) (j : Fin 2),
    sourceRowCopyAt σ lo x=some a→ sourceWalkCopy (if j=0 then b else c)=some a→
      cleanSourceOldRowLabels σ κ L b c hbc e f side π P hP F (Quotient.mk _ x)≠
        cleanSourceFreshRowLabel σ κ L b c hbc e f side π P hP F

def CleanSourceExternalCircles (F : UpperC→ Z) : Prop:=
  ∀a (x : CircleAt σ lo) (z : Fin 2×Fin 2),
    sourceCircleCopyAt σ lo x=some a→ sourceWalkCopy (if z.1=0 then b else c)=some a→
      cleanSourceOldCircleLabels σ κ L b c hbc e f side π P next F (Quotient.mk _ x)≠
        cleanSourceFreshCircleLabels σ κ L b c hbc e f side π P next F
          (gramCorePathNewCoordinateLabel π z)

include hP in
theorem clean_source_row_numeric_split (F : UpperR→ Z) :
    SourceRowLabelsInjectiveAt σ κ up Q F↔
      SourceRowLabelsInjectiveAt σ κ lo P₀
        (cleanSourceOldRowLabels σ κ L b c hbc e f side π P hP F)∧
      CleanSourceExternalRows σ κ L b c hbc e f side π P hP F:=by
  constructor
  · intro h
    have hs (a : B):= (protectedCopy_numerical_injective_iff
      (cleanPhysicalRowEquiv σ L b c hbc e f)
      (sourceRowCopyAt σ lo) (sourceRowCopyAt σ up)
      (fun j : Fin 2=>sourceWalkCopy (if j=0 then b else c))
      (fun x=>cleanSourceOldRowLabels σ κ L b c hbc e f side π P hP F (Quotient.mk _ x))
      (fun _ : Fin 2=>cleanSourceFreshRowLabel σ κ L b c hbc e f side π P hP F)
      (fun x=>F (Quotient.mk _ x)) a
      (cleanSourceOldRowLabels_eval σ κ L b c hbc e f side π P hP F)
      (cleanSourceFreshRowLabel_eval σ κ L b c hbc e f side π P hP F)
      (cleanOldRow_sourceCopy σ L b c hbc e f)
      (cleanFreshRow_sourceCopy σ L b c hbc e f)).mp
      ((sourceRowMarkerAt_injective_class_iff σ up a (fun x=>F (Quotient.mk _ x))).mp (h a))
    exact ⟨fun a=>(sourceRowMarkerAt_injective_class_iff σ lo a
      (fun x=>cleanSourceOldRowLabels σ κ L b c hbc e f side π P hP F (Quotient.mk _ x))).mpr
        (hs a).1,fun a=>(hs a).2.1⟩
  · rintro ⟨ho,he⟩ a
    apply (sourceRowMarkerAt_injective_class_iff σ up a (fun x=>F (Quotient.mk _ x))).mpr
    apply (protectedCopy_numerical_injective_iff
      (cleanPhysicalRowEquiv σ L b c hbc e f)
      (sourceRowCopyAt σ lo) (sourceRowCopyAt σ up)
      (fun j : Fin 2=>sourceWalkCopy (if j=0 then b else c))
      (fun x=>cleanSourceOldRowLabels σ κ L b c hbc e f side π P hP F (Quotient.mk _ x))
      (fun _ : Fin 2=>cleanSourceFreshRowLabel σ κ L b c hbc e f side π P hP F)
      (fun x=>F (Quotient.mk _ x)) a
      (cleanSourceOldRowLabels_eval σ κ L b c hbc e f side π P hP F)
      (cleanSourceFreshRowLabel_eval σ κ L b c hbc e f side π P hP F)
      (cleanOldRow_sourceCopy σ L b c hbc e f)
      (cleanFreshRow_sourceCopy σ L b c hbc e f)).mpr
    exact ⟨(sourceRowMarkerAt_injective_class_iff σ lo a
      (fun x=>cleanSourceOldRowLabels σ κ L b c hbc e f side π P hP F (Quotient.mk _ x))).mp
        (ho a),he a,fun j k hj hk _=>fresh_sourceRow_label_injective b c hbc a j k hj hk rfl⟩

theorem clean_source_circle_numeric_split (F : UpperC→ Z)
    (hfresh : Function.Injective (cleanSourceFreshCircleLabels σ κ L b c hbc e f side π P next F)) :
    SourceCircleLabelsInjectiveAt σ κ up next Q F↔
      SourceCircleLabelsInjectiveAt σ κ lo next P₀
        (cleanSourceOldCircleLabels σ κ L b c hbc e f side π P next F)∧
      CleanSourceExternalCircles σ κ L b c hbc e f side π P next F:=by
  have hs (a : B):=protectedCopy_numerical_injective_iff
    (cleanPhysicalCircleEquiv σ L b c hbc p q)
    (sourceCircleCopyAt σ lo) (sourceCircleCopyAt σ up)
    (fun z : Fin 2×Fin 2=>sourceWalkCopy (if z.1=0 then b else c))
    (fun x=>cleanSourceOldCircleLabels σ κ L b c hbc e f side π P next F (Quotient.mk _ x))
    (fun z=>cleanSourceFreshCircleLabels σ κ L b c hbc e f side π P next F
      (gramCorePathNewCoordinateLabel π z))
    (fun x=>F (Quotient.mk _ x)) a
    (cleanSourceOldCircleLabels_eval σ κ L b c hbc e f side π P next F)
    (fun z=>cleanSourceFreshCircleLabels_eval σ κ L b c hbc e f side π P next F z.1 z.2)
    (cleanOldCircle_sourceCopy σ L b c hbc p q)
    (fun z=>cleanFreshCircle_sourceCopy σ L b c hbc p q z.1 z.2)
  constructor
  · intro h
    have hh (a : B):=(hs a).mp
      ((sourceCircleMarkerAt_injective_class_iff σ up a (fun x=>F (Quotient.mk _ x))).mp (h a))
    exact ⟨fun a=>(sourceCircleMarkerAt_injective_class_iff σ lo a
      (fun x=>cleanSourceOldCircleLabels σ κ L b c hbc e f side π P next F (Quotient.mk _ x))).mpr
        (hh a).1,fun a=>(hh a).2.1⟩
  · rintro ⟨ho,he⟩ a
    apply (sourceCircleMarkerAt_injective_class_iff σ up a (fun x=>F (Quotient.mk _ x))).mpr
    apply (hs a).mpr
    exact ⟨(sourceCircleMarkerAt_injective_class_iff σ lo a
      (fun x=>cleanSourceOldCircleLabels σ κ L b c hbc e f side π P next F (Quotient.mk _ x))).mp
        (ho a),he a,fun z w hz hw hh=>fresh_sourceCircle_label_injective b c hbc a π z w hz hw (hfresh hh)⟩

end Split
end SelectedCircles
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `compact_port_transport` -/

section

/-! The actual full compact properness kernel splits into the SAME
lower original labels and one injective fresh coordinate pair. This is
an exact numerical predicate identity, independent of source injections
or collision histories. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.SelectedCircles
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {B : Type} [Fintype B] {n k d : ℕ}
section Proper
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
  (b c : B⊕B) (hbc : b≠c) (e : Fin n) (f : Fin k)
  (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing
    (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) n k)
  (next : B→ B)
local notation "D"=>MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c
local notation "fc"=>retainedFactorCircle σ L b c
local notation "U"=>retainedTrace σ L b c next
local notation "lo"=>setLengths L b c n k
local notation "up"=>setLengths L b c (n+1) (k+1)
local notation "p"=>StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q"=>StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀"=>MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc n k P
local notation "Q₀"=>StationaryTwoWalkSource.rawInsert D p q side π P
local notation "Q"=>MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc (n+1) (k+1) Q₀
local notation "EL"=>circleQuotientChartEquiv σ κ L b c hbc n k next P
local notation "EU"=>circleQuotientChartEquiv σ κ L b c hbc (n+1) (k+1) next Q₀
local notation "EP"=>StationaryTwoWalkSource.circleQuotientEquiv D fc U p q side π P
local notation "EC"=>insertedCircleQuotientEquiv σ κ L b c hbc next p q side π P

theorem clean_compact_port_proper_iff
    (F : Quotient (circleSetoidAt σ κ up next Q)→ Fin d) :
    CompactPortProperAt σ κ up next Q F↔
      CompactPortProperAt σ κ lo next P₀
        (cleanSourceOldCircleLabels σ κ L b c hbc e f side π P next F)∧
      Function.Injective (cleanSourceFreshCircleLabels σ κ L b c hbc e f side π P next F):=by
  have hold (z : Quotient (StationaryTwoWalkSource.circleSetoid D fc n k U P)) :
      (EC).symm (.inl (EL z))=EU ((EP).symm (.inl z)):=by
    apply (EC).injective
    rw [Equiv.apply_symm_apply]
    change Sum.inl (EL z)=(Equiv.sumCongr EL (Equiv.refl (Fin 2)))
      (EP ((EU).symm (EU ((EP).symm (.inl z)))))
    rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    rfl
  have hfresh (u : Fin 2) : (EC).symm (.inr u)=EU ((EP).symm (.inr u)):=by
    apply (EC).injective
    rw [Equiv.apply_symm_apply]
    change Sum.inr u=(Equiv.sumCongr EL (Equiv.refl (Fin 2)))
      (EP ((EU).symm (EU ((EP).symm (.inr u)))))
    rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    rfl
  have ho : (fun z=>F (EU ((EP).symm (.inl z))))=
      (fun z=>cleanSourceOldCircleLabels σ κ L b c hbc e f side π P next F (EL z)):=by
    funext z
    exact (congrArg F (hold z)).symm
  have hf : (fun u : Fin 2=>F (EU ((EP).symm (.inr u))))=
      cleanSourceFreshCircleLabels σ κ L b c hbc e f side π P next F:=by
    funext u
    exact (congrArg F (hfresh u)).symm
  have hu:=compactPortProperAt_chart_iff σ κ L b c hbc (n+1) (k+1) next Q₀ F
  have hl:=compactPortProperAt_chart_iff σ κ L b c hbc n k next P
    (cleanSourceOldCircleLabels σ κ L b c hbc e f side π P next F)
  have hs:=StationaryTwoWalkSource.circlePortPairs_clean_iff D fc U p q side π P
    (retainedPortPairs σ L b c) (fun z=>F (EU z))
  rw [ho,hf] at hs
  exact hu.trans (hs.trans (and_congr hl.symm Iff.rfl))

end Proper
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.SelectedCircles

end
