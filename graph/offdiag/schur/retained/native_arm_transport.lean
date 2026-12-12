import graph.offdiag.schur.retained.native_forest_numeric_family
import graph.stationary.source_native
import graph.multi.walk.gap_no_leading

/-! Actual arm-component and unselected-walk transport for the retained
native forest. Every original mate/color map is computed. No component
count, freshness or NoLeading gate is supplied as a transport oracle. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.NativePath
open InitialWrapHermite OriginalEstimatesProof GramRankOne
open SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
open StationaryGramSource.LeadingInterval
open VerticalRootPairGramWick.FreeInterval
  (IndependentLeadingGapArray IndependentLeadingGapLabels)
variable {K n t d m : ℕ}

def pathArm : ArmIndex K → ComponentPalette.Arm K
  | .inl _=>none
  | .inr b=>some b

def sourceArm (τ : Fin K → FramedShape) : SourceColor τ → ComponentPalette.Arm K
  | ⟨_,.inl _⟩=>none
  | ⟨b,.inr (.inl u)⟩=>if u=0 then none else some b
  | ⟨b,.inr (.inr _)⟩=>some b

def flatArm (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) : FlatFactor τ l → ComponentPalette.Arm K
  | .inl f=>sourceArm τ f
  | .inr ⟨a,_⟩=>pathArm a

theorem flatFactorEquiv_arm (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (f : FlatFactor τ l) :
    ComponentPalette.factorArm τ (LeftLength l) (RightLength l) (flatFactorEquiv τ l f)=flatArm τ l f := by
  rcases f with ⟨b,u|u|f⟩|⟨b|b,f⟩ <;> rfl

def nativeArm (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (a : ArmIndex K)
    (n : ℕ) : StationaryGramSource.Factor (RetainedFactor τ l a) n → ComponentPalette.Arm K
  | .inl (.inl f)=>sourceArm τ f
  | .inl (.inr ⟨b,_⟩)=>pathArm b
  | .inr _=>pathArm a

theorem factorChart_arm (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (n : ℕ) (f : StationaryGramSource.Factor (RetainedFactor τ l a) n) :
    ComponentPalette.factorArm τ (LeftLength (setLength l a n)) (RightLength (setLength l a n))
      (factorChart τ l a n f)=nativeArm τ l a n f := by
  change ComponentPalette.factorArm _ _ _
    (flatFactorEquiv _ _ (MultiWalkSource.OpenClean.factorEquiv l a n f))=_
  rw [flatFactorEquiv_arm]
  cases f with
  | inr f=>rfl
  | inl f=>cases f with
    | inl f=>rfl
    | inr f=>
      rcases f with ⟨b,e,u⟩
      by_cases hb:b=a
      · exact False.elim (by simpa [setLength,hb] using e.isLt)
      · change flatArm τ (setLength l a n)
          (MultiWalkSource.OpenClean.factorForward l a n (.inl (.inr ⟨b,(e,u)⟩)))=pathArm b
        rw [MultiWalkSource.OpenClean.factorForward,dite_eq_right hb]
        rfl

def nativeArmSetoid (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (a : ArmIndex K)
    (n : ℕ) (P : NativeRaw τ l a n) : Setoid (ComponentPalette.Arm K) :=
  Relation.EqvGen.setoid (fun x y=>∃z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l a) n),
    nativeArm τ l a n (P.val z).1=x ∧ nativeArm τ l a n z.1=y)

theorem armSetoid_chart (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (n : ℕ) (P : NativeRaw τ l a n) :
    ComponentPalette.armSetoid τ (LeftLength (setLength l a n)) (RightLength (setLength l a n))
      (rawChart τ l a n P)=nativeArmSetoid τ l a n P := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro x y h
    rcases h with ⟨z,rfl,rfl⟩
    obtain ⟨z,rfl⟩:=(slotChart τ l a n).surjective z
    have hm:=rawChart_mate τ l a n P z
    have hx : ComponentPalette.factorArm τ (LeftLength (setLength l a n))
        (RightLength (setLength l a n)) ((rawChart τ l a n P).val (slotChart τ l a n z)).1=
          nativeArm τ l a n (P.val z).1 :=
      (congrArg (fun w : ComponentPalette.Slot τ (LeftLength (setLength l a n))
        (RightLength (setLength l a n))=>ComponentPalette.factorArm _ _ _ w.1) hm).trans
        ((congrArg (ComponentPalette.factorArm τ (LeftLength (setLength l a n))
          (RightLength (setLength l a n))) (slotChart_factor τ l a n (P.val z))).trans
            (factorChart_arm τ l a n (P.val z).1))
    have hy : ComponentPalette.factorArm τ (LeftLength (setLength l a n))
        (RightLength (setLength l a n)) (slotChart τ l a n z).1=nativeArm τ l a n z.1 :=
      (congrArg (ComponentPalette.factorArm τ (LeftLength (setLength l a n))
        (RightLength (setLength l a n))) (slotChart_factor τ l a n z)).trans (factorChart_arm τ l a n z.1)
    exact Eq.mpr (congrArg₂ (nativeArmSetoid τ l a n P).r hx hy)
      (Relation.EqvGen.rel _ _ ⟨z,rfl,rfl⟩)
  · apply Setoid.eqvGen_le
    intro x y h
    rcases h with ⟨z,rfl,rfl⟩
    have h : (ComponentPalette.armSetoid τ (LeftLength (setLength l a n))
        (RightLength (setLength l a n)) (rawChart τ l a n P)).r
        (ComponentPalette.factorArm _ _ _ ((rawChart τ l a n P).val (slotChart τ l a n z)).1)
        (ComponentPalette.factorArm _ _ _ (slotChart τ l a n z).1) :=
      Relation.EqvGen.rel _ _ ⟨slotChart τ l a n z,rfl,rfl⟩
    simpa only [rawChart_mate,slotChart_factor,factorChart_arm] using h

theorem nativeArm_insertion_old (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (p : Fin (n+1)) (f : StationaryGramSource.Factor (RetainedFactor τ l a) n) :
    nativeArm τ l a (n+t) (StationaryGramSource.factorEquiv (t:=t) p (.inl f))=
      nativeArm τ l a n f := by
  cases f with
  | inl f=>cases f <;> rfl
  | inr f=>rfl

theorem nativeArm_insertion_new (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (p : Fin (n+1)) (f : GramTraceFactor t) :
    nativeArm τ l a (n+t) (StationaryGramSource.factorEquiv (t:=t) p (.inr f))=pathArm a := rfl

/-- All new mate joins are reflexive in the ACTUAL selected arm. -/
theorem nativeArmSetoid_rawInsert (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (p : Fin (n+1)) (Q : GramRawPairing t) (P : NativeRaw τ l a n) :
    nativeArmSetoid τ l a (n+t) (StationaryGramSource.rawInsert (retainedDegree τ l a) p Q P)=
      nativeArmSetoid τ l a n P := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro x y h
    rcases h with ⟨z,rfl,rfl⟩
    obtain ⟨z,rfl⟩:=(StationaryGramSource.slotEquiv (t:=t) (retainedDegree τ l a) p).surjective z
    cases z with
    | inl z=>
      rw [StationaryGramSource.rawInsert_old,
        StationaryGramSource.slotEquiv_old_factor,StationaryGramSource.slotEquiv_old_factor,
        nativeArm_insertion_old,nativeArm_insertion_old]
      exact Relation.EqvGen.rel _ _ ⟨z,rfl,rfl⟩
    | inr z=>
      rw [StationaryGramSource.rawInsert_new,
        StationaryGramSource.slotEquiv_new_factor,StationaryGramSource.slotEquiv_new_factor,
        nativeArm_insertion_new,nativeArm_insertion_new]
  · apply Setoid.eqvGen_le
    intro x y h
    rcases h with ⟨z,rfl,rfl⟩
    have h : (nativeArmSetoid τ l a (n+t)
        (StationaryGramSource.rawInsert (retainedDegree τ l a) p Q P)).r
        (nativeArm τ l a (n+t)
          ((StationaryGramSource.rawInsert (retainedDegree τ l a) p Q P).val
            (StationaryGramSource.slotEquiv (t:=t) (retainedDegree τ l a) p (.inl z))).1)
        (nativeArm τ l a (n+t)
          (StationaryGramSource.slotEquiv (t:=t) (retainedDegree τ l a) p (.inl z)).1) :=
      Relation.EqvGen.rel _ _
        ⟨StationaryGramSource.slotEquiv (t:=t) (retainedDegree τ l a) p (.inl z),rfl,rfl⟩
    simpa only [StationaryGramSource.rawInsert_old,StationaryGramSource.slotEquiv_old_factor,
      nativeArm_insertion_old] using h

theorem nativeArmSetoid_rawCast (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) {n n' : ℕ} (h : n=n') (P : NativeRaw τ l a n) :
    nativeArmSetoid τ l a n' (rawLengthCast (retainedDegree τ l a) h P)=
      nativeArmSetoid τ l a n P := by cases h;rfl

theorem nativeArmSetoid_leadingWord (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (n : ℕ) (p : Fin (n+1)) (t : ℕ) (Q : GramRootedLeadingWord t)
    (P : NativeRaw τ l a n) :
    nativeArmSetoid τ l a (n+t) (leadingRawGraft (retainedDegree τ l a) n p t Q P)=
      nativeArmSetoid τ l a n P := by
  cases t with
  | zero=>exact nativeArmSetoid_rawCast τ l a (Nat.add_zero n).symm P
  | succ t=>exact nativeArmSetoid_rawInsert τ l a p _ P

theorem nativeArmSetoid_gapArray (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (g total n : ℕ) (hg : g ≤ n+1)
    (B : IndependentLeadingGapArray g total) (P : NativeRaw τ l a n) :
    nativeArmSetoid τ l a (n+total)
      (leadingRawGapArrayInsert (retainedDegree τ l a) g total n hg B P)=
        nativeArmSetoid τ l a n P := by
  induction g generalizing total n with
  | zero=>cases total with
    | zero=>exact nativeArmSetoid_rawCast τ l a (Nat.add_zero n).symm P
    | succ total=>exact Empty.elim B
  | succ g ih=>
    let p : Fin (n+1):=⟨g,by omega⟩
    let R:=leadingRawGraft (retainedDegree τ l a) n p B.1.val B.2.1 P
    change nativeArmSetoid τ l a (n+total)
      (rawLengthCast (retainedDegree τ l a)
        (length_comp n total B.1.val (by have h:=B.1.isLt;omega))
        (leadingRawGapArrayInsert (retainedDegree τ l a) g (total-B.1.val)
          (n+B.1.val) (by omega) B.2.2 R))=_
    rw [nativeArmSetoid_rawCast,ih]
    exact nativeArmSetoid_leadingWord τ l a n p B.1.val B.2.1 P

theorem nativeForest_armSetoid (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (N : ℕ) (Z : NativeForest τ l a N) :
    ComponentPalette.armSetoid τ (LeftLength (setLength l a N)) (RightLength (setLength l a N))
      (rawChart τ l a N (nativeRawForestDecode (retainedDegree τ l a)
        (retainedFactorCircle τ l a) ⊥ Z).val)=
    ComponentPalette.armSetoid τ (LeftLength (setLength l a Z.1.val))
      (RightLength (setLength l a Z.1.val)) (rawChart τ l a Z.1.val Z.2.2.val.val) := by
  rw [armSetoid_chart,armSetoid_chart]
  change nativeArmSetoid τ l a N
    (rawLengthCast (retainedDegree τ l a) (nativeRawForestLengthEq N Z.1)
      (leadingRawGapArrayInsert (retainedDegree τ l a) (Z.1.val+1) (N-Z.1.val)
        Z.1.val le_rfl Z.2.1 Z.2.2.val.val))=_
  rw [nativeArmSetoid_rawCast,nativeArmSetoid_gapArray]

theorem nativeForest_component_card (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (N : ℕ) (Z : NativeForest τ l a N) :
    Nat.card (ComponentPalette.Component τ (LeftLength (setLength l a N))
      (RightLength (setLength l a N)) (rawChart τ l a N
        (nativeRawForestDecode (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ Z).val))=
    Nat.card (ComponentPalette.Component τ (LeftLength (setLength l a Z.1.val))
      (RightLength (setLength l a Z.1.val)) (rawChart τ l a Z.1.val Z.2.2.val.val)) := by
  change Nat.card (Quotient _)=Nat.card (Quotient _)
  rw [nativeForest_armSetoid]

/-- The actual old-slot embedding of the full flat retained model. -/
noncomputable def arrayOldFlatSlots (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (g total n : ℕ) (hg : g ≤ n+1) (B : IndependentLeadingGapArray g total) :
    GlobalSlots (MultiWalkSource.degree (sourceDegree τ) (setLength l a n)) ↪
      GlobalSlots (MultiWalkSource.degree (sourceDegree τ) (setLength l a (n+total))) :=
  (MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ) l a n).symm.toEmbedding.trans
    ((leadingArrayOldSlots (retainedDegree τ l a) g total n hg B).trans
      (MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ) l a (n+total)).toEmbedding)

theorem arrayOldFlatSlots_mate (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (g total n : ℕ) (hg : g ≤ n+1) (B : IndependentLeadingGapArray g total)
    (P : NativeRaw τ l a n)
    (z : GlobalSlots (MultiWalkSource.degree (sourceDegree τ) (setLength l a n))) :
    (MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a (n+total)
      (leadingRawGapArrayInsert (retainedDegree τ l a) g total n hg B P)).val
        (arrayOldFlatSlots τ l a g total n hg B z)=
      arrayOldFlatSlots τ l a g total n hg B
        ((MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a n P).val z) := by
  let E0:=MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ) l a n
  let E1:=MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ) l a (n+total)
  let H:=leadingArrayOldSlots (retainedDegree τ l a) g total n hg B
  let Q:=leadingRawGapArrayInsert (retainedDegree τ l a) g total n hg B P
  have hm:=MultiWalkSource.OpenClean.rawPairingEquiv_mate (sourceDegree τ) l a n P ((E0).symm z)
  have hback : (E0).symm ((MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a n P).val z)=
      P.val ((E0).symm z) := by
    have hh:=(congrArg (fun w=>(MultiWalkSource.OpenClean.rawPairingEquiv
      (sourceDegree τ) l a n P).val w) ((E0).apply_symm_apply z)).symm.trans hm
    exact (congrArg (E0).symm hh).trans ((E0).symm_apply_apply _)
  change (MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a (n+total) Q).val
    (E1 (H ((E0).symm z)))=E1 (H ((E0).symm
      ((MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a n P).val z)))
  exact (MultiWalkSource.OpenClean.rawPairingEquiv_mate (sourceDegree τ) l a (n+total) Q
    (H ((E0).symm z))).trans ((congrArg E1
      (leadingRawGapArrayInsert_old_mate (retainedDegree τ l a) g total n hg B P ((E0).symm z))).trans
        (congrArg (fun w=>E1 (H w)) hback.symm))

private theorem slot_ext {F : Type} {r : F→ℕ} (z w : GlobalSlots r)
    (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨f,u⟩;rcases w with ⟨g,v⟩
  change f=g at hf;subst g
  have h : u=v:=Fin.ext hv
  cases h;rfl

private noncomputable def otherRetainedSlot (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a b : ArmIndex K) (k : ℕ) (e : Fin (setLength l a 0 b)) (u : Fin 4) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree τ l a) k) :=
  ⟨.inl (.inr ⟨b,(e,u)⟩),⟨0,by change 0 < 1;omega⟩⟩

private theorem otherRetainedSlot_chart (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a b : ArmIndex K) (hb : b ≠ a) (k : ℕ) (e : Fin (setLength l a 0 b)) (u : Fin 4) :
    MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ) l a k (otherRetainedSlot τ l a b k e u)=
      (⟨.inr ⟨b,(Fin.cast ((setLength_other l a b 0 hb).trans
        (setLength_other l a b k hb).symm) e,u)⟩,⟨0,by change 0 < 1;omega⟩⟩ :
          GlobalSlots (MultiWalkSource.degree (sourceDegree τ) (setLength l a k))) := by
  apply slot_ext
  · change MultiWalkSource.OpenClean.factorForward l a k (.inl (.inr ⟨b,(e,u)⟩))=_
    simp only [MultiWalkSource.OpenClean.factorForward,dite_eq_right hb]
    rfl
  · rfl

theorem arrayOldFlatSlots_other_fourPort (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a b : ArmIndex K) (hb : b ≠ a) (g total n : ℕ) (hg : g ≤ n+1)
    (B : IndependentLeadingGapArray g total) (e : Fin (setLength l a n b)) (u : Fin 4) :
    arrayOldFlatSlots τ l a g total n hg B ⟨.inr ⟨b,(e,u)⟩,⟨0,by change 0 < 1;omega⟩⟩=
      (⟨.inr ⟨b,(Fin.cast ((setLength_other l a b n hb).trans
        (setLength_other l a b (n+total) hb).symm) e,u)⟩,⟨0,by change 0 < 1;omega⟩⟩ :
          GlobalSlots (MultiWalkSource.degree (sourceDegree τ) (setLength l a (n+total)))) := by
  let e0 : Fin (setLength l a 0 b):=⟨e.val,by
    simpa only [setLength_other l a b n hb,setLength_other l a b 0 hb] using e.isLt⟩
  let E0:=MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ) l a n
  let E1:=MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ) l a (n+total)
  let H:=leadingArrayOldSlots (retainedDegree τ l a) g total n hg B
  let z:=otherRetainedSlot τ l a b n e0 u
  let z':=otherRetainedSlot τ l a b (n+total) e0 u
  let w : GlobalSlots (MultiWalkSource.degree (sourceDegree τ) (setLength l a n)):=
    ⟨.inr ⟨b,(e,u)⟩,⟨0,by change 0 < 1;omega⟩⟩
  have hlo : E0 z=w := (otherRetainedSlot_chart τ l a b hb n e0 u).trans (by apply slot_ext <;> rfl)
  have hback : (E0).symm w=z := (congrArg (E0).symm hlo.symm).trans ((E0).symm_apply_apply z)
  have hsource : H z=z' := leadingArrayOldSlots_source (retainedDegree τ l a)
    g total n hg B (.inr ⟨b,(e0,u)⟩) ⟨0,by change 0 < 1;omega⟩
  change E1 (H ((E0).symm w))=_
  exact (congrArg (fun v=>E1 (H v)) hback).trans ((congrArg E1 hsource).trans
    ((otherRetainedSlot_chart τ l a b hb (n+total) e0 u).trans (by apply slot_ext <;> rfl)))

/-- Every old unselected positive interval and its induced raw matching
is transported, not merely a label count or one chosen endpoint. -/
theorem array_other_noLeading_iff (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a b : ArmIndex K) (hb : b ≠ a) (g total n : ℕ) (hg : g ≤ n+1)
    (B : IndependentLeadingGapArray g total) (P : NativeRaw τ l a n) :
    MultiWalkSource.NoLeadingWalk (sourceDegree τ) (setLength l a (n+total))
      (MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a (n+total)
        (leadingRawGapArrayInsert (retainedDegree τ l a) g total n hg B P)) b  ↔ 
    MultiWalkSource.NoLeadingWalk (sourceDegree τ) (setLength l a n)
      (MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a n P) b := by
  let lo:=setLength l a n
  let up:=setLength l a (n+total)
  let hn : lo b=up b:=(setLength_other l a b n hb).trans (setLength_other l a b (n+total) hb).symm
  apply MultiWalkSource.OpenClean.noLeadingWalk_transport_iff (sourceDegree τ) lo up b b _ _
    (arrayOldFlatSlots τ l a g total n hg B) hn ?_ (arrayOldFlatSlots_mate τ l a g total n hg B P)
  intro J z
  let H:=MultiWalkSource.OpenClean.siteLengthEquiv hn J
  let hH:=MultiWalkSource.OpenClean.siteLengthEquiv_length hn J
  let E:=gramWickSlotLengthCast hH
  have he : edge H z.1.1=Fin.cast hn (edge J (E z).1.1) := by
    apply Fin.ext
    change H.start+z.1.1.val=J.start+(E z).1.1.val
    rw [MultiWalkSource.OpenClean.siteLengthEquiv_start]
    exact congrArg (fun k : ℕ=>J.start+k) (gramWickSlotLengthCast_edge_val hH z).symm
  have hp : z.1.2=(E z).1.2:=(gramWickSlotLengthCast_port hH z).symm
  have hs : MultiWalkSource.OpenClean.intervalSlot (sourceDegree τ) up b H z=
      (⟨.inr ⟨b,(Fin.cast hn (edge J (E z).1.1),(E z).1.2)⟩,⟨0,by change 0 < 1;omega⟩⟩ :
        GlobalSlots (MultiWalkSource.degree (sourceDegree τ) up)) :=
    congrArg (fun eu : Fin (up b)×Fin 4=>
      (⟨.inr ⟨b,eu⟩,⟨0,by change 0 < 1;omega⟩⟩ : GlobalSlots
        (MultiWalkSource.degree (sourceDegree τ) up))) (Prod.ext he hp)
  exact hs.trans (arrayOldFlatSlots_other_fourPort τ l a b hb g total n hg B
    (edge J (E z).1.1) (E z).1.2).symm

theorem nativeForest_other_noLeading_iff (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a b : ArmIndex K) (hb : b ≠ a) (N : ℕ) (Z : NativeForest τ l a N) :
    MultiWalkSource.NoLeadingWalk (sourceDegree τ) (setLength l a N)
      (MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a N
        (nativeRawForestDecode (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ Z).val) b  ↔ 
    MultiWalkSource.NoLeadingWalk (sourceDegree τ) (setLength l a Z.1.val)
      (MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a Z.1.val Z.2.2.val.val) b := by
  change MultiWalkSource.NoLeadingWalk _ _
    (MultiWalkSource.OpenClean.rawPairingEquiv _ _ _ _
      (rawLengthCast (retainedDegree τ l a) (nativeRawForestLengthEq N Z.1)
        (leadingRawGapArrayInsert (retainedDegree τ l a) (Z.1.val+1) (N-Z.1.val)
          Z.1.val le_rfl Z.2.1 Z.2.2.val.val))) b  ↔  _
  have hc {k k' : ℕ} (h:k=k') (P:NativeRaw τ l a k) :
      MultiWalkSource.NoLeadingWalk (sourceDegree τ) (setLength l a k')
        (MultiWalkSource.OpenClean.rawPairingEquiv _ _ _ _ (rawLengthCast (retainedDegree τ l a) h P)) b  ↔ 
      MultiWalkSource.NoLeadingWalk (sourceDegree τ) (setLength l a k)
        (MultiWalkSource.OpenClean.rawPairingEquiv _ _ _ _ P) b := by cases h;rfl
  rw [hc]
  exact array_other_noLeading_iff τ l a b hb _ _ _ _ _ _

/-- Previously reduced arms keep their actual NoLeading gate. -/
theorem nativeForest_noLeadingOn_iff (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (S : Finset (ArmIndex K)) (ha : a∉S) (N : ℕ) (Z : NativeForest τ l a N) :
    (∀b∈S,MultiWalkSource.NoLeadingWalk (sourceDegree τ) (setLength l a N)
      (MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a N
        (nativeRawForestDecode (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ Z).val) b)  ↔ 
    (∀b∈S,MultiWalkSource.NoLeadingWalk (sourceDegree τ) (setLength l a Z.1.val)
      (MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a Z.1.val Z.2.2.val.val) b) := by
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hb
  exact nativeForest_other_noLeading_iff τ l a b (fun h=>ha (h ▸ hb)) N Z

end EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.NativePath
