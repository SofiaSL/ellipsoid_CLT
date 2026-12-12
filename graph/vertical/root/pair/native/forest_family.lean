import graph.vertical.root.pair.native.forest
import graph.vertical.root.pair.leading.interval_other_graft
import graph.vertical.root.pair.native.forest_numeric_rebuild
import graph.vertical.root.pair.native.graft_residual_length

/-!
# Forest family

This module collects the following parts, each in its own section:

- `forest_leading_lift`: Actual leading intervals and their retained original slots survive all independent gap insertions and the fixed finite-copy writer.
- `forest_residual_no_leading`: The computed residual of the maximal actual forest has no further leading interval. Any such interval would lift through the genuine native writer while retaining an original residual slot; its true m
- `forest_unwritten_frontier`: An unwritten copy retains its genuine original leading-start frontier through every actual native prefix. Each inverse interval has its original literal start; the finite copy order is computed rather
- `forest_joint_recovery`: Joint recovery for the whole finite-copy writer with fixed residual lengths. It recovers every native array, every numerical local label and the complete proper residual word. Prefix recovery uses dep
- `forest_family`: A genuine independent native family for a fixed complete mixed-word length. The only variable length data are the actual bounded residual lengths; all gap counts and inserted totals are then computed.
-/

/-! ## `forest_leading_lift` -/

section

/-! Actual leading intervals and their retained original slots survive
all independent gap insertions and the fixed finite-copy writer. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar

 theorem leadingNumericGraft_lift_leading_any (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {l : B → ℕ} {d m : ℕ} (b : B) (p : Fin (l b+1))
    (t : ℕ) (C : GramRootedLeadingWord t) (F : LeadingWordLabels d m t C)
    (X : Word τ k next d m l) (I : LinearSite l) (hI : LeadingAt τ k next X.1 X.2 I) :
    ∃ J : LinearSite (growLength l b t),
      LeadingAt τ k next (leadingNumericGraft τ k l next b p t C F X).1
        (leadingNumericGraft τ k l next b p t C F X).2 J ∧
      ∀ z : GlobalSlots (productDegree τ k l),On τ k I z →
        On τ k J (leadingRawOldSlots τ k l b p t C z) := by
  by_cases hc : I.1=b
  · subst b
    exact leadingNumericGraft_lift_leading τ k next I p t C F X hI
  · exact leadingNumericGraft_other_lift_leading τ k next I b hc p t C F X hI

 theorem leadingNumericGapArrayInsert_lift_leading (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} (b : B) (r n : ℕ) (l : B → ℕ) (hr : r ≤ l b+1)
    (C : IndependentLeadingGapArray r n) (F : IndependentLeadingGapLabels d m r n C)
    (X : Word τ k next d m l) (I : LinearSite l) (hI : LeadingAt τ k next X.1 X.2 I) :
    ∃ J : LinearSite (growLength l b n),
      LeadingAt τ k next (leadingNumericGapArrayInsert τ k next b r n l hr C F X).1
        (leadingNumericGapArrayInsert τ k next b r n l hr C F X).2 J ∧
      ∀ z : GlobalSlots (productDegree τ k l),On τ k I z →
        On τ k J (leadingArrayOldSlots τ k b r n l hr C z) := by
  induction r generalizing n l with
  | zero =>
    cases n with
    | zero =>
      let h:=(growLength_zero l b).symm
      refine ⟨siteLengthCast h I,(wordCast_leading_iff τ k next h X I).mpr hI,?_⟩
      intro z hz
      exact (siteLengthCast_on_iff τ k h I z).mpr hz
    | succ n => exact Empty.elim C
  | succ r ih =>
    let p : Fin (l b+1):=⟨r,by omega⟩
    let Y:=leadingNumericGraft τ k l next b p C.1.val C.2.1 F.1 X
    let hr' : r ≤ growLength l b C.1.val b+1:=by rw [growLength_same];omega
    let Z:=leadingNumericGapArrayInsert τ k next b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 F.2 Y
    let h:=growLength_comp_of_le l b n C.1.val (by have h:=C.1.isLt;omega)
    obtain ⟨J,hJ,hOnJ⟩:=leadingNumericGraft_lift_leading_any τ k next b p C.1.val C.2.1 F.1 X I hI
    obtain ⟨K,hK,hOnK⟩:=ih (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 F.2 Y J hJ
    refine ⟨siteLengthCast h K,(wordCast_leading_iff τ k next h Z K).mpr hK,?_⟩
    intro z hz
    exact (siteLengthCast_on_iff τ k h K _).mpr
      (hOnK (leadingRawOldSlots τ k l b p C.1.val C.2.1 z) (hOnJ z hz))

 theorem nativeForestNumericAux_lift_leading (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) (q n : B → ℕ) (C : NativeForestArrays q n) {d m : ℕ}
    (r : ℕ) (hr : r ≤ Fintype.card B) (F : NativeForestLabels q n C d m r hr)
    (X : Word τ k next d m q) (I : LinearSite q) (hI : LeadingAt τ k next X.1 X.2 I) :
    ∃ J : LinearSite (nativeCopyLength q n r),
      LeadingAt τ k next (nativeForestNumericAux τ k next q n C r hr F X).1
        (nativeForestNumericAux τ k next q n C r hr F X).2 J ∧
      ∀ z : GlobalSlots (productDegree τ k q),On τ k I z →
        On τ k J (nativeForestOldSlotsAux τ k q n C r hr z) := by
  induction r with
  | zero =>
    let h:=(nativeCopyLength_zero q n).symm
    refine ⟨siteLengthCast h I,(wordCast_leading_iff τ k next h X I).mpr hI,?_⟩
    intro z hz
    exact (siteLengthCast_on_iff τ k h I z).mpr hz
  | succ r ih =>
    let h0 : r ≤ Fintype.card B:=by omega
    let hb : r < Fintype.card B:=by omega
    let b : B:=nativeCopy ⟨r,hb⟩
    let hG : q b+1 ≤ nativeCopyLength q n r b+1:=by have h:=nativeCopyLength_ge q n r b;omega
    let Y:=nativeForestNumericAux τ k next q n C r h0 (fun i=>F i.castSucc) X
    let Z:=leadingNumericGapArrayInsert τ k next b (q b+1) (n b) (nativeCopyLength q n r) hG (C b) (F (Fin.last r)) Y
    let h:=nativeCopyLength_step q n r hb
    obtain ⟨J,hJ,hOnJ⟩:=ih h0 (fun i=>F i.castSucc)
    obtain ⟨K,hK,hOnK⟩:=leadingNumericGapArrayInsert_lift_leading τ k next b
      (q b+1) (n b) (nativeCopyLength q n r) hG (C b) (F (Fin.last r)) Y J hJ
    refine ⟨siteLengthCast h K,(wordCast_leading_iff τ k next h Z K).mpr hK,?_⟩
    intro z hz
    exact (siteLengthCast_on_iff τ k h K _).mpr
      (hOnK (nativeForestOldSlotsAux τ k q n C r h0 z) (hOnJ z hz))

 theorem nativeForestWord_lift_leading (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) (q n : B → ℕ) (C : NativeForestArrays q n) {d m : ℕ}
    (F : NativeForestLabels q n C d m (Fintype.card B) le_rfl)
    (X : Word τ k next d m q) (I : LinearSite q) (hI : LeadingAt τ k next X.1 X.2 I) :
    ∃ J : LinearSite (fun b=>q b+n b),
      LeadingAt τ k next (nativeForestWord τ k next q n C F X).1
        (nativeForestWord τ k next q n C F X).2 J ∧
      ∀ z : GlobalSlots (productDegree τ k q),On τ k I z →
        On τ k J (nativeForestOldSlots τ k q n C z) := by
  let Y:=nativeForestNumericAux τ k next q n C _ le_rfl F X
  obtain ⟨J,hJ,hOn⟩:=nativeForestNumericAux_lift_leading τ k next q n C _ le_rfl F X I hI
  refine ⟨siteLengthCast (nativeCopyLength_full q n) J,
    (wordCast_leading_iff τ k next (nativeCopyLength_full q n) Y J).mpr hJ,?_⟩
  intro z hz
  exact (siteLengthCast_on_iff τ k (nativeCopyLength_full q n) J _).mpr (hOn z hz)

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_residual_no_leading` -/

section

/-! The computed residual of the maximal actual forest has no further
leading interval. Any such interval would lift through the genuine
native writer while retaining an original residual slot; its true maximal
owner would then delete that same retained slot, a contradiction. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar

 def NoLeadingWord (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) : Prop :=
  ∀ I : LinearSite l,¬LeadingAt τ k next X.1 X.2 I

 omit [Fintype B] in
 theorem NoLeadingWord.startLowerBound (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l)
    (hX : NoLeadingWord τ k next X) (b : B) (r : ℕ) :
    LeadingStartLowerBound τ k next X b r := by
  intro I _ hI
  exact False.elim (hX I hI)

 omit [Fintype B] in
 theorem on_mono_inside (τ : B → FramedShape) (k : B → Fin 3) {l : B → ℕ}
    (I J : LinearSite l) (hIJ : Inside I J) (z : GlobalSlots (productDegree τ k l))
    (hz : On τ k I z) : On τ k J z := by
  rcases hIJ with ⟨hc,hs,ht⟩
  rcases I with ⟨b,I⟩
  rcases J with ⟨c,J⟩
  change b=c at hc
  subst c
  obtain ⟨e,u,he,ha,hb⟩:=(on_iff τ k (⟨b,I⟩ : LinearSite l) z).mp hz
  exact (on_iff τ k (⟨b,J⟩ : LinearSite l) z).mpr ⟨e,u,he,hs.trans ha,lt_of_lt_of_le hb ht⟩

section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

 theorem forestNativeWord_lower_noLeading
    (F : NativeForestLabels (forestResidualLength τ k next P X)
      (fun b=>l b-forestResidualLength τ k next P X b) (forestNativeGapArray τ k next P X)
      d m (Fintype.card B) le_rfl)
    (Y : Word τ k next d m (forestResidualLength τ k next P X))
    (he : forestNativeWord τ k next P X F Y=⟨P,X⟩) : NoLeadingWord τ k next Y := by
  intro I hI
  let q:=forestResidualLength τ k next P X
  let n : B → ℕ:=fun b=>l b-q b
  let C:=forestNativeGapArray τ k next P X
  let Z:=FreeInterval.nativeForestWord τ k next q n C F Y
  let h:=forestNativeLength τ k next P X
  obtain ⟨J,hJ,hOn⟩:=nativeForestWord_lift_leading τ k next q n C F Y I hI
  let K:=siteLengthCast h J
  have hK' : LeadingAt τ k next (wordCast τ k next h Z).1 (wordCast τ k next h Z).2 K :=
    (wordCast_leading_iff τ k next h Z J).mpr hJ
  have hK : LeadingAt τ k next P X K := by
    have hp:=congrArg (fun U : Word τ k next d m l=>LeadingAt τ k next U.1 U.2 K) he
    exact Eq.mp hp hK'
  let z : GramWickSlot I.length:=⟨(⟨0,I.length_pos⟩,0),0⟩
  let w:=slot τ k I z
  have hOnJ : On τ k J (nativeForestOldSlots τ k q n C w):=hOn w ⟨z,rfl⟩
  have hOnK' : On τ k K (slotLengthEquiv τ k h (nativeForestOldSlots τ k q n C w)) :=
    (siteLengthCast_on_iff τ k h J _).mpr hOnJ
  have hOnK : On τ k K (forestRetainedSlotMap τ k next P X w) :=
    Eq.mp (congrArg (fun v : GlobalSlots (productDegree τ k l)=>On τ k K v)
      (forestNativeOldSlots_eq τ k next P X w)) hOnK'
  obtain ⟨M,hM,hKM⟩:=exists_maximal_leading τ k next P X K hK
  have hn : ¬Removed τ k next P X (forestRetainedSlotMap τ k next P X w) :=
    (forestRetainedSlotMap_range_iff τ k next P X _).mp ⟨w,rfl⟩
  exact hn ⟨⟨M,hM⟩,on_mono_inside τ k K M hKM _ hOnK⟩

 theorem exists_forestNativeWord_noLeading_rebuild :
    ∃ F : NativeForestLabels (forestResidualLength τ k next P X)
      (fun b=>l b-forestResidualLength τ k next P X b) (forestNativeGapArray τ k next P X)
      d m (Fintype.card B) le_rfl,
      ∃ Y : Word τ k next d m (forestResidualLength τ k next P X),
        Y.1=forestResidualRaw τ k next P X ∧ NoLeadingWord τ k next Y ∧
          forestNativeWord τ k next P X F Y=⟨P,X⟩ := by
  obtain ⟨F,Y,hY,he⟩:=exists_forestNativeWord_rebuild τ k next P X
  exact ⟨F,Y,hY,forestNativeWord_lower_noLeading τ k next P X F Y he,he⟩

end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_unwritten_frontier` -/

section

/-! An unwritten copy retains its genuine original leading-start frontier
through every actual native prefix. Each inverse interval has its original
literal start; the finite copy order is computed rather than encoded. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar

 theorem leadingNumericGraft_other_startLowerBound (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) {l : B→ℕ} {d m : ℕ} (b c : B) (hne : c≠b)
    (p : Fin (l b+1)) (t : ℕ) (C : GramRootedLeadingWord t)
    (F : LeadingWordLabels d m t C) (X : Word τ k next d m l) (a : ℕ)
    (hf : LeadingStartLowerBound τ k next X c a) :
    LeadingStartLowerBound τ k next (leadingNumericGraft τ k l next b p t C F X) c a:=by
  cases t with
  | zero=>exact (wordCast_startLowerBound_iff τ k next (growLength_zero l b).symm X c a).mpr hf
  | succ t=>
    let Y:=leadingNumericGraft τ k l next b p (t+1) C F X
    intro J hc hJ
    have hneJ : J.1≠b:=fun he=>hne (hc.symm.trans he)
    let I:=otherUngraftSite b J hneJ
    have hI : LeadingAt τ k next X.1 X.2 I:=by
      apply (otherGraftSite_leading_iff τ k next I b hneJ p
        (gramMinimalConfigurationRaw C.val) X.1 X.2 Y.2).mp
      exact (otherGraftSite_ungraft b J hneJ).symm ▸ hJ
    exact hf I hc hI

 theorem leadingNumericGapArrayInsert_other_startLowerBound (τ : B→ FramedShape)
    (k : B→ Fin 3) (next : B→ B) {d m : ℕ} (b c : B) (hne : c≠b) (r n : ℕ)
    (l : B→ℕ) (hr : r≤ l b+1) (C : IndependentLeadingGapArray r n)
    (F : IndependentLeadingGapLabels d m r n C) (X : Word τ k next d m l) (a : ℕ)
    (hf : LeadingStartLowerBound τ k next X c a) :
    LeadingStartLowerBound τ k next (leadingNumericGapArrayInsert τ k next b r n l hr C F X) c a:=by
  induction r generalizing n l with
  | zero=>
    cases n with
    | zero=>exact (wordCast_startLowerBound_iff τ k next (growLength_zero l b).symm X c a).mpr hf
    | succ n=>exact Empty.elim C
  | succ r ih=>
    let p : Fin (l b+1):=⟨r,by omega⟩
    let Y:=leadingNumericGraft τ k l next b p C.1.val C.2.1 F.1 X
    have hY:=leadingNumericGraft_other_startLowerBound τ k next b c hne p C.1.val C.2.1 F.1 X a hf
    let hr' : r≤ growLength l b C.1.val b+1:=by rw [growLength_same];omega
    let Z:=leadingNumericGapArrayInsert τ k next b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 F.2 Y
    have hZ:=ih (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 F.2 Y hY
    let h:=growLength_comp_of_le l b n C.1.val (by have h:=C.1.isLt;omega)
    exact (wordCast_startLowerBound_iff τ k next h Z c a).mpr hZ

end FreeLinearInterval
namespace FreeInterval
open FreeLinearInterval ProtectedFreeEar

 theorem nativeForestNumericAux_unwritten_startLowerBound (τ : B→ FramedShape)
    (k : B→ Fin 3) (next : B→ B) (q n : B→ℕ) (C : NativeForestArrays q n)
    {d m : ℕ} (r : ℕ) (hr : r≤ Fintype.card B) (F : NativeForestLabels q n C d m r hr)
    (X : Word τ k next d m q) (c : B) (hc : r≤(nativeCopyRank c).val)
    (hf : LeadingStartLowerBound τ k next X c (q c+1)) :
    LeadingStartLowerBound τ k next (nativeForestNumericAux τ k next q n C r hr F X) c (q c+1):=by
  induction r with
  | zero=>exact (wordCast_startLowerBound_iff τ k next (nativeCopyLength_zero q n).symm X c (q c+1)).mpr hf
  | succ r ih=>
    let h0 : r≤ Fintype.card B:=by omega
    let hb : r< Fintype.card B:=by omega
    let b:=nativeCopy (B:=B) ⟨r,hb⟩
    have hne : c≠b:=by
      intro he
      have hcopy : (nativeCopyRank c).val=r:=by
        rw [he]
        exact congrArg Fin.val (nativeCopyRank_copy (B:=B) ⟨r,hb⟩)
      omega
    let Y:=nativeForestNumericAux τ k next q n C r h0 (fun i=>F i.castSucc) X
    have hY:=ih h0 (fun i=>F i.castSucc) (by omega : r≤(nativeCopyRank c).val)
    let hG : q b+1≤ nativeCopyLength q n r b+1:=by have h:=nativeCopyLength_ge q n r b;omega
    let Z:=leadingNumericGapArrayInsert τ k next b (q b+1) (n b) (nativeCopyLength q n r)
      hG (C b) (F (Fin.last r)) Y
    have hZ:=leadingNumericGapArrayInsert_other_startLowerBound τ k next b c hne (q b+1) (n b)
      (nativeCopyLength q n r) hG (C b) (F (Fin.last r)) Y (q c+1) hY
    exact (wordCast_startLowerBound_iff τ k next (nativeCopyLength_step q n r hb) Z c (q c+1)).mpr hZ

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_joint_recovery` -/

section

/-! Joint recovery for the whole finite-copy writer with fixed residual
lengths. It recovers every native array, every numerical local label and
the complete proper residual word. Prefix recovery uses dependent Sigma
labels only for the copies actually processed. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval
open ProtectedFreeEar FreeLinearInterval

 theorem nativeForestNumericAux_joint_recovery (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) (q n : B → ℕ) (C D : NativeForestArrays q n) {d m : ℕ}
    (r : ℕ) (hr : r ≤ Fintype.card B) (F : NativeForestLabels q n C d m r hr)
    (G : NativeForestLabels q n D d m r hr) (X Y : Word τ k next d m q)
    (hX : ∀c,LeadingStartLowerBound τ k next X c (q c+1))
    (hY : ∀c,LeadingStartLowerBound τ k next Y c (q c+1))
    (he : nativeForestNumericAux τ k next q n C r hr F X=nativeForestNumericAux τ k next q n D r hr G Y) :
    X=Y ∧ ∀i : Fin r,
      (⟨C (nativeCopy (Fin.castLE hr i)),F i⟩ :
        ΣA : IndependentLeadingGapArray (q (nativeCopy (Fin.castLE hr i))+1) (n (nativeCopy (Fin.castLE hr i))),
          IndependentLeadingGapLabels d m _ _ A)=⟨D (nativeCopy (Fin.castLE hr i)),G i⟩ := by
  induction r with
  | zero =>
    refine ⟨wordCast_injective τ k next (nativeCopyLength_zero q n).symm he,?_⟩
    intro i
    exact Fin.elim0 i
  | succ r ih =>
    let h0 : r ≤ Fintype.card B:=Nat.le_trans (Nat.le_succ r) hr
    let hb : r < Fintype.card B:=Nat.lt_of_lt_of_le (Nat.lt_succ_self r) hr
    let b : B:=nativeCopy ⟨r,hb⟩
    let hG : q b+1 ≤ nativeCopyLength q n r b+1:=Nat.succ_le_succ (nativeCopyLength_ge q n r b)
    let XC:=nativeForestNumericAux τ k next q n C r h0 (fun i=>F i.castSucc) X
    let YD:=nativeForestNumericAux τ k next q n D r h0 (fun i=>G i.castSucc) Y
    have hbr : r ≤ (nativeCopyRank b).val := by
      exact Nat.le_of_eq (congrArg Fin.val (nativeCopyRank_copy ⟨r,hb⟩)).symm
    have hf : LeadingStartLowerBound τ k next XC b (q b+1) :=
      nativeForestNumericAux_unwritten_startLowerBound τ k next q n C r h0
        (fun i=>F i.castSucc) X b hbr (hX b)
    have hg : LeadingStartLowerBound τ k next YD b (q b+1) :=
      nativeForestNumericAux_unwritten_startLowerBound τ k next q n D r h0
        (fun i=>G i.castSucc) Y b hbr (hY b)
    let h:=nativeCopyLength_step q n r hb
    change wordCast τ k next h
        (leadingNumericGapArrayInsert τ k next b (q b+1) (n b) (nativeCopyLength q n r) hG
          (C b) (F (Fin.last r)) XC)=
      wordCast τ k next h
        (leadingNumericGapArrayInsert τ k next b (q b+1) (n b) (nativeCopyLength q n r) hG
          (D b) (G (Fin.last r)) YD) at he
    have hlocal : (⟨C b,F (Fin.last r),⟨XC,hf⟩⟩ :
        NativeFrontierInput τ k next d m b (q b+1) (n b) (nativeCopyLength q n r))=
      ⟨D b,G (Fin.last r),⟨YD,hg⟩⟩ := by
      apply leadingNumericFrontierDecode_injective τ k next b (q b+1) (n b) (nativeCopyLength q n r) hG
      exact wordCast_injective τ k next h he
    have hlower : XC=YD:=congrArg (fun Z : NativeFrontierInput τ k next d m b
      (q b+1) (n b) (nativeCopyLength q n r)=>Z.2.2.val) hlocal
    have hhead : (⟨C b,F (Fin.last r)⟩ : ΣA : IndependentLeadingGapArray (q b+1) (n b),
        IndependentLeadingGapLabels d m _ _ A)=⟨D b,G (Fin.last r)⟩ :=
      congrArg (fun Z : NativeFrontierInput τ k next d m b (q b+1) (n b) (nativeCopyLength q n r)=>
        (⟨Z.1,Z.2.1⟩ : ΣA : IndependentLeadingGapArray (q b+1) (n b),IndependentLeadingGapLabels d m _ _ A)) hlocal
    obtain ⟨hXY,hlabels⟩:=ih h0 (fun i=>F i.castSucc) (fun i=>G i.castSucc) hlower
    refine ⟨hXY,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · exact hhead
    · exact hlabels j

abbrev NativeForestFrontierInput (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    (d m : ℕ) (q n : B → ℕ) :=
  ΣC : NativeForestArrays q n,NativeForestLabels q n C d m (Fintype.card B) le_rfl ×
    {X : Word τ k next d m q // ∀c,LeadingStartLowerBound τ k next X c (q c+1)}

noncomputable def nativeForestFrontierDecode (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} (q n : B → ℕ) (Z : NativeForestFrontierInput τ k next d m q n) :
    Word τ k next d m (fun b=>q b+n b) :=
  nativeForestWord τ k next q n Z.1 Z.2.1 Z.2.2.val

 theorem nativeForestFrontierDecode_injective (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} (q n : B → ℕ) :
    Function.Injective (nativeForestFrontierDecode τ k next (d:=d) (m:=m) q n) := by
  rintro ⟨C,F,⟨X,hX⟩⟩ ⟨D,G,⟨Y,hY⟩⟩ he
  have he' : nativeForestNumericAux τ k next q n C _ le_rfl F X=
      nativeForestNumericAux τ k next q n D _ le_rfl G Y :=
    wordCast_injective τ k next (nativeCopyLength_full q n) he
  obtain ⟨hXY,hlabels⟩:=nativeForestNumericAux_joint_recovery τ k next q n C D _ le_rfl F G X Y hX hY he'
  have hCD : C=D := by
    funext c
    obtain ⟨i,hi⟩:=(Fintype.equivFin B).symm.surjective c
    have hc:=congrArg Sigma.fst (hlabels i)
    change C ((Fintype.equivFin B).symm i)=D ((Fintype.equivFin B).symm i) at hc
    exact hi ▸ hc
  cases hCD
  have hFG : F=G := by
    funext i
    exact eq_of_heq (Sigma.mk.inj (hlabels i)).2
  cases hFG
  cases hXY
  rfl

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_family` -/

section

/-! A genuine independent native family for a fixed complete mixed-word
length. The only variable length data are the actual bounded residual
lengths; all gap counts and inserted totals are then computed. There is
no erasure order, placement, or original-raw reconstruction field. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval
open ProtectedFreeEar FreeLinearInterval

omit [Fintype B] in
abbrev NativeForestFamily (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    (d m : ℕ) (l : B → ℕ) :=
  Σq : (b : B) → Fin (l b+1),NativeForestFrontierInput τ k next d m
    (fun b=>(q b).val) (fun b=>l b-(q b).val)

 omit [Fintype B] in
 theorem nativeForestFamilyLength (l : B → ℕ) (q : (b : B) → Fin (l b+1)) :
    (fun b=>(q b).val+(l b-(q b).val))=l := by
  funext b
  have hb:=(q b).isLt
  omega

noncomputable def nativeForestFamilyDecode (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} (l : B → ℕ) (Z : NativeForestFamily τ k next d m l) :
    Word τ k next d m l :=
  wordCast τ k next (nativeForestFamilyLength l Z.1)
    (nativeForestFrontierDecode τ k next (fun b=>(Z.1 b).val) (fun b=>l b-(Z.1 b).val) Z.2)

 theorem nativeForestFamilyDecode_surjective (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} (l : B → ℕ) :
    Function.Surjective (nativeForestFamilyDecode τ k next (d:=d) (m:=m) l) := by
  rintro ⟨P,X⟩
  let q : (b : B) → Fin (l b+1):=fun b=>⟨forestResidualLength τ k next P X b,by
    have h:=Finset.card_le_univ (forestRetainedEdges τ k next P X b)
    have hb : forestResidualLength τ k next P X b ≤ l b:=by
      change (forestRetainedEdges τ k next P X b).card ≤ l b
      simpa only [Fintype.card_fin] using h
    omega⟩
  obtain ⟨F,Y,hY,hNo,he⟩:=exists_forestNativeWord_noLeading_rebuild τ k next P X
  let Z : NativeForestFrontierInput τ k next d m (fun b=>(q b).val) (fun b=>l b-(q b).val):=
    ⟨forestNativeGapArray τ k next P X,F,⟨Y,fun c=>NoLeadingWord.startLowerBound τ k next Y hNo c _⟩⟩
  exact ⟨⟨q,Z⟩,he⟩

 theorem nativeForestFamilyDecode_originalData (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} (l : B → ℕ) (Z : NativeForestFamily τ k next d m l) :
    originalData τ k next (nativeForestFamilyDecode τ k next l Z)=originalData τ k next Z.2.2.2.val :=
  (wordCast_originalData τ k next (nativeForestFamilyLength l Z.1) _).trans
    (nativeForestWord_originalData τ k next _ _ Z.2.1 Z.2.2.1 Z.2.2.2.val)

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
