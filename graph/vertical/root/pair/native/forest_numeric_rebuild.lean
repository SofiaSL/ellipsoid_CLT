import graph.vertical.root.pair.native.forest
import graph.vertical.root.pair.maximal.forest

/-!
# Forest numeric rebuild

This module collects the following parts, each in its own section:

- `forest_raw_rebuild`: The computed native array of every actual maximal leading forest rebuilds the SAME original raw matching. The proof compares the genuine retained/local slot partition, not a supplied decoder equation.
- `forest_numeric_rebuild`: Every genuine mixed word is the finite-copy native insertion of its computed maximal leading arrays, with admissible independent labels and a proper residual word. The original raw equation is proved 
-/

/-! ## `forest_raw_rebuild` -/

section

/-! The computed native array of every actual maximal leading forest
rebuilds the SAME original raw matching. The proof compares the genuine
retained/local slot partition, not a supplied decoder equation. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

 omit [Fintype B] in
 theorem forestNativeLength :
    (fun b=>forestResidualLength τ k next P X b+(l b-forestResidualLength τ k next P X b))=l := by
  funext b
  have hq : forestResidualLength τ k next P X b ≤ l b := by
    change (forestRetainedEdges τ k next P X b).card ≤ l b
    have h:=Finset.card_le_univ (forestRetainedEdges τ k next P X b)
    simpa only [Fintype.card_fin] using h
  omega

noncomputable def forestNativeRaw : RawPairing τ k l :=
  mixedRawLengthCast τ k (forestNativeLength τ k next P X)
    (nativeForestRaw τ k (forestResidualLength τ k next P X)
      (fun b=>l b-forestResidualLength τ k next P X b)
      (forestNativeGapArray τ k next P X) (forestResidualRaw τ k next P X))

omit [Fintype B] in
private theorem mixedSlot_ext {τ : B → FramedShape} {k : B → Fin 3} {l : B → ℕ}
    (z w : GlobalSlots (productDegree τ k l)) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨z,a⟩
  rcases w with ⟨w,b⟩
  change z=w at hf
  subst w
  have he : a=b := Fin.ext hv
  subst b
  rfl

 theorem forestNativeOldSlots_eq (z : GlobalSlots (productDegree τ k (forestResidualLength τ k next P X))) :
    slotLengthEquiv τ k (forestNativeLength τ k next P X)
      (nativeForestOldSlots τ k (forestResidualLength τ k next P X)
        (fun b=>l b-forestResidualLength τ k next P X b) (forestNativeGapArray τ k next P X) z)=
      forestRetainedSlotMap τ k next P X z := by
  let q:=forestResidualLength τ k next P X
  let n : B → ℕ:=fun b=>l b-q b
  let C:=forestNativeGapArray τ k next P X
  let h:=forestNativeLength τ k next P X
  rcases z with ⟨⟨c,f⟩,a⟩
  cases f with
  | inl f =>
    change slotLengthEquiv τ k h (nativeForestOldSlots τ k q n C (FreeInterval.sourceSlot τ k q c f a))=_
    exact (congrArg (slotLengthEquiv τ k h)
      (nativeForestOldSlots_sourceSlot τ k q n C c f a)).trans
        ((slotLengthEquiv_sourceSlot τ k h c f a).trans rfl)
  | inr e =>
    rcases e with ⟨e,u⟩
    have hz : (⟨⟨c,Sum.inr (e,u)⟩,a⟩ : GlobalSlots (productDegree τ k q))=gramSlot τ k c e u := by
      apply mixedSlot_ext
      · rfl
      · have ha:=a.isLt
        change a.val<1 at ha
        change a.val=0
        omega
    rw [hz]
    obtain ⟨f,hf,hfv⟩:=nativeForestOldSlots_gramSlot τ k q n C c e u
    rw [hf,slotLengthEquiv_gramSlot]
    have hp:=forestNativeGapArray_retained_position τ k next P X c e
    have he : Fin.cast (congrFun h c) f=forestRetainedEmbedding τ k next P X c e := by
      apply Fin.ext
      change f.val=(forestRetainedEmbedding τ k next P X c e).val
      change f.val+1=gramOrderedGapArraySourceMap _ _
        (gramRestrictedGapArrayEmbed _ _ (fun _=>false) (forestNativeGapArray τ k next P X c)) (e.val+1) at hfv
      omega
    rw [he]
    rfl

private theorem rootedLeadingMate_positive {t : ℕ} (ht : 0< t) (C : GramZeroDefectSlice t)
    (z : GramWickSlot t) :
    rootedLeadingMate t (rootedLeadingWordOfPositive ht C) z=(gramMinimalConfigurationRaw C.val).val z := by
  cases t with
  | zero => exact False.elim ((Nat.lt_irrefl 0) ht)
  | succ t => rfl

noncomputable def forestNativeLocalSlot (I : MaximalSite τ k next P X) (z : GramWickSlot I.val.length) :
    GlobalSlots (productDegree τ k l) :=
  slotLengthEquiv τ k (forestNativeLength τ k next P X)
    (nativeForestLocalSlot τ k (forestResidualLength τ k next P X)
      (fun b=>l b-forestResidualLength τ k next P X b) (forestNativeGapArray τ k next P X)
      I.val.1 (maximalGapAt τ k next P X I.val.1 I rfl)
      ⟨I.val.length,maximalLocalWord τ k next P X I⟩
      ((forestNativeGapArray_lookup τ k next P X I.val.1 _).trans
        (forestGapWord_at_maximal τ k next P X I.val.1 I rfl)) z)

 theorem forestNativeLocalSlot_eq (I : MaximalSite τ k next P X) (z : GramWickSlot I.val.length) :
    forestNativeLocalSlot τ k next P X I z=slot τ k I.val z := by
  let q:=forestResidualLength τ k next P X
  let n : B → ℕ:=fun b=>l b-q b
  let C:=forestNativeGapArray τ k next P X
  let c:=I.val.1
  let j:=maximalGapAt τ k next P X c I rfl
  let W : Σt : ℕ,GramRootedLeadingWord t:=⟨I.val.length,maximalLocalWord τ k next P X I⟩
  let hw : independentLeadingGapLookup (C c) j=W :=
    (forestNativeGapArray_lookup τ k next P X c j).trans
      (forestGapWord_at_maximal τ k next P X c I rfl)
  have hb:=maximalGapAt_boundaries τ k next P X c I rfl
  have hs : j.val+independentLeadingGapPrefix (q c+1) (n c) (C c) j.val=I.val.start :=
    (independentLeadingGapSourceMap_eq_prefix _ _ (C c) j.val (Nat.le_of_lt j.isLt)).symm.trans
      ((forestNativeGapArray_source_position τ k next P X c j).trans hb.1)
  let e:=nativeForestLocalEdgeAux q n C (Fintype.card B) c (nativeCopyRank c).isLt j W hw z.1.1
  have he : e.val=I.val.start+z.1.1.val := by
    exact (nativeForestLocalEdgeAux_val q n C _ c _ j W hw z.1.1).trans
      (congrArg (fun a : ℕ=>a+z.1.1.val) hs)
  change slotLengthEquiv τ k (forestNativeLength τ k next P X)
    (slotLengthEquiv τ k (nativeCopyLength_full q n) (gramSlot τ k c e z.1.2))=_
  rw [slotLengthEquiv_gramSlot,slotLengthEquiv_gramSlot]
  apply mixedSlot_ext
  · apply congrArg (fun f : Factor (τ c) (l c)=>(⟨c,f⟩ : ProductFactor τ l))
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      exact he
    · rfl
  · rfl

 theorem forestNativeRaw_retained_mate
    (z : GlobalSlots (productDegree τ k (forestResidualLength τ k next P X))) :
    (forestNativeRaw τ k next P X).val (forestRetainedSlotMap τ k next P X z)=
      forestRetainedSlotMap τ k next P X ((forestResidualRaw τ k next P X).val z) := by
  let q:=forestResidualLength τ k next P X
  let n : B → ℕ:=fun b=>l b-q b
  let C:=forestNativeGapArray τ k next P X
  let h:=forestNativeLength τ k next P X
  let R:=nativeForestRaw τ k q n C (forestResidualRaw τ k next P X)
  have hz:=forestNativeOldSlots_eq τ k next P X z
  have hm:=forestNativeOldSlots_eq τ k next P X ((forestResidualRaw τ k next P X).val z)
  exact (congrArg (fun w=>(mixedRawLengthCast τ k h R).val w) hz.symm).trans
    ((mixedRawLengthCast_mate τ k h R _).trans
      ((congrArg (slotLengthEquiv τ k h)
        (nativeForestRaw_old_mate τ k q n C (forestResidualRaw τ k next P X) z)).trans hm))

 theorem forestNativeRaw_local_mate (I : MaximalSite τ k next P X) (z : GramWickSlot I.val.length) :
    (forestNativeRaw τ k next P X).val (slot τ k I.val z)=
      slot τ k I.val ((maximalLocalRaw τ k next P X I).val z) := by
  let q:=forestResidualLength τ k next P X
  let n : B → ℕ:=fun b=>l b-q b
  let C:=forestNativeGapArray τ k next P X
  let c:=I.val.1
  let j:=maximalGapAt τ k next P X c I rfl
  let W : Σt : ℕ,GramRootedLeadingWord t:=⟨I.val.length,maximalLocalWord τ k next P X I⟩
  let hw : independentLeadingGapLookup (C c) j=W :=
    (forestNativeGapArray_lookup τ k next P X c j).trans
      (forestGapWord_at_maximal τ k next P X c I rfl)
  let h:=forestNativeLength τ k next P X
  let R:=nativeForestRaw τ k q n C (forestResidualRaw τ k next P X)
  have hm : rootedLeadingMate W.1 W.2 z=(maximalLocalRaw τ k next P X I).val z :=
    (rootedLeadingMate_positive I.val.length_pos (maximalLocalLeading τ k next P X I) z).trans
      (congrArg (fun Q : GramRawPairing I.val.length=>Q.val z) (maximalLocalLeading_raw τ k next P X I))
  have hz:=forestNativeLocalSlot_eq τ k next P X I z
  have ht:=forestNativeLocalSlot_eq τ k next P X I ((maximalLocalRaw τ k next P X I).val z)
  exact (congrArg (fun w=>(mixedRawLengthCast τ k h R).val w) hz.symm).trans
    ((mixedRawLengthCast_mate τ k h R _).trans
      ((congrArg (slotLengthEquiv τ k h)
        (nativeForestRaw_local_mate τ k q n C (forestResidualRaw τ k next P X) c j W hw z)).trans
          ((congrArg (fun w=>slotLengthEquiv τ k h (nativeForestLocalSlot τ k q n C c j W hw w)) hm).trans ht)))

 theorem forestNativeRaw_eq : forestNativeRaw τ k next P X=P := by
  apply Wick.Pairing.ext
  intro z
  obtain ⟨v,rfl⟩:=(forestCompressedSlotEquiv τ k next P X).symm.surjective z
  cases v with
  | inl z =>
    rw [forestCompressedSlotEquiv_symm_retained]
    exact (forestNativeRaw_retained_mate τ k next P X z).trans
      (forestResidualRaw_original τ k next P X z).symm
  | inr v =>
    rcases v with ⟨I,z⟩
    rw [forestCompressedSlotEquiv_symm_local]
    exact (forestNativeRaw_local_mate τ k next P X I z).trans
      (raw_original τ k I.val P (maximalClosed τ k next P X I) z)

end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_numeric_rebuild` -/

section

/-! Every genuine mixed word is the finite-copy native insertion of its
computed maximal leading arrays, with admissible independent labels and
a proper residual word. The original raw equation is proved by the
actual retained/local forest partition in the imported parent. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

noncomputable def forestNativeWord
    (F : NativeForestLabels (forestResidualLength τ k next P X)
      (fun b=>l b-forestResidualLength τ k next P X b) (forestNativeGapArray τ k next P X)
      d m (Fintype.card B) le_rfl)
    (Y : Word τ k next d m (forestResidualLength τ k next P X)) : Word τ k next d m l :=
  wordCast τ k next (forestNativeLength τ k next P X)
    (nativeForestWord τ k next (forestResidualLength τ k next P X)
      (fun b=>l b-forestResidualLength τ k next P X b) (forestNativeGapArray τ k next P X) F Y)

omit [Fintype B] in
private theorem wordCast_raw_fiber_surjective (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} {l L : B → ℕ} (h : l=L)
    (P : RawPairing τ k l) (Y : Word τ k next d m L)
    (hY : Y.1=mixedRawLengthCast τ k h P) :
    ∃ X : Word τ k next d m l,X.1=P ∧ wordCast τ k next h X=Y := by
  cases h
  exact ⟨Y,hY,rfl⟩

 theorem exists_forestNativeWord_rebuild :
    ∃ F : NativeForestLabels (forestResidualLength τ k next P X)
      (fun b=>l b-forestResidualLength τ k next P X b) (forestNativeGapArray τ k next P X)
      d m (Fintype.card B) le_rfl,
      ∃ Y : Word τ k next d m (forestResidualLength τ k next P X),
        Y.1=forestResidualRaw τ k next P X ∧ forestNativeWord τ k next P X F Y=⟨P,X⟩ := by
  let q:=forestResidualLength τ k next P X
  let n : B → ℕ:=fun b=>l b-q b
  let C:=forestNativeGapArray τ k next P X
  let R:=nativeForestRaw τ k q n C (forestResidualRaw τ k next P X)
  have hraw : P=mixedRawLengthCast τ k (forestNativeLength τ k next P X) R :=
    (forestNativeRaw_eq τ k next P X).symm
  obtain ⟨U,hU,heU⟩:=wordCast_raw_fiber_surjective τ k next
    (forestNativeLength τ k next P X) R (⟨P,X⟩ : Word τ k next d m l) hraw
  obtain ⟨F,Y,hY,he⟩:=nativeForestWord_raw_fiber_surjective τ k next q n C
    (forestResidualRaw τ k next P X) U hU
  refine ⟨F,Y,hY,?_⟩
  exact (congrArg (wordCast τ k next (forestNativeLength τ k next P X)) he).trans heU

 theorem forestNativeWord_originalData
    (F : NativeForestLabels (forestResidualLength τ k next P X)
      (fun b=>l b-forestResidualLength τ k next P X b) (forestNativeGapArray τ k next P X)
      d m (Fintype.card B) le_rfl)
    (Y : Word τ k next d m (forestResidualLength τ k next P X)) :
    originalData τ k next (forestNativeWord τ k next P X F Y)=originalData τ k next Y :=
  (wordCast_originalData τ k next (forestNativeLength τ k next P X) _).trans
    (FreeInterval.nativeForestWord_originalData τ k next _ _ _ F Y)

end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
