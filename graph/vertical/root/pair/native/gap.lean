import graph.vertical.root.pair.maximal.forest_native_arrays
import graph.vertical.root.pair.independent.gap_builder
import graph.finite.gap_interleaving

/-!
# Gap

This module collects the following parts, each in its own section:

- `gap_source_positions`: The native source map built from the actual forest is exactly the original retained-position map. Its positions are derived from the computed gap words and the proved chronological prefix identity.
- `gap_inserted_mates`: Every declared local word of an independent native array acts on its literal original inserted Gram slots. The affine positions and the mate transport are computed from the decoder and its true lookup
-/

/-! ## `gap_source_positions` -/

section

/-! The native source map built from the actual forest is exactly the
original retained-position map. Its positions are derived from the
computed gap words and the proved chronological prefix identity. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram ProtectedFreeEar
namespace FreeInterval

noncomputable def independentLeadingGapPrefix (r n : ℕ) (C : IndependentLeadingGapArray r n) (x : ℕ) : ℕ :=
  ∑i : Fin r,if i.val< x then (independentLeadingGapLookup C i).1 else 0

 theorem independentLeadingGapPrefix_succ_of_le (r n : ℕ)
    (C : IndependentLeadingGapArray (r+1) n) (x : ℕ) (hx : x ≤ r) :
    independentLeadingGapPrefix (r+1) n C x=
      independentLeadingGapPrefix r (n-C.1.val) C.2.2 x := by
  have ht : (∑i : Fin r,if i.val< x then (independentLeadingGapLookup C i.castSucc).1 else 0)=
      ∑i : Fin r,if i.val< x then (independentLeadingGapLookup C.2.2 i).1 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun W : Σt : ℕ,GramRootedLeadingWord t => if i.val< x then W.1 else 0)
      (independentLeadingGapLookup_castSucc C i)
  have hl : (if (Fin.last r).val< x then (independentLeadingGapLookup C (Fin.last r)).1 else 0)=0 :=
    ite_eq_right (by change ¬r< x;omega)
  calc
    independentLeadingGapPrefix (r+1) n C x=
        (∑i : Fin r,if i.val< x then (independentLeadingGapLookup C i.castSucc).1 else 0)+
          (if (Fin.last r).val< x then (independentLeadingGapLookup C (Fin.last r)).1 else 0) :=
      Fin.sum_univ_castSucc _
    _=(∑i : Fin r,if i.val< x then (independentLeadingGapLookup C.2.2 i).1 else 0)+0 :=
      congrArg₂ (fun a b : ℕ => a+b) ht hl
    _=independentLeadingGapPrefix r (n-C.1.val) C.2.2 x := Nat.add_zero _

 theorem independentLeadingGapSourceMap_eq_prefix (r n : ℕ) (C : IndependentLeadingGapArray r n)
    (x : ℕ) (hx : x ≤ r) :
    gramOrderedGapArraySourceMap r n (gramRestrictedGapArrayEmbed r n (fun _ => false) C) x=
      x+independentLeadingGapPrefix r n C x := by
  induction r generalizing n x with
  | zero =>
    cases n with
    | zero => simp [gramOrderedGapArraySourceMap,independentLeadingGapPrefix]
    | succ n => exact Empty.elim C
  | succ r ih =>
    by_cases hrx : x ≤ r
    · have hs : gramSourceAfterShift r C.1.val x=x := by
        simp only [gramSourceAfterShift,ite_eq_left hrx]
      have hstep :
          gramOrderedGapArraySourceMap (r+1) n
              (gramRestrictedGapArrayEmbed (r+1) n (fun _ => false) C) x=
            gramOrderedGapArraySourceMap r (n-C.1.val)
              (gramRestrictedGapArrayEmbed r (n-C.1.val) (fun _ => false) C.2.2) x := by
        change gramOrderedGapArraySourceMap r (n-C.1.val)
          (gramRestrictedGapArrayEmbed r (n-C.1.val) (fun _ => false) C.2.2)
          (gramSourceAfterShift r C.1.val x)=_
        exact congrArg (gramOrderedGapArraySourceMap r (n-C.1.val)
          (gramRestrictedGapArrayEmbed r (n-C.1.val) (fun _ => false) C.2.2)) hs
      exact hstep.trans ((ih (n-C.1.val) C.2.2 x hrx).trans
        (congrArg (fun a : ℕ => x+a) (independentLeadingGapPrefix_succ_of_le r n C x hrx).symm))
    · have hxr : r+1 ≤ x := by omega
      have hp : independentLeadingGapPrefix (r+1) n C x=n := by
        calc
          independentLeadingGapPrefix (r+1) n C x=
              ∑i : Fin (r+1),(independentLeadingGapLookup C i).1 := by
            apply Finset.sum_congr rfl
            intro i _
            exact ite_eq_left (by have hi:=i.isLt;omega)
          _=n := independentLeadingGapLookup_sum C
      exact (gramOrderedGapArraySourceMap_above (r+1) n
        (gramRestrictedGapArrayEmbed (r+1) n (fun _ => false) C) x hxr).trans
          (congrArg (fun a : ℕ => x+a) hp.symm)

end FreeInterval
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

 omit [Fintype B] in
 theorem forestNativeGapArray_prefix (b : B) (j : Fin (forestResidualLength τ k next P X b+1)) :
    independentLeadingGapPrefix _ _ (forestNativeGapArray τ k next P X b) j.val=
      ∑i∈Finset.Iio j,(chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding i).card := by
  let C:=forestNativeGapArray τ k next P X b
  have he : (Finset.univ.filter (fun i : Fin (forestResidualLength τ k next P X b+1) => i.val< j.val))=
      Finset.Iio j := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]
    rfl
  calc
    independentLeadingGapPrefix _ _ C j.val=
        ∑i : Fin (forestResidualLength τ k next P X b+1),
          if i.val< j.val then (chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding i).card else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun a : ℕ => if i.val< j.val then a else 0)
        (forestNativeGapArray_lookup_length τ k next P X b i)
    _=∑i∈Finset.Iio j,(chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding i).card := by
      rw [←Finset.sum_filter,he]

 omit [Fintype B] in
 theorem forestNativeGapArray_source_position (b : B)
    (j : Fin (forestResidualLength τ k next P X b+1)) :
    gramOrderedGapArraySourceMap _ _
      (gramRestrictedGapArrayEmbed _ _ (fun _ => false) (forestNativeGapArray τ k next P X b)) j.val=
        (retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding j).val := by
  exact (independentLeadingGapSourceMap_eq_prefix _ _ (forestNativeGapArray τ k next P X b)
    j.val (Nat.le_of_lt j.isLt)).trans
      ((congrArg (fun a : ℕ => j.val+a) (forestNativeGapArray_prefix τ k next P X b j)).trans
        (retainedPositionMap_eq_index_add_gap_prefix (forestRetainedEmbedding τ k next P X b) j).symm)

 omit [Fintype B] in
 theorem forestNativeGapArray_retained_position (b : B)
    (e : Fin (forestResidualLength τ k next P X b)) :
    gramOrderedGapArraySourceMap _ _
      (gramRestrictedGapArrayEmbed _ _ (fun _ => false) (forestNativeGapArray τ k next P X b)) (e.val+1)=
        (forestRetainedEmbedding τ k next P X b e).val+1 :=
  (forestNativeGapArray_source_position τ k next P X b e.succ).trans
    (congrArg Fin.val (retainedPositionMap_succ _ e))

end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `gap_inserted_mates` -/

section

/-! Every declared local word of an independent native array acts on its
literal original inserted Gram slots. The affine positions and the mate
transport are computed from the decoder and its true lookup. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram ProtectedFreeEar
variable {B : Type*} [Fintype B]
namespace FreeInterval

 def rootedLeadingMate : (t : ℕ) → GramRootedLeadingWord t → GramWickSlot t → GramWickSlot t
  | 0,_,z => Fin.elim0 z.1.1
  | _+1,C,z => (gramMinimalConfigurationRaw C.val).val z

noncomputable def leadingRawNewSlot (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) : (t : ℕ) → GramWickSlot t →
      GlobalSlots (productDegree τ k (growLength l b t))
  | 0,z => Fin.elim0 z.1.1
  | t+1,z => slotEquiv (t:=t+1) τ k l b p (Sum.inr z)

 omit [Fintype B] in
 theorem leadingRawGraft_new_mate (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (t : ℕ) (C : GramRootedLeadingWord t)
    (P : RawPairing τ k l) (z : GramWickSlot t) :
    (leadingRawGraft τ k l b p t C P).val (leadingRawNewSlot τ k l b p t z)=
      leadingRawNewSlot τ k l b p t (rootedLeadingMate t C z) := by
  cases t with
  | zero => exact Fin.elim0 z.1.1
  | succ t => exact rawInsert_new τ k l b p (gramMinimalConfigurationRaw C.val) P z

 omit [Fintype B] in
 theorem leadingRawNewSlot_gram (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (t : ℕ) (z : GramWickSlot t) :
    leadingRawNewSlot τ k l b p t z=
      FreeLinearInterval.gramSlot τ k b (upperEdge l b p z.1.1) z.1.2 := by
  cases t with
  | zero => exact Fin.elim0 z.1.1
  | succ t =>
    apply intervalSlot_ext
    · exact (slotEquiv_new_factor τ k l b p z).trans (factorEquiv_new_literal τ l b p z.1.1 z.1.2)
    · change (slotEquiv τ k l b p (Sum.inr z)).2.val=0
      rw [slotEquiv_new_ordinal]
      have hz:=z.2.isLt
      change z.2.val<1 at hz
      omega

omit [Fintype B] in
private theorem slotLengthEquiv_gram (τ : B → FramedShape) (k : B → Fin 3)
    {l L : B → ℕ} (h : l=L) (b : B) (e : Fin (l b)) (u : Fin 4) :
    slotLengthEquiv τ k h (FreeLinearInterval.gramSlot τ k b e u)=
      FreeLinearInterval.gramSlot τ k b (Fin.cast (congrFun h b) e) u := by cases h;rfl

 theorem independentLeadingGapPrefix_eq_gapPrefix (r n : ℕ) (C : IndependentLeadingGapArray r n) (x : ℕ) :
    independentLeadingGapPrefix r n C x=
      FiniteGapInterleaving.gapPrefix (fun j => (independentLeadingGapLookup C j).1) x := by
  simp only [independentLeadingGapPrefix,FiniteGapInterleaving.gapPrefix,Finset.sum_filter]

 theorem independentLeadingGapPrefix_last (r n : ℕ) (C : IndependentLeadingGapArray (r+1) n) :
    independentLeadingGapPrefix (r+1) n C r=n-C.1.val := by
  have hp:=independentLeadingGapSourceMap_eq_prefix (r+1) n C r (Nat.le_succ r)
  have hl:=gramOrderedGapArraySourceMap_last r n
    (gramRestrictedGapArrayEmbed (r+1) n (fun _ => false) C)
  change gramOrderedGapArraySourceMap (r+1) n
    (gramRestrictedGapArrayEmbed (r+1) n (fun _ => false) C) r=r+(n-C.1.val) at hl
  exact Nat.add_left_cancel (hp.symm.trans hl)

omit [Fintype B] in
noncomputable def nativeWordEdge (l : B → ℕ) (b : B) (r n : ℕ) (hr : r ≤ l b+1)
    (C : IndependentLeadingGapArray r n) (j : Fin r) (W : Σt : ℕ,GramRootedLeadingWord t)
    (hw : independentLeadingGapLookup C j=W) (e : Fin W.1) : Fin (growLength l b n b) := by
  let e' : Fin (independentLeadingGapLookup C j).1 := ⟨e.val,by
    have he : (independentLeadingGapLookup C j).1=W.1 := congrArg Sigma.fst hw
    exact he.symm ▸ e.isLt⟩
  let a:=FiniteGapInterleaving.newPosition (l:=l b)
    (fun i => (independentLeadingGapLookup C i).1) hr (independentLeadingGapLookup_sum C) j e'
  exact ⟨a.val,by simpa only [growLength_same] using a.isLt⟩

 omit [Fintype B] in
 theorem nativeWordEdge_val (l : B → ℕ) (b : B) (r n : ℕ) (hr : r ≤ l b+1)
    (C : IndependentLeadingGapArray r n) (j : Fin r) (W : Σt : ℕ,GramRootedLeadingWord t)
    (hw : independentLeadingGapLookup C j=W) (e : Fin W.1) :
    (nativeWordEdge l b r n hr C j W hw e).val=j.val+independentLeadingGapPrefix r n C j.val+e.val := by
  change j.val+FiniteGapInterleaving.gapPrefix (fun i => (independentLeadingGapLookup C i).1) j.val+e.val=_
  exact congrArg (fun a : ℕ => j.val+a+e.val) (independentLeadingGapPrefix_eq_gapPrefix r n C j.val).symm

noncomputable def nativeWordSlot (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
    (r n : ℕ) (hr : r ≤ l b+1) (C : IndependentLeadingGapArray r n) (j : Fin r)
    (W : Σt : ℕ,GramRootedLeadingWord t) (hw : independentLeadingGapLookup C j=W)
    (z : GramWickSlot W.1) : GlobalSlots (productDegree τ k (growLength l b n)) :=
  FreeLinearInterval.gramSlot τ k b (nativeWordEdge l b r n hr C j W hw z.1.1) z.1.2

omit [Fintype B] in
private theorem nativeWordSlot_tail (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (b : B) (r n : ℕ) (hr : r+1 ≤ l b+1)
    (C : IndependentLeadingGapArray (r+1) n) (j : Fin r)
    (W : Σt : ℕ,GramRootedLeadingWord t) (hw : independentLeadingGapLookup C j.castSucc=W)
    (z : GramWickSlot W.1) :
    nativeWordSlot τ k l b (r+1) n hr C j.castSucc W hw z=
      slotLengthEquiv τ k (growLength_comp_of_le l b n C.1.val (by have h:=C.1.isLt;omega))
        (nativeWordSlot τ k (growLength l b C.1.val) b r (n-C.1.val)
          (by rw [growLength_same];omega) C.2.2 j W
          ((independentLeadingGapLookup_castSucc C j).symm.trans hw) z) := by
  let h:=growLength_comp_of_le l b n C.1.val (by have h:=C.1.isLt;omega)
  let hr' : r ≤ growLength l b C.1.val b+1 := by rw [growLength_same];omega
  let hwT:=(independentLeadingGapLookup_castSucc C j).symm.trans hw
  have he : nativeWordEdge l b (r+1) n hr C j.castSucc W hw z.1.1=
      Fin.cast (congrFun h b)
        (nativeWordEdge (growLength l b C.1.val) b r (n-C.1.val) hr' C.2.2 j W hwT z.1.1) := by
    apply Fin.ext
    change (nativeWordEdge l b (r+1) n hr C j.castSucc W hw z.1.1).val=
      (nativeWordEdge (growLength l b C.1.val) b r (n-C.1.val) hr' C.2.2 j W hwT z.1.1).val
    have h1:=nativeWordEdge_val l b (r+1) n hr C j.castSucc W hw z.1.1
    have h2:=nativeWordEdge_val (growLength l b C.1.val) b r (n-C.1.val) hr' C.2.2 j W hwT z.1.1
    have hp:=independentLeadingGapPrefix_succ_of_le r n C j.val (Nat.le_of_lt j.isLt)
    change (nativeWordEdge l b (r+1) n hr C j.castSucc W hw z.1.1).val=
      j.val+independentLeadingGapPrefix (r+1) n C j.val+z.1.1.val at h1
    omega
  exact (congrArg (fun e => FreeLinearInterval.gramSlot τ k b e z.1.2) he).trans
    (slotLengthEquiv_gram τ k h b _ z.1.2).symm

omit [Fintype B] in
private theorem nativeWordSlot_head (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (b : B) (r n : ℕ) (hr : r+1 ≤ l b+1)
    (C : IndependentLeadingGapArray (r+1) n)
    (hw : independentLeadingGapLookup C (Fin.last r)=⟨C.1.val,C.2.1⟩)
    (z : GramWickSlot C.1.val) :
    nativeWordSlot τ k l b (r+1) n hr C (Fin.last r) ⟨C.1.val,C.2.1⟩ hw z=
      slotLengthEquiv τ k (growLength_comp_of_le l b n C.1.val (by have h:=C.1.isLt;omega))
        (leadingArrayOldSlots τ k b r (n-C.1.val) (growLength l b C.1.val)
          (by rw [growLength_same];omega) C.2.2
          (leadingRawNewSlot τ k l b ⟨r,by omega⟩ C.1.val z)) := by
  let p : Fin (l b+1) := ⟨r,by omega⟩
  let h:=growLength_comp_of_le l b n C.1.val (by have h:=C.1.isLt;omega)
  let hr' : r ≤ growLength l b C.1.val b+1 := by rw [growLength_same];omega
  obtain ⟨f,hf,hfv⟩:=leadingArrayOldSlots_gram τ k b r (n-C.1.val) (growLength l b C.1.val)
    hr' C.2.2 (upperEdge l b p z.1.1) z.1.2
  have hs:=gramOrderedGapArraySourceMap_above r (n-C.1.val)
    (gramRestrictedGapArrayEmbed r (n-C.1.val) (fun _ => false) C.2.2)
    ((upperEdge l b p z.1.1).val+1) (by
      have he : (upperEdge l b p z.1.1).val=r+z.1.1.val := upperEdge_val l b p z.1.1
      omega)
  have hp:=independentLeadingGapPrefix_last r n C
  have hv:=nativeWordEdge_val l b (r+1) n hr C (Fin.last r) ⟨C.1.val,C.2.1⟩ hw z.1.1
  have he : nativeWordEdge l b (r+1) n hr C (Fin.last r) ⟨C.1.val,C.2.1⟩ hw z.1.1=
      Fin.cast (congrFun h b) f := by
    apply Fin.ext
    change (nativeWordEdge l b (r+1) n hr C (Fin.last r) ⟨C.1.val,C.2.1⟩ hw z.1.1).val=f.val
    have hnew:=upperEdge_val l b p z.1.1
    have hff:=hfv.trans hs
    change (nativeWordEdge l b (r+1) n hr C (Fin.last r) ⟨C.1.val,C.2.1⟩ hw z.1.1).val=
      r+independentLeadingGapPrefix (r+1) n C r+z.1.1.val at hv
    change (upperEdge l b p z.1.1).val=r+z.1.1.val at hnew
    omega
  have hm :
      slotLengthEquiv τ k h
        (leadingArrayOldSlots τ k b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2
          (leadingRawNewSlot τ k l b p C.1.val z))=
        FreeLinearInterval.gramSlot τ k b (Fin.cast (congrFun h b) f) z.1.2 :=
    (congrArg (fun v => slotLengthEquiv τ k h
        (leadingArrayOldSlots τ k b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 v))
      (leadingRawNewSlot_gram τ k l b p C.1.val z)).trans
        ((congrArg (slotLengthEquiv τ k h) hf).trans (slotLengthEquiv_gram τ k h b f z.1.2))
  exact (congrArg (fun e => FreeLinearInterval.gramSlot τ k b e z.1.2) he).trans hm.symm

 omit [Fintype B] in
 theorem leadingRawGapArrayInsert_inserted_mate (τ : B → FramedShape) (k : B → Fin 3)
    (b : B) (r n : ℕ) (l : B → ℕ) (hr : r ≤ l b+1) (C : IndependentLeadingGapArray r n)
    (P : RawPairing τ k l) (j : Fin r) (W : Σt : ℕ,GramRootedLeadingWord t)
    (hw : independentLeadingGapLookup C j=W) (z : GramWickSlot W.1) :
    (leadingRawGapArrayInsert τ k b r n l hr C P).val (nativeWordSlot τ k l b r n hr C j W hw z)=
      nativeWordSlot τ k l b r n hr C j W hw (rootedLeadingMate W.1 W.2 z) := by
  induction r generalizing n l W with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    revert hw
    refine Fin.lastCases ?_ (fun a => ?_) j
    · intro hw
      have he : (⟨C.1.val,C.2.1⟩ : Σt : ℕ,GramRootedLeadingWord t)=W :=
        (independentLeadingGapLookup_last C).symm.trans hw
      cases he
      let p : Fin (l b+1) := ⟨r,by omega⟩
      let hr' : r ≤ growLength l b C.1.val b+1 := by rw [growLength_same];omega
      let h:=growLength_comp_of_le l b n C.1.val (by have h:=C.1.isLt;omega)
      let Q:=leadingRawGraft τ k l b p C.1.val C.2.1 P
      let R:=leadingRawGapArrayInsert τ k b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 Q
      let E (v : GramWickSlot C.1.val):=slotLengthEquiv τ k h
        (leadingArrayOldSlots τ k b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2
          (leadingRawNewSlot τ k l b p C.1.val v))
      have hm : (mixedRawLengthCast τ k h R).val (E z)=E (rootedLeadingMate C.1.val C.2.1 z) :=
        (mixedRawLengthCast_mate τ k h R _).trans
          ((congrArg (slotLengthEquiv τ k h)
            (leadingRawGapArrayInsert_old_mate τ k b r (n-C.1.val) (growLength l b C.1.val)
              hr' C.2.2 Q (leadingRawNewSlot τ k l b p C.1.val z))).trans
            (congrArg (fun v => slotLengthEquiv τ k h
              (leadingArrayOldSlots τ k b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 v))
                (leadingRawGraft_new_mate τ k l b p C.1.val C.2.1 P z)))
      exact (congrArg (leadingRawGapArrayInsert τ k b (r+1) n l hr C P).val
          (nativeWordSlot_head τ k l b r n hr C hw z)).trans
        (hm.trans (nativeWordSlot_head τ k l b r n hr C hw _).symm)
    · intro hw
      let p : Fin (l b+1) := ⟨r,by omega⟩
      let hr' : r ≤ growLength l b C.1.val b+1 := by rw [growLength_same];omega
      let h:=growLength_comp_of_le l b n C.1.val (by have h:=C.1.isLt;omega)
      let Q:=leadingRawGraft τ k l b p C.1.val C.2.1 P
      let R:=leadingRawGapArrayInsert τ k b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 Q
      let hwT:=(independentLeadingGapLookup_castSucc C a).symm.trans hw
      have hm:=ih (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 Q a W hwT z
      exact (congrArg (leadingRawGapArrayInsert τ k b (r+1) n l hr C P).val
          (nativeWordSlot_tail τ k l b r n hr C a W hw z)).trans
        ((mixedRawLengthCast_mate τ k h R _).trans
          ((congrArg (slotLengthEquiv τ k h) hm).trans
            (nativeWordSlot_tail τ k l b r n hr C a W hw _).symm))

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
