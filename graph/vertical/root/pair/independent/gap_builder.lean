import graph.vertical.root.pair.maximal.forest_signed_weight
import graph.offdiag.gram.restricted.gap
import graph.vertical.root.pair.free.interval_image_mass
import graph.offdiag.gram.gap_array_source_values

/-!
# Gap builder

This module collects the following parts, each in its own section:

- `leading_raw_arrays`: Actual raw insertion of every independent leading gap array. The native all-M array stores only actual leading words and their lengths. Heads are inserted at descending original gap positions. Empty M
- `leading_numeric_arrays`: The independent native gap family has a genuine numerical decoder. Its only local data are the supplied leading words and their root-removed row/proper coordinate labels. Every output is an actual adm
- `gap_chronology`: Exact retained original Gram positions of the native independent leading-gap raw decoder. A dummy source shifts the existing native source map by one: finalEdge+1=sourceMap(originalEdge+1). The statem
- `gap_label_injection`: Faithfulness of the complete numerical decoration at a fixed independent raw gap array. The local genuine leading-word equivalence recovers the whole shorter numerical word and the independent root-re
- `gap_lookup`: Computed gap lookup and extensionality for the native all-leading array. The head occupies the last original gap; lower gaps are read recursively. No lengths or words are stored a second time.
- `gap_builder`: The native array is exactly its computed chronological family of leading words with the proved total length. The builder adds no second address, order, length vector or reconstruction field.
-/

/-! ## `leading_raw_arrays` -/

section

/-! Actual raw insertion of every independent leading gap array.
The native all-M array stores only actual leading words and their lengths.
Heads are inserted at descending original gap positions. Empty M0 is the
identity. This defines the true raw decoder, without presuming canonical
maximal-parser stability or joint array injectivity.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval
open ProtectedFreeEar

omit [Fintype B] in
abbrev IndependentLeadingGapArray (r n : ℕ) := GramRestrictedGapArray r n (fun _ => false)

 omit [Fintype B] in
 theorem growLength_zero (l : B → ℕ) (b : B) : growLength l b 0=l := by
  funext c
  by_cases hc : c=b
  · subst c
    simp [growLength]
  · simp [growLength,hc]

 omit [Fintype B] in
 theorem growLength_comp_of_le (l : B → ℕ) (b : B) (n t : ℕ) (ht : t ≤ n) :
    growLength (growLength l b t) b (n-t)=growLength l b n := by
  funext c
  by_cases hc : c=b
  · subst c
    simp only [growLength_same]
    omega
  · simp only [growLength_other _ _ _ hc]

omit [Fintype B] in
noncomputable def mixedRawLengthCast (τ : B → FramedShape) (k : B → Fin 3)
    {l r : B → ℕ} (h : l=r) (P : RawPairing τ k l) : RawPairing τ k r :=
  cast (congrArg (RawPairing τ k) h) P

 omit [Fintype B] in
 theorem mixedRawLengthCast_mate (τ : B → FramedShape) (k : B → Fin 3)
    {l r : B → ℕ} (h : l=r) (P : RawPairing τ k l) (z : GlobalSlots (productDegree τ k l)) :
    (mixedRawLengthCast τ k h P).val (slotLengthEquiv τ k h z)=
      slotLengthEquiv τ k h (P.val z) := by
  cases h
  rfl

noncomputable def leadingRawGraft (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) : (t : ℕ) → GramRootedLeadingWord t → RawPairing τ k l →
      RawPairing τ k (growLength l b t)
  | 0,_,P => mixedRawLengthCast τ k (growLength_zero l b).symm P
  | _t+1,C,P => rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P

noncomputable def leadingRawOldSlots (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) : (t : ℕ) → GramRootedLeadingWord t →
      GlobalSlots (productDegree τ k l) ↪ GlobalSlots (productDegree τ k (growLength l b t))
  | 0,_ => (slotLengthEquiv τ k (growLength_zero l b).symm).toEmbedding
  | t+1,_ => Function.Embedding.inl.trans (slotEquiv (t:=t+1) τ k l b p).toEmbedding

 omit [Fintype B] in
 theorem leadingRawGraft_old_mate (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (t : ℕ) (C : GramRootedLeadingWord t)
    (P : RawPairing τ k l) (z : GlobalSlots (productDegree τ k l)) :
    (leadingRawGraft τ k l b p t C P).val (leadingRawOldSlots τ k l b p t C z)=
      leadingRawOldSlots τ k l b p t C (P.val z) := by
  cases t with
  | zero => exact mixedRawLengthCast_mate τ k (growLength_zero l b).symm P z
  | succ t => exact rawInsert_old τ k l b p (gramMinimalConfigurationRaw C.val) P z

noncomputable def leadingRawGapArrayInsert (τ : B → FramedShape) (k : B → Fin 3) (b : B) :
    (r n : ℕ) → (l : B → ℕ) → r ≤ l b+1 → IndependentLeadingGapArray r n →
      RawPairing τ k l → RawPairing τ k (growLength l b n)
  | 0,0,l,_,_,P => mixedRawLengthCast τ k (growLength_zero l b).symm P
  | 0,n+1,_,_,C,_ => nomatch C
  | r+1,n,l,hr,C,P =>
    let p : Fin (l b+1) := ⟨r,by omega⟩
    let R:=leadingRawGraft τ k l b p C.1.val C.2.1 P
    mixedRawLengthCast τ k (growLength_comp_of_le l b n C.1.val (by have h:=C.1.isLt;omega))
      (leadingRawGapArrayInsert τ k b r (n-C.1.val) (growLength l b C.1.val)
        (by rw [growLength_same];omega) C.2.2 R)

noncomputable def leadingArrayOldSlots (τ : B → FramedShape) (k : B → Fin 3) (b : B) :
    (r n : ℕ) → (l : B → ℕ) → r ≤ l b+1 → IndependentLeadingGapArray r n →
      GlobalSlots (productDegree τ k l) ↪ GlobalSlots (productDegree τ k (growLength l b n))
  | 0,0,l,_,_ => (slotLengthEquiv τ k (growLength_zero l b).symm).toEmbedding
  | 0,n+1,_,_,C => nomatch C
  | r+1,n,l,hr,C =>
    let p : Fin (l b+1) := ⟨r,by omega⟩
    (leadingRawOldSlots τ k l b p C.1.val C.2.1).trans
      ((leadingArrayOldSlots τ k b r (n-C.1.val) (growLength l b C.1.val)
        (by rw [growLength_same];omega) C.2.2).trans
        (slotLengthEquiv τ k (growLength_comp_of_le l b n C.1.val (by have h:=C.1.isLt;omega))).toEmbedding)

 omit [Fintype B] in
 theorem leadingRawGapArrayInsert_old_mate (τ : B → FramedShape) (k : B → Fin 3) (b : B)
    (r n : ℕ) (l : B → ℕ) (hr : r ≤ l b+1) (C : IndependentLeadingGapArray r n)
    (P : RawPairing τ k l) (z : GlobalSlots (productDegree τ k l)) :
    (leadingRawGapArrayInsert τ k b r n l hr C P).val (leadingArrayOldSlots τ k b r n l hr C z)=
      leadingArrayOldSlots τ k b r n l hr C (P.val z) := by
  induction r generalizing n l with
  | zero =>
    cases n with
    | zero => exact mixedRawLengthCast_mate τ k (growLength_zero l b).symm P z
    | succ n => exact Empty.elim C
  | succ r ih =>
    let p : Fin (l b+1) := ⟨r,by omega⟩
    let h : growLength (growLength l b C.1.val) b (n-C.1.val)=growLength l b n :=
      growLength_comp_of_le l b n C.1.val (by have h:=C.1.isLt;omega)
    let Q:=leadingRawGraft τ k l b p C.1.val C.2.1 P
    let E:=leadingRawOldSlots τ k l b p C.1.val C.2.1
    let hr' : r ≤ growLength l b C.1.val b+1 := by rw [growLength_same];omega
    let A:=leadingRawGapArrayInsert τ k b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 Q
    let F:=leadingArrayOldSlots τ k b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2
    change (mixedRawLengthCast τ k h A).val (slotLengthEquiv τ k h (F (E z)))=
      slotLengthEquiv τ k h (F (E (P.val z)))
    exact (mixedRawLengthCast_mate τ k h A (F (E z))).trans
      ((congrArg (slotLengthEquiv τ k h) (ih (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 Q (E z))).trans
        (congrArg (fun w => slotLengthEquiv τ k h (F w)) (leadingRawGraft_old_mate τ k l b p C.1.val C.2.1 P z)))

 omit [Fintype B] in
 theorem leadingRawGapArrayInsert_old_injective (τ : B → FramedShape) (k : B → Fin 3) (b : B)
    (r n : ℕ) (l : B → ℕ) (hr : r ≤ l b+1) (C : IndependentLeadingGapArray r n) :
    Function.Injective (leadingRawGapArrayInsert τ k b r n l hr C) := by
  intro P Q h
  apply Wick.Pairing.ext
  intro z
  apply (leadingArrayOldSlots τ k b r n l hr C).injective
  have hp:=leadingRawGapArrayInsert_old_mate τ k b r n l hr C P z
  have hq:=leadingRawGapArrayInsert_old_mate τ k b r n l hr C Q z
  rw [h] at hp
  exact hp.symm.trans hq

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `leading_numeric_arrays` -/

section

/-! The independent native gap family has a genuine numerical decoder.
Its only local data are the supplied leading words and their root-removed
row/proper coordinate labels. Every output is an actual admissible mixed
word and retains the literal original source data. No parser, residual
or inverse assumption is built into the family or decoder. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval
open ProtectedFreeEar

 def LeadingWordLabels (d m : ℕ) : (t : ℕ) → GramRootedLeadingWord t → Type
  | 0,_ => Unit
  | t+1,C => RootedIntervalLabels C.val.1 C.val.2.val (by omega) d m

 def IndependentLeadingGapLabels (d m : ℕ) :
    (r n : ℕ) → IndependentLeadingGapArray r n → Type
  | 0,0,_ => Unit
  | 0,_n+1,C => Empty.elim C
  | r+1,n,C => LeadingWordLabels d m C.1.val C.2.1 ×
      IndependentLeadingGapLabels d m r (n-C.1.val) C.2.2

noncomputable def leadingWordLabelsFintype (d m t : ℕ) (C : GramRootedLeadingWord t) :
    Fintype (LeadingWordLabels d m t C) := by
  cases t with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ t =>
    change Fintype (RootedIntervalLabels C.val.1 C.val.2.val (by omega) d m)
    exact Fintype.ofFinite _

attribute [instance] leadingWordLabelsFintype

noncomputable def independentLeadingGapLabelsFintype (d m : ℕ) :
    (r n : ℕ) → (C : IndependentLeadingGapArray r n) → Fintype (IndependentLeadingGapLabels d m r n C)
  | 0,0,_ => inferInstanceAs (Fintype Unit)
  | 0,n+1,C => Empty.elim C
  | r+1,n,C => by
    change Fintype (LeadingWordLabels d m C.1.val C.2.1 ×
      IndependentLeadingGapLabels d m r (n-C.1.val) C.2.2)
    exact @instFintypeProd _ _ (leadingWordLabelsFintype d m C.1.val C.2.1)
      (independentLeadingGapLabelsFintype d m r (n-C.1.val) C.2.2)

attribute [instance] independentLeadingGapLabelsFintype

omit [Fintype B] in
private theorem wordCast_raw_eq (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l r : B → ℕ} (h : l=r) (X : Word τ k next d m l) :
    (wordCast τ k next h X).1=mixedRawLengthCast τ k h X.1 := by cases h;rfl

noncomputable def leadingNumericGraft (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) {d m : ℕ} (b : B) (p : Fin (l b+1)) :
    (t : ℕ) → (C : GramRootedLeadingWord t) → LeadingWordLabels d m t C →
      Word τ k next d m l → Word τ k next d m (growLength l b t)
  | 0,_,_,X => wordCast τ k next (growLength_zero l b).symm X
  | t+1,C,F,X => leadingGraftWord τ k l next b p (by omega) ⟨C,X.1,(X.2,F)⟩

 theorem leadingNumericGraft_raw (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) {d m : ℕ} (b : B) (p : Fin (l b+1))
    (t : ℕ) (C : GramRootedLeadingWord t) (F : LeadingWordLabels d m t C)
    (X : Word τ k next d m l) :
    (leadingNumericGraft τ k l next b p t C F X).1=leadingRawGraft τ k l b p t C X.1 := by
  cases t with
  | zero => exact wordCast_raw_eq τ k next (growLength_zero l b).symm X
  | succ t => rfl

 theorem leadingNumericGraft_originalData (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) {d m : ℕ} (b : B) (p : Fin (l b+1))
    (t : ℕ) (C : GramRootedLeadingWord t) (F : LeadingWordLabels d m t C)
    (X : Word τ k next d m l) :
    originalData τ k next (leadingNumericGraft τ k l next b p t C F X)=originalData τ k next X := by
  cases t with
  | zero => exact wordCast_originalData τ k next (growLength_zero l b).symm X
  | succ t =>
    let E:=leadingIntervalNumericProductEquiv (d:=d) (m:=m) τ k l next b p C.val.1 C.val.2.val (by omega) X.1 C.property
    have h:=(leadingIntervalNumericProduct_originalData τ k l next b p C.val.1 C.val.2.val
      (by omega) X.1 C.property (E.symm (X.2,F))).symm
    change originalData τ k next (leadingNumericGraft τ k l next b p (t+1) C F X)=
      originalData τ k next (⟨X.1,(E (E.symm (X.2,F))).1⟩ : Word τ k next d m l) at h
    simpa only [E.apply_symm_apply] using h

noncomputable def leadingNumericGapArrayInsert (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} (b : B) :
    (r n : ℕ) → (l : B → ℕ) → (hr : r ≤ l b+1) → (C : IndependentLeadingGapArray r n) →
      IndependentLeadingGapLabels d m r n C → Word τ k next d m l →
        Word τ k next d m (growLength l b n)
  | 0,0,l,_,_,_,X => wordCast τ k next (growLength_zero l b).symm X
  | 0,n+1,_,_,C,_,_ => Empty.elim C
  | r+1,n,l,hr,C,F,X =>
    let p : Fin (l b+1) := ⟨r,by omega⟩
    let Y:=leadingNumericGraft τ k l next b p C.1.val C.2.1 F.1 X
    wordCast τ k next (growLength_comp_of_le l b n C.1.val (by have h:=C.1.isLt;omega))
      (leadingNumericGapArrayInsert τ k next b r (n-C.1.val) (growLength l b C.1.val)
        (by rw [growLength_same];omega) C.2.2 F.2 Y)

 theorem leadingNumericGapArrayInsert_raw (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} (b : B) (r n : ℕ) (l : B → ℕ) (hr : r ≤ l b+1)
    (C : IndependentLeadingGapArray r n) (F : IndependentLeadingGapLabels d m r n C)
    (X : Word τ k next d m l) :
    (leadingNumericGapArrayInsert τ k next b r n l hr C F X).1=
      leadingRawGapArrayInsert τ k b r n l hr C X.1 := by
  induction r generalizing n l with
  | zero => cases n with
    | zero => exact wordCast_raw_eq τ k next (growLength_zero l b).symm X
    | succ n => exact Empty.elim C
  | succ r ih =>
    let p : Fin (l b+1) := ⟨r,by omega⟩
    let Y:=leadingNumericGraft τ k l next b p C.1.val C.2.1 F.1 X
    let hr' : r ≤ growLength l b C.1.val b+1 := by rw [growLength_same];omega
    let h:=growLength_comp_of_le l b n C.1.val (by have h:=C.1.isLt;omega)
    change (wordCast τ k next h
      (leadingNumericGapArrayInsert τ k next b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 F.2 Y)).1=_
    have htail:=ih (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 F.2 Y
    have hhead : Y.1=leadingRawGraft τ k l b p C.1.val C.2.1 X.1 :=
      leadingNumericGraft_raw τ k l next b p C.1.val C.2.1 F.1 X
    calc
      (wordCast τ k next h
          (leadingNumericGapArrayInsert τ k next b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 F.2 Y)).1=
        mixedRawLengthCast τ k h
          (leadingNumericGapArrayInsert τ k next b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 F.2 Y).1 :=
        wordCast_raw_eq τ k next h _
      _=mixedRawLengthCast τ k h
          (leadingRawGapArrayInsert τ k b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 Y.1) :=
        congrArg (mixedRawLengthCast τ k h) htail
      _=mixedRawLengthCast τ k h
          (leadingRawGapArrayInsert τ k b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2
            (leadingRawGraft τ k l b p C.1.val C.2.1 X.1)) :=
        congrArg (fun P : RawPairing τ k (growLength l b C.1.val) =>
          mixedRawLengthCast τ k h
            (leadingRawGapArrayInsert τ k b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 P)) hhead
      _=leadingRawGapArrayInsert τ k b (r+1) n l hr C X.1 := rfl

 theorem leadingNumericGapArrayInsert_originalData (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} (b : B) (r n : ℕ) (l : B → ℕ) (hr : r ≤ l b+1)
    (C : IndependentLeadingGapArray r n) (F : IndependentLeadingGapLabels d m r n C)
    (X : Word τ k next d m l) :
    originalData τ k next (leadingNumericGapArrayInsert τ k next b r n l hr C F X)=
      originalData τ k next X := by
  induction r generalizing n l with
  | zero => cases n with
    | zero => exact wordCast_originalData τ k next (growLength_zero l b).symm X
    | succ n => exact Empty.elim C
  | succ r ih =>
    let p : Fin (l b+1) := ⟨r,by omega⟩
    let Y:=leadingNumericGraft τ k l next b p C.1.val C.2.1 F.1 X
    let hr' : r ≤ growLength l b C.1.val b+1 := by rw [growLength_same];omega
    let h:=growLength_comp_of_le l b n C.1.val (by have hc:=C.1.isLt;omega)
    change originalData τ k next (wordCast τ k next h
      (leadingNumericGapArrayInsert τ k next b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 F.2 Y))=_
    exact (wordCast_originalData τ k next h _).trans
      ((ih (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 F.2 Y).trans
        (leadingNumericGraft_originalData τ k l next b p C.1.val C.2.1 F.1 X))

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `gap_chronology` -/

section

/-! Exact retained original Gram positions of the native independent
leading-gap raw decoder. A dummy source shifts the existing native source
map by one: finalEdge+1=sourceMap(originalEdge+1). The statement is about
the actual composed original-slot embedding, not just an abstract rank. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram ProtectedFreeEar
variable {B : Type*} [Fintype B]
namespace FreeInterval

omit [Fintype B] in
private theorem mixedSlot_ext {τ : B → FramedShape} {k : B → Fin 3} {L : B → ℕ}
    (x y : GlobalSlots (productDegree τ k L)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  change x=y at hf
  subst y
  have he : r=s := Fin.ext hv
  subst s
  rfl

 omit [Fintype B] in
 theorem leadingRawOldSlots_gramSlot (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b c : B) (p : Fin (l b+1)) (t : ℕ) (C : GramRootedLeadingWord t)
    (e : Fin (l c)) (u : Fin 4) :
    leadingRawOldSlots τ k l b p t C (FreeLinearInterval.gramSlot τ k c e u)=
      FreeLinearInterval.gramSlot τ k c (retainedEdge (t:=t) l b p c e) u := by
  cases t with
  | zero =>
    apply intervalSlot_ext
    · change (slotLengthEquiv τ k (growLength_zero l b).symm
        (FreeLinearInterval.gramSlot τ k c e u)).1=_
      rw [slotLengthEquiv_factor]
      change factorLengthEquiv τ (growLength_zero l b).symm ⟨c,Sum.inr (e,u)⟩=_
      rw [factorLengthEquiv_gram]
      apply congrArg (fun f : Factor (τ c) (growLength l b 0 c) =>
        (⟨c,f⟩ : ProductFactor τ (growLength l b 0)))
      apply congrArg Sum.inr
      apply Prod.ext
      · apply Fin.ext
        change e.val=(if c=b ∧ p.val ≤ e.val then e.val+0 else e.val)
        split_ifs <;> omega
      · rfl
    · exact slotLengthEquiv_ordinal τ k (growLength_zero l b).symm _
  | succ t =>
    apply intervalSlot_ext
    · exact (slotEquiv_old_factor τ k l b p _).trans (factorEquiv_old_literal τ l b c p e u)
    · rfl

 omit [Fintype B] in
 theorem leadingArrayOldSlots_gram (τ : B → FramedShape) (k : B → Fin 3) (b : B)
    (r n : ℕ) (l : B → ℕ) (hr : r ≤ l b+1) (C : IndependentLeadingGapArray r n)
    (e : Fin (l b)) (u : Fin 4) :
    ∃ f : Fin (growLength l b n b),
      leadingArrayOldSlots τ k b r n l hr C (FreeLinearInterval.gramSlot τ k b e u)=
        FreeLinearInterval.gramSlot τ k b f u ∧
      f.val+1=gramOrderedGapArraySourceMap r n
        (gramRestrictedGapArrayEmbed r n (fun _ => false) C) (e.val+1) := by
  induction r generalizing n l with
  | zero =>
    cases n with
    | zero =>
      let h:=congrFun (growLength_zero l b).symm b
      refine ⟨Fin.cast h e,?_,rfl⟩
      apply mixedSlot_ext
      · change (slotLengthEquiv τ k (growLength_zero l b).symm
          (FreeLinearInterval.gramSlot τ k b e u)).1=_
        rw [slotLengthEquiv_factor]
        exact factorLengthEquiv_gram τ (growLength_zero l b).symm b e u
      · change (slotLengthEquiv τ k (growLength_zero l b).symm
          (FreeLinearInterval.gramSlot τ k b e u)).2.val=0
        rw [slotLengthEquiv_ordinal]
        rfl
    | succ n => exact Empty.elim C
  | succ r ih =>
    let p : Fin (l b+1) := ⟨r,by omega⟩
    let q:=C.1.val
    let e':=retainedEdge (t:=q) l b p b e
    let hr' : r ≤ growLength l b q b+1 := by rw [growLength_same];omega
    obtain ⟨f,hf,hv⟩ := ih (n-q) (growLength l b q) hr' C.2.2 e'
    let h:=growLength_comp_of_le l b n q (by have h:=C.1.isLt;dsimp [q];omega)
    refine ⟨Fin.cast (congrFun h b) f,?_,?_⟩
    · change slotLengthEquiv τ k h
        (leadingArrayOldSlots τ k b r (n-q) (growLength l b q) hr' C.2.2
          (leadingRawOldSlots τ k l b p q C.2.1 (FreeLinearInterval.gramSlot τ k b e u)))=_
      have ho : leadingRawOldSlots τ k l b p q C.2.1 (FreeLinearInterval.gramSlot τ k b e u)=
          FreeLinearInterval.gramSlot τ k b e' u := leadingRawOldSlots_gramSlot τ k l b b p q C.2.1 e u
      calc
        slotLengthEquiv τ k h
            (leadingArrayOldSlots τ k b r (n-q) (growLength l b q) hr' C.2.2
              (leadingRawOldSlots τ k l b p q C.2.1 (FreeLinearInterval.gramSlot τ k b e u)))=
          slotLengthEquiv τ k h
            (leadingArrayOldSlots τ k b r (n-q) (growLength l b q) hr' C.2.2
              (FreeLinearInterval.gramSlot τ k b e' u)) :=
          congrArg (fun z : GlobalSlots (productDegree τ k (growLength l b q)) =>
            slotLengthEquiv τ k h (leadingArrayOldSlots τ k b r (n-q)
              (growLength l b q) hr' C.2.2 z)) ho
        _=slotLengthEquiv τ k h (FreeLinearInterval.gramSlot τ k b f u) :=
          congrArg (slotLengthEquiv τ k h) hf
        _=FreeLinearInterval.gramSlot τ k b (Fin.cast (congrFun h b) f) u := by
          apply mixedSlot_ext
          · rw [slotLengthEquiv_factor]
            exact factorLengthEquiv_gram τ h b f u
          · rw [slotLengthEquiv_ordinal]
            rfl
    · have he : e'.val+1=gramSourceAfterShift r q (e.val+1) := by
        change (if b=b ∧ p.val ≤ e.val then e.val+q else e.val)+1=_
        simp only [true_and]
        dsimp only [gramSourceAfterShift,p]
        split_ifs <;> omega
      change f.val+1=gramOrderedGapArraySourceMap r (n-q)
        (gramRestrictedGapArrayEmbed r (n-q) (fun _ => false) C.2.2)
          (gramSourceAfterShift r q (e.val+1))
      exact hv.trans (congrArg (gramOrderedGapArraySourceMap r (n-q)
        (gramRestrictedGapArrayEmbed r (n-q) (fun _ => false) C.2.2)) he)

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `gap_label_injection` -/

section

/-! Faithfulness of the complete numerical decoration at a fixed independent
raw gap array. The local genuine leading-word equivalence recovers the
whole shorter numerical word and the independent root-removed labels.
Descending composition therefore recovers all labels jointly, without
requiring a canonical parser or assuming the shorter raw word. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval
open ProtectedFreeEar

 omit [Fintype B] in
 theorem wordCast_injective (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l r : B → ℕ} (h : l=r) :
    Function.Injective (wordCast τ k next (d:=d) (m:=m) h) := by
  cases h
  intro X Y he
  exact he

 theorem leadingNumericGraft_joint_injective (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (next : B → B) {d m : ℕ} (b : B) (p : Fin (l b+1))
    (t : ℕ) (C : GramRootedLeadingWord t) :
    Function.Injective (fun Z : LeadingWordLabels d m t C × Word τ k next d m l =>
      leadingNumericGraft τ k l next b p t C Z.1 Z.2) := by
  cases t with
  | zero =>
    rintro ⟨F,X⟩ ⟨G,Y⟩ he
    have hXY : X=Y := wordCast_injective τ k next (growLength_zero l b).symm he
    have hFG : F=G := by
      change @Eq Unit F G
      exact Subsingleton.elim _ _
    exact Prod.ext hFG hXY
  | succ t =>
    rintro ⟨F,X⟩ ⟨G,Y⟩ he
    have hout : leadingGraftOutput τ k l next b p (by omega)
        (⟨C,X.1,(X.2,F)⟩ : LeadingGraftInput τ k l next (by omega))=
      leadingGraftOutput τ k l next b p (by omega)
        (⟨C,Y.1,(Y.2,G)⟩ : LeadingGraftInput τ k l next (by omega)) := by
      apply Subtype.ext
      exact he
    have hin := leadingGraftOutput_injective τ k l next b p (by omega) hout
    have hrest : (⟨X.1,(X.2,F)⟩ : ΣP : RawPairing τ k l,
        SameRawNumericLabels τ k l next P d m × LeadingWordLabels d m (t+1) C)=
      ⟨Y.1,(Y.2,G)⟩ := eq_of_heq (Sigma.mk.inj hin).2
    exact congrArg (fun Z : ΣP : RawPairing τ k l,
        SameRawNumericLabels τ k l next P d m × LeadingWordLabels d m (t+1) C =>
      (Z.2.2,(⟨Z.1,Z.2.1⟩ : Word τ k next d m l))) hrest

 theorem leadingNumericGraft_full_joint_injective (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (next : B → B) {d m : ℕ} (b : B) (p : Fin (l b+1)) (t : ℕ) :
    Function.Injective (fun Z : ΣC : GramRootedLeadingWord t,
        LeadingWordLabels d m t C × Word τ k next d m l =>
      leadingNumericGraft τ k l next b p t Z.1 Z.2.1 Z.2.2) := by
  cases t with
  | zero =>
    rintro ⟨C,F,X⟩ ⟨D,G,Y⟩ he
    have hXY : X=Y := wordCast_injective τ k next (growLength_zero l b).symm he
    have hCD : C=D := by
      change @Eq Unit C D
      exact Subsingleton.elim _ _
    cases hCD
    have hFG : F=G := by
      change @Eq Unit F G
      exact Subsingleton.elim _ _
    cases hFG
    cases hXY
    rfl
  | succ t =>
    rintro ⟨C,F,X⟩ ⟨D,G,Y⟩ he
    have hout : leadingGraftOutput τ k l next b p (by omega)
        (⟨C,X.1,(X.2,F)⟩ : LeadingGraftInput τ k l next (by omega))=
      leadingGraftOutput τ k l next b p (by omega)
        (⟨D,Y.1,(Y.2,G)⟩ : LeadingGraftInput τ k l next (by omega)) := by
      apply Subtype.ext
      exact he
    have hin := leadingGraftOutput_injective τ k l next b p (by omega) hout
    exact congrArg (fun Z : LeadingGraftInput τ k l next (t:=t+1) (d:=d) (m:=m) (by omega) =>
      (⟨Z.1,Z.2.2.2,(⟨Z.2.1,Z.2.2.1⟩ : Word τ k next d m l)⟩ :
        ΣC : GramRootedLeadingWord (t+1),LeadingWordLabels d m (t+1) C × Word τ k next d m l)) hin

 theorem leadingNumericGapArrayInsert_joint_injective (τ : B → FramedShape)
    (k : B → Fin 3) (next : B → B) {d m : ℕ} (b : B)
    (r n : ℕ) (l : B → ℕ) (hr : r ≤ l b+1) (C : IndependentLeadingGapArray r n) :
    Function.Injective (fun Z : IndependentLeadingGapLabels d m r n C × Word τ k next d m l =>
      leadingNumericGapArrayInsert τ k next b r n l hr C Z.1 Z.2) := by
  induction r generalizing n l with
  | zero =>
    cases n with
    | zero =>
      rintro ⟨F,X⟩ ⟨G,Y⟩ he
      have hXY : X=Y := wordCast_injective τ k next (growLength_zero l b).symm he
      have hFG : F=G := by
        change @Eq Unit F G
        exact Subsingleton.elim _ _
      exact Prod.ext hFG hXY
    | succ n => exact Empty.elim C
  | succ r ih =>
    rintro ⟨⟨F,H⟩,X⟩ ⟨⟨G,J⟩,Y⟩ he
    let p : Fin (l b+1) := ⟨r,by omega⟩
    let hr' : r ≤ growLength l b C.1.val b+1 := by rw [growLength_same];omega
    let h := growLength_comp_of_le l b n C.1.val (by have hc:=C.1.isLt;omega)
    change wordCast τ k next h
        (leadingNumericGapArrayInsert τ k next b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 H
          (leadingNumericGraft τ k l next b p C.1.val C.2.1 F X))=
      wordCast τ k next h
        (leadingNumericGapArrayInsert τ k next b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 J
          (leadingNumericGraft τ k l next b p C.1.val C.2.1 G Y)) at he
    have htail : (H,leadingNumericGraft τ k l next b p C.1.val C.2.1 F X)=
        (J,leadingNumericGraft τ k l next b p C.1.val C.2.1 G Y) := by
      apply ih (n-C.1.val) (growLength l b C.1.val) hr' C.2.2
      exact wordCast_injective τ k next h he
    have hhead : (F,X)=(G,Y) := by
      apply leadingNumericGraft_joint_injective τ k l next b p C.1.val C.2.1
      exact congrArg Prod.snd htail
    have hFG : F=G := congrArg Prod.fst hhead
    have hHJ : H=J := congrArg Prod.fst htail
    have hXY : X=Y := congrArg Prod.snd hhead
    cases hFG
    cases hHJ
    cases hXY
    rfl

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `gap_lookup` -/

section

/-! Computed gap lookup and extensionality for the native all-leading
array. The head occupies the last original gap; lower gaps are read
recursively. No lengths or words are stored a second time. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval
open CompressedLiftGram

noncomputable def independentLeadingGapLookup : {r n : ℕ}→ IndependentLeadingGapArray r n→
    Fin r→(Σt : ℕ,GramRootedLeadingWord t)
  | 0,_,_,j=>Fin.elim0 j
  | _r+1,n,A,j=>Fin.lastCases ⟨A.1.val,A.2.1⟩
      (fun i=>independentLeadingGapLookup (n:=n-A.1.val) A.2.2 i) j

 theorem independentLeadingGapLookup_last {r n : ℕ} (A : IndependentLeadingGapArray (r+1) n) :
    independentLeadingGapLookup A (Fin.last r)=⟨A.1.val,A.2.1⟩:=by
  simp only [independentLeadingGapLookup,Fin.lastCases_last]

 theorem independentLeadingGapLookup_castSucc {r n : ℕ} (A : IndependentLeadingGapArray (r+1) n)
    (j : Fin r) : independentLeadingGapLookup A j.castSucc=independentLeadingGapLookup A.2.2 j:=by
  simp only [independentLeadingGapLookup,Fin.lastCases_castSucc]

 theorem independentLeadingGapLookup_ext {r n : ℕ} (A B : IndependentLeadingGapArray r n)
    (h : ∀j,independentLeadingGapLookup A j=independentLeadingGapLookup B j) : A=B:=by
  induction r generalizing n with
  | zero=>
    cases n with
    | zero=>cases A;cases B;rfl
    | succ n=>exact Empty.elim A
  | succ r ih=>
    rcases A with ⟨a,u,As⟩
    rcases B with ⟨b,v,Bs⟩
    have hh : (⟨a.val,u⟩ : Σt : ℕ,GramRootedLeadingWord t)=⟨b.val,v⟩:=
      (independentLeadingGapLookup_last (r:=r) (n:=n) ⟨a,u,As⟩).symm.trans
        ((h (Fin.last r)).trans (independentLeadingGapLookup_last (r:=r) (n:=n) ⟨b,v,Bs⟩))
    have hab : a=b:=Fin.ext (congrArg Sigma.fst hh)
    subst b
    have huv : u=v:=eq_of_heq (Sigma.mk.inj hh).2
    subst v
    have ht : As=Bs:=ih As Bs (fun j=>
      (independentLeadingGapLookup_castSucc (r:=r) (n:=n) ⟨a,u,As⟩ j).symm.trans
        ((h j.castSucc).trans (independentLeadingGapLookup_castSucc (r:=r) (n:=n) ⟨a,u,Bs⟩ j)))
    cases ht
    rfl

 theorem independentLeadingGapLookup_injective {r n : ℕ} :
    Function.Injective (independentLeadingGapLookup (r:=r) (n:=n)):=by
  intro A B h
  exact independentLeadingGapLookup_ext A B (congrFun h)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval

end

/-! ## `gap_builder` -/

section

/-! The native array is exactly its computed chronological family of
leading words with the proved total length. The builder adds no second
address, order, length vector or reconstruction field. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval
open CompressedLiftGram

noncomputable def independentLeadingGapBuild : (r n : ℕ) →
    (F : Fin r → Σt : ℕ,GramRootedLeadingWord t) →
    (∑j,(F j).1)=n → IndependentLeadingGapArray r n
  | 0,n,F,h => by
    have hn : n=0 := by simpa using h.symm
    subst n
    exact ()
  | r+1,n,F,h =>
    let q:=(F (Fin.last r)).1
    have hs : (∑j : Fin r,(F j.castSucc).1)+q=n := by
      rw [Fin.sum_univ_castSucc] at h
      exact h
    ⟨⟨q,by omega⟩,(F (Fin.last r)).2,
      independentLeadingGapBuild r (n-q) (fun j=>F j.castSucc) (by omega)⟩

 theorem independentLeadingGapLookup_sum {r n : ℕ} (A : IndependentLeadingGapArray r n) :
    (∑j,(independentLeadingGapLookup A j).1)=n := by
  induction r generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n => exact Empty.elim A
  | succ r ih =>
    have hlast:=congrArg Sigma.fst (independentLeadingGapLookup_last A)
    have hsum : (∑j : Fin r,(independentLeadingGapLookup A j.castSucc).1)=
        ∑j : Fin r,(independentLeadingGapLookup A.2.2 j).1 := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg Sigma.fst (independentLeadingGapLookup_castSucc A j)
    calc
      (∑j,(independentLeadingGapLookup A j).1)=
          (∑j : Fin r,(independentLeadingGapLookup A j.castSucc).1)+
            (independentLeadingGapLookup A (Fin.last r)).1 := Fin.sum_univ_castSucc _
      _=(∑j : Fin r,(independentLeadingGapLookup A.2.2 j).1)+A.1.val :=
        congrArg₂ (fun x y : ℕ=>x+y) hsum hlast
      _=n := by
        have ht:=ih (n:=n-A.1.val) A.2.2
        have h:=A.1.isLt
        omega

 theorem independentLeadingGapLookup_build (r n : ℕ)
    (F : Fin r → Σt : ℕ,GramRootedLeadingWord t) (h : (∑j,(F j).1)=n) :
    ∀j,independentLeadingGapLookup (independentLeadingGapBuild r n F h) j=F j := by
  induction r generalizing n with
  | zero => intro j;exact Fin.elim0 j
  | succ r ih =>
    intro j
    refine Fin.lastCases ?_ (fun a=>?_) j
    · exact (independentLeadingGapLookup_last (independentLeadingGapBuild (r+1) n F h)).trans (by rfl)
    · exact (independentLeadingGapLookup_castSucc (independentLeadingGapBuild (r+1) n F h) a).trans
        (ih (n-(F (Fin.last r)).1) (fun a=>F a.castSucc) (by
          have hs:=h
          rw [Fin.sum_univ_castSucc] at hs
          omega) a)

 theorem independentLeadingGapBuild_lookup {r n : ℕ} (A : IndependentLeadingGapArray r n) :
    independentLeadingGapBuild r n (independentLeadingGapLookup A) (independentLeadingGapLookup_sum A)=A := by
  apply independentLeadingGapLookup_ext
  exact independentLeadingGapLookup_build r n _ _

noncomputable def independentLeadingGapLookupEquiv (r n : ℕ) :
    IndependentLeadingGapArray r n ≃
      {F : Fin r → Σt : ℕ,GramRootedLeadingWord t // (∑j,(F j).1)=n} where
  toFun A:=⟨independentLeadingGapLookup A,independentLeadingGapLookup_sum A⟩
  invFun F:=independentLeadingGapBuild r n F.val F.property
  left_inv A:=independentLeadingGapBuild_lookup A
  right_inv F:=Subtype.ext (funext (independentLeadingGapLookup_build r n F.val F.property))

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval

end
