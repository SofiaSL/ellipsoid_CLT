import graph.vertical.root.pair.native.leading_label_weights
import graph.vertical.root.pair.native.gap

/-!
# Forest

This module collects the following parts, each in its own section:

- `forest_decoder`: A computed decoder for every original copy. The copy enumeration is fixed by the finite type and is not independent code data. Each prefix carries exactly the labels of the copies already written.
- `forest_label_weights`: Exact product mass of the native independent forest labels. The fixed finite copy enumeration contributes no ordering multiplicity. Each whole copy family sums to its genuine all-M moment-series coeff
- `forest_numeric_coverage`: Every admissible numerical decoration of the computed whole-forest raw writer comes from a genuine lower word and the independent local labels of its finite copy prefix. No labels for unwritten copies
- `forest_retained_slots`: The finite-copy writer preserves every retained source slot and its Hermite ordinal. Its actual composed old-slot embedding has the native increasing source positions in a written copy, and fixes unwr
- `forest_inserted_slots`: Every local array word acts on its actual affine slots in the finite-copy writer. Earlier inserted slots are retained literally by a later insertion in another copy. No global raw reconstruction equat
-/

/-! ## `forest_decoder` -/

section

/-! A computed decoder for every original copy. The copy enumeration is
fixed by the finite type and is not independent code data. Each prefix
carries exactly the labels of the copies already written. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval
open ProtectedFreeEar

noncomputable def nativeCopy (i : Fin (Fintype.card B)) : B := (Fintype.equivFin B).symm i
noncomputable def nativeCopyRank (b : B) : Fin (Fintype.card B) := Fintype.equivFin B b

 theorem nativeCopyRank_copy (i : Fin (Fintype.card B)) : nativeCopyRank (nativeCopy i)=i :=
  (Fintype.equivFin B).apply_symm_apply i

noncomputable def nativeCopyLength (q n : B → ℕ) (r : ℕ) (b : B) : ℕ :=
  q b+if (nativeCopyRank b).val< r then n b else 0

 theorem nativeCopyLength_ge (q n : B → ℕ) (r : ℕ) (b : B) : q b ≤ nativeCopyLength q n r b := by
  unfold nativeCopyLength
  split_ifs <;> omega

 theorem nativeCopyLength_zero (q n : B → ℕ) : nativeCopyLength q n 0=q := by
  funext b
  simp [nativeCopyLength]

 theorem nativeCopyLength_full (q n : B → ℕ) :
    nativeCopyLength q n (Fintype.card B)=(fun b => q b+n b) := by
  funext b
  exact congrArg (fun a : ℕ => q b+a) (ite_eq_left (nativeCopyRank b).isLt)

 theorem nativeCopyLength_step (q n : B → ℕ) (r : ℕ) (hr : r < Fintype.card B) :
    growLength (nativeCopyLength q n r) (nativeCopy ⟨r,hr⟩) (n (nativeCopy ⟨r,hr⟩))=
      nativeCopyLength q n (r+1) := by
  funext c
  let b : B:=nativeCopy ⟨r,hr⟩
  have hb : (nativeCopyRank b).val=r := congrArg Fin.val (nativeCopyRank_copy ⟨r,hr⟩)
  by_cases hc : c=b
  · subst c
    change growLength (nativeCopyLength q n r) b (n b) b=nativeCopyLength q n (r+1) b
    rw [growLength_same]
    simp only [nativeCopyLength,hb,Nat.lt_irrefl,ite_false,Nat.add_zero,Nat.lt_succ_self,ite_true]
  · have hne : (nativeCopyRank c).val≠r := by
      intro he
      apply hc
      apply (Fintype.equivFin B).injective
      exact (Fin.ext he).trans (nativeCopyRank_copy ⟨r,hr⟩).symm
    change growLength (nativeCopyLength q n r) b (n b) c=nativeCopyLength q n (r+1) c
    rw [growLength_other _ _ _ hc]
    unfold nativeCopyLength
    split_ifs <;> omega

abbrev NativeForestArrays (q n : B → ℕ) :=
  (b : B) → IndependentLeadingGapArray (q b+1) (n b)

 def NativeForestLabels (q n : B → ℕ) (C : NativeForestArrays q n) (d m r : ℕ)
    (hr : r ≤ Fintype.card B) :=
  (i : Fin r) → IndependentLeadingGapLabels d m
    (q (nativeCopy (Fin.castLE hr i))+1) (n (nativeCopy (Fin.castLE hr i)))
    (C (nativeCopy (Fin.castLE hr i)))

noncomputable def nativeForestRawAux (τ : B → FramedShape) (k : B → Fin 3)
    (q n : B → ℕ) (C : NativeForestArrays q n) :
    (r : ℕ) → (hr : r ≤ Fintype.card B) → RawPairing τ k q →
      RawPairing τ k (nativeCopyLength q n r)
  | 0,_,P => mixedRawLengthCast τ k (nativeCopyLength_zero q n).symm P
  | r+1,hr,P =>
    let h0 : r ≤ Fintype.card B := by omega
    let hb : r < Fintype.card B := by omega
    let b : B:=nativeCopy ⟨r,hb⟩
    mixedRawLengthCast τ k (nativeCopyLength_step q n r hb)
      (leadingRawGapArrayInsert τ k b (q b+1) (n b) (nativeCopyLength q n r)
        (by have h:=nativeCopyLength_ge q n r b;omega) (C b)
        (nativeForestRawAux τ k q n C r h0 P))

noncomputable def nativeForestNumericAux (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    (q n : B → ℕ) (C : NativeForestArrays q n) {d m : ℕ} :
    (r : ℕ) → (hr : r ≤ Fintype.card B) → NativeForestLabels q n C d m r hr →
      Word τ k next d m q → Word τ k next d m (nativeCopyLength q n r)
  | 0,_,_,X => wordCast τ k next (nativeCopyLength_zero q n).symm X
  | r+1,hr,F,X =>
    let h0 : r ≤ Fintype.card B := by omega
    let hb : r < Fintype.card B := by omega
    let b : B:=nativeCopy ⟨r,hb⟩
    wordCast τ k next (nativeCopyLength_step q n r hb)
      (leadingNumericGapArrayInsert τ k next b (q b+1) (n b) (nativeCopyLength q n r)
        (by have h:=nativeCopyLength_ge q n r b;omega) (C b) (F (Fin.last r))
        (nativeForestNumericAux τ k next q n C r h0 (fun i => F i.castSucc) X))

omit [Fintype B] in
private theorem wordCast_raw_eq (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l L : B → ℕ} (h : l=L) (X : Word τ k next d m l) :
    (wordCast τ k next h X).1=mixedRawLengthCast τ k h X.1 := by cases h;rfl

 theorem nativeForestNumericAux_raw (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    (q n : B → ℕ) (C : NativeForestArrays q n) {d m : ℕ}
    (r : ℕ) (hr : r ≤ Fintype.card B) (F : NativeForestLabels q n C d m r hr)
    (X : Word τ k next d m q) :
    (nativeForestNumericAux τ k next q n C r hr F X).1=nativeForestRawAux τ k q n C r hr X.1 := by
  induction r with
  | zero => exact wordCast_raw_eq τ k next (nativeCopyLength_zero q n).symm X
  | succ r ih =>
    let h0 : r ≤ Fintype.card B := by omega
    let hb : r < Fintype.card B := by omega
    let b : B:=nativeCopy ⟨r,hb⟩
    let hG : q b+1 ≤ nativeCopyLength q n r b+1 := by have h:=nativeCopyLength_ge q n r b;omega
    let Y:=nativeForestNumericAux τ k next q n C r h0 (fun i => F i.castSucc) X
    let h:=nativeCopyLength_step q n r hb
    change (wordCast τ k next h
      (leadingNumericGapArrayInsert τ k next b (q b+1) (n b) (nativeCopyLength q n r) hG (C b) (F (Fin.last r)) Y)).1=_
    exact (wordCast_raw_eq τ k next h _).trans
      ((congrArg (mixedRawLengthCast τ k h)
        (leadingNumericGapArrayInsert_raw τ k next b (q b+1) (n b) (nativeCopyLength q n r)
          hG (C b) (F (Fin.last r)) Y)).trans
        (congrArg (fun P : RawPairing τ k (nativeCopyLength q n r) =>
          mixedRawLengthCast τ k h
            (leadingRawGapArrayInsert τ k b (q b+1) (n b) (nativeCopyLength q n r) hG (C b) P))
              (ih h0 (fun i => F i.castSucc))))

 theorem nativeForestNumericAux_originalData (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    (q n : B → ℕ) (C : NativeForestArrays q n) {d m : ℕ}
    (r : ℕ) (hr : r ≤ Fintype.card B) (F : NativeForestLabels q n C d m r hr)
    (X : Word τ k next d m q) :
    originalData τ k next (nativeForestNumericAux τ k next q n C r hr F X)=originalData τ k next X := by
  induction r with
  | zero => exact wordCast_originalData τ k next (nativeCopyLength_zero q n).symm X
  | succ r ih =>
    let h0 : r ≤ Fintype.card B := by omega
    let hb : r < Fintype.card B := by omega
    let b : B:=nativeCopy ⟨r,hb⟩
    let hG : q b+1 ≤ nativeCopyLength q n r b+1 := by have h:=nativeCopyLength_ge q n r b;omega
    let Y:=nativeForestNumericAux τ k next q n C r h0 (fun i => F i.castSucc) X
    let h:=nativeCopyLength_step q n r hb
    change originalData τ k next (wordCast τ k next h
      (leadingNumericGapArrayInsert τ k next b (q b+1) (n b) (nativeCopyLength q n r) hG (C b) (F (Fin.last r)) Y))=_
    exact (wordCast_originalData τ k next h _).trans
      ((leadingNumericGapArrayInsert_originalData τ k next b (q b+1) (n b) (nativeCopyLength q n r)
        hG (C b) (F (Fin.last r)) Y).trans (ih h0 (fun i => F i.castSucc)))

noncomputable def nativeForestRaw (τ : B → FramedShape) (k : B → Fin 3)
    (q n : B → ℕ) (C : NativeForestArrays q n) (P : RawPairing τ k q) :
    RawPairing τ k (fun b => q b+n b) :=
  mixedRawLengthCast τ k (nativeCopyLength_full q n)
    (nativeForestRawAux τ k q n C (Fintype.card B) le_rfl P)

noncomputable def nativeForestWord (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    (q n : B → ℕ) (C : NativeForestArrays q n) {d m : ℕ}
    (F : NativeForestLabels q n C d m (Fintype.card B) le_rfl) (X : Word τ k next d m q) :
    Word τ k next d m (fun b => q b+n b) :=
  wordCast τ k next (nativeCopyLength_full q n)
    (nativeForestNumericAux τ k next q n C (Fintype.card B) le_rfl F X)

 theorem nativeForestWord_raw (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    (q n : B → ℕ) (C : NativeForestArrays q n) {d m : ℕ}
    (F : NativeForestLabels q n C d m (Fintype.card B) le_rfl) (X : Word τ k next d m q) :
    (nativeForestWord τ k next q n C F X).1=nativeForestRaw τ k q n C X.1 :=
  (wordCast_raw_eq τ k next (nativeCopyLength_full q n) _).trans
    (congrArg (mixedRawLengthCast τ k (nativeCopyLength_full q n))
      (nativeForestNumericAux_raw τ k next q n C _ le_rfl F X))

 theorem nativeForestWord_originalData (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    (q n : B → ℕ) (C : NativeForestArrays q n) {d m : ℕ}
    (F : NativeForestLabels q n C d m (Fintype.card B) le_rfl) (X : Word τ k next d m q) :
    originalData τ k next (nativeForestWord τ k next q n C F X)=originalData τ k next X :=
  (wordCast_originalData τ k next (nativeCopyLength_full q n) _).trans
    (nativeForestNumericAux_originalData τ k next q n C _ le_rfl F X)

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_label_weights` -/

section

/-! Exact product mass of the native independent forest labels. The fixed
finite copy enumeration contributes no ordering multiplicity. Each whole
copy family sums to its genuine all-M moment-series coefficient. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval

 theorem nativeForestLabels_card (q n : B→ℕ) (C : NativeForestArrays q n) (d m : ℕ) :
    Nat.card (NativeForestLabels q n C d m (Fintype.card B) le_rfl)=
      ∏b : B,Nat.card (IndependentLeadingGapLabels d m (q b+1) (n b) (C b)):=by
  change Nat.card ((i : Fin (Fintype.card B))→
    IndependentLeadingGapLabels d m (q (nativeCopy i)+1) (n (nativeCopy i)) (C (nativeCopy i)))=_
  rw [Nat.card_pi]
  exact (Fintype.equivFin B).symm.prod_comp (fun b=>
    Nat.card (IndependentLeadingGapLabels d m (q b+1) (n b) (C b)))

 theorem nativeForestLabels_normalized_card (q n : B→ℕ) (C : NativeForestArrays q n) (d m : ℕ) :
    (Nat.card (NativeForestLabels q n C d m (Fintype.card B) le_rfl) : ℝ)*
      (d : ℝ)⁻¹^(2*∑b : B,n b)=
        ∏b : B,gramRestrictedGapArrayWeight d m (q b+1) (n b) (fun _=>false) (C b):=by
  rw [nativeForestLabels_card,Nat.cast_prod]
  have hp : (d : ℝ)⁻¹^(2*∑b : B,n b)=∏b : B,(d : ℝ)⁻¹^(2*n b):=by
    rw [Finset.mul_sum]
    exact (Finset.prod_pow_eq_pow_sum _ _ _).symm
  rw [hp,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro b _
  exact independentLeadingGapLabels_normalized_card d m (q b+1) (n b) (C b)

 theorem nativeForestLabels_normalized_sum (q n : B→ℕ) (d m : ℕ) :
    (∑C : NativeForestArrays q n,
      (Nat.card (NativeForestLabels q n C d m (Fintype.card B) le_rfl) : ℝ)*
        (d : ℝ)⁻¹^(2*∑b : B,n b))=
      ∏b : B,PowerSeries.coeff (n b) ((gramLocalTreeWeightSeries d m)^(q b+1)):=by
  simp_rw [nativeForestLabels_normalized_card]
  rw [←Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro b _
  calc
    _=∑C : IndependentLeadingGapArray (q b+1) (n b),
        (Nat.card (IndependentLeadingGapLabels d m (q b+1) (n b) C) : ℝ)*(d : ℝ)⁻¹^(2*n b):=by
      apply Finset.sum_congr rfl
      intro C _
      exact (independentLeadingGapLabels_normalized_card d m (q b+1) (n b) C).symm
    _=PowerSeries.coeff (n b) ((gramLocalTreeWeightSeries d m)^(q b+1)):=
      independentLeadingGapLabels_normalized_sum d m (q b+1) (n b)

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_numeric_coverage` -/

section

/-! Every admissible numerical decoration of the computed whole-forest
raw writer comes from a genuine lower word and the independent local
labels of its finite copy prefix. No labels for unwritten copies are
chosen. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval
open ProtectedFreeEar

 theorem nativeForestNumericAux_raw_fiber_surjective (τ : B → FramedShape)
    (k : B → Fin 3) (next : B → B) (q n : B → ℕ) (C : NativeForestArrays q n)
    {d m : ℕ} (r : ℕ) (hr : r ≤ Fintype.card B) (P : RawPairing τ k q)
    (Y : Word τ k next d m (nativeCopyLength q n r))
    (hY : Y.1=nativeForestRawAux τ k q n C r hr P) :
    ∃ F : NativeForestLabels q n C d m r hr,∃ X : Word τ k next d m q,
      X.1=P ∧ nativeForestNumericAux τ k next q n C r hr F X=Y := by
  induction r with
  | zero =>
    obtain ⟨X,hX,he⟩:=wordCast_raw_fiber_surjective τ k next
      (nativeCopyLength_zero q n).symm P Y hY
    exact ⟨(fun i=>Fin.elim0 i),X,hX,he⟩
  | succ r ih =>
    let h0 : r ≤ Fintype.card B := by omega
    let hb : r < Fintype.card B := by omega
    let b : B:=nativeCopy ⟨r,hb⟩
    let hG : q b+1 ≤ nativeCopyLength q n r b+1 := by
      have h:=nativeCopyLength_ge q n r b
      omega
    let R:=nativeForestRawAux τ k q n C r h0 P
    let Q:=leadingRawGapArrayInsert τ k b (q b+1) (n b)
      (nativeCopyLength q n r) hG (C b) R
    let h:=nativeCopyLength_step q n r hb
    have hY' : Y.1=mixedRawLengthCast τ k h Q := hY
    obtain ⟨U,hU,heU⟩:=wordCast_raw_fiber_surjective τ k next h Q Y hY'
    obtain ⟨FH,V,hV,heH⟩:=leadingNumericGapArrayInsert_raw_fiber_surjective
      τ k next b (q b+1) (n b) (nativeCopyLength q n r) hG (C b) R U hU
    obtain ⟨FT,X,hX,heT⟩:=ih h0 V hV
    let F : NativeForestLabels q n C d m (r+1) hr := Fin.lastCases FH FT
    have hFlast : F (Fin.last r)=FH := by
      exact Fin.lastCases_last
    have hFtail : (fun i : Fin r=>F i.castSucc)=FT := by
      funext i
      exact Fin.lastCases_castSucc i
    refine ⟨F,X,hX,?_⟩
    change wordCast τ k next h
      (leadingNumericGapArrayInsert τ k next b (q b+1) (n b) (nativeCopyLength q n r)
        hG (C b) (F (Fin.last r))
        (nativeForestNumericAux τ k next q n C r h0 (fun i=>F i.castSucc) X))=Y
    rw [hFlast,hFtail,heT,heH]
    exact heU

 theorem nativeForestWord_raw_fiber_surjective (τ : B → FramedShape)
    (k : B → Fin 3) (next : B → B) (q n : B → ℕ) (C : NativeForestArrays q n)
    {d m : ℕ} (P : RawPairing τ k q) (Y : Word τ k next d m (fun b=>q b+n b))
    (hY : Y.1=nativeForestRaw τ k q n C P) :
    ∃ F : NativeForestLabels q n C d m (Fintype.card B) le_rfl,
      ∃ X : Word τ k next d m q,X.1=P ∧ nativeForestWord τ k next q n C F X=Y := by
  obtain ⟨U,hU,heU⟩:=wordCast_raw_fiber_surjective τ k next
    (nativeCopyLength_full q n) (nativeForestRawAux τ k q n C _ le_rfl P) Y hY
  obtain ⟨F,X,hX,he⟩:=nativeForestNumericAux_raw_fiber_surjective
    τ k next q n C _ le_rfl P U hU
  refine ⟨F,X,hX,?_⟩
  exact (congrArg (wordCast τ k next (nativeCopyLength_full q n)) he).trans heU

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_retained_slots` -/

section

/-! The finite-copy writer preserves every retained source slot and its
Hermite ordinal. Its actual composed old-slot embedding has the native
increasing source positions in a written copy, and fixes unwritten copies.
The corresponding mate transport is derived from the genuine raw writer. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval
open ProtectedFreeEar

 def sourceSlot (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (c : B)
    (f : VerticalRootPairWick.Factor (τ c)) (a : Fin (VerticalRootPairWick.degree (τ c) (k c) f)) :
    GlobalSlots (productDegree τ k l) := ⟨⟨c,Sum.inl f⟩,a⟩

 omit [Fintype B] in
 theorem slotLengthEquiv_sourceSlot (τ : B → FramedShape) (k : B → Fin 3)
    {l L : B → ℕ} (h : l=L) (c : B) (f : VerticalRootPairWick.Factor (τ c))
    (a : Fin (VerticalRootPairWick.degree (τ c) (k c) f)) :
    slotLengthEquiv τ k h (sourceSlot τ k l c f a)=sourceSlot τ k L c f a := by cases h;rfl

 omit [Fintype B] in
 theorem slotLengthEquiv_gramSlot (τ : B → FramedShape) (k : B → Fin 3)
    {l L : B → ℕ} (h : l=L) (c : B) (e : Fin (l c)) (u : Fin 4) :
    slotLengthEquiv τ k h (FreeLinearInterval.gramSlot τ k c e u)=
      FreeLinearInterval.gramSlot τ k c (Fin.cast (congrFun h c) e) u := by cases h;rfl

 omit [Fintype B] in
 theorem leadingRawOldSlots_sourceSlot (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b c : B) (p : Fin (l b+1)) (t : ℕ) (C : GramRootedLeadingWord t)
    (f : VerticalRootPairWick.Factor (τ c)) (a : Fin (VerticalRootPairWick.degree (τ c) (k c) f)) :
    leadingRawOldSlots τ k l b p t C (sourceSlot τ k l c f a)=
      sourceSlot τ k (growLength l b t) c f a := by
  cases t with
  | zero => exact slotLengthEquiv_sourceSlot τ k (growLength_zero l b).symm c f a
  | succ t =>
    apply intervalSlot_ext
    · exact (slotEquiv_old_factor τ k l b p _).trans (factorEquiv_source_literal τ l b c p f)
    · rfl

 omit [Fintype B] in
 theorem leadingArrayOldSlots_sourceSlot (τ : B → FramedShape) (k : B → Fin 3)
    (b : B) (r n : ℕ) (l : B → ℕ) (hr : r ≤ l b+1) (C : IndependentLeadingGapArray r n)
    (c : B) (f : VerticalRootPairWick.Factor (τ c))
    (a : Fin (VerticalRootPairWick.degree (τ c) (k c) f)) :
    leadingArrayOldSlots τ k b r n l hr C (sourceSlot τ k l c f a)=
      sourceSlot τ k (growLength l b n) c f a := by
  induction r generalizing n l with
  | zero =>
    cases n with
    | zero => exact slotLengthEquiv_sourceSlot τ k (growLength_zero l b).symm c f a
    | succ n => exact Empty.elim C
  | succ r ih =>
    let p : Fin (l b+1):=⟨r,by omega⟩
    let hr' : r ≤ growLength l b C.1.val b+1 := by rw [growLength_same];omega
    let h:=growLength_comp_of_le l b n C.1.val (by have h:=C.1.isLt;omega)
    change slotLengthEquiv τ k h
      (leadingArrayOldSlots τ k b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2
        (leadingRawOldSlots τ k l b p C.1.val C.2.1 (sourceSlot τ k l c f a)))=_
    exact (congrArg (fun w=>slotLengthEquiv τ k h
      (leadingArrayOldSlots τ k b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 w))
        (leadingRawOldSlots_sourceSlot τ k l b c p C.1.val C.2.1 f a)).trans
      ((congrArg (slotLengthEquiv τ k h)
        (ih (n-C.1.val) (growLength l b C.1.val) hr' C.2.2)).trans
          (slotLengthEquiv_sourceSlot τ k h c f a))

 omit [Fintype B] in
 theorem leadingArrayOldSlots_gramSlot_other (τ : B → FramedShape) (k : B → Fin 3)
    (b c : B) (hc : c≠b) (r n : ℕ) (l : B → ℕ) (hr : r ≤ l b+1)
    (C : IndependentLeadingGapArray r n) (e : Fin (l c)) (u : Fin 4) :
    ∃ f : Fin (growLength l b n c),
      leadingArrayOldSlots τ k b r n l hr C (FreeLinearInterval.gramSlot τ k c e u)=
        FreeLinearInterval.gramSlot τ k c f u ∧ f.val=e.val := by
  induction r generalizing n l with
  | zero =>
    cases n with
    | zero =>
      refine ⟨Fin.cast (congrFun (growLength_zero l b).symm c) e,?_,rfl⟩
      exact slotLengthEquiv_gramSlot τ k (growLength_zero l b).symm c e u
    | succ n => exact Empty.elim C
  | succ r ih =>
    let p : Fin (l b+1):=⟨r,by omega⟩
    let e':=retainedEdge (t:=C.1.val) l b p c e
    let hr' : r ≤ growLength l b C.1.val b+1 := by rw [growLength_same];omega
    let h:=growLength_comp_of_le l b n C.1.val (by have h:=C.1.isLt;omega)
    obtain ⟨f,hf,hfv⟩:=ih (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 e'
    refine ⟨Fin.cast (congrFun h c) f,?_,?_⟩
    · change slotLengthEquiv τ k h
        (leadingArrayOldSlots τ k b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2
          (leadingRawOldSlots τ k l b p C.1.val C.2.1 (FreeLinearInterval.gramSlot τ k c e u)))=_
      exact (congrArg (fun w=>slotLengthEquiv τ k h
        (leadingArrayOldSlots τ k b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 w))
          (leadingRawOldSlots_gramSlot τ k l b c p C.1.val C.2.1 e u)).trans
        ((congrArg (slotLengthEquiv τ k h) hf).trans (slotLengthEquiv_gramSlot τ k h c f u))
    · have he : e'.val=e.val := by simp only [e',retainedEdge,hc,false_and,ite_false]
      exact hfv.trans he

noncomputable def nativeForestOldSlotsAux (τ : B → FramedShape) (k : B → Fin 3)
    (q n : B → ℕ) (C : NativeForestArrays q n) :
    (r : ℕ) → (hr : r ≤ Fintype.card B) →
      GlobalSlots (productDegree τ k q) ↪ GlobalSlots (productDegree τ k (nativeCopyLength q n r))
  | 0,_ => (slotLengthEquiv τ k (nativeCopyLength_zero q n).symm).toEmbedding
  | r+1,hr =>
    let h0 : r ≤ Fintype.card B:=by omega
    let hb : r < Fintype.card B:=by omega
    let b : B:=nativeCopy ⟨r,hb⟩
    (nativeForestOldSlotsAux τ k q n C r h0).trans
      ((leadingArrayOldSlots τ k b (q b+1) (n b) (nativeCopyLength q n r)
        (by have h:=nativeCopyLength_ge q n r b;omega) (C b)).trans
          (slotLengthEquiv τ k (nativeCopyLength_step q n r hb)).toEmbedding)

 theorem nativeForestRawAux_old_mate (τ : B → FramedShape) (k : B → Fin 3)
    (q n : B → ℕ) (C : NativeForestArrays q n) (r : ℕ) (hr : r ≤ Fintype.card B)
    (P : RawPairing τ k q) (z : GlobalSlots (productDegree τ k q)) :
    (nativeForestRawAux τ k q n C r hr P).val (nativeForestOldSlotsAux τ k q n C r hr z)=
      nativeForestOldSlotsAux τ k q n C r hr (P.val z) := by
  induction r with
  | zero => exact mixedRawLengthCast_mate τ k (nativeCopyLength_zero q n).symm P z
  | succ r ih =>
    let h0 : r ≤ Fintype.card B:=by omega
    let hb : r < Fintype.card B:=by omega
    let b : B:=nativeCopy ⟨r,hb⟩
    let hG : q b+1 ≤ nativeCopyLength q n r b+1:=by have h:=nativeCopyLength_ge q n r b;omega
    let R:=nativeForestRawAux τ k q n C r h0 P
    let E:=nativeForestOldSlotsAux τ k q n C r h0
    let Q:=leadingRawGapArrayInsert τ k b (q b+1) (n b) (nativeCopyLength q n r) hG (C b) R
    let A:=leadingArrayOldSlots τ k b (q b+1) (n b) (nativeCopyLength q n r) hG (C b)
    let h:=nativeCopyLength_step q n r hb
    change (mixedRawLengthCast τ k h Q).val (slotLengthEquiv τ k h (A (E z)))=
      slotLengthEquiv τ k h (A (E (P.val z)))
    exact (mixedRawLengthCast_mate τ k h Q (A (E z))).trans
      ((congrArg (slotLengthEquiv τ k h)
        (leadingRawGapArrayInsert_old_mate τ k b (q b+1) (n b) (nativeCopyLength q n r) hG (C b) R (E z))).trans
          (congrArg (fun w=>slotLengthEquiv τ k h (A w)) (ih h0)))

 theorem nativeForestOldSlotsAux_sourceSlot (τ : B → FramedShape) (k : B → Fin 3)
    (q n : B → ℕ) (C : NativeForestArrays q n) (r : ℕ) (hr : r ≤ Fintype.card B)
    (c : B) (f : VerticalRootPairWick.Factor (τ c))
    (a : Fin (VerticalRootPairWick.degree (τ c) (k c) f)) :
    nativeForestOldSlotsAux τ k q n C r hr (sourceSlot τ k q c f a)=
      sourceSlot τ k (nativeCopyLength q n r) c f a := by
  induction r with
  | zero => exact slotLengthEquiv_sourceSlot τ k (nativeCopyLength_zero q n).symm c f a
  | succ r ih =>
    let h0 : r ≤ Fintype.card B:=by omega
    let hb : r < Fintype.card B:=by omega
    let b : B:=nativeCopy ⟨r,hb⟩
    let hG : q b+1 ≤ nativeCopyLength q n r b+1:=by have h:=nativeCopyLength_ge q n r b;omega
    let h:=nativeCopyLength_step q n r hb
    change slotLengthEquiv τ k h
      (leadingArrayOldSlots τ k b (q b+1) (n b) (nativeCopyLength q n r) hG (C b)
        (nativeForestOldSlotsAux τ k q n C r h0 (sourceSlot τ k q c f a)))=_
    rw [ih,leadingArrayOldSlots_sourceSlot]
    exact slotLengthEquiv_sourceSlot τ k h c f a

noncomputable def nativeForestOldSlots (τ : B → FramedShape) (k : B → Fin 3)
    (q n : B → ℕ) (C : NativeForestArrays q n) :
    GlobalSlots (productDegree τ k q) ↪ GlobalSlots (productDegree τ k (fun b=>q b+n b)) :=
  (nativeForestOldSlotsAux τ k q n C (Fintype.card B) le_rfl).trans
    (slotLengthEquiv τ k (nativeCopyLength_full q n)).toEmbedding

 theorem nativeForestRaw_old_mate (τ : B → FramedShape) (k : B → Fin 3)
    (q n : B → ℕ) (C : NativeForestArrays q n) (P : RawPairing τ k q)
    (z : GlobalSlots (productDegree τ k q)) :
    (nativeForestRaw τ k q n C P).val (nativeForestOldSlots τ k q n C z)=
      nativeForestOldSlots τ k q n C (P.val z) :=
  (mixedRawLengthCast_mate τ k (nativeCopyLength_full q n) _ _).trans
    (congrArg (slotLengthEquiv τ k (nativeCopyLength_full q n))
      (nativeForestRawAux_old_mate τ k q n C _ le_rfl P z))

 theorem nativeForestOldSlots_sourceSlot (τ : B → FramedShape) (k : B → Fin 3)
    (q n : B → ℕ) (C : NativeForestArrays q n) (c : B)
    (f : VerticalRootPairWick.Factor (τ c)) (a : Fin (VerticalRootPairWick.degree (τ c) (k c) f)) :
    nativeForestOldSlots τ k q n C (sourceSlot τ k q c f a)=
      sourceSlot τ k (fun b=>q b+n b) c f a :=
  (congrArg (slotLengthEquiv τ k (nativeCopyLength_full q n))
    (nativeForestOldSlotsAux_sourceSlot τ k q n C _ le_rfl c f a)).trans
      (slotLengthEquiv_sourceSlot τ k (nativeCopyLength_full q n) c f a)

noncomputable def nativeForestSourceMap (q n : B → ℕ) (C : NativeForestArrays q n)
    (c : B) (x : ℕ) : ℕ :=
  gramOrderedGapArraySourceMap (q c+1) (n c)
    (gramRestrictedGapArrayEmbed (q c+1) (n c) (fun _=>false) (C c)) x

 theorem nativeForestOldSlotsAux_gramSlot (τ : B → FramedShape) (k : B → Fin 3)
    (q n : B → ℕ) (C : NativeForestArrays q n) (r : ℕ) (hr : r ≤ Fintype.card B)
    (c : B) (e : Fin (q c)) (u : Fin 4) :
    ∃ f : Fin (nativeCopyLength q n r c),
      nativeForestOldSlotsAux τ k q n C r hr (FreeLinearInterval.gramSlot τ k c e u)=
        FreeLinearInterval.gramSlot τ k c f u ∧
      f.val+1=(if (nativeCopyRank c).val< r then nativeForestSourceMap q n C c (e.val+1) else e.val+1) := by
  induction r with
  | zero =>
    refine ⟨Fin.cast (congrFun (nativeCopyLength_zero q n).symm c) e,?_,?_⟩
    · exact slotLengthEquiv_gramSlot τ k (nativeCopyLength_zero q n).symm c e u
    · simp
  | succ r ih =>
    let h0 : r ≤ Fintype.card B:=by omega
    let hb : r < Fintype.card B:=by omega
    let b : B:=nativeCopy ⟨r,hb⟩
    let hG : q b+1 ≤ nativeCopyLength q n r b+1:=by have h:=nativeCopyLength_ge q n r b;omega
    let h:=nativeCopyLength_step q n r hb
    obtain ⟨f,hf,hfv⟩:=ih h0
    by_cases hc : c=b
    · subst c
      have hbr : (nativeCopyRank b).val=r:=congrArg Fin.val (nativeCopyRank_copy ⟨r,hb⟩)
      have he : f.val=e.val := by
        simp only [hbr,Nat.lt_irrefl,ite_false] at hfv
        omega
      obtain ⟨g,hg,hgv⟩:=leadingArrayOldSlots_gram τ k b (q b+1) (n b)
        (nativeCopyLength q n r) hG (C b) f u
      refine ⟨Fin.cast (congrFun h b) g,?_,?_⟩
      · change slotLengthEquiv τ k h
          (leadingArrayOldSlots τ k b (q b+1) (n b) (nativeCopyLength q n r) hG (C b)
            (nativeForestOldSlotsAux τ k q n C r h0 (FreeLinearInterval.gramSlot τ k b e u)))=_
        rw [hf,hg]
        exact slotLengthEquiv_gramSlot τ k h b g u
      · change g.val+1=(if (nativeCopyRank b).val< r+1 then nativeForestSourceMap q n C b (e.val+1) else e.val+1)
        simp only [hbr,Nat.lt_succ_self,ite_true]
        change g.val+1=nativeForestSourceMap q n C b (f.val+1) at hgv
        exact hgv.trans (congrArg (nativeForestSourceMap q n C b) (congrArg (fun a : ℕ=>a+1) he))
    · have hne : (nativeCopyRank c).val≠r := by
        intro he
        apply hc
        apply (Fintype.equivFin B).injective
        exact (Fin.ext he).trans (nativeCopyRank_copy ⟨r,hb⟩).symm
      obtain ⟨g,hg,hgv⟩:=leadingArrayOldSlots_gramSlot_other τ k b c hc (q b+1) (n b)
        (nativeCopyLength q n r) hG (C b) f u
      refine ⟨Fin.cast (congrFun h c) g,?_,?_⟩
      · change slotLengthEquiv τ k h
          (leadingArrayOldSlots τ k b (q b+1) (n b) (nativeCopyLength q n r) hG (C b)
            (nativeForestOldSlotsAux τ k q n C r h0 (FreeLinearInterval.gramSlot τ k c e u)))=_
        rw [hf,hg]
        exact slotLengthEquiv_gramSlot τ k h c g u
      · have hi : (if (nativeCopyRank c).val< r+1 then nativeForestSourceMap q n C c (e.val+1) else e.val+1)=
            (if (nativeCopyRank c).val< r then nativeForestSourceMap q n C c (e.val+1) else e.val+1) := by
          split_ifs <;> omega
        exact (congrArg (fun a : ℕ=>a+1) hgv).trans (hfv.trans hi.symm)

 theorem nativeForestOldSlots_gramSlot (τ : B → FramedShape) (k : B → Fin 3)
    (q n : B → ℕ) (C : NativeForestArrays q n) (c : B) (e : Fin (q c)) (u : Fin 4) :
    ∃ f : Fin (q c+n c),
      nativeForestOldSlots τ k q n C (FreeLinearInterval.gramSlot τ k c e u)=
        FreeLinearInterval.gramSlot τ k c f u ∧
      f.val+1=nativeForestSourceMap q n C c (e.val+1) := by
  obtain ⟨f,hf,hfv⟩:=nativeForestOldSlotsAux_gramSlot τ k q n C _ le_rfl c e u
  refine ⟨Fin.cast (congrFun (nativeCopyLength_full q n) c) f,?_,?_⟩
  · exact (congrArg (slotLengthEquiv τ k (nativeCopyLength_full q n)) hf).trans
      (slotLengthEquiv_gramSlot τ k (nativeCopyLength_full q n) c f u)
  · change f.val+1=nativeForestSourceMap q n C c (e.val+1)
    simpa only [ite_eq_left (nativeCopyRank c).isLt] using hfv

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_inserted_slots` -/

section

/-! Every local array word acts on its actual affine slots in the
finite-copy writer. Earlier inserted slots are retained literally by a
later insertion in another copy. No global raw reconstruction equation
is assumed. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval
open ProtectedFreeEar

noncomputable def nativeForestLocalEdgeAux (q n : B → ℕ) (C : NativeForestArrays q n)
    (r : ℕ) (c : B) (hc : (nativeCopyRank c).val< r) (j : Fin (q c+1))
    (W : Σt : ℕ,GramRootedLeadingWord t) (hw : independentLeadingGapLookup (C c) j=W)
    (e : Fin W.1) : Fin (nativeCopyLength q n r c) :=
  let f:=nativeWordEdge q c (q c+1) (n c) le_rfl (C c) j W hw e
  ⟨f.val,by simpa only [growLength_same,nativeCopyLength,ite_eq_left hc] using f.isLt⟩

 theorem nativeForestLocalEdgeAux_val (q n : B → ℕ) (C : NativeForestArrays q n)
    (r : ℕ) (c : B) (hc : (nativeCopyRank c).val< r) (j : Fin (q c+1))
    (W : Σt : ℕ,GramRootedLeadingWord t) (hw : independentLeadingGapLookup (C c) j=W)
    (e : Fin W.1) :
    (nativeForestLocalEdgeAux q n C r c hc j W hw e).val=
      j.val+independentLeadingGapPrefix (q c+1) (n c) (C c) j.val+e.val :=
  nativeWordEdge_val q c (q c+1) (n c) le_rfl (C c) j W hw e

noncomputable def nativeForestLocalSlotAux (τ : B → FramedShape) (k : B → Fin 3)
    (q n : B → ℕ) (C : NativeForestArrays q n) (r : ℕ) (c : B)
    (hc : (nativeCopyRank c).val< r) (j : Fin (q c+1))
    (W : Σt : ℕ,GramRootedLeadingWord t) (hw : independentLeadingGapLookup (C c) j=W)
    (z : GramWickSlot W.1) : GlobalSlots (productDegree τ k (nativeCopyLength q n r)) :=
  FreeLinearInterval.gramSlot τ k c (nativeForestLocalEdgeAux q n C r c hc j W hw z.1.1) z.1.2

private theorem localSlot_step_new (τ : B → FramedShape) (k : B → Fin 3)
    (q n : B → ℕ) (C : NativeForestArrays q n) (r : ℕ) (hb : r < Fintype.card B)
    (j : Fin (q (nativeCopy ⟨r,hb⟩)+1)) (W : Σt : ℕ,GramRootedLeadingWord t)
    (hw : independentLeadingGapLookup (C (nativeCopy ⟨r,hb⟩)) j=W) (z : GramWickSlot W.1) :
    slotLengthEquiv τ k (nativeCopyLength_step q n r hb)
      (nativeWordSlot τ k (nativeCopyLength q n r) (nativeCopy ⟨r,hb⟩)
        (q (nativeCopy ⟨r,hb⟩)+1) (n (nativeCopy ⟨r,hb⟩))
        (by have h:=nativeCopyLength_ge q n r (nativeCopy ⟨r,hb⟩);omega)
        (C (nativeCopy ⟨r,hb⟩)) j W hw z)=
      nativeForestLocalSlotAux τ k q n C (r+1) (nativeCopy ⟨r,hb⟩)
        (by rw [nativeCopyRank_copy];exact Nat.lt_succ_self r) j W hw z := by
  let b : B:=nativeCopy ⟨r,hb⟩
  let hG : q b+1 ≤ nativeCopyLength q n r b+1:=by have h:=nativeCopyLength_ge q n r b;omega
  let h:=nativeCopyLength_step q n r hb
  change slotLengthEquiv τ k h
    (FreeLinearInterval.gramSlot τ k b
      (nativeWordEdge (nativeCopyLength q n r) b (q b+1) (n b) hG (C b) j W hw z.1.1) z.1.2)=_
  rw [slotLengthEquiv_gramSlot]
  apply congrArg (fun e : Fin (nativeCopyLength q n (r+1) b)=>FreeLinearInterval.gramSlot τ k b e z.1.2)
  apply Fin.ext
  exact (nativeWordEdge_val (nativeCopyLength q n r) b (q b+1) (n b) hG (C b) j W hw z.1.1).trans
    (nativeForestLocalEdgeAux_val q n C (r+1) b _ j W hw z.1.1).symm

private theorem localSlot_step_old (τ : B → FramedShape) (k : B → Fin 3)
    (q n : B → ℕ) (C : NativeForestArrays q n) (r : ℕ) (hb : r < Fintype.card B)
    (c : B) (hc : (nativeCopyRank c).val< r) (j : Fin (q c+1))
    (W : Σt : ℕ,GramRootedLeadingWord t) (hw : independentLeadingGapLookup (C c) j=W)
    (z : GramWickSlot W.1) :
    slotLengthEquiv τ k (nativeCopyLength_step q n r hb)
      (leadingArrayOldSlots τ k (nativeCopy ⟨r,hb⟩) (q (nativeCopy ⟨r,hb⟩)+1)
        (n (nativeCopy ⟨r,hb⟩)) (nativeCopyLength q n r)
        (by have h:=nativeCopyLength_ge q n r (nativeCopy ⟨r,hb⟩);omega)
        (C (nativeCopy ⟨r,hb⟩)) (nativeForestLocalSlotAux τ k q n C r c hc j W hw z))=
      nativeForestLocalSlotAux τ k q n C (r+1) c (by omega) j W hw z := by
  let b : B:=nativeCopy ⟨r,hb⟩
  let hG : q b+1 ≤ nativeCopyLength q n r b+1:=by have h:=nativeCopyLength_ge q n r b;omega
  let h:=nativeCopyLength_step q n r hb
  have hcb : c≠b := by
    intro he
    have hbr : (nativeCopyRank b).val=r:=congrArg Fin.val (nativeCopyRank_copy ⟨r,hb⟩)
    rw [he,hbr] at hc
    exact (Nat.lt_irrefl r) hc
  obtain ⟨f,hf,hfv⟩:=leadingArrayOldSlots_gramSlot_other τ k b c hcb
    (q b+1) (n b) (nativeCopyLength q n r) hG (C b)
    (nativeForestLocalEdgeAux q n C r c hc j W hw z.1.1) z.1.2
  change slotLengthEquiv τ k h
    (leadingArrayOldSlots τ k b (q b+1) (n b) (nativeCopyLength q n r) hG (C b)
      (FreeLinearInterval.gramSlot τ k c
        (nativeForestLocalEdgeAux q n C r c hc j W hw z.1.1) z.1.2))=_
  rw [hf,slotLengthEquiv_gramSlot]
  apply congrArg (fun e : Fin (nativeCopyLength q n (r+1) c)=>FreeLinearInterval.gramSlot τ k c e z.1.2)
  apply Fin.ext
  exact hfv

 theorem nativeForestRawAux_local_mate (τ : B → FramedShape) (k : B → Fin 3)
    (q n : B → ℕ) (C : NativeForestArrays q n) (r : ℕ) (hr : r ≤ Fintype.card B)
    (P : RawPairing τ k q) (c : B) (hc : (nativeCopyRank c).val< r)
    (j : Fin (q c+1)) (W : Σt : ℕ,GramRootedLeadingWord t)
    (hw : independentLeadingGapLookup (C c) j=W) (z : GramWickSlot W.1) :
    (nativeForestRawAux τ k q n C r hr P).val (nativeForestLocalSlotAux τ k q n C r c hc j W hw z)=
      nativeForestLocalSlotAux τ k q n C r c hc j W hw (rootedLeadingMate W.1 W.2 z) := by
  induction r with
  | zero => exact False.elim (Nat.not_lt_zero _ hc)
  | succ r ih =>
    let h0 : r ≤ Fintype.card B:=Nat.le_trans (Nat.le_succ r) hr
    let hb : r < Fintype.card B:=Nat.lt_of_lt_of_le (Nat.lt_succ_self r) hr
    let b : B:=nativeCopy ⟨r,hb⟩
    let hG : q b+1 ≤ nativeCopyLength q n r b+1:=by have h:=nativeCopyLength_ge q n r b;omega
    let h:=nativeCopyLength_step q n r hb
    let R:=nativeForestRawAux τ k q n C r h0 P
    let Q:=leadingRawGapArrayInsert τ k b (q b+1) (n b) (nativeCopyLength q n r) hG (C b) R
    change (mixedRawLengthCast τ k h Q).val (nativeForestLocalSlotAux τ k q n C (r+1) c hc j W hw z)=_
    by_cases he : c=b
    · clear ih
      subst c
      let Z:=nativeWordSlot τ k (nativeCopyLength q n r) b (q b+1) (n b) hG (C b) j W hw
      have hz : slotLengthEquiv τ k h (Z z)=nativeForestLocalSlotAux τ k q n C (r+1) b hc j W hw z :=
        localSlot_step_new τ k q n C r hb j W hw z
      have hm : slotLengthEquiv τ k h (Z (rootedLeadingMate W.1 W.2 z))=
          nativeForestLocalSlotAux τ k q n C (r+1) b hc j W hw (rootedLeadingMate W.1 W.2 z) :=
        localSlot_step_new τ k q n C r hb j W hw _
      exact (congrArg (fun w=>(mixedRawLengthCast τ k h Q).val w) hz.symm).trans
        ((mixedRawLengthCast_mate τ k h Q (Z z)).trans
          ((congrArg (slotLengthEquiv τ k h)
            (leadingRawGapArrayInsert_inserted_mate τ k b (q b+1) (n b)
              (nativeCopyLength q n r) hG (C b) R j W hw z)).trans hm))
    · have hcr : (nativeCopyRank c).val< r := by
        have hne : (nativeCopyRank c).val≠r := by
          intro hce
          apply he
          apply (Fintype.equivFin B).injective
          exact (Fin.ext hce).trans (nativeCopyRank_copy ⟨r,hb⟩).symm
        omega
      let A:=leadingArrayOldSlots τ k b (q b+1) (n b) (nativeCopyLength q n r) hG (C b)
      let Z:=nativeForestLocalSlotAux τ k q n C r c hcr j W hw
      have hz : slotLengthEquiv τ k h (A (Z z))=nativeForestLocalSlotAux τ k q n C (r+1) c hc j W hw z :=
        localSlot_step_old τ k q n C r hb c hcr j W hw z
      have hm : slotLengthEquiv τ k h (A (Z (rootedLeadingMate W.1 W.2 z)))=
          nativeForestLocalSlotAux τ k q n C (r+1) c hc j W hw (rootedLeadingMate W.1 W.2 z) :=
        localSlot_step_old τ k q n C r hb c hcr j W hw _
      exact (congrArg (fun w=>(mixedRawLengthCast τ k h Q).val w) hz.symm).trans
        ((mixedRawLengthCast_mate τ k h Q (A (Z z))).trans
          ((congrArg (slotLengthEquiv τ k h)
            (leadingRawGapArrayInsert_old_mate τ k b (q b+1) (n b) (nativeCopyLength q n r) hG (C b) R (Z z))).trans
              ((congrArg (fun w=>slotLengthEquiv τ k h (A w)) (ih h0 hcr)).trans hm)))

noncomputable def nativeForestLocalSlot (τ : B → FramedShape) (k : B → Fin 3)
    (q n : B → ℕ) (C : NativeForestArrays q n) (c : B) (j : Fin (q c+1))
    (W : Σt : ℕ,GramRootedLeadingWord t) (hw : independentLeadingGapLookup (C c) j=W)
    (z : GramWickSlot W.1) : GlobalSlots (productDegree τ k (fun b=>q b+n b)) :=
  slotLengthEquiv τ k (nativeCopyLength_full q n)
    (nativeForestLocalSlotAux τ k q n C (Fintype.card B) c (nativeCopyRank c).isLt j W hw z)

 theorem nativeForestRaw_local_mate (τ : B → FramedShape) (k : B → Fin 3)
    (q n : B → ℕ) (C : NativeForestArrays q n) (P : RawPairing τ k q)
    (c : B) (j : Fin (q c+1)) (W : Σt : ℕ,GramRootedLeadingWord t)
    (hw : independentLeadingGapLookup (C c) j=W) (z : GramWickSlot W.1) :
    (nativeForestRaw τ k q n C P).val (nativeForestLocalSlot τ k q n C c j W hw z)=
      nativeForestLocalSlot τ k q n C c j W hw (rootedLeadingMate W.1 W.2 z) :=
  (mixedRawLengthCast_mate τ k (nativeCopyLength_full q n) _ _).trans
    (congrArg (slotLengthEquiv τ k (nativeCopyLength_full q n))
      (nativeForestRawAux_local_mate τ k q n C _ le_rfl P c (nativeCopyRank c).isLt j W hw z))

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
