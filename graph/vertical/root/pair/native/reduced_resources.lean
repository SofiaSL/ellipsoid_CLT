import graph.vertical.root.pair.leading.interval_other_graft
import graph.vertical.root.pair.native.graft_residual_length
import graph.vertical.root.pair.native.forest_family
import graph.vertical.root.pair.native.forest
import graph.finite.exceptional_count
import graph.vertical.root.pair.polynomial_trace_moment
import graph.vertical.root.pair.exact_cut_mark_ledger
import graph.vertical.root.pair.reduced_continuation_charge

/-!
# Reduced resources

This module collects the following parts, each in its own section:

- `other_residual_length`: The actual maximal-forest residual length of every other copy is unchanged by a genuine graft. Coverage by any leading interval is proved equivalent to actual maximal coverage before the inverse inter
- `forest_residual_length`: The complete original residual length is recovered from the actual native output in every copy. Each written copy uses its genuine frontier; all other copies use the exact inverse interval transport.
- `forest_family_equiv`: Full actual independent leading-forest equivalence. Residual lengths are recovered from the genuine maximal forest of the decoded word; then the fixed-length native inverse recovers every array and nu
- `forest_signed_sum`: The whole actual signed sum reindexes by its genuine independent native forest before any absolute value. The original source/root weight is unchanged. Every local label sum has its exact all-M moment
- `forest_polynomial_sum`: Exact bounded polynomial response of the full native forest family. All length coefficients are kept signed. The independent gap sums factor only after the whole original word sum has been reindexed.
- `forest_trace_reduction`: The actual original mixed-source polynomial trace moment is reduced by its complete native forest. The whole signed response coefficients, all three source sectors and Gaussian normalization remain ex
- `reduced_resources`: The actual native residual domain itself supplies the no-leading and one-edge-loop exclusions used by the continuation estimate. Singleton physical rows still require the genuine strip extraction.
-/

/-! ## `other_residual_length` -/

section

/-! The actual maximal-forest residual length of every other copy is
unchanged by a genuine graft. Coverage by any leading interval is proved
equivalent to actual maximal coverage before the inverse interval map is
used; no maximal-component correspondence is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar

 theorem removed_literal_iff_leading (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l : B→ℕ} {d m : ℕ} (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)
    (c : B) (e : Fin (l c)) (u : Fin 4) :
    Removed τ k next P X (literalGramSlot τ k l c e u)↔
      ∃I : LinearSite l,LeadingAt τ k next P X I ∧ I.1=c ∧ I.start≤ e.val ∧ e.val< I.stop:=by
  rw [removed_literal_iff]
  constructor
  · rintro ⟨I,hc,hs,ht⟩
    exact ⟨I.val,I.property.1,hc,hs,ht⟩
  · rintro ⟨I,hI,hc,hs,ht⟩
    obtain ⟨J,hJ,hIJ⟩:=exists_maximal_leading τ k next P X I hI
    exact ⟨⟨J,hJ⟩,hIJ.1.symm.trans hc,le_trans hIJ.2.1 hs,lt_of_lt_of_le ht hIJ.2.2⟩

 theorem native_other_removed_retained_iff (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l : B→ℕ} {t d m d' m' : ℕ} (b c : B) (hne : c≠b) (p : Fin (l b+1))
    (Q : GramRawPairing t) (X : Word τ k next d m l)
    (Y : SameRawNumericLabels τ k (growLength l b t) next (rawInsert τ k l b p Q X.1) d' m')
    (e : Fin (l c)) :
    Removed τ k next (rawInsert τ k l b p Q X.1) Y
      (literalGramSlot τ k (growLength l b t) c (retainedEdge (t:=t) l b p c e) 0)↔
        Removed τ k next X.1 X.2 (literalGramSlot τ k l c e 0):=by
  have he : (retainedEdge (t:=t) l b p c e).val=e.val:=by simp only [retainedEdge,hne,false_and,ite_false]
  rw [removed_literal_iff_leading,removed_literal_iff_leading]
  constructor
  · rintro ⟨J,hJ,hc,hs,ht⟩
    have hneJ : J.1≠b:=fun h=>hne (hc.symm.trans h)
    let I:=otherUngraftSite b J hneJ
    have hI : LeadingAt τ k next X.1 X.2 I:=by
      apply (otherGraftSite_leading_iff τ k next I b hneJ p Q X.1 X.2 Y).mp
      exact (otherGraftSite_ungraft b J hneJ).symm ▸ hJ
    refine ⟨I,hI,hc,?_,?_⟩
    · exact he ▸ hs
    · exact he ▸ ht
  · rintro ⟨I,hI,hc,hs,ht⟩
    have hneI : I.1≠b:=fun h=>hne (hc.symm.trans h)
    let J:=otherGraftSite (t:=t) I b hneI
    exact ⟨J,otherGraftSite_leading τ k next I b hneI p Q X.1 X.2 Y hI,hc,he.symm ▸ hs,he.symm ▸ ht⟩

 theorem native_other_retained_mem_iff (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l : B→ℕ} {t d m d' m' : ℕ} (b c : B) (hne : c≠b) (p : Fin (l b+1))
    (Q : GramRawPairing t) (X : Word τ k next d m l)
    (Y : SameRawNumericLabels τ k (growLength l b t) next (rawInsert τ k l b p Q X.1) d' m')
    (e : Fin (l c)) :
    retainedEdge (t:=t) l b p c e∈forestRetainedEdges τ k next (rawInsert τ k l b p Q X.1) Y c↔
      e∈forestRetainedEdges τ k next X.1 X.2 c:=by
  simp only [forestRetainedEdges,forestRemovedEdges,Finset.mem_sdiff,Finset.mem_univ,
    Finset.mem_filter,true_and,native_other_removed_retained_iff τ k next b c hne p Q X Y]

 theorem native_other_forestResidualLength (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l : B→ℕ} {t d m d' m' : ℕ} (b c : B) (hne : c≠b) (p : Fin (l b+1))
    (Q : GramRawPairing t) (X : Word τ k next d m l)
    (Y : SameRawNumericLabels τ k (growLength l b t) next (rawInsert τ k l b p Q X.1) d' m') :
    forestResidualLength τ k next (rawInsert τ k l b p Q X.1) Y c=forestResidualLength τ k next X.1 X.2 c:=by
  unfold forestResidualLength
  symm
  apply Finset.card_bij (fun e _=>retainedEdge (t:=t) l b p c e)
  · intro e he
    exact (native_other_retained_mem_iff τ k next b c hne p Q X Y e).mpr he
  · intro e he f hf h
    apply Fin.ext
    have hh:=congrArg Fin.val h
    simpa only [retainedEdge,hne,false_and,ite_false] using hh
  · intro f hf
    let e : Fin (l c):=Fin.cast (growLength_other (t:=t) l b c hne) f
    have he : retainedEdge (t:=t) l b p c e=f:=by
      apply Fin.ext
      change (if c=b ∧ p.val≤ f.val then f.val+t else f.val)=f.val
      simp only [hne,false_and,ite_false]
    exact ⟨e,(native_other_retained_mem_iff τ k next b c hne p Q X Y e).mp (he.symm ▸ hf),he⟩

 omit [Fintype B] in
 theorem wordCast_forestResidualLength (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l L : B→ℕ} {d m : ℕ} (h : l=L) (X : Word τ k next d m l) (c : B) :
    forestResidualLength τ k next (wordCast τ k next h X).1 (wordCast τ k next h X).2 c=
      forestResidualLength τ k next X.1 X.2 c:=by cases h;rfl

 theorem leadingNumericGraft_other_forestResidualLength (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) {l : B→ℕ} {d m : ℕ} (b c : B) (hne : c≠b) (p : Fin (l b+1))
    (t : ℕ) (C : GramRootedLeadingWord t) (F : LeadingWordLabels d m t C) (X : Word τ k next d m l) :
    forestResidualLength τ k next (leadingNumericGraft τ k l next b p t C F X).1
      (leadingNumericGraft τ k l next b p t C F X).2 c=forestResidualLength τ k next X.1 X.2 c:=by
  cases t with
  | zero=>exact wordCast_forestResidualLength τ k next (growLength_zero l b).symm X c
  | succ t=>
    exact native_other_forestResidualLength τ k next b c hne p
      (gramMinimalConfigurationRaw C.val) X (leadingNumericGraft τ k l next b p (t+1) C F X).2

 theorem leadingNumericGapArrayInsert_other_forestResidualLength (τ : B→ FramedShape)
    (k : B→ Fin 3) (next : B→ B) {d m : ℕ} (b c : B) (hne : c≠b) (r n : ℕ)
    (l : B→ℕ) (hr : r≤ l b+1) (C : IndependentLeadingGapArray r n)
    (F : IndependentLeadingGapLabels d m r n C) (X : Word τ k next d m l) :
    forestResidualLength τ k next (leadingNumericGapArrayInsert τ k next b r n l hr C F X).1
      (leadingNumericGapArrayInsert τ k next b r n l hr C F X).2 c=forestResidualLength τ k next X.1 X.2 c:=by
  induction r generalizing n l with
  | zero=>
    cases n with
    | zero=>exact wordCast_forestResidualLength τ k next (growLength_zero l b).symm X c
    | succ n=>exact Empty.elim C
  | succ r ih=>
    let p : Fin (l b+1):=⟨r,by omega⟩
    let Y:=leadingNumericGraft τ k l next b p C.1.val C.2.1 F.1 X
    have hY:=leadingNumericGraft_other_forestResidualLength τ k next b c hne p C.1.val C.2.1 F.1 X
    let hr' : r≤ growLength l b C.1.val b+1:=by rw [growLength_same];omega
    let Z:=leadingNumericGapArrayInsert τ k next b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 F.2 Y
    have hZ:=ih (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 F.2 Y
    let h:=growLength_comp_of_le l b n C.1.val (by have h:=C.1.isLt;omega)
    exact (wordCast_forestResidualLength τ k next h Z c).trans (hZ.trans hY)

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_residual_length` -/

section

/-! The complete original residual length is recovered from the actual
native output in every copy. Each written copy uses its genuine frontier;
all other copies use the exact inverse interval transport. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar

 theorem leadingNumericGraft_forestResidualLength (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) {l : B→ℕ} {d m : ℕ} (b : B) (p : Fin (l b+1))
    (t : ℕ) (C : GramRootedLeadingWord t) (F : LeadingWordLabels d m t C)
    (X : Word τ k next d m l) (hf : LeadingStartLowerBound τ k next X b (p.val+1)) :
    forestResidualLength τ k next (leadingNumericGraft τ k l next b p t C F X).1
      (leadingNumericGraft τ k l next b p t C F X).2 b=forestResidualLength τ k next X.1 X.2 b:=by
  cases t with
  | zero=>exact wordCast_forestResidualLength τ k next (growLength_zero l b).symm X b
  | succ t=>
    exact native_graft_forestResidualLength τ k next b p (by omega) C X
      (leadingNumericGraft τ k l next b p (t+1) C F X).2 hf

 theorem leadingNumericGapArrayInsert_forestResidualLength (τ : B→ FramedShape)
    (k : B→ Fin 3) (next : B→ B) {d m : ℕ} (b : B) (r n : ℕ)
    (l : B→ℕ) (hr : r≤ l b+1) (C : IndependentLeadingGapArray r n)
    (F : IndependentLeadingGapLabels d m r n C) (X : Word τ k next d m l)
    (hf : LeadingStartLowerBound τ k next X b r) :
    forestResidualLength τ k next (leadingNumericGapArrayInsert τ k next b r n l hr C F X).1
      (leadingNumericGapArrayInsert τ k next b r n l hr C F X).2 b=forestResidualLength τ k next X.1 X.2 b:=by
  induction r generalizing n l with
  | zero=>
    cases n with
    | zero=>exact wordCast_forestResidualLength τ k next (growLength_zero l b).symm X b
    | succ n=>exact Empty.elim C
  | succ r ih=>
    let p : Fin (l b+1):=⟨r,by omega⟩
    let Y:=leadingNumericGraft τ k l next b p C.1.val C.2.1 F.1 X
    have hY:=leadingNumericGraft_forestResidualLength τ k next b p C.1.val C.2.1 F.1 X hf
    have hfY:=leadingNumericGraft_startLowerBound τ k next b p C.1.val C.2.1 F.1 X hf
    let hr' : r≤ growLength l b C.1.val b+1:=by rw [growLength_same];omega
    let Z:=leadingNumericGapArrayInsert τ k next b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 F.2 Y
    have hZ:=ih (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 F.2 Y hfY
    let h:=growLength_comp_of_le l b n C.1.val (by have h:=C.1.isLt;omega)
    exact (wordCast_forestResidualLength τ k next h Z b).trans (hZ.trans hY)

 theorem forestResidualLength_eq_length_of_startLowerBound (τ : B→ FramedShape)
    (k : B→ Fin 3) (next : B→ B) {l : B→ℕ} {d m : ℕ} (X : Word τ k next d m l)
    (c : B) (hf : LeadingStartLowerBound τ k next X c (l c+1)) :
    forestResidualLength τ k next X.1 X.2 c=l c:=by
  have hempty : forestRemovedEdges τ k next X.1 X.2 c=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hRemoved : Removed τ k next X.1 X.2 (literalGramSlot τ k l c e 0):=
      (Finset.mem_filter.mp he).2
    obtain ⟨I,hI,hc,hs,ht⟩:=(removed_literal_iff_leading τ k next X.1 X.2 c e 0).mp hRemoved
    have hh:=hf I hc hI
    have he:=e.isLt
    omega
  simp only [forestResidualLength,forestRetainedEdges,hempty,Finset.sdiff_empty,
    Finset.card_univ,Fintype.card_fin]

end FreeLinearInterval
namespace FreeInterval
open FreeLinearInterval ProtectedFreeEar

 theorem nativeForestNumericAux_forestResidualLength (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) (q n : B→ℕ) (C : NativeForestArrays q n) {d m : ℕ}
    (r : ℕ) (hr : r≤ Fintype.card B) (F : NativeForestLabels q n C d m r hr)
    (X : Word τ k next d m q) (hf : ∀b,LeadingStartLowerBound τ k next X b (q b+1)) (c : B) :
    forestResidualLength τ k next (nativeForestNumericAux τ k next q n C r hr F X).1
      (nativeForestNumericAux τ k next q n C r hr F X).2 c=forestResidualLength τ k next X.1 X.2 c:=by
  induction r generalizing c with
  | zero=>exact wordCast_forestResidualLength τ k next (nativeCopyLength_zero q n).symm X c
  | succ r ih=>
    let h0 : r≤ Fintype.card B:=by omega
    let hb : r< Fintype.card B:=by omega
    let b:=nativeCopy (B:=B) ⟨r,hb⟩
    let Y:=nativeForestNumericAux τ k next q n C r h0 (fun i=>F i.castSucc) X
    let hG : q b+1≤ nativeCopyLength q n r b+1:=by have h:=nativeCopyLength_ge q n r b;omega
    let Z:=leadingNumericGapArrayInsert τ k next b (q b+1) (n b) (nativeCopyLength q n r)
      hG (C b) (F (Fin.last r)) Y
    have hZ : forestResidualLength τ k next Z.1 Z.2 c=forestResidualLength τ k next Y.1 Y.2 c:=by
      by_cases hc : c=b
      · subst c
        have hRank : r≤(nativeCopyRank b).val:=by
          have h:=congrArg Fin.val (nativeCopyRank_copy (B:=B) ⟨r,hb⟩)
          change (nativeCopyRank b).val=r at h
          omega
        have hfY:=nativeForestNumericAux_unwritten_startLowerBound τ k next q n C r h0
          (fun i=>F i.castSucc) X b hRank (hf b)
        exact leadingNumericGapArrayInsert_forestResidualLength τ k next b (q b+1) (n b)
          (nativeCopyLength q n r) hG (C b) (F (Fin.last r)) Y hfY
      · exact leadingNumericGapArrayInsert_other_forestResidualLength τ k next b c hc (q b+1) (n b)
          (nativeCopyLength q n r) hG (C b) (F (Fin.last r)) Y
    exact (wordCast_forestResidualLength τ k next (nativeCopyLength_step q n r hb) Z c).trans
      (hZ.trans (ih h0 (fun i=>F i.castSucc) c))

 theorem nativeForestWord_forestResidualLength (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    (q n : B→ℕ) (C : NativeForestArrays q n) {d m : ℕ}
    (F : NativeForestLabels q n C d m (Fintype.card B) le_rfl) (X : Word τ k next d m q)
    (hf : ∀b,LeadingStartLowerBound τ k next X b (q b+1)) (c : B) :
    forestResidualLength τ k next (nativeForestWord τ k next q n C F X).1
      (nativeForestWord τ k next q n C F X).2 c=forestResidualLength τ k next X.1 X.2 c:=by
  exact (wordCast_forestResidualLength τ k next (nativeCopyLength_full q n)
    (nativeForestNumericAux τ k next q n C (Fintype.card B) le_rfl F X) c).trans
      (nativeForestNumericAux_forestResidualLength τ k next q n C _ le_rfl F X hf c)

 theorem nativeForestWord_recovers_residual_length (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    (q n : B→ℕ) (C : NativeForestArrays q n) {d m : ℕ}
    (F : NativeForestLabels q n C d m (Fintype.card B) le_rfl) (X : Word τ k next d m q)
    (hf : ∀b,LeadingStartLowerBound τ k next X b (q b+1)) (c : B) :
    forestResidualLength τ k next (nativeForestWord τ k next q n C F X).1
      (nativeForestWord τ k next q n C F X).2 c=q c:=
  (nativeForestWord_forestResidualLength τ k next q n C F X hf c).trans
    (forestResidualLength_eq_length_of_startLowerBound τ k next X c (hf c))

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_family_equiv` -/

section

/-! Full actual independent leading-forest equivalence. Residual lengths
are recovered from the genuine maximal forest of the decoded word;
then the fixed-length native inverse recovers every array and numerical
label. No image or decoder hypothesis is imposed on the independent code. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval
open ProtectedFreeEar FreeLinearInterval

 theorem nativeForestFamilyDecode_residual_length (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} (l : B → ℕ) (Z : NativeForestFamily τ k next d m l) (c : B) :
    forestResidualLength τ k next (nativeForestFamilyDecode τ k next l Z).1
      (nativeForestFamilyDecode τ k next l Z).2 c=(Z.1 c).val :=
  (wordCast_forestResidualLength τ k next (nativeForestFamilyLength l Z.1)
    (nativeForestFrontierDecode τ k next (fun b=>(Z.1 b).val) (fun b=>l b-(Z.1 b).val) Z.2) c).trans
      (nativeForestWord_recovers_residual_length τ k next (fun b=>(Z.1 b).val) (fun b=>l b-(Z.1 b).val)
        Z.2.1 Z.2.2.1 Z.2.2.2.val Z.2.2.2.property c)

 theorem nativeForestFamilyDecode_injective (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} (l : B → ℕ) :
    Function.Injective (nativeForestFamilyDecode τ k next (d:=d) (m:=m) l) := by
  rintro ⟨q,Z⟩ ⟨r,U⟩ he
  have hqr : q=r := by
    funext c
    apply Fin.ext
    calc
      (q c).val=forestResidualLength τ k next
          (nativeForestFamilyDecode τ k next l ⟨q,Z⟩).1
          (nativeForestFamilyDecode τ k next l ⟨q,Z⟩).2 c:=
        (nativeForestFamilyDecode_residual_length τ k next l ⟨q,Z⟩ c).symm
      _=forestResidualLength τ k next
          (nativeForestFamilyDecode τ k next l ⟨r,U⟩).1
          (nativeForestFamilyDecode τ k next l ⟨r,U⟩).2 c:=
        congrArg (fun Y : Word τ k next d m l=>forestResidualLength τ k next Y.1 Y.2 c) he
      _=(r c).val:=nativeForestFamilyDecode_residual_length τ k next l ⟨r,U⟩ c
  cases hqr
  have hZU : Z=U := by
    apply nativeForestFrontierDecode_injective τ k next (fun b=>(q b).val) (fun b=>l b-(q b).val)
    exact wordCast_injective τ k next (nativeForestFamilyLength l q) he
  cases hZU
  rfl

noncomputable def nativeForestFamilyEquiv (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) (d m : ℕ) (l : B → ℕ) :
    NativeForestFamily τ k next d m l ≃ Word τ k next d m l :=
  Equiv.ofBijective (nativeForestFamilyDecode τ k next l)
    ⟨nativeForestFamilyDecode_injective τ k next l,nativeForestFamilyDecode_surjective τ k next l⟩

 theorem nativeForestFamilyEquiv_apply (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) (d m : ℕ) (l : B → ℕ) (Z : NativeForestFamily τ k next d m l) :
    nativeForestFamilyEquiv τ k next d m l Z=nativeForestFamilyDecode τ k next l Z := rfl

 theorem nativeForestFamilyEquiv_originalData (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) (d m : ℕ) (l : B → ℕ) (Z : NativeForestFamily τ k next d m l) :
    originalData τ k next (nativeForestFamilyEquiv τ k next d m l Z)=originalData τ k next Z.2.2.2.val :=
  nativeForestFamilyDecode_originalData τ k next l Z

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_signed_sum` -/

section

/-! The whole actual signed sum reindexes by its genuine independent
native forest before any absolute value. The original source/root weight
is unchanged. Every local label sum has its exact all-M moment-series
coefficient with the original Gaussian normalization retained. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval
open FreeLinearInterval ProtectedFreeEar

abbrev NativeResidualWords (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    (d m : ℕ) (q : B→ℕ):=
  {X : Word τ k next d m q //∀b,LeadingStartLowerBound τ k next X b (q b+1)}

noncomputable local instance signedNativeWordFintype (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) (d m : ℕ) (l : B→ℕ) : Fintype (Word τ k next d m l):=Fintype.ofFinite _
noncomputable local instance signedNativeResidualFintype (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) (d m : ℕ) (q : B→ℕ) : Fintype (NativeResidualWords τ k next d m q):=Fintype.ofFinite _
noncomputable local instance signedNativeLabelsFintype (q n : B→ℕ) (C : NativeForestArrays q n) (d m : ℕ) :
    Fintype (NativeForestLabels q n C d m (Fintype.card B) le_rfl):=by
  unfold NativeForestLabels
  infer_instance
noncomputable local instance signedNativeFrontierFintype (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) (d m : ℕ) (q n : B→ℕ) : Fintype (NativeForestFrontierInput τ k next d m q n):=by
  change Fintype (ΣC : NativeForestArrays q n,NativeForestLabels q n C d m (Fintype.card B) le_rfl ×
    NativeResidualWords τ k next d m q)
  infer_instance
noncomputable local instance signedNativeFamilyFintype (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) (d m : ℕ) (l : B→ℕ) : Fintype (NativeForestFamily τ k next d m l):=by
  change Fintype (Σq : (b : B)→ Fin (l b+1),NativeForestFrontierInput τ k next d m
    (fun b=>(q b).val) (fun b=>l b-(q b).val))
  infer_instance

 theorem nativeForestFamily_signed_sum (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    (d m : ℕ) (l : B→ℕ) (w : OriginalData τ d m→ℝ) :
    (∑X : Word τ k next d m l,w (originalData τ k next X))=
      ∑q : (b : B)→ Fin (l b+1),
        (∑C : NativeForestArrays (fun b=>(q b).val) (fun b=>l b-(q b).val),
          (Nat.card (NativeForestLabels (fun b=>(q b).val) (fun b=>l b-(q b).val) C d m
            (Fintype.card B) le_rfl) : ℝ))*
        (∑X : NativeResidualWords τ k next d m (fun b=>(q b).val),w (originalData τ k next X.val)):=by
  calc
    _=∑Z : NativeForestFamily τ k next d m l,
        w (originalData τ k next (nativeForestFamilyEquiv τ k next d m l Z)):=
      ((nativeForestFamilyEquiv τ k next d m l).sum_comp (fun X=>w (originalData τ k next X))).symm
    _=∑Z : NativeForestFamily τ k next d m l,w (originalData τ k next Z.2.2.2.val):=by
      apply Finset.sum_congr rfl
      intro Z _
      exact congrArg w (nativeForestFamilyEquiv_originalData τ k next d m l Z)
    _=_:=by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro q _
      rw [Fintype.sum_sigma]
      change (∑C : NativeForestArrays (fun b=>(q b).val) (fun b=>l b-(q b).val),
        ∑D : NativeForestLabels (fun b=>(q b).val) (fun b=>l b-(q b).val) C d m (Fintype.card B) le_rfl ×
          NativeResidualWords τ k next d m (fun b=>(q b).val),w (originalData τ k next D.2.val))=_
      simp_rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
      rw [←Finset.sum_mul]

 theorem nativeForestFamily_edge_count_split (τ : B→ FramedShape) (l : B→ℕ)
    (q : (b : B)→ Fin (l b+1)) :
    generatedClassEdgeCount τ l=generatedClassEdgeCount τ (fun b=>(q b).val)+
      (∑ b : B, (l b - (q b).val)) := by
  unfold generatedClassEdgeCount
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  have h:=(q b).isLt
  dsimp only
  omega

 theorem nativeForestFamily_signed_normalized_sum (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    (d m : ℕ) (l : B→ℕ) (w : OriginalData τ d m→ℝ) :
    (∑X : Word τ k next d m l,w (originalData τ k next X))*(d : ℝ)⁻¹^(2*generatedClassEdgeCount τ l)=
      ∑q : (b : B)→ Fin (l b+1),
        ((∑X : NativeResidualWords τ k next d m (fun b=>(q b).val),w (originalData τ k next X.val))*
          (d : ℝ)⁻¹^(2*generatedClassEdgeCount τ (fun b=>(q b).val)))*
        ∏b : B,PowerSeries.coeff (l b-(q b).val) ((gramLocalTreeWeightSeries d m)^((q b).val+1)):=by
  rw [nativeForestFamily_signed_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  let Q : B→ℕ:=fun b=>(q b).val
  let n : B→ℕ:=fun b=>l b-(q b).val
  have hmass : (∑C : NativeForestArrays Q n,
      (Nat.card (NativeForestLabels Q n C d m (Fintype.card B) le_rfl) : ℝ))*
      (d : ℝ)⁻¹^(2*∑b : B,n b)=
      ∏b : B,PowerSeries.coeff (n b) ((gramLocalTreeWeightSeries d m)^(Q b+1)):=by
    rw [Finset.sum_mul]
    exact nativeForestLabels_normalized_sum Q n d m
  rw [nativeForestFamily_edge_count_split τ l q,Nat.mul_add,pow_add]
  calc
    _=((∑X : NativeResidualWords τ k next d m Q,w (originalData τ k next X.val))*
        (d : ℝ)⁻¹^(2*generatedClassEdgeCount τ Q))*
      ((∑C : NativeForestArrays Q n,
        (Nat.card (NativeForestLabels Q n C d m (Fintype.card B) le_rfl) : ℝ))*
        (d : ℝ)⁻¹^(2*∑b : B,n b)):=by ring
    _=_:=congrArg (fun a : ℝ=>
      ((∑X : NativeResidualWords τ k next d m Q,w (originalData τ k next X.val))*
        (d : ℝ)⁻¹^(2*generatedClassEdgeCount τ Q))*a) hmass

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_polynomial_sum` -/

section

/-! Exact bounded polynomial response of the full native forest family.
All length coefficients are kept signed. The independent gap sums factor
only after the whole original word sum has been reindexed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval
open FreeLinearInterval ProtectedFreeEar

noncomputable local instance polynomialNativeWordFintype (τ : B → FramedShape)
    (k : B → Fin 3) (next : B → B) (d m : ℕ) (l : B → ℕ) :
    Fintype (Word τ k next d m l):=Fintype.ofFinite _
noncomputable local instance polynomialNativeResidualFintype (τ : B → FramedShape)
    (k : B → Fin 3) (next : B → B) (d m : ℕ) (q : B → ℕ) :
    Fintype (NativeResidualWords τ k next d m q):=Fintype.ofFinite _

noncomputable def nativeWordSignedMass (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) (d m : ℕ) (l : B → ℕ) (w : OriginalData τ d m → ℝ) : ℝ:=
  (∑ X : Word τ k next d m l,w (originalData τ k next X))*
    (d : ℝ)⁻¹^(2*generatedClassEdgeCount τ l)
noncomputable def nativeResidualSignedMass (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) (d m : ℕ) (q : B → ℕ) (w : OriginalData τ d m → ℝ) : ℝ:=
  (∑ X : NativeResidualWords τ k next d m q,w (originalData τ k next X.val))*
    (d : ℝ)⁻¹^(2*generatedClassEdgeCount τ q)

noncomputable def nativeForestCoefficient (T : PowerSeries ℝ) (D q : ℕ) (c : ℕ → ℝ) : ℝ:=
  ∑ n : Fin (D-q+1),c (q+n.val)*PowerSeries.coeff n.val (T^(q+1))

 theorem nativeWordSignedMass_eq_residual_sum (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) (d m : ℕ) (l : B → ℕ) (w : OriginalData τ d m → ℝ) :
    nativeWordSignedMass τ k next d m l w=
      ∑ q : (b : B) → Fin (l b+1),
        nativeResidualSignedMass τ k next d m (fun b => (q b).val) w*
          ∏ b : B,PowerSeries.coeff (l b-(q b).val)
            ((gramLocalTreeWeightSeries d m)^((q b).val+1)):=
  nativeForestFamily_signed_normalized_sum τ k next d m l w

 theorem nativeForest_signed_coefficient_sum (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) (d m : ℕ) (D : B → ℕ) (c : B → ℕ → ℝ)
    (w : OriginalData τ d m → ℝ) :
    (∑ l : (b : B) → Fin (D b+1),(∏ b : B,c b (l b).val)*
      nativeWordSignedMass τ k next d m (fun b => (l b).val) w)=
      ∑ q : (b : B) → Fin (D b+1),
        nativeResidualSignedMass τ k next d m (fun b => (q b).val) w*
          ∏ b : B,nativeForestCoefficient (gramLocalTreeWeightSeries d m) (D b) (q b).val (c b):=by
  simp_rw [nativeWordSignedMass_eq_residual_sum,Finset.mul_sum]
  have hr:=FiniteBoundedGap.sum_bounded_retained_lengths D
    (fun l q => (∏ b : B,c b (l b))*
      (nativeResidualSignedMass τ k next d m q w*
        ∏ b : B,PowerSeries.coeff (l b-q b) ((gramLocalTreeWeightSeries d m)^(q b+1))))
  rw [hr]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Nat.add_sub_cancel_left]
  calc
    _=nativeResidualSignedMass τ k next d m (fun b => (q b).val) w*
        ∑ n : (b : B) → Fin (D b-(q b).val+1),
          ∏ b : B,c b ((q b).val+(n b).val)*
            PowerSeries.coeff (n b).val ((gramLocalTreeWeightSeries d m)^((q b).val+1)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.prod_mul_distrib]
      ring
    _=_:=by
      congr 1
      unfold nativeForestCoefficient
      exact (Fintype.prod_sum (fun b (n : Fin (D b-(q b).val+1)) =>
        c b ((q b).val+n.val)*
          PowerSeries.coeff n.val ((gramLocalTreeWeightSeries d m)^((q b).val+1)))).symm

 theorem nativeForest_signed_polynomial_sum (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) (d m : ℕ) (p : B → Polynomial ℝ) (w : OriginalData τ d m → ℝ) :
    (∑ l : (b : B) → Fin ((p b).natDegree+1),(∏ b : B,(p b).coeff (l b).val)*
      nativeWordSignedMass τ k next d m (fun b => (l b).val) w)=
      ∑ q : (b : B) → Fin ((p b).natDegree+1),
        nativeResidualSignedMass τ k next d m (fun b => (q b).val) w*
          ∏ b : B,nativeForestCoefficient (gramLocalTreeWeightSeries d m)
            (p b).natDegree (q b).val (p b).coeff:=
  nativeForest_signed_coefficient_sum τ k next d m (fun b => (p b).natDegree)
    (fun b => (p b).coeff) w

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_trace_reduction` -/

section

/-! The actual original mixed-source polynomial trace moment is reduced
by its complete native forest. The whole signed response coefficients,
all three source sectors and Gaussian normalization remain exact. The
remaining words have no leading intervals; dirty singleton strips have
not been discarded. -/
open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite OriginalEstimatesProof
namespace FreeInterval
open FreeLinearInterval ProtectedFreeEar
variable {B : Type*} [Fintype B]

noncomputable local instance traceNativeWordFintype (τ : B → FramedShape)
    (k : B → Fin 3) (next : B → B) (d m : ℕ) (l : B → ℕ) :
    Fintype (Word τ k next d m l):=Fintype.ofFinite _

 theorem nativeWordSignedMass_one_eq_generated_classes (τ : B → FramedShape)
    (k : B → Fin 3) (next : B → B) (d m : ℕ) (l : B → ℕ) :
    nativeWordSignedMass τ k next d m l (fun _ => 1)=
      (∑ P : RawPairing τ k l,(Nat.card (GeneratedClassLabels τ k l next P d m) : ℝ))*
        (d : ℝ)⁻¹^(2*generatedClassEdgeCount τ l):=by
  unfold nativeWordSignedMass
  congr 1
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,←Nat.card_eq_fintype_card]
  change (Nat.card (Σ P : RawPairing τ k l,SameRawNumericLabels τ k l next P d m) : ℝ)=_
  rw [Nat.card_sigma,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro P _
  exact congrArg (fun n : ℕ => (n : ℝ)) sameRawGeneratedLabels_card

 theorem integral_rootPair_polynomial_responses_trace_eq_native_words {K d m : ℕ}
    (τ : Fin K → FramedShape) (p : Fin K → ℝ[X]) (hK : 0< K)
    (hrows : ∀ b (a : Fin (τ b).squares),∑ c : Fin ((τ b).interior+2),(τ b).edge a c=4) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => aeval (WrapTelescope.offdiagLiftConstraint v) (p b)
        (VerticalRepeatedRowSplit.rootPairRemainder (τ b) v))).prod.trace ∂gaussianSample d m)=
      ∑ k : Fin K → Fin 3,
        ∑ l : (b : Fin K) → Fin ((p b).natDegree+1),
          (∏ b : Fin K,(p b).coeff (l b).val)*
            nativeWordSignedMass τ k nextIndex d m (fun b => (l b).val) (fun _ => 1):=by
  rw [integral_rootPair_polynomial_responses_trace_eq_generated_classes τ p hK hrows]
  simp_rw [nativeWordSignedMass_one_eq_generated_classes]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp only [generatedClassEdgeCount,Finset.sum_mul,Finset.mul_sum]

 theorem integral_rootPair_polynomial_responses_trace_eq_native_residuals {K d m : ℕ}
    (τ : Fin K → FramedShape) (p : Fin K → ℝ[X]) (hK : 0< K)
    (hrows : ∀ b (a : Fin (τ b).squares),∑ c : Fin ((τ b).interior+2),(τ b).edge a c=4) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => aeval (WrapTelescope.offdiagLiftConstraint v) (p b)
        (VerticalRepeatedRowSplit.rootPairRemainder (τ b) v))).prod.trace ∂gaussianSample d m)=
      ∑ k : Fin K → Fin 3,
        ∑ q : (b : Fin K) → Fin ((p b).natDegree+1),
          nativeResidualSignedMass τ k nextIndex d m (fun b => (q b).val) (fun _ => 1)*
            ∏ b : Fin K,nativeForestCoefficient (CompressedLiftGram.gramLocalTreeWeightSeries d m)
              (p b).natDegree (q b).val (p b).coeff:=by
  rw [integral_rootPair_polynomial_responses_trace_eq_native_words τ p hK hrows]
  apply Finset.sum_congr rfl
  intro k _
  convert nativeForest_signed_polynomial_sum τ k nextIndex d m p (fun _ => 1) using 1
  all_goals
    apply Finset.sum_congr
    · ext Z; simp
    · intro Z _; rfl

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `reduced_resources` -/

section

/-! The actual native residual domain itself supplies the no-leading
and one-edge-loop exclusions used by the continuation estimate.
Singleton physical rows still require the genuine strip extraction. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
namespace FreeInterval
open FreeLinearInterval ProtectedFreeEar
variable {B : Type*} [Fintype B]

 omit [Fintype B] in
 theorem nativeResidualWords_noLeading (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) {d m : ℕ} {l : B→ℕ} (X : NativeResidualWords τ k next d m l) :
    NoLeadingWord τ k next X.val:=by
  intro I hI
  have h:=X.property I.1 I rfl hI
  have hs:=I.2.val.1.isLt
  change I.start< l I.1+1 at hs
  omega

 omit [Fintype B] in
 theorem nativeResidualWords_noLoop (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) {d m : ℕ} {l : B→ℕ} (X : NativeResidualWords τ k next d m l)
    (b : B) (e : Fin (l b)) : ¬loopAt τ k next X.val b e:=
  NoLeadingWord.no_loopAt τ k next X.val (nativeResidualWords_noLeading τ k next X) b e

 theorem nativeResidualWords_joint_continuation_charge {q d m : ℕ}
    (τ : Fin (2*q)→ FramedShape) (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (hbal : ∀b,(τ b).Balanced)
    (X : NativeResidualWords τ k OriginalEstimatesProof.nextIndex d m l) (hq : 0< q)
    (hrows : ∀a : PhysicalRow τ l,∃b : PhysicalRow τ l,b≠a ∧
      (generatedRowSetoid τ k l X.val.1).r b a) :
    2*(generatedRowContinuationCost τ k l X.val.1 : ℤ)+
      (generatedCircleContinuationCost τ k l OriginalEstimatesProof.nextIndex X.val.1 : ℤ)+
        10*((RootPairTrace.actualRoot8Copies k).card : ℤ)+
          40*RootPairTrace.angularJoinSlack τ k l G X.val.1≤
      22*(generatedClassDeficit τ k l OriginalEstimatesProof.nextIndex X.val.1-(q : ℤ))+2*(q : ℤ)-2:=
  RootPairTrace.reduced_joint_continuation_root_join_charge τ k l G hbal X.val hq hrows
    (nativeResidualWords_noLoop τ k OriginalEstimatesProof.nextIndex X)

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
