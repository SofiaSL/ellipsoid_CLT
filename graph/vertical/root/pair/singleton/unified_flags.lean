import graph.vertical.root.pair.native.reduced_resources
import graph.offdiag.gram.pattern_eq_segment_metadata
import graph.vertical.root.pair.free.squeeze
import graph.finite.uniform_coordinate_restriction
import graph.vertical.root.pair.free.boundary_label_coordinates
import graph.vertical.root.pair.free.squeeze_deficit
import graph.vertical.root.pair.free.boundary_primitive_mass
import graph.vertical.root.pair.free.squeeze_primitive_mass

/-!
# Unified flags

This module collects the following parts, each in its own section:

- `interval_transport`: Original-slot transport used by actual three-sector singleton surgery. Only a literal interval slot chart and actual mate conjugacy are used. The comparison is between generated interval minima of the
- `retained_intervals`: Literal retained interval charts for the actual Fin3 interior squeeze. Intervals before or after the split retain their original local matching; all other copies retain their own literal intervals. No
- `row_reflection`: Every old physical singleton flag is exactly preserved by both actual root-pair singleton primitives. The proof uses the original mate-generated row label and its literal disjoint fresh summand.
- `unified_primitive`: A genuine singleton primitive at every chronological free position. Position zero is the actual boundary primitive; a positive position p uses the actual squeeze of edge p-1. The shorter length may be
- `unified_flags`: Exact old free-row flags of the actual unified singleton writer. The retained free-index embedding is p.succAbove in the selected copy and the literal old ordinal in every other copy. No source, termi
-/

/-! ## `interval_transport` -/

section

/-! Original-slot transport used by actual three-sector singleton surgery.
Only a literal interval slot chart and actual mate conjugacy are used.
The comparison is between generated interval minima of the real words;
outer trace joins and original numerical labels are left intact. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval

section Transport
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l L : B→ℕ)
  (I : LinearSite l) (J : LinearSite L) (P : RawPairing τ k l) (Q : RawPairing τ k L)
  (H : GlobalSlots (productDegree τ k l)↪GlobalSlots (productDegree τ k L))

omit [Fintype B] in
theorem embedded_closed_iff (E : GramWickSlot J.length≃GramWickSlot I.length)
    (hslot : ∀z,slot τ k J z=H (slot τ k I (E z)))
    (hm : ∀z,Q.val (H z)=H (P.val z)) :
    Closed τ k J Q↔Closed τ k I P := by
  constructor
  · intro h z
    obtain ⟨w,hw⟩:=h (E.symm z)
    refine ⟨E w,?_⟩
    rw [hslot,hslot,hm] at hw
    have hh:=H.injective hw
    simpa only [E.apply_symm_apply] using hh
  · intro h z
    obtain ⟨w,hw⟩:=h (E z)
    refine ⟨E.symm w,?_⟩
    rw [hslot,hslot,hm,E.apply_symm_apply]
    exact congrArg H hw

omit [Fintype B] in
theorem embedded_raw (hL : J.length=I.length)
    (hslot : ∀z,slot τ k J z=H (slot τ k I (gramWickSlotLengthCast hL z)))
    (hm : ∀z,Q.val (H z)=H (P.val z)) (hc : Closed τ k I P) (hc' : Closed τ k J Q) :
    gramRawLengthCast hL (raw τ k J Q hc')=raw τ k I P hc := by
  let E:=gramWickSlotLengthCast hL
  apply Wick.Pairing.ext
  intro z
  obtain ⟨w,rfl⟩:=E.surjective z
  have hh:=raw_original τ k J Q hc' w
  rw [hslot,hslot,hm] at hh
  have he:=H.injective hh
  rw [gramRawLengthCast_mate]
  exact slot_injective τ k I (he.trans (raw_original τ k I P hc (E w)).symm)

omit [Fintype B] in
theorem embedded_leading_iff (next : B→ B) {d m d' m' : ℕ}
    (X : SameRawNumericLabels τ k l next P d m)
    (Y : SameRawNumericLabels τ k L next Q d' m') (hL : J.length=I.length)
    (hslot : ∀z,slot τ k J z=H (slot τ k I (gramWickSlotLengthCast hL z)))
    (hm : ∀z,Q.val (H z)=H (P.val z)) :
    LeadingAt τ k next Q Y J↔LeadingAt τ k next P X I := by
  have hc:=embedded_closed_iff τ k l L I J P Q H (gramWickSlotLengthCast hL) hslot hm
  have hd (h : Closed τ k I P) (h' : Closed τ k J Q) :
      gramDimensionDeficit (pattern τ k next J Q Y h')=
        gramDimensionDeficit (pattern τ k next I P X h) := by
    have hr : HEq (raw τ k J Q h') (raw τ k I P h):=
      (gramRawLengthCast_heq hL _).trans
        (heq_of_eq (embedded_raw τ k l L I J P Q H hL hslot hm h h'))
    exact gramDimensionDeficit_eq_of_minimal_raw_heq
      (pattern τ k next J Q Y h') (pattern τ k next I P X h)
      (pairing τ k next J Q Y h') (pairing τ k next I P X h)
      (minimal τ k next J Q Y h') (minimal τ k next I P X h) hL hr
  constructor
  · rintro ⟨h',hδ⟩
    exact ⟨hc.mp h',(hd (hc.mp h') h').symm.trans hδ⟩
  · rintro ⟨h,hδ⟩
    exact ⟨hc.mpr h,(hd h (hc.mpr h)).trans hδ⟩
end Transport

omit [Fintype B] in
theorem noLeadingWord_iff_startLowerBound (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) {d m : ℕ} {l : B→ℕ} (X : ProtectedFreeEar.Word τ k next d m l) :
    NoLeadingWord τ k next X↔∀b,LeadingStartLowerBound τ k next X b (l b+1) := by
  constructor
  · intro h b
    exact NoLeadingWord.startLowerBound τ k next X h b (l b+1)
  · intro h I hI
    have hh:=h I.1 I rfl hI
    have hs:=I.2.val.1.isLt
    change I.start< l I.1+1 at hs
    omega

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `retained_intervals` -/

section

/-! Literal retained interval charts for the actual Fin3 interior squeeze.
Intervals before or after the split retain their original local matching;
all other copies retain their own literal intervals. No source/trace
kernel replacement or normality premise enters these comparisons. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeSqueeze
open FreeInterval FreeLinearInterval

noncomputable def singletonOldSlots (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) :
    GlobalSlots (productDegree τ k l)↪GlobalSlots (productDegree τ k (growLength l b)) :=
  Function.Embedding.inl.trans (slotEquiv τ k l b i π).toEmbedding

omit [Fintype B] in
@[simp] theorem singletonOldSlots_apply (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (z : GlobalSlots (productDegree τ k l)) :
    singletonOldSlots τ k l b i π z=slotEquiv τ k l b i π (.inl z) := rfl

omit [Fintype B] in
theorem singletonOldSlots_mate (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (z : GlobalSlots (productDegree τ k l)) :
    (rawInsert τ k l b i π P).val (singletonOldSlots τ k l b i π z)=
      singletonOldSlots τ k l b i π (P.val z) := by
  rw [singletonOldSlots_apply,singletonOldSlots_apply]
  exact rawInsert_old τ k l b i π P z

def singletonGramSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (c : B) (e : Fin (l c)) (u : Fin 4) : GlobalSlots (productDegree τ k l) :=
  ⟨⟨c,.inr (e,u)⟩,⟨0,by change 0<1;omega⟩⟩

omit [Fintype B] in
private theorem singletonSlot_ext {τ : B→ FramedShape} {k : B→ Fin 3} {l : B→ℕ}
    (z w : GlobalSlots (productDegree τ k l)) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  change f=g at hf
  subst g
  have he : u=v:=Fin.ext hv
  subst v
  rfl

omit [Fintype B] in
theorem singletonOldSlots_selected_gram_of_ne (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (e : Fin (l b)) (he : e ≠ i) (u : Fin 4) :
    singletonOldSlots τ k l b i π (singletonGramSlot τ k l b e u)=
      singletonGramSlot τ k (growLength l b) b (retainedEdge l b i b e) u := by
  apply singletonSlot_ext
  · change factorEquiv τ l b i π (.inl ⟨b,.inr (e,u)⟩)=_
    fin_cases u
    · exact factorEquiv_outgoing τ l b i π e 0
    · exact factorEquiv_outgoing τ l b i π e 1
    · exact factorEquiv_incoming_other τ l b i π e he 0
    · exact factorEquiv_incoming_other τ l b i π e he 1
  · rfl

omit [Fintype B] in
theorem singletonOldSlots_other_gram (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (c : B) (hc : c ≠ b)
    (e : Fin (l c)) (u : Fin 4) :
    singletonOldSlots τ k l b i π (singletonGramSlot τ k l c e u)=
      singletonGramSlot τ k (growLength l b) c (retainedEdge l b i c e) u := by
  apply singletonSlot_ext
  · exact factorEquiv_other τ l b i π c hc e u
  · rfl

omit [Fintype B] in
theorem beforeSqueezeSite_slot (τ : B→ FramedShape) (k : B→ Fin 3) {l : B→ℕ}
    (I : LinearSite l) (i : Fin (l I.1)) (hb : I.stop ≤ i.val) (π : Equiv.Perm (Fin 2))
    (z : GramWickSlot (beforeGraftSite (t:=1) I i.succ (by change I.stop ≤ i.val+1;omega)).length) :
    slot τ k (beforeGraftSite (t:=1) I i.succ (by change I.stop ≤ i.val+1;omega)) z=
      singletonOldSlots τ k l I.1 i π (slot τ k I
        (gramWickSlotLengthCast (beforeGraftSite_length (t:=1) I i.succ (by change I.stop ≤ i.val+1;omega)) z)) := by
  let hL:=beforeGraftSite_length (t:=1) I i.succ (by change I.stop ≤ i.val+1;omega)
  let w:=gramWickSlotLengthCast hL z
  have he : edge I w.1.1 ≠ i := by
    intro h
    have hv:=congrArg Fin.val h
    have hw:=w.1.1.isLt
    have hl:=start_add_length I
    change I.start+w.1.1.val=i.val at hv
    omega
  change singletonGramSlot τ k (growLength l I.1) I.1
      (edge (beforeGraftSite (t:=1) I i.succ (by change I.stop ≤ i.val+1;omega)) z.1.1) z.1.2=
    singletonOldSlots τ k l I.1 i π (singletonGramSlot τ k l I.1 (edge I w.1.1) w.1.2)
  rw [singletonOldSlots_selected_gram_of_ne τ k l I.1 i π _ he]
  have heq : edge (beforeGraftSite (t:=1) I i.succ (by change I.stop ≤ i.val+1;omega)) z.1.1=
      retainedEdge l I.1 i I.1 (edge I w.1.1) := by
    apply Fin.ext
    have hw:=w.1.1.isLt
    have hl:=start_add_length I
    have hc:=gramWickSlotLengthCast_edge_val hL z
    change I.start+z.1.1.val=if I.1=I.1 ∧ i.val+1 ≤ I.start+w.1.1.val
      then I.start+w.1.1.val+1 else I.start+w.1.1.val
    rw [ite_eq_right (by omega)]
    exact congrArg (I.start+·) hc.symm
  exact congrArg₂ (singletonGramSlot τ k (growLength l I.1) I.1) heq
    (gramWickSlotLengthCast_port hL z).symm

omit [Fintype B] in
theorem afterSqueezeSite_slot (τ : B→ FramedShape) (k : B→ Fin 3) {l : B→ℕ}
    (I : LinearSite l) (i : Fin (l I.1)) (ha : i.val< I.start) (π : Equiv.Perm (Fin 2))
    (z : GramWickSlot (afterGraftSite (t:=1) I i.succ (by change i.val+1 ≤ I.start;omega)).length) :
    slot τ k (afterGraftSite (t:=1) I i.succ (by change i.val+1 ≤ I.start;omega)) z=
      singletonOldSlots τ k l I.1 i π (slot τ k I
        (gramWickSlotLengthCast (afterGraftSite_length (t:=1) I i.succ (by change i.val+1 ≤ I.start;omega)) z)) := by
  let hL:=afterGraftSite_length (t:=1) I i.succ (by change i.val+1 ≤ I.start;omega)
  let w:=gramWickSlotLengthCast hL z
  have he : edge I w.1.1 ≠ i := by
    intro h
    have hv:=congrArg Fin.val h
    change I.start+w.1.1.val=i.val at hv
    omega
  change singletonGramSlot τ k (growLength l I.1) I.1
      (edge (afterGraftSite (t:=1) I i.succ (by change i.val+1 ≤ I.start;omega)) z.1.1) z.1.2=
    singletonOldSlots τ k l I.1 i π (singletonGramSlot τ k l I.1 (edge I w.1.1) w.1.2)
  rw [singletonOldSlots_selected_gram_of_ne τ k l I.1 i π _ he]
  have heq : edge (afterGraftSite (t:=1) I i.succ (by change i.val+1 ≤ I.start;omega)) z.1.1=
      retainedEdge l I.1 i I.1 (edge I w.1.1) := by
    apply Fin.ext
    have hc:=gramWickSlotLengthCast_edge_val hL z
    change I.start+1+z.1.1.val=if I.1=I.1 ∧ i.val+1 ≤ I.start+w.1.1.val
      then I.start+w.1.1.val+1 else I.start+w.1.1.val
    rw [ite_eq_left ⟨rfl,by omega⟩]
    change w.1.1.val=z.1.1.val at hc
    omega
  exact congrArg₂ (singletonGramSlot τ k (growLength l I.1) I.1) heq
    (gramWickSlotLengthCast_port hL z).symm

omit [Fintype B] in
theorem beforeSqueezeSite_leading_iff (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l : B→ℕ} (I : LinearSite l) (i : Fin (l I.1)) (hb : I.stop ≤ i.val)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) {d m d' m' : ℕ}
    (X : SameRawNumericLabels τ k l next P d m)
    (Y : SameRawNumericLabels τ k (growLength l I.1) next (rawInsert τ k l I.1 i π P) d' m') :
    LeadingAt τ k next (rawInsert τ k l I.1 i π P) Y
      (beforeGraftSite (t:=1) I i.succ (by change I.stop ≤ i.val+1;omega)) ↔ LeadingAt τ k next P X I :=
  embedded_leading_iff τ k l _ I _ P _ (singletonOldSlots τ k l I.1 i π) next X Y
    (beforeGraftSite_length (t:=1) I i.succ (by change I.stop ≤ i.val+1;omega))
    (beforeSqueezeSite_slot τ k I i hb π) (singletonOldSlots_mate τ k l I.1 i π P)

omit [Fintype B] in
theorem afterSqueezeSite_leading_iff (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l : B→ℕ} (I : LinearSite l) (i : Fin (l I.1)) (ha : i.val< I.start)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) {d m d' m' : ℕ}
    (X : SameRawNumericLabels τ k l next P d m)
    (Y : SameRawNumericLabels τ k (growLength l I.1) next (rawInsert τ k l I.1 i π P) d' m') :
    LeadingAt τ k next (rawInsert τ k l I.1 i π P) Y
      (afterGraftSite (t:=1) I i.succ (by change i.val+1 ≤ I.start;omega)) ↔ LeadingAt τ k next P X I :=
  embedded_leading_iff τ k l _ I _ P _ (singletonOldSlots τ k l I.1 i π) next X Y
    (afterGraftSite_length (t:=1) I i.succ (by change i.val+1 ≤ I.start;omega))
    (afterSqueezeSite_slot τ k I i ha π) (singletonOldSlots_mate τ k l I.1 i π P)

end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `row_reflection` -/

section

/-! Every old physical singleton flag is exactly preserved by both
actual root-pair singleton primitives. The proof uses the original
mate-generated row label and its literal disjoint fresh summand. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type} [Fintype B]
namespace FreeBoundary

theorem oldPhysicalRow_singleton_iff (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) (a : PhysicalRow τ l) :
    (∀x,(generatedRowSetoid τ k (FreeLoop.growLength l b) (rawInsert τ k l b π P)).r
      x (rowEquiv τ l b (.inl a))→ x=rowEquiv τ l b (.inl a))↔
      (∀x,(generatedRowSetoid τ k l P).r x a→ x=a) :=by
  exact SingletonExtension.old_singleton_iff (generatedRowSetoid τ k l P)
    (generatedRowSetoid τ k (FreeLoop.growLength l b) (rawInsert τ k l b π P))
    (rowEquiv τ l b) (rowLabel τ k l b P) id
    (rowLabel_old τ k l b P) (rowLabel_new τ k l b P)
    (rowSetoid_le_label τ k l b π P)
    (fun x y h=>rowSetoid_old_lift τ k l b π P h) a
end FreeBoundary
namespace FreeSqueeze

omit [Fintype B] in
theorem oldPhysicalRow_singleton_iff (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) (a : PhysicalRow τ l) :
    (∀x,(generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b i π P)).r
      x (rowEquiv τ l b i (.inl a))→ x=rowEquiv τ l b i (.inl a))↔
      (∀x,(generatedRowSetoid τ k l P).r x a→ x=a) :=by
  exact SingletonExtension.old_singleton_iff (generatedRowSetoid τ k l P)
    (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b i π P))
    (rowEquiv τ l b i) (rowLabel τ k l b i P) id
    (rowLabel_old τ k l b i P) (fun j=>by cases j;exact rowLabel_fresh τ k l b i P)
    (rowSetoid_le_label τ k l b i π P)
    (fun x y h=>rowSetoid_old_lift τ k l b i π P h) a
end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `unified_primitive` -/

section

/-! A genuine singleton primitive at every chronological free position.
Position zero is the actual boundary primitive; a positive position p
uses the actual squeeze of edge p-1. The shorter length may be zero.
All finite orientations, sample labels and original proper words occur. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram ProtectedFreeEar
variable {B : Type} [Fintype B] {d m : ℕ}
namespace SingletonStrip

abbrev Input (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B) :=
  FreeBoundary.PrimitiveInput τ k l next (d:=d) (m:=m)

def freePosition (l : B→ℕ) (b : B) (p : Fin (l b+1)) : Fin (FreeLoop.growLength l b b):=
  ⟨p.val,by simpa only [FreeLoop.growLength_same] using p.isLt⟩

def interiorIndex (l : B→ℕ) (b : B) (p : Fin (l b+1)) (hp : p.val≠0) : Fin (l b):=
  ⟨p.val-1,by have hh:=p.isLt;omega⟩

omit [Fintype B] in
theorem freePosition_boundary (l : B→ℕ) (b : B) (p : Fin (l b+1)) (hp : p.val=0) :
    freePosition l b p=FreeBoundary.firstEdge l b :=Fin.ext hp

omit [Fintype B] in
theorem freePosition_interior (l : B→ℕ) (b : B) (p : Fin (l b+1)) (hp : p.val≠0) :
    freePosition l b p=FreeSqueeze.newSplitEdge l b (interiorIndex l b p hp) :=by
  apply Fin.ext
  rw [FreeSqueeze.newSplitEdge_val]
  change p.val=p.val-1+1
  omega

abbrev Output (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (b : B) (p : Fin (l b+1)) :=
  {X : Word τ k next d m (FreeLoop.growLength l b) //
    GeneratedFreeSingleton τ k (FreeLoop.growLength l b) X.1 b (freePosition l b p)}

noncomputable def unifiedEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (b : B) (p : Fin (l b+1)) : Input τ k l next (d:=d) (m:=m)≃Output τ k l next b p (d:=d) (m:=m) :=by
  by_cases hp:p.val=0
  · exact (FreeBoundary.primitiveEquiv τ k l next b).trans
      (Equiv.subtypeEquivRight (fun X=>by rw [freePosition_boundary l b p hp]))
  · exact (FreeSqueeze.primitiveEquiv τ k l next b (interiorIndex l b p hp)).trans
      (Equiv.subtypeEquivRight (fun X=>by rw [freePosition_interior l b p hp]))

noncomputable def unifiedWord (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (b : B) (p : Fin (l b+1)) (x : Input τ k l next (d:=d) (m:=m)) :
    Word τ k next d m (FreeLoop.growLength l b):=(unifiedEquiv τ k l next b p x).val

theorem unifiedWord_boundary (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (b : B) (p : Fin (l b+1)) (hp : p.val=0) (x : Input τ k l next (d:=d) (m:=m)) :
    unifiedWord τ k l next b p x=FreeBoundary.primitiveWord τ k l next b x :=by
  unfold unifiedWord unifiedEquiv
  simp only [dite_eq_left hp,Equiv.trans_apply]
  rfl

theorem unifiedWord_interior (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (b : B) (p : Fin (l b+1)) (hp : p.val≠0) (x : Input τ k l next (d:=d) (m:=m)) :
    unifiedWord τ k l next b p x=FreeSqueeze.primitiveWord τ k l next b (interiorIndex l b p hp) x :=by
  unfold unifiedWord unifiedEquiv
  simp only [dite_eq_right hp,Equiv.trans_apply]
  rfl

theorem unifiedWord_originalData (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (b : B) (p : Fin (l b+1)) (x : Input τ k l next (d:=d) (m:=m)) :
    originalData τ k next (unifiedWord τ k l next b p x)=originalData τ k next x.2.1 :=by
  by_cases hp:p.val=0
  · rw [unifiedWord_boundary τ k l next b p hp x]
    exact FreeBoundary.primitiveWord_originalData τ k l next b x
  · rw [unifiedWord_interior τ k l next b p hp x]
    exact FreeSqueeze.primitiveWord_originalData τ k l next b (interiorIndex l b p hp) x

theorem unifiedWord_deficit (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (b : B) (p : Fin (l b+1)) (x : Input τ k l next (d:=d) (m:=m)) :
    generatedClassDeficit τ k (FreeLoop.growLength l b) next (unifiedWord τ k l next b p x).1=
      generatedClassDeficit τ k l next x.2.1.1 :=by
  by_cases hp:p.val=0
  · rw [unifiedWord_boundary τ k l next b p hp x]
    exact FreeBoundary.primitiveWord_deficit τ k l next b x
  · rw [unifiedWord_interior τ k l next b p hp x]
    exact FreeSqueeze.primitiveWord_deficit τ k l next b (interiorIndex l b p hp) x
end SingletonStrip
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `unified_flags` -/

section

/-! Exact old free-row flags of the actual unified singleton writer.
The retained free-index embedding is p.succAbove in the selected copy
and the literal old ordinal in every other copy. No source, terminal or
numerical coincidence is added to the free-row domain. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram ProtectedFreeEar
variable {B : Type} [Fintype B] {d m : ℕ}
namespace SingletonStrip

noncomputable def oldRowMap (τ : B→ FramedShape) (l : B→ℕ) (b : B) (p : Fin (l b+1)) :
    PhysicalRow τ l→ PhysicalRow τ (FreeLoop.growLength l b):=
  if hp:p.val=0 then fun v=>FreeBoundary.rowEquiv τ l b (.inl v)
  else fun v=>FreeSqueeze.rowEquiv τ l b (interiorIndex l b p hp) (.inl v)

noncomputable def retainedFreeIndex (l : B→ℕ) (b : B) (p : Fin (l b+1)) (c : B) (q : Fin (l c)) :
    Fin (FreeLoop.growLength l b c):=
  ⟨if c=b ∧ p.val≤ q.val then q.val+1 else q.val,by
    have hq:=q.isLt
    by_cases hc:c=b
    · subst c
      rw [FreeLoop.growLength_same]
      split_ifs <;> omega
    · simp only [hc,false_and,ite_false,FreeLoop.growLength_other l b c hc]
      exact hq⟩

omit [Fintype B] in
theorem retainedFreeIndex_selected (l : B→ℕ) (b : B) (p : Fin (l b+1)) (q : Fin (l b)) :
    (retainedFreeIndex l b p b q).val=(p.succAbove q).val :=by
  simp only [retainedFreeIndex,true_and,Fin.val_mk,Fin.succAbove]
  split_ifs <;> simp_all only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] <;> omega

omit [Fintype B] in
theorem retainedFreeIndex_other (l : B→ℕ) (b : B) (p : Fin (l b+1))
    (c : B) (hc : c≠b) (q : Fin (l c)) : (retainedFreeIndex l b p c q).val=q.val :=by
  simp [retainedFreeIndex,hc]

theorem oldRowMap_free (τ : B→ FramedShape) (l : B→ℕ) (b : B) (p : Fin (l b+1))
    (c : B) (q : Fin (l c)) :
    oldRowMap τ l b p (.inr ⟨c,q.castSucc⟩)=
      .inr ⟨c,(retainedFreeIndex l b p c q).castSucc⟩ :=by
  by_cases hp:p.val=0
  · rw [oldRowMap,dite_eq_left hp,FreeBoundary.rowEquiv_walk]
    apply congrArg (fun u : Fin (FreeLoop.growLength l b c+1)=>
      (Sum.inr (⟨c,u⟩ : WalkRows (FreeLoop.growLength l b)) : PhysicalRow τ (FreeLoop.growLength l b)))
    apply Fin.ext
    simp [FreeBoundary.retainedPosition,retainedFreeIndex,hp]
  · rw [oldRowMap,dite_eq_right hp,FreeSqueeze.rowEquiv_walk]
    apply congrArg (fun u : Fin (FreeLoop.growLength l b c+1)=>
      (Sum.inr (⟨c,u⟩ : WalkRows (FreeLoop.growLength l b)) : PhysicalRow τ (FreeLoop.growLength l b)))
    apply Fin.ext
    change (if c=b ∧ (interiorIndex l b p hp).val< q.val then q.val+1 else q.val)=
      (if c=b ∧ p.val≤ q.val then q.val+1 else q.val)
    have he : (interiorIndex l b p hp).val< q.val ↔p.val≤ q.val:=by
      change p.val-1< q.val↔p.val≤ q.val
      omega
    simp only [he]

theorem unifiedWord_oldPhysical_singleton_iff (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (next : B→ B) (b : B) (p : Fin (l b+1))
    (x : Input τ k l next (d:=d) (m:=m)) (v : PhysicalRow τ l) :
    (∀y,(generatedRowSetoid τ k (FreeLoop.growLength l b) (unifiedWord τ k l next b p x).1).r
      y (oldRowMap τ l b p v)→ y=oldRowMap τ l b p v)↔
      (∀y,(generatedRowSetoid τ k l x.2.1.1).r y v→ y=v) :=by
  by_cases hp:p.val=0
  · rw [unifiedWord_boundary τ k l next b p hp x,oldRowMap,dite_eq_left hp]
    exact FreeBoundary.oldPhysicalRow_singleton_iff τ k l b x.1 x.2.1.1 v
  · rw [unifiedWord_interior τ k l next b p hp x,oldRowMap,dite_eq_right hp]
    exact FreeSqueeze.oldPhysicalRow_singleton_iff τ k l b (interiorIndex l b p hp) x.1 x.2.1.1 v

theorem unifiedWord_old_singleton_iff (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (next : B→ B) (b : B) (p : Fin (l b+1))
    (x : Input τ k l next (d:=d) (m:=m)) (c : B) (q : Fin (l c)) :
    GeneratedFreeSingleton τ k (FreeLoop.growLength l b) (unifiedWord τ k l next b p x).1
      c (retainedFreeIndex l b p c q)↔GeneratedFreeSingleton τ k l x.2.1.1 c q :=by
  have hh:=unifiedWord_oldPhysical_singleton_iff τ k l next b p x (.inr ⟨c,q.castSucc⟩)
  rw [oldRowMap_free] at hh
  exact hh
end SingletonStrip
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
