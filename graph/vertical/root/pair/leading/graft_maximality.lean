import graph.vertical.root.pair.independent.gap_builder
import graph.vertical.root.pair.linear.interval
import graph.offdiag.gram.linear_leading

/-!
# Graft maximality

This module collects the following parts, each in its own section:

- `graft_parser`: The inserted independent leading raw word is an actual positive leading interval in the decoded mixed word. Its literal local restriction is the original supplied raw word. Canonical maximal ownership
- `interval_after_graft`: A retained original leading interval after the insertion position keeps its exact original local matching. This supplies the literal component transport for descending independent gap-array insertion;
- `interval_around_graft`: The actual original slots of an interval containing a newly inserted leading word split into its retained lower interval and that new word. In particular, mate closure of the containing interval impli
- `interval_before_graft`: A retained original leading interval before the insertion position keeps its exact original local matching. This supplies the literal component transport for descending independent gap-array insertion
- `interval_graft_compression`: Compressing an actual leading graft inside a larger literal interval preserves the deficit of its retained lower interval. The proof compares every original mate with the genuine pure leading insertio
- `graft_maximality`: An inserted leading component is its true maximal component whenever the lower word has no leading interval meeting that literal gap. This condition is checked on the actual lower raw word, including 
-/

/-! ## `graft_parser` -/

section

/-! The inserted independent leading raw word is an actual positive leading
interval in the decoded mixed word. Its literal local restriction is the
original supplied raw word. Canonical maximal ownership is derived, not
provided as a decoder or interval-classification assumption.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval
section Restriction
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
  (p : Fin (l b+1)) {t : ℕ} (Q : GramRawPairing t) (P : RawPairing τ k l)

 omit [Fintype B] in
 theorem rawInsert_interval_closed : IntervalMateClosed τ k l b p (rawInsert τ k l b p Q P) := by
  intro z
  exact ⟨Q.val z,(rawInsert_new τ k l b p Q P z).symm⟩

 omit [Fintype B] in
 theorem rawInsert_interval_restrictions
    (h : IntervalMateClosed τ k l b p (rawInsert τ k l b p Q P)) :
    intervalLocalRaw τ k l b p (rawInsert τ k l b p Q P) h=Q ∧
      intervalRetainedRaw τ k l b p (rawInsert τ k l b p Q P) h=P := by
  have hh :
      (intervalLocalRaw τ k l b p (rawInsert τ k l b p Q P) h,
        intervalRetainedRaw τ k l b p (rawInsert τ k l b p Q P) h)=(Q,P) :=
    rawInsert_joint_injective τ k l b p
      (intervalRaw_rebuild τ k l b p (rawInsert τ k l b p Q P) h)
  exact ⟨congrArg (fun z : GramRawPairing t × RawPairing τ k l => z.1) hh,
    congrArg (fun z : GramRawPairing t × RawPairing τ k l => z.2) hh⟩
end Restriction
end FreeInterval

namespace FreeLinearInterval
open FreeInterval
section Leading
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) {t d m : ℕ} (ht : 0 < t) (C : GramZeroDefectSlice t)
  (P : RawPairing τ k l)
  (Y : SameRawNumericLabels τ k (growLength l b t) next
    (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P) d m)

 omit [Fintype B] in
 theorem rawInsert_graftSite_leading : LeadingAt τ k next
    (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P) Y (graftSite l b p ht) := by
  let Q:=gramMinimalConfigurationRaw C.val
  have hc : Closed τ k (graftSite l b p ht) (rawInsert τ k l b p Q P) :=
    (graftSite_closed_iff τ k l b p ht _).mpr (rawInsert_interval_closed τ k l b p Q P)
  refine ⟨hc,?_⟩
  have hloc:= (rawInsert_interval_restrictions τ k l b p Q P
    ((graftSite_closed_iff τ k l b p ht _).mp hc)).1
  have hr : HEq (raw τ k (graftSite l b p ht) (rawInsert τ k l b p Q P) hc) Q :=
    (gramRawLengthCast_heq (graftSite_length l b p ht) _).trans
      (heq_of_eq ((graftSite_raw τ k l b p ht _ hc).trans hloc))
  have hd:=gramDimensionDeficit_eq_of_minimal_raw_heq
    (pattern τ k next (graftSite l b p ht) _ Y hc) C.val.1
    (pairing τ k next (graftSite l b p ht) _ Y hc) C.val.2.val
    (minimal τ k next (graftSite l b p ht) _ Y hc) C.val.2.property
    (graftSite_length l b p ht) hr
  exact hd.trans C.property

 theorem rawInsert_graftSite_unique_maximal_owner :
    ∃! I : LinearSite (growLength l b t),
      MaximalLeading τ k next (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P) Y I ∧
        Inside (graftSite l b p ht) I :=
  exists_unique_maximal_owner τ k next _ Y (graftSite l b p ht)
    (rawInsert_graftSite_leading τ k l next b p ht C P Y)
end Leading
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_after_graft` -/

section

/-! A retained original leading interval after the insertion position keeps
its exact original local matching. This supplies the literal component
transport for descending independent gap-array insertion; no sample or
coordinate-kernel agreement is provided as a premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
variable {l : B → ℕ} {t : ℕ}

omit [Fintype B] in
noncomputable def afterGraftSite (I : LinearSite l) (p : Fin (l I.1+1))
    (_hp : p.val ≤ I.start) : LinearSite (growLength l I.1 t) :=
  ⟨I.1,⟨(⟨I.start+t,by rw [growLength_same];have h:=I.2.val.1.isLt;change I.start < l I.1+1 at h;omega⟩,
    ⟨I.stop+t,by rw [growLength_same];have h:=I.2.val.2.isLt;change I.stop < l I.1+1 at h;omega⟩),by
      have h:=I.2.property;change I.start < I.stop at h;dsimp;omega⟩⟩

 omit [Fintype B] in
 theorem afterGraftSite_length (I : LinearSite l) (p : Fin (l I.1+1)) (hp : p.val ≤ I.start) :
    (afterGraftSite (t:=t) I p hp).length=I.length := by
  change (I.stop+t)-(I.start+t)=I.stop-I.start
  omega

omit [Fintype B] in
private theorem slot_ext {τ : B → FramedShape} {k : B → Fin 3} {L : B → ℕ}
    (x y : GlobalSlots (productDegree τ k L)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  change x=y at hf
  subst y
  have he : r=s := Fin.ext hv
  subst s
  rfl

 omit [Fintype B] in
 theorem afterGraftSite_slot (τ : B → FramedShape) (k : B → Fin 3) (I : LinearSite l)
    (p : Fin (l I.1+1)) (hp : p.val ≤ I.start)
    (w : GramWickSlot (afterGraftSite (t:=t) I p hp).length) :
    slot τ k (afterGraftSite (t:=t) I p hp) w=
      slotEquiv (t:=t) τ k l I.1 p (Sum.inl
        (slot τ k I (gramWickSlotLengthCast (afterGraftSite_length (t:=t) I p hp) w))) := by
  apply slot_ext
  · rw [slotEquiv_old_factor]
    change (⟨I.1,Sum.inr (edge (afterGraftSite (t:=t) I p hp) w.1.1,w.1.2)⟩ :
        ProductFactor τ (growLength l I.1 t))=
      factorEquiv (t:=t) τ l I.1 p (Sum.inl ⟨I.1,Sum.inr
        (edge I (gramWickSlotLengthCast (afterGraftSite_length (t:=t) I p hp) w).1.1,
          (gramWickSlotLengthCast (afterGraftSite_length (t:=t) I p hp) w).1.2)⟩)
    rw [factorEquiv_old_literal]
    apply congrArg (fun f : Factor (τ I.1) (growLength l I.1 t I.1) =>
      (⟨I.1,f⟩ : ProductFactor τ (growLength l I.1 t)))
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      have hw:=(gramWickSlotLengthCast (afterGraftSite_length (t:=t) I p hp) w).1.1.isLt
      have he:=gramWickSlotLengthCast_edge_val (afterGraftSite_length (t:=t) I p hp) w
      change I.start+t+w.1.1.val=
        if I.1=I.1 ∧ p.val ≤ I.start+(gramWickSlotLengthCast (afterGraftSite_length (t:=t) I p hp) w).1.1.val
        then I.start+(gramWickSlotLengthCast (afterGraftSite_length (t:=t) I p hp) w).1.1.val+t
        else I.start+(gramWickSlotLengthCast (afterGraftSite_length (t:=t) I p hp) w).1.1.val
      rw [ite_eq_left ⟨rfl,by omega⟩,he]
      omega
    · exact (gramWickSlotLengthCast_port (afterGraftSite_length (t:=t) I p hp) w).symm
  · rfl

section Raw
variable (τ : B → FramedShape) (k : B → Fin 3) (I : LinearSite l)
  (p : Fin (l I.1+1)) (hp : p.val ≤ I.start) (Q : GramRawPairing t) (P : RawPairing τ k l)

 omit [Fintype B] in
 theorem afterGraftSite_closed (h : Closed τ k I P) :
    Closed τ k (afterGraftSite (t:=t) I p hp) (rawInsert τ k l I.1 p Q P) := by
  let E:=gramWickSlotLengthCast (afterGraftSite_length (t:=t) I p hp)
  intro w
  obtain ⟨v,hv⟩ := h (E w)
  refine ⟨E.symm v,?_⟩
  calc
    slot τ k (afterGraftSite (t:=t) I p hp) (E.symm v)=
        slotEquiv (t:=t) τ k l I.1 p (Sum.inl (slot τ k I v)) := by
      have he:=afterGraftSite_slot τ k I p hp (E.symm v)
      change _=slotEquiv (t:=t) τ k l I.1 p (Sum.inl (slot τ k I (E (E.symm v)))) at he
      rw [E.apply_symm_apply] at he
      exact he
    _=slotEquiv (t:=t) τ k l I.1 p (Sum.inl (P.val (slot τ k I (E w)))) := congrArg (fun u => slotEquiv (t:=t) τ k l I.1 p (Sum.inl u)) hv
    _=(rawInsert τ k l I.1 p Q P).val
        (slotEquiv (t:=t) τ k l I.1 p (Sum.inl (slot τ k I (E w)))) :=
      (rawInsert_old τ k l I.1 p Q P (slot τ k I (E w))).symm
    _=(rawInsert τ k l I.1 p Q P).val (slot τ k (afterGraftSite (t:=t) I p hp) w) :=
      congrArg (rawInsert τ k l I.1 p Q P).val (afterGraftSite_slot τ k I p hp w).symm

 omit [Fintype B] in
 theorem afterGraftSite_raw (h : Closed τ k I P)
    (h' : Closed τ k (afterGraftSite (t:=t) I p hp) (rawInsert τ k l I.1 p Q P)) :
    gramRawLengthCast (afterGraftSite_length (t:=t) I p hp)
      (raw τ k (afterGraftSite (t:=t) I p hp) (rawInsert τ k l I.1 p Q P) h')=raw τ k I P h := by
  let E:=gramWickSlotLengthCast (afterGraftSite_length (t:=t) I p hp)
  have hinj : Function.Injective (fun v : GramWickSlot I.length =>
      slotEquiv (t:=t) τ k l I.1 p (Sum.inl (slot τ k I v))) := by
    intro a b hab
    exact slot_injective τ k I (Sum.inl.inj ((slotEquiv (t:=t) τ k l I.1 p).injective hab))
  apply Wick.Pairing.ext
  intro z
  obtain ⟨w,rfl⟩ := E.surjective z
  apply hinj
  rw [gramRawLengthCast_mate]
  calc
    slotEquiv (t:=t) τ k l I.1 p (Sum.inl (slot τ k I (E
      ((raw τ k (afterGraftSite (t:=t) I p hp) (rawInsert τ k l I.1 p Q P) h').val w))))=
        slot τ k (afterGraftSite (t:=t) I p hp)
          ((raw τ k (afterGraftSite (t:=t) I p hp) (rawInsert τ k l I.1 p Q P) h').val w) :=
      (afterGraftSite_slot τ k I p hp _).symm
    _=(rawInsert τ k l I.1 p Q P).val (slot τ k (afterGraftSite (t:=t) I p hp) w) :=
      raw_original τ k _ _ h' w
    _=(rawInsert τ k l I.1 p Q P).val (slotEquiv (t:=t) τ k l I.1 p (Sum.inl (slot τ k I (E w)))) :=
      congrArg _ (afterGraftSite_slot τ k I p hp w)
    _=slotEquiv (t:=t) τ k l I.1 p (Sum.inl (P.val (slot τ k I (E w)))) :=
      rawInsert_old τ k l I.1 p Q P _
    _=slotEquiv (t:=t) τ k l I.1 p (Sum.inl (slot τ k I ((raw τ k I P h).val (E w)))) :=
      congrArg (fun u => slotEquiv (t:=t) τ k l I.1 p (Sum.inl u))
        (raw_original τ k I P h (E w)).symm

end Raw

 omit [Fintype B] in
 theorem afterGraftSite_leading (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    (I : LinearSite l) (p : Fin (l I.1+1)) (hp : p.val ≤ I.start)
    (Q : GramRawPairing t) (P : RawPairing τ k l) {d m d' m' : ℕ}
    (X : SameRawNumericLabels τ k l next P d m)
    (Y : SameRawNumericLabels τ k (growLength l I.1 t) next (rawInsert τ k l I.1 p Q P) d' m')
    (hI : LeadingAt τ k next P X I) :
    LeadingAt τ k next (rawInsert τ k l I.1 p Q P) Y (afterGraftSite (t:=t) I p hp) := by
  obtain ⟨h,hδ⟩ := hI
  let h':=afterGraftSite_closed τ k I p hp Q P h
  refine ⟨h',?_⟩
  have hr : HEq (raw τ k (afterGraftSite (t:=t) I p hp) (rawInsert τ k l I.1 p Q P) h')
      (raw τ k I P h) :=
    (gramRawLengthCast_heq (afterGraftSite_length (t:=t) I p hp) _).trans
      (heq_of_eq (afterGraftSite_raw τ k I p hp Q P h h'))
  have hd:=gramDimensionDeficit_eq_of_minimal_raw_heq
    (pattern τ k next (afterGraftSite (t:=t) I p hp) _ Y h') (pattern τ k next I P X h)
    (pairing τ k next (afterGraftSite (t:=t) I p hp) _ Y h') (pairing τ k next I P X h)
    (minimal τ k next (afterGraftSite (t:=t) I p hp) _ Y h') (minimal τ k next I P X h)
    (afterGraftSite_length (t:=t) I p hp) hr
  exact hd.trans hδ

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_around_graft` -/

section

/-! The actual original slots of an interval containing a newly inserted
leading word split into its retained lower interval and that new word.
In particular, mate closure of the containing interval implies genuine
mate closure of the compressed lower interval. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
variable {l : B → ℕ} {t : ℕ}

omit [Fintype B] in
noncomputable def aroundGraftSite (I : LinearSite l) : LinearSite (growLength l I.1 t) :=
  ⟨I.1,⟨(⟨I.start,by rw [growLength_same];have h:=I.2.val.1.isLt;change I.start < l I.1+1 at h;omega⟩,
    ⟨I.stop+t,by rw [growLength_same];have h:=I.2.val.2.isLt;change I.stop < l I.1+1 at h;omega⟩),by
      have h:=I.2.property;change I.start < I.stop at h;dsimp;omega⟩⟩

 omit [Fintype B] in
 theorem aroundGraftSite_length (I : LinearSite l) :
    (aroundGraftSite (t:=t) I).length=I.length+t := by
  have h:=I.2.property
  change I.start < I.stop at h
  change (I.stop+t)-I.start=(I.stop-I.start)+t
  omega

 def aroundGraftGap (I : LinearSite l) (p : Fin (l I.1+1))
    (hl : I.start ≤ p.val) (hr : p.val ≤ I.stop) : Fin (I.length+1) :=
  ⟨p.val-I.start,by have h:=start_add_length I;omega⟩

noncomputable def aroundGraftSlotEquiv (I : LinearSite l) (p : Fin (l I.1+1))
    (hl : I.start ≤ p.val) (hr : p.val ≤ I.stop) :
    GramWickSlot I.length ⊕ GramWickSlot t ≃ GramWickSlot (aroundGraftSite (t:=t) I).length :=
  (gramLinearLeadingSlotEquiv (t:=t) (aroundGraftGap I p hl hr)).trans
    (gramWickSlotLengthCast (aroundGraftSite_length (t:=t) I).symm)

omit [Fintype B] in
private theorem slot_ext_interval_around_graft {τ : B → FramedShape} {k : B → Fin 3} {L : B → ℕ}
    (x y : GlobalSlots (productDegree τ k L)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  change x=y at hf
  subst y
  have he : r=s := Fin.ext hv
  subst s
  rfl

 omit [Fintype B] in
 theorem aroundGraftSite_slot_old (τ : B → FramedShape) (k : B → Fin 3) (I : LinearSite l)
    (p : Fin (l I.1+1)) (hl : I.start ≤ p.val) (hr : p.val ≤ I.stop)
    (w : GramWickSlot I.length) :
    slot τ k (aroundGraftSite (t:=t) I) (aroundGraftSlotEquiv I p hl hr (Sum.inl w))=
      slotEquiv (t:=t) τ k l I.1 p (Sum.inl (slot τ k I w)) := by
  apply slot_ext_interval_around_graft
  · rw [slotEquiv_old_factor]
    change (⟨I.1,Sum.inr (edge (aroundGraftSite (t:=t) I)
      (aroundGraftSlotEquiv I p hl hr (Sum.inl w)).1.1,
        (aroundGraftSlotEquiv I p hl hr (Sum.inl w)).1.2)⟩ : ProductFactor τ (growLength l I.1 t))=
      factorEquiv (t:=t) τ l I.1 p (Sum.inl ⟨I.1,Sum.inr (edge I w.1.1,w.1.2)⟩)
    rw [factorEquiv_old_literal]
    apply congrArg (fun f : Factor (τ I.1) (growLength l I.1 t I.1) =>
      (⟨I.1,f⟩ : ProductFactor τ (growLength l I.1 t)))
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      change I.start+(gramWickSlotLengthCast (aroundGraftSite_length (t:=t) I).symm
        (gramLinearLeadingSlotEquiv (t:=t) (aroundGraftGap I p hl hr) (Sum.inl w))).1.1.val=
          if I.1=I.1 ∧ p.val ≤ I.start+w.1.1.val then I.start+w.1.1.val+t else I.start+w.1.1.val
      rw [gramWickSlotLengthCast_edge_val]
      change I.start+(if w.1.1.val < p.val-I.start then w.1.1.val else w.1.1.val+t)=_
      simp only [true_and]
      split_ifs <;> omega
    · change (gramWickSlotLengthCast (aroundGraftSite_length (t:=t) I).symm
        (gramLinearLeadingSlotEquiv (t:=t) (aroundGraftGap I p hl hr) (Sum.inl w))).1.2=w.1.2
      rw [gramWickSlotLengthCast_port]
      rfl
  · rfl

 omit [Fintype B] in
 theorem aroundGraftSite_slot_new (τ : B → FramedShape) (k : B → Fin 3) (I : LinearSite l)
    (p : Fin (l I.1+1)) (hl : I.start ≤ p.val) (hr : p.val ≤ I.stop)
    (w : GramWickSlot t) :
    slot τ k (aroundGraftSite (t:=t) I) (aroundGraftSlotEquiv I p hl hr (Sum.inr w))=
      slotEquiv (t:=t) τ k l I.1 p (Sum.inr w) := by
  apply slot_ext_interval_around_graft
  · rw [slotEquiv_new_factor,factorEquiv_new_literal]
    change (⟨I.1,Sum.inr (edge (aroundGraftSite (t:=t) I)
      (aroundGraftSlotEquiv I p hl hr (Sum.inr w)).1.1,
        (aroundGraftSlotEquiv I p hl hr (Sum.inr w)).1.2)⟩ : ProductFactor τ (growLength l I.1 t))=_
    apply congrArg (fun f : Factor (τ I.1) (growLength l I.1 t I.1) =>
      (⟨I.1,f⟩ : ProductFactor τ (growLength l I.1 t)))
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      change I.start+(gramWickSlotLengthCast (aroundGraftSite_length (t:=t) I).symm
        (gramLinearLeadingSlotEquiv (t:=t) (aroundGraftGap I p hl hr) (Sum.inr w))).1.1.val=p.val+w.1.1.val
      rw [gramWickSlotLengthCast_edge_val]
      change I.start+(p.val-I.start+w.1.1.val)=p.val+w.1.1.val
      omega
    · change (gramWickSlotLengthCast (aroundGraftSite_length (t:=t) I).symm
        (gramLinearLeadingSlotEquiv (t:=t) (aroundGraftGap I p hl hr) (Sum.inr w))).1.2=w.1.2
      rw [gramWickSlotLengthCast_port]
      rfl
  · rw [slotEquiv_new_ordinal]
    change 0=w.2.val
    have hw:=w.2.isLt
    change w.2.val < 1 at hw
    omega

 omit [Fintype B] in
 theorem aroundGraftSite_closed_iff (τ : B → FramedShape) (k : B → Fin 3) (I : LinearSite l)
    (p : Fin (l I.1+1)) (hl : I.start ≤ p.val) (hr : p.val ≤ I.stop)
    (Q : GramRawPairing t) (P : RawPairing τ k l) :
    Closed τ k (aroundGraftSite (t:=t) I) (rawInsert τ k l I.1 p Q P) ↔ Closed τ k I P := by
  let E:=aroundGraftSlotEquiv (t:=t) I p hl hr
  let G:=slotEquiv (t:=t) τ k l I.1 p
  constructor
  · intro hc w
    obtain ⟨v,hv⟩ := hc (E (Sum.inl w))
    obtain ⟨v,rfl⟩ := E.surjective v
    rw [aroundGraftSite_slot_old,rawInsert_old] at hv
    cases v with
    | inl v =>
      rw [aroundGraftSite_slot_old] at hv
      exact ⟨v,Sum.inl.inj (G.injective hv)⟩
    | inr v =>
      rw [aroundGraftSite_slot_new] at hv
      have hh:=G.injective hv
      cases hh
  · intro hc w
    obtain ⟨w,rfl⟩ := E.surjective w
    cases w with
    | inl w =>
      obtain ⟨v,hv⟩ := hc w
      refine ⟨E (Sum.inl v),?_⟩
      calc
        slot τ k (aroundGraftSite (t:=t) I) (E (Sum.inl v))=
            G (Sum.inl (slot τ k I v)) := aroundGraftSite_slot_old τ k I p hl hr v
        _=G (Sum.inl (P.val (slot τ k I w))) := congrArg (fun z => G (Sum.inl z)) hv
        _=(rawInsert τ k l I.1 p Q P).val (G (Sum.inl (slot τ k I w))) :=
          (rawInsert_old τ k l I.1 p Q P _).symm
        _=(rawInsert τ k l I.1 p Q P).val
            (slot τ k (aroundGraftSite (t:=t) I) (E (Sum.inl w))) :=
          congrArg (rawInsert τ k l I.1 p Q P).val (aroundGraftSite_slot_old τ k I p hl hr w).symm
    | inr w =>
      refine ⟨E (Sum.inr (Q.val w)),?_⟩
      calc
        slot τ k (aroundGraftSite (t:=t) I) (E (Sum.inr (Q.val w)))=
            G (Sum.inr (Q.val w)) := aroundGraftSite_slot_new τ k I p hl hr _
        _=(rawInsert τ k l I.1 p Q P).val (G (Sum.inr w)) :=
          (rawInsert_new τ k l I.1 p Q P w).symm
        _=(rawInsert τ k l I.1 p Q P).val
            (slot τ k (aroundGraftSite (t:=t) I) (E (Sum.inr w))) :=
          congrArg (rawInsert τ k l I.1 p Q P).val (aroundGraftSite_slot_new τ k I p hl hr w).symm

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_before_graft` -/

section

/-! A retained original leading interval before the insertion position keeps
its exact original local matching. This supplies the literal component
transport for descending independent gap-array insertion; no sample or
coordinate-kernel agreement is provided as a premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
variable {l : B → ℕ} {t : ℕ}

omit [Fintype B] in
noncomputable def beforeGraftSite (I : LinearSite l) (p : Fin (l I.1+1))
    (_hp : I.stop ≤ p.val) : LinearSite (growLength l I.1 t) :=
  ⟨I.1,⟨(⟨I.start,by rw [growLength_same];have h:=I.2.val.1.isLt;change I.start < l I.1+1 at h;omega⟩,
    ⟨I.stop,by rw [growLength_same];have h:=I.2.val.2.isLt;change I.stop < l I.1+1 at h;omega⟩),I.2.property⟩⟩

 omit [Fintype B] in
 theorem beforeGraftSite_length (I : LinearSite l) (p : Fin (l I.1+1)) (hp : I.stop ≤ p.val) :
    (beforeGraftSite (t:=t) I p hp).length=I.length := rfl

omit [Fintype B] in
private theorem slot_ext_interval_before_graft {τ : B → FramedShape} {k : B → Fin 3} {L : B → ℕ}
    (x y : GlobalSlots (productDegree τ k L)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  change x=y at hf
  subst y
  have he : r=s := Fin.ext hv
  subst s
  rfl

 omit [Fintype B] in
 theorem beforeGraftSite_slot (τ : B → FramedShape) (k : B → Fin 3) (I : LinearSite l)
    (p : Fin (l I.1+1)) (hp : I.stop ≤ p.val)
    (w : GramWickSlot (beforeGraftSite (t:=t) I p hp).length) :
    slot τ k (beforeGraftSite (t:=t) I p hp) w=
      slotEquiv (t:=t) τ k l I.1 p (Sum.inl
        (slot τ k I (gramWickSlotLengthCast (beforeGraftSite_length (t:=t) I p hp) w))) := by
  apply slot_ext_interval_before_graft
  · rw [slotEquiv_old_factor]
    change (⟨I.1,Sum.inr (edge (beforeGraftSite (t:=t) I p hp) w.1.1,w.1.2)⟩ :
        ProductFactor τ (growLength l I.1 t))=
      factorEquiv (t:=t) τ l I.1 p (Sum.inl ⟨I.1,Sum.inr
        (edge I (gramWickSlotLengthCast (beforeGraftSite_length (t:=t) I p hp) w).1.1,
          (gramWickSlotLengthCast (beforeGraftSite_length (t:=t) I p hp) w).1.2)⟩)
    rw [factorEquiv_old_literal]
    apply congrArg (fun f : Factor (τ I.1) (growLength l I.1 t I.1) =>
      (⟨I.1,f⟩ : ProductFactor τ (growLength l I.1 t)))
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      have hw:=(gramWickSlotLengthCast (beforeGraftSite_length (t:=t) I p hp) w).1.1.isLt
      have he:=gramWickSlotLengthCast_edge_val (beforeGraftSite_length (t:=t) I p hp) w
      change I.start+w.1.1.val=
        if I.1=I.1 ∧ p.val ≤ I.start+(gramWickSlotLengthCast (beforeGraftSite_length (t:=t) I p hp) w).1.1.val
        then I.start+(gramWickSlotLengthCast (beforeGraftSite_length (t:=t) I p hp) w).1.1.val+t
        else I.start+(gramWickSlotLengthCast (beforeGraftSite_length (t:=t) I p hp) w).1.1.val
      have hlen:=start_add_length I
      rw [ite_eq_right (by intro h;omega),he]
    · exact (gramWickSlotLengthCast_port (beforeGraftSite_length (t:=t) I p hp) w).symm
  · rfl

section Raw
variable (τ : B → FramedShape) (k : B → Fin 3) (I : LinearSite l)
  (p : Fin (l I.1+1)) (hp : I.stop ≤ p.val) (Q : GramRawPairing t) (P : RawPairing τ k l)

 omit [Fintype B] in
 theorem beforeGraftSite_closed (h : Closed τ k I P) :
    Closed τ k (beforeGraftSite (t:=t) I p hp) (rawInsert τ k l I.1 p Q P) := by
  let E:=gramWickSlotLengthCast (beforeGraftSite_length (t:=t) I p hp)
  intro w
  obtain ⟨v,hv⟩ := h (E w)
  refine ⟨E.symm v,?_⟩
  calc
    slot τ k (beforeGraftSite (t:=t) I p hp) (E.symm v)=
        slotEquiv (t:=t) τ k l I.1 p (Sum.inl (slot τ k I v)) := by
      have he:=beforeGraftSite_slot τ k I p hp (E.symm v)
      change _=slotEquiv (t:=t) τ k l I.1 p (Sum.inl (slot τ k I (E (E.symm v)))) at he
      rw [E.apply_symm_apply] at he
      exact he
    _=slotEquiv (t:=t) τ k l I.1 p (Sum.inl (P.val (slot τ k I (E w)))) := congrArg (fun u => slotEquiv (t:=t) τ k l I.1 p (Sum.inl u)) hv
    _=(rawInsert τ k l I.1 p Q P).val
        (slotEquiv (t:=t) τ k l I.1 p (Sum.inl (slot τ k I (E w)))) :=
      (rawInsert_old τ k l I.1 p Q P (slot τ k I (E w))).symm
    _=(rawInsert τ k l I.1 p Q P).val (slot τ k (beforeGraftSite (t:=t) I p hp) w) :=
      congrArg (rawInsert τ k l I.1 p Q P).val (beforeGraftSite_slot τ k I p hp w).symm

 omit [Fintype B] in
 theorem beforeGraftSite_raw (h : Closed τ k I P)
    (h' : Closed τ k (beforeGraftSite (t:=t) I p hp) (rawInsert τ k l I.1 p Q P)) :
    gramRawLengthCast (beforeGraftSite_length (t:=t) I p hp)
      (raw τ k (beforeGraftSite (t:=t) I p hp) (rawInsert τ k l I.1 p Q P) h')=raw τ k I P h := by
  let E:=gramWickSlotLengthCast (beforeGraftSite_length (t:=t) I p hp)
  have hinj : Function.Injective (fun v : GramWickSlot I.length =>
      slotEquiv (t:=t) τ k l I.1 p (Sum.inl (slot τ k I v))) := by
    intro a b hab
    exact slot_injective τ k I (Sum.inl.inj ((slotEquiv (t:=t) τ k l I.1 p).injective hab))
  apply Wick.Pairing.ext
  intro z
  obtain ⟨w,rfl⟩ := E.surjective z
  apply hinj
  rw [gramRawLengthCast_mate]
  calc
    slotEquiv (t:=t) τ k l I.1 p (Sum.inl (slot τ k I (E
      ((raw τ k (beforeGraftSite (t:=t) I p hp) (rawInsert τ k l I.1 p Q P) h').val w))))=
        slot τ k (beforeGraftSite (t:=t) I p hp)
          ((raw τ k (beforeGraftSite (t:=t) I p hp) (rawInsert τ k l I.1 p Q P) h').val w) :=
      (beforeGraftSite_slot τ k I p hp _).symm
    _=(rawInsert τ k l I.1 p Q P).val (slot τ k (beforeGraftSite (t:=t) I p hp) w) :=
      raw_original τ k _ _ h' w
    _=(rawInsert τ k l I.1 p Q P).val (slotEquiv (t:=t) τ k l I.1 p (Sum.inl (slot τ k I (E w)))) :=
      congrArg _ (beforeGraftSite_slot τ k I p hp w)
    _=slotEquiv (t:=t) τ k l I.1 p (Sum.inl (P.val (slot τ k I (E w)))) :=
      rawInsert_old τ k l I.1 p Q P _
    _=slotEquiv (t:=t) τ k l I.1 p (Sum.inl (slot τ k I ((raw τ k I P h).val (E w)))) :=
      congrArg (fun u => slotEquiv (t:=t) τ k l I.1 p (Sum.inl u))
        (raw_original τ k I P h (E w)).symm

end Raw

 omit [Fintype B] in
 theorem beforeGraftSite_leading (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    (I : LinearSite l) (p : Fin (l I.1+1)) (hp : I.stop ≤ p.val)
    (Q : GramRawPairing t) (P : RawPairing τ k l) {d m d' m' : ℕ}
    (X : SameRawNumericLabels τ k l next P d m)
    (Y : SameRawNumericLabels τ k (growLength l I.1 t) next (rawInsert τ k l I.1 p Q P) d' m')
    (hI : LeadingAt τ k next P X I) :
    LeadingAt τ k next (rawInsert τ k l I.1 p Q P) Y (beforeGraftSite (t:=t) I p hp) := by
  obtain ⟨h,hδ⟩ := hI
  let h':=beforeGraftSite_closed τ k I p hp Q P h
  refine ⟨h',?_⟩
  have hr : HEq (raw τ k (beforeGraftSite (t:=t) I p hp) (rawInsert τ k l I.1 p Q P) h')
      (raw τ k I P h) :=
    (gramRawLengthCast_heq (beforeGraftSite_length (t:=t) I p hp) _).trans
      (heq_of_eq (beforeGraftSite_raw τ k I p hp Q P h h'))
  have hd:=gramDimensionDeficit_eq_of_minimal_raw_heq
    (pattern τ k next (beforeGraftSite (t:=t) I p hp) _ Y h') (pattern τ k next I P X h)
    (pairing τ k next (beforeGraftSite (t:=t) I p hp) _ Y h') (pairing τ k next I P X h)
    (minimal τ k next (beforeGraftSite (t:=t) I p hp) _ Y h') (minimal τ k next I P X h)
    (beforeGraftSite_length (t:=t) I p hp) hr
  exact hd.trans hδ

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_graft_compression` -/

section

/-! Compressing an actual leading graft inside a larger literal interval
preserves the deficit of its retained lower interval. The proof compares
every original mate with the genuine pure leading insertion; no equality
of generated kernels or local raw words is supplied as a premise. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval

private theorem rawCast_unmap_mate {n m : ℕ} (h : n=m) (R : GramRawPairing n)
    (z : GramWickSlot m) :
    gramWickSlotLengthCast h.symm ((gramRawLengthCast h R).val z)=
      R.val (gramWickSlotLengthCast h.symm z) := by cases h;rfl

section
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
  {l : B → ℕ} {t d m d' m' : ℕ} (I : LinearSite l)
  (p : Fin (l I.1+1)) (hl : I.start ≤ p.val) (hr : p.val ≤ I.stop)
  (ht : 0 < t) (C : GramZeroDefectSlice t) (P : RawPairing τ k l)
  (X : SameRawNumericLabels τ k l next P d m)
  (Y : SameRawNumericLabels τ k (growLength l I.1 t) next
    (rawInsert τ k l I.1 p (gramMinimalConfigurationRaw C.val) P) d' m')

noncomputable def aroundGraftLowerConfiguration (h : Closed τ k I P) :
    GramMinimalConfiguration I.length :=
  ⟨pattern τ k next I P X h,⟨pairing τ k next I P X h,minimal τ k next I P X h⟩⟩

 omit [Fintype B] in
 theorem aroundGraftSite_raw_eq_linear (h : Closed τ k I P)
    (h' : Closed τ k (aroundGraftSite (t:=t) I)
      (rawInsert τ k l I.1 p (gramMinimalConfigurationRaw C.val) P)) :
    gramRawLengthCast (aroundGraftSite_length (t:=t) I)
      (raw τ k (aroundGraftSite (t:=t) I) _ h')=
        gramMinimalConfigurationRaw (gramLinearLeadingInsert I.length_pos ht
          (aroundGraftGap I p hl hr) C (aroundGraftLowerConfiguration τ k next I P X h)) := by
  let K:=aroundGraftSite (t:=t) I
  let E:=gramLinearLeadingSlotEquiv (t:=t) (aroundGraftGap I p hl hr)
  let H : GramWickSlot (I.length+t) → GlobalSlots (productDegree τ k (growLength l I.1 t)) :=
    fun z => slot τ k K (gramWickSlotLengthCast (aroundGraftSite_length (t:=t) I).symm z)
  have hH : Function.Injective H :=
    (slot_injective τ k K).comp (gramWickSlotLengthCast (aroundGraftSite_length (t:=t) I).symm).injective
  have hHo (z : GramWickSlot I.length) :
      H (E (Sum.inl z))=slotEquiv (t:=t) τ k l I.1 p (Sum.inl (slot τ k I z)) :=
    aroundGraftSite_slot_old τ k I p hl hr z
  have hHn (z : GramWickSlot t) :
      H (E (Sum.inr z))=slotEquiv (t:=t) τ k l I.1 p (Sum.inr z) :=
    aroundGraftSite_slot_new τ k I p hl hr z
  have hmate (z : GramWickSlot (I.length+t)) :
      H ((gramRawLengthCast (aroundGraftSite_length (t:=t) I)
        (raw τ k K _ h')).val z)=
          (rawInsert τ k l I.1 p (gramMinimalConfigurationRaw C.val) P).val (H z) := by
    change slot τ k K (gramWickSlotLengthCast _ ((gramRawLengthCast _ _).val z))=_
    rw [rawCast_unmap_mate]
    exact raw_original τ k K _ h' _
  apply Wick.Pairing.ext
  intro z
  obtain ⟨z,rfl⟩ := E.surjective z
  apply hH
  cases z with
  | inl z =>
    rw [hmate,hHo,rawInsert_old]
    rw [gramLinearLeadingInsert_old_mate]
    change _=H (E (Sum.inl ((raw τ k I P h).val z)))
    rw [hHo,raw_original]
  | inr z =>
    rw [hmate,hHn,rawInsert_new,gramLinearLeadingInsert_new_mate,hHn]

include hl hr ht

 omit [Fintype B] in
 theorem aroundGraftSite_deficit (h : Closed τ k I P)
    (h' : Closed τ k (aroundGraftSite (t:=t) I)
      (rawInsert τ k l I.1 p (gramMinimalConfigurationRaw C.val) P)) :
    gramDimensionDeficit (pattern τ k next (aroundGraftSite (t:=t) I) _ Y h')=
      gramDimensionDeficit (pattern τ k next I P X h) := by
  let Q:=aroundGraftLowerConfiguration τ k next I P X h
  let R:=gramLinearLeadingInsert I.length_pos ht (aroundGraftGap I p hl hr) C Q
  have hraw : HEq (raw τ k (aroundGraftSite (t:=t) I) _ h') (gramMinimalConfigurationRaw R) :=
    (gramRawLengthCast_heq (aroundGraftSite_length (t:=t) I) _).trans
      (heq_of_eq (aroundGraftSite_raw_eq_linear τ k next I p hl hr ht C P X h h'))
  have hd:=gramDimensionDeficit_eq_of_minimal_raw_heq
    (pattern τ k next (aroundGraftSite (t:=t) I) _ Y h') R.1
    (pairing τ k next (aroundGraftSite (t:=t) I) _ Y h') R.2.val
    (minimal τ k next (aroundGraftSite (t:=t) I) _ Y h') R.2.property
    (aroundGraftSite_length (t:=t) I) hraw
  exact hd.trans (gramLinearLeadingInsert_deficit I.length_pos ht
    (aroundGraftGap I p hl hr) C Q)

 omit [Fintype B] in
 theorem leading_aroundGraftSite_iff :
    LeadingAt τ k next (rawInsert τ k l I.1 p (gramMinimalConfigurationRaw C.val) P) Y
      (aroundGraftSite (t:=t) I) ↔ LeadingAt τ k next P X I := by
  constructor
  · rintro ⟨h',hδ⟩
    let h:=(aroundGraftSite_closed_iff τ k I p hl hr (gramMinimalConfigurationRaw C.val) P).mp h'
    refine ⟨h,?_⟩
    exact (aroundGraftSite_deficit τ k next I p hl hr ht C P X Y h h').symm.trans hδ
  · rintro ⟨h,hδ⟩
    let h':=(aroundGraftSite_closed_iff τ k I p hl hr (gramMinimalConfigurationRaw C.val) P).mpr h
    exact ⟨h',(aroundGraftSite_deficit τ k next I p hl hr ht C P X Y h h').trans hδ⟩
end
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `graft_maximality` -/

section

/-! An inserted leading component is its true maximal component whenever
the lower word has no leading interval meeting that literal gap. This
condition is checked on the actual lower raw word, including intervals
that merely touch the gap. It is not a parser or maximal-owner premise. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval

 def NoLeadingAtGap (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {l : B → ℕ} {d m : ℕ} (P : RawPairing τ k l)
    (X : SameRawNumericLabels τ k l next P d m) (b : B) (p : Fin (l b+1)) : Prop :=
  ∀ I : LinearSite l,I.1=b → LeadingAt τ k next P X I → ¬(I.start ≤ p.val ∧ p.val ≤ I.stop)

 omit [Fintype B] in
 theorem rawInsert_graftSite_maximal (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {l : B → ℕ} {t d m d' m' : ℕ} (b : B) (p : Fin (l b+1)) (ht : 0 < t)
    (C : GramZeroDefectSlice t) (P : RawPairing τ k l)
    (X : SameRawNumericLabels τ k l next P d m)
    (Y : SameRawNumericLabels τ k (growLength l b t) next
      (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P) d' m')
    (hfree : NoLeadingAtGap τ k next P X b p) :
    MaximalLeading τ k next (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P) Y
      (graftSite l b p ht) := by
  refine ⟨rawInsert_graftSite_leading τ k l next b p ht C P Y,?_⟩
  intro K hK hinside
  rcases K with ⟨c,⟨⟨s,z⟩,hsz⟩⟩
  have hc : b=c := hinside.1
  subst c
  have hs : s.val ≤ p.val := hinside.2.1
  have hz : p.val+t ≤ z.val := hinside.2.2
  have hsp:=p.isLt
  have hzp : z.val < l b+t+1 := by
    simpa only [growLength_same] using z.isLt
  by_cases he : z.val-t=s.val
  · refine site_ext _ _ ?_ ?_ ?_
    · rfl
    · change s.val=p.val
      omega
    · change z.val=p.val+t
      omega
  · have hsz' : s.val < z.val-t := by omega
    let J : LinearSite l := ⟨b,⟨(⟨s.val,by omega⟩,⟨z.val-t,by omega⟩),hsz'⟩⟩
    have hl : J.start ≤ p.val := hs
    have hr : p.val ≤ J.stop := by change p.val ≤ z.val-t;omega
    have hJaround : aroundGraftSite (t:=t) J=⟨b,⟨(s,z),hsz⟩⟩ := by
      refine site_ext _ _ ?_ ?_ ?_
      · rfl
      · rfl
      · change z.val-t+t=z.val
        omega
    have hL : LeadingAt τ k next (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P) Y
        (aroundGraftSite (t:=t) J) := hJaround.symm ▸ hK
    have hJ:= (leading_aroundGraftSite_iff τ k next J p hl hr ht C P X Y).mp hL
    exact False.elim (hfree J rfl hJ ⟨hl,hr⟩)

 omit [Fintype B] in
 theorem rawInsert_graftSite_maximal_iff (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {l : B → ℕ} {t d m d' m' : ℕ} (b : B) (p : Fin (l b+1)) (ht : 0 < t)
    (C : GramZeroDefectSlice t) (P : RawPairing τ k l)
    (X : SameRawNumericLabels τ k l next P d m)
    (Y : SameRawNumericLabels τ k (growLength l b t) next
      (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P) d' m') :
    MaximalLeading τ k next (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P) Y
      (graftSite l b p ht) ↔ NoLeadingAtGap τ k next P X b p := by
  constructor
  · intro hmax J hc hJ hgap
    rcases J with ⟨c,J⟩
    change c=b at hc
    subst c
    have hin : Inside (graftSite l b p ht) (aroundGraftSite (t:=t) (⟨b,J⟩ : LinearSite l)) := by
      refine ⟨rfl,hgap.1,?_⟩
      change p.val+t ≤ J.val.2.val+t
      have h:=hgap.2
      change p.val ≤ J.val.2.val at h
      omega
    have hL:= (leading_aroundGraftSite_iff τ k next (⟨b,J⟩ : LinearSite l) p
      hgap.1 hgap.2 ht C P X Y).mpr hJ
    have he:=congrArg LinearSite.length (hmax.2 _ hL hin)
    rw [aroundGraftSite_length,graftSite_length] at he
    have hp : J.val.1.val < J.val.2.val := J.property
    change (J.val.2.val-J.val.1.val)+t=t at he
    omega
  · exact rawInsert_graftSite_maximal τ k next b p ht C P X Y

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
