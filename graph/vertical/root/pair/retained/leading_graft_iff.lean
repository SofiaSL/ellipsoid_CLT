import graph.vertical.root.pair.leading.graft_maximality

/-! Original leading intervals wholly before or after a graft are
reflected as well as preserved. All closure and generated-deficit facts
are derived from the literal retained original-slot mate identities. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
variable {l : B → ℕ} {t : ℕ}

 omit [Fintype B] in
 theorem beforeGraftSite_closed_iff (τ : B → FramedShape) (k : B → Fin 3) (I : LinearSite l)
    (p : Fin (l I.1+1)) (hp : I.stop ≤ p.val) (Q : GramRawPairing t) (P : RawPairing τ k l) :
    Closed τ k (beforeGraftSite (t:=t) I p hp) (rawInsert τ k l I.1 p Q P) ↔ Closed τ k I P := by
  constructor
  · intro h' z
    let E:=gramWickSlotLengthCast (beforeGraftSite_length (t:=t) I p hp)
    let G:=slotEquiv (t:=t) τ k l I.1 p
    obtain ⟨w,hw⟩ := h' (E.symm z)
    have hz : slot τ k (beforeGraftSite (t:=t) I p hp) (E.symm z)=G (Sum.inl (slot τ k I z)) := by
      have h:=beforeGraftSite_slot τ k I p hp (E.symm z)
      change _=G (Sum.inl (slot τ k I (E (E.symm z)))) at h
      simpa only [E.apply_symm_apply] using h
    have he : G (Sum.inl (slot τ k I (E w)))=G (Sum.inl (P.val (slot τ k I z))) := by
      calc
        _=slot τ k (beforeGraftSite (t:=t) I p hp) w := (beforeGraftSite_slot τ k I p hp w).symm
        _=(rawInsert τ k l I.1 p Q P).val (slot τ k (beforeGraftSite (t:=t) I p hp) (E.symm z)) := hw
        _=(rawInsert τ k l I.1 p Q P).val (G (Sum.inl (slot τ k I z))) := congrArg _ hz
        _=_ := rawInsert_old τ k l I.1 p Q P _
    exact ⟨E w,Sum.inl.inj (G.injective he)⟩
  · exact beforeGraftSite_closed τ k I p hp Q P

 omit [Fintype B] in
 theorem beforeGraftSite_leading_iff (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    (I : LinearSite l) (p : Fin (l I.1+1)) (hp : I.stop ≤ p.val)
    (Q : GramRawPairing t) (P : RawPairing τ k l) {d m d' m' : ℕ}
    (X : SameRawNumericLabels τ k l next P d m)
    (Y : SameRawNumericLabels τ k (growLength l I.1 t) next (rawInsert τ k l I.1 p Q P) d' m') :
    LeadingAt τ k next (rawInsert τ k l I.1 p Q P) Y (beforeGraftSite (t:=t) I p hp) ↔
      LeadingAt τ k next P X I := by
  constructor
  · rintro ⟨h',hδ⟩
    let h:=(beforeGraftSite_closed_iff τ k I p hp Q P).mp h'
    have hr : HEq (raw τ k (beforeGraftSite (t:=t) I p hp) (rawInsert τ k l I.1 p Q P) h')
        (raw τ k I P h) :=
      (gramRawLengthCast_heq (beforeGraftSite_length (t:=t) I p hp) _).trans
        (heq_of_eq (beforeGraftSite_raw τ k I p hp Q P h h'))
    have hd:=gramDimensionDeficit_eq_of_minimal_raw_heq
      (pattern τ k next (beforeGraftSite (t:=t) I p hp) _ Y h') (pattern τ k next I P X h)
      (pairing τ k next (beforeGraftSite (t:=t) I p hp) _ Y h') (pairing τ k next I P X h)
      (minimal τ k next (beforeGraftSite (t:=t) I p hp) _ Y h') (minimal τ k next I P X h)
      (beforeGraftSite_length (t:=t) I p hp) hr
    exact ⟨h,hd.symm.trans hδ⟩
  · exact beforeGraftSite_leading τ k next I p hp Q P X Y

 omit [Fintype B] in
 theorem afterGraftSite_closed_iff (τ : B → FramedShape) (k : B → Fin 3) (I : LinearSite l)
    (p : Fin (l I.1+1)) (hp : p.val ≤ I.start) (Q : GramRawPairing t) (P : RawPairing τ k l) :
    Closed τ k (afterGraftSite (t:=t) I p hp) (rawInsert τ k l I.1 p Q P) ↔ Closed τ k I P := by
  constructor
  · intro h' z
    let E:=gramWickSlotLengthCast (afterGraftSite_length (t:=t) I p hp)
    let G:=slotEquiv (t:=t) τ k l I.1 p
    obtain ⟨w,hw⟩ := h' (E.symm z)
    have hz : slot τ k (afterGraftSite (t:=t) I p hp) (E.symm z)=G (Sum.inl (slot τ k I z)) := by
      have h:=afterGraftSite_slot τ k I p hp (E.symm z)
      change _=G (Sum.inl (slot τ k I (E (E.symm z)))) at h
      simpa only [E.apply_symm_apply] using h
    have he : G (Sum.inl (slot τ k I (E w)))=G (Sum.inl (P.val (slot τ k I z))) := by
      calc
        _=slot τ k (afterGraftSite (t:=t) I p hp) w := (afterGraftSite_slot τ k I p hp w).symm
        _=(rawInsert τ k l I.1 p Q P).val (slot τ k (afterGraftSite (t:=t) I p hp) (E.symm z)) := hw
        _=(rawInsert τ k l I.1 p Q P).val (G (Sum.inl (slot τ k I z))) := congrArg _ hz
        _=_ := rawInsert_old τ k l I.1 p Q P _
    exact ⟨E w,Sum.inl.inj (G.injective he)⟩
  · exact afterGraftSite_closed τ k I p hp Q P

 omit [Fintype B] in
 theorem afterGraftSite_leading_iff (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    (I : LinearSite l) (p : Fin (l I.1+1)) (hp : p.val ≤ I.start)
    (Q : GramRawPairing t) (P : RawPairing τ k l) {d m d' m' : ℕ}
    (X : SameRawNumericLabels τ k l next P d m)
    (Y : SameRawNumericLabels τ k (growLength l I.1 t) next (rawInsert τ k l I.1 p Q P) d' m') :
    LeadingAt τ k next (rawInsert τ k l I.1 p Q P) Y (afterGraftSite (t:=t) I p hp) ↔
      LeadingAt τ k next P X I := by
  constructor
  · rintro ⟨h',hδ⟩
    let h:=(afterGraftSite_closed_iff τ k I p hp Q P).mp h'
    have hr : HEq (raw τ k (afterGraftSite (t:=t) I p hp) (rawInsert τ k l I.1 p Q P) h')
        (raw τ k I P h) :=
      (gramRawLengthCast_heq (afterGraftSite_length (t:=t) I p hp) _).trans
        (heq_of_eq (afterGraftSite_raw τ k I p hp Q P h h'))
    have hd:=gramDimensionDeficit_eq_of_minimal_raw_heq
      (pattern τ k next (afterGraftSite (t:=t) I p hp) _ Y h') (pattern τ k next I P X h)
      (pairing τ k next (afterGraftSite (t:=t) I p hp) _ Y h') (pairing τ k next I P X h)
      (minimal τ k next (afterGraftSite (t:=t) I p hp) _ Y h') (minimal τ k next I P X h)
      (afterGraftSite_length (t:=t) I p hp) hr
    exact ⟨h,hd.symm.trans hδ⟩
  · exact afterGraftSite_leading τ k next I p hp Q P X Y

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick
