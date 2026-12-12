import graph.vertical.root.pair.native.leading_interval_lift

/-! Different-copy grafts preserve literal interval endpoints, mate action,
leading deficit and every retained slot. No numerical kernel agreement or
reconstruction equality is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
variable {l : B→ℕ} {t : ℕ}

omit [Fintype B] in
noncomputable def otherGraftSite (I : LinearSite l) (b : B) (hne : I.1≠b) :
    LinearSite (growLength l b t):=
  ⟨I.1,⟨(⟨I.start,by rw [growLength_other l b I.1 hne];exact I.2.val.1.isLt⟩,
    ⟨I.stop,by rw [growLength_other l b I.1 hne];exact I.2.val.2.isLt⟩),I.2.property⟩⟩

 omit [Fintype B] in
 theorem otherGraftSite_length (I : LinearSite l) (b : B) (hne : I.1≠b) :
    (otherGraftSite (t:=t) I b hne).length=I.length:=rfl

noncomputable def otherUngraftSite (b : B) (J : LinearSite (growLength l b t))
    (hne : J.1≠b) : LinearSite l:=
  ⟨J.1,⟨(⟨J.start,by
    exact J.2.val.1.isLt.trans_eq (congrArg (fun n : ℕ=>n+1) (growLength_other l b J.1 hne))⟩,
    ⟨J.stop,by
    exact J.2.val.2.isLt.trans_eq (congrArg (fun n : ℕ=>n+1) (growLength_other l b J.1 hne))⟩),J.2.property⟩⟩

 omit [Fintype B] in
 theorem otherGraftSite_ungraft (b : B) (J : LinearSite (growLength l b t)) (hne : J.1≠b) :
    otherGraftSite (t:=t) (otherUngraftSite b J hne) b hne=J:=by
  exact site_ext _ _ rfl rfl rfl

 omit [Fintype B] in
 theorem otherUngraftSite_graft (I : LinearSite l) (b : B) (hne : I.1≠b) :
    otherUngraftSite b (otherGraftSite (t:=t) I b hne) hne=I:=by
  exact site_ext _ _ rfl rfl rfl

omit [Fintype B] in
private theorem slot_ext {τ : B→ FramedShape} {k : B→ Fin 3} {L : B→ℕ}
    (z w : GlobalSlots (productDegree τ k L)) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w:=by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  change f=g at hf
  subst g
  exact congrArg (fun i : Fin (productDegree τ k L f)=>(⟨f,i⟩ : GlobalSlots (productDegree τ k L))) (Fin.ext hv)

 omit [Fintype B] in
 theorem otherGraftSite_slot (τ : B→ FramedShape) (k : B→ Fin 3) (I : LinearSite l)
    (b : B) (hne : I.1≠b) (p : Fin (l b+1))
    (z : GramWickSlot (otherGraftSite (t:=t) I b hne).length) :
    slot τ k (otherGraftSite (t:=t) I b hne) z=
      slotEquiv (t:=t) τ k l b p (Sum.inl (slot τ k I
        (gramWickSlotLengthCast (otherGraftSite_length (t:=t) I b hne) z))):=by
  apply slot_ext
  · rw [slotEquiv_old_factor]
    change (⟨I.1,Sum.inr (edge (otherGraftSite (t:=t) I b hne) z.1.1,z.1.2)⟩ :
        ProductFactor τ (growLength l b t))=
      factorEquiv (t:=t) τ l b p (Sum.inl ⟨I.1,Sum.inr
        (edge I (gramWickSlotLengthCast (otherGraftSite_length (t:=t) I b hne) z).1.1,
          (gramWickSlotLengthCast (otherGraftSite_length (t:=t) I b hne) z).1.2)⟩)
    rw [factorEquiv_old_literal]
    apply congrArg (fun f : Factor (τ I.1) (growLength l b t I.1)=>
      (⟨I.1,f⟩ : ProductFactor τ (growLength l b t)))
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      have he:=gramWickSlotLengthCast_edge_val (otherGraftSite_length (t:=t) I b hne) z
      change I.start+z.1.1.val=(if I.1=b ∧ p.val≤ I.start+(gramWickSlotLengthCast
        (otherGraftSite_length (t:=t) I b hne) z).1.1.val then I.start+
        (gramWickSlotLengthCast (otherGraftSite_length (t:=t) I b hne) z).1.1.val+t else I.start+
        (gramWickSlotLengthCast (otherGraftSite_length (t:=t) I b hne) z).1.1.val)
      simp only [hne,false_and,ite_false,he]
    · exact (gramWickSlotLengthCast_port (otherGraftSite_length (t:=t) I b hne) z).symm
  · rfl

 omit [Fintype B] in
 theorem otherGraftSite_on_iff (τ : B→ FramedShape) (k : B→ Fin 3) (I : LinearSite l)
    (b : B) (hne : I.1≠b) (p : Fin (l b+1)) (z : GlobalSlots (productDegree τ k l)) :
    On τ k (otherGraftSite (t:=t) I b hne) (slotEquiv (t:=t) τ k l b p (Sum.inl z))↔On τ k I z:=by
  let E:=gramWickSlotLengthCast (otherGraftSite_length (t:=t) I b hne)
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨E v,?_⟩
    rw [otherGraftSite_slot] at hv
    exact Sum.inl.inj ((slotEquiv (t:=t) τ k l b p).injective hv)
  · rintro ⟨v,rfl⟩
    refine ⟨E.symm v,?_⟩
    have h:=otherGraftSite_slot τ k I b hne p (E.symm v)
    change _=slotEquiv (t:=t) τ k l b p (Sum.inl (slot τ k I (E (E.symm v)))) at h
    simpa only [E.apply_symm_apply] using h

section Raw
variable (τ : B → FramedShape) (k : B → Fin 3) (I : LinearSite l)
  (b : B) (hne : I.1≠b) (p : Fin (l b+1)) (Q : GramRawPairing t) (P : RawPairing τ k l)

 omit [Fintype B] in
 theorem otherGraftSite_closed (h : Closed τ k I P) :
    Closed τ k (otherGraftSite (t:=t) I b hne) (rawInsert τ k l b p Q P) := by
  let E:=gramWickSlotLengthCast (otherGraftSite_length (t:=t) I b hne)
  intro w
  obtain ⟨v,hv⟩ := h (E w)
  refine ⟨E.symm v,?_⟩
  calc
    slot τ k (otherGraftSite (t:=t) I b hne) (E.symm v)=
        slotEquiv (t:=t) τ k l b p (Sum.inl (slot τ k I v)) := by
      have he:=otherGraftSite_slot τ k I b hne p (E.symm v)
      change _=slotEquiv (t:=t) τ k l b p (Sum.inl (slot τ k I (E (E.symm v)))) at he
      rw [E.apply_symm_apply] at he
      exact he
    _=slotEquiv (t:=t) τ k l b p (Sum.inl (P.val (slot τ k I (E w)))) := congrArg (fun u => slotEquiv (t:=t) τ k l b p (Sum.inl u)) hv
    _=(rawInsert τ k l b p Q P).val
        (slotEquiv (t:=t) τ k l b p (Sum.inl (slot τ k I (E w)))) :=
      (rawInsert_old τ k l b p Q P (slot τ k I (E w))).symm
    _=(rawInsert τ k l b p Q P).val (slot τ k (otherGraftSite (t:=t) I b hne) w) :=
      congrArg (rawInsert τ k l b p Q P).val (otherGraftSite_slot τ k I b hne p w).symm

 omit [Fintype B] in
 theorem otherGraftSite_raw (h : Closed τ k I P)
    (h' : Closed τ k (otherGraftSite (t:=t) I b hne) (rawInsert τ k l b p Q P)) :
    gramRawLengthCast (otherGraftSite_length (t:=t) I b hne)
      (raw τ k (otherGraftSite (t:=t) I b hne) (rawInsert τ k l b p Q P) h')=raw τ k I P h := by
  let E:=gramWickSlotLengthCast (otherGraftSite_length (t:=t) I b hne)
  have hinj : Function.Injective (fun v : GramWickSlot I.length =>
      slotEquiv (t:=t) τ k l b p (Sum.inl (slot τ k I v))) := by
    intro u v huv
    exact slot_injective τ k I (Sum.inl.inj ((slotEquiv (t:=t) τ k l b p).injective huv))
  apply Wick.Pairing.ext
  intro z
  obtain ⟨w,rfl⟩ := E.surjective z
  apply hinj
  rw [gramRawLengthCast_mate]
  calc
    slotEquiv (t:=t) τ k l b p (Sum.inl (slot τ k I (E
      ((raw τ k (otherGraftSite (t:=t) I b hne) (rawInsert τ k l b p Q P) h').val w))))=
        slot τ k (otherGraftSite (t:=t) I b hne)
          ((raw τ k (otherGraftSite (t:=t) I b hne) (rawInsert τ k l b p Q P) h').val w) :=
      (otherGraftSite_slot τ k I b hne p _).symm
    _=(rawInsert τ k l b p Q P).val (slot τ k (otherGraftSite (t:=t) I b hne) w) :=
      raw_original τ k _ _ h' w
    _=(rawInsert τ k l b p Q P).val (slotEquiv (t:=t) τ k l b p (Sum.inl (slot τ k I (E w)))) :=
      congrArg _ (otherGraftSite_slot τ k I b hne p w)
    _=slotEquiv (t:=t) τ k l b p (Sum.inl (P.val (slot τ k I (E w)))) :=
      rawInsert_old τ k l b p Q P _
    _=slotEquiv (t:=t) τ k l b p (Sum.inl (slot τ k I ((raw τ k I P h).val (E w)))) :=
      congrArg (fun u => slotEquiv (t:=t) τ k l b p (Sum.inl u))
        (raw_original τ k I P h (E w)).symm

end Raw

 omit [Fintype B] in
 theorem otherGraftSite_leading (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    (I : LinearSite l) (b : B) (hne : I.1≠b) (p : Fin (l b+1))
    (Q : GramRawPairing t) (P : RawPairing τ k l) {d m d' m' : ℕ}
    (X : SameRawNumericLabels τ k l next P d m)
    (Y : SameRawNumericLabels τ k (growLength l b t) next (rawInsert τ k l b p Q P) d' m')
    (hI : LeadingAt τ k next P X I) :
    LeadingAt τ k next (rawInsert τ k l b p Q P) Y (otherGraftSite (t:=t) I b hne) := by
  obtain ⟨h,hδ⟩ := hI
  let h':=otherGraftSite_closed τ k I b hne p Q P h
  refine ⟨h',?_⟩
  have hr : HEq (raw τ k (otherGraftSite (t:=t) I b hne) (rawInsert τ k l b p Q P) h')
      (raw τ k I P h) :=
    (gramRawLengthCast_heq (otherGraftSite_length (t:=t) I b hne) _).trans
      (heq_of_eq (otherGraftSite_raw τ k I b hne p Q P h h'))
  have hd:=gramDimensionDeficit_eq_of_minimal_raw_heq
    (pattern τ k next (otherGraftSite (t:=t) I b hne) _ Y h') (pattern τ k next I P X h)
    (pairing τ k next (otherGraftSite (t:=t) I b hne) _ Y h') (pairing τ k next I P X h)
    (minimal τ k next (otherGraftSite (t:=t) I b hne) _ Y h') (minimal τ k next I P X h)
    (otherGraftSite_length (t:=t) I b hne) hr
  exact hd.trans hδ

 omit [Fintype B] in
 theorem otherGraftSite_closed_down (τ : B→ FramedShape) (k : B→ Fin 3) (I : LinearSite l)
    (b : B) (hne : I.1≠b) (p : Fin (l b+1)) (Q : GramRawPairing t) (P : RawPairing τ k l)
    (h' : Closed τ k (otherGraftSite (t:=t) I b hne) (rawInsert τ k l b p Q P)) :
    Closed τ k I P:=by
  let E:=gramWickSlotLengthCast (otherGraftSite_length (t:=t) I b hne)
  intro z
  obtain ⟨w,rfl⟩:=E.surjective z
  obtain ⟨v,hv⟩:=h' w
  refine ⟨E v,?_⟩
  have hi : Function.Injective (fun z : GlobalSlots (productDegree τ k l)=>
      slotEquiv (t:=t) τ k l b p (Sum.inl z)):=by
    intro u v h
    exact Sum.inl.inj ((slotEquiv (t:=t) τ k l b p).injective h)
  apply hi
  calc
    slotEquiv (t:=t) τ k l b p (Sum.inl (slot τ k I (E v)))=
        slot τ k (otherGraftSite (t:=t) I b hne) v:=
      (otherGraftSite_slot τ k I b hne p v).symm
    _=(rawInsert τ k l b p Q P).val (slot τ k (otherGraftSite (t:=t) I b hne) w):=hv
    _=(rawInsert τ k l b p Q P).val (slotEquiv (t:=t) τ k l b p (Sum.inl (slot τ k I (E w)))):=
      congrArg _ (otherGraftSite_slot τ k I b hne p w)
    _=slotEquiv (t:=t) τ k l b p (Sum.inl (P.val (slot τ k I (E w)))):=
      rawInsert_old τ k l b p Q P _

 omit [Fintype B] in
 theorem otherGraftSite_leading_iff (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    (I : LinearSite l) (b : B) (hne : I.1≠b) (p : Fin (l b+1))
    (Q : GramRawPairing t) (P : RawPairing τ k l) {d m d' m' : ℕ}
    (X : SameRawNumericLabels τ k l next P d m)
    (Y : SameRawNumericLabels τ k (growLength l b t) next (rawInsert τ k l b p Q P) d' m') :
    LeadingAt τ k next (rawInsert τ k l b p Q P) Y (otherGraftSite (t:=t) I b hne)↔
      LeadingAt τ k next P X I:=by
  constructor
  · rintro ⟨h',hδ⟩
    let h:=otherGraftSite_closed_down τ k I b hne p Q P h'
    refine ⟨h,?_⟩
    have hr : HEq (raw τ k (otherGraftSite (t:=t) I b hne) (rawInsert τ k l b p Q P) h')
        (raw τ k I P h):=
      (gramRawLengthCast_heq (otherGraftSite_length (t:=t) I b hne) _).trans
        (heq_of_eq (otherGraftSite_raw τ k I b hne p Q P h h'))
    have hd:=gramDimensionDeficit_eq_of_minimal_raw_heq
      (pattern τ k next (otherGraftSite (t:=t) I b hne) _ Y h') (pattern τ k next I P X h)
      (pairing τ k next (otherGraftSite (t:=t) I b hne) _ Y h') (pairing τ k next I P X h)
      (minimal τ k next (otherGraftSite (t:=t) I b hne) _ Y h') (minimal τ k next I P X h)
      (otherGraftSite_length (t:=t) I b hne) hr
    exact hd.symm.trans hδ
  · exact otherGraftSite_leading τ k next I b hne p Q P X Y

 theorem leadingNumericGraft_other_lift_leading (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) (I : LinearSite l) (b : B) (hne : I.1≠b) (p : Fin (l b+1))
    (t : ℕ) (C : GramRootedLeadingWord t) {d m : ℕ} (F : LeadingWordLabels d m t C)
    (X : Word τ k next d m l) (hI : LeadingAt τ k next X.1 X.2 I) :
    ∃ J : LinearSite (growLength l b t),
      LeadingAt τ k next (leadingNumericGraft τ k l next b p t C F X).1
        (leadingNumericGraft τ k l next b p t C F X).2 J ∧
      ∀z : GlobalSlots (productDegree τ k l),On τ k I z→ On τ k J (leadingRawOldSlots τ k l b p t C z):=by
  cases t with
  | zero=>
    let h:=(growLength_zero l b).symm
    refine ⟨siteLengthCast h I,(wordCast_leading_iff τ k next h X I).mpr hI,?_⟩
    intro z hz
    exact (siteLengthCast_on_iff τ k h I z).mpr hz
  | succ t=>
    let Y:=leadingNumericGraft τ k l next b p (t+1) C F X
    let J:=otherGraftSite (t:=t+1) I b hne
    refine ⟨J,otherGraftSite_leading τ k next I b hne p
      (gramMinimalConfigurationRaw C.val) X.1 X.2 Y.2 hI,?_⟩
    intro z hz
    change On τ k J (slotEquiv (t:=t+1) τ k l b p (Sum.inl z))
    exact (otherGraftSite_on_iff τ k I b hne p z).mpr hz

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick
