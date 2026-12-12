import graph.offdiag.schur.native.forest

/-!
# Leading

This module collects the following parts, each in its own section:

- `copy_chart`: The existing stationary leading interval parser in the canonical actual copy chart. All other source factors, degrees and output roots remain original; this adds no decoder or matching metadata.
- `other_slots`: Literal retained source slots identify every other actual Schur copy. These elementary embedding lemmas will be instantiated with the computed native array old-slot map and its proved mate/source laws
- `other_transport`: Exact other-copy leading interval and no-leading transport under the actual stationary graft and its complete independent native array. The slot/source/mate laws in the proofs are computed, not hypoth
-/

/-! ## `copy_chart` -/

section

/-! The existing stationary leading interval parser in the canonical
actual copy chart. All other source factors, degrees and output roots
remain original; this adds no decoder or matching metadata. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
open StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {d m : ℕ} {l L : I → ℕ}

 omit [Fintype I] in
 theorem setLength_restore (l : I → ℕ) (b : I) : setLength l b (l b)=l:=by
  funext c
  by_cases hc : c=b
  · subst c
    exact setLength_same l b (l b)
  · exact setLength_other l b c (l b) hc

noncomputable def actualSlotLengthEquiv (τ : I → FramedShape) (s : I → Fin 2) (h : l=L) :
    GlobalSlots (sectorDegree τ l s)≃GlobalSlots (sectorDegree τ L s):=by cases h;exact Equiv.refl _

omit [Fintype I] in
noncomputable def actualRawLengthEquiv (τ : I → FramedShape) (s : I → Fin 2) (h : l=L) :
    RawPairing τ l s≃RawPairing τ L s:=by cases h;exact Equiv.refl _

 omit [Fintype I] in
 theorem actualRawLengthEquiv_mate (τ : I → FramedShape) (s : I → Fin 2) (h : l=L)
    (P : RawPairing τ l s) (z : GlobalSlots (sectorDegree τ l s)) :
    (actualRawLengthEquiv τ s h P).val (actualSlotLengthEquiv τ s h z)=
      actualSlotLengthEquiv τ s h (P.val z):=by cases h;rfl

noncomputable def actualLabelsLengthEquiv (τ : I → FramedShape) (s : I → Fin 2) (h : l=L)
    (P : RawPairing τ l s) : GeneratedLabels τ l s P d m≃
      GeneratedLabels τ L s (actualRawLengthEquiv τ s h P) d m:=by cases h;exact Equiv.refl _

noncomputable def actualCopySlots (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (c : I) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s c) (l c))≃
      GlobalSlots (sectorDegree τ l s):=
  (slotEquiv τ l s c (l c)).trans (actualSlotLengthEquiv τ s (setLength_restore l c))

noncomputable def actualCopyRawEquiv (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (c : I) :
    StationaryGramSource.RawPairing (retainedDegree τ l s c) (l c)≃RawPairing τ l s:=
  (rawPairingEquiv τ l s c (l c)).trans (actualRawLengthEquiv τ s (setLength_restore l c))

 omit [Fintype I] in
 theorem actualCopyRawEquiv_mate (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (c : I)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s c) (l c))
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s c) (l c))) :
    (actualCopyRawEquiv τ l s c P).val (actualCopySlots τ l s c z)=actualCopySlots τ l s c (P.val z):=
  (actualRawLengthEquiv_mate τ s (setLength_restore l c) (rawPairingEquiv τ l s c (l c) P) _).trans
    (congrArg (actualSlotLengthEquiv τ s (setLength_restore l c)) (rawPairingEquiv_mate τ l s c (l c) P z))

 omit [Fintype I] in
 theorem actualCopyRawEquiv_gramProper (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (c : I)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s c) (l c))
    (X : GeneratedLabels τ l s (actualCopyRawEquiv τ l s c P) d m) :
    GramProper (retainedDegree τ l s c) (retainedFactorCircle τ l c) ⊥ P:=by
  let Y:= (actualLabelsLengthEquiv (d:=d) (m:=m) τ s (setLength_restore l c)
    (rawPairingEquiv τ l s c (l c) P)).symm X
  exact GeneratedLabels.stationaryGramProper τ l s c (l c) P Y

abbrev ActualCopyProper (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (c : I) : Prop:=
  GramProper (retainedDegree τ l s c) (retainedFactorCircle τ l c) ⊥ ((actualCopyRawEquiv τ l s c).symm P)

 omit [Fintype I] in
 theorem GeneratedLabels.actualCopyProper (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (X : GeneratedLabels τ l s P d m) (c : I) : ActualCopyProper τ l s P c:=by
  let E:=actualCopyRawEquiv τ l s c
  let Q:=E.symm P
  have Y : GeneratedLabels τ l s (E Q) d m:=by
    change GeneratedLabels τ l s (E (E.symm P)) d m
    rw [E.apply_symm_apply]
    exact X
  exact actualCopyRawEquiv_gramProper τ l s c Q Y

abbrev ActualCopyLeading (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (c : I) (hp : ActualCopyProper τ l s P c) (J : Site (l c)) : Prop:=
  Leading (retainedDegree τ l s c) (retainedFactorCircle τ l c) ⊥ J ((actualCopyRawEquiv τ l s c).symm P) hp

omit [Fintype I] in
abbrev ActualCopyNoLeading (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (c : I) (hp : ActualCopyProper τ l s P c) : Prop:=
  NoLeading (retainedDegree τ l s c) (retainedFactorCircle τ l c) ⊥ ((actualCopyRawEquiv τ l s c).symm P) hp

 def actualGramSlot (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (c : I)
    (e : Fin (l c)) (u : Fin 4) : GlobalSlots (sectorDegree τ l s):=
  ⟨.inl ⟨c,.inr (e,u)⟩,⟨0,by change 0<1;omega⟩⟩

 omit [Fintype I] in
 theorem actualSlotLengthEquiv_gram (τ : I → FramedShape) (s : I → Fin 2) (h : l=L)
    (c : I) (e : Fin (l c)) (u : Fin 4) :
    actualSlotLengthEquiv τ s h (actualGramSlot τ l s c e u)=actualGramSlot τ L s c (Fin.cast (congrFun h c) e) u:=by cases h;rfl

omit [Fintype I] in
private theorem originalSlot_ext {τ : I → FramedShape} {l : I → ℕ} {s : I → Fin 2}
    (x y : GlobalSlots (sectorDegree τ l s)) (hf : x.1=y.1) (ho : x.2.val=y.2.val) : x=y:=by
  rcases x with ⟨f,a⟩
  rcases y with ⟨g,b⟩
  change f=g at hf
  subst g
  have h : a=b:=Fin.ext ho
  subst b
  rfl

 omit [Fintype I] in
 theorem actualCopySlots_gram (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (c : I) (e : Fin (l c)) (u : Fin 4) :
    actualCopySlots τ l s c (StationaryGramSource.LeadingInterval.gramSlot (retainedDegree τ l s c) e u)=
      actualGramSlot τ l s c e u:=by
  have hs : slotEquiv τ l s c (l c) (StationaryGramSource.LeadingInterval.gramSlot (retainedDegree τ l s c) e u)=
      actualGramSlot τ (setLength l c (l c)) s c ⟨e.val,by simpa only [setLength_same] using e.isLt⟩ u:=by
    apply originalSlot_ext
    · rfl
    · rfl
  change actualSlotLengthEquiv τ s (setLength_restore l c) (_)=_
  rw [hs,actualSlotLengthEquiv_gram]
  rfl

 omit [Fintype I] in
 theorem actualCopySlots_interval (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (c : I) (J : Site (l c)) (z : GramWickSlot J.length) :
    actualCopySlots τ l s c (slot (retainedDegree τ l s c) J z)=
      actualGramSlot τ l s c (edge J z.1.1) z.1.2:=actualCopySlots_gram τ l s c _ _

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `other_slots` -/

section

/-! Literal retained source slots identify every other actual Schur copy.
These elementary embedding lemmas will be instantiated with the computed
native array old-slot map and its proved mate/source laws. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {n N : ℕ}

omit [Fintype I] in
noncomputable def actualRetainedOldSlots (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)
    (E : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n) ↪
      GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) N)) :
    GlobalSlots (sectorDegree τ (setLength l b n) s) ↪GlobalSlots (sectorDegree τ (setLength l b N) s):=
  (slotEquiv τ l s b n).symm.toEmbedding.trans (E.trans (slotEquiv τ l s b N).toEmbedding)

 omit [Fintype I] in
 theorem actualRetainedOldSlots_chart (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)
    (E : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n) ↪
      GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) N))
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n)) :
    actualRetainedOldSlots τ l s b E (slotEquiv τ l s b n z)=slotEquiv τ l s b N (E z):=by
  change slotEquiv τ l s b N (E ((slotEquiv τ l s b n).symm (slotEquiv τ l s b n z)))=_
  rw [Equiv.symm_apply_apply]

 omit [Fintype I] in
 theorem actualRetainedOldSlots_mate (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)
    (E : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n) ↪
      GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) N))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (Q : StationaryGramSource.RawPairing (retainedDegree τ l s b) N)
    (hm : ∀z,Q.val (E z)=E (P.val z)) (z : GlobalSlots (sectorDegree τ (setLength l b n) s)) :
    (rawPairingEquiv τ l s b N Q).val (actualRetainedOldSlots τ l s b E z)=
      actualRetainedOldSlots τ l s b E ((rawPairingEquiv τ l s b n P).val z):=by
  obtain ⟨w,rfl⟩:=(slotEquiv τ l s b n).surjective z
  exact (congrArg (rawPairingEquiv τ l s b N Q).val (actualRetainedOldSlots_chart τ l s b E w)).trans
    ((rawPairingEquiv_mate τ l s b N Q _).trans
      ((congrArg (slotEquiv τ l s b N) (hm w)).trans
        ((actualRetainedOldSlots_chart τ l s b E (P.val w)).symm.trans
          (congrArg (actualRetainedOldSlots τ l s b E) (rawPairingEquiv_mate τ l s b n P w).symm))))

omit [Fintype I] in
private theorem originalSlot_ext_other_slots {τ : I → FramedShape} {l : I → ℕ} {s : I → Fin 2}
    (x y : GlobalSlots (sectorDegree τ l s)) (hf : x.1=y.1) (ho : x.2.val=y.2.val) : x=y:=by
  rcases x with ⟨f,a⟩
  rcases y with ⟨g,b⟩
  change f=g at hf
  subst g
  have h : a=b:=Fin.ext ho
  subst b
  rfl

 omit [Fintype I] in
 theorem actualRetainedOldSlots_gram_other (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b c : I) (hc : c≠b)
    (E : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n) ↪
      GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) N))
    (hE : ∀(f : RetainedFactor τ l b) (a : Fin (retainedDegree τ l s b f)),E ⟨.inl f,a⟩=⟨.inl f,a⟩)
    (e : Fin (l c)) (u : Fin 4) :
    actualRetainedOldSlots τ l s b E
      (actualGramSlot τ (setLength l b n) s c ⟨e.val,by simpa only [setLength_other l b c n hc] using e.isLt⟩ u)=
      actualGramSlot τ (setLength l b N) s c ⟨e.val,by simpa only [setLength_other l b c N hc] using e.isLt⟩ u:=by
  let f : RetainedFactor τ l b:=.inl ⟨c,.inr (⟨e.val,by simpa only [setLength_other l b c 0 hc] using e.isLt⟩,u)⟩
  let a : Fin (retainedDegree τ l s b f):=⟨0,by change 0<1;omega⟩
  have hlow : slotEquiv τ l s b n ⟨.inl f,a⟩=
      actualGramSlot τ (setLength l b n) s c ⟨e.val,by simpa only [setLength_other l b c n hc] using e.isLt⟩ u:=by
    apply originalSlot_ext_other_slots
    · change factorForward τ l b n (.inl f)=_
      dsimp only [f,factorForward]
      rw [dite_eq_right hc]
      rfl
    · rfl
  have hup : slotEquiv τ l s b N ⟨.inl f,a⟩=
      actualGramSlot τ (setLength l b N) s c ⟨e.val,by simpa only [setLength_other l b c N hc] using e.isLt⟩ u:=by
    apply originalSlot_ext_other_slots
    · change factorForward τ l b N (.inl f)=_
      dsimp only [f,factorForward]
      rw [dite_eq_right hc]
      rfl
    · rfl
  exact (congrArg (actualRetainedOldSlots τ l s b E) hlow.symm).trans
    ((actualRetainedOldSlots_chart τ l s b E ⟨.inl f,a⟩).trans
      ((congrArg (slotEquiv τ l s b N) (hE f a)).trans hup))

 omit [Fintype I] in
 theorem actualCopyRaw_mate (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (c : I)
    (P : RawPairing τ l s)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s c) (l c))) :
    P.val (actualCopySlots τ l s c z)=actualCopySlots τ l s c (((actualCopyRawEquiv τ l s c).symm P).val z):=by
  let E:=actualCopyRawEquiv τ l s c
  have h:=actualCopyRawEquiv_mate τ l s c (E.symm P) z
  exact (congrArg (fun R : RawPairing τ l s=>R.val (actualCopySlots τ l s c z)) (E.apply_symm_apply P)).symm.trans h

omit [Fintype I] in
noncomputable def otherCopyOldSlots (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b c : I)
    (E : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n) ↪
      GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) N)) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree τ (setLength l b n) s c) (setLength l b n c)) ↪
      GlobalSlots (StationaryGramSource.degree (retainedDegree τ (setLength l b N) s c) (setLength l b N c)):=
  (actualCopySlots τ (setLength l b n) s c).toEmbedding.trans
    ((actualRetainedOldSlots τ l s b E).trans (actualCopySlots τ (setLength l b N) s c).symm.toEmbedding)

 omit [Fintype I] in
 theorem otherCopyOldSlots_actual (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b c : I)
    (E : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n) ↪
      GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) N))
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ (setLength l b n) s c) (setLength l b n c))) :
    actualCopySlots τ (setLength l b N) s c (otherCopyOldSlots τ l s b c E z)=
      actualRetainedOldSlots τ l s b E (actualCopySlots τ (setLength l b n) s c z):=
  (actualCopySlots τ (setLength l b N) s c).apply_symm_apply _

 omit [Fintype I] in
 theorem otherCopyOldSlots_mate (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b c : I)
    (E : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n) ↪
      GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) N))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (Q : StationaryGramSource.RawPairing (retainedDegree τ l s b) N) (hm : ∀z,Q.val (E z)=E (P.val z))
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ (setLength l b n) s c) (setLength l b n c))) :
    (((actualCopyRawEquiv τ (setLength l b N) s c).symm (rawPairingEquiv τ l s b N Q)).val (otherCopyOldSlots τ l s b c E z))=
      otherCopyOldSlots τ l s b c E
        (((actualCopyRawEquiv τ (setLength l b n) s c).symm (rawPairingEquiv τ l s b n P)).val z):=by
  apply (actualCopySlots τ (setLength l b N) s c).injective
  exact (actualCopyRaw_mate τ (setLength l b N) s c (rawPairingEquiv τ l s b N Q) _).symm.trans
    ((congrArg (rawPairingEquiv τ l s b N Q).val (otherCopyOldSlots_actual τ l s b c E z)).trans
      ((actualRetainedOldSlots_mate τ l s b E P Q hm _).trans
        ((congrArg (actualRetainedOldSlots τ l s b E) (actualCopyRaw_mate τ (setLength l b n) s c _ z)).trans
          (otherCopyOldSlots_actual τ l s b c E _).symm)))

 omit [Fintype I] in
 theorem otherCopyLengthEq (l : I → ℕ) (b c : I) (n N : ℕ) (hc : c≠b) :
    setLength l b n c=setLength l b N c:=
  (setLength_other l b c n hc).trans (setLength_other l b c N hc).symm

noncomputable def otherCopySite (l : I → ℕ) (b c : I) (n N : ℕ) (hc : c≠b)
    (J : Site (setLength l b n c)) : Site (setLength l b N c):=
  siteLengthCast (otherCopyLengthEq l b c n N hc) J

private theorem copySiteLengthCast_length {a b : ℕ} (h : a=b) (J : Site a) :
    (siteLengthCast h J).length=J.length:=by cases h;rfl

 omit [Fintype I] in
 theorem otherCopySite_length (l : I → ℕ) (b c : I) (n N : ℕ) (hc : c≠b)
    (J : Site (setLength l b n c)) : (otherCopySite l b c n N hc J).length=J.length:=
  copySiteLengthCast_length (otherCopyLengthEq l b c n N hc) J

 omit [Fintype I] in
 theorem otherCopySite_start (l : I → ℕ) (b c : I) (n N : ℕ) (hc : c≠b)
    (J : Site (setLength l b n c)) : (otherCopySite l b c n N hc J).start=J.start:=siteLengthCast_start _ J

 omit [Fintype I] in
 theorem otherCopyOldSlots_interval (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b c : I) (hc : c≠b)
    (E : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n) ↪
      GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) N))
    (hE : ∀(f : RetainedFactor τ l b) (a : Fin (retainedDegree τ l s b f)),E ⟨.inl f,a⟩=⟨.inl f,a⟩)
    (J : Site (setLength l b n c)) (z : GramWickSlot (otherCopySite l b c n N hc J).length) :
    slot (retainedDegree τ (setLength l b N) s c) (otherCopySite l b c n N hc J) z=
      otherCopyOldSlots τ l s b c E
        (slot (retainedDegree τ (setLength l b n) s c) J (gramWickSlotLengthCast (otherCopySite_length l b c n N hc J) z)):=by
  apply (actualCopySlots τ (setLength l b N) s c).injective
  rw [actualCopySlots_interval,otherCopyOldSlots_actual,actualCopySlots_interval]
  let w:=gramWickSlotLengthCast (otherCopySite_length l b c n N hc J) z
  let e : Fin (l c):=⟨(edge J w.1.1).val,by
    have h:=(edge J w.1.1).isLt
    simpa only [setLength_other l b c n hc] using h⟩
  have hRet:=actualRetainedOldSlots_gram_other τ l s b c hc E hE e w.1.2
  have hlow : (⟨e.val,by simpa only [setLength_other l b c n hc] using e.isLt⟩ : Fin (setLength l b n c))=edge J w.1.1:=Fin.ext rfl
  have he : edge (otherCopySite l b c n N hc J) z.1.1=
      (⟨e.val,by simpa only [setLength_other l b c N hc] using e.isLt⟩ : Fin (setLength l b N c)):=by
    apply Fin.ext
    change (otherCopySite l b c n N hc J).start+z.1.1.val=J.start+w.1.1.val
    rw [otherCopySite_start]
    exact congrArg (fun a : ℕ=>J.start+a) (gramWickSlotLengthCast_edge_val (otherCopySite_length l b c n N hc J) z).symm
  have hu : z.1.2=w.1.2:=(gramWickSlotLengthCast_port (otherCopySite_length l b c n N hc J) z).symm
  exact (congrArg₂ (actualGramSlot τ (setLength l b N) s c) he hu).trans
    (hRet.symm.trans (congrArg (fun a=>actualRetainedOldSlots τ l s b E (actualGramSlot τ (setLength l b n) s c a w.1.2)) hlow))

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `other_transport` -/

section

/-! Exact other-copy leading interval and no-leading transport under the
actual stationary graft and its complete independent native array. The
slot/source/mate laws in the proofs are computed, not hypotheses of the
public graph theorems. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite StationaryGramSource.LeadingInterval
open VerticalRootPairGramWick.FreeInterval (IndependentLeadingGapArray)
variable {I : Type} [Fintype I] {n t : ℕ}

private theorem sourceCircle_rawLengthCast_iff {F C : Type} {n N : ℕ}
    (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (h : n=N)
    (P : StationaryGramSource.RawPairing dgr n) (x y : C) :
    (StationaryGramSource.circleSetoid dgr fc N V (rawLengthCast dgr h P)).r (.inl x) (.inl y) ↔
      (StationaryGramSource.circleSetoid dgr fc n V P).r (.inl x) (.inl y):=by cases h;rfl

private theorem sourceCircle_rawInsert_iff {F C : Type} {n t : ℕ}
    (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (p : Fin (n+1)) (Q : GramRawPairing t)
    (P : StationaryGramSource.RawPairing dgr n) (x y : C) :
    (StationaryGramSource.circleSetoid dgr fc (n+t) V (StationaryGramSource.rawInsert dgr p Q P)).r (.inl x) (.inl y) ↔
      (StationaryGramSource.circleSetoid dgr fc n V P).r (.inl x) (.inl y):=by
  constructor
  · intro h
    have hh:=StationaryGramSource.circleSetoid_le_label dgr fc V p Q P h
    have hx:=StationaryGramSource.quotientCircleLabel_old dgr fc V p Q P (.inl x)
    have hy:=StationaryGramSource.quotientCircleLabel_old dgr fc V p Q P (.inl y)
    rw [StationaryGramSource.circleEquiv_source] at hx hy
    change StationaryGramSource.quotientCircleLabel dgr fc V p Q P (.inl x)=
      StationaryGramSource.quotientCircleLabel dgr fc V p Q P (.inl y) at hh
    rw [hx,hy] at hh
    exact Quotient.exact (Sum.inl.inj hh)
  · intro h
    have hh:=StationaryGramSource.circleSetoid_old_lift dgr fc V p Q P h
    change (StationaryGramSource.circleSetoid dgr fc (n+t) V (StationaryGramSource.rawInsert dgr p Q P)).r
      (StationaryGramSource.circleEquiv (t:=t) p (.inl (.inl x)))
      (StationaryGramSource.circleEquiv (t:=t) p (.inl (.inl y))) at hh
    simpa only [StationaryGramSource.circleEquiv_source] using hh

private theorem sourceCircle_leadingRawGraft_iff {F C : Type}
    (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (n : ℕ) (p : Fin (n+1))
    (t : ℕ) (Q : GramRootedLeadingWord t) (P : StationaryGramSource.RawPairing dgr n) (x y : C) :
    (StationaryGramSource.circleSetoid dgr fc (n+t) V (leadingRawGraft dgr n p t Q P)).r (.inl x) (.inl y) ↔
      (StationaryGramSource.circleSetoid dgr fc n V P).r (.inl x) (.inl y):=by
  cases t with
  | zero=>exact sourceCircle_rawLengthCast_iff dgr fc V (Nat.add_zero n).symm P x y
  | succ t=>exact sourceCircle_rawInsert_iff dgr fc V p (gramMinimalConfigurationRaw Q.val) P x y

private theorem sourceCircle_nativeArray_iff {F C : Type}
    (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (g total n : ℕ) (hg : g ≤ n+1)
    (A : IndependentLeadingGapArray g total) (P : StationaryGramSource.RawPairing dgr n) (x y : C) :
    (StationaryGramSource.circleSetoid dgr fc (n+total) V (leadingRawGapArrayInsert dgr g total n hg A P)).r (.inl x) (.inl y) ↔
      (StationaryGramSource.circleSetoid dgr fc n V P).r (.inl x) (.inl y):=by
  induction g generalizing total n with
  | zero=>
    cases total with
    | zero=>exact sourceCircle_rawLengthCast_iff dgr fc V (Nat.add_zero n).symm P x y
    | succ total=>exact Empty.elim A
  | succ g ih=>
    let p : Fin (n+1):=⟨g,by omega⟩
    let Q:=leadingRawGraft dgr n p A.1.val A.2.1 P
    let hg' : g ≤ n+A.1.val+1:=by omega
    let R:=leadingRawGapArrayInsert dgr g (total-A.1.val) (n+A.1.val) hg' A.2.2 Q
    let h:=length_comp n total A.1.val (by have h:=A.1.isLt;omega)
    exact (sourceCircle_rawLengthCast_iff dgr fc V h R x y).trans
      ((ih (total-A.1.val) (n+A.1.val) hg' A.2.2 Q).trans
        (sourceCircle_leadingRawGraft_iff dgr fc V n p A.1.val A.2.1 P x y))

private def physicalCopyProper (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (c : I) : Prop:=
  ∀e : Fin (l c),¬(circleSetoid τ l s P).r (.inr (.inl ⟨c,(e,0)⟩)) (.inr (.inl ⟨c,(e,1)⟩))

omit [Fintype I] in
private theorem physicalCopyProper_length_iff (τ : I → FramedShape) (s : I → Fin 2)
    {l L : I → ℕ} (h : l=L) (P : RawPairing τ l s) (c : I) :
    physicalCopyProper τ L s (actualRawLengthEquiv τ s h P) c ↔ physicalCopyProper τ l s P c:=by cases h;rfl

omit [Fintype I] in
private theorem chart_physicalCopyProper_iff (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    GramProper (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P ↔
      physicalCopyProper τ (setLength l b n) s (rawPairingEquiv τ l s b n P) b:=by
  constructor
  · intro hp e he
    let f : Fin n:=⟨e.val,by simpa only [setLength_same] using e.isLt⟩
    apply hp f
    exact (circleSetoid_chart_iff τ l s b n P (.inr (f,0)) (.inr (f,1))).mpr he
  · intro hp e he
    let f : Fin (setLength l b n b):=⟨e.val,by simpa only [setLength_same] using e.isLt⟩
    apply hp f
    exact (circleSetoid_chart_iff τ l s b n P (.inr (e,0)) (.inr (e,1))).mp he

omit [Fintype I] in
private theorem actualCopyProper_physical_iff (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (c : I) : ActualCopyProper τ l s P c ↔ physicalCopyProper τ l s P c:=by
  let E:=actualCopyRawEquiv τ l s c
  let Q:=E.symm P
  have h:=(chart_physicalCopyProper_iff τ l s c (l c) Q).trans
    (physicalCopyProper_length_iff τ s (setLength_restore l c) (rawPairingEquiv τ l s c (l c) Q) c).symm
  have he : physicalCopyProper τ l s (E Q) c ↔ physicalCopyProper τ l s P c:=
    iff_of_eq (congrArg (fun R : RawPairing τ l s=>physicalCopyProper τ l s R c) (E.apply_symm_apply P))
  exact h.trans he

omit [Fintype I] in
private theorem physicalCopyProper_retained_iff (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b c : I) (hc : c≠b) (n : ℕ) (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    physicalCopyProper τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c ↔
      ∀e : Fin (l c),¬(StationaryGramSource.circleSetoid (retainedDegree τ l s b) (retainedFactorCircle τ l b) n ⊥ P).r
        (.inl (.inr (.inl ⟨⟨c,hc⟩,(e,0)⟩))) (.inl (.inr (.inl ⟨⟨c,hc⟩,(e,1)⟩))):=by
  constructor
  · intro hp e he
    let f : Fin (setLength l b n c):=⟨e.val,by simpa only [setLength_other l b c n hc] using e.isLt⟩
    apply hp f
    exact (circleSetoid_chart_iff τ l s b n P (.inl (.inr (.inl ⟨⟨c,hc⟩,(e,0)⟩)))
      (.inl (.inr (.inl ⟨⟨c,hc⟩,(e,1)⟩)))).mp he
  · intro hp e he
    let f : Fin (l c):=⟨e.val,by simpa only [setLength_other l b c n hc] using e.isLt⟩
    apply hp f
    exact (circleSetoid_chart_iff τ l s b n P (.inl (.inr (.inl ⟨⟨c,hc⟩,(f,0)⟩)))
      (.inl (.inr (.inl ⟨⟨c,hc⟩,(f,1)⟩)))).mpr he

 omit [Fintype I] in
 theorem nativeArrayRaw_other_proper_iff (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b c : I) (hc : c≠b) (g total n : ℕ) (hg : g ≤ n+1) (A : IndependentLeadingGapArray g total)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    ActualCopyProper τ (setLength l b (n+total)) s
      (rawPairingEquiv τ l s b (n+total) (leadingRawGapArrayInsert (retainedDegree τ l s b) g total n hg A P)) c ↔
      ActualCopyProper τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c:=by
  let Q:=leadingRawGapArrayInsert (retainedDegree τ l s b) g total n hg A P
  have hup:=(actualCopyProper_physical_iff τ (setLength l b (n+total)) s (rawPairingEquiv τ l s b (n+total) Q) c).trans
    (physicalCopyProper_retained_iff τ l s b c hc (n+total) Q)
  have hlo:=(actualCopyProper_physical_iff τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c).trans
    (physicalCopyProper_retained_iff τ l s b c hc n P)
  apply hup.trans
  apply Iff.trans _ hlo.symm
  apply forall_congr'
  intro e
  exact not_congr (sourceCircle_nativeArray_iff (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥
    g total n hg A P (.inr (.inl ⟨⟨c,hc⟩,(e,0)⟩)) (.inr (.inl ⟨⟨c,hc⟩,(e,1)⟩)))

private theorem embedded_closed_iff {F G : Type} {n N : ℕ}
    (dgr : F → ℕ) (dgr' : G → ℕ) (I : Site n) (J : Site N)
    (P : StationaryGramSource.RawPairing dgr n) (Q : StationaryGramSource.RawPairing dgr' N)
    (H : GlobalSlots (StationaryGramSource.degree dgr n) ↪GlobalSlots (StationaryGramSource.degree dgr' N))
    (E : GramWickSlot J.length≃GramWickSlot I.length)
    (hslot : ∀z,slot dgr' J z=H (slot dgr I (E z))) (hm : ∀z,Q.val (H z)=H (P.val z)) :
    Closed dgr' J Q ↔ Closed dgr I P:=by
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

private theorem embedded_raw {F G : Type} {n N : ℕ}
    (dgr : F → ℕ) (dgr' : G → ℕ) (I : Site n) (J : Site N)
    (P : StationaryGramSource.RawPairing dgr n) (Q : StationaryGramSource.RawPairing dgr' N)
    (H : GlobalSlots (StationaryGramSource.degree dgr n) ↪GlobalSlots (StationaryGramSource.degree dgr' N))
    (hL : J.length=I.length)
    (hslot : ∀z,slot dgr' J z=H (slot dgr I (gramWickSlotLengthCast hL z)))
    (hm : ∀z,Q.val (H z)=H (P.val z)) (hc : Closed dgr I P) (hc' : Closed dgr' J Q) :
    gramRawLengthCast hL (raw dgr' J Q hc')=raw dgr I P hc:=by
  let E:=gramWickSlotLengthCast hL
  apply Wick.Pairing.ext
  intro z
  obtain ⟨w,rfl⟩:=E.surjective z
  have hh:=raw_original dgr' J Q hc' w
  rw [hslot,hslot,hm] at hh
  have he:=H.injective hh
  rw [gramRawLengthCast_mate]
  exact slot_injective dgr I (he.trans (raw_original dgr I P hc (E w)).symm)

theorem embedded_leading_iff {F G C D : Type} {n N : ℕ}
    (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (dgr' : G → ℕ) (fc' : G → D) (V' : Setoid D)
    (I : Site n) (J : Site N) (P : StationaryGramSource.RawPairing dgr n) (Q : StationaryGramSource.RawPairing dgr' N)
    (H : GlobalSlots (StationaryGramSource.degree dgr n) ↪GlobalSlots (StationaryGramSource.degree dgr' N))
    (hL : J.length=I.length)
    (hslot : ∀z,slot dgr' J z=H (slot dgr I (gramWickSlotLengthCast hL z)))
    (hm : ∀z,Q.val (H z)=H (P.val z)) (hp : GramProper dgr fc V P) (hp' : GramProper dgr' fc' V' Q) :
    Leading dgr' fc' V' J Q hp' ↔ Leading dgr fc V I P hp:=by
  have hc:=embedded_closed_iff dgr dgr' I J P Q H (gramWickSlotLengthCast hL) hslot hm
  have hd (h : Closed dgr I P) (h' : Closed dgr' J Q) :
      gramDimensionDeficit (pattern dgr' fc' V' J Q hp' h')=gramDimensionDeficit (pattern dgr fc V I P hp h):=by
    have hr : HEq (raw dgr' J Q h') (raw dgr I P h):=
      (gramRawLengthCast_heq hL _).trans (heq_of_eq (embedded_raw dgr dgr' I J P Q H hL hslot hm h h'))
    exact gramDimensionDeficit_eq_of_minimal_raw_heq
      (pattern dgr' fc' V' J Q hp' h') (pattern dgr fc V I P hp h)
      (pairing dgr' fc' V' J Q hp' h') (pairing dgr fc V I P hp h)
      (minimal dgr' fc' V' J Q hp' h') (minimal dgr fc V I P hp h) hL hr
  constructor
  · rintro ⟨h',hδ⟩
    exact ⟨hc.mp h',(hd (hc.mp h') h').symm.trans hδ⟩
  · rintro ⟨h,hδ⟩
    exact ⟨hc.mpr h,(hd h (hc.mpr h)).trans hδ⟩

 omit [Fintype I] in
 theorem graftRaw_other_leading_iff (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b c : I) (hc : c≠b) (p : Fin (n+1)) (Q : GramRawPairing t)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (hp : ActualCopyProper τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c)
    (hp' : ActualCopyProper τ (setLength l b (n+t)) s (graftRaw τ l s b p Q P) c)
    (J : Site (setLength l b n c)) :
    ActualCopyLeading τ (setLength l b (n+t)) s (graftRaw τ l s b p Q P) c hp'
      (otherCopySite l b c n (n+t) hc J) ↔
      ActualCopyLeading τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c hp J:=by
  let E : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n) ↪
      GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) (n+t)):=
    Function.Embedding.inl.trans (StationaryGramSource.slotEquiv (t:=t) (retainedDegree τ l s b) p).toEmbedding
  have hE (f : RetainedFactor τ l b) (a : Fin (retainedDegree τ l s b f)) : E ⟨.inl f,a⟩=⟨.inl f,a⟩:=
    StationaryGramSource.slotEquiv_source (t:=t) (retainedDegree τ l s b) p f a
  exact embedded_leading_iff _ _ _ _ _ _ J (otherCopySite l b c n (n+t) hc J) _ _
    (otherCopyOldSlots τ l s b c E) (otherCopySite_length l b c n (n+t) hc J)
    (otherCopyOldSlots_interval τ l s b c hc E hE J)
    (otherCopyOldSlots_mate τ l s b c E P (StationaryGramSource.rawInsert (retainedDegree τ l s b) p Q P)
      (StationaryGramSource.rawInsert_old (retainedDegree τ l s b) p Q P)) hp hp'

 omit [Fintype I] in
 theorem nativeArrayRaw_other_leading_iff (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b c : I) (hc : c≠b) (g total n : ℕ) (hg : g ≤ n+1) (A : IndependentLeadingGapArray g total)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (hp : ActualCopyProper τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c)
    (hp' : ActualCopyProper τ (setLength l b (n+total)) s
      (rawPairingEquiv τ l s b (n+total) (leadingRawGapArrayInsert (retainedDegree τ l s b) g total n hg A P)) c)
    (J : Site (setLength l b n c)) :
    ActualCopyLeading τ (setLength l b (n+total)) s
      (rawPairingEquiv τ l s b (n+total) (leadingRawGapArrayInsert (retainedDegree τ l s b) g total n hg A P)) c hp'
      (otherCopySite l b c n (n+total) hc J) ↔
      ActualCopyLeading τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c hp J:=by
  let E:=leadingArrayOldSlots (retainedDegree τ l s b) g total n hg A
  have hE (f : RetainedFactor τ l b) (a : Fin (retainedDegree τ l s b f)) : E ⟨.inl f,a⟩=⟨.inl f,a⟩:=
    leadingArrayOldSlots_source (retainedDegree τ l s b) g total n hg A f a
  let Q:=leadingRawGapArrayInsert (retainedDegree τ l s b) g total n hg A P
  exact embedded_leading_iff _ _ _ _ _ _ J (otherCopySite l b c n (n+total) hc J) _ _
    (otherCopyOldSlots τ l s b c E) (otherCopySite_length l b c n (n+total) hc J)
    (otherCopyOldSlots_interval τ l s b c hc E hE J)
    (otherCopyOldSlots_mate τ l s b c E P Q (leadingRawGapArrayInsert_old_mate (retainedDegree τ l s b) g total n hg A P)) hp hp'

 omit [Fintype I] in
 theorem nativeArrayRaw_other_noLeading_iff (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b c : I) (hc : c≠b) (g total n : ℕ) (hg : g ≤ n+1) (A : IndependentLeadingGapArray g total)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (hp : ActualCopyProper τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c)
    (hp' : ActualCopyProper τ (setLength l b (n+total)) s
      (rawPairingEquiv τ l s b (n+total) (leadingRawGapArrayInsert (retainedDegree τ l s b) g total n hg A P)) c) :
    ActualCopyNoLeading τ (setLength l b (n+total)) s
      (rawPairingEquiv τ l s b (n+total) (leadingRawGapArrayInsert (retainedDegree τ l s b) g total n hg A P)) c hp' ↔
      ActualCopyNoLeading τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c hp:=by
  constructor
  · intro hno J hJ
    exact hno (otherCopySite l b c n (n+total) hc J)
      ((nativeArrayRaw_other_leading_iff τ l s b c hc g total n hg A P hp hp' J).mpr hJ)
  · intro hno K hK
    let h:=otherCopyLengthEq l b c n (n+total) hc
    let J:=siteLengthCast h.symm K
    have he : otherCopySite l b c n (n+total) hc J=K:=siteLengthCast_apply_symm h K
    have hJ:=(nativeArrayRaw_other_leading_iff τ l s b c hc g total n hg A P hp hp' J).mp (he.symm ▸ hK)
    exact hno J hJ

abbrev ActualCopyNoLeadingRaw (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (c : I) : Prop:=∀hp : ActualCopyProper τ l s P c,ActualCopyNoLeading τ l s P c hp

 omit [Fintype I] in
 theorem nativeArrayRaw_other_noLeadingRaw_iff (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b c : I) (hc : c≠b) (g total n : ℕ) (hg : g ≤ n+1) (A : IndependentLeadingGapArray g total)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    ActualCopyNoLeadingRaw τ (setLength l b (n+total)) s
      (rawPairingEquiv τ l s b (n+total) (leadingRawGapArrayInsert (retainedDegree τ l s b) g total n hg A P)) c ↔
      ActualCopyNoLeadingRaw τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c:=by
  constructor
  · intro h hp
    let hp':=(nativeArrayRaw_other_proper_iff τ l s b c hc g total n hg A P).mpr hp
    exact (nativeArrayRaw_other_noLeading_iff τ l s b c hc g total n hg A P hp hp').mp (h hp')
  · intro h hp'
    let hp:=(nativeArrayRaw_other_proper_iff τ l s b c hc g total n hg A P).mp hp'
    exact (nativeArrayRaw_other_noLeading_iff τ l s b c hc g total n hg A P hp hp').mpr (h hp)

 omit [Fintype I] in
 theorem actualCopyProper_selected_iff (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (n : ℕ) (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    ActualCopyProper τ (setLength l b n) s (rawPairingEquiv τ l s b n P) b ↔
      GramProper (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P:=
  (actualCopyProper_physical_iff τ (setLength l b n) s (rawPairingEquiv τ l s b n P) b).trans
    (chart_physicalCopyProper_iff τ l s b n P).symm

omit [Fintype I] in
private theorem selectedSlot_gram (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (n : ℕ) (e : Fin n) (u : Fin 4) :
    slotEquiv τ l s b n (StationaryGramSource.LeadingInterval.gramSlot (retainedDegree τ l s b) e u)=
      actualGramSlot τ (setLength l b n) s b ⟨e.val,by simpa only [setLength_same] using e.isLt⟩ u:=by
  apply Sigma.ext
  · rfl
  · rfl

private noncomputable def selectedCopySlots (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I) (n : ℕ) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n) ↪
      GlobalSlots (StationaryGramSource.degree (retainedDegree τ (setLength l b n) s b) (setLength l b n b)):=
  (slotEquiv τ l s b n).toEmbedding.trans (actualCopySlots τ (setLength l b n) s b).symm.toEmbedding

omit [Fintype I] in
private theorem selectedCopySlots_actual (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I) (n : ℕ)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n)) :
    actualCopySlots τ (setLength l b n) s b (selectedCopySlots τ l s b n z)=slotEquiv τ l s b n z:=
  (actualCopySlots τ (setLength l b n) s b).apply_symm_apply _

omit [Fintype I] in
private theorem selectedCopySlots_mate (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n)) :
    (((actualCopyRawEquiv τ (setLength l b n) s b).symm (rawPairingEquiv τ l s b n P)).val (selectedCopySlots τ l s b n z))=
      selectedCopySlots τ l s b n (P.val z):=by
  apply (actualCopySlots τ (setLength l b n) s b).injective
  exact (actualCopyRaw_mate τ (setLength l b n) s b (rawPairingEquiv τ l s b n P) _).symm.trans
    ((congrArg (rawPairingEquiv τ l s b n P).val (selectedCopySlots_actual τ l s b n z)).trans
      ((rawPairingEquiv_mate τ l s b n P z).trans (selectedCopySlots_actual τ l s b n (P.val z)).symm))

private theorem selectedSiteCast_length {a z : ℕ} (h : a=z) (J : Site a) :
    (siteLengthCast h J).length=J.length:=by cases h;rfl

omit [Fintype I] in
private theorem selectedSite_length (l : I → ℕ) (b : I) (n : ℕ) (J : Site n) :
    (siteLengthCast (setLength_same l b n).symm J).length=J.length:=by
  exact selectedSiteCast_length (setLength_same l b n).symm J

omit [Fintype I] in
private theorem selectedCopySlots_interval (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (n : ℕ) (J : Site n)
    (z : GramWickSlot (siteLengthCast (setLength_same l b n).symm J).length) :
    slot (retainedDegree τ (setLength l b n) s b) (siteLengthCast (setLength_same l b n).symm J) z=
      selectedCopySlots τ l s b n
        (slot (retainedDegree τ l s b) J (gramWickSlotLengthCast (selectedSite_length l b n J) z)):=by
  apply (actualCopySlots τ (setLength l b n) s b).injective
  rw [actualCopySlots_interval,selectedCopySlots_actual]
  let w:=gramWickSlotLengthCast (selectedSite_length l b n J) z
  have hl:=selectedSlot_gram τ l s b n (edge J w.1.1) w.1.2
  have he : edge (siteLengthCast (setLength_same l b n).symm J) z.1.1=
      (⟨(edge J w.1.1).val,by simpa only [setLength_same] using (edge J w.1.1).isLt⟩ : Fin (setLength l b n b)):=by
    apply Fin.ext
    change (siteLengthCast (setLength_same l b n).symm J).start+z.1.1.val=J.start+w.1.1.val
    rw [siteLengthCast_start]
    exact congrArg (fun a : ℕ=>J.start+a) (gramWickSlotLengthCast_edge_val (selectedSite_length l b n J) z).symm
  have hu : z.1.2=w.1.2:=(gramWickSlotLengthCast_port (selectedSite_length l b n J) z).symm
  exact (congrArg₂ (actualGramSlot τ (setLength l b n) s b) he hu).trans hl.symm

 omit [Fintype I] in
 theorem actualCopyLeading_selected_iff (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (n : ℕ) (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (hp : GramProper (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P)
    (hp' : ActualCopyProper τ (setLength l b n) s (rawPairingEquiv τ l s b n P) b) (J : Site n) :
    ActualCopyLeading τ (setLength l b n) s (rawPairingEquiv τ l s b n P) b hp'
      (siteLengthCast (setLength_same l b n).symm J) ↔Leading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ J P hp:=
  embedded_leading_iff _ _ _ _ _ _ J _ P _ (selectedCopySlots τ l s b n)
    (selectedSite_length l b n J) (selectedCopySlots_interval τ l s b n J)
    (selectedCopySlots_mate τ l s b n P) hp hp'

 omit [Fintype I] in
 theorem actualCopyNoLeadingRaw_selected_iff (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (n : ℕ) (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    ActualCopyNoLeadingRaw τ (setLength l b n) s (rawPairingEquiv τ l s b n P) b ↔
      ∀hp : GramProper (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P,
        NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P hp:=by
  constructor
  · intro h hp J hJ
    let hp':=(actualCopyProper_selected_iff τ l s b n P).mpr hp
    exact h hp' (siteLengthCast (setLength_same l b n).symm J)
      ((actualCopyLeading_selected_iff τ l s b n P hp hp' J).mpr hJ)
  · intro h hp' K hK
    let hp:=(actualCopyProper_selected_iff τ l s b n P).mp hp'
    let J:=siteLengthCast (setLength_same l b n) K
    have he : siteLengthCast (setLength_same l b n).symm J=K:=siteLengthCast_apply_symm _ K
    exact h hp J ((actualCopyLeading_selected_iff τ l s b n P hp hp' J).mp (he.symm ▸ hK))

 omit [Fintype I] in
 theorem actualCopyNoLeadingRaw_stationaryLengthCast (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b c : I) {n N : ℕ} (h : n=N) (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    ActualCopyNoLeadingRaw τ (setLength l b N) s
      (rawPairingEquiv τ l s b N (rawLengthCast (retainedDegree τ l s b) h P)) c ↔
      ActualCopyNoLeadingRaw τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c:=by cases h;rfl

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
