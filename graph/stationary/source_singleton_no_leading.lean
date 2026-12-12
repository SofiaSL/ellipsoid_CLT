import graph.stationary.source_singleton_containing_slots

/-!
# Source singleton no leading

This module collects the following parts, each in its own section:

- `source_singleton_containing_leading`: Containing closed intervals are genuine ordered fresh insertions. Their true generated minima have exactly the same deficit; this is proved from original mates and the checked cyclic fresh constructio
- `source_terminal_singleton_no_leading`: Exact terminal NoLeading reflection. The new last edge cannot belong  to a closed Gram interval: its incoming mate is an original stationary  boundary factor. All remaining intervals retain their lite
- `source_singleton_closed_compression`: Closed original Gram intervals contain both halves of a singleton subdivision or neither. Literal compression is therefore positive and exhausts every closed interval, including intervals at either bo
- `source_singleton_no_leading`: Genuine NoLeading equivalence for every internal singleton strip step. The reverse parser derives both-half inclusion from actual mates; the containing local word is the checked ordered fresh construc
-/

/-! ## `source_singleton_containing_leading` -/

section

/-! Containing closed intervals are genuine ordered fresh insertions.
Their true generated minima have exactly the same deficit; this is
proved from original mates and the checked cyclic fresh construction. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
variable {F C : Type} {n k : ℕ}

 theorem singletonAround_closed_iff (r : F → ℕ) (I : Site n) (e : Fin n)
    (hl : I.start ≤ e.val) (hr : e.val < I.stop) (hL : I.length=k+1)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) :
    Closed r (aroundGraftSite (t:=1) I) (singletonRawInsert r e π P) ↔ Closed r I P := by
  let E := singletonAroundSlotEquiv I e hl hr hL π
  let G := singletonSlotEquiv r e π
  constructor
  · intro h z
    obtain ⟨v,hv⟩ := h (E (.inl z))
    obtain ⟨x,rfl⟩ := E.surjective v
    rw [singletonAroundSlot_old,singletonRawInsert_old] at hv
    cases x with
    | inl w =>
      rw [singletonAroundSlot_old] at hv
      exact ⟨w,Sum.inl.inj (G.injective hv)⟩
    | inr w =>
      rw [singletonAroundSlot_new] at hv
      have hh := G.injective hv
      cases hh
  · intro h z
    obtain ⟨x,rfl⟩ := E.surjective z
    cases x with
    | inl z =>
      obtain ⟨w,hw⟩ := h z
      refine ⟨E (.inl w),?_⟩
      rw [singletonAroundSlot_old,singletonAroundSlot_old,singletonRawInsert_old,hw]
    | inr z =>
      refine ⟨E (.inr (gramOneLoopRawPairing.val z)),?_⟩
      rw [singletonAroundSlot_new,singletonAroundSlot_new,singletonRawInsert_new]

private theorem singletonCast_symm {L N : ℕ} (h : L=N) :
    (gramWickSlotLengthCast h).symm=gramWickSlotLengthCast h.symm := by
  cases h
  rfl

private theorem singletonCast_unmap_mate {L N : ℕ} (h : L=N) (Q : GramRawPairing L)
    (z : GramWickSlot N) :
    gramWickSlotLengthCast h.symm ((gramRawLengthCast h Q).val z)=
      Q.val (gramWickSlotLengthCast h.symm z) := by
  cases h
  rfl

 theorem singletonAround_raw (r : F → ℕ) (I : Site n) (e : Fin n)
    (hl : I.start ≤ e.val) (hr : e.val < I.stop) (hL : I.length=k+1)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (h : Closed r I P)
    (h' : Closed r (aroundGraftSite (t:=1) I) (singletonRawInsert r e π P)) :
    gramRawLengthCast (singletonAround_length I hL)
      (raw r (aroundGraftSite (t:=1) I) (singletonRawInsert r e π P) h')=
      gramOrderedFreshRawInsert (singletonAroundEdge I e hl hr hL) π (gramRawLengthCast hL (raw r I P h)) := by
  let A := gramWickSlotLengthCast hL
  let J := aroundGraftSite (t:=1) I
  let B := gramWickSlotLengthCast (singletonAround_length I hL).symm
  let G := singletonSlotEquiv r e π
  let E := gramOrderedFreshSlotEquiv (singletonAroundEdge I e hl hr hL) π
  let H : GramWickSlot (k+2) → GlobalSlots (degree r (n+1)) := fun z=>slot r J (B z)
  have hH : Function.Injective H := (slot_injective r J).comp B.injective
  have hHo (z : GramWickSlot (k+1)) : H (E (.inl z))=G (.inl (slot r I (A.symm z))) := by
    have hh := singletonAroundSlot_old r I e hl hr hL π (A.symm z)
    change H (E (.inl (A (A.symm z))))=_ at hh
    simpa only [A.apply_symm_apply] using hh
  have hHn (z : GramWickSlot 1) : H (E (.inr z))=G (.inr z) :=
    singletonAroundSlot_new r I e hl hr hL π z
  have hmate (z : GramWickSlot (k+2)) :
      H ((gramRawLengthCast (singletonAround_length I hL) (raw r J _ h')).val z)=
        (singletonRawInsert r e π P).val (H z) := by
    dsimp only [H,B]
    rw [singletonCast_unmap_mate]
    exact raw_original r J _ h' _
  apply Wick.Pairing.ext
  intro z
  obtain ⟨z,rfl⟩ := E.surjective z
  apply hH
  cases z with
  | inl z =>
    rw [hmate,hHo,singletonRawInsert_old,gramOrderedFreshRawInsert_old,hHo]
    have hh := gramRawLengthCast_mate hL (raw r I P h) (A.symm z)
    change (gramRawLengthCast hL (raw r I P h)).val (A (A.symm z))=A ((raw r I P h).val (A.symm z)) at hh
    rw [A.apply_symm_apply] at hh
    have hc := congrArg A.symm hh
    rw [A.symm_apply_apply] at hc
    rw [hc,raw_original]
  | inr z =>
    rw [hmate,hHn,singletonRawInsert_new,gramOrderedFreshRawInsert_new,hHn]

private theorem singletonConfigurationCast_deficit {L N : ℕ} (h : L=N)
    (Q : GramMinimalConfiguration L) :
    gramDimensionDeficit (gramMinimalConfigurationLengthEquiv h Q).1=gramDimensionDeficit Q.1 := by
  cases h
  rfl

 theorem singletonAround_deficit (r : F → ℕ) (fc : F → C) (U : Setoid C)
    (I : Site n) (e : Fin n) (hl : I.start ≤ e.val) (hr : e.val < I.stop) (hL : I.length=k+1)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (hp : GramProper r fc U P)
    (hp' : GramProper r fc U (singletonRawInsert r e π P)) (h : Closed r I P)
    (h' : Closed r (aroundGraftSite (t:=1) I) (singletonRawInsert r e π P)) :
    gramDimensionDeficit (pattern r fc U (aroundGraftSite (t:=1) I) _ hp' h')=
      gramDimensionDeficit (pattern r fc U I P hp h) := by
  let A := gramMinimalConfigurationLengthEquiv hL (localConfiguration r fc U I P hp h)
  let Z := gramOrderedFreshInsert (singletonAroundEdge I e hl hr hL) π A
  have he : gramRawLengthCast (singletonAround_length I hL)
      (raw r (aroundGraftSite (t:=1) I) (singletonRawInsert r e π P) h')=gramMinimalConfigurationRaw Z := by
    rw [singletonAround_raw r I e hl hr hL π P h h']
    change _=gramOrderedFreshRawInsert (singletonAroundEdge I e hl hr hL) π
      (gramMinimalConfigurationRaw (gramMinimalConfigurationLengthEquiv hL (localConfiguration r fc U I P hp h)))
    rw [gramMinimalConfigurationLengthEquiv_raw]
    rfl
  have hraw := (gramRawLengthCast_heq (singletonAround_length I hL) _).trans (heq_of_eq he)
  have hd := gramDimensionDeficit_eq_of_minimal_raw_heq
    (pattern r fc U (aroundGraftSite (t:=1) I) _ hp' h') Z.1
    (pairing r fc U (aroundGraftSite (t:=1) I) _ hp' h') Z.2.val
    (minimal r fc U (aroundGraftSite (t:=1) I) _ hp' h') Z.2.property
    (singletonAround_length I hL) hraw
  exact hd.trans ((gramOrderedFreshInsert_deficit _ π A).trans
    (singletonConfigurationCast_deficit hL (localConfiguration r fc U I P hp h)))

 theorem singletonAround_leading_iff (r : F → ℕ) (fc : F → C) (U : Setoid C)
    (I : Site n) (e : Fin n) (hl : I.start ≤ e.val) (hr : e.val < I.stop) (hL : I.length=k+1)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (hp : GramProper r fc U P)
    (hp' : GramProper r fc U (singletonRawInsert r e π P)) :
    Leading r fc U (aroundGraftSite (t:=1) I) (singletonRawInsert r e π P) hp' ↔ Leading r fc U I P hp := by
  have hc := singletonAround_closed_iff r I e hl hr hL π P
  constructor
  · rintro ⟨h',hd⟩
    exact ⟨hc.mp h',(singletonAround_deficit r fc U I e hl hr hL π P hp hp' (hc.mp h') h').symm.trans hd⟩
  · rintro ⟨h,hd⟩
    exact ⟨hc.mpr h,(singletonAround_deficit r fc U I e hl hr hL π P hp hp' h (hc.mpr h)).trans hd⟩
end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_terminal_singleton_no_leading` -/

section

/-! Exact terminal NoLeading reflection. The new last edge cannot belong
 to a closed Gram interval: its incoming mate is an original stationary
 boundary factor. All remaining intervals retain their literal endpoints. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval
variable {F C : Type} {n : ℕ}

 theorem terminalRawInsert_incoming (r : F → ℕ) (b : Fin 2 ↪ F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (u : Fin 2) :
    (terminalRawInsert r b hb π P).val (StationaryGramSource.gramSlot r (gramIncomingSlot (Fin.last n) u))=
      terminalBoundarySlot r b hb (n+1) (π.symm u) := by
  have h := congrArg (terminalRawInsert r b hb π P).val
    (terminalRawInsert_boundary r b hb π P (π.symm u))
  rw [(terminalRawInsert r b hb π P).property.1,Equiv.apply_symm_apply] at h
  exact h.symm

 theorem terminalClosed_stop_le (r : F → ℕ) (b : Fin 2 ↪ F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (J : Site (n+1))
    (h : Closed r J (terminalRawInsert r b hb π P)) : J.stop ≤ n := by
  by_contra hn
  have hs := J.2.property
  have ht := J.2.val.2.isLt
  change J.start < J.stop at hs
  change J.stop < n+2 at ht
  have heq : J.stop=n+1 := by omega
  let j : Fin J.length := ⟨n-J.start,by have hl:=start_add_length J;omega⟩
  have hj : edge J j=Fin.last n := by
    apply Fin.ext
    change J.start+(n-J.start)=n
    omega
  have hslot : slot r J (gramIncomingSlot j 0)=StationaryGramSource.gramSlot r (gramIncomingSlot (Fin.last n) 0) := by
    change StationaryGramSource.gramSlot r (gramFactorSlot (edge J j,(gramIncomingSlot j 0).1.2))=_
    rw [hj]
    rfl
  obtain ⟨w,hw⟩ := h (gramIncomingSlot j 0)
  rw [hslot,terminalRawInsert_incoming] at hw
  have hf := congrArg Sigma.fst hw
  change Sum.inr (edge J w.1.1,w.1.2)=Sum.inl (b (π.symm 0)) at hf
  cases hf

noncomputable def terminalCompressedSite (J : Site (n+1)) (h : J.stop ≤ n) : Site n :=
  ⟨(),⟨(⟨J.start,by change J.start < n+1;have hs:=J.2.property;change J.start < J.stop at hs;omega⟩,
    ⟨J.stop,by change J.stop < n+1;omega⟩),by change J.start < J.stop;exact J.2.property⟩⟩

 theorem terminalCompressedSite_retained (J : Site (n+1)) (h : J.stop ≤ n) :
    terminalRetainedSite (terminalCompressedSite J h)=J := by
  apply VerticalRootPairGramWick.FreeLinearInterval.site_ext
  · exact Subsingleton.elim _ _
  · rfl
  · rfl

 theorem terminalRawInsert_noLeading_iff (r : F → ℕ) (fc : F → C) (U : Setoid C)
    (b : Fin 2 ↪ F) (hb : ∀u,r (b u)=1) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (hp : GramProper r fc U P) (hp' : GramProper r fc U (terminalRawInsert r b hb π P)) :
    NoLeading r fc U (terminalRawInsert r b hb π P) hp' ↔ NoLeading r fc U P hp := by
  constructor
  · intro h I hI
    exact h (terminalRetainedSite I) ((terminalRetainedSite_leading_iff r fc U b hb π I P hp hp').mpr hI)
  · intro h J hJ
    let I := terminalCompressedSite J (terminalClosed_stop_le r b hb π P J hJ.1)
    have hI := terminalCompressedSite_retained J (terminalClosed_stop_le r b hb π P J hJ.1)
    apply h I
    apply (terminalRetainedSite_leading_iff r fc U b hb π I P hp hp').mp
    simpa only [I,hI] using hJ
end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_singleton_closed_compression` -/

section

/-! Closed original Gram intervals contain both halves of a singleton
subdivision or neither. Literal compression is therefore positive and
exhausts every closed interval, including intervals at either boundary. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval
variable {F : Type} {n : ℕ}

private theorem closed_gramMate_mem (r : F → ℕ) (J : Site n) (P : RawPairing r n)
    (h : Closed r J P) (j : Fin J.length) (u v : Fin 4) (e : Fin n)
    (he : P.val (slot r J (gramFactorSlot (j,u)))=StationaryGramSource.gramSlot r (gramFactorSlot (e,v))) :
    J.start ≤ e.val ∧ e.val < J.stop := by
  obtain ⟨w,hw⟩ := h (gramFactorSlot (j,u))
  rw [he] at hw
  have hf := Sum.inr.inj (congrArg Sigma.fst hw)
  have hv := congrArg (fun f : GramTraceFactor n=>f.1.val) hf
  change J.start+w.1.1.val=e.val at hv
  have hw := w.1.1.isLt
  have hl := start_add_length J
  omega

 theorem singletonClosed_split_edges_iff (r : F → ℕ) (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : RawPairing r n) (J : Site (n+1)) (h : Closed r J (singletonRawInsert r e π P)) :
    (J.start ≤ e.val ∧ e.val < J.stop) ↔ (J.start ≤ e.val+1 ∧ e.val+1 < J.stop) := by
  constructor
  · rintro ⟨hs,ht⟩
    let j : Fin J.length := ⟨e.val-J.start,by have hl:=start_add_length J;omega⟩
    have hj : edge J j=e.castSucc := by
      apply Fin.ext
      change J.start+(e.val-J.start)=e.val
      omega
    have hslot : slot r J (gramIncomingSlot j 0)=StationaryGramSource.gramSlot r (gramIncomingSlot e.castSucc 0) := by
      change StationaryGramSource.gramSlot r (gramFactorSlot (edge J j,(gramIncomingSlot j 0).1.2))=_
      rw [hj]
      rfl
    exact closed_gramMate_mem r J _ h j (gramIncomingSlot j 0).1.2 (gramOutgoingSlot e.succ (π 0)).1.2 e.succ
      (by
        change (singletonRawInsert r e π P).val (slot r J (gramIncomingSlot j 0))=
          StationaryGramSource.gramSlot r (gramOutgoingSlot e.succ (π 0))
        exact (congrArg (singletonRawInsert r e π P).val hslot).trans (singletonRawInsert_incoming r e π P 0))
  · rintro ⟨hs,ht⟩
    let j : Fin J.length := ⟨e.val+1-J.start,by have hl:=start_add_length J;omega⟩
    have hj : edge J j=e.succ := by
      apply Fin.ext
      change J.start+(e.val+1-J.start)=e.val+1
      omega
    have hslot : slot r J (gramOutgoingSlot j (π 0))=StationaryGramSource.gramSlot r (gramOutgoingSlot e.succ (π 0)) := by
      change StationaryGramSource.gramSlot r (gramFactorSlot (edge J j,(gramOutgoingSlot j (π 0)).1.2))=_
      rw [hj]
      rfl
    have hm := congrArg (singletonRawInsert r e π P).val (singletonRawInsert_incoming r e π P 0)
    rw [(singletonRawInsert r e π P).property.1] at hm
    exact closed_gramMate_mem r J _ h j (gramOutgoingSlot j (π 0)).1.2 (gramIncomingSlot e.castSucc 0).1.2 e.castSucc
      (by
        change (singletonRawInsert r e π P).val (slot r J (gramOutgoingSlot j (π 0)))=
          StationaryGramSource.gramSlot r (gramIncomingSlot e.castSucc 0)
        exact (congrArg (singletonRawInsert r e π P).val hslot).trans hm.symm)

noncomputable def singletonBeforeCompression (J : Site (n+1)) (e : Fin n) (h : J.stop ≤ e.val) : Site n :=
  ⟨(),⟨(⟨J.start,by change J.start < n+1;have hs:=J.2.property;change J.start < J.stop at hs;have he:=e.isLt;omega⟩,
    ⟨J.stop,by change J.stop < n+1;have he:=e.isLt;omega⟩),by change J.start < J.stop;exact J.2.property⟩⟩

noncomputable def singletonAfterCompression (J : Site (n+1)) (e : Fin n) (h : e.val+1 < J.start) : Site n :=
  ⟨(),⟨(⟨J.start-1,by change J.start-1 < n+1;have ht:=J.2.val.1.isLt;change J.start < n+2 at ht;omega⟩,
    ⟨J.stop-1,by change J.stop-1 < n+1;have ht:=J.2.val.2.isLt;change J.stop < n+2 at ht;omega⟩),by
      change J.start-1 < J.stop-1
      have hs:=J.2.property
      change J.start < J.stop at hs
      omega⟩⟩

noncomputable def singletonAroundCompression (J : Site (n+1)) (e : Fin n)
    (hs : J.start ≤ e.val) (ht : e.val+1 < J.stop) : Site n :=
  ⟨(),⟨(⟨J.start,by change J.start < n+1;have he:=e.isLt;omega⟩,
    ⟨J.stop-1,by change J.stop-1 < n+1;have ht:=J.2.val.2.isLt;change J.stop < n+2 at ht;omega⟩),by
      change J.start < J.stop-1
      omega⟩⟩

 theorem singletonBeforeCompression_lift (J : Site (n+1)) (e : Fin n) (h : J.stop ≤ e.val) :
    beforeGraftSite (t:=1) (singletonBeforeCompression J e h) e.succ
      (by change J.stop ≤ e.val+1;omega)=J := by
  apply VerticalRootPairGramWick.FreeLinearInterval.site_ext
  · exact Subsingleton.elim _ _
  · rfl
  · rfl

 theorem singletonAfterCompression_lift (J : Site (n+1)) (e : Fin n) (h : e.val+1 < J.start) :
    afterGraftSite (t:=1) (singletonAfterCompression J e h) e.succ
      (by change e.val+1 ≤ J.start-1;omega)=J := by
  apply VerticalRootPairGramWick.FreeLinearInterval.site_ext
  · exact Subsingleton.elim _ _
  · change J.start-1+1=J.start
    omega
  · change J.stop-1+1=J.stop
    have hs:=J.2.property
    change J.start < J.stop at hs
    omega

 theorem singletonAroundCompression_lift (J : Site (n+1)) (e : Fin n)
    (hs : J.start ≤ e.val) (ht : e.val+1 < J.stop) :
    aroundGraftSite (t:=1) (singletonAroundCompression J e hs ht)=J := by
  apply VerticalRootPairGramWick.FreeLinearInterval.site_ext
  · exact Subsingleton.elim _ _
  · rfl
  · change J.stop-1+1=J.stop
    omega
end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_singleton_no_leading` -/

section

/-! Genuine NoLeading equivalence for every internal singleton strip
step. The reverse parser derives both-half inclusion from actual mates;
the containing local word is the checked ordered fresh construction. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
variable {F C : Type} {n : ℕ}

 theorem singletonRawInsert_noLeading_iff (r : F → ℕ) (fc : F → C) (U : Setoid C)
    (e : Fin n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (hp : GramProper r fc U P) (hp' : GramProper r fc U (singletonRawInsert r e π P)) :
    NoLeading r fc U (singletonRawInsert r e π P) hp' ↔ NoLeading r fc U P hp := by
  constructor
  · intro h I hI
    by_cases hb : I.stop ≤ e.val
    · exact h _ ((singletonBefore_leading_iff r fc U I e hb π P hp hp').mpr hI)
    · by_cases ha : e.val < I.start
      · exact h _ ((singletonAfter_leading_iff r fc U I e ha π P hp hp').mpr hI)
      · have hl : I.start ≤ e.val := by omega
        have hr : e.val < I.stop := by omega
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt I.length_pos)
        exact h _ ((singletonAround_leading_iff r fc U I e hl hr hk π P hp hp').mpr hI)
  · intro h J hJ
    by_cases hb : J.stop ≤ e.val
    · let I := singletonBeforeCompression J e hb
      have hbefore : I.stop ≤ e.val := hb
      have hlift : beforeGraftSite (t:=1) I e.succ (by change J.stop ≤ e.val+1;omega)=J :=
        singletonBeforeCompression_lift J e hb
      have hJL : Leading r fc U (beforeGraftSite (t:=1) I e.succ (by change J.stop ≤ e.val+1;omega))
          (singletonRawInsert r e π P) hp' := hlift.symm ▸ hJ
      exact h I ((singletonBefore_leading_iff r fc U I e hbefore π P hp hp').mp hJL)
    · by_cases ha : e.val+1 < J.start
      · let I := singletonAfterCompression J e ha
        have hafter : e.val < I.start := by change e.val < J.start-1;omega
        have hlift : afterGraftSite (t:=1) I e.succ (by change e.val+1 ≤ J.start-1;omega)=J :=
          singletonAfterCompression_lift J e ha
        have hJL : Leading r fc U (afterGraftSite (t:=1) I e.succ (by change e.val+1 ≤ J.start-1;omega))
            (singletonRawInsert r e π P) hp' := hlift.symm ▸ hJ
        exact h I ((singletonAfter_leading_iff r fc U I e hafter π P hp hp').mp hJL)
      · have hpos := J.2.property
        change J.start < J.stop at hpos
        have hpairs := singletonClosed_split_edges_iff r e π P J hJ.1
        have hs : J.start ≤ e.val := by
          by_contra hn
          have hright : J.start ≤ e.val+1 ∧ e.val+1 < J.stop := by omega
          have hleft := hpairs.mpr hright
          omega
        have ht : e.val+1 < J.stop := (hpairs.mp ⟨hs,by omega⟩).2
        let I := singletonAroundCompression J e hs ht
        have hl : I.start ≤ e.val := hs
        have hr : e.val < I.stop := by change e.val < J.stop-1;omega
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt I.length_pos)
        have hlift : aroundGraftSite (t:=1) I=J := singletonAroundCompression_lift J e hs ht
        have hJL : Leading r fc U (aroundGraftSite (t:=1) I) (singletonRawInsert r e π P) hp' := hlift.symm ▸ hJ
        exact h I ((singletonAround_leading_iff r fc U I e hl hr hk π P hp hp').mp hJL)
end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end
